import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2469611 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203907735759) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 3490135) (lf 3422871587) (lf 3422871587)) (node (lf 34638710399003) (lf 136354877866086) (lf 34638710399003) (lf 34638710399003)) (lf 101553901350691461298487312)) (node (node (lf 253969) (lf 16712016057) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 1089553) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705591) (lf 122610245001371)) (node (node (lf 84023517546408279781031942) (lf 3416479) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449600047) (lf 17046683655) (lf 7449600047) (lf 7449600047)) (lf 5570601027) (lf 6510223393)) (node (node (lf 2214830101) (lf 3457327) (lf 2214830101) (lf 2214830101)) (node (lf 31339772698647) (lf 119858847760436) (lf 31339772698647) (lf 31339772698647)) (lf 119311039013061) (lf 8121032777))) (node (node (node (lf 1597587) (lf 62129722499121) (lf 1597587) (lf 1597587)) (node (lf 3557138469) (lf 3506533) (lf 3557138469) (lf 3557138469)) (lf 103366643761306) (lf 745555)) (node (node (lf 1695919) (lf 210015244632126) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 14362001413) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309487) (lf 8389402701)) (node (node (lf 18143619768341) (lf 3162383) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688745) (lf 14362001425) (lf 62125695688745) (lf 62125695688745)) (lf 598085) (lf 811043)) (node (node (lf 4228128799) (lf 3522871) (lf 4228128799) (lf 4228128799)) (node (lf 855785096552431766) (lf 138550679928886) (lf 855785096552431766) (lf 855785096552431766)) (lf 120410416439491) (lf 136904835670185))) (node (node (node (lf 581639) (lf 141303419347177) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 3457393) (lf 56628003266595) (lf 56628003266595)) (lf 68723570810909) (lf 1540282755446358086)) (node (node (lf 5570256915) (lf 141304358969585) (lf 5570256915) (lf 5570256915)) (node (lf 1417261) (lf 139271) (lf 1417261) (lf 1417261)) (lf 35738221944865) (lf 52232909938719)) (node (node (lf 6789122479188201341064) (lf 3490073) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607917) (lf 92369177608216) (lf 132504104607917) (lf 132504104607917)) (lf 98531217821735768159698950) (lf 61029942616103)) (node (node (lf 14966579351) (lf 3522881) (lf 14966579351) (lf 14966579351)) (node (lf 31339638497305) (lf 126456722931776) (lf 31339638497305) (lf 31339638497305)) (lf 14027432133) (lf 8389533805))) (node (node (node (lf 630801) (lf 679987) (lf 630801) (lf 630801)) (node (lf 6715398561535624495238) (lf 3473789) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9298023808194401697964) (lf 123709622509721)) (node (node (lf 99516339626131) (lf 9482770506747171700960) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685025453) (lf 13422362631) (lf 12685025453) (lf 12685025453)) (lf 106115557171377) (lf 122610245099727)) (node (node (lf 120407194837147) (lf 3211559) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 102265856147496) (lf 33538661834789) (lf 33538661834789)) (lf 57729259987013) (lf 1071984270166769830)) (node (node (lf 106113677910169) (lf 3162443) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614297257) (lf 131955757547606) (lf 136901614297257) (lf 136901614297257)) (lf 13893198023) (lf 1957999)))) (node (node (node (node (lf 286727) (lf 16040911023) (lf 286727) (lf 286727)) (node (lf 87650737709102135901454371) (lf 3318163) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11584834534455804051498) (lf 138554572243056) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 123709085573321)) (node (node (lf 385055) (lf 136904835801273) (lf 385055) (lf 385055)) (node (lf 97318121824393) (lf 11274616837) (lf 97318121824393) (lf 97318121824393)) (lf 69823216672799) (lf 14698496154)) (node (node (lf 100615985504407) (lf 3547567) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 11274616849) (lf 12819243183) (lf 12819243183)) (lf 97322144410151951708749891) (lf 123710025113761)) (node (node (lf 237589) (lf 3309873) (lf 237589) (lf 237589)) (node (lf 34638307581975) (lf 136351522422836) (lf 34638307581975) (lf 34638307581975)) (lf 7969930299079227113608) (lf 66528037642281))) (node (node (node (lf 73733) (lf 111225344864161882050265136) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 3424615) (lf 99517413499043) (lf 99517413499043)) (lf 35738222026797) (lf 5839151171)) (node (node (lf 270353) (lf 141304358756543) (lf 270353) (lf 270353)) (node (lf 32438613270563) (lf 15033171973) (lf 32438613270563) (lf 32438613270563)) (lf 140200551866527) (lf 12839492374438240419868)) (node (node (lf 10330320810210796666888) (lf 3293455) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 62126769446957) (lf 15033171985) (lf 62126769446957) (lf 62126769446957)) (lf 112163408068740) (lf 7047241765)) (node (node (lf 6375596059) (lf 3391803) (lf 6375596059) (lf 6375596059)) (node (lf 31339772813353) (lf 117660227125306) (lf 31339772813353) (lf 31339772813353)) (lf 981897982156300482) (lf 1117020816129196200))) (node (node (node (lf 1630343) (lf 132507057660081) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 3424627) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557187757) (lf 1540282755446259734)) (node (node (lf 10403111059) (lf 141304358904001) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 10200743943) (lf 3288703013) (lf 3288703013)) (lf 11806208975238779568160) (lf 69825364418591)) (node (node (lf 7969822190145161576584) (lf 3244315) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8855301943827497320592) (lf 105563317338136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 118211393167559) (lf 108202919607636519910162470)) (node (node (lf 35736342749209) (lf 3424579) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524816023593) (lf 139650862661696) (lf 66524816023593) (lf 66524816023593)) (lf 1695823) (lf 68727060930605))) (node (node (node (lf 368669) (lf 2072757) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 3383707) (lf 26940786663461) (lf 26940786663461)) (lf 1564735) (lf 136904298930377)) (node (node (lf 810733705035423876) (lf 9482770504547611443392) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 15906349229) (lf 14630469639) (lf 15906349229) (lf 15906349229)) (lf 141300197728433) (lf 140202699612319)) (node (node (lf 102815008776339) (lf 3375401) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638464533) (lf 119858042454056) (lf 31339638464533) (lf 31339638464533)) (lf 12101424440460528091144) (lf 8121032807)) (node (node (lf 123705863938201) (lf 3211601) (lf 123705863938201) (lf 123705863938201)) (node (lf 136902151184565) (lf 123159932829786) (lf 136902151184565) (lf 136902151184565)) (lf 16040714439) (lf 69826572574799)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773452463) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93469629776035) (lf 3440993) (lf 93469629776035) (lf 93469629776035)) (node (lf 11584834533905444192282) (lf 139654889193596) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 132505178579145)) (node (node (lf 1302673) (lf 208915598770236) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 12214255621) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405487) (lf 745549)) (node (node (lf 118208171532435) (lf 3227913) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452267) (lf 12214255633) (lf 16040452267) (lf 16040452267)) (lf 111063963566275) (lf 1153045214564909264)) (node (node (lf 12684861595) (lf 3473717) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835849238) (lf 105565330604086) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8560262142083443753096) (lf 132506789404873))) (node (node (node (lf 1122437) (lf 132507192107241) (lf 1122437) (lf 1122437)) (node (lf 810742502000967812) (lf 3178861) (lf 810742502000967812) (lf 810742502000967812)) (lf 68723570860085) (lf 680005)) (node (node (lf 1319057) (lf 140754602934462) (lf 1319057) (lf 1319057)) (node (lf 11745468587) (lf 16107044869) (lf 11745468587) (lf 11745468587)) (lf 9371810785588751548590) (lf 53332690034719)) (node (node (lf 10330428900450345582600) (lf 3162391) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 91882494649641645491191824) (lf 16107044881) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 56629748359235) (lf 7046996005)) (node (node (lf 10805829787) (lf 3277117) (lf 10805829787) (lf 10805829787)) (node (lf 35737953558553) (lf 131953878499386) (lf 35737953558553) (lf 35737953558553)) (lf 663629) (lf 15906463915))) (node (node (node (lf 79791760533807327459983364) (lf 9445818464107210014928) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 3252619) (lf 127004935774371) (lf 127004935774371)) (lf 103916399665309) (lf 122609976533143)) (node (node (lf 1677893651) (lf 141304224751809) (lf 1677893651) (lf 1677893651)) (node (lf 7315234853) (lf 12080021511) (lf 7315234853) (lf 7315234853)) (lf 106115691421873) (lf 123710025195727)) (node (node (lf 50031738724379) (lf 3277089) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187603) (lf 123155503644696) (lf 3557187603) (lf 3557187603)) (lf 127007486173379) (lf 131407277777095)) (node (node (lf 53330676293661) (lf 3227975) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288719541) (lf 126457259802696) (lf 106115288719541) (lf 106115288719541)) (lf 5302214727) (lf 16980517101))) (node (node (node (lf 1417361) (lf 8121024568) (lf 1417361) (lf 1417361)) (node (lf 57728186064937) (lf 3506559) (lf 57728186064937) (lf 57728186064937)) (lf 69823350956091) (lf 1117015867454570696)) (node (node (lf 30238650343447) (lf 3195139) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 15435874311) (lf 3288719399) (lf 3288719399)) (lf 7121298999747529801888) (lf 8265145767599913156766)) (node (node (lf 837756402579759250) (lf 3506473) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363446580124630417428) (lf 136350717116456) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12101532530700077006856) (lf 62129454243913)) (node (node (lf 8264866511433774596240) (lf 3424597) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115288604825) (lf 138553095848026) (lf 106115288604825) (lf 106115288604825)) (lf 53331750412361) (lf 13503521126143398363182)))) (node (node (node (node (lf 1204359) (lf 62129856946257) (lf 1204359) (lf 1204359)) (node (lf 3557072931) (lf 3375461) (lf 3557072931) (lf 3557072931)) (lf 105015911211163) (lf 8855378520966094717072)) (node (node (lf 1433735) (lf 140754468831420) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 12885426181) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372703) (lf 8389353501)) (node (node (lf 7895918115861830975622) (lf 3244301) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8781505959783715651750) (lf 12885426193) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5167947843) (lf 9445746397715736690848)) (node (node (lf 846764701413228692) (lf 3408183) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105015642742935) (lf 123157516910646) (lf 105015642742935) (lf 105015642742935)) (lf 120410416455883) (lf 128108608430249))) (node (node (node (lf 1105927) (lf 132507192074449) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 3342703) (lf 56627600613411) (lf 56627600613411)) (lf 35738221977629) (lf 186922480205844)) (node (node (lf 1543675923) (lf 141304359002361) (lf 1543675923) (lf 1543675923)) (node (lf 11745452195) (lf 16912449541) (lf 11745452195) (lf 11745452195)) (lf 9371806279240076607646) (lf 69825498701903)) (node (node (lf 119307817394327) (lf 3375385) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849705) (lf 16912449553) (lf 132503030849705) (lf 132503030849705)) (lf 56630687883331) (lf 1603338648525766692)) (node (node (lf 10671579287) (lf 3375425) (lf 10671579287) (lf 10671579287)) (node (lf 66524279136281) (lf 109964048269376) (lf 66524279136281) (lf 66524279136281)) (lf 893005) (lf 130857723052202))) (node (node (node (lf 7379382255801213173892) (lf 9445818464106941382832) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 3375485) (lf 100617059360931) (lf 100617059360931)) (lf 106115557138589) (lf 999917878962077846)) (node (node (lf 3556974613) (lf 141303956250849) (lf 3556974613) (lf 3556974613)) (node (lf 11611234469) (lf 12482723847) (lf 11611234469) (lf 11611234469)) (lf 141300197744825) (lf 140202833862871)) (node (node (lf 10404224882845128286226) (lf 3195173) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 138548666662936) (lf 3959840803) (lf 3959840803)) (lf 8486430125394151096454) (lf 130857454854342)) (node (node (lf 87046201075363972919820304) (lf 3424585) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115288719529) (lf 139651399532616) (lf 106115288719529) (lf 106115288719529)) (lf 14027448523) (lf 16980484269))) (node (node (node (lf 1417373) (lf 17249018089) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 1089543) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823350956079) (lf 1794139)) (node (node (lf 47832446984211) (lf 3260675) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243499) (lf 16643981319) (lf 4228243499) (lf 4228243499)) (lf 9445602264933327044768) (lf 9371950412022486253726)) (node (node (lf 2214830107) (lf 3244331) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 102266661453876) (lf 846777897163456660) (lf 846777897163456660)) (lf 128107132035271) (lf 57731273269289)) (node (node (lf 2617548835) (lf 3359063) (lf 2617548835) (lf 2617548835)) (node (lf 7084382990303170461848) (lf 136354475212896) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 62128917192781) (lf 16175194287))))) (node (node (node (node (node (lf 286725) (lf 140203907735727) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 3539287) (lf 6644097059) (lf 6644097059)) (node (lf 33539064487963) (lf 138553901154406) (lf 33539064487963) (lf 33539064487963)) (lf 114912858317001)) (node (node (lf 385041) (lf 16711884985) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 1187973) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705583) (lf 14899962058)) (node (node (lf 87421443301523) (lf 3449251) (lf 87421443301523) (lf 87421443301523)) (node (lf 91277957943850287122169894) (lf 17046757502) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6644342851) (lf 1585320401457250336)) (node (node (lf 4093911069) (lf 3178801) (lf 4093911069) (lf 4093911069)) (node (lf 34638307680295) (lf 123157382692916) (lf 34638307680295) (lf 34638307680295)) (lf 128107668906181) (lf 8121032745))) (node (node (node (lf 1597603) (lf 62129454063665) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 3539301) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 104466155389082) (lf 680003)) (node (node (lf 927837191354318982) (lf 210015244501054) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 14362386518) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105015911309471) (lf 8389402653)) (node (node (lf 13745439023113) (lf 3211535) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446959) (lf 14362484822) (lf 62126769446959) (lf 62126769446959)) (lf 630853) (lf 6913024067)) (node (node (lf 6375612447) (lf 3277113) (lf 6375612447) (lf 6375612447)) (node (lf 104465886920854) (lf 139650191573046) (lf 104465886920854) (lf 104465886920854)) (lf 13893198019) (lf 1117024664621465800))) (node (node (node (lf 1122439) (lf 132507057856721) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 3482023) (lf 56628540137507) (lf 56628540137507)) (lf 95509714830349899919622172) (lf 12617996332616565440534)) (node (node (lf 82814444134824463330082835) (lf 141304358969569) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703019) (lf 1187847) (lf 3288703019) (lf 3288703019)) (lf 35737953509409) (lf 69825364451407)) (node (node (lf 7969714099905612644488) (lf 3522841) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607913) (lf 98966247473176) (lf 132504104607913) (lf 132504104607913)) (lf 113812943986883) (lf 61029808365639)) (node (node (lf 14966841503) (lf 3547567) (lf 14966841503) (lf 14966841503)) (node (lf 66524279119913) (lf 131954281152576) (lf 66524279119913) (lf 66524279119913)) (lf 15906513101) (lf 7584194637))) (node (node (node (lf 237573) (lf 203416228479026) (lf 237573) (lf 237573)) (node (lf 8486285992611741450374) (lf 3506557) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298023808194401697948) (lf 136903762043081)) (node (node (lf 99516339658901) (lf 9482770506747171700928) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906250925) (lf 13422878792) (lf 15906250925) (lf 15906250925)) (lf 106115557171361) (lf 140202699612375)) (node (node (lf 102814874558611) (lf 3227943) (lf 102814874558611) (lf 102814874558611)) (node (lf 29140480991253) (lf 105564391079976) (lf 29140480991253) (lf 29140480991253)) (lf 40136939708425) (lf 130857387475110)) (node (node (lf 123705863954585) (lf 3195211) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614297241) (lf 136353804124246) (lf 136901614297241) (lf 136901614297241)) (lf 14966972619) (lf 69826572574823)))) (node (node (node (node (lf 286739) (lf 17114718415) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3342687) (lf 11208532131) (lf 11208532131)) (node (lf 11584834534455804051482) (lf 139654083887216) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 132505178595529)) (node (node (lf 647199) (lf 1153058409375531192) (lf 647199) (lf 647199)) (node (lf 128104984289447) (lf 11275378728) (lf 128104984289447) (lf 128104984289447)) (lf 96111964126363120197550110) (lf 122060489179290)) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 11275477032) (lf 16040468655) (lf 16040468655)) (lf 13356277955) (lf 141302345490593)) (node (node (lf 499741) (lf 3375413) (lf 499741) (lf 499741)) (node (lf 11437260579666835947558) (lf 138550545711156) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 8560226109437932765320) (lf 62129453998121))) (node (node (node (lf 172037) (lf 13577312605488510795824) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 3457383) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311931) (lf 5839151123)) (node (node (lf 401425) (lf 140203773386943) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 15033475168) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551833775) (lf 1826911)) (node (node (lf 10330428900450345598996) (lf 3326223) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62126769446953) (lf 15033573472) (lf 62126769446953) (lf 62126769446953)) (lf 112163609419908) (lf 7315677253)) (node (node (lf 4228112407) (lf 3440955) (lf 4228112407) (lf 4228112407)) (node (lf 31339772813337) (lf 119859250413626) (lf 31339772813337) (lf 31339772813337)) (lf 1679437) (lf 1117024664621220008))) (node (node (node (lf 1122313) (lf 141303419314385) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 3473779) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115557187741) (lf 12617996332616565440534)) (node (node (lf 84672462880915) (lf 141304358772929) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094042157) (lf 10201653272) (lf 4094042157) (lf 4094042157)) (lf 11806208975238779502624) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161560200) (lf 3277083) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3691421747) (lf 109961363914776) (lf 3691421747) (lf 3691421747)) (lf 127007486189767) (lf 13208337187768711561254)) (node (node (lf 53328528793625) (lf 3490115) (lf 53328528793625) (lf 53328528793625)) (node (lf 66524816023577) (lf 117661166649416) (lf 66524816023577) (lf 66524816023577)) (lf 5436465223) (lf 8389501005))) (node (node (node (lf 630829) (lf 16913465524) (lf 630829) (lf 630829)) (node (lf 31338833174565) (lf 3408255) (lf 31338833174565) (lf 31338833174565)) (lf 35738356244535) (lf 123709622395033)) (node (node (lf 1237015) (lf 9482761497348356702400) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 14630838362) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 141300197728417) (lf 140202699579599)) (node (node (lf 120407194820755) (lf 3408169) (lf 120407194820755) (lf 120407194820755)) (node (lf 93089501971846011145191444) (lf 123156577386536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 99135754491495030974873608) (lf 7047274569)) (node (node (lf 123708011454621) (lf 3342673) (lf 123708011454621) (lf 123708011454621)) (node (lf 101716973658265) (lf 126458467762266) (lf 101716973658265) (lf 101716973658265)) (lf 16040845519) (lf 69826572574767)))) (node (node (node (node (lf 1204357) (lf 9372026984762097385646) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3473761) (lf 1351717) (lf 1351717)) (lf 105016045559979) (lf 132506252353741)) (node (node (lf 1433745) (lf 17249050861) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 12214902838) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405471) (lf 1024091)) (node (node (lf 118209782145171) (lf 3293449) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226791) (lf 12215001142) (lf 12819226791) (lf 12819226791)) (lf 1613893) (lf 1013431976446263456)) (node (node (lf 10805813397) (lf 3506485) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579116744491030) (lf 109963377180726) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1663051) (lf 132506789404841))) (node (node (node (lf 1220741) (lf 141303419363565) (lf 1220741) (lf 1220741)) (node (lf 810742502202318980) (lf 3342701) (lf 810742502202318980) (lf 810742502202318980)) (lf 68723570860077) (lf 679957)) (node (node (lf 1450129) (lf 1153061708313116862) (lf 1450129) (lf 1450129)) (node (lf 11611234467) (lf 16107217008) (lf 11611234467) (lf 11611234467)) (lf 9371810785588751548574) (lf 53332690001999)) (node (node (lf 88520954929301) (lf 3211543) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494649641645356941328) (lf 16107315312) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 47834058006599) (lf 7315431461)) (node (node (lf 10805829783) (lf 3277119) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023607) (lf 136351925076026) (lf 66524816023607) (lf 66524816023607)) (lf 7315529805) (lf 16040681643))) (node (node (node (lf 79791760605864921497911300) (lf 9445818464107210014896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 3449251) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021037) (lf 122060287959238)) (node (node (lf 1946329107) (lf 141304224686305) (lf 1946329107) (lf 1946329107)) (node (lf 7315365933) (lf 12080701492) (lf 7315365933) (lf 7315365933)) (lf 106115691421857) (lf 140202833862875)) (node (node (lf 32437673615379) (lf 3293473) (lf 32437673615379) (lf 32437673615379)) (node (lf 3959873587) (lf 126454038577176) (lf 3959873587) (lf 3959873587)) (lf 127008023044291) (lf 131407277777063)) (node (node (lf 53330676293657) (lf 3342663) (lf 53330676293657) (lf 53330676293657)) (node (lf 101717107974313) (lf 131954818023496) (lf 101717107974313) (lf 101717107974313)) (lf 6375989319) (lf 16175177933))) (node (node (node (lf 1679505) (lf 991288) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 3539327) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356211759) (lf 1117015867454570648)) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 15436144742) (lf 4228259887) (lf 4228259887)) (lf 9445602264933595545776) (lf 9371954918371161194654)) (node (node (lf 981871590655615122) (lf 3522857) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464594523139899412) (lf 138549740404776) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 119310502125765) (lf 62129454243881)) (node (node (lf 8265006124671624773776) (lf 3473749) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 136902151184553) (lf 139652607492186) (lf 136902151184553) (lf 136902151184553)) (lf 62127843434569) (lf 16175194343)))) (node (node (node (node (lf 1335431) (lf 62129856946225) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 3391845) (lf 29140078370853) (lf 29140078370853)) (lf 104466222637226) (lf 8855446076609906966672)) (node (node (lf 1695879) (lf 2089087) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 12885991488) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117047) (lf 794701)) (node (node (lf 7896026205551489900678) (lf 3260685) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1450033) (lf 12886089792) (lf 1450033) (lf 1450033)) (lf 565315) (lf 1153045214162190496)) (node (node (lf 1302559) (lf 3424567) (lf 1302559) (lf 1302559)) (node (lf 104465954168998) (lf 126456051843126) (lf 104465954168998) (lf 104465954168998)) (lf 13893214411) (lf 136905372803273))) (node (node (node (lf 73735) (lf 132507192074417) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 3375473) (lf 30239724216359) (lf 30239724216359)) (lf 68723839311925) (lf 1761367)) (node (node (lf 1812111379) (lf 141304359002353) (lf 1812111379) (lf 1812111379)) (node (lf 12550791339) (lf 16912523388) (lf 12550791339) (lf 12550791339)) (lf 1581121) (lf 69825498701855)) (node (node (lf 88520954912905) (lf 3408153) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607919) (lf 16912621692) (lf 132504104607919) (lf 132504104607919)) (lf 56630687948871) (lf 1603340847549022244)) (node (node (lf 12819095707) (lf 3408193) (lf 12819095707) (lf 12819095707)) (node (lf 35737953542185) (lf 117660629778496) (lf 35737953542185) (lf 35737953542185)) (lf 14027432139) (lf 15839346858))) (node (node (node (lf 7379454313395251101828) (lf 9445818463007429755056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 3391869) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472885) (lf 122060220711062)) (node (node (lf 3557007381) (lf 141303956250817) (lf 3557007381) (lf 3557007381)) (node (lf 12684992683) (lf 12483354682) (lf 12684992683) (lf 12684992683)) (lf 106115691323553) (lf 123710025162911)) (node (node (lf 10404368998033204142098) (lf 3227941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 139648178307096) (lf 3959840787) (lf 3959840787)) (lf 8486466157489704943750) (lf 130857454854310)) (node (node (lf 88521357631641) (lf 3457353) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115288719513) (lf 119861129461846) (lf 106115288719513) (lf 106115288719513)) (lf 14027448519) (lf 139104396091597))) (node (node (node (lf 1679517) (lf 17249018073) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582280) (lf 1106053) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823350956063) (lf 6376087579)) (node (node (lf 47832447049751) (lf 3285391) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468971) (lf 16644104312) (lf 7449468971) (lf 7449468971)) (lf 9445602263833815416992) (lf 1843297)) (node (node (lf 1946378261) (lf 3260715) (lf 1946378261) (lf 1946378261)) (node (lf 1499191) (lf 105565196386356) (lf 1499191) (lf 1499191)) (lf 114912455614601) (lf 8121098345)) (node (node (lf 2885984291) (lf 3408215) (lf 2885984291) (lf 2885984291)) (node (lf 9150418326558640242840) (lf 138553498501216) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 62128917192777) (lf 140203907735783))))) (node (node (node (node (node (lf 548869) (lf 17114718439) (lf 548869) (lf 548869)) (node (lf 3422904355) (lf 3195229) (lf 3422904355) (lf 3422904355)) (node (lf 33539064422427) (lf 139653412798566) (lf 33539064422427) (lf 33539064422427)) (lf 123709085573325)) (node (node (lf 647185) (lf 141303956185305) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 10200743941) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705567) (lf 14899962010)) (node (node (lf 100615582834835) (lf 3482023) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 10200743953) (lf 11879702699) (lf 11879702699)) (lf 5570617411) (lf 123710025179345)) (node (node (lf 270365) (lf 3211569) (lf 270365) (lf 270365)) (node (lf 34638307680279) (lf 126455917625396) (lf 34638307680279) (lf 34638307680279)) (lf 128107668971721) (lf 7047028777))) (node (node (node (lf 873787397950718084) (lf 13577312605488510992464) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 3359079) (lf 95119098552483) (lf 95119098552483)) (lf 1548349) (lf 679955)) (node (node (lf 1187857) (lf 1720444884026638398) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 14630469637) (lf 1400875) (lf 1400875)) (lf 140200551866551) (lf 1024077)) (node (node (lf 31337759301653) (lf 3244303) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737416605737) (lf 14630469649) (lf 35737416605737) (lf 35737416605737)) (lf 112713432342723) (lf 6913024035)) (node (node (lf 2080595991) (lf 3309881) (lf 2080595991) (lf 2080595991)) (node (lf 1515577) (lf 105565599039546) (lf 1515577) (lf 1515577)) (lf 14698537163) (lf 1117024664621465768))) (node (node (node (lf 1237127) (lf 132507057856689) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 3359091) (lf 56628540203047) (lf 56628540203047)) (lf 95509714816837451367415836) (lf 1540282755446358038)) (node (node (lf 10134659219) (lf 141304358969537) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 1105937) (lf 3020251173) (lf 3020251173)) (lf 96716463925156082222497824) (lf 69825364451359)) (node (node (lf 7969822190145161576596) (lf 3162395) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7084346957107568115856) (lf 100065759117336) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 118210990497987) (lf 13208364209916567371846)) (node (node (lf 8191210140627843104918) (lf 3359043) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279119897) (lf 136352327729216) (lf 66524279119897) (lf 66524279119897)) (lf 15906480325) (lf 7584194605))) (node (node (node (lf 368645) (lf 2072825) (lf 368645) (lf 368645)) (node (lf 8486322024707295297670) (lf 3539325) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298010295745849426076) (lf 119311441666201)) (node (node (lf 702645114753925252) (lf 9482770506747171569856) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12684992677) (lf 14362001415) (lf 12684992677) (lf 12684992677)) (lf 141300197728441) (lf 122610245099679)) (node (node (lf 120407060603027) (lf 3260711) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286629) (lf 109962437656616) (lf 33538930286629) (lf 33538930286629)) (lf 57729796874309) (lf 1908841)) (node (node (lf 123708011454623) (lf 3342667) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288703145) (lf 138552827412566) (lf 106115288703145) (lf 106115288703145)) (lf 16040714443) (lf 62129856897103)))) (node (node (node (node (lf 548883) (lf 17114718383) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3375457) (lf 11476967587) (lf 11476967587)) (node (lf 11584834534455803985946) (lf 138555109113976) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353743)) (node (node (lf 647215) (lf 2072701) (lf 647215) (lf 647215)) (node (lf 128105521160359) (lf 12080021509) (lf 128105521160359) (lf 128105521160359)) (lf 96114251527134608856825886) (lf 794715)) (node (node (lf 118209782161559) (lf 3178761) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 12080021521) (lf 11745452199) (lf 11745452199)) (lf 13624713411) (lf 123709622460577)) (node (node (lf 10805813403) (lf 3391797) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947542) (lf 139650057355316) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 8560262138234951729288) (lf 66527500509225))) (node (node (node (lf 303109) (lf 13577312605488242360368) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 3506535) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 33539064504365) (lf 6107586627)) (node (node (lf 663569) (lf 140754603065566) (lf 663569) (lf 663569)) (node (lf 1342097980676988962) (lf 15435874309) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 140200551833759) (lf 53332690034775)) (node (node (lf 10330428896601853558792) (lf 3391763) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 91880723694654925561987088) (lf 15435874321) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1630279) (lf 7315677221)) (node (node (lf 6375596055) (lf 3522875) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136309) (lf 123157785346106) (lf 66524279136309) (lf 66524279136309)) (lf 7315497035) (lf 16040960203))) (node (node (node (lf 40134926082057) (lf 132506789224625) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 3506547) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472891) (lf 122610110881991)) (node (node (lf 1220629) (lf 141304224751857) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 11274616839) (lf 7315267629) (lf 7315267629)) (lf 11806208975238511067168) (lf 105785658228184424664121374)) (node (node (lf 1269787) (lf 3178785) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 117657945423896) (lf 3959857203) (lf 3959857203)) (lf 127008023060679) (lf 13208364209916567142438)) (node (node (lf 53330676293663) (lf 3162439) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524279021593) (lf 119860189937736) (lf 66524279021593) (lf 66524279021593)) (lf 6376005711) (lf 8389500973))) (node (node (node (lf 9887797121271134814212) (lf 2039929) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31339370061863) (lf 3441023) (lf 31339370061863) (lf 31339370061863)) (lf 35738356244527) (lf 136904298930329)) (node (node (lf 30238247673875) (lf 3162371) (lf 30238247673875) (lf 30238247673875)) (node (lf 1433647) (lf 15033171975) (lf 1433647) (lf 1433647)) (lf 106115288670369) (lf 140202699579551)) (node (node (lf 120409073901723) (lf 3424553) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782372) (lf 126455112319016) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12101532526851584983048) (lf 7047274537)) (node (node (lf 123708011454617) (lf 3375445) (lf 123708011454617) (lf 123708011454617)) (node (lf 136901614280873) (lf 131956025983066) (lf 136901614280873) (lf 136901614280873)) (lf 8781650092566125297862) (lf 69826438291535)))) (node (node (node (node (lf 1335429) (lf 1974385) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 3490145) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559963) (lf 132506252353737)) (node (node (lf 1695889) (lf 17249050813) (lf 1695889) (lf 1695889)) (node (lf 101716705222793) (lf 12482723845) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117051) (lf 745501)) (node (node (lf 118209782210711) (lf 3178765) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452263) (lf 12482723857) (lf 16040452263) (lf 16040452263)) (lf 4899512387) (lf 1153045214564909216)) (node (node (lf 12684894365) (lf 3522869) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091735) (lf 117659958689846) (lf 105015777091735) (lf 105015777091735)) (lf 1486237360290627659) (lf 136904835915977))) (node (node (node (lf 1351813) (lf 132507192107217) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 3285391) (lf 1368103) (lf 1368103)) (lf 68723570860061) (lf 5570600981)) (node (node (lf 1712273) (lf 1153061708313116862) (lf 1712273) (lf 1712273)) (node (lf 12550774955) (lf 16643981317) (lf 12550774955) (lf 12550774955)) (lf 9371810785588751483038) (lf 69825498701911)) (node (node (lf 119307280507029) (lf 3227927) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751783085) (lf 16643981329) (lf 106114751783085) (lf 106114751783085)) (lf 56630151028807) (lf 1603340847951921220)) (node (node (lf 12819112095) (lf 3309887) (lf 12819112095) (lf 12819112095)) (node (lf 31339772715033) (lf 138550948364346) (lf 31339772715033) (lf 31339772715033)) (lf 630853) (lf 15973843146))) (node (node (node (lf 110512261243017) (lf 8892402629997261095088) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 3187075) (lf 127005338443943) (lf 127005338443943)) (lf 139100906021021) (lf 122060287959190)) (node (node (lf 3556941843) (lf 141304224686273) (lf 3556941843) (lf 3556941843)) (node (lf 90673421238059478307651620) (lf 12214255623) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 141300197744829) (lf 123710025195679)) (node (node (lf 50031738740763) (lf 3522851) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405347) (lf 131951596797976) (lf 3691405347) (lf 3691405347)) (lf 127008023109831) (lf 128108608413863)) (node (node (lf 87045020344130017658339344) (lf 3375433) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 101717107974297) (lf 136352864600136) (lf 101717107974297) (lf 101717107974297)) (lf 7449731143) (lf 16175177901))) (node (node (node (lf 1286277) (lf 8121024568) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582308) (lf 57349) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356211743) (lf 1117012018962432152)) (node (node (lf 47832447000599) (lf 3227907) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449485359) (lf 16107044871) (lf 7449485359) (lf 7449485359)) (lf 9445602264933595545760) (lf 9371954918371161129118)) (node (node (lf 981886983952629915) (lf 3162411) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464596172608667668) (lf 139649252048936) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 128106595147973) (lf 66527500755017)) (node (node (lf 8265006124671624741008) (lf 3490133) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 136902151184537) (lf 126458870415456) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192783) (lf 17114734831)))) (node (node (node (node (lf 1597575) (lf 62129856913489) (lf 1597575) (lf 1597575)) (node (lf 3020234789) (lf 3424613) (lf 3020234789) (lf 3020234789)) (lf 104466222637210) (lf 8855446076609906933904)) (node (node (lf 1433759) (lf 69826438225983) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 13422362629) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117039) (lf 1024097)) (node (node (lf 7896026205551422750854) (lf 3293453) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62125695688749) (lf 13422362641) (lf 62125695688749) (lf 62125695688749)) (lf 5167980613) (lf 843875)) (node (node (lf 2214846491) (lf 3473719) (lf 2214846491) (lf 2214846491)) (node (lf 104465954168982) (lf 131953610063926) (lf 104465954168982) (lf 104465954168982)) (lf 13758980291) (lf 136905372803241))) (node (node (node (lf 188423) (lf 141303419363537) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 3408241) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311917) (lf 52232641470535)) (node (node (lf 1812127763) (lf 141304359002337) (lf 1812127763) (lf 1812127763)) (node (lf 12550758563) (lf 17046683653) (lf 12550758563) (lf 12550758563)) (lf 35738356260913) (lf 52232909938767)) (node (node (lf 119309428007061) (lf 3424537) (lf 119309428007061) (lf 119309428007061)) (node (lf 106114751766697) (lf 17046683665) (lf 106114751766697) (lf 106114751766697)) (lf 98530627489893313900199942) (lf 1603340847951675428)) (node (node (lf 14966579355) (lf 3440961) (lf 14966579355) (lf 14966579355)) (node (lf 35737953542169) (lf 119859653066816) (lf 35737953542169) (lf 35737953542169)) (lf 13758980293) (lf 15973564586))) (node (node (node (lf 237585) (lf 811091) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 3416479) (lf 127005875298467) (lf 127005875298467)) (lf 139101174472877) (lf 123709622509769)) (node (node (lf 86321931657363) (lf 141303956119745) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218155) (lf 12885426183) (lf 15906218155) (lf 15906218155)) (lf 141300197744817) (lf 140202833862863)) (node (node (lf 10404369013426501156891) (lf 3309861) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1482805) (lf 98967321215016) (lf 1482805) (lf 1482805)) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 106113677910173) (lf 3490121) (lf 106113677910173) (lf 106113677910173)) (node (lf 136902151184567) (lf 123159664394326) (lf 136902151184567) (lf 136902151184567)) (lf 14966989007) (lf 139104396091565))) (node (node (node (lf 1679533) (lf 17249018041) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 139269) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 34638576148527) (lf 6107586587)) (node (node (lf 84022336846697872777953286) (lf 3293443) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243495) (lf 16912449543) (lf 4228243495) (lf 4228243495)) (lf 1597507) (lf 6510338129)) (node (node (lf 4093878299) (lf 3309867) (lf 4093878299) (lf 4093878299)) (node (lf 31339772796951) (lf 109963242962996) (lf 31339772796951) (lf 31339772796951)) (lf 128107668906183) (lf 7584161865)) (node (node (lf 3422855203) (lf 3424599) (lf 3422855203) (lf 3422855203)) (node (lf 9150449853405299277976) (lf 139653010145376) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 101553310987325458780586000) (lf 132507192058063))))) (node (node (node (node (node (lf 155655) (lf 16040911055) (lf 155655) (lf 155655)) (node (lf 6644129827) (lf 3342685) (lf 6644129827) (lf 6644129827)) (node (lf 32439015923739) (lf 136355548954736) (lf 32439015923739) (lf 32439015923739)) (lf 132505178595533)) (node (node (lf 253959) (lf 141303956185273) (lf 253959) (lf 253959)) (node (lf 101716705222823) (lf 10201636888) (lf 101716705222823) (lf 101716705222823)) (lf 69823216672815) (lf 122060489179290)) (node (node (lf 118207768879251) (lf 3514795) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 10201735192) (lf 11879702695) (lf 11879702695)) (lf 6644359235) (lf 141302345490641)) (node (node (lf 4093878293) (lf 3244337) (lf 4093878293) (lf 4093878293)) (node (lf 30239992635415) (lf 131953475846196) (lf 30239992635415) (lf 30239992635415)) (lf 8560262142083443769540) (lf 66528037642313))) (node (node (node (lf 1089541) (lf 13577312605488510992432) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 3408231) (lf 99517145063587) (lf 99517145063587)) (lf 35738222026805) (lf 6107619411)) (node (node (lf 139273) (lf 1720444884026638398) (lf 139273) (lf 139273)) (node (lf 32438747504683) (lf 14630821978) (lf 32438747504683) (lf 32438747504683)) (lf 140200551866543) (lf 1024029)) (node (node (lf 31338296188951) (lf 3260687) (lf 31338296188951) (lf 31338296188951)) (node (lf 62125695672361) (lf 14630920282) (lf 62125695672361) (lf 62125695672361)) (lf 109964384813188) (lf 7047241797)) (node (node (lf 4228112411) (lf 3359035) (lf 4228112411) (lf 4228112411)) (node (lf 35737953558581) (lf 109963645616186) (lf 35737953558581) (lf 35737953558581)) (lf 14698504387) (lf 1080992019110232232))) (node (node (node (lf 1368199) (lf 141303419347153) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 3391859) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557187765) (lf 1540278906820018198)) (node (node (lf 10403094675) (lf 141304358904033) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 1187975) (lf 7315234859) (lf 7315234859)) (lf 11806208975238779568176) (lf 69825364418639)) (node (node (lf 7969822186296669536392) (lf 3195163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855234388183685070992) (lf 102264782405656) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 127007083520195) (lf 13208364209916567371814)) (node (node (lf 1318945) (lf 3391811) (lf 1318945) (lf 1318945)) (node (lf 35737953443865) (lf 138551351017536) (lf 35737953443865) (lf 35737953443865)) (lf 1062963875027697860) (lf 68727060930637))) (node (node (node (lf 630789) (lf 2039989) (lf 630789) (lf 630789)) (node (lf 1384489) (lf 3359103) (lf 1384489) (lf 1384489)) (lf 9298023808193998979228) (lf 136903762043033)) (node (node (lf 810733704834072708) (lf 9482770506746634698944) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15906218149) (lf 14362402902) (lf 15906218149) (lf 15906218149)) (lf 106115557105825) (lf 140202699612367)) (node (node (lf 120409073885339) (lf 3309863) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286613) (lf 117659019165736) (lf 33538930286613) (lf 33538930286613)) (lf 12101532530700077023300) (lf 7584161895)) (node (node (lf 106113677893785) (lf 3178833) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288703129) (lf 139652339056726) (lf 106115288703129) (lf 106115288703129)) (lf 14966972615) (lf 62129856897071)))) (node (node (node (node (lf 548899) (lf 140203773452495) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 3408225) (lf 11476983971) (lf 11476983971)) (node (lf 11584825526706189451290) (lf 139654620758136) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 123709085556937)) (node (node (lf 9961593105864873607174) (lf 8389500989) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121808009) (lf 12080685108) (lf 97318121808009) (lf 97318121808009)) (lf 106115691405495) (lf 8389402715)) (node (node (lf 100615985488019) (lf 3211529) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 12080783412) (lf 12819226795) (lf 12819226795)) (lf 13624729795) (lf 141302345375905)) (node (node (lf 10537361557) (lf 3424565) (lf 10537361557) (lf 10537361557)) (node (lf 11437233557518980268054) (lf 102266795671606) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8560262142083443769480) (lf 136905372803303))) (node (node (node (lf 565253) (lf 13577312604388730732592) (lf 565253) (lf 565253)) (node (lf 774711505958748292) (lf 3539303) (lf 774711505958748292) (lf 774711505958748292)) (lf 33539064504349) (lf 6107586579)) (node (node (lf 1187977) (lf 140754603065534) (lf 1187977) (lf 1187977)) (node (lf 1342104577880981547) (lf 15436128358) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 7084410014100092207262) (lf 69825498701915)) (node (node (lf 10330428900450345598984) (lf 3522835) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 91882494582086001678942224) (lf 15436226662) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 47833655337027) (lf 7315726373)) (node (node (lf 6375858207) (lf 3178813) (lf 6375858207) (lf 6375858207)) (node (lf 35737953558569) (lf 126456320278586) (lf 35737953558569) (lf 35737953558569)) (lf 5436448837) (lf 16040960171))) (node (node (node (lf 79790579942186610048679940) (lf 141303419117745) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100616656707747) (lf 3539315) (lf 100616656707747) (lf 100616656707747)) (lf 103916399665325) (lf 122610110881943)) (node (node (lf 29138736029715) (lf 141304224751841) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 11275395112) (lf 4094009381) (lf 4094009381)) (lf 11806208974138999439392) (lf 123710025195735)) (node (node (lf 32437539397651) (lf 3211553) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557187619) (lf 119856968712216) (lf 3557187619) (lf 3557187619)) (lf 118211393151171) (lf 13208364209366475784230)) (node (node (lf 35736342732825) (lf 3211591) (lf 35736342732825) (lf 35736342732825)) (node (lf 94300641436780481776779288) (lf 123158724870216) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 7449747535) (lf 13429788193594314162220))) (node (node (node (lf 1286289) (lf 991336) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 3473791) (lf 57727649128487) (lf 57727649128487)) (lf 35738356244511) (lf 136903761928345)) (node (node (lf 47830433718291) (lf 3187075) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719403) (lf 15033491552) (lf 3288719403) (lf 3288719403)) (lf 141300197630113) (lf 9371954918371161194702)) (node (node (lf 120409073868947) (lf 3457321) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782356) (lf 131952670539816) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12101532530700077023240) (lf 66528037642343)) (node (node (lf 7084274890716363292816) (lf 3391829) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136901614280857) (lf 136354072559706) (lf 136901614280857) (lf 136901614280857)) (lf 1712209) (lf 69826438291503)))) (node (node (node (node (lf 1597573) (lf 62129856946281) (lf 1597573) (lf 1597573)) (node (lf 2751766563) (lf 3514795) (lf 2751766563) (lf 2751766563)) (lf 103916399583387) (lf 8265082710607389065360)) (node (node (lf 1302663) (lf 16980484285) (lf 1302663) (lf 1302663)) (node (lf 128104984289417) (lf 12483338298) (lf 128104984289417) (lf 128104984289417)) (lf 106115691372719) (lf 8389353549)) (node (node (lf 6715326495144419672198) (lf 3195149) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040583343) (lf 12483436602) (lf 16040583343) (lf 16040583343)) (lf 4899512387) (lf 1153045214564843680)) (node (node (lf 12684861589) (lf 3359031) (lf 12684861589) (lf 12684861589)) (node (lf 101717107859607) (lf 119858981978166) (lf 101717107859607) (lf 101717107859607)) (lf 113813212455107) (lf 136904835915945))) (node (node (node (lf 1613957) (lf 141303419363561) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 3309935) (lf 30239321546787) (lf 30239321546787)) (lf 35738221977645) (lf 565269)) (node (node (lf 1204243) (lf 140203706269886) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 16644087928) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588483047582) (lf 53332690001951)) (node (node (lf 101715631349911) (lf 3277079) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783081) (lf 16644186232) (lf 106114751783081) (lf 106114751783081)) (lf 56630687899719) (lf 1603340847951921188)) (node (node (lf 14966595743) (lf 3350935) (lf 14966595743) (lf 14966595743)) (node (lf 66524279136297) (lf 139650460008506) (lf 66524279136297) (lf 66524279136297)) (lf 7315497029) (lf 15973843114))) (node (node (node (lf 6198790635083801870468) (lf 9445818464107209818288) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 3219847) (lf 127005875314855) (lf 127005875314855)) (lf 106115557138605) (lf 118761685827734)) (node (node (lf 29139004497941) (lf 141304224555201) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 12214919222) (lf 11879686315) (lf 11879686315)) (lf 106115691389089) (lf 123710025162959)) (node (node (lf 50031738707987) (lf 3178789) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405331) (lf 136349643374616) (lf 3691405331) (lf 3691405331)) (lf 7896134315035445444742) (lf 131407143297191)) (node (node (lf 87046200935750735069642768) (lf 3408201) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136901614297269) (lf 138551887888456) (lf 136901614297269) (lf 136901614297269)) (lf 7449862223) (lf 16980484301))) (node (node (node (lf 1417349) (lf 8121024568) (lf 1417349) (lf 1417349)) (node (lf 89464347790445215167578120) (lf 1105925) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823350956087) (lf 1117015867454455960)) (node (node (lf 47830836371475) (lf 3252619) (lf 47830836371475) (lf 47830836371475)) (node (lf 3154468903) (lf 16107233392) (lf 3154468903) (lf 3154468903)) (lf 9445602264933595480224) (lf 9371954918370892693662)) (node (node (lf 1286173) (lf 3195179) (lf 1286173) (lf 1286173)) (node (lf 12148056213) (lf 100067638165556) (lf 12148056213) (lf 12148056213)) (lf 119311039013063) (lf 66527500754985)) (node (node (lf 1335331) (lf 3539285) (lf 1335331) (lf 1335331)) (node (lf 136901614182553) (lf 131956428636256) (lf 136901614182553) (lf 136901614182553)) (lf 62127843418185) (lf 16175194319)))) (node (node (node (node (lf 1335443) (lf 62129856913457) (lf 1335443) (lf 1335443)) (node (lf 3557105701) (lf 3457381) (lf 3557105701) (lf 3557105701)) (lf 855787295844155546) (lf 712787)) (node (node (lf 1695903) (lf 210015244632158) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 13422862408) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117023) (lf 794653)) (node (node (lf 1253401) (lf 3326221) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 13422960712) (lf 35737416622121) (lf 35737416622121)) (lf 5167980613) (lf 811075)) (node (node (lf 2214846487) (lf 3506487) (lf 2214846487) (lf 2214846487)) (node (lf 101167352037526) (lf 136351656640566) (lf 101167352037526) (lf 101167352037526)) (lf 14698520779) (lf 132506789159081))) (node (node (node (lf 319495) (lf 132507191877809) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 3441009) (lf 56628540153895) (lf 56628540153895)) (lf 68723570810925) (lf 47834326425623)) (node (node (lf 3422740499) (lf 141304359002305) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 17046741118) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738356162593) (lf 69825364451415)) (node (node (lf 101715631349897) (lf 3473689) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030833321) (lf 17046839422) (lf 132503030833321) (lf 132503030833321)) (lf 98531217785703672605851654) (lf 1892455)) (node (node (lf 12819095703) (lf 3473729) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023605) (lf 123158187999296) (lf 66524816023605) (lf 66524816023605)) (lf 15906480331) (lf 1941613))) (node (node (node (lf 368657) (lf 811059) (lf 368657) (lf 368657)) (node (lf 127005875364007) (lf 3441021) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472861) (lf 136904298930391)) (node (node (lf 99516071190675) (lf 141303419248833) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 12886007872) (lf 11879686309) (lf 11879686309)) (lf 141300197744801) (lf 140202833862815)) (node (node (lf 102815008792731) (lf 3162407) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339638579237) (lf 100066832859176) (lf 31339638579237) (lf 31339638579237)) (lf 44535120453701) (lf 127558852591782)) (node (node (lf 123705863954589) (lf 3539273) (lf 123705863954589) (lf 123705863954589)) (node (lf 101717107875993) (lf 126458199326806) (lf 101717107875993) (lf 101717107875993)) (lf 16040730831) (lf 1135039063399170220))) (node (node (node (lf 918828892453732484) (lf 16712016089) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 1187845) (lf 97318121824421) (lf 97318121824421)) (lf 34638576148511) (lf 52232909905947)) (node (node (lf 84023517438318590189256710) (lf 3350935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468967) (lf 16912539772) (lf 7449468967) (lf 7449468967)) (lf 4765294659) (lf 6510338081)) (node (node (lf 237595) (lf 3457325) (lf 237595) (lf 237595)) (node (lf 34638441930775) (lf 117659824472116) (lf 34638441930775) (lf 34638441930775)) (lf 119310502125705) (lf 7584161833)) (node (node (lf 2886000675) (lf 3473751) (lf 2886000675) (lf 2886000675)) (node (lf 1531963) (lf 131956831289446) (lf 1531963) (lf 1531963)) (lf 101553901283135817486237712) (lf 132507192058031))))))
set_option maxRecDepth 524288 in
private def p2469611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21d455a83e1198e0e844c5890b134e299c20484271532076424d86ff11462af266dc3d3073d32d65508005151208d409380eb070e21d455a8cb50f421e743cb8a9d15622ab438e8cdf19b62aa2670c90713e9337e017802d005217ec2b889d719bb240450d873899b7197c017802d00521ce450d890113ae15b4296865699b318e450f8a4313e5335e50b899299ab29744f74cd38fc615c44508cd19976275265accd1155a328c54e8867151a00bc016802b00520dc44c6890113ae32d2668c02f005a00ac4338a8d0e3a0dc439c8ccf98fa264265dca6914cd32d665d856c994b1b8c32d497b92f6056a260c5350e89101e38e87388557260c137c8ef12ea0ab2002c235024e069407582ab000a09bc20380f5152232d455a8ca5098133361b88cc1932632fe48389f50c7132962e48235194e2a340318a7d005a00ac0008a75194a2a540ac8947073e0e8c47983dd08d212944918a99157a023c17f88a114ce242c4c5837508763302652cca7151a32941a6898b1216269c6648a99084e32fc2044cc987ba0e7a260cca7151a33242608a99152a109c652898d120226ec2638cbf88d20e8a65ac765046a1e243bb8ab119622ab24b1ca5112c5101e00282ab046a049c0d280eb00c629f40008a751542101c55a8cb5152204046538933126a24dc54688f311ee23ec4a3892512ca05641a68cc71316242c4d38cbf011e0bf420484311983219455c4cbf800629d4046876d049532d611a8407156a1d9411f8aad19462a743c58ab119631fcc3ad44078eee32d45564005855608d409381a501d6018c53e802d0052000453a800501ea2a446588ab5080e09f44b4896b12162404533898d194a2a540ac84c1128e0e8c2e488f308d212944918abd011e0bfc4504ca5994e331c5464407846a2a4465f82f1194e2a340318a7d000229d4203808f124623cc4a38159069a32946608ccb8812330e48589a6880f172426084071529130666183a2880f17246648a99098212fc6538a8d069a33045348406999329fc53b83dd0742126424b80a2998729fc53b84a30942028a002c2ab046a049c0d280eb00c600b4014800114ea00145488101126624d447988f7128e24940ac8875156a329c5468cc7131a24044b58cc304f9331e1a68cc5805a00ac1b84cc3846a329c546834d14fa29d4178808f194a33044858407197f11a425f83a107ba2a62652c31b038e1094260843115322ae41ee88d109f5101e18d81c7134e299c204842509822a641ee840709f500165508235024e069453e802f0052001453a8387047e08ec5568cb1156a328c54e8ca91202275c6524ca9805a00ac4c6897186e232b2203c8c511b62af455887e9114110162b6836b920e2772155c23505ee32a44b8823f0eda2a440d282ab080a101c09380eb005a00ac014827d12d624044c6836a997b14ec32085d70e8925c665481a505ee01940018a7512e232f265cc9fd14a629b24b8caad046a049c07a8aa112e232d455a8ca30f0a2a7265ac7650f1a2a74657c54d0ebd25c65508aad14fa00bc0168029000a29d413e8971120e27746578a9d194b32942b6808f0a8227464928a5113a132be6518cb49953069417b82ab080a101c11a812701d601940318a7d0006000453a826f1952056c6578a9119722a8465f8cc1121627e46618cb7811e32dc4914cc38c4e1af429d8640998300b4015898b06d70dac5468ca7196932ae1e88caa997f0bdc032800314ea32f61258cb712c132ee296875e99730bdc0328003000229d431d8101126632de4798977055932be0d282f704de08d409380f5047e32bc65ac877156932ce31086389963049c43b4caf95422ab41558405080e29f4017802d005600a40028a7519462a74658808f124a23dc4e88541195e15b2658c02d00563294657c9d7120226341b58cad90ce2a32652c02f00523292655c45b09f532a617b8065000625ee4a588fb12f60ab2653c3d7073d32962b685cb0ae1328e2a687950ebd0aae0328063000600040ac82ab1296328651a897a993f0d34218836c993b0d2c1d4823f06e21d2c64dc98b193329a45124c978a421ce264ac71d0e6d32362f48c8c99270af43de4c9184a21e5c3af4c8f8fe61ef2646c3170145322e46088ac991316fc3444c879002321645d88ac990703ec07c8c3299032674515ca43145531fe0b7868498fb241450f4c7b81ea0e3263cc23f071531de63389f898eb14dc5e74c7391561072638c901131a0dba637c8bb18db1fd44574c6b91e60354634c8f10021319e48589ec989300441108c4898cb129c2114c6388aa3112630c7b70f7a0ba42df807e98bf199432b4c5d8626084262dc86517f53166406880b0145315e4918c5580da245e479891698a723bc06a88ed91da0042628c5a70f75313e06a8c4d81b6312e0088c4980da23b452a8914988f29a44cb4c458fb21f5c03f4c438b4a1b9c3414c41888e107261fc481114130f63e08c3b8876224261cc54d0ca530de2908bce986b16842884c3384860914618c011011e23c452b8922985f248c0474c2d9206297a615c86f10e61dbc1d98bc29853043432b4c278ef621c2612c055053d308e1d9887298431dbc4374c1f970a1dbc5c34c1d877e2e4260dcb9118330f245af4c17982a2e441df8b76982b0eb41d98b7a9827304c6008767180d304e3b4877b17fd) (q (ReplayFast.packedGroup 6 0x241c4fa8d491aef341c5544d7581d62a84016802b1a0e2aa443388651a922a3455c89f50876241c4c983749ae711dc1ce8a909a0b2a6446e88d11a0a2aa26b8c16f084525ce48489729adf0f746aa4d6d8fda227a4b6ca5312d935ae533890b1ad3286439c4d6780062ad2656c3ab195905662a68656800303ac0ac80f5152200046b38ab4880f00bc01684069acf21cc1e683c515122a3466d8d6584ae2ab46b1c76910dd34263ed885a8fbb1f6c3ee4401893633ba001c3cb10e50006001815901ea2a44075800108d2343c54684011a122a62689cc2d131d1006234814d077a356c21284011a25357661689f0800303ac0d2800302b203d45488001074a354454c8947152a100c4858a4510ce2a341e0834d15120e7c12b861f155a1c744314cc78fc632ce38e874494eb1c743a5440393da347a1c2c71d0fc61d9c3a34001829a00ac0148131127624044c68867151a356c2128001070a2af2000c029005604c44338a8d1ab624ec480898d005a000454c83dd128e2a542018370928f123c1ce48f784ae1d6a1c2c385152a100c4b84385894a1072000c029005604c449c890b14ce24f448189bd00021332031c6b5114500060318a7d000229d445188a10d8e1afc17a892282b306940758063000229d41c2837b020224cc49a88f311ee251c492815b198e056453f8a7714fa29d443983cd078a0f2c5448a8d1532336c12b825319de2ab424d8499157a028c2e4808f0fde2284533890b13da32ca681c6eb101e22b20acc4691aba000403181a514ea0dec080893311e6251c0ac840108d22a8400180eb1ab62a34677839d153221dc1e98d030eca2a2455e87770f1a34545568a9d15621fec6b0c54d0eb1357e12b8cda9abb0e941ce4d5b805a00ac014813106ea3566698893a9aaf08d41d14cc7956a018c0d2800114ea0e141bd8101126623cc4a3815b02b22a8400180eb198e0e946aa865f0d1a2aa26aaca7f14ee195432b839f073a070c2f38d538626028a6a8c3bd1959319e6338a66998f00ac0148131127624044c68cc7195932a62968744870f34c44dd438580062a441c3837f070a32a40024d4b8e06173e2e7889e995300ac01481311276240465449af935e110a698ca5d13190e1e001802b005234c41c08387026224ec480898d1a95353e32e86549a9b17ec5584d4b92e200126a4ccb3154a351e367865492e300b401589709a8b275c50dca5d14351f763ee807e92d3311c4b44d31800634c26a1cab51a830ee44394941942e2502698cd3107560ee469ccd39151910162028a709a6300bc0158029026224e449d890b1202265c4f78d309a7f1b644584d3d8a9a196269dc99714d226e24a2ca55128934e64338ab49a6f070c25b4d359146175c4504d318716328e43086389247023c0ad8923024f295c4a34003834a049c0018ca31a622aa44398d07156934ce3e08767192934ae695898a9a63018c53e80010df607644a688ef128a05644398ab51a622ae40168d2110ce327c5464d31805a00ac4348a8d069a349a697c6410baa227a696c7e9113d34ae4858a67114534a61a184f89a4f34841b84d258da233ca651c003024e00b40158ca3156a219455c8867151a348e690843b06e934864c9890713ea347a68ec02d005610ec1ba898b131a34744c74d1f805e00ac6884d1d921624044818a671376297c45084c71036224268dc6dd1a2d346630688569a2f202c4564d158f1221d2689c41d1529344630f86389a1f0f5c1ce4d0d932209e44b7c90512dd342e431898b14d2291267dc6e119e716943454c59889a1072001c00308d22a840758cfb19e62a6462c8a911a130f741ce4c5988d2049c0d2814d01d6018c53e8001070a316455e848102b22514477894d03b2341e4328d058d3a2ae2680c98b1216299c44f4c59838e00b40158c59154a219c6808a8c99e72a8407581d31552340c6798abc9a070694031800114ea11c423b81590202251c52b893299f7049c0024c5994fe29dc37181c518b222da52dca5d14b5000e6518ab50006049c0d28063000229d467d8101126623cc4a3815902b600b40158867151a0d34680c3711326241c4fa8cb299cb0f746724cff84ae0e7a659c02f005632ca67ec8d911421f8c5584cfb995a33e6016802b06960dc41c58cf7988e262a67ac901144d33ce32f8cea99e31aac32a4cef87a20e72676c6150e3133ae36c865499cb126c1ce4cc98dca196a4b2c34309f500164398ab4800703ac002800301ea2a44544823512ca328e0938872932b1fd44564965956a24c61f0839e91f7169c345474192122652001c005151208d409381a501d6018c001800114ea1d045488101126624dc66d88f311f62a344a3896502b2091c1a682fd05ee21cc55a8cc71316242c4d38cc90812109c54c474192622a840028a89024e03ac1c3838910e62ad43b28235023e29fc53b80270e822ab46518059153a1df45588ce51552074c54c8ce987e6339e1a182a099cb29fc53b865f0ebe1d6c32a85550ffe1b6c0514741805a00ac3a0886710ca2a3455c876b06e22a744c586631216195453386ab114e1a7455e86d91551338e4c58cdf9216299c4504cb588ba01fa498c005151208d409381a501d6018c53e8003000229d465a8a91020224c4499893711de23cc47d894d128e25940ac824705fa0bdc66d8a8d069a) (ReplayFast.packedGroup 6 0x394e62389ec9ca30e34641838a924b24940474e4f8fea22ca655c3cb07720f1458d8b1319562c3a726c8051159392e45d89949c931d944374e478fc2215a6dbc3cd1b6e2c2a722c775165d390e45f8d86942b285c50a4e41857a108a71fc68b0f66108a71ec7f511d538ee1ee84f89c732c2c6d38b2e9c6b02d40598e349c6f35dc5064e358fea2162719ca650e820db2718c82514cf299c717ca69147538b640987b4962f123c58b4e2b8f0e21ba714c34b06d9389e41387e1115d35fe10f8c94932f35fc4cb4e25843e1ce2711c86f166d38863bd886e9c3f09a44134e1d8f7e1cd24e8c9d1011d386e06c83709c3308fc3a34cf5847e218c3a38cf5148d385e23b8d7d1c2b0e2c709ca6d1337294c4cd4e1194da383e5298a289c1b087c1b68ccf192d382e1d688729c1304341ed81489c0f1f843da4e05821a0522655c0b3016232aa6d7cdaf10dd27e629689f89c072804700ca17133d37fe4fd8a5d148d37f611f8b0a9bf72c1c6fcc86f10e61d941e68b0b1b6e358c5974df790ca2cec21d821f06e935d610f8d749beb14b42c44df390ce2c3a6f8c865166d241e4838a010c8937be40288ae9bdb219c59b4deb81ea19126f4cde306dd379e19588269bcb02cc05783e11b49378e6bb898a9bc31f8445641cb83961c0a6dbc0b3015e0e941dc8db69bbf1da443a4ddd84ba1d8a4e0c0b3015e1d943c182a31615242648489c09bb71ad444f4dd986a60e32616cc2d1439375e2fd88249bab17ec4174dd387a213ea6e8c3a510e5373e28f87349b9b03d46e5c46b0719372634f8dc78c4618946254dc5932e29a449c45638c8e158c0964c69839e035c09548f194ae23c2479c8f30a3631a262bcc57011d370e69085669b830d2c1c64dbf81ae0dba688c0d91a2136f621384c89b77095c1d14915922a01b26d7c0b501661d943bd8dae9b731aac38b4db78542095c5894db58a421cd26d9ccd90e6923be289858a91db23bc4764db18a6e19026d7c85b166536b606c836e93c329544f044638a1a16f4294446188c601e42304dab8e3a1fcc6004da986e20dcc1d2842509f5369e1ec8da584ae0a8265ac45f1969368e3ff825b0eb536861ec839a9b3f07ac38a4d9d915a22c424f8c8c99d715546754d9b9b362f3c32f8bca9b37198c3348bdc9b331ffc42c4d978ece2f7a6cac78517b1364e1e0804d026136466c78bd10f0a2db26c7c76b0eda2d926c6c6550aee196a6c5c1b3037e13da45ac49d100622d26c4c8010c1621626c3c49b1161360e1f881ed029135ce335871899f3152c3ac498d99f226326aac7f30eb135363c8875a9a730d0c2794d27877e21ca68ec85b06162142683c2271a0b093414f49db9486276a67ec6d70a921962675c7fd0eb1287e11a8762934f14b43b1490b8902018a482c2350eb5000655a89a719fa34146b98a1f120a27cc0008d1f1541240611a839e800303ac6828001150a24041d28d07155235cc50c890b14ce355432a8ceb15221aac55e837f114524063b2802f005219bc3368667153a2aa455089011a3d27e648589f90c8134161d280011b0e2a1267ec9a7156a34e468283a501d60e9c1dd8a91151221941ce839f157211a412b8aad0d3a2aa446c88c315622af461e8cfd13df32ec52c49a7956a269c0008a8510ce2a3468e8aa11a4e27bc6a68a989ae7219455c8765005e00b46b94d4d81d600b401588651a3e2ae44fa890713260dc464f834b152a251c54849ef9a4e360c6c3490193de27cc480890513ae287c6a685709b071d94017802d0056219455c843b1b060dd26c3c88b1a0e19b45544d2787c62a441a5802d0056349a6c2c7f5191534764338a8d00022a14075802f005a00ac3338d1d1aaa222c54888650eca0d2c55c83711b0726444828a1f1ae7359c39e87c1156134760008a850cce219c54680eb005a00ac1f183f515222a641a583711316242c53386551a0e1aac5548ceb1afa2af24d3cab510ce2a3407589a71a0e2aa446e88cf11b2230c54c8ab915622af468e84691ae533e652e896a934f219c5468001150a00b401583e307ea0fdc4438a9115322a241a5837113162634485890114ce25ac4dd89a7157a11dc67c88a1046a08fc3f0875b1559269e016802911822ac41958273071222e44d384c69b031ad46be4d4d9ace35326bfca69143135f623b88a29af732e43204d7994a627f263bcc770c8135de53489f89aeb0cac13e4d6f993228626b3c7650f1e101c5564d65838e05226a8c08f091626ce4938a351365350e29b8744995b1034002c7bf054a1eda000c001156a24ac00249a788762ae2495c3c510e500160008ab512562a444d38a9901d62a341e8839f000a0f346b28a88800b000400249a78002359a2e7c5cd0b9d25c61f28d2892cb0f944b2492b8002350a47fca0b0807023c47f892a800303ac0008cad01ea2a444b883a51aa22a644a38a950806242c4d38867151a21941a6839d157211a4691c431081534865128a6913a925c665680f501d625c2666c61f199925c65488867151a348c54c83dd128e2a541a68d2112e1348e4338a8d005a00ac4328d231571352648089ef0c7132b655080eb1a9235bc1d28d55195a2a42669c02f005217ec3b88cd29a932a846a48d6f8cbe35da481c98f0816240c4d54d49954203ac016802b1aea2a644338d6f151a2a441a583711326))) (q (q (ReplayFast.packedGroup 6 0x285e579802494132b3c0124a0595b60092500caeb0049278e563802493972b1401240998132009204bc097004901260248024808f011c01240438086009201cc039004926de53b80248137026c0124045808a0092036c9b700d9023e504808e8023282400849539412254a489ca091225246e51a891a91fb28d447e48f9946a23e247aca5111e9256e528895a926b294449a491194a224424e4ca571409271e52b89e292ef295c4bb495994ae25624baca5512e9257e52a895e92ff294c4bf492d94a624b24e1ca5d148d142652e85088187297406149a994ba26a24aaca6912a9249e53489268413270c104491f9386247a4d6c9c31359250e4e189429253285c49449c5942e2802181ca4306050b5652182d490c7293c4314981949a218a4bfca4910c525565228862925f292c4314509938e1422496c9c90a1124a64e58508924f2714284430393020c0a16ac97f05a908264aa8208818724b4061491f925e030a047c929011d246e493808e80db247c0364919923201b247ec91b00d9004647e801091f323e400848f591ea0042246c7e3091938363c28e0c9d1f1c747474c83807a320a619c03f18653d764398bf89b6b1dc46da4f5b878a21d26fbc3bb1bed36760248d9c98d30ef46344efb87ee3bea753c0491d4d3bb61fb8eec9d470f6c7514d7f8eda35fa45ac8c91169367e46b8d9e81ff00f407f433181560cc2197c0ab065d0cce055833283ab02a40ea41d9815207620ebc0a903ad0cb6055832c844700b41114101807a040207ec03d01f9092601f8248848f00fc123424b807e092a29ec0410a79150602085408a7f010429f45fd815a17f2028c02900a1013e014804e8c0302b430045ff815a17fa029c02900a53bde16c8ef69eab02cc7aa4ea1816a3a826f2c7971bc9187605a861c8ab701242ad45578092155a2acc0490ab1149e01b852680b7010c02d4617816a185a30dc0b50c35186605a861881cb00cc07240e78066039a1a3c0b3068d0d16059834483df02c40f741f5816207d202bc04300ad0166021805883e302c40f84c8d8092323208bc045022d046602281188237011408d4261808e098208ec045023903a601980e8869302cc1a44233806a08ca0f9c0b103e50996023826484c7011c1314529806e14a2295c0370a5508c601a8230845f00d4117422d806a08b276ec0b11db93be60198ef888c700dc2314f598cbe194a7abc85f06aa088c39b4f5585ae0d227a9c1d3077a13227a8c07d08cd3d3e02a81489e9b180c2c44f4b8aaa1d8a7a4c7170e2207b433a4f4794ce22827a2c1e709f53d0e2f585dd10b13d0642985df10b53cfe2af88249e7b1e044374f3b8b4a1a0a79cc5a5100e1ed279bc0550b1d3cd61d58c7a9e6701540a54f318f621a22797c36d131f294c4c74f2d831a13d2795c1bd08393ca630987169e4f033c0954f258fa61f5403f4f23856a106a490c921011d3c8636988b09e3f1aac4584f1d8dbe22c278dc6ab0bde1c0a78cc30105fe0e2a78bc4891e2b1aec4514f1383120dba48ec06d14122472788c6bf0c4e1902386c70d10b53c3e42985c310b13c360db84f89e17296c4fd4389871204aa784cec910493c1e0f584f69e0b1b3c32948f191e20042781c3a510e13c06196891780da245c4c24eff8576106a77ec3b910e927f652989fd0c893bee3d0866f11153be6063818f01cd3bde10682309deb01540a04ef3841e106a778c52d0eb13bbe53388269ddb015433781489dd7152c40387589dd3201445b4ee78fc222da772c7e10eb126ce12187250e8d12363f287e7011e26cc2464ee38f42198c4454ee1857a106a76fc6e3116d3b5e2968ed69dbb06c40c681f09db7071c3814ed9831a107276bc5ef0b113b5621288909da71f044484e2f8f823b2a512ce2f14493b463d0888a9d9f237c30a88589d9b17bc2c74ecb904e3b264488ec794b628f2762c4230836064463049cd94aa2732761c257073528a65298a290e8d3b063bf8de69d7f0d4c240840a9d7b30fc4508ebb88e22e42259c25d074512c6259809d09613ae63ba886e9d6f122475ac6c911453ace7188c3e9d6303d43234eaf90be3ab670088a09d5728a45298a6d11413aa65b58bf717fa2eb41958471098d3a9e2518c8c9d4b1acc38185cb0c813a8e24c810907393a862e186169d3f0ebc1a98e9d88d60e2a523ca4710c535166a2856c9d0b08fc74287449aa7011c6a94e9b9006129c4574e998672200c42c4e97895a22c274ac34d06962e3a748c21f1d2235fa749cafb0145248652a89209d23333c1b64e8f8e8a35bc39a4dff90c637fc3204e8d811e03f44938a35126d3a2e1a6836c9d1312941d14e879cde1902742cc8107153a0e45c88ac9d030cac4174e7b8ece1cd24f8ca5313e128765298a1c927b294c49e4e019cf629ba4eece0113b939fe2648d3b0719389638e876d1c49276652989d89cfb297c4cd838c9343270c4d04e7b94561d1273cc46909ed36d638e87c11b6939de3f087b69ceb22ec3fd88ac9ce714dc738c6410e8a39be51589fe9bfb1d943ce8dfc9cdb1d9c6638e11114539ae3f988549cd309443ad4e678fc22282732c4690735398e537882d1483290c5204dfd9bfa1d1a730c5371cbf17ec2b34cd79c6e19024fac9f519ae0dba72ec4711141396e3c088769cb31f8c29b8e579af6227a72ace030719) (ReplayFast.packedGroup 6 0x87c82688a311421aac35c86bb20a541660a68684a0af217464b505585ea0bfc13a5053966a2be455a834d0d3e1a6c342814d20a2262c661840b082210b417d8c56a0a32cd457c8ab51fc23a2c8088425185e22643f5904f8fa2301a826cb3515f22cdc55b8ab5069a29b45358a1d131e3e7c1b8885d0c3e18d406c8be30e722d5c3b2877f0f0a1db46038bd5209a3002825c8f911ea252c492815b20954136332854d1eda1d7c3298ceb0ffe1b9400d9022a0970bec2085049884a05342055047a02230ba820c8652082219481f8471084e411c7fb8adb1a6226ec3e88fe8a08f0d3423884271ea619e4432903f208622843f090470d6a1ae435d86ab20923a2c4c58d31198626ec20584090992131c0a6817905f602a418d832b064a21cc6038ab515f22d5c5f18fa110ae24845cf89150d1604342d585d91b1a185a824c865043e40fa7d0c34d15f22cd47d0898b188e330c1c68f19017a102a7d0c34d20520dbc06a8af9166a3c6482489989e330e3478c8fa101fd41264d4840b12461022823c6792086228c822c4712081410e813904190e62f12813ca6d131e3f84814834d14e6242453589a908e2109c81684c708161024745836f063e409a81fc87316e140f606a8638a077148439e50398fc62f0281bc3f507ba2d12137c26f122940d633185909ea703647a99033870e0dba818c2b30f6d40be30f8644a05b109c0e684c8a057187c4bf5029869a10bc789502781aa07ec4bd4f9794e6242453589a914da263c1a68471084e102c204836f098e02ec0ad82ef1f2d40960db84f6a047007400c8046a04301342b8501f8f8617e4412501d843e1cf2491c2fb12453ede5ae8b8b10ca3eda80dcbf91f162daa80cc54d0f22355280bc9ad14e5405643290139f16303a7cfc21f1f3d404634f869b18a93f861a68fe0a01f0dc4806c85d0c6a1ce2805c68d17e140263f18c3e927f276c49f4cf799ee2b6a803c86517dd40167f28b56a007188c31288eca0031ce431a83709fff04340a24ffd81b22d027fdc62f11e93fe61e488709fef1e0c4384a338f9e01b45194ff589fe15027f9cf8d10e13fc65968af118ad3fbe08686549fdb18b44e14feb847a08e46184fe996e23f446034fe78656131a7f2c3db1fc704341ce4fe1885a3f7e10d836c9fbb09f413d81f904953f6e195882c9fb33e2c6064fd79972227a7eac90914e5384e3798481075208fc7098f869fa70d4c1d7838a9fa30cac1dd84c69f9f12041c64fcd93863f2e535889e9f9317a42ab4fc78bb6185a7e2c4850906315a7e1c3531f4d3f06075839c9f7f055c6254fbd885a24627ddc5fb0add27460208483113e17544e8853e9f7302b40548702964f2c9c00e8019003628027dbcf9317113ed63468fb396d23e2c5f74fb193162b6a562c32b15893e561a689c298b7316c7ca4faf91ea25227d6c4831d193e8649a892498b7316c7d04fab90ca2dca7d4c6f31f4f270c5354c5b8d1a316a7d2c1d511fa25427d1c86517c93e864328bf09f3f0d3469889c306e23a2c38f872101b6035421688ed0d3624527cecb810d5a2dfa7cacf951f372fe47ccc68d17dd34ae2388d2b15b53e5e0938c2e9f2b3e4c5b5868d16d13e4e3c1886e9f2321cc7c7cf8f07920efc5ae4f8f96c60f0c5bd4f8d9f1a0edc1e18b769f1b2d741d68b5e9f170f0c4394adb884e2b6a7c4cf891f162fa435f8bdc9f171abc35a8bda9f132ff45f386ad17e53e1e1a9838a9f0b17742f3858e9f0711ac21584c69f030af476245818b02160c42a4f7f9efe2d7c1e68b449eff0ee41db8b409efb06f40b94f7b836e07c27bcc311062a08427bbc25b0ec53dd65cf8bb30de6303a7b9c2bd1e4a1eda7b8cf250f693dbe05085e30f7a2b2c15f4f6d8f221d627b5c5e70bc614427b4c049008a195a08dc1c102353d8e75d8f629ecf11c42408b909d77228c3798eba9ecb06f40b84f63974a35f45c746f38902228a377c6f3013e1bba7b0c09b012e1bda7afc83710821ed27abc1c102313d560e0811c9def02bc02d4e919d222d7c1d88b409d230f1c1d78b44998f007c18682bf00e2006262ccadf16ed2c0e5a780f5172d2bfe089839c95f70d1c1718af785ae1eda579ca010d1e292a577c4310f822b7c689889095d701ec0b84ae78092011c3b1463f8c7e0e3a571c7b515961f7a116c20d04592b7e10f8c9e95b70d341dd8ad7843e0db2569c46b075e131a567c5a70a212b2e3da82dd0f792b1e0e983c7099d08b616c822c958b0d4c23583af047e0e2c553cd3b098d2a0e10e8c9494f70d2c7ab4a778eda3a42534c767198d0096559802494a72a8c5294a5195362942527ca93149d293655d8a4c94972aac5254a49956e2922523cabf148d291654f8a4494872a3c5214a35950e28d250bcaaf142d28265458a08940b2a5c5024a01954e280252ec48f18b1028e54180a293c72a0c4f149cb9502272a021c031008500e653c8038936f009c4db4a57806a3bda52ac3051ea9016e018805a80af00c402b405980620162028c0a700a1013e053804e80a7029c029405180760142027c03b009d014e01d8052814729ec051401d803a028a00dc01b0145006600c80a2804b2bdc0124a5395ce0092528cadf0049293e56b8024949b2bfc0124a4b95de0092524cafb0049291e5818024948b2b8c0124a4395a6009251acacb0049)) (q (ReplayFast.packedGroup 6 0x18e283fc431069a0dbc4c98941177e0f745948aa915de1f345fb8c55129e07646c98bcf1b3641f63cd888a9a5f2dac5958b2915522bb42188adf13161d046bb8cbb14ca224435286a70f9a2454490906317ba187c3638d2ea0f71b1c6bd8d6ca0f308648335077931e2b7a62dcc5b20eb1a745b550739fc62d9a62dc69d18b53ede156840e86cf0d9c7db50718a4215b2837c7911ac14146828839ea0db153432d506b8a9a1d8a479d06912aa1ce41ac88f2a0d31c8438f88f09db71ad4817436786ce3b6c5fd4fbd8776109c238834d1316264c6988cc3197633844dd840b0812228445184c9098e06a417d85d702f20c944908c2f0806253448a81271416075c0ad86cb01b218ac2da86389db72dac4328c5b9f162fe21b3c34d18b63ef45b98c1106ce2d641e08edb178e11c482f4edb843e3b6a833c6230c4a23c276dc0d9069a0f044958c0d1db60dbc4c98941131632ec4c8896f20ce018c4518be50d561bfc6c9812b17ae03ac3318654820302f4080506787822cec55d83ff08d212045d083dd07360e7411a80eb0256071c27a84f906360b84183827508ca1db40c88c030d121a1412e81c10bc6408a800c993128226444ed80d9009a14846c987010ae13b6e10f842d084a03641e08ab916722bf41a683711322262c4c9896f1976285476d8063114622845f286bb0d721f8482387ef0fd60bd417f8c03181209cc3c7804d1ac22f5a76dcab916722bf423484850902120c5d0904707ba1ae42e78edb09e93eb610782be86cf2dcc59d8ab915fa0d3433c9001074a0ea41e183bb174230345e3836720c63a8c5f2821f0d6a187c7d6806314da29ac4c78d7912fe26a41b986450e421c7c20580db01aa23d40d2894902b53eb630f8b3b15722aec59c8afd069a11a4242848307360e74075864513f634c44e183730e421c7438f80d511e2300c8338c2e9a9712147d6436796e640041e18c0d07522e841dd8bc7074a2cec55c8abb16722bf41a68425085a0d9c8318ea317ca1ad430f8d4b00c629b44f88d7912fe18e432086450e3a1c7c808852101d6300c4e7853f073e419e12f904b84ba17248114d4b8c3e1ad42348485090613d41ce81c701d619144e28d7714e228346a59046a0032dcc1a68873181a40045e3847115b640564c58d311976018c4518be50d56199c32a8cf1021a2e82800cb73043e40548008e8aa02b2dcc4398c0d07ea0d344c58d31197640545f2861f2096018a80ac3f51676199c80a906319e22e82800cb7310e630341fa8b3b15722ce457e834d2002412c8328be50cce418c5d08f9f19e32664535838d114603ac678506580c63e7c535506387ea199c830888aa0972ae459c8afd08d2120480a8ba117ca0e7435a80eb1f3e27ec32250018cf22dcc4398c0d085e0fd459d8ab916722bf41a6885d0c3e188c3128be50cce222c3b2901520c22e848258a1913164002825cc47198632ec1c588a311423c5c11b86b920954186751810d0caa195c1ce839f0dc21d5424b801b04c5405623484811fc62e827decc5b1f7a405282fc4271ea540fe30f8be6a02b40545ba5005979211ac5d14fe592aa286439b4fbd90ca40147de8b711f1a0f145a08fe5207e228c5368d7910de358c3b287810ef62db45b28b6f20a62d9c30f86410a5a3552829c10d02b140fe1e28b410d561ad45b3810d0caa199479e8b649fcb0f145a083a5069a11a41ce839b01d604340828b670d6a187c32289fb138a270c538871d10de227c5b687650f021f8412e875916ca151c5044fbda00a0e9443283a907860eec1e08bc520a62e7c5ab821f207e228c5368b37156e3ef45f1810d1fca418424b84990fc20e7c82f9051a0ba097432d86e120453ef64518a6b135229b46bc8b57166a2be459b8ab7156a2e7c1a683ff0c3e19144bf864101d61c8438e871f1802418c82881a501ee102c47a869f0d363ef2831c2ed1d460e7c12e9023100e3dbc79d505194da25fc38f871d13e22cd457c8b37173e414482784970932172474950619c1e27c450e810d1fca418477b8bd50a421e1464b873d10ba1efc31c8899019a134c0a050618cca056432b8c010a5a1db465941598cca056281fcb37156e1aac35a903f17c6125c24c810d0cb632341cf905d20bf098c00d820f0b4a1ef282ec25d0aaa408a829cb57166e2adc5cf834d07fe11a481f9051113e1f84751839d073603ac086810517c6187c32289fb13861c74600825d04be011481185a71ede1a0a828ca6d1af22e7c5ab903f1fca2f8c7e0c61f1f821912827c403124a274c49a80fd01aa14fc820c5210c7140fe35a8fe317c540164329041207e21cc802504d814e02ac13e5005a0a611a4242848109062cdc55b821f209a413c44f87e1200a1fa460387d10f6a167c65a8898a00b087c826904f113e2cd457c8ab5069a19e40478925185e259c51b90511322262c4c9896f19c2401430f89550e421c7c47a901101aa416a802ccc3166a2be46178127011e28dc4b38925173e2ad41a68be3200a411c034842d20b6188c312815b11ea0aa4207505b8c722554390871d0e4e092c3f8832704e9413e5cf8b3515f22cdc55b8ab5069a1aac35c86b5011e2f8c4b3905b1322262c63e896f1986411c21686850d06053420782c305520b1c6bf859f049632d413a88990efe413a82dc34d06e2401606c9004a0a7) (ReplayFast.packedGroup 6 0x3e7e59a8af9156a3e7c535426f96e219e482188d5180e0d348688b5716e219e4813904314da263c8148fe1166a2cdc55b8ab514e228546bc899b069a09bc5ea85fb20221c0c4a781d5033612140cf838d173e0f6c8178be31fc6043424b905084df2d5c5368b3515f22ad44cd8a6b069a09bc5f18f9f8c3e3e7a045c94f139e022c29f50d194da263c06c90cf843e0dc27e7cfcf1f162dca7e7cf8b10de21cc7c788d50ef62dba137c15920a63f3a045ca71142a29b46bc808b04dd3f3e0758fcf173d43362fd81850e05432e2408c7aa18f08d44d350c5809a15b2861c1bd0d11423e0ea905b92362542822c5b10e053fd612f87629f7709641cd4fb5935226ea7d9c825105a0b341964fa1809a15bc7fa85709e4f010401d8fbb15c1335e793840e8203040480d49d189023fbc5cc4923869a0dbc205840901aa06a4491481d9fc62f72080c1011f690b563578fb2820303f408088a308e20b545b98b7116c61a7c46a8b6f1256227c3f18b6d0de62d7c58488a30906121456687e9123625442388b630fc211a45a081d507b63f8c5b3861f10de1d9440e87590e0614b466b42d593a20f0445184710906121444f86f30cf20d3434f80d91256303455a8af9166a2f1446a8c070fd21f8c6178925011e049c8088963146e10b410d83271fc226444c5899312de330c6708fa1081e0b540ad88170016423a7d0caf9156a0aa4833905a93a3227c451847109061214379834d0d3e3e2c6068ab515f22cd45cf8b57178a235460387e9185e246c8088951218a10b410d81d517c6187c4e8837301aa352c32289fb20d2270a4e8c89f0fc6228c242898b132635dc4aa8a150c821c0c28385fb13a10406355810116e21a1477c8fa112562d027d0c6b516ce1aac4398f8f218e3e32080c1011f41240e2dc8c548203430c1e086b90d761aac33c834d1256303455a8af90d0a053408088a120be2f1446a8c070fd630bc808842d12063f82080c92b15f22ad434d869f07821bf435c889d217e411480888d5085a3f8460389911316264c1938a4119862504080882aa18f043432a86651dee431a7d0c6792192430c35a86b90d763e2c6068ab515f22e7c24083a9187e3e84213842d178a404446a8c2f0fd6301a864c6ff0d6a1aac7c5834d16ae2f8c08686850caa053477c86651dee43148638bc5084e102c66189b907761322863c10d07b6050426f8fe2a18b11a42388fe307b62f126dfc34d085e36fa82fc34d20bd430e7c58b3486cf3e2c5ab40fd86ce03f485d50c1886622441638408a17f12142418c2e95071f3454150bd86a63f3a85dc69d170542e62dd8616a16f074c26450b5961e006400e801b148542ce61787cb18a942c634e90b281fb03f41b390b121671a4c5f450b18d3a0d9a857c9ef114506960d280bd02b542b638e876d0e7142ae0d39088a1530be4156498d84363f84166898d04f9429e00d8a08a14b3f8c37286e1092e3a4a851c01b1491332e1a68ccaa14307ec16282aca13f30b4448509d817218ac3224d5b98aa356c617509b913e35b43f08c010f22214c3ad87b7060e0d0412e82be9f4b253c61781d50be317c43814f27842a0ab26adc6b90b9e1a847d287028203120c2408485069a1ae435a86ff123630bc6ad894b126e3154163840f02b604047935099821a051a84bc993128204b284ac2151895424e31580bd0c894246101824aa11f092c13a5089869a3f841b788fd01761cae4a5815a81fb0d9c07e82a78d3a2ff2137c1d51d4903f61a68367086203f434e8aa916522cac5b5901b054e022439583a907760f045cc8bbf16a2418c5ee861f0d9209bc451472b8e56228c83b8a6c8e570d3421881a9211e102a153d01b16d62cac5948aa90cf20d34218908905da1cac1d483bb07822e645df8b51212222845358a5b1352224420584090d4a1a9c3df82a5054e23f4628894b0f6e056c3dd80b70bca292c751801aa1230bb45958aab069a10c43f087eb0fde0bec5fb8bf508121e3c3ac875b135a097453288911d461efc81185db10a11cae5948aa9069a10c4848872b114142461a6843105f61024847d0771355422680d8b6b16562ca45548aed0cf20d34218908907520eec1e08b99177e2d448318bdd0c3e423c137ca6d14d625fc52d89a91122102435286a7040e0b1c137508f95da2aa459484311a6a246c0478921129625f484688910d4a1a9c3e68914a11b0d3452f8a59131e25fc661840b0812081c15680690436056c845c0d506e542261a68431211234d4395ca6d14d6263c4d490291fc2102c352872b128a2452844c34d0862246c490894b2112224435286a7122a332e7f082c71996262a844c34d14be29644c78cc30e56102a843c3c31eb939de1528e76a10b036c1b950838cce3fba62dcadd20c62b92395c34d20520dbc06a815a81fb0d9c23484850902120c2388c5b0d3a2cac5b58b99177e1cac1e08b5120c603f2499ca2b125d03f65ee861f17322ca45548aed069a10c410f86a50d4e420c52f898f1af225fc1b987210e3e03544788933185e03f43638644a1072d445df83dd16562aac5948aa915da22443e68915124217241ce839b1d46041437b86830b4e011412c801aa10319bc83fc795111534be38e8e0c8e572efc5b5834d086234bc5a880d906de262c4c9874119c2299444886a50d4e41fc30f89550e56)))) (q (q (ReplayFast.packedGroup 6 0x43767c58c06a1b707fc15650d981b218e286bc65d18713fa65e284271fd1435646b90d3981a3024867c3c31a2943263a2885d0c81398e3f583211cc5430e3518fc4a16f10cc70fc7c9112104061c287c11c3e325207ec0fd020242ea855c921124a260c4b18fdd214b0cc4166909188662242846c86f171128e651c87f081fb04045c5886501f9398e73188a081fb04045c48b8b16ba03f48468f8f11aa2e1c3c4886ea11b04044398b88a11708fc7c3505f8f8a209a11cc72504721d1a809c3270f8a087413a90910e6d3f0623890b68203022c153808b182221940804ea99222246240ec641085b10b42b341018116404c5ba408b81fa022c0808b6b1d522fec40e88db1f822efa82dd05b03ad3f065548b2915da1a4c7de8ada903b040407e808b1d522fec2188b6b16522aa4576834d17ee207484388a31a6a22843f5904314be29644c78cc3081606a46178fc10c42417a843c43120cb29ac52d8ed2840f081c15649d1931e0dba40ec0fd0116040475488e717ee2fec5b5848117320f7440e86ab210e2d448468a5f211627444c7906517b9274633389d0a0cb2bb45548b29217e10c41a69064a1171aac845508d8d5612045cc843116522aa457688910d4a1a9c3e48fc52117420c3638bdca10f0f04577481d8202022c2408b9908d203f47548bfb08622dac5948aa915da0d3480d8fa516a2410c52f8a591976227c3f490bf103a2aa457690658c3e417e4bf9053843e422c834504388623b4a66bc91d12fa10c41a68cd6a03710c44c587411976299444f88910fd21a9435387c91f893aa65b58b2915da0d341ff88d1119a2efc238842707763aa44de89bb1372263c4d48cbb1fc23a2c2058409114632de69a88a1042a06a417d8cb6a02b296c4cc41018d3a04027e0c34d14b2330c20482fb0816297c4c78773011e246c617897d12964234312906702b608548424fa5878236b2689cd1306dd3e868278ae49f2f087c1b94e13931e36b266bcc9f2156335a700c7ed0a6a38046b6492394b633c2480c3270f92209a3b9c02b005a0dca216cd7713a90aa61de905e8203022c7d5808b069a03f44328afd167204045e38471084e0eec82f8b591a561abc35d86b90d6a2f9480a87730cce40a45d08f97187e33c44d489228203402c46d8c0915722ce457e810114da24f470782a90d561ad45f2842d17ae384c5ac877317420ea44804e1381b21bfc6c9442d91b6302433186530a5a15345348c02855329c450a8a6f148229ac4d48a6d1af2266c25d8ab916722bf41a68fa116b20fd421682a91dee2f5c2fd878b0d3620b4381869f06420c9c0e38c551f4a12140cf902f17ca199c0a4810d210e2e82154c3f51af2266c1a6866f1f820aa46018e13174239b438e852d1386187c6148be485530d343ca90431012201c80d82a917c9406e8298159214a2e82154cb3b15722aec59c8afd0c3e1904832852d07521d7c5d0825d05513f066bc846909022e847f18fc117c910b65ac8ab916722bf41a687e10fd21fac3f18c032036410c77b8bd70bf61a6c381869f038e423c0cf819d205e102c2088be5085a0a94333891d0f7a05244be85a7020e0ab40fb8a4ca0871e54827875917ca14b4813c61f0c81406e3f18c030fd61fa43f08b3915fa11a4242848112422e844a690c320862f5a7d0ca6d131e409a080c8db18122ae459c8afd069a040435d86b91f422d643b98ba109020ea461f90150fd63f848234fa18d6a2f9435c86bb11b6302459c8afd203622843f087eb0fc6100c60189d3209e2f5c2fd878b1f42275c6989026a09f1e546b0501b81b20f0435a8be50d721aac46d8c0915722ce457e834d113a42fc8278bd70bf61e2c80d504f8cc6194c10f852d0a9a0dc4601898d932228ac534410191b6302425d8ab916722bf41a688a30de6227c234848509062e8408087e10fd21f8c48d8c0312a2430c5eb898d16b23f8c5f2861f208628444f88d7912fe40bc3208507209d430e59d8abb0f2a1d643ad85470a96097412f8a4d2046043c1ce50a581d6421e1d4838ca0a3141c29f50438bf61c0c86681d4a04f03641e0834d219d406e80d878b0bf628fc4168327202126363c585fb009a0f0444f87e9217e263480dc98f13b23f3c28e9020931b1e2c2fd8a3f20220c9c4c6882e9fa3198c61c4fcf878236fc7f08c549f3f11c46b2c4271fa131ae23888a28ee71aac35a908317c90b56861868282030f744688ba08117022c080826e85533a8c811426f8d3a2fe2080c101210e2daa080c69d0117406c08080fd1f9e2dc4606826f074a0ea41dd83c1173e2f1446a808b21920b52045cc0701162d5c5e2834d180e30043f18a6d1c1e29ac3b98be30c3e1c744e1408b9f321cfc5ab8bc50cf20aa434f808a85532cdc8528f9e81172d5c59a8af9156a2dc45388a1514d626a45368d79131e0d345f1861f0c8240bc4e1850701d635940458127034a4044216821b081e0dcc1548c6a9acb15742fd8ef70ce23594381426f81fa3f3c7cc80fd02023f3c1a68b71181a29b413790d1166a2be455a890121922e7a7cfc10d07b62cdc55b8fe30cb63a8c1cf849720b9240635c86bb131e3f844cd834d09020e2c11d904684df2dc433c904311aa301c5368e0f069a09bc6008e130fc62e7c8688b570ee63e7c5f1477387b6301c5b88c010ee6043438e89010e8d) (q (ReplayFast.packedGroup 6 0x297c6a589fca1cf439c1935065a0ca228a844c2ad0d26022484450e7911a21aa872c96300763f7284ad0b71ffd3e5e218834d1f2d3ffe35386a51f893eae4d68a648a3b0f6c7ff4327864e14747d54fb78c72398e670898095770c8c26349c9877a36b228ec327069a03f455d851d10ca2bf459c8c09178e11c421383bb1f6d1e2e2ec86188a3b1aac1a684bb10ca302428e821f0efe1e2c5f286530a5a23fc5ac83c101b20dc44c889db145629a4601854d17ae24fe026907091ff237449f478b91ba12ec28e86ab0d921b1c35f878b0782398a3c5c61f11ba1dfc55c8b3915fa0d3437d878b1322262c4c98c7d197625544a090d121f61c8438f8c2f11e2272447f8e6396b224fe0f6871491ff035407788ff02551e2e3bf821f15722ce457e834d06e2440c06c8c2f217e2d640f691091cc5147655c8b3915fa1bec336865f0cd22d645f28bd70a06036436486c714da43ec617891b12a214744c989411b2606140ec451d8f1603641e090291f9e07642fb851d1b2624fc81048ff830a1aa2365c8ff0d952aee1938abb10ca30246668bc68a07013430f80d907820d344f8893d131e25fc31c812d06e236fc7f0851d0a0603bc84a50e38a1e17842ab50618e2a1c6c2ee8618999b0eec8754abb864e0d3407e8865043e2aec336865f0cd22d645f28ccd17ad2aee86f877f043e2ae459c8afd11ba0d3455d8a6d14d628744c78d7921a2418442e871f0e4243948718ef7074a0f041d48b59174207b40a48fe901d619145f25061843e2cec4e187390c3e188431a8be517e20dc41d283c10752222c5ac90611741439610f8ab916722bf438e871f0e42300c8718795074a222a55dcb3b157623741ff88a30de6227c2348ba10fc21f8c1ee8c030736097c870cafb09f213cc0f5846505b63182666c3c101b2148466650df90ca3022193c32721ab2dc4869ce2116dd433e36d86d720453dd60668638864f0c9c7ba90e9069a437a7dbd0e11fcd3dd619390d521ce434c77b80fd1eea433c8808be321da1eac5ea8521069a1e2c8808be3166a2be459b8ab7156a1aac8728bef0d8a188488386c3221626444c58c7d198632ec4aa90d1203a43ec45087210f8a30bc7e28977085e05447db510b843e2cd457c8ab5069a0dc488180d9185e42fc5ab8e6303da1984884c5ef0e31441e10f8b3515f22ad43f085d70fc61fac600875b046a30bc881899118fa25bc80e9105903609d2881c21f069a3f84814837118aa0354868906921ef31f449750e5a1ca1a0c38b859f03d643da880c6ab0c761afc5f78f4921cb439434150ff807600fc10f8278a1fb02b4055882ca1f7120c86ec7eb1141413610f904ca07b07b41ed84f49eeb03f477b90cf207a2f8c8768bd5043e1e2c59a8af9156a14847ba8a6d143a263c86890dd192d43b61e083a916ae3fa45cf4f7597aa1e2c77b834d01fa0ffc44f8f750fc21f8c7f48c0116ae43b41e0804d01b214b41b8856d06d6264a81ed0cf17aa087c3c58b3515f22ad41a6861f0a4240f45368a1d13e2263c4bf90d1203a18e4842871f0e421f14629503d97aa148430f8b3515f22ad41a688a3113e121424187e10fc61fa46178c0121da14b43208dff13f641a466a903ca1f302c405a871aa1cf301c5e983c321cd437638f872121c53fa60f686611c110c9e7f490d5069a03f41ff83270d5643748678c0d21f22f8c32e90f317de1884329852d0a9a300438e893314d143e659b8ab70d561afc5f7821f0c3e43e43358b57078203641b8898b12aa1c7460086850d0616942cf85a7196a226462287ad031a05940b08717149215dc7bb801aa1f32cdc55b8d9f0e22183c87bccb5188a2262879cd9f21ea1a140f281710192351a809c041007a191a479c921121a0142193d0d521ba434c2ae834d01fa0ffc47990cf16ae07b433590f314da29ac5378a1d12da263c8098a4117c643d45f78621064e25fa87ac6cf0e2943ce59b8ab71146227c7ba84690fc20f6c27a84f908be31841828afaa02703f4867834d0c3e2d5c335855d143634c44e1901314da29bc4b68a41064d43be03689ea864f2d5c0f68b3515f22ad41a686fb0efe087c38f871d0e42434487183a5075242141938c55122a243c4b089e911da014406a8da906e60c6c212827709ea092c234808d0bfa398a193c3270f8a20bc2f7871aa10b0d342179084a1c70d347f0902906e2314e6298914a1a3148c3e1901ca02703f40f68b3515f22ad41a683ff1146227c7ba8469090a120c3f483db185e13d4212905291e70d341e088f321a2228a479d0e307820d3447990d1113d23ce2408483090a2cd457c8ab507820d343f087e30fd2300485f892512ee258c06c877f043e0dc44c8898b18fa25bc661901311e62f8c2a68763046a09d440d901d0e6e148c39090691f8a0ab40a7842f081d23ce6bb861f205e03bc47950e38782345286fd0df21de345457c8b35178a11c487150f18cc23fba877d0e9180e2f4c873c78d10e1437e87490e721d6437a876c7ab0eb143ae2388fe71faa228a873cc0717862f4c3c68ff8a1cb16942cf8618a1ab03f486a8fe9a1ba439487490e71a6226ec7f450e987860eec5e24fe99a2a3fa2873d0dd1a2a2b6c5e250e588e2433c5e250e39fd2109c870c9bd137626e44c789a919763f847458cb7881632dc2044fe7884e3f9a86fcd151789) (ReplayFast.packedGroup 6 0x245e00d801d008920fe5f1861f17aa237c6bb86450c8e1aac29685371e923004426883f0eb1016e13880fd07fe18d4446877308c2237c240846921f23e2c5cf891700b60d9a48bc63504e2245c07e49fd83da052a4f4c6c31ad91dce31a843108e2120c1388815069a03f44f4877312563e945e28741102e237c47fca650c2a22443df88fe8ee711c424084690ee527a631a8471090211a413880fd122e1dce7c58772922f10c42388483090220541a683ff12563e9455a8af9166a2e7c5e2898b0e82205c46f8cbb14ca185444886a50d4e1efc3e687111f8a1aac84d4773978a237c3b94817878210c41a6899113161d044b78cc314ca22442dc8ff7156a2cd45ea804d043e1e143e6827904fa42944c1898512ea31540bf90db081d1dce5cf903d16ad18d6238848104e20d3407e863510ca2e845e38773084a205c336865f0cd22d645f28bd7120303647d2861f13263384820481791b20f74445878f0f36300c77b8bd7043e148438e90ad1c1a28641e0895516b2187c7f48be48ee7219446c8481174211c45e383dd08d20d343b984f5038e036440b865f0cd22f945eb861f1b2624ec66a9040902f03641e083dd11161e6c5eb821f1b2635641b8463584e203f431a88171fb21094238848309021214234834d11a63e2c55a8ab7166e2be459a8b9f178a32d430987db043e23fc5ab866b0cc207b41ed8ea317aa2f8c7a484f9073a0e6c290861f0d560cec075902f13f6286c69889c3215a1d0c8258c0091ff0f047d280d91316264c67088ff10ba187c7068be30cba2f5247fc9550c721c746d58521180221443c88bd4909302b405385711639205e7ec88d3064d18d6238846904e20d3407e8f8b156e2cdc6068bc511a618d42128cb50c261f6c388871b0d56139c0f6885716ae1f846808fa48c6b2adc31a405b83da0f6c27c82e108ca065c38d814b0c2a016a3e4c6130e3518d646990f911321f740f586348ee72e845e38b5911be40f23a9c34110ad18d627b88490e35159636790f2864f1f4444c427181fa0c9c10a8b6f04e22b345448b0908620d3484388a321f634d48218a5f14b2263c6618409081606a448d808f185e252c4be90a106e6421406a815b0c4241a44bf427196de2b345448b0908620d341ff8469090211c45af8b6321aa09c4336865f0cd22d045b38b6501b2187c31a889d0d8e425452f8a6113e2263c520863906e63ffc3e482c91d96159441546358c3e0364281909514be27c482045038fd214cc72b427191ba0f745b78a8b16162234445839b046a1f044488a5f1c1e0e145b6825f0ea6438210ac32701fa439c10a850304e210c41a687730c6a02b4055877f0f823b2441747738ee61d043e08a65112118d6218834d043e1dfc3e0889114be296450e898f1af2330c65d8c950e7a1cdc1b9840b21f6228469a85210c6a06a43f08743008200f45788ae10c8e3e823a1d053185d09c610a889d0a0610c41a686fb15de410c52f8a6114b228744c78a4119761dcc10f877f0f82421487e90d1120209c480e8c550b9e14844f485fc8ac323743884503842a2bd45588b310a061d0c3368b55078215823a1cb3115622bd4355856107760f045e188ff16a91586218834d0ac210c41a688910d4a1a9c6658c5515be262c6618cbb0812102c4508d3503520bec617456194be29644c78cc31976327c7f08cb68a072cc457a821508620d3437d8485090611c448b866d0cbe19a45aa8be117a63e9406c86c7132624844a0894d1b261a9c0ec421588620d3462d866d0cbe19a428187430ac2228c5368a6b131e35e452d89a90ee6224485b840908161f1c0bf88fd129608541e08b4d0d263e5a10ac34d08621dcc0bf891d12fa327c10a90888ac30d3421887430ac20f045648a85169a352c5a54561869a10c43a1886d0df600042b08a5f14b2263c65d8fa5159227f45a6474381522c148758b1c800300ac0148001198a425c54245618d2610c444890b7102e1f1c2428ccd11fa335c4a8803d00762b2457281d9205e04bc4a18a028a0710c41a68af515622cc45aa8be117a60f047d280d90c3e140c02689911316264c4aa8a5f14da25bc6bb8ce111461bcc44f86410c72121424184710e8617542b090aa98b710c4831906520c6410c5308a4118b602b4055877f0f8220ba62dd0630d26410c52f8d79143a2bbc1e08481199a406c0208ac3007a2b745748ad51592237410f877f0f821cdc62d885d0c95406e8218a591976227c3f4834d0862297c4c78773143a120c2428c2f043e1dfc3e090530e6d335e2188891216e205c3e384831ffe406c3f48cd7202e227a40bc483090212141a6902902fe26444c5896f198632ec207889f0fc61fa440d881720ee0ab44be897921ca023a83bc21503fe09d2831c431069a2ac45988b33122e228c5368a6b1af2296c4d488912182102c0bf85b911fa252c83b83bb07820ea45e18b55173a23743498bed034a418c8178be0922f2cc455884690902120c2388b9d17860f7446e888b0eca0e6c11a891707822d540f684f909ea0c1c1708346922f087c2188adf13221d044b78a6504ea224416690a50d4e1a9448b50ed8d8e2f8a875c0d91f4a35646c94271904a09c44154e77881239dc4504f97834a40ba6a5c61f13fa29b45358d7914b61904299909493fb406c30f8481113e1fa47cb909501aa))) (q (q (ReplayFast.packedGroup 6 0x45660098015002e43cc8abc8651499455638e8dfe93fb0fd44fe5153802e0054009865f0cda19a45518a35153e453e2908fe8a1e72a5c26a8a931e3a43cc547914f22a3219c55b514f952621cc1d283b9150e27f4335914b9e7a2a7a879c017002a004c8a59121229610c455f848106a6005c00a801321e6197c3368aa3146a453607a80d91cf943ce46e914b06ba2afc2408353002e005400990f307e6282410a8017002a004c1f98a0907ea28d48a5835311022b7c4c58c47071a0e2c07580f5046a08fc5298aaf0caa33ac3ad86db0ffe028a879c4311116425c1ae8abf002e005400990f3004927f6019803113f9452e0198031074a0eac1d68a87156e452633689fc9e3b1a7455544d59e3a13548a48495093a127c05180151edd45260098015002e3c7445788c5119245068a08a48a28f109477f514593420e3a89ec0f51caa37aa26acf1d09aa2a4a89dc4d70e2944e607d864489ab0054009801709aa290c45688c5227913560198035116e22b426a84d906f13c7689c849f22763c745478017002a004c555886922871a7452651419c42009271fc16d1c7d44ee549913b227144fe0b686849e3b232c78e513b802e0054009913b227b382c524513b893e005c00a8013118a22c436f86e915e721945798a4ca273203486a5137889a106a89ac447083544ce1858346a05b11bc8164f15890a3c526cec8bf1b39060e2668183098d44c645e88aca25f062c0c284c8a25b199432a45038d8e140a3c5c1ed0e2a1c5c335878aa2572044051512984a6125c1d0441f8f62107a893c2bb0f6d449618787bca24711dc1c5463190ba2a0453c80270d4a1a9c31887350e721f3410b8dc6a24321cc524511b806200d488d511f8dba321a88ec6df014539fe01980310296051c0e380eb1cfd446e1a182a2a233200c40080a29c8f400c4ab822284f71c7411f8f871332267450d896f13b628ac39a827b0ae21d1c3df831b0bde391a88bc71f0e4223b2800c21f20020dc288ac077006200d414f82a3060e0d22660c521192e0dc442e8cc0a227005c00a80130f1e1e7450b8e25141144463b28017002a004c46e88c311b22a6c55f802502021f0461d8aaf14be1e5c887cd59141142660198031213143ae8758024a21b1b3c34288ff1a8d442e3e691098e3e1c8462550f3a1e609c2883c32b15a5440e3ac875f10120982880c981138a3ac2879c79721d7040450b4de98c3e03646f48deaa1cf087c3bf832b199a26f426350e58fa21ed2870c75b0ec6436e3ca8556a1ab202c05150ab892a429646288b09fd71d2c0798feaa1371f040125097802e0054009878f0f3a1e6c50b8a091a5e2a7a84ac5230a36312a844c95514b1421e019803103c204240a05077837612ba832c80d115d418e3238e6f0e953486690856ea0a708fc07a85370ef2013475889ff140625bc4a189a104f604bc25f8390a0971e6c2c8503d8a7214ec618501b9e7e0e327ffc9991a93187c06c8d489ca70e3c72986389fd3187c06c89f593ea18e27ecc6150b1d3e86285855a9f2f185438d4f3f93862662764ca270e8d39f61c68c7198e22662732c41d05b6108a246c34b0ece1c746bf8a77047e286421d8c99188e1d1c1c7838b0356123272bc42b1589356621d83bb043e33326a5c477069639f461d4d019d82335e50d8a3c999b28744c787371997217c1b64cb7836e07ba62dc4a5083531262908621151343dc39a4a259656006c00c8a4a907f1c841a7897e8c7b10ec1de837508c2158610c8c488abf0e1445082351cc9147e21f87cd11210e0e390834f138504063e0871d0ece1f8c080889f07061d147478a271c1e00bc2da8a1b14b628fc64a889121fa20940c582cf00da173c37e89eb0a4217f21c1c7e3020222845128469113e1d9c38e87c10082147c2e9855f147e28f450e8e0f14b6325439a8407070a224427f82350b6a062c1678561107e273c29e863d070520fe11a81f908d223c4312838390de25fc59a838306c22c4458683d707351586020883e8abf1f8c080889f0ba6147c02088a1144a06bc3b387c121fa209449089e70b621bf42fe41018fc61d9c38e87c114da29ac5378a1d1c1e296c5208c950e6a101c1c28101112243f441382cf03f216d4178818b18aa24744c2895d065a30ec111451f8fc61d9c38e87c10a3e227c5368a6f143a290479f87348a3f1f8c3b3851f21fa28fc50e8db48a3f1aac29b87e30ece1f0428f8825104e157c2f785fb080e2aa45508a1918fa32ec53088a110de224425e8ab51532197c2b0451f80821f8c3b3871d0f8228fc51e8a3b143a296c65d8c950e6a101c44888a1059e147c0c58a25107f315441f455f80821f8c3b3871d0f82209441385f70abe1cd450c8c7d197629844508891144a20fc0c582cb18a928963f187670f820bf41798385144a209a47fc1b9022d20fe2e98817835e30ba3b9c38d05fa0e3a31ac25707c20a7a230c0cf06a20dba1b3c43b077a263c50e837506da035c067885f069e1cdc39c87cb0f9a145c625405b8c6a10c44468483090212142348271069a03f41ff877308c2237c02d8f8b156a2adc59b8af9166a2e7c10f881706ce19ac33081ed07b63bdc5ea84f90a421e14170833b08ca065c0a080eb0212041441f89171432262c2e487430e71205e40a8f8b086211c4241834d07822b7c3a088ff102d) (ReplayFast.packedGroup 6 0x4345558aa31db62afc46291bd9e3e40ba8ddc0170026005431a8a1714361e743d08025153e46e66da91568c6b0e2401880350f2e18d28dbc3a5236b0e2401880351ac62abc7c98a8b04ae392414f51b38712421c03a8017002a004c234849b091e125c55f81710146228c03186af14a633ec50051b18712005c00a80130a5a14dc529810d0cc2195a8d7c61f0c8d46b634185eb0f6946ae05181a390161b9c45b41a18342068c45151a98a5a469e4028762a34b0c241a44f7d84c60c547be51a387b604344a351a1821a19846a3519f8626098a8cec1d301b204aa8cdc1390232197c0f85199862a098a8cbc32b08763b2a8cac8c52229464e26388912323296c4dd518f81d6191c551518d857e1ef28c5c26307454626464849b115d461e17e82f1098d460e1ab86251385261e4b18986a2a3172c300511d90d229326dcc821099d2a4e0e38db887130e248c147438dba44721c4c743151e0e2454d8a93076645428c1c743151e21cc8a85181865645c62fd882c9fbf10dc7ef516f886e0db4157c2c9098d08261048437055d1d8612a87608e870e2454d87431556349c55b9143802e00540099142a21b0b1462550d586960e9c80dc46b20353c6632885889d533aa40274e7f8ba61d123a1c07700ea0d741c4918308ce3c6455f8013002e00543a18a530db24434543916f21aa39fa895c80f225543561c48a9b1526005c00a801308d211ac502841b21aa22da8b7c661006600c40f1810b028539fe549834b07122a6c1d38013002a005c8c18a4d08764434543874314a6198473f8f19157e1b648b781370e2a230c890516f8cc2005c00a80131a8e1a4c5004f1987122a6c0098015002e460c526843b221a2a1c3a18a530cc22a4c1a583a7150229e4019803108ee45bc1c680eb0286071c26489bd1372263c65d836f114234d40d680b91e3145be21d8a8114f2009c4cc899b14b634c44de8a6d18760db48bd84c91146228469a82d10b72061417a81a318ad456643291209efb0c343db4f558cc21952632c96304912b5e15d87bc946f0c5c25b4743a2b221943a147f1857631923a1d1590e862afc461835d071201dc03a8017002a004c52684670fe20e2454d8a9300ea005c00a801308d211ac50288b1083a1b4c7be47f187122a6c21d91590e862afc4618017002a004c8868a870c7619b48b783f714122a4c1a583a7006600c43f884c9038e050c7aa87148fe310ec4de898f15ad1d0e8c08017002a004c8868a8722b218ec336916f07ee282430f8a9306960e2454d83a706ba01dc03a84772306293423391851a6a3adc3a187f107151d0e5408a790876009c4cc8d310e86270a3f8c017002a004c8868a870c7645bc1fb8a09152608fc5408a7907122a6c23b91851a6a3adc0478a37114210ec1d38033006245c40a181c7099226ec52d8c3d0fe1461621d847706960e9c5368a73131e266c484836d071609a48bd518390ca45628c0c017002a004c8868a8722b218ec336916f07ee2824549834b07122a6c1d38473063e08ec1c5899b137a45fe8bd9156a2fb1afc70b517b8876131a8bcc34b074e11d407d838c9e2710e478951778dba45d646388aca2e71b1c29986409b7b0e9c2358dbca1ab0c4486a5171952618ec1a5838915360e9c00b8015002603ac08e81b9071a06fc235841d1409456600b801500264564524516f806600c40098147029606cc08e516d914634d4365510d8026005400b8389153644340018a48a2d70aec211510d802e0054009910d22d32aac8a1c8652285158e30f80d91fd20dbc4c589931aee25042b1510d9526443455180f506960e2454d83a7002e00540098865149a10ec06c91531bd20dbc355898b1326311c4a0838d025611dc0e38abf22cb230c38a510d823e005c00a80130cbe21945268693221a28028adc79b22b50e2600b80150026459455b838922ad400606c9000a2c3005c00a80130f361e5487550f38cbe1952764c12d1b8a0e3a26ac23f1d910e2600a8013002e459455b88671486135455f8a9306960e24511874122c228241d4821f06e203648795161802e005400983f322ce00940808aaf0d3a45ac55589fd150d0e268b28ab7071243ce543907d8d3a2aac4fec66d13f918c646d907c87132a4c00a8013002e43cc8b28ab710ce290c1a584d5157e12ec1d580d90c622abc8b58a09198229143ca83890f7e1f0455987f322c21eda660c21f0f0a33021c4c34b0756036410f83711316311c8ae898f14be264c4a08cbb150229e401391690a3e344c11d84410d3a1a9447e8c5512a230bc0ec83891a6945ae06c83ab069600c400b8015002600d41f98797053e446c11a80250f82344c220843f22d20dc410c8a8114f2009c34e86a51556245446e90031116197c3348aa3153e03d42908e52a2d3005c00a80131316311c1c780eb01ea1a743498a531556280432f8d469a27344c448463182022acc3188a8b07e6459e3ce911a8c631c7406c83ab0696087c3b68371131618c44aa5165a1e600cc00b8015002600d48ac8a8f088e0de41d283e522c73fdc504516185761fcc130875a835b12241c681ad1145457e3e585b52039387e21f8e1ea2bb1224078838ca2b700dc01886150cba16428acce0b1525110e22189b191fa26c269cc8d51a7143ce5498017002a004c8798a4d22b229244348e0b1485)) (q (ReplayFast.packedGroup 6 0x540098a091e3a00940808aaf13fa2adc433916100ea290a4fec017002a004c5048f1d004a1dfc4fe4f1da22200d40199087156e18c43348f1ca223157c00b80150026456452649fd8abe21da01ac55f002e005400980350eca27f443b8a48a12f0afc3db4e278c4e425a4fec0350066157c4fe9143155527f600a8013002e219c5218a9f13fa237451a852101b2389c5108a2319c21d0431c88610c42187c1b88a0114a6087c367865f1516194c38886350bb61562713c017002600544fe8a3510ce290c06c85210eca444c0128d25151618d48dc8a169a4b087c660885f192d00d654f80330abe005c00a801322962adc4338a43006a28243c28d2511b6222c2909143155627f432f8a351546036430f863919aa25ac4eb89f318fa4442692c013002a005c0198865149a219c52180351412157c1c48077004a3494557807595de281424789470736097c1a3807511ba3c7203ac0750026222c27c81b32335349600b8015002628244338a4307121cfc6928865149a2bbc0808a05157e123c4579199073500d61c48031002e005400980350c6a459c1518a17004a0c6c3b58d2510ca29343e081011b6a2afc50d849b147a389a888c21f203a42b43df8aaf0fe635543ad852d046a159c13a85ef0636215228bc5170e3e1ce2887ca79004e0d441a788eca14b429452440a38712128c25080a2909f213c15150978d7e19123a1c389002e005400980eb021a467451a472f83a604aa019c0170026005401991b28b9f173c300463d921a013a019c017002a004c8ab914315560054009801710ce290c54d855f0e862afc01988d92222009488a910f0efe2822019c55f1536450c5558743157e005c00a8013006629143349161111500ce2af8a9b22862aac3a18abf002a004c00b8867148610ec5408a79004e148401991530cda197c4308a351546036431c89ed13e627dc4f88d7713b61d0452f917306ea30ec61e851f0e5e1a94353806d0c7a27ac297907d8c02159a019c521002a004c00b8867148610ec019803111161d948878ab32226425c3c78a191442218450b8d7719c218e406c8a8720fa051c8d8918ea21f005c00a801302021f0461e8aaf14be18d48874743802a004c00b8867148610ec4618743152e0d348a9888b212e00945778c3d1516297c31a8a1d142e36d48e3474387121294457839b11620c543a151bf9eae22c28dec38908d212941548a96a37711ec62b51b78d7e228a8d9d0871491446e45d88b0a14b157c1c488771ac61e0c5578ec31515426631386ad0c89421e2af88729a4b005c00a801311a223145268101157d157e6928a5f14b235e47078cbb236e2adc2af9099237a27f48435099874a005c00a8013223646fc55f8a8b214a18d43d08a1723762a7a843c3a5236646f283ed0990711157e00a8013002e0e946928a5f236e2adc4338a430712296465d8e0f1af228d41e083bd1516294431a916720fa285c012855f157d34961d28389002e005400991b7156e219c5218d25144e29ac8438abf238228d41e083bd1516294431a9167142e00942afc7e30abd47068438abf1a4a29ac51389fb236e2adc1d28389002e0054009911b08d246f44fe8aab00c6294c84cc667213146ce8d98aaaa37b00540098017074a219c521838900ea00cc0188a9b07762a2c8e291bca23700540098017074a219c5218389073a0e6c075810d046a2a8c76d8aab13fa2a6c1dd8a8b0c6a285c8e083850f3a2aca843cd2513f600540098017074a46dc55b88671486421c54d83bb077a2a2c5438635142e446c85291bb238f1e84522511b871201d40198031095a46f41cc81412236051a8dec077006200d414c829f0f3a46928ddc76b0e3a0e241ce839b01d6043411a8aa30c3e14dc83150879a4a27ec1d291b7156e0e2424d88c5073a03ac83e810d237a2a8a83ec389074a126c1cd839d118a0054009801710ce290c03a8a3507822a2c12990a5051613e40d9811903e2028c3758f590bd222ca692c0150026005c1d291b7156e219c52183891a4a2afc83e8a51093623141ce9087146a0f0454591bb038222c2843c389074a005400b801320fa294424d839b118a421c8dd88af225700548959198a2670e24843849b073a231403b888b027222bc27c9119226546ee1c483a5002a005c009907d14a2126c1cd88c504a622c445785eb014541f600a8013002e0e944338a4307760ef45458a872376465444588650cda3c745264d25802a004c00b83a5236e2adc4338a43071201d40198031006a41f46928a9b07760ef45458a8723760a7c8e2c3990282051c0da911b8cda07ca692d07d002a004c00b91b7156e0e2403a848f092e12640b880a310ca293434e869315563494500507d802a004c00b91b7156e219c521911b14120eec1e08a51150e41f48ab511b871246dc55b83a507360e7400b801500263b0c8dd8253142e446c012810122ad446e00a8013002e0e944338a430712446c54d83bd150e21940848a4d014630ec3df86931402470e2d287f70f69470630f80370062005c00a80131db6191c555852d0a6e2914334858ca14b0e941c4839d01d6429455191bd232b23048ca50a587120e941cd8253073a0054009801710ce290c0868115146a028c1de86eb214a29428dfc3a507120e7407580150026005c4338a4307760f045288a8713fa) (ReplayFast.packedGroup 6 0x3e065e38bb51d3a2e827b9c61511be1c6a7b8c72d19953da62408c3f0716287e3f08a1e9ec32c1c00d801d003228d2792c34b22a93c7e1a583a707153c765ae8b8516ee2e1c5bd8ac516f13c6e2908db29dcf0ca462b40138026433a48bc013122d3b16009905c9aaf004c8114cc180263dca65ac0131f010266009809898c7004c7b04c6180263dc204bc013012d011600980448137004c04d40478026011a62dc0131ed10126009804895cf004c5734c4580263b1255fc0131e491f7600987dc956f004c65a407f802601fa559c01318c12abe0098c449557004c6314aa3814a29fc098c0d903a622240989011121e014a246c3a909192a7e35f889e95370b6415f4a9380262a4a54bc19309ed205e2e6881695271f843f18ae7142d2a3e364847b11491586291851b0ac12a1e32385d30c892a0611e90550e8d283e3228a930255085e10e82171895062e30f8639043e241428d837106ea217c1a8818b0e6e23d4169891893fb0f642478ec2920b08641a783708abf126c1c4c3d9074100ce06c8a8a804f19a431840178f3a222a00ac809224d004e0098017002a0e240198027150e0f7c50483e31492157c7fb4835917622ba192c04d204245442b640278abe005c00a801300660e240138a8f07ae29241e99162814706e408c4037906a1c5a018c79311ed009e019855f0712005c00a8013004e29441ee83d922c62922013c0d906ba047c0518aaf0066157c01b8031002e005400984bb004e10dc44489911a6229044b789bb13fa28241fe832515022b1c5458aab148a19a43ca85910bde18544828024804f12ec06c835d023e00cc2af8017002a004c5078267043e0ff401389f70e820dd421d9156804f157c0518aaf01b2283c25d803306ba047c13383fd1502009c31c4a8b8f0a148466c8d249503087c00b80150026218430f837114a626445408c7d19822a7a013ca0f097600cc1ae811f04ce0ff444180d90abe283c10f80a3155e12ec019835d023e099c1fe8017002600542908a450f2a009c51e896b006e00c42c885ef120a2acc30a9168920b087c0518aaf0abe0cac3bf882d04ea1f844824a818f2a00dc018854d0cc61632013ca81004e3354698837106ea218421c86390a46421a507ca8b13fb005c00a8013071200cc1f091b2814700cc1c48017002a004c05183e113f9222621b822106e921de37286548c6b156432d40a3802e005400989fd01462a8c30f86351556005c00a801314123c7454d80330abe0e241eb83e3148628d406c81d3152e24ec4fd8a0f1b26291443b869d0d6a293455f91bd11723c7a43bc033006e00c432087030a5a17bc2c488890b1518d600b8015002628243b68f1d153600cc2af838910ee2adc1eb83e3148628d406c863494f303cc360902e927f1b4c8ba45ad8e6a16b42ca47438eda14dc49f4635843e1db438e80370062005c00a801310ca220c526843b06ea264463e8d7f192e1f045228ab3072b185482540a3802e005400980330712157c78e91130c6a2afc0518aab0d9e468487580170026005451a8a091536290c1fe865f0caa194c06c80eb0a5a2a5c49d8a27025a29a40268ab322b62912051c635157e0e2400b80150026282478e8a9b0066157c01b803101461f8c559910f1486358c55b83e3146a074c06c8a971276283c3a18d93148a198c32a8f1b2095028e0198389002e005400990eb14f2444c1ca86e101463c7400b8015002600cc2af838918b60f8c4fe43958c6a2afc53c8389002e00540098a090eda00cc2af8d5708d2028c1ca865b0a5a15247578a9f10ee2adc1eb83e31486400451a4d578712005c00a80131e3a1cfc019855f1aae028413183a3021a3b9a6abc73f0712005c00a80131e3a00cc2af8d571dcf43ac62d4d578712005c0868fef0cb619942ac4c5b802a004c00b8a43071228243b68a9b0e3a28d406c8a971276289c3a18d570e8d2a5e10f8a1b1a6235fc856837506e20b4c21c90a48c6b444c53c8389002e00540098a090eda3c7454d873f0abe12943718635116222dc3f09119225600941d1810d146a3b9c5558fbd152e109462d831123553ef62af8017002a004c4df8a4110ee3b0455b87c111722932773c017002a004c46189fc94f3444c1c48017002a004c504803314f243ac5474a97802e00540098a0903a62b1c264832b08d22acc31a9119116d29e654b855f0eda3c7454d8adb1a6221dc55b8017002600541a6871d224238345228663071200cc1f18a35137626445158679150229e40138ee7157e3f047de4ee787121c7437186530caa14b41ca8ee70e8944862139121151d44ce4c5862112a9448600b8015002610ac88e5115884e0d3453b51138026005c00a8a0114121db42af8877156e44463499156a21f004c00b801500660e24875c3d713f9429654080270b6e421e28d910f12293c760198389002e005400983dd13fb358c52446358712005404e8115231501d608a83a2806b1b1c6b6403380660e2400b8015002600d403a8abf093618d485280150712126c1cd88c513fa1e541318315115d27f6462838909360e7400991331116198c8df4635871200cc03a8abf09360e7401a8013236a2adc3d091951df63b8c8df4075a22200cc2af8017002a004c03a9121002e0054009863522ce43aa03bc101004901d688880350066157c1c48077002e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ccc3bf89e30fc2381c3db85a700de1c046be86ab0d091c061958a6f14e629044848e810e0213324f1cf471d8117e60398b131676073458585f9161e233423b84bb113602d4059853310ae219c47248cd96762c4c0e68b0b075e23344398b36919b2c4c0e68b0b0f7e37cc2fcc3af043e0d2c21d8e33187514ce3f087f311422cbc536871d0eda08fc51441cd962602d405981cd166617e43f089e3166e1e7442c8855119a1efc59d8df308ee14cc52f8c3a947702cc05782a304160a82506c2a30542082c11849e398462c4a037c09100de278c00f82bd02e1278e049807113c605bc15f48238d5e35f2410c50f0ab117e658985f918462cda2fccb1308ee22840e68b330f3a2c4c23b8a6d1be614ce4cd898f016602bc1d3834b1e3e08d414e82a104260fdc70d8b06839b2c4c0e68b370766309a0e6c1cd0a662c1c1fb866710ce37b2299c1cd162611dc0398b2b15860294049809114fe02540e983b10a661aac35c86bb0d5e2c9c2fc89bd099213341658323208d17e658983b100e62cac08f809113b217e42fd877d0a42159c296865b022e032434245f9931e24f40398b2b04ce2a8c6f94533876201cc59581d304ce11dc0528a7f1afa29b45388a73143a266c50a89090d3e1c0c26484cd0bf217d416588211b6e208c48c915d12b629ea0e6cb1300e62cac59186b50c3e07345838deb098735e45368d80839b01cc5958b230c3e1ad41338b1308ee029453f811f07ee459c3378b1f0bf61df42908533141a28ec4ea81cd0e0615c4261804f0f8a3916808890e8a6701cc59586b5197635dc4528db10c821f84597852d0f2e1d620e6c073165617ec35a8ac3014a283451d89b913aa44bc381869b0ae2159c0e6804f0a6624346db89210fd620b271cc34b06dd379617f8c2e9957189c35f8db08ac7007c0b840738ac601cc336866b22b62cda477c6c9185d01ce4778b1b21f2237403948ef8ac632ac3358b1f11de2cdc6f28e4510dd32ae477807380e62cda477c0b10ac619b46558b3b11de2cfc05a87130d56219c0498091012a42d46f683e307ee2c4c5858dfba30a35f26f6c0b1015e01bc0a58149018a039a6f2c56310e621bc61183c90eca2c4c8b18b0a9b6f2b0c0528a7f162f0c8c77348ef91de230c59b88cb1636231c599856310de1d943b78789165e2c2c61191631625282e3f988588ac7158c59f8a0b11df32ac59d80b5016246c438b4563941643e405a80b30162158c59987170d5623bc44f87e110b22c5c3b28dfb160e2b0c0528a7f0cd21e743c78b1f16162cbc3a185371fd62752477cdfb016a02c450587170d56158c59990f90c3e29b44f88d790c8a190429688ef0cd22c7c6d88b2f0f1e3552477c61f160e18ec05a80af166e19d4439886f024a1d944778638962f282c87c8dfb0c7619d459b856316662c1c05980b1000621cc4378b1b074a1d9427c8ecf08d2399a2b1cb070ac62cdc43787651b6d158e40a8cab167637ec50590f90c3e2c1c05a80b10cd21c5c58f86ab1cb22cbc6f68b1b10ce187c05980b10126024404a90b5162e2c4c07a8deb06960eac50185631342109473c8c7a962f02540498091216a226c05980b11bca0f741388b1709f137b6583861f163e1aac72c8b2f012a02440498867216a0ef406c8df7162637945458b0a941737ec5838cab1676282c59b88c311ba2cfc58d8ded162637cc6fbc3b101b210ec1a58c71238d37b65058b3711ba2c6c0488093012a32ac59d8b071c722cbc6f28b0b1bda42d406c8df719562cec46c91b29bef30ec52f898f1bed37b65058dec9c7332ac59d8a0b166e230c59f88d902022cca505cb0710e60f2c1dc8b1b1626237c5998e3910dd1b362018a0b0d99473607986c90c89472e1ec8ec29c7302cc05787650ede1e2471c4db790e621bc6db876f165d4726536889e9bf732ac59d80b50162024c0488095164637ec59b865f0e261b3c3498b26a38310ac44845cd8b9a175c4124cab9956233c59b88d32381471e23b8c7a9b5f169c3414caba1f236bc4328b37238e32ac583866b163e38ac3e88b32a38f219459b8daf0fa2309c59951c587823fa26d7cdaf1be10a363b18759051a1eaa8e0ce211665130e2618dd49b7336e438151bf859a131a8dec3a3051a0e728dcc1c9099146d60b78420a3671f0459951b18126024404a869d0d262cac3698b26a357187c739519f82de1a2266bc5fb0a42209466b87349bfb3aac6fe519d875229da8cdc5370a42190439a9199943627ea8cac34d078229da8c7c9c3133231ea8bac11b019545a67798260a2cf02c4057809122c1458e05980af04ae0f7c150516182960524062811c80e701cc8adcf3d163d01ce72480b5015e01cc8acc58f0b2245562858528a2a71ce442f83709f43163c7d08590a2a3259c123514b8686214a8a1c45f155d18fe430863e9f6b0e7c8cf839c95a711ac1a98ad31f6a1022864c2bd0f751146227845100fd31763d682e718ba3112179c2f321b93fae64c8d772192190432487ed10ba18a43158feaa19332646bb90c8a257112c0b38198a24f0d446254ffb8c5a3fea890c18d02e544660c68170a22728744c78ccb0e71443e3c990eb84aa1d6a867c7cb1b9d42962a3875ea10f127c458505d917e4156408849d115d408e589801b003200745274fc191aa0d0c42d4fbd914234d40d082f5185d) (q (ReplayFast.packedGroup 6 0x2f944338b8b08d212b424d84a5211e2f1c5da880b115a0aa43558b59229a445279ac865180643445fd8c0902562e844338b8b16e63cd4234849b094a2f1c5da83bb1fcf2b6c1c38fe69e6b21944338b8b16e6087c60190d117f630240958ba11b86206c3b388af11621f844059053211e08d413181c1037a0734107839d144e108c1d28d311d162ed26e1c4ab20c9206e8738f69115e203479a412b90ca1d9c38e886717160d2c0958be521aa370c5b9823f0752087c53b836d132225bc515827510361d1a86ad0e710ce21945c590d51e6a423c8b3c49f0952458e5e384271769435640690d5115e2ed424e915b884e2f1a6e1c86510ce2e2c0958be521ce456c40690d5115e2ed424e8dc3178d456e433886517163cd4847849f09522f1c6e18bb4a1cf1bac68b4f3590ca22c479a86ed211d435625390649b870e9c38e846b05522d643338efb17ae14842fd8dc30a5a194c32b86e301d62fc431090d49b871d9c38e856713ae27544ef8a1b1932242439a87451036131a095c7670e3a439c45888ad08d21f8418b880b211e127c2548bc7176a04ac2138b59158a2dcc77d8bd70a6e14842fd8dc30e89439e30f834b0e3a1aac8ad853b0a72439c497510587ea13d2873c6ab229a2f5c30f87670e3a2ce455c8c7d12de28ac8738deb205e2d646418efb0e8e2dcc1d4821f220a35fa873ca031342439c23488af101a202c84786e92015439e1a58b3915fa2ae472885f10752439a8adc34b1bfd439e8738b72a29b187c3b385370a4217ec8a2c42d1b6144a61a58de916b23bec8ce8b72a21f1bac6e2c5490ca504ae1d3834b01ea03640e98c7b1b8a04aa873cefb16b143464328c031186434487388ad062e443c405908ea22b3bec5eb510f9186439c23488651fbe2f944338b8b10da127c25681b509522f1c59d8bb51d2a0e9c2139107229a2d62638cc7118f5441e3368714a1f3342c56d50e790ca3f7c5f2861f0e3a2ce455c8867171621b435586dd0386423c176849d0956129c5e38b3b176a3a541d390d5084e218c4e180fb01f21d044fd8e8b043237cc32050d190ca230c45788b10dba1b7c406908f80de006c00e80191499414e03786ab10ca2f9430f8c030e3a0e6c1d183e1110622041f18b7300ae3d5c3b68e7300422f5c81ec55b200316342c785c10a513f7e4618fdf1a7d3fc6375886710ca2e2c8008fef1fe1400643388651716199c7f8c2a916b13f7e037865f0db2195445686531f5b06fc6464f6f918622b27b4c06f095a12ac599801b003a006462d891711060e7a7a3c409054a1ef279ac6eb116222dc43d85e90ca53b9e5dd8be116ce10ec3e083bb14ed39e602a82a29ccf01541504e35862a2cba719c1150ca92cbe0378b2e9c530d4c7b4405b86ba016a10ac267042937f61e08dfc84e3226c138408b86ba022a711c3b1238d37a61a58de880b7099c02d4cd78efa335a703c3bb21cd085644d82149a4b1e146924dfd8f0a400210bc02d042d158601685609bf30ebc8294df3808240f2138c35d04e1022e44d808a9a970e9c6a54de9875637a26f8c0a9211d37b65568ff09bb30eec88a4db787763f7a6c0c77f21a1355e2f58f6e95071db45414d538ffe443a40bc0ad102d35361ec91289a1b0b1c1034a9b861a3eb2410c5e1104108361068a9a91ff032447f4cf98b1a176c2c84ca99016285e037801b0032007450b4a5180de006c00c801d14a1309e67c8b3e814703240514b3f80de006400e801b15cd2cee5d08865173d2cde5b8825718012cce0378d52965f006c6ab4b2b98223b6c5f24b23928627da58fc46911412c6e2408f86962710ec587c3a71c512c2e252839a960f04341ea839e958701346868e1a95471f9c8234a7f8862344a53dc0d907560dba51dc42b220d28a635c8d6c938310c444849b188ee3c7a31fc63f1bd50e468a28a2e80df0e44432806e888b26c422240b399521622037c06f1c4501ce15e87b680df02cc59b8073160e01bc59f87650ed21dec3c18b2f16662c2c8b188c91626308c58d40b3966e388c3b2877b016525a6127839a91cb007c07348cd88d63762059c0b3166512363e0848c8ff71a0420e40b380de38d459f407380e62cac3fd80b290471e842c847fb9bf237c2380c34b071d0d5e4c58c471f0d04be24d91ca816b03c409740958e4207e439b40938046155a048c49b1b4101c63fd8d4c80df025404980910e0242d405a8b3712562c1c4378701016a2cdc0378b1b00e21d943c18b0b07e20d5c4e0470190d20e461c88b3a8bf30e3c4b482788be30d2c79a45339c2222921c8c0730d3a2caa1aac6b90be101be03783550eca02d459b87830ed21dec5858b2f16661fcc47b4357947608c21aac0b51c45073638e8746816b01cc595886501671a7459d40b187923fda057c7c51229029623b871d0eda08fc755874680df01bc4328b13039a2c2c1d78ff7166d01be58981cd16160ebc23b8073165612ec44d80b50166024c04880951676233403787c1166614cc42a88570eca2394442878f110e1e6c5978b1f0e3a08fc2fc87ed0fde029453688231b0235f45938b230d561a0c4108652814b11dc56180b1015e029453f899b1c1e448c1c8874b06aa0d5c0758531029223d458380f1124917e63c78dfd165d01be0488093012a01cc5958b1316761a3c59388cd039a2c2c1d784770bf2) (ReplayFast.packedGroup 6 0x228c23490e0840f219c30f8587103a2e04342814d0d0621945c586a70d4a0bb45868a8d14d6296c4d48cad08d20c3c3db87bf112245145bc91c108662dec48e849712fa2ddc1a989c3040e10428a2c06f0b4e167c0b3816f00fe317404c4cad94d626a452d8a6d1af2219c2c388ad171a20745c086850d06167c8cd814d10ca2e2c40d8b79228a2dec8e08471085632b28a2c06f228a13d427981eb066a01fa8cdc06f03222acc158807ea28b187c1ee83f516ee37ac5a150e180de219c40d8b790de631ac5bb8b7b07ba0e6c186830709e613e40ca8ab2903b219c43286931715161e43388651716161c5c686d322e9161e355858710ce20745c28865171604045c388d921c245148cd91e923ce42d28f4c6d122e9479e433886517161b548ba519b90ce21945c58101170e0cec1848b7b233621443df881b16f247968e089ef18d5478e52d91c0a337219c4328b8b02022e1c18288450f6d451638e861f10b2215c3b2879b0f7e466c5be50e18c3e17bc30a8b7d0a4214dc3b59144903b161c35588670c3e438446c878f0eb61d6429685e723c61b5485a8d53060e2d7442c85ef0c2a2df429087851039478e433886522ea2e2a870c86710ca2e2c2c3863b21c245d63498b80a1c3219c35586d10daa42d48708a591976228c234881b16f231ac3798b7b16ee097c1ee839aa1c3219c36886d5216a21945c58b870f82224421291e30f7a1edc340859f0b4e10843ef8b7900f20b9c17191c116f6479452190e111ba219c599825f09ee07b40749174a3cb096c10851e390ce21945c5830d05760c3c182875b16f221e444091c109e62dea2c3c86710ca2e2c2f585870d262e0436a88092169161e2f586ab10ce2e148f28587171a1b7c40690b48b0f219c5c2871d0fc221945c58101170e227c46c8a6d143a383c3a2852d0a6e2df4334879b0c2a222c2c3858f23c6144c23187350f7e216c3fc87bb05ae0a541a251e58d56187c3b2876b0ece1db45be8b8716ba19a446c8efb11162d0c1f083f316ee2dec6f58d7914da47946be8b8ca3cb17ac36f88032169478e30f83dd07ea0fcc5bb8b4316ba08fc6f58e6f0e8d47863f98b86a3bf169c2ab51dd8fee42d28edc6150cd21c428ecc5210a6e475e3b58e8ea3ab1e6c8ea51d3893e474a8eac6690b0d474e40590b4a3a32de41a98b76a39f30e47b451c78d3a2e2a8d9c3a71b9546c634e8bbe891b2ec45b08baf162a2e3c56c848ca267087c5b04c5998b22d7a86ac3a707762d7a78ecb7b16f210ac78e50d1837e12ba7b4c8670ca6195488a887921aa07cc6ba86830bc220842878591226622dc0df8b331ed236e41879167020e015462d821104660b9c86851678caa458e47f8684a267194c32a90d50d06178489981b90d09456e3e08bb0a26720346dc5129819205c288ac06f11623eb445650d5a16202da868c8b70f6e06fc1878db8a0a72ffc5e88e5f8efa148472f500b8ed61d9c5e94e7b970e2e146da8b7c9b7301bc00c891684131c7473d412b820e039c0a540b790ca219c6018b8b15722bf459c90d117f604ac460887b181202dc3468bf11b722f5c1048be51fe3194c41086829b732194868812b1182300c05b8bfb10f221ec462868d17e235d40f988670b0e164434185e10a1e156c32a86850372032484780431fe201ec03e817108ce36e27f8c1b9211e032440688b71fe2129c3ef807902e13fc645b87b7037e0c3c8474f478bd21ed26dcc4a7056e106a6bac683124f17642dd861a8413187c3b3871d0a6e14842fd856713ae275434f869b1436335434187390c72164c10c822101aa249c62541f388c61a0a05bc8651182231443d887d10f22fec45480b70dc6402a05bc6ab10ca30243b38bc717f61c744338b8b17ca45345eb820901d6070481789fb13fe280c6bc8a1b19aa34c44b789431212284434f872f16b23d1c05b8d75038e07cc0ca818d083a18dc5da8735084e36e27a3c3a707762e845b9839b00aa094c7c2908e9aeb02dc0668f3302962dcc0258d74816f07045f2861f16722bf455c8639120a2224346869b0a362fc40c589150dce2dcc476908f016e0474636c25307351cbe06c83bd0e5d07d60f981f5032601540a3420990ca219c5c58ab915fa2ce45e386ab10da0e741048b3a903701bc15d8c4488eb065c2334209874e0d2c30f871d1e4a218c4e18ef30a7614e43a089fb08d611cc23a902f124a023c07c8c8311ea25f410c820906d904ae43290d1180604ac40d8c6c9e6b0f84211820f04c5206e4328bfb10ce2e2c40d91671e8e2f1c24e8f349e8f459c2138bb5094e3cd684788011e6a22b2779c61f1bfe218c29d85391342394240dc86d10ca1c745fd881b1676219c5c58d8503863d1c8478e9b093a3bcc5e34f4790ca3cd6373900a9de736140e186ab0fea0d2c38e84bb074e12bc050830f0f6e1efc53b8b730f3a3a6475091291df62f945ac86e301b22fc4899836e903711a44328867171612b424d84ab094a423c5e38bb51002109c7f8834d115a2f942f1861f10c626b47a3412b90ca43445fd88671716300c604812b1742435479a881b093612948b1481b90ca300c8688bfb181204ac5d090d51e6a10946e1881b10ce2e2c45788b10fc2202c829908f04c60704779839d176a0f748ad50d587c2435445788b107360e7440581c11c6943566e188651036))) (q (q (ReplayFast.packedGroup 6 0x36145c68b850e3a21945c58b0d15a214843b5853720f6081c7e190b50336120c8eb87350fde1a94510840306d627ac83e448390ce2e144328b8b19da2dfc29b876b242245d4433886517161f343e58b850b0e3b545c38d85171a33b45bf861f20f61c745868a8d15a21a9c3428915233624845bc84830fde3ab27e1c58710ce21945c5869323ce16945c0420790ce2e144328b8b0b0e3b545c38d85171a33b45bf861f0a6e41ec46c8b0d151a2b4417687f9040e1afc3648b81080630bc49089e5240e1ef43db87bf209e3f0a903c06f10ce2e0476a8b870ff22e144328b8b0b0e36145c68ced16fe187c29b907b161a2a3456882bb05622de482787bf0f961f343da89150b3e05dc03f504f8a6e1dac290861f0e3a1cd454486a514420d641ad8595125223c2676c8670b0e2e144328b8b209e198c32a86530a9233b490e90b499db198c4338ed5170e1e6c2c386530a92151490387f90f6e1ef43e985a919da3f0e9068b7899db219c3318ed5170e1e6c2c386530a9215147e192070ff21ef43db87d30b521a1403788670b0e3b545c38d850cc61fe43db8abf0f7a194c2a485450fa616a46768b430faa0bb432a879b10ca2e2c5c68b0d15a2053406488ff18b60964108823304ce0f84318888b07362dec46c8469238210ac8f28b8314b2299435d86b903a6330c484808f081a132c4c482c3065d33b643386851df2063490d8ced01f9486e1fb8f32a40f161c4338ed5170e361452b9207243e42d415d830d060a2de490887b110a621f446c921aa43f161c32a886710ca2e2c90ec1b90d2648663428b80a423161c8f352078b0e1ecc8f34fc38b0e198c32985450a9219544338ed5170e36145c6871d10ca2e2c3df92110f6a1eec3f09207216a04540dc811116ee1a2c62d8b81057a18845bc8fc3187d484633188671daa2e1c3cd92192422222c905c8d92415486e14d80fca433161c33186530a92195407588671daa2e1c6c28b8d10ca2e2c3f092070f6642d40858115037206fc5a18b7708462de42408353187e29b44cd838d074a0ec43188b7aa42301bc43387bf0f6e161c33186530a8a152476a8b870f3621f442888530c220c1416b85a900fe42d4907c1610d0942e62ec90b8a3e329ac61f504f90ce161c4328b8b0d3a2e0c32f86531042479a76ac86710ca2e2c76a8b7f209e2e140808b8d1fbe42ea827d04f10ce21945c587c123e2219c4328b8b1daa2dfc88cc65f2175413e90888671daa2dfc40a858710ca2e2c827869323ce44645c0920da3361a1288cc58710ce21945c5869d0d26479c5c18b810b4a167c2d391189dab219c4328b8b0f8220542c3863b0c3e1a7434991e717062e042d2859f0b4e1a148cd8b79241e2e340808b8524361e5433491f10eb214b476a8b7b11ba486444583a507ba2ddc32390e189020d4c72a4ed590ce21945c587c1241e2e340808b850d3a2e0c2c388150c761a4c5c091e70b4a167c2d386852336486c33491f11daa1b243638b79029a164c5868a8d15a24704238842b14be296465d8cc321f6102c492885f06b20d6c87088f4a3e3219c9078b8d0b0e479c4328b8b0d262e04342919b16f2169434e8b830fc2481c8f890b5241a06c45bb8715187e237453591e316f5486e34285570c32485c3af91191c6a06c438b887b0e25483e433886517161a745c185871186483c456521991ba222c1ee83f516ee03d45a1521389020d4c1c951ef8206025a76ac86710ca2e2c76a858723de22dc5c692130f82205434e869323ce2e0c5c085a50b3e1a142d3919b16f24464827866916fe47945bd88dd0e2a081c0f290b4a2331a1430c92170eb2155c32f8d470e2606e40649118a42f21fc43c8710a3df484c76a88150b0e219c4328b8b23de1a7434991e717062e042d2859f0d0a06ec599875b10fe1e5490ac6190e2147be9098ed510f21d6c3ac83130b0e219c4328b8b0d26479c5c085e123dd484e76a921190ce21945c58587170a04045c688ad1186482e43290bb17153b5643385871daa2e34905920fa3e222c2905c86710ca2e2c76a8b8d118642ea76ac86710ca2e2c76a8b7b240e1f042c38101170a201c85a920b16ee47c44338865171604045c2920d8b0e219c4328b8b0d26479c5c086850b4e06e40b584b3012d482e43388651716161c6be869314d62e0452d8685238205b45bc4ed590ce21945c592070fc21f042c3920b171a04045c28807216a483476a888310fa1a745c181e50e293b56433886517161a7444f8b8314d623740f28a5b1daa13d2906c58723e1482e43388651716481c2c3880b118a421c85a520987ba4812903c809101a1fe45c28b8d02022e1a902c1c103860e72901c2d706894806037870903d62afc42b51ff84a636828fec663104133b646c8ceca3f739744f791c0a3f3094414f51d78a42475a8fbc25f0eb547d624091f3938629ac453458790ce21945c5869d0b0d47c618b886710ca2e2c34991e7170217948f7c685037642d28e7c663239d161e5c186930b0e2e043678b7ea3db070c3ad875923d7179c59951e991ee2dda8f3c86710ca2e2c34986831701466e037816f02ce05b42d2859f0b4e42d403f8a43057245143db83171ef20b9420d50e1943a219c30f851b0e6a24b43b2852d0a721d645c24cad840a0ab240ec6c9114606ac325420790ce161c4568b8d040e) (ReplayFast.packedGroup 6 0x1bc02b405980de0162646c06f191901fe037807e956701bc5594aaf80de2aba555c06f155548ae3118625186548a6037841b083a0ad40b3807ea44f1e443fe875d8a961d72912c06f165e006400e801b00921d72702c3df1c09488e172823088c30ef423050a380de00748514e9380de1b9c3748e92a443302c23b8bc2a43f194408d521d973208fc5fa5219876621c2228c06f08a1484617482e706f1429e8c891c09f5b01bc55787b69067194c32d8665022d00de41980369e5701bc00e90a6950301bc1cf875f1f5a1d6a4d7c86d0b0d17562f28682897b070c7954187875208fc3b6871d043e1ce450c8a231932311c4b98741039a1d2c1c5838f150209d41b683710baa06ac16584bd030e24844d7520d8fc614cc1c2520b88ee2292903c7bb0f6a0c4415f505f8652417a8f6c06f0036006400e8a04a3d30c3c15f51e7945629bc3f18ddaa3c308fc3bc874a802f0fcc46d8016a3bb178428785a8923f01bc2cf920f00fd053e3cb875a81a7315447880d3029e247a657c799195d475e0108118a3a7204445b5129837244a28cdc715108e1c4a8bac6bb185d3f0e18b8ead861e1eda733c1670841307e36b8dc48f131e7c73344058b76170c3da415980de077c5c4886f10e61d942028b7f1f860c5c7568b87183e1e243c38b5d16fa15343af825716ee0ee45a18159100e06fc08389169d5b3f0c18b840516fe077c5c4886f10e647740ef8b89038606fc32a917516861994756517587960ee45bd849916ed3f0e7e1917517093f0e2028b7f03be2e2443787651ac23ab63c08b7c990f0ee45bb440583be2e24437840522ea1dec8f08b848f1b070c0dd8684880b077c5c4887310de321c3c687bf23362e0c77e863b074a1d940ef8b89080a2e3423491ed0eb61d648e988df1d5a2e2c7e18b771f1a0ee41a18b4310b23b3c0f685db0aae13ec599850f084a06ec34588911702296465d91b69f871d943ad84991f862cca8e9cc1523d23e3a8cdc78d03be2e244378c870d3a1f445c5517583be3c0e6b18b888f1b077c5c4886f10e6321c3b28f030f1a2e0c77e81df171247b43ad87590626176c85a9175093223dc7c751758376077c5c48b771f1a30548a588d517161a3c90c478d8eca18545be87750f1a2e145ae88f716ee305483ec8df22953c0e0ef8b8910e621bc3b2885110aa137460a8f8f16ee23dc77ecd631709321e0ef8b890ef62e1a455c3431e8510160ef8b89190e22ac2028e4923d9101664384050bc622ac3da86dd17063c0c77e8b8a9e07077c5c487d10b0f304c4374405990e22ac0ef8b8922ea10145bb8c150b0e21c2643cc87080a321c8ba8b7703be2e2460a81df171241f46ef8b84990f077c5c4907d170a3c0c6438c21170d45d625684ab216941f67818e75170e3fce0ef8e2117113c0e83e84ad095642d47f9880f1f863c0a7f9cff303be2e2460f886ea0fb41f45bb508d887a0ca4263507da11a077c5c48ff3170e45d45c2907d03be2e2424f849d216a21bc3b287870eb2152c5be517583be30845c4508d862e474c846511983da1c62846c1df171241f66118b7aa0df25d448a4ff38fea2e2c45688c721753f0e3b281df17121d6447b854b16ba1e345be4f0383be423277ec68f18862e0243ac8011159161e0ef8b890eca1da48f68b8489c71e7c42d4405893e127485a4327864e01bc0ef8b89080a2e143b4871d161a2a34568844d112e2adc5bc85ab0c26161c0f681e509a6139c2718b4310b6215c3f088750e223bf45bb839b046a38d40e685e5144e171c3418a1b19aa144c2c18b810e6a1ce4293862105a213f44e1863906b20d6c0c48c4a9dfb077c5c487691df921d60ef8b890bd638d41cd8efd16ed161e0378ab70c26225c0ef8b89080a2e143b487170b0e215c2f58f0309f221d418b90b48b0f01bc55b86130e361c5c44b81df17122e143b4833b068613847f99205216a17ac2f185870b8e160c3d444058fe6101276ac1c30e2d21d603781e509f613e455b81c31e5110163e88ead080a1e4c3b2885711320cec22684d109ce138438b81df171221d47c69205073609746ab90b4880b01bc42184049d5b1f442c3c06f10a210163098ab71131081e088809683bf219c76a8b872416219c76a8b87040e1e3c3f9875b1d5a216418381df1f8642d20efc06f10ce3b545c382070fe61e3c7568851157e10142c38d85171a077c9078b8083bf1afc3578b7f1706197c0ef87189d5b161c75691e700de219c76a8b870fa62afc103878f1aaa176c2c3850f0b521a140b08165216a368c5214ead90ce3b545c382070f1e35542ed87f30eb6161c3da87b710a6143c2dd82d7153648342d4440590ce21945c58ead16fe4464202504f8f7e17bc428440580de413c4338ead16fe3b545c382070fe641bc5be85210f1e35542a9852d0eb6161c6c28b8d0caa042c08a8111037e2d0c5bb8c5b196a09445bc8b5d0de61e140268404a09f081c4338ed5170e1e3c7568b7f19d61fcc3ad82350b0e36145c68b33216a354c40d825f16f22ddc37980fd090229b446c865f1336222c1d28f869d5b219c2c38ed5170e18ec103878f1aaa21945c5869d23ce3f0c5c1850f11b2476c2ab420790ce21945c5869d10ce3b545c385871706236410391db16f933b630a8710890701bc14a8056840f219c5c18ced16fe187c2c38ed5170e)) (q (ReplayFast.packedGroup 6 0x1f8c5ce86f317614da65d786f3173501de00c908f142e006c03b8a469ecb14a4231807b00fa3d929b3cb9d170e0eb41b7536597ca2e2c6888b58a6c70274409933ea6c30274409535f85621eda9aec16b012d245e48b930584a60e6c1d183df26094d6e40882550ec54d660808b9ca6af04045e1535593822e0a9a9c61f15114d465d28477171d422e8458a6ca69f07947b9534da02e10229a5c431081d4d2615c87b69ecb1a247b2801f240d4cfe0b0816b267e01fa9a3c0a520454d167c78870a687384472e534197922eec6ed8bbea5bf1a0c96f8688a67f40c404b533d97ca300c6d88bd6a3a33a548e8533b873a0e6c02282591b714b7e0de92dea673097c1d149178032245c59783a2a66f2ed42408ba0a66b2ed42388bc6a667087c5c553318676215a0b8c01902e14cbe15a87baa6571b8c9958c8d11594cb65f28b8b174217c45ac532b8dc6194a994cfc3056a1edc3dd85a51025106620c868aa64f06fc6dc53259bb62ea278ecf1d171533ce6798018a647187c5f252f7813e4bda990c3171159135e26b84d90e3144664659118958b109c562531f886210ac5bd508b933621c45d98b711802422c5cf5271862e49c297bc0a109712b165da8ba1178e300c6048ac516e52bae57584630f761064344526f9e760062575d26f15d54bb66078c0d25ee3002575c46325d24bb45758d570d052bae2318aeb0d114c7600c85e3233d3a161d48e84a5330d3494c531b8cb6194c33388fea5df2ecc60792ef16e144ee26c913aa63344a43435317976a30445b9821517154c565d98b89069a102a989c34d084e102a988c0a1095d44ce8998b78a61f2e8c1d68b8ca61b14dc747530b8dc24c2600e801918b54c1e2a78048a60b032408c530394c221bc8e08bc49c0f10ec7034415882a226260ec0190049305660a8b9f074e2f1260acc1518392bae00e801915d614a2980c8d510ad4bfe0c89128a5bf031c96f4d239a4626b443152fd8e6a2a2463e92d714c2470297dc0c911fe4b7c0a552f9985a470297bc101180d4bd6293852b00422baa114c22905d549be937878d1f86006a979c64d0aad0ade15b8210a5e3129c254801a882b105434440b196ea02c45e452ef842a2e22976c3170f694bae46f8856a5d3070c0dd8686a5cf12b4255801aa4df16943da926f0d054b8e97192e581fa2ed2971c0fd176e2ebc970c10117614b7e0c78170a5bb0d346914193828e05240c980e6a5b72ec45e18b8717ee0aa45aa52d98c3e2f8290ed21d16d5491e24d9246a5af187c5d452d595fa2ce46018b7317422e2c0c3c34b030d4b4e6088be50d6a2fea968cc0b17c21ad45fb52cf97fe14dc5e952cd97c61ad45fc52cb987646c2964c45500fd4b1e619838aa58b01fc2cf8c60a58706fc0dc8422a58306e4064811ca57f300c95ec69317d54aee29b861f0ace0dac4c052b980f601f423252b7843e0eec13c52b591be446223fc47d08fe30ba959c6db0dae291e00d8a468f93237c3e452b1866e4abe24b84f8a55b0d0c3c982a08c7f27ec4cc863ea5571fdc3fc8db8a55314942c592a78b7614428fcc22723f135ce30a8d72a54b03340a552a384560de2754c1d103a63aa2950c30d0f793efe0a88fbea53f118c2c5529d895a1b7c45b529b87321d8a94cc43113824a5e7d5840aa52b0f6c1d04835900620d2949c4ab095a0072948c25307414a3e36e9130901f0cdc14c475d901e1d72946c5a70f694a2e06c8d12a5131a4c5e352878aa6012203ac4ad00e94a16933875aa50710ec264528187be3bdc0a14ea78aaa3a9c25084a3167d49fe71a875ea4d7155424c849724d549f62a98762a4f70f6467f5279891e107293ac25707b21e4c93a5277956e226293aca81239549ce08a9266a4e30c2442b4a4780320074523526f8bd6070c18b801aa4d349a41cf526d89322ccc1e884971b720e7a935c01b24b949a63b192679012201c6dc52658ffa1ffc6dc526390b22144171834492b7256c48c52618b4e481a92fc3d31d8549762a985550032012292dc19503dd294e00e80190036294a92cc25f1d8a196a92bc8011c69165e2cb85ed0b82144292ac45903e149463759250a4a74164205434985420a7c16f8348a4a3202c45b524f87a631b2926c75b04be309a925c5db0aad492640788111b71491e47588aca48b3bdc0a4491f8daa247a921c33910a9110e07a8e1b1bd21a7434f869b0e5e088422152418c3e37fa8bdc307068d3ef61ed894688af116422b807e92071a1434181670b3e01fa0c2c43b137a297c536917b099230ec1668fbd030a240a728c99b12fe1c8c7284387898e0e1c1b6523f87c60f8402b4f2388a63c8a69fc8bd1a7d3b1e7638b4907662d12763c3cb07722e4265bc71b196e1c426eacdd51d8e470221ac411081a0d641ad84350866312a91ecadb0e3a342a7e4c75b1f921d7a15cc2b9003548ee3cc8556a473212c38a52378896112403f523588aa114c03f5233857a08428dfc48f07350b4e16991be855f0b3c1575231883247a2917c7f70ff20062916c7690f062db28a1c78316e501be037914298bb01bc62e4d9d80de3672009c06f0025245e03789169d8b01bc7624cc180de330265ac06f196931860378c60803701bc00d401980de006200ec06f00393a9e0378ea6988b01bc6224abf80de2afa3eec06f0fb92ade0378ab680af) (ReplayFast.packedGroup 6 0x2ecc8f28c6b0f9629b453586a70d3a266c707806d12322fe474f89e5173e51ec5f194910b2a17443f68744a8f71b3ca3d54918e3a187c4e1835b06b223d428d85391259523e60690a304dd520625184a12855428e30a947d28f2428c3689436a1db1434a408c0d04de1aac6168b3515f22ad43b290a3176611c421586a70d4a31546568a6d14d6266c7078e9f047a2e7c206947b21d932b621584710d562cd457c8ab51a6a22843f7840d185e26643648e9f17c651ec5cf4c2d950630b421e440d943626a4541891d18aa25f461781a9081a32b420550a388a231fc6d786831492169415e9427084205b48514229856608a2a46c5a72861510e0b39442a917014413e5489a46e48a2a43c35b1be5521605480ab09993cae00c8f2aa9071f44a40c59f0c22171a964d2291e464b22a3fcd6d1f8a228aa0fcabf283d51f63e9850d28e510f63e6843d112151ee30a865d1a8e0454955947b10821c42a2ac3d10a9215149369454a8f7194c32a85490a8a044c9a49410847b08f43f781cca8f3114491454778b721cd23a9c61511be51d43ea8752a8eb01fc0f5942ca8e71f4ca365471808200fc3a5546f90d203f20f7c7d111a6185444c942d0e22065433586850d0606c42cf8ab703dd51b62cf85c69c3b1d942898e1d0a1946ee35391baa8d7148c3e587349ae707b46b95469889a2262a33c1b128cb06340f754638c2a197438854618226517e2a28048a8bb49b41ce545b8c2601faa2cc3c907962d02a2bc6a70d4a2452709ce130309515657f933aa8a703bc6f95451820a0112a27c7230e8915f632d857d0ca951363df8e76a8972df41d68b92a893059434245af880627ac2d74e77935629b473b460188620d3420445af8ada15bc2d78600839f073c62b544796c20edc5c74c9b99360dbaa22d23724f1510e91b94418d121ec421053e39146227c9f287e327c50b7622482dd083550fe47084faa7ef4fdc607543d97ae50ee34e8bcea63b4c7463f48758dce21d2a1cc4a30942006aa1bcfc3038650aaa1ac5a70a221ed42f493d8a867432415e82110b4a1edc18a8812a8631514288542f8e2213ac389542d8e2e161438a542b8032428a77fcfc31dfd50a633092b4a84f3f0ca1154259042196aa11c7f9103518d600e8db90c694a562479294a7ff12449ff43319242260c198542191ea25e2561c3a9069608fc561541f8ea601faa0ec2e508cd506e0b78c40a83300740b6868a830f2be459a8c01030e2dc2a0bcbc508762e22a0acf672009504e38e8d42a82301240228658a81f2e9c5b28bd117263a7c5dc4187830e2e7aa06cd5914bd501ea038b8aa8171b84372801ca8131b4436a801ca80f2f5c5b98bfb1bfa2d62a02c7951ded500e34e8b98a803106c18284f2a7ff0cec27b537f87b24dfc6d053fd86860f642785239a4721c4a3fdc61f17c514363fd850d1ec94fee21d8e0ca7f303d438053f7973e11dc5e253f58c3e36c29f8c21f16e14fbe60d93dd87660edc5b153c18bba17ac42b4f6585aa46b49b7801c98c7230474d4aeb98b6318a3fdc7fb1eca118c9eb47fba7ba3d9457588650ff64fc434147fb95d63d9477093dd0ff63c849f78a4c8ff74fd45758f651dc24f743fd919f27824f4a9fad3dd0f36149a9f9d0c90d0239029f8c5bd24514f5e9eb8688a7df1ba40b787f126394fb60228047074a0eb41d08a4ea7d705b421153e98bce17ac3b153e7856e096c00d5333a6662dca9f2d22117393d2646f8f48a7c72f0423b8b9a949b29349f0c69d14954f7e00d8259056d4f767b28463233e1d94864886f14911a1e0b686d50d0d0ade15b801aa7b7432404d93d98f6a4dbc40953d7882e1eea9ead39702314f4e04c809b012e01da9e8cc0318122dcc5e38ba1279f1f8c0524e579cae30429e6c25f073537665ba8b8d1bb22f229e4d1d127924f1c24653cba3662d8a9e4d1d1176a300c6048b7317162e8499b823f0fc630fc1d48e14a78f09c45c38b8516ba2d0c5bb823f0fc60ed42408e15187d4f165ae8e1916ed38b69b791ad1c59395e5db8c0518162dd45e48e5717454f0e2188fa4a6334c6432a53c18f2a149a246c48d16f14efe5b68bc115b62e129decc2d0e6937663e08dd8a7774dec5f24ac5958a2f1a9dccc09276f1a745fb53b5a6e2300a790c8c31e414ece3f18e5c9d3f08fc74f4e6198062f946048bfb1cc22f5a9d8c1091b7140e66359039113d4ebe7088c3ea75b213427c53ab974e11c45dc53a9965e36e41d053a783d644a434253a5976209c45c353a381920112802d005176d4e865da939f8d3a2eb29cecbaf08e22f029cbc1c1272d4e6e23b8ba4a7334b34607539783721a1a9a0d36b113d4c969a08e5d264a2eb28d6c5a523590ac6158833505d54e56022804707114e4e5c683bf179140e681c8bc2a72329448f68c6b148d4e3e1708464a6c7027c9b186e50d094e369c586d526c61a129c5c5a50da21a0a9c4c1a702b54e1e5ef8deb16a54e165aa8b9d259e3ac2166c82d059a20929c1cbdd170634445a850a9881e42a42055381852e0502796c1911e594dfe14584f0a6fb2e4c6d88b9a952f065c54b537b8d3a2f729bcc4f309ee0fc476e495b92b6088a9bbcbc308d62e729bac353173d4dce59f8f7715cd031606280449ecb118c7b28682a6e31a745fa536f8f6a0c443dd536d875a0f145a2536ba6d2)))) (q (q (q (ReplayFast.packedGroup 6 0x29b44348b89143a148464b873505a22be455a834d043225fc801861f14622f8c3e786cf0d362fe2425c41517661f4463586f3114625745e28b9f08d223541a183d9240a22649e084f90dee3f8c22f8f7a882b1f442868cc70b3e51b48cf884b107210549464cc78fa248d491491c3286d1d4e0c3879f1c922f54600872b03de1d4c5d98cc714da29ac6bc89a927ea2f8c3428683029a208443491bb171223545e284712625331e6d78bb30fa231ac379889f11462f145cf87e108d223541a183d912d213e41cd91c30f6e1a1452481b1198d1d4e3a98902906f48d444c472b83de1f443558e4918021c7441b92cd17c6234c434872b0c3e36bc44c8b89084a2adc5e2949517660d34238897f1ced20de72481ef0d561f440c3879f1b5e1a14341859f104246ec41b933f28e62924064865aa3771a0c2cf86851b5e1f4444c8ab70322196ca4a9128a0f3286c4e190790e711d4e19f87d10ea6114c9075195829a4c4a861c3d912d22bfc9ca5031975a0d345c14d6b90d22e124aec89f114631ac37987e108d22f146b58b9e886b02b40538b210a6e15ba0f7c435030e1e7c3b286791c922ad457c8b3518022f54606871d1c0207bc5c4844f13f629ac44f88a30fc211a44ae8bb318d61bcc5e28b9f04de35ae1ec83430f3e1cac46f84f909e607ac0f281ed00fe507c02c82e50c1a0a641298b2e92bb3034137846917aa4fd45f194930d9e520c946444f8a421c7450d8a5b192e51ac28f86a70432245448c89e1200616544e1835111ea14c428441ef981a07bc5d9844f14d6228c6358469178a35ac137444f8e3a2ecc3b2879f17aa38042908a1b14b651ac39a90910f7e40c45368d7927ea2f8c13786cf12ba113a818cb3515f22ad44518c6b08d2430c5e28d6b17f107be606879f17aa07bc4fd8a6b113e228c3f0846928f21f4c94693f529262f8a0f7c1ef0eca1e7c5ea871d1c02148450d8c9728d61cd416887bf206229b46bc93f517c609bc3678902a0632cd457c8ab5113e228c3f087ef08d246ec946941b1789391e1b186389ad71cac626c34307ca237c22b84f28e57184ca3e44359c923034600871d030e1e7c5ea87650a42525c21a8b890e56147c3e693bc8e572ecc1a684310a421c74352872b0e72286451189550e8218cc1b9472b966a1a9c55a891512ea0d34218871d15f21aac10c900312fe26ac82c90a8886b392460686ab0d3a2fe4a418e49181a525c34e8bf90d5610d4227d2610a1a113a21ace49292e303435581870f3e01e421a9417273110d6160835d1766061c3cf8bd518021c7459a8af9156a1aac13387650cf2257452f8a59143a383c66190cf192e10d44bf86a706b2256a21ace470c4607e40fd81cd113a175c21a81a90e552576160835d17661e7c5ea8521166a2ad413387651b5e31345e2919523821a9c52487cb123a07dc818895d0fc2088c6b58e5ca92f392460686ab0d3a2fe4a4b94839082210ca418abea92f525c48142fd839a0bf445054978ea61a7463f8bf9149240c4a398837107205b438b81b51cc907be3ea81eea41f0ad48da82251491113e227807f241e512452450918f9a4242a41c717031a1a12907d20f28e51cae43086251c8e07e40fd81cd113a1fbc2088409123605f43955473a386510ea21801aa4c3008c93054438ff24d22a20c8df12c9505e342868322525092112c22505660baa626c22b067e01e403e83e511be115c6268dd305620de493780e4a32b1a149c5816b003248bc9af508b809e15c26e9c3f103da13ea695d411020e1952656c1a90d95313646f81e512c920c62cf90c88ea7169c8e19427283117460b3868a889f184ca3941ef889e0cfc15a822b05d5061e0c387d11c9207bc60681871062211442087bf18021ea43b28abf0fa617441378bb323ca2f145b88c0103d63dcc3358b570ea62e2421891948ea72ecc22c8dd309f613dc5cf83a508d2422c37945d182ee2dc4606826f0d562ecc59a8ab50ea62f1461691c114b21a9465d8c55195907be72481870faa2afc3e98c0d04de30045b881ef02ce1d9448186cf0ba2510c5c4821f181a2f14616941721d231322e8c451288107be3558902830f1ea42e8850d2906525c72487a90ba207bc5b88bc5030e2ecc695841990d22e220c3c7a91c9217442869483111a0ffc4348b890832061c96481c30942470ca1544199c9217443d4850d290621a45c483ff111a061c20c92c8830f2dc4874821f178a30045cf93f7030e08fc1a58f1f133234c4a4cc63706e107be286948303de525e46a927683df1aac0f793990a1a5234a4a946f176552564818453056a46d45248ee120621064210816d146d4a3665a928d1491106625184a1285616943fb84190f71524e0b78c7f19f6108c37282bb003117462e8886a989b303459a8af9156a2f8c30f86a50e3a31345368d6d291d31364c79113107e25fc1ba851b06a23132a48d0c91dc2167c91b548f830a51ee23c91baa147263c0c241cb80da31544f581ca8bff1fb429d8744839730bc2ff81ca8ba339246068c010e3a2dc43d485d1214609ba9d7c1cd266308d41cd50ed8922124ca1550a38c2a428c46f8bb321da1b54368942b0ff24cc2876c61528fa115c46f876528ea1d4c1a087e10fee1fe4a1581e51ba62e7c9d78e188ba3303438e8b71166a2be455a87650cf22f1461690ed291e) (ReplayFast.packedGroup 6 0x526c5c494170f4a099c3b2856517f20a4c55787d9056201bc0bb87bf0fc61c7459a8af901862ecc26c86230c4a33ec50c8cbb113e1aac6d7850c99f71c746fa450d966a2be455a86ab0d721aec34186850b4a05840b2942b14920bb40fb8c3089b33c647ca8a3d083f1bf441240c381b205dc3df871d166a2be455a867902ce240c93c86ab173e107c5f1861f1b6637ac06189fa883f33ec34490ed083d0ac65c48c07178a0ac49648bb2856352745574293a01e14342b293791802061c60387e30e3a526c5c494170f4a13645d98fcb26f2061c3d2941729361594286900f09b22ecc6008c070fc61c745c48b3515f202cc3d18765291a0ac4149807b02ee117c9b190970d563c6444f862514da28746facc950ac21cd226ccdf50b4e1362158c18726f2301c3e287c3201e12ec286856518021f8c38e949b17122cd455a80b3282e1e8c2ae87a504ce1d9431d948d09b22ecc149807b02ee117c9b1806d123a425c4e98989235a1aaca158f19113e0bb43118a6d14de0cb47078a4114d220b42e5853c8527505c0c3829326fe2ada149c1870f461434a4687a51c5a46b42cf936300fe07c484b942b067a50dc158829309e113666fa859f09b14b366df8560a01f15940c39379180e3004a4d94170f4a099c3d188e9178a527c212900f0a093f2e9668be31e63187c78c4565a6f230040c38c0729362e2405994170f4a099c3d18565155e1f649828be3155e05dc3ec87d70f7e1bec3f1871d16ae2cd457c8ab5111a1d9433c861f271a2f1446b845f28ea3cc43558fcaa71b036438e861f1b66148c3f1938d13f6289c51e91cd070a209c1788329122a17fc490538d877a036469888890d514c165c486cf0cba240c6cf8bb3178a4b2621385048acb505c9bc8c01030e301c3f1871d29362e2405987a50f461434a4a856517c6187ca1a91ad271a50ac7e192c917663e5478c8a6b0d5630fc3429305173d4de63b2949b1ac62e140599378a93b2aac79853799eb62d4a2b2c50d0aca4de226cd1ad156e48a424984d8a88b2f0ca518b86a6ff167c7165097a35a1a142be8edd11fe36e47e1937e89b32adc44c92291dfe1364599932900364c7402190968acb235ca4a865d113248d42b253798a1a5234a4a86cf0cba4e34342946526f150b64308e1aa25716946dc50f5970e38764958b5482bb0c341078264816739246008187180e1f8c38e949b17122cd457c8ab50f4a1e8ca0b8e1d21ea2fe43b2867901664b345f1942d0f7e1f5c557817703ce187c7388f190a7214ec5d98167225651140668b9f1b66030c4fd8a27205e320c1c240c38a460d2c38e861f1e32286c64a82210ac223f407c80c312963b6c0ae8d79034e29b4452542d97c6061c3d287a3282e43d49668c01180e1f8c02a87650a1a50b42c2861f1e322ecc226946d1bea48a42d290eca85b2f8c9668c01180e1f8c30f8e710a5a16244938df51f972ecc78ccf951f9537d68cf90c9286a2922059c1870f4a1e8ca0b8e1d21ea0fc402a86651e32061c3d186651c92301c60087a5282e387487a83f100aa1434a1680b3143238b464c89271bea29a2059c1870f4a1e8ca0b8e1d21ea3924600850d291a199460387e307e2015471691ad124e167c0599363145650ac5378eff1f862ecc7f1949ca94f03ac0a44f198fae2abc0f3814b0292063c78c542d889a2adc22f859f0d124b7c8948146a12f08c414c833709ba204c96490969e3333ec30d86890d0a118c78c52b18b8e180c9ec50f587e2015446b81ed0cd6360ca1690f50da21b548b092b11b713876a4d9417030e1e9413387a31c9230046038bc51c3a10942828aab201d14163f1871d17122be455a8bb308e20d3472e8a6d14d6263c707897f13520e145348505262a102406081ff05ee00444b3897d048e4284587500f8a1a48d42cf883128da467c2bc8511149138760c38e49180e30043f1871d178a526c5c48b3515f2505c3b28e1d11d2527c3df8aaf02ee3cc45d9834d1cba29b450e897f192a403c39a549f9132505a70ec187180e30043f187a30f4a0154a0b87650cd6527c3df8aaf0fb2529c5d98e5d14da29bc50e8e0f14823872a53c16712061b4436a942b294b0aec210549fa82e300438e949b1712061c60387a30a1a2264a4a943527164e34a158eff17660d34a4f8a1d1c1e25fc53480b30c3e14b4383939517c5528ea4f8bb09e63059c7988e669c3b20942f780b38eca1c743f18e1d016552865e083bf1709527e2388427069a39daa4ecc3f173d526e4349416a92f19ac1f580e303d23ccaa4ac60f28d94de69bc8712a90704045fb547d8ca615141ec8a0795fe25a49e9480f849a203a354c06d140e1aa2a3cca570531507e1728efea83721bc9765417830e392497653b398122f1c9d98bb4a72b197432953798af2194a946c60f0e2149865f0810117c9483e226849126f21072900c7bf284d061e0c391f39c92303a8ddc739199e2c3a812c1c32049403e31285609ef70d348f94dc99cce059c187841c998f0d344aa4a3186761fe49004a2593320e2a4aec7d12386257444c868905aa4f5c9b7845f02e125763e8859f24ed212e00e8a248f9f48dc24884f68ea7286c698900f13851cae1f2822b053110561a682191b92270a0f7c90f2115061e0f7888d030e1e7c40a87650e5639246008bd50e3a1d4c20a8bb31096)) (q (ReplayFast.packedGroup 6 0x2e14218834d02d61e6c5e88521180a1e745b68bdf01fa47145a9923921472e145968af1155a2db45d78bc1273a4efc1dd90a2889f05ac6c2844f0e3a2edc3cd8bd90f3a2dd43b29101299e40fc43394ed171944060b58d85089e3ec61538c10889f113c0b5871d0f362f5c5da879d0eca3ec4a678be50c3e219c5c59333069a53aa7d8c44f02d62ed46c2879d29c93a461a693c2889f05ac3cd94e1299e1e743b2844f29b23a4454a8b1517522d8496b8ad9174e2e945bc91330a6e148461683bb087641ec88986a5291d3a4638e879d0f363a445b28bb9268a3ec45be4e918f3a4c7c38e8e91206f2d9c5dd8b7f07760d347064e91a63e1d9473bc61f0a6e148438e81df069a3e549208a8912fe289c3df9413113a39da62bc3532201223e4e289808c6f148429b8f670e3a18dc3a1827b13ae27544ef8a911722286c65d8c991aee24247488c2d219e44bc40e8c568c6f2d24a558b44889f1c740b5879b299e1e7477b87650cf218dc54a8b1517522d8496b8ad9174e14dc83d886716f2113c4eb89fb144e1d0c32391e1168e03ac81b81ed0cda052231bc71d02d61e6ca67879d0eca219c4478b65268a2df450c898b069a10c410f863706e5398e46c879b0f3a3bdc1fa81ed0cda052438c9161037e4eb2447c71d0f3a48e44478b67169a2dfc1a684311acf0f04706488f8e3a1e743b285370a42187c83d94ef111e2d741a68e631a21223e30f85210e3a1d943a189d713aa286c7ca8c991aee359c867873515a22c34a09823d1b621a9c447889d081953be5a18b4129db0d3410f94eb92aa286464b523983da19b491c54e98a4209eaa73c20b008d539643380fca9b7536c9d04eaf8a6e41ec238842b0e3a289c5168a1b1386271486786a71d5e36c43f7840ca9bb187c5b34c578e3a51c411e94dd0a6e14d45908c56a9c749b499d54e182d636143ce886729bf03f49d054dda8e247843a28b110fda315aa6dc0fd29b3219c0b5427b809a12041da827aa3e733548f9533194be2242831d33120c547ce8f98638a99f197c7f854bd8b321a0a069c3530e3a187c4978863151228ac291851b0e8a1d1c4d9853b048a320c0698c2ea3e70624354493f8c26115a280c3a9171105ae280893f1c921434405880d2856127c0b587a3917e22c20b5c5010a1a392449f880b101a50ac24f819b0fc2300438e85850f4a2ecc6038b35156a1d9460687c11b5e1a14341816b02c206e42cf87ad149247cc8de807f03ee2f8c5cf833d06a60894212889114be2984707897f0aca1d143158df28a03140443487a2a84336bc69fd35d0d091e8e2808e49127e1434406880b28562f14600871d0b0a1e945d98b89069a1e8c342878d029a06e48de8b9f205611ac4d593128f4724fc2c287a31c922ecc28694bd0afa042c69f811516ae2fe45cf93af88d60aa2280ce49127e2f14600871d0b0a1e945d98c070eca30343e091c10856297c52c94d7143a330c69987350a021434406880b285612b46008e0f0fc21d9443583d3275d4e3606d82b0927f1434a1094cb127d39f607c80d51cf924fea1088691c92143462194210d0a2f145d9858522624e345cf846b06a605346d78bf918021c743d18b3515f22e2460a842705522d5ca6c871d0eca533c2be893f269203ac89487bf071a05dc4cc8a1b1a621cd464a82b106dd536681594cd9356102a9c6d4cd271950867248585180e30343e08bb30a1a22dc6218685248e05340dd8b9f252e50ac24e8bc4a53b127424f942aa52f0d4c21591c108d64a5a923d247253a4e369c688b68a032be455a8b9f06a611ac205840912fe07ec850850101825082815d02b17c5535e19187e71c5d53565e18b9d1d3e2dbaa69c0df012d4c4604f9310a9a312ac45b54cfa4623b7aa66c4ad116d25ee26384c905de06744bd54cb917e22b2a3bc5b528ed53265e18427170d531e2f485e50a22026aa62c8cb1b0d421e4659086a98716945655247a48e22daa60c317093e47b450b8a5320460d4c30f871d12a94b264588317259152fe2d28ae2a97b0c5c918857d0baa36e2a5dd3a9021246f2a5cc1b5037e052284dc0190036426aa5bc3e5044e0de2a5ad2d926fe2e72a59c49d093e423aa58c33d09e152be0d9839ca95b2ed45f28ba10c3e0d4c4aa5435a86a3002a55ce9f190247820c6cc7f012d05c60d8818d02e14c165e08baf173610ac982549f836a12ba2c2ce490a1a1614a4f8e4b106a3a4aa4fce490a1a1614a4f8e9329531f447e1549f9c961432a4ec803115d46761a984312339470e55f91c2a82f10ac2349417173e0d4c4bf89ab24a51616286858529373924a4acbf9286f1a7460654359d3e2e7aa0bc4ad095621d4a1540058856296c4d491c1000a10229c6c4ab28554dfe1a989c2a6f30f0c56f4435965a10d458e534597962df430f8cc6a60b0d4c20552cd895622ba964c4ad211d48c637181bf037647cc34546378c6e1ce28f9c57d284946b60f58716a1db0fc427c5097894e32d404c500fa63e22427b2c5a71ec93f2e3b293449eb71b8c4564df5820e0112454c8a924621a2a49fc6e30cca5044083857c8b0b1fd449f4565945629043f381cd05e2209a286c0b323e511863e18461122913662c2814a88c324141b890030e6618e2158c0d50ac10a4e3b28f5a830f067c0eb40c388c24b32059d3791802061c60380b316ae) (ReplayFast.packedGroup 6 0x2d449c180d9239a3e941b98b6b042608842b0834305463154077804b129e07640944f1d8c3e1c744978c7d0a421daca0992bb0e6a1f8482740e59b5203949da4ef38fc2376a6d4c16b11b6222c33186850d0643bc410865b022a44a479684972255063e1d58ef281cb05ac46d888b03be1a149d093bb069a03943378edd0d3a2bf459c8b590e3a1a7c30f80d91f2a25544fd89ed13162cac68880ef0ac2386c6d483c106862dca072d3bb287a14dc34e92d30e3a4902063c0c7031e0392742c20d0f7532a62188e0c958f30445f2933723a22ae457e8b3917422dcc9698b8b0e3a0ea47794ac5a5a64cf20b8cb6f17622ffc5c38bc319ee53520b5c16b10ca05c2553d3e525b5113e9e794fe858303f45d7417182e22ebc60194d9170a10c41a68ac502d62a9c79088c3115a113c3d08bd1058214845ef880b118622b418b8a17095a421c0da8b9b17821c541d3866d1fd22d4a227cac502d62a9c79088c3115a0c5c3f081711806113c5ff87c129b22e143b28b6d232e2f048438ca8958b05c4a6c8b85154e05c4602817118062ebc2278bff165a2bc4556816b0eca1f044e08a5f143a27c413887a117a2533c290903b17be1cd4110861f0d4a18e435380d522112a9e0b893b495470ea41e08b4491e72a9c78f48879b7200640c9457da3a22de49e38b8c89ab24cc6a142a7843225ea0b8d4d9089e05ac0b88887054e0b043d0857d0cc603ac32991151186231478e84d5158a2ed226acf1d23a212349dc87c1201e297c50e899b1afe4f2c5af42c1a46205aa153d4d9110e47440b8844f02d60a9c3d082c1176a2dcc5d08b8b075208fca558bc719ee3e02160c16b0f4212348e8876509aa23cc45888ad08d21f841608e0691e7230c4628e8485831f0438e87a10eca2a8c30f88f3151225fc4aa89c30cd24a3401789ab1432289ca3a8d3328e20b049e292dd1afe2c245af86a701a6054c2b04aa396fe2d9c8ce8b9491e7187c4e18a270e8e1a7490e44d58e3a2ec487b84d5118a3782153c17102d6113c3b28679054e2ae459c8c0917ae2f9455186fb118637848f942a782e205aca6c844f0eca23cc56387c1054e2ea45d3852127423dbc9864ac7958e4ee47b7c7e11edd23ce227817102d6231445688b1093a221c9f085d58baa5382443c17102d6536422787650cf2478444388f30df63c844618469115a3eec3d090f910164b2287cc7e10eca381e87b87c11dce2d845d28e0716f13b9e773861f263e1f0438e900f1d96297c50e8e0f12fe34cc3a3834d04d22d7287bc71d17624b645b78b8717860d3487c4fbb8fc253ec3f08ac70f820a9c5d48e77a3b22e9a563c71d17622f8496c8bd3170e504c1a68932910f05ac563857d0cc6044c08a86530a92151488a8db92822221c2558fba958f05ac7f888851162370c87384ad0c6923ce3b28e770aba1e8487b8bb515fa2ce46048b7317f62f945c59333178e1c7430f834d15b60eec19584271322262c698838712de28ac6bb89bb08de11b413e8cbd158e23ca87bd3b927423a163e0871d0f421d948078a5f143a34cc39a946b0a363a14773cb7f069a3b9a742ce0f0e3a51c430f897f20620d6c1a68b5d161a1a7c10b4e778eca2a8c9dc939f054f1f0438e900f14be296450e8db5268905c60b581710f42113c3b28679054e1beca6794f51cc228960ef8431069a44045f08c0b1cee2f4a153c16b02e21e842278765054e21fc7f84171a9b2113c0b587650f4e3764a6d866911ba05c48e88a251eb214b42bc871903da077c87b8aef16e630445d0933729fa1c747424aef95de398287bc71d29e528960b894d923a2536c0b5844f1bb223743d38669251a51d4160876503be540473090f718164b645b78b9d0e3a0ea411f84811f2a28920b8c16b089e1e9ca6c8dd929b60f7446e8669251a51d403c92170e2a1a1430481712252125c1ce5501976a2ae457e8b3918122dcc6088be5266653f41a6871d0c3e3e544318955144e29ac3a08a19047a17fc8428d811f8a245445386c9124143de1a6871d02021f045ba903f21ee35fa880c71d02021f045ec903f0a422a22877c6850d06208498d45cf9cc24be47308be118162ac459892d917a62e1c38e8521069a3e5454492bb14d61f342d986a721de173a153caa322020a9a577d3c916ea2e8c5c683a915dd3766a7f93171cc204046ec54ffa74a302aa7ecc090fc630429b0c09f26c153ee55c8b3918122f5c8f98be4a9f3237427954f7976a30445fd8b59178e2e2c99a82a8a9eb2ae459c8c0917ae30445f287e323e553ce5b78b9d16aa2e1c10f80d9193953c600d8c1c9a4334843a254ef8bb253b62dd8618a4633fc444288b1115a48c487383170c6953ae2908bd8a3e7187c2909413261a289c3e287c323e552d61948e2ea59f2ec45f092d9259e2d545ce8eb1296a27eaa70d0872982007400d8019143200946da8a44a5f31f040808bd925f22f22a59c59f0d0539869708bb695472fec5f2871d18122ce457e8ab917ae14848a68e610d661adc4eb89d51436326464b873528260b4455154ab918a22c4456880b296513565b78b9d296a135297cd2f91b694f8646288b1115a127424f880b2787006400d801d27c14eb646288b1115a127424f880b23d947864628d86a20304049dc444f889e300c0b58d85175e1e743cd94d92202533c07e5101975e))) (q (q (ReplayFast.packedGroup 6 0x33321cac71d000200d4433861f263e47444bf89ab072a3c842349252872b187c8e8897f14be403c3e08c0b17862d545ce8df7170d000601a816b11b224041d2800107ba476c1f483f307ea533c8e88395081a4b5c5bc863796c22d1c0198ba6881b1c742068bcb16fe32a45b3440d8e3a364430f89551386453c50c898b13aa27ec5138db328d6101c62c8435202632f478e847f16ca3f3c5be439597be2e145b68b5312662f42000c03511b2000432f8ced299d000601a89010c6e0f5c1f083e300024b5c5bc8b61168e00cc6fc4001920218dc91f83e307c20f5c01a931f00022f7c5c28b6d16a6187c1a68033238a2f44289866907290006480863707ae0f8c01a83a511b221b40b5840d03be361495d8000881b1c74480863707ae4c7c1f080350df6103481b8d9a881b240431b83e1006a19a46c883d7263e0f8c1d288d910da05ac30f8d8500022a345688b0d16f62d0c5be8b8d16ba14dc238907b0e863abc4eb89d5047a1a9c352840d1fd518de01a8901074a18dc5d792d7174a2e3c38e8c7b0cda0fbc1fb92bb16f247445b093fb174d31ee5d28ba9175e2d1c63d8df9974e363e33492ba98f7148429b8df91d622d844fd83ed19aa34445bc463792020e9431b8bc117362f7c23583531b1e31ec5a983ef07ee428c6c28c049b1f10ac4cc899b14b63614602944d112118de01a89010e3a363c31b8bbb085646741f783f7257640dc5e5519d972a0d4c5dd846b08562b945908aa111b22d3495d8bcb0a421dac6c28be71c2609ec5bf83ed16cd18de38e88d902d6187c31b83ef07ee47444e18999144e4aec78e940e8c6f187c38e83a511b205ac94592bb0c6e467295dc8d919d94a2e46c8f211916200c8e7c4af036a1c526c7c71d006a240446c86fb02d619a4336919d1b1e2a845908ae51776366c5ca842b0ed60d4c2358d8518ae473c70983ed16fd363e46c86690cda467438e83a50c3e361431bcc571ece36cc8e8835307da2e4c5af8d8f0c6d36ce30f871d138626645138c7b1e3a2e4a480c03511b205ac44586690cbe19b402c8901175e2d1c96b8ba71b662e9443381df0e1a00cc5b04db391b2222c3348ba70ed6148432f8ba90a6e1c743368b4715b22c5454a81df1b0a036468883bd176e36cc4f887cb0f9a41eca4749338c3e00ce1e08032920300d40b588d91116197c499866d0cd2016437d886703be0d34218870d25162db45a98bdf12022f42945c1df08620d3438e914f242e366c918cd6716cd485e06c8431069a187c4aa89ed14b2262c68889c10e660dca386c34305420a8c1059223046213ec173870ca39f366c5ca94e916cd46765a28353229d24ce499803498af40fc5ec8be716b62e8c29b8c56926705ac46c888b0cda197c334886d10ce077c98f834d1b0a24cc5568af1165a2f045a98c05273a384a499c34d0e3a00048a783bd177624cc5dc514f8e3a2d2c5a689338c3e03964998f1c80030d3498f800101ca2eec5a4914f1771039638e834d01ca03641b789911316263c5158955268a3c7481f8b2115ca11c40c240e5869a2d6c5648b0516962d3423880e4891b0e9c1d58b4881cb06147078f1c806b00d48e794ab006a473c8f080e5242e0fa41f9848d27724ed434e94030f822e0c8ce8b6aa42f00d48e793ad006a473c0ef80e50862485c52c88910f824ee290bc8c502d6077c44588b1093a11a445691e119864b740a6868b0bca281ca6051cfa39e02dc01a51cf90ce485c01a80e5239e3fc4333869d175a2fdc5df903117062d4498f87c1077a4a2a90bc0e50d3a2fd45fb8bbf20622f745c1871d0c3e422461e5195869a077a74fc3531e7e3a7a503c6630c6a06ec0df94250d1503966c28035806a281c9da8dc7221244ac5da8c11178e4cd48ca8dd901ca2e2a8cac3d707da4f42503d3b502d600d48848a0711ce222c4339195176a30445e3933529fa2e2c38e82a91e62199c5ac5195806a44ae34e910997f62fd4a418bfc9b8f0fa41f992e2940f4ed401a886725c61a745da8ab915fa2ce46088c0929fa2e2c38e8767069a3cc48958b5901b2281c5d083ab187e29b45358a6f131e25fc3a98a41120a36fc110901f1b8d281e01a8bb51e6230248848bd719ae07cc6ba87bf1b5e1a0ca368a070b4a4d8c24b908e9e6330445f292d31e6144ae0b586671ede3fc2884c6630caa194ca3e81150a92151424b80769edf19bc02a81f31aea1642072c2a907ee2d6201ac0e51ede2fec5548aed16522eb45fe8bbf085611c401a8867170640c47098b512106199c5cc8655074e03ac87cc1852167266c8d94e13877a384a4e8c9d1030900d67b78bf517fa1c740728bbf17f62eb45948aed15522f7430f8867170640c47ca897f14d6297c992803518d64b2c353843d0fde1b24859504f86a6270c4cc8e229f030e9c6784f6f9ede219c072869d176a30445e3933517160d341548b592106199c5d083a719e21a144d491949edf4ed443380e50d3a2ed46088be525a62f1c5c5871d1b53187c563cc6b06af3e5453540e590ce03941d283f307ba0fd41608ac717f62eb45fe8b8316d62e6490e8adf09020d5a563d1d1158e459c331869d280d2b1e34e8ac681cb219c46d84bb02d6222c6d480e517f62aa45768b29175a2fd45fe8b8317ba40c4218871d0c3e3e544aa893b13f6289c4f6898b0d4e1a9478e943d0cde) (ReplayFast.packedGroup 6 0x2a405584ce8187334c000816b0cf22ad457c8b3518022fe45f18b89178a373460380c316ae278434f871d125927865c483a521d230545b8805513c22924082839d095a12ac9374a499b5e29224f0c969049e12ac1a442418fce09043a3492d8cf215966038427069a2f8c30f8c01166a2be455a8c13056203541b789911316264c6988c7d145635dc67089bb197a18e48168565192a1f1449490468acb08843998565208d0ac6213861f056226444c58d3118fa28ac6bb89bb19f632f434d902d0f8a245449089298fce461c3a342b1884e0d3430f836f1d16088410c82b10d36109c48a8c5513c223b429c892d137a40b44948a2d0e961d148c38db38fca30ba494c9c5125219043598594925b14e46bc8e0f125a32f42ca4cd38002334c6d94e0788f21fbc4524cd38002334c72586791b9a37e66cd8d271df9373655a8af918022fe45f18b89178a303c9cc861f069a109c2388c6b14da29ac6bc897f13523b6c3918725262a1a7c0d290931f5d36ce5d98ba51a4e2de2669c00119a62fe45df8b83077e3d72669ccd3178a366e6b18bc099a7334c7818b8499a7349ca1b484992562d42000c86500010d563f1871d19ae1f142fd87671142334c20a8a6f14e22b445868b7b1686290450a81d3105a1c0c1aa8323202245d220ac7e30e3a335c3e187c50a421d9c4508cd314da29ac50e89d9192e212479384149b2f4eac5e78bb916fa0aa45a54d9188e2397480b93129b1f19548fe865a9abb4e1c5cd4ced8cc61954a308652995b2d6c5c682a9179132a642d8f410c2d327645688b110ea200c5034c7b9c6a0a82638d36518b316d43544c5781b20eac6384aef8cde486a512c66d12030fdc44545d588e231ea2e7c48d07622d0a1ebc99d12de09d2061c427069a187c0e983bd05522724237846d1316264c6988d77142a26ec75284cf185e0ca48084035a6de3a12000c16b006a0004601871d01863d6432f852d07ae23742be886711162d640ef83dd07e603645d08b732666135e3b68c9c87af0e547ac852d0cbe300c5da83d72576533a1ebcbc718223024a7e934314d1030e0008c03176a00d437d816b0cf22f9406188dd29560f5c5eb876b29ea465407243d791ba1c745da91db0cd230244458767074a0f741f483f3295a2e2ca808b7313163f82061c00117ca187c601871d176a00d40b580c318220f5c9d98a6b1f2a077a1ebcbe5180623646c78bd701ca0d3412cc8671715039630f871d01c9030e05b8001806a05ac061865f0caa000446e857d11160f748b14001806a030c0008f590cbe195412c83d6872b197c32a83951eb10f5e5d78e61072b230c88a4259818600d4a6780c3006a197c32a80eb0c76000437d816b0cf209645ff8bc10f82470452f8a59131e266c65d8cc3072a230c602939d07ae420c5a98b2d15e22ab465443d7980a4e745ff8b2d15e24f8c98290fb1a6a32b21cacbc10cbe316443381df173647448d94259818600d47ac85450a92197c32a80eb000205ac1ca88c309ae420c1eb8113022a504403b933b10ce09641848dd9054215ec38994650d09135e26b81010f822e8c5e491c110ce0d4c52f90b31719135e6058ab115ea2cc45e18b9d26ee077c206c353074e43e21cac0c3006a197c32a800102d6222c4338fdf07ae376477d9162818700d406188dd000205ac2068baf22b639845d488ad072a1f8473b440d82d600d4061857d000210345ff8bdf09ae2d4c3e08bd10a42077c2188d111aba22422bec8dd0cda0fd444544d791ba05ac3348395111630141ee83e907e60fd49e4440d806a030c46e800102d610341ee888b0cd247848058a24881b1c7401a80c311ba00040b5840d201615f444583e907ea474496791011e4222b424e84d70bbe53822bec71d11ba19b4967810118ae3c84456849d0ba9103638e803501862374000816b0cd2222c1d283e907e60fd48e883950e8615f44318aef0e822b7c5b7439591ba19a4445913b1e41030e000803501862ebc8ad8e6117523c8446188ad0fc20c5c8ec8ba70cd20e54a4f8baf22ca3982061c001006a05ac061840d155a2bc45968bff17822f7c5e887c10856187c3be852123821a9c3528a5f14b228744f8898f1976330c81d87350c72217c38f87210b9e2e6c48088c3180a140c9ce90fb23ca102436482c51bd9240662c88670cda2e146888b528b9f470452c8cc3085611ac94b840901764432206c0c3000200d4805840d11862892206c001006a1bec43385cf10ce00d437d86791f7622b2061c001006a05ac33480c317fe2f043e0842b2382297c52c898f1986103462c88c303be30141a6939d24a510363e08b9b02e3416494b40c3806a19a4000871d12021c7401a8001081a030c01a8669000205ac44583f707de05c46ec8767115a1f8477340c3806a19a4000816b01862ab45788b2d17fe2f045ef8b530f8210ac4488a5f131e266c5468b9b18b2230c602939d1953077c63dc42b069a384a62cc88b10ce0f849df4a8d86a60ec46e640c3806a19a4000871d018624061ca840d918610343a1d2d9020240fa1ebc3e107ae3762206c86703be0d344bf8a5f201e1efc3e0944518150e56000803502d6222c43383e11bb243dc79088ad0ece11a43f08e0681871c74000839517c22c845728bbb1b2e2e545a687c108560d4c1d8889125fa297c0ef898f0186)) (q (ReplayFast.packedGroup 6 0xd740798a53169a44c45e580590e1a48c2898c6691a3a005c31887bf22622d9a079c8dd069a187c07289551386296453586a71382147c35287bf01e62f6458e8a9d15c251fa079c8dd0cd218547b980f30c611c361f9870d002d44ee3fc8ece86af0d341ab8b2117ce2a845728bbb17ca11c421386a50d4e31ac5368a6b131e25fc52d89a90c4a188c31990c108120dcc48c81fb11e944c61d28a76a243342c4e44c59979227245ad43578c3e0d341ae8c59130225544e189c514b229ac9fa900f27221efc8908d1d06ae1f046054d1d91b21e6c30a8d1ca2432ee46358bd8825304a4432912093bb27742b851218e3a4ed2786c8db07e60d0c7a186f703863c32886c86527413a8642c8ea110a53e8e425869d211d04a609488652769063e5358c6a8253030c094818f18d34dec7d1418f98d2063c88688651cc22ed2886cc69031e1aac432861f221a1a745fb901117f94436a7e8f3098d31b9c37488c518d211fc4254c698d3a02da23fc49d20c9063e43293a110ca1aac0c788ab27760d3423f8c6917ad22ae1fa866f0c61063e43286ab221a063c9dd834d0d56187c4558aed16522d445fd80d91f2a10c4431895513f61d044f6902f06e6344407786a70ac122ae30f834d06ba236c355869d16722bf45ac92411f2a218c4aa853713f61d044f68bd716564d9434f879b01de158470d920907821bdc4558b72831f4eec0c78b5117f62e642188de8831f0d3434e8ab916722bf46088b59266e063c5d0510d8d561b9c374909714a63d84886902307ba126c9d4510d9bd210c44ae908ea12f127479bc8c12939378e33780550f423e1437b81c1036e3bb21abc357207136a6319836e9ae7006400e801b1489331e6f186408a0b45bc7544129818604a42828c7590ca2ed2634c5372481141606181290d5614144328c59978e2f946d48c108a0b030c09480b689db52a441a42b185c2215a094c88d27420ac444691b102520d3434e895517ee296461e42b1911a4e84355834d05624dec30f897f0d3a29b45df8c6b17f911fe1a6861f0d3a31d46ff42b18dce1ba446087f5115e0ac430f937a85630d344aa869d14b2262c5df884b25962b6c18487bf16d61e7442941298c3e4eea061c00118021c7406140f389da216a061c2b101861bec0008bb317c6187c6008b35156a05ac33c80f3111a235c6638a1913da25746038c1321ee1a0ca598ab70f1622645ab8aaf1a2205dc62c40f3869a2f8c30f8c0115f22cd455a8c0d08622554431892f138628644d089ad145627ec0798c0725da304c3e0946b21ee53143538b9f18aa33ec65e847f01f20e4c12292dd02a630ba079cbe30c3e270c4fd892f1456255449c898b13da237c0728bd51ae618545ab80d91f4a34441b7837316e2148c35383a504261cc407983430e2e03bc15181c7009604a2158c00118021c7406182b1111a00045d98bc5084e1bec1a68be318022cd455a816b0cf23cdc6038c130a0a303c74288bd0fc22034405909728562f540cd942103ee44045ab89c9077a26444c98d3118fa28ac4a089bb28ee43dc3a289290d52514c63451018cd6078c38a4505980e2ecc213835d042a141279bc427069a187c46980e512aa2f544c5861513921c443358b5685630004600871d0561342633586151e6d0ac60008bc500022ecc606834d17c6187c4aa8a59187a00045d9842717c6187c1a6895514b222442dc86a712fe29b40618c01180e2be459a8ab50f9a31541588c0f1cba31ac3f786c9202e30ba158c7f5118e505c45940c38002300438e800117660ac40614a498c223422158cbf917c6187c6008b35156a1a746068cc71432292440a8f95144e304c66982b0a1f3303c9cc90118fc63c62669d0f720210ac630f8af9166a27ec5358cd3197a0ac461750f78f8a088464a42b1a1f61f9c60787471c8609145cf40c380022fe434e800118022f8c5d9835d01862f5429b8679178a2fe430f8af9166a2ad460690f7180e1dc42908e5f13ae286c66a8c970c7203540c48369056143de33c80011766392c6e64e138876384a81bd24f206d0c9e46b832698af0d2c62b50b38dca4c2a754c0a91d51426e3b594129a0720147ad8def1a0622b4376909aa147201446188ad0da61b7445781c321372ccc3b18b3f061e1ef47e185bf23b93ee61c680fb01f24b1a230c7c508c104c61de81308317347c0c541cb9f72072a221c3ab0885425e3be91f2881b11dc206470d91be1c32843c89b26493d4e1de8f5291e70e9c479507b866e483a81bc3eb29750c9e434832680b7226c02d50178a7641ea809c76729ad3f3e1e894e29cc7398c2be433181560cc27ddc49128013ebe0dc92fa80ef007403b4ea980523aa27b4c7b122893d7646d91da98bb3f7c7b44725857a317210ac35d0429090639282409463007484d470b8e1628c211ec76d04793c9e940814494ff0d3453f4f1d869646ca781c80d212d3bf636f90868e570cf43954ee7869a4d2a762c61523a93abe12f8ec49d4b0ffca0a45cf8976173a1cac6cf07293a163699130982b0d7460a4e798bce4bca73bc6d9256537960d8912099a729ac4fd86b71e2a40bc60780fb1c862e7a524cbf90d3a30344f0cc0712bb23544ae40f3997a2cd457c8ab50426086410f822116e2315448a834311da24b429c8b570e961d1432380f31bc924b61f88e78899f) (ReplayFast.packedGroup 6 0x270c497896b1332289c63e8a8293c321b45638c6301ee219441893b507fe1a744f0461791b60d0c3ce83f31e1a1744481868500fa01e43ea844902da509c42d84fb165e185c3c481f0950708f45418275071617fc244833093c3187c46d8b8b15724b4c38e908911562f5c56285210ed627ec96a91ab14360d0c3ce87e113c21cd2418cc6310da2b1c24783dd07360e74a44807b00fa1f4c41892c51efa4aac3ce8f0d1c7d03de43380f6a1132ce45d0844316b103de631886d158e219407b88c518861fc4737d19521124f0a07bc86522121a748848c6310da2b1c1ff8c0317162ae460892d316722bf460494fd229a2f5c7378fa908862d6407b8b730f42378c7b740f781ee4722221c34b0c3e37ac4fd8a031a62250c2214e6f9822123c1ee8947073603ac11a8b2b1cde0e128edc0df0206032a8ead3d11821322664487de9c5b169c7164c6390ce318a8b8c77122e145d63f881a322ea285a744cb2f1b723a2481148a991521ef28e2c43918a9470e2398323099946ce29c944e8437243448a8051043609f28cec167084542263748cd3895222c211cc34b12fd03de3b386b50e3a187c73885390a7628746bc8e0f21ee3604669869f1db608f411c8919185e03dc47a5047947e20b419184bf0d761ae482344bf94da28fc5088703114a12fc41650459436334a20fc767083d072e0e99045039534066808d7e9f730d2c23b83a71f71318e4328c62826324f44c7813098c7318c4368ac721122e145c58b8702022e343f88c431e0642d28cacc430fe2423c781c4a922e91fc6781816f0fe145d60b68e41013a1ba48a2818ca2cb129c2548a50a28b169ca0c4f03901a0aec78191278b4e1ef2844cc6321122f945fd8c0315722bf459c80b729fa302430f871d18224b4c3b3869f1ce214e4893505f8e3a187c3b38e710a7628fc536869b1c0e2a3c490905f1229449e3b3871d113e29b450e883f12fe43dc34d9126a113318c8958c4327764ed4631886d158e46c484484a50d3a2fdc3e08767187a297c6ac8b6b07c22c2c1ce82532289422638e861f0d3a2fdc5cc8c3d069642228a7c4a7101a206a8a2cdb922771ba489f47e59c1e266c1a5917912fe18a43158df311ea1d143f28924a26312f4732847501953cd61ce8f35074543e6451889f08d21f8465a4c63a1f2318c2f1886d158e470c0b38688a15f42bc96550f998c621b456385d18b4a17448e14c6398c621944368ac721f21bdc25e81bd0382070c2118e650d12119c0cb80cb1fd543e64368ac710ca44fc7d19065a84e1f5448150638d3a3042808cbc917460e9c1a5843b180a2dd49008a769fd7169c15e809698c721944368ac718c6230443a8d850dd23e8a7d4d35917413e5e33691609e3351ec4514ed1905a1f0c2fe4e0386a63ea26e6c2a3053e0c1c1324ac781662b1c5fc8b8910d250da563c0b303bd27966f58e03151927863df8852825347048d840c383fe484a059c0c301e630045d9812913c21c743698c0f01662f8c60086d3181e1b54368942b0c3e1aac4f29011180d279630f8f9513f64fd45ea833b2275278607980c302521b4c5d98be30c3e3004355871d181e2b1c5e2412981e6300438e80f317f22ecc5f1861f1802030c09489e5292a278487c8c0693c320544f049e58dce3a4c94e9437117e41922b2c3df252104a60798bf917662f14061867906ba373434e8c0d02521a7c7498565074a0eec60a8b71095631b2094c4ed1d2503ce061812901e6279438e8bae93cb1b4c36886d50d562794432871d17be285c6028c0308623b445ff82711da6297c52c8d79197640bc9b480eb1a993b4650b8bdf11ba1aac1ae8a9706762d4c6f48b9b07ba125c38584f8955b0fcc76849e590ca217c36986d10daa1aac38e8aad165a285c6028bc118060bb49ce91e511461a943538a6b14b626a48608601123a25f4686459599724fd2079c0c302521b4c36886d50d5603cc5ef8baf180a187c7ca8a6b0b2a27944328c0293cb2f7c30f8baf069a2604670835d13ca2a5c3a18b5317a2387e2908d1093cb2ebc602834d12aa29647ca8a6b165a2ab45788bff13823c643538e1f114616e43f48fc48b2b31ac5e045158f3a2402079c0c302521b4c36886d50d5603cc5d492d7176e47b428a886523da4b5c5d4835d0b2a2e9c29b924123a20f7424b839d073603ac12990630ef22d822cacbb506ba1d0c9704515976e19e44328ba505da2c5454a8ad9176a3e5c5d3853727ea490480b89fb1af20d3c1a88a6d0d4a228c23d8403185e279447885950a2a14227cbcbb525c219a45d28bb505da2c5454a8ad906ba236468e879b0f7e222c61d8a5f14b225fc65d834f23a20d4445183e307c211ec5a38b611be61db47f540f390ca03ca1abc6691f2d03ce1a680c302521b4c36886d50d560d741ab88dd01e62f94608861f130225544e189c5143229ac9fa8bd70cd21d0c60494fd114e4cdc1ee888b0eca1e8487b95008e872a5c3cd913081e71b5436886d30d5603cc1a6874312aa270c52c8a6b0d4e270428f86a50f822bd45588b3128fe302a079c35d06ae2a5c07951318cd2185400b8dff80ae3e8254bc8dd0afa07b41fa866d11561e7477b9161029605240828db901ce0cec24b8a9681e710c41a680f30f3a1e6c6ff8b4d16ce359c5e54dff869a187c6ff92170a6e2d2a079c431069a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44441894de8a0b04341f185049063219443381df01ee044400086e50dc21aac1f08db704a60e6c2348db713c23ec4a7b88311f8536de25a93a89b2f0ce4541c25305412786086850595063f8a25fcc030e3a365a088c2af01ee044443281df10ce36dc28286e10dca186c35584be8c3738b460844bf87fe205425f8bc721aa2782282c0f70a0a198c30d82ae9b6f0abc28280f70cc637f4737861a95af169ca0587f915ad27866018ab917162f1c5b98b3917424b541a5823f0a46448c4cc8a1b1a6235fc7898db71465141608882af01ee21940ef886713c20ffc1aa85050d561b843728e071c5b40445234e0787fe0d5425fc69d097d278615780f70a0a1b843728dfd1cde502c00d8019110627826fec4a1284537ee42d885106160d126ecc34b1bf922964308032897f2efc5cc8b6b1bf62e0a1aacbd70a424b52088c111053b2ff44329062822303dc157829d0cc6219c2ae826710ca077c0e58355097e186c372869d16b22f1c5d0811108ee0d2c15e94731ea62afc2128e668c3741946e28655227e36e21aac66310ce0fdc02a835520ca371489f888686ab015437086e5110e508c19c8b330f11072e33183e106aa186c6368dc5026304546dc4111902a300c55c8b5917162f1c5d08b3915fa0d2c23b81311ea628445368425086e10e408886ab1c0e22943f681ca8223195471694110222524c98e830f23690a764328fb110ce0a726d4d31b0d15365e3b58c968c6b0ce4150429d8c6a0a741574d8f869610ec23b83a719e22a9e698864f9b52270a14ec79d10ca03dc0ef85050d561b8437293b50c9e0fdc25f869d0539193e327869d177e2e644258477284e20c63df90ae8c9f2f1c5d08bd7211e1c743b5852128460aec19c942716662afc14d8e67042610948dd4505a0ca141214ec05916b22e2c5e38ba1077a0a746be4635855e03dc1f08c6d06aa141230dc35507c224c432d8d8f073a093c34584a3166605bc983435587c231b41aa8e6e8a0b174489f863486ab0f84636864e853b29b41aa84771336263c34e8b591716423c1a58f1f0672386c11a8213053912fe5548aed16522efc5fd8b9916a22e0c23b844f8696384a1aac69d17410b4e3b390fd080e407c38e85fb22e2148464b82cd0ae21c0c178869f04d23aa478042c18b1e16342e0861a855f0abc6ec82d306aa0abc6ec82d310ce3ed407e82c116c2113c5c7435590ca395a157cdd905a6000435580f7055e198c43391d10a0a2a9c656883114da24f44c7899b1c1e365c25f83a506aa3b8a25fd1d1097e29a4296865701d638fc7b3c38d217a4e6a656cbb7200a32b45fe4d97975a2efc5a88b83084e2722418d36b1d764d4445245059df60d5643288e6855f0b4c432850510ca19e407b82d300021aac6ec82af2212099ca1e8867154e12fc3be8354855f239c133811f0cce0fdc433888b22121d941578505976e301460592f9182112fe7be8bc086ab0d542828ba486ab12fc6cb847106a912fe3f18ba7171e14842fd871d241612fc66b8a7113b21f0c3e28a15106215c25c2c427137a40b4263869b0d3e2c5a157c2af174a2f045e1850597722dec7b38414855f47441579369273a2ffc5cd8bd1170a29b45388a73074e14842fd898f13b2285448487030ae21a6c28242afa3a20abc5d8937729922cc457a8ab1173a2f4c5c38ebb0e3a0e9c2908e0114da29ac53990791336242478f902d230e30ba157d1d10fc6420c75d8a6d14d629bc5388a73131e266c4ec8e0f1352290450a890921fa0abc5be85210bf61a6c2b882cd10633aa438142af88e21f8c2138d91081220c46de8f1d161e26cc1d381d1017a0abc4bd48318fc62b5454888311725420e3f18a9515b22c545d388318e3a20c26ecc2d310ca420c43392e51bb24dc2841c86511ce03dc16980010dca1b841f08f0d00ee094c1cf810d00b20e6c1878309062e3f0c3de829905ce1a046444d0f994e2ccc6875047965e0d227dac0fd17493df69ce8b53170a0aa45d74f0d87c23b8a327c6e10dca193c59789309cdf1b84372801b216531b62508c6c9c8b0e9c1d78b5c9b830e9c6e04e3f96ee2e445cc872f168938b632986550a1e23fc34542d390ce0b4a70ac4a1094601da680d4331dfe0b941194c6985ce08ca169c2d3111a44aa631c30b05412b16174846690eb0ba4644441f8b8a14aa169c0f705a621948848bc718062e2c55c8c1116722bf460491d516e61c743b394fd077634043df841f16b203645628bd701ee38b443a82bd286643243db82330b4a507c40948758cc64f4c67690b30942524a20fd083021a0f8c7f186e128723ed2169c0f710da099c43a88652212239c5e38c0317162ae46088b3915fa30245ac871d0ece53f406c83bd03a62b145eb81311dc626f451f8a6d07c2407c9f18b3b0d761ae41a58477238630bc20f8f5305a64712562c5210bf6335c3e2869f208e27c44c78ca308c12a0e599839e93c30114023839e90eb099c08f83f710ca239c5e38c031572304459c8afd18123b8c38e876729fa2f5c88488318a4217ec66b87c5208e27642b88e45009d07c627c84f3032a07c207bc0f718d1185e70a88a081ef219c63180f710ca236c4368ac70c2e425c43a8e6e8c2f21b45638c6301ee20544328831276a185c0ef84bb0c3e27845768bfd17f62e645b5921d0e3a0d2c10f876d0752) (q (ReplayFast.packedGroup 6 0x1b5436886ab056e219c43286fb144a381c33c9423284e0aec23487bf157e31c47f58f791ccd36a607b81f10da20adc46c8da90cd21e6c30a888b247e3e826d4c0f703e21b4436a8c6d056e21946fe8f1898db31b43434c518d0a028c1ce46879b7236a20f8c2b707fe219c43280f70ba216840f88903056a1f549978c51284e1edc231855b0fc23b143438a2506aa391489f8f34944b23643ce8a248d0f174489f8e0683e3219c07b8dfd03e200746dc8b2f0ab614a46d4839f1d8a0f8c7ad42b781ee1a1c15b4c6d87c231b2343c6d510ca1b4403b88671eae0aec8318687205a28dc84450638836108c0b38681158a419215bc86710ca03dc15b85a11c2a418c816831721131f7c1748ae31ed33da4a524e158b421a1463f8167245236bc562941d28664f4a48bc05507ee064a15bc0f710ca385407b886503e2219c3428917271601dc15d881b083638d415b4e15a716385248bd38b122d3d5e250881b057638d46b883a307360f8c7ab4dff91ba19a4556857d1bfd0cd63078709246e0cd46e4807ea10738b462e8de920f32bbc5ac4e3f946e38fc25b42958f363bec14a8e070ff22162343c59f0d0e28dc89284b6a0cb467c7b293daa0c712dc36a913ea05b3f0c99484b70daa240a808c43b065608fc4794feb97ce2f245d18b8d16b639ee21d8c5698e32f9455c8c1116722f1c5d08b8b16b239ec2f88439086e266466a8c709f6b0d2c7d34e7b978e11dc73d41f18daa07c27d4cbbb17222d247cbc61f1bd50ade63f80a11b5e026415b8f7d845a4674a0e4ec99ec2294c6b98a17216a408c79580f501b20eac026834b047e3b22731ce630daa371a386c8d90f3a1c3451280589ef310947b7c8a313de2242722cc0517b22f245d18b8d16ea10ec722834b1a5d3c6635586d10daa502400c908f1e56294400d8a531ae6285c5238c2d0eda26dc01c89cb0e3a4fd470086a51af229b478c493397ca2f5c5c58b7312662d627adcf611e56294c6b9893321693d4e1a282d705c2106a79acf2b14a24d1c50b4ea985ce08c273dcbe51716315c5ac4e3f86122162716cbe717462e346f48b5a9c0f29448478a53148e408c7b08df721690cd619a87ce9bb323742be83f503da19b48b082978f4e0a5c27c4dc787ea07b47cb4dbf980a2f9c81f8bd9181636c48cc8db49b530f844988b330739340646e81ed220d32761fa81ed0cda051263dc61f172931769308bde949b31fc6d793d3057a19e407b86fb140e5224a488c451dc2170c3df87e1084a111ca178a4d0cda2bbc9988a1d131e39ec53dc34b14f52bbe5a9810116a92b5e63f86832716240c56b801b0e4a3bfc172943295af36bc9e94a4d980a2f9c8ec8bd894974d5c5e04a4583421322503cc032016281a521cba31f522e6a503d4f51805118620a816d18fe390404b4415813a027c8a241f182da02742518f35084631fc0848feb27a903de07b81110dc600040f8913f1182327499588b08467125445841f18dc6317489d887b1eb622c425384a5191a281c2f28da8822303dc088823300021b84372886510ce105433181f1002e537a0f8c66310ce077c43286ab1b8e01dc0f892e30f424ed4884906308c21a743b38c0888c34b8c74a910926823ea45368a6b143a27c44c78e0f0d3a30242308a6900aa14b4160446195722ed459c8afd18122d6438e80d9075636fc8c1846119f507c63318505092e0e741cd865104a60c1c02b82c110f207c220ac86710ca03dc11980010dca1b84088841529be263646d83f3002e0d0c3ce86671d42016463d441583be219407b823300021b9437081111b8e01dc20a849715fe0e6c99d830d062a449a20ad1090d3a300c6088bb518122f5c99b841489d701ec03c87de85bb0124022865a8467293408880f7131a198c11988ab22ce1b843728ad71486291462d423381ee2634331886509d6044416e86e10dca290c433807709220aec40d94891c6a01f42cf82330f760adc2e2948d15d50b7633186530caa15242a28a4b057a4b0c43380770922340440d82dd04663de2525cc7f282126362758a4d022203dc4c68aef0dc21b9456b8a4310ce28d4522c01b0922508a51acaeb0cce28d2521c6e50dc2524c2488018946b28245228a4f149628d46ec8a4295df43bc07b498d90ca044407b8e2d1c0d13ae43380f71d521b94370811110ca0fcc5268e3f0cc61e847718631221201dc24883370576206c20d84231c6a13ac77c829b15de084c47f86570a5a1a746018c11181226347374e3f81ee3aa437286e1022221941f98e2d002e0d0c3ce8ad70cce016415082a31666524ca734e2d8dca1b8488480771c7e124440d8e2d27e53aa670380f702220fcc52686630f4218c432a8f6f22c539be5c58ba106962e2c5d08b591caf0eac70d4e3fa21201dc24882bb29264f4c2d38c510f7a38b63df87e1276a1a746048bd70e3a335a703c0f721de2936088848f01ee0f744a381150736293437093a91b6f38d440d4a4d8222123c418d4890b4301f448142af8b421a0a088c0f702220004355886710ca20c40ef86e5055e474433c8a4d1b6e300a526ca4d14d63d8c7d84a4d94b626a496587bf274251cc7b28ea50c022934152922f0f6d36de6089335176a2f1c5d08f630e3a109c1d38e0314da29ac5398625131e26a448490291d1645bc4f0d313054e1022418c86510ce) (ReplayFast.packedGroup 6 0x469a14bc0e710ea1b9c07982971206245e3f88018852f006c9788811052d240e07388750dce03cc3f8801d055d21d607380f30f9e240c43a80f301ce1f3c48b898d900a2cfa48bc0f3013607cc48b487581e6039c3e7816f19e51f3e25391d28ea3039c2d0d0a301e50d564cd8dc081cf039c43a80f301ce0d543c78aeb0b4219366d1801a8b43168407983550f1e236c0738aeb052a1d4437b864d11160f742a6898d0aa6130c4338a9715de28d23a8caeb0f9e006c3a847cf8ffe0cec6cc8f0f0e121f3a1aac0e706aa21d62d081c32912167c16a435590ca039c079887506aa240e15b801a86ab03cc07385a110ca0d5448188751f46219443a879727d2178c2f58f39298609843de8afb1912123c1ee8417140d240e57584c3052a1bdc2a9864d29262b1462d435581e6219c43286cf0da20d543cb879510ea3bdc5978db91eb64a546e343558da2130c14a83550da2240a418d03f0e85168607380f30b421e3c57588311b462b5c00d483181e6039c2d0878f15d6219443387f31aaa045c962816715ce20c2628cbc708ee2e8261acb9518f61902418c4c310624892577c5d11ae12bae2f385eb0eb1168643285a0949b302c3be8bd88b4303cc07385a1149a2b1456bc16d03863902562c8750035293607988670b42039c52687650f2e21d4575816d158a2b5c04b4aeb803200745754875802a202415d87bd0d0221d4a524aeb94a242d459f908f1e5600943f08a31232d293652685a101ce03cc57586f7052a130ca49928695d703cc43380e702da2b9e56282af15af169c16a4ac58382070c8984a978dee497414a4a4d81e6168407386d5052a130c481c7511063202415d87bd1ae2169c02447518daa502400c82ae86170c2c183875a8ba30c34188875a8b43219407982b701e6039c2f385eb0eb2178c36880a1013e21fc79c8ae30b8a4c7448b8aea81cf3cec07344158aaa3d621b1c57d11ba19a42c78aad00ad063650e873b06c625fa073c0f301ce1fcc4818117856a1f543db40e7822e03cc073818d082a240c43c887f0e2a06d400d93e705ce005220ac46106a9063607380f3120620c423085d105ce4f9a073c0f3082a1e543cb8765022e21942d0890310ce01e40c68c7f01ce293454b88090ea2499c7ac8c9d1eb52a5e52687e1101242d48478a51003a3cac51891970049293657385a715c5105643280f30b4229340c6c4150319293663f82af0b4e00744048ae2948701ec7a842b78b4a201c64941179e7603cc08b8797056e03cc433913f00364f9c6348014856f045c079879510ca1a140b6816f1b5e0b7415b4117822e03cc418d13f09870a545998c8d0eb50e569698bfb17ca2f1c5d084c30c810abe02380490ebd045e07982af18fe0e54418809f0aaa194c32d8667022e0f741cd887f04ba07cca63875890630e5463f80f310621a0c6d787ad196a0b72503c87909e5245e2a88c34855f03cc1578394906331fc23080150c37007400d82dc855f31fc34186850c36155415785e52636377416e461b90ce2194342816702da1a0c63f8daf0b3e0b74914941d27cd0e561ca861b01e51d0e5ec8b8d16ea00cc5ad461b98fe201c6d78cb501350e5643283948ba331fc2308015003a0fe600d804906690e5663f80f308c236bc15b8795066a01241aaccb51012006a19ad27f26e50ade2ab937310123e8a14bc75b04b6083c9f59224852b1d7c71a8758845b201c61341f18bca17843ac41cb8eb617a43af40f381ee03cc3698d85000303cc433886501ee1b4c0008f21118622b48558395045a19a440584a9094e36e400c81cb122e07c2116c0f310ca03dc36988c3115a1f840008f21072a202c25484a71ae64bc400e8019142e423c52980250f8247620f8c4a9094e11a485a91651d12423c5298e7b1ec1072e25484a708d242d497891651d12007400c8a17211e3cac808802481e703dc43681df039603cc3678000839703dc0f886cf0cbe195489f81cb045a37146dc8491106108b63678ff0839703dc0f886cf0cbe0a5495d81f101ee197c36782951b8a195489f8db90396219c432822d146e1684481932915c601e45628f68845b1b3c70a41cb90ce219467681cb022a50e49ef822d1efa106a14ac0f703e21b3ca6741f190ce077c43280f70cf207c446e8295052e1aac36886d5056e19a43a18a4300ee0cd46ff88811f76109438d81ed21050ade0ef82b70922294c50b90231ae6187c29b8f24856f219c0ef8865056e1c3454b94231eb50ade37d8a07148636fc03b8dd918ba2bbc8a38de8852f07c407b88dd10ca0a5c3348f5d1062124c24880770c121c4214bc1f1052a219c07b82971dee0adc73185d112061f54418942709263b2215bc1f1052a219407b8a4315ae124c526429783e2219c43280f70e1a0a5c2498ad6852f03dc0f883f30d0a059c2d0923700fe0cf4a7c429581ee237424783dd128e0e6c14b82950da21b549d4429587ba123c07b88dd18a20a540f6866b251a48dc27a4297861a0c1c21184f903da028a14ac3dd091e03dc46e88670d0a314477c857d03da19b491c8297029507c6433886501ee0adc46c81f10da21b546d483550cd21e6c30a888b1f420a541fc813f06ad0d566d480f703e21b5436886ab056e0ffc43381df10ca31c478c83550c36508ca1384690f7e2afc7b784251b9131c66d480f703e2))) (q (q (ReplayFast.packedGroup 6 0x1e3425742b7800a22da0d1c0710346310c72241a380e2001415b837b094a068c2308e88856f310c15b84a9092a01c48118c2322c90ade0028c7f08c201c415b9175034622dc00e801b0fea308401242b79dd2201425488ad167e169415b94c31151331e496820b04c928ee5ce83ad170d1dce48c891511ea28ec07c877299172f0450b8003095a316c5a94c89a1fa347c41388250b622c5a631c2450399307625692e72526307262dc1091bb13066020803d235e2b9251dc92111da03e4543490392063d3c60349038efe1dec5b848858dc6301c408c78117a51b8e3bd877d17a9096e2908bd480e3001403880f3052e474c408830f19163a0c456825b1ebe3f0c3de88850b7e1f7c32a868500f244a212dc00500e203cc40891d30626096c0508f5f21b6469a038c6e300e2525220ccb5705521062038c6e3000a01c45f1880d12063b7a51ac8931f851ace01086b2916b14b472f46e38dc62034038800529a222d46638edf115a28d460d4a039352280a51acf5f10823f0a371c005101a1b8c6794a038856494a371c005101a22b4371809d0142224c9a446e39406203445b830f0dc5280e6d78098920722b41878f7c90672eb45cc846b177d1ace2a2883280e318ec03886b30fe22b1a359c071000a1acc40188b529a2306a359c6b3000a203467946b78d6e44e2038c6b30c76001469d91d3062602740508f5f00e235c243cc3b318311ace31d86b30fe22b1c0028587100632123e7c927253d1b9e40694d08d67001473a905d0d662f147108bc28d67204400291d306261f3c12d830f1cea1b9c43c89031766301c37186b30d6e0bb457c8b35124a244461780a10c76204418984ab173e0c3c234809d0132130c51a87650aba3c0c5b883af06562be455a869b140626f44b6899b04222a34109948a940744bc214d485162e315421484c69207028404e8e490985096e12d876290f31b9c00291d309560c4c73a88792352474c2558b9f0f9e2ecc73a8c070c3e19044ff8a0313b624247f38fd316e121e66118e2117391b9e00291d309562fe46118b988dc751247d6425b8a1e1a0a002c6e70dd2001462d8b2f0032006c024825b234e03ca12dc6e90dce0014749825b0c87358c50b44eda16a336c795425b800a1b9c374801b18b60064481400584b6001407984ed1bde203412f88790eb5001632187f104b603cc2768f371bde231445c93a123624ee40798585101a1a740024681807a3a32002cb9916d60d4c23580051475190e12d80f30b0a13b46f788b9118a1fc45e38bb517422dcc23583af09da3cdc0798def117230242c288c50fe2219c6314005800a26ea2c2c797158913b6079880d0dd21b9c3718313061e130c8d387bd0f2a477a12dc7f10dc6096c56384ed0c861274406858711920cec2c28f0f10a637440ca425b89da190ca4a880d04b6097c724875a84b713b46768643101a1ba4373886f10e61d941d28295158a17443ad8f8d1efe1edc3de825b0b4e1a0402480df24223222321c8bf08fd13b6371864309da1fc45638f0b9ac64ed2663cbbb18462e5260dcd9b1ac6308c5cd44ed89da190c60987f10dc6190c4378ac68c87190c27694951aa6203443788730eca4f743ad825f1835190e37187f10dd21b9c355864311d637bc18984c31f86469c3b287bf0a5a21bc5f18bc51766303430f864108563c2c44846439f221b8c5f1861f180e1fc45d98bc517f220343558fa304be1d8c296864316e221a45c48cc715b5190e12f880d0ec614b43ad84ab0fe22ecc3718be317f21b9c355925f1fce1e645c489d713aa276c3388bd50aae109c1a68d311aee284c2fd85a71392190c38192df16ae03ac0e38f269f471b8c5f1861f0fe22ecc3558b9f1f4626e44ea8feb16e24d6c2968fe69fd71fc47e98bb29fcf2b143cc8e5f17a93f4e2358d6508313e8e6bb8c4717c62e7c320846b0a5a469c9ad82351fa62dc27c8c86f0eca2b144348f909efb224c3db419589e613e491b845705d206542324f7997ea1dd45e74f698ed21e045e84787933635e41c590c7204d190e30f86428ec31e643b0476f8ede2f443c38bfe9ebf027405084c31dd13d6612b875c9eaf0f7c02a8d969ea301547d04f4f8f062dba79ad0ad16e533ce67988b69e4b305460b8b88990f4db46438b429e43308450b4f1987e23d3a781c79921d53b162a385109cf7127440688b29ccf0ea45cf4e638f824a62722cf03285538566d786830d0a167c0b08abf267d381e6d786850ab206e46524dfda712103a6f4d0b7232242326ecc3d507391dbe3b7877517a5372619f822b054536fe19f82a305ce21526d4c4f5271e13e26d1c49f167d35c64028d710b4e155c8d38b33061a37bc42087b69ae321d47af830f1bdd0bae763887285030cf4278828105d534ee40891d319e722b424e88ea99db232482a4cb5a6aa2eb264ecbb526262f1a649cba11e3e2f1a638c7810f062d920e8c1d1099131a612b834898c72f1c5b98bb51fce2e2a62dc6e70dd2007257dd0471c6a318a577c38d1a764a0a573c7bf24e12b5e57581f10d152b1640490ea952f095c1f08a0795023b0a48bcb79174a2e3c6fb8b4690eb20243de429781e6039c14b86e909523ba214bc0e701e621d437186e7052e1e5451a8917140d28d6011801b0aae20447bb4a0781ce21d407986e70fe20074481cb2f0092) (ReplayFast.packedGroup 6 0x19ac09a8665027232b467988bf19da304c1bc8213000a03ac68b886f180e2fbc6008be317f234cc8cc90989a2f300c683cd63181933ce1bc822b296e13ec27a8337092a127c24d8db92582066403f86031aae202c2cd91150bd933b64648964995b30ac00283f1027219ac337845b293632b41a188c91b121e244b8849f166532b66098c4390de2fbc3498c0c985719bc615813907e201541a1879f0f1224b41058ca508ae089c3378cad008a21a42928c1d00aa1e7c3088c430b1532b633783f100aa04144348c1d0f3e184462182270b1617144348c1d06862154150831504c9329664582a109e20e641324c8b8142027419b82a1166613c2631c3f100aa3ccc2c7858d03ce170462ec457254601fa621c3f100aa310c08385490a8a042c0228d071b71310e1f8805518860a84496820b130e3a8c08282531b72150c563498784ca028404e89869887219c1a18c2b90d23076609941a95ef31745f34ac7808a04744cac227049e0a7a4c3c55b00420472475c5c5240d22de0df84b89153040c0f08ef490073b0c12b8a808fe338dc322478d868a0c14184841a8dcf18845f946d3820e4a1c3b145938caa042c2c9461b88c2222c33c80f301ce2edc43281df152e30445d18431053a237446c8bc9200a302c1d38de9187a1f0453f8a5f14b2299494b80d501b6263c6618909161e0a9c300446187c20fcc2d080e7200a2f241f68b8d17460fdc5ad8bb7084e315c2308be68b432fcc4328693182115864328c1088c32e345d1834b17922d6c0738bb7084e27244c58c471e3a03ac6a38cac85e307e417882c90492261c19641fd8ac218e20b8c3bd08ee388c069c99b030901d60c1882d0b961ba2002c0050b420014369807510163a14a5e8c1d115901d603a80d3000a1b4c45688b1101a1e34a1540d380ea001445e87f11766303446588c70da6034c92388a90dce32943f0942b03362f8c6008bc50856301c59a8ab518261c743e090132606224463e8a2b14be34cc3a2902b03fa521a069c075000a22f460687f11766232c5e28b9f08d60d4c0b8942b0c36034c631880301d6042c4cc8dcb07630ec45ab40d3800a231c03a88bd0fe23034465861b0da605c4a158bb3173e2f145f180d308c222da069c19b0856301c3f08c13296a30046038b3515f22ad460987c101a5186e03a817128560014369861a82e301d45cf8075000a22f43f88bb311962f14606880d0da622dc7e187bf02e11fc603a87f11c8901d600286d3158e345c56388eb000a1b4c03a8995000a1b4c73d8efd19b501d656388eb15ee00143698dc300ea22b43fa8cda95ef00143698e4d132a30aa3eac7d515ee214a615cbff18562e72475cac7000a1b4c7268c8b11d6310c23f8efd1e4123ae6e188ea991712ec00286d31c9a310c6e180751e412b1e56380050da6202ca5e88bd183b231ca5f4ac7800a232c46386d3158e1b9c6458bc3183a336c43983bf07962e1c62d8b5499b70074a784ca5800a1b4c37388a918c604542c94c8b800a2b1c4658c21191513b66dc8b2f09d9326e0ad90a89917001436986e7115221cc64594a091533ba425588a898c700143698d47194a19746d785589887310c6108b9a9887308c6108bc0958f001446388cb0b0f38842c349a79c562ee20cec19d02f2416a475c0050da6531403a8a50900700143698a028f473b1c6ef44a5894a22c23a4cb63079a2d22374c32b0476416c26645879786308c5ce441983c243b203ac6e91d2d01c640192cc800b01d414b8071000a03cc7748805115a231420c8461a0ee1a1220ccf3b11510ade2878556834727143234075856e2fe4a1b8c4303460adc5fc846100e20014a158419115212b476f87e1022a32942968c011c862f147258bb318261c74703864316ae21a403a839d171208d41d2842701b20d3464d8748883350ac5d98b9f0832329408581bf16ae1e8c4348bc5275e2e2220ccb9f176636745e2846b0a5a161c600942b1c96301c609871d11d61f843a28a2d06d6397c5ea8643083123aea15878d1dbd161e30d942a856f310c2308071000a164c15b8587095a0454475840110d5161e230800500e2164c4d38ac7093e161a563c9a7000a01c42308593056e23ac6d781bf194a156432182ea934f001403884610c36164a321c10b2259186e3c68ee88b27006430d4461800a3cec0d1800508c22b1c5fc8071286e190c4548ee9285606ec6d78469100a2ecc725868b180e164c4348b89173e0d4c5e28be30c3e3054213869f18c639f42138d3106da0dbc59a8af9156a1a6c56d8b71044208649c68915284223b488b8251134e1422631c353133226ec74e8d65046a2dc43ad923b0ec511860028f3b08c1305e0ad81fb081d210685b94568c873ba44028da288c301c400288411152118424d858688c3001403888411152118447584ad0c8523ae45b8e3d116121060388841183623ac24f864291d7210460d80050b0f23ac2c34b3f8fce318a475c8c91c9d210623081a300e200147748805167e22b424f8daf21a206d447588411aaa1d6c2ab8c1718ff2efc34e8bc6982f305c43982eb074a21e412894d31de9305e60b8872908320143c887931082155c3db91a7041e0982230c2b7000a3cea15bc2b7000a01c423088a99dd220142568b3e856f0adc402800508c3392c2c342b7856e0014a6580710346)) (q (ReplayFast.packedGroup 6 0x28743958a2516ea0eec10f8d951996325a395c98f13e22d6c62c80d919451bc64f88a1d0e7e1c743b580f3192e2fcc10f862116ea289486c8b5a8b43087c3bf87c11999162e07385a0863b14c429a8c3084f30d2c50c8a23188e25cc3a0870104f2048c1b8419f8bf64334381819f1be207544a78c550f8a0c7441742c9992a209c04a82c904d2256a2c0d0b117e215ce3468bfa8ab73fbc1cf839d0db61b5c59943139a62270c1c1837506a223b421c891485bb10ec4e842d98f2e2a5a0e7c4c709920c7c0e742818382040a09ac2a1053e0cf4118411180aa0fc469d8343255a24b459781e102220b9c16c82e5050252e46aa87570aee36fa088c055018a0d0c1f892ad125a094411840c587e2015406282dd06261e6469d91f90ab601fc0888343255a24b42b98b2f03c2050406f81350a8e539a2b9c6110b021ff42e2885482230154189879907e234ec08880df11523bac00c411185ba156c03f831307e201543cc91f9022219bc2c585730a8e45022c5c525228115ce18983f100aa1e648fc81110cde4504088805506261e6433587cf1d89156e18987990de10c4e434831289b722fc24f84f486270444335866f1e16525216ec0c507e2038c0f38ef485830fc402a8cc7054104d61f880551b9201fc1f88055068618443c4858b0a4a011a088c0c507e201540a38d830ae63c6406f81e1026a156c16e872b06261d7426d800502221434160475d8626156c0628f1903c201541f887991a76007480044db89b60b067d0858d058217046e4807e89b71e7c3d084da8627031402a83f1028e037c09a8f1903c2156c16e8d830092143c341875d0f420c4a3aec0c51e3201541f8814701be15cc09a855b03c20b7439580490a8e143c00e8d4d066e3e846e682a1045638d4186807f0b861ee2395c6590a8a50422adc72b026a15cc2ad875d067a52f403f475d8e56031402a8d8307e2051c00281110a1a037c2b982a1125a082c023822b0a864aa403f472b8ae601543cc854b0b1e180c03f86f184560cf4496455b86ba077c062805507e2051c06f8d830626136c1f880550686182c150892d0b1e082c2a1804689b7304c2ad43138eca156a09ac0c500aa360c09a8f850eca1e643d0850d0ab504d60628f1903c201541f8814701be360c08182dd28be01540628f1903c2360c09a42dd844e203c00d41358cae040e37880050ded031643480c509b6042c083810305ba1e8428681350ae605cc08683f100aa1d74459833706260a64395822700fe0114292859d286122ce6dc84b90a92111c21082b5057a01fc02285251e991d7624e910f1b7115ce1f880e30273079c79940c589b6042c083813507e2015406285730a8a1624953813507e204e479981e718b904e61f880e3026604e22b9c045044e203c6dc85490b1217746e240c589b6042c083810305ba1e843cf8765026a0fc402a80c50266079c2b98db918ba14940228227101d15d6395807e8ae7443ca0d40c589b60b743d0810302161e7c3b2813507e2015479980e3027214940628227101e36e4928941a89b70fc426d81090aea038c09985730eba18243078db9092e04e23aec13505ba136c43485730f421e7c3b281032836446424d86dd206d15ce08182dd0f4214343cf87650ae515d608182dd0f4214343b2813507e215d479944db82060b743d0850d0eca04d41f8805509b645842bac1ed0ab721bc7cd450d800a143226dc2dd0f421e7c081813507e2015404f81e11e66038c26d85750af2156c28781bf0272070438993970b8e2abc67644db837e04e40e087a10f3e1d9426d875d0b12249c9cb85738ae621bc7cc475d88c64e5c3b2886910de42c460645e98c42187c5ed457397f238845fb44db8c1e1c4a16ec103026a015416e809f0216136c011903c89b70b7409a83f103c23ccc02a810302120ddc6e642dd820604d41f880550ae63ccc631886705ba36e42a48f850a8617a4563801f020a21a413282a1068613bc26d88b318390b7609a8c6302060fc402a8337125a0a841138253130e041c2a2865105b915ce081813507e2015406f80e302661d7406285730b1a150c2a28db9023a0cdc541475d8046089c682801b158e15248004573818a149422b807f067a3292081c13507e201543cc8d3b020636e42a58c630b1e037c2ef88f71ac20472081c79907e201548fc8135020606fc0f080971e66151c071858f0b1a170409cc457296201fa09ac3f100aa30ac3cc91f9026a027c68b8d1f08ad04d602a83f118561e6469d875d026a04e4332866b0cde36e42a5857308ae359467983789acb115c3cc8d3b1b72152c6d3811d004221a429484fb0b16182c470457398561e6402a85730b0134ee12a83370541347e08180970a8e4aa268bc13518561e641f8805523f204e41bc8c8b1b72040c0df809709e2151c679c27f0ebd16062a586030b1515ce09a8c2b0eba1e641f8805523f204e4335866f0a4a15cc2e280451152041406488690b020de46458db903961d6413f87fd287d16062318799088e33cc1508255097213e447092650b0133ce1a1868919d91d766158799026a0fc43ae8379125a13442748dee99db42c4656cc091c4230323aecc2b0f320fc402a91f9195a0cdc13f875c995b1e641508255195a127c0e08ee8995b4924613475d8eba36e408190a5012d30ae61583f10cde) (ReplayFast.packedGroup 6 0x36410f83a90696386c6678d2495e70fd4333888a95271a4c5f74a538ffe1ff400e4a518e2e1c5430a86748027004c32d4a4f8d7e2fc2518c8d7156e13d250bc5a50dc21a0a504c54b1ed928165d78bc117362a345a94a018efe2da24f2c77f16e5278e5f68bf70d1e30224e5c6151d3126de16b834691d7008c03e88ea931b2ea41a98b9492ef08d430b40398cd6015401c4931a36e32e471348878d7e35ec8db484b979200145de482391e2419c27f86388ddb12ac2568f59003907d602a8fef021a38140db81f48dd71bb4375801c8f4f00f401f870115a90c0644f830111451d463c7879704e11d361f88d288d0f25dc47881572151174e68d801c8abf188435f8e7287f32e8c54f8b9487d30fa41dbc8dd11150cd64e48a7b17210abe256801c84f32ef456d8b68832714845a54171a0161d1a05fc055104501d65d38bcb169627945c940499ada1fb42e9874c808733bc07e40398c2a1e7c2c7402586861e7c767401d80320edca1540198036006400e8039216a447444680431e5633a4523804914a236e401c90b51a1e408c23b801b0032007419a802514622a4c4f14043807242d46748049066a007400d801900860fb4823879727a500e66748a470092294400d8019003a0cd40128db9165e064c7958039149e2a4c03a8b1f074501d652783bb004a0cac5398909074611a48bf4039809229440c98f2b0776006c00c801d066a009419583f914a633a452380bf139600e423b834b152605c4157876504f22c9c31386bf236e45f40cf8a6d14de29cc07d8d791482242403a864084f3006400d801d066a02fc425819319d2291c3a882711409064e343902306ba02fc425801b003200740218db902e23d841fb866d032505c61a58ce9148e012452883f914a6007400d8019139626dc01c817122ad035e1a6923c80ef3a1c3a64049817e212c06b8077131a0fe450b886700921d9485a801b0032007419a8025008636e42af8d891e56339410f90231b8e0ea411f8f6104f234cc05b455f803a006c00c8a1710ce01241fc8a53000a2c9c31390b5066a010c6dc8b2f1ae61e9c29b8d830abe3d848118eb1110327ec2908d48809323741fc801b003a006402480430afa222c1f990011eb501de00d8019003a0cd403b82af90ca0abc9e9407781ae220403b419f9c4e1afc7eb407787f20cd400e801b0032010c433886500ee221c3ca87971eb5035e43f80bf109619a43368db9165e067c70380d6833f007400d8019148e0abc1fc8a530036007400c80bf1096187c3348d73066a009450b80f3164e1afc72c40d787f2007400d801900862cbc433898d1d920fcc09a40bf9ba2067c6b9801b0032007419a8025148e035c50b87e30032006c00e8335033e35cc06b8a17004a1d9c05f40d78f2a0aba05fc3f914a6291c35a889f14da035c70780be81af0fe430f8a52817f0fe452991b30d6a006c00c801d066a00944e589b7007236e4597889f202e29b45358a6f143a35e452086450e3a1d1c6418a4f194e42d480f838321ee3e544e18a05017e24c41d1839f11da3cac24783a507c6245410f8a510626035c7b0419f87f2294c00d8019003a0cd4012819f142e1dc45008a470d6a1f8c8f38d3b1a85280600d8019003a1bec0028af2833f006c00c801d033e28243cb82ae833f006c00c801d066a00943be85fb07f2294c4e589b70072187c290868d1402001452386b51526140c44f8a6d14de29c44ec8d791482285434d90211db646040cf43f99bb221fc6ec865f10960fe40798dcc9c0f0f7424d83a09bb3006c9844dd1800a37363468b2699d3001459388650d26423a673c79d19d10cd600d801d00320124673878f0669339e00d801d003203cc8888b2689db19a427642dd88ee0e9c1a582dc89db1e6c7ec43f9803a00641fc43b790e60edc2768a50876f21bc3b283a5003a006c00c8043165e0edc50b8c210eee336c6738a08876f0e9400e801b0032010c59783b714124ab43bd8024876f007400d80191f160edc85a8fcf149d13b600e801b003221cc61183c9077e13b45274dcb80f20ad47d64dc58a6e479c5344d3d8cba34f2326ca5714aa0a62083c10b020e19340224da38ca2070414a4c538cc615343ca865315d60a540e08656846f0eec195821f08ee35f41a58e1714da0e1c11b8a1d131e25fc21b84391b020dc438f8c529b3b429c7c14d999f423e143884d8991ba19a45564d71964a001459e4d658d6a1ab45d18005172d34ee42e8e58999b3334998491796222a4456a8b4517222ddc2ea89170d260a5c5cb4d1fa44e36e24fcc9f91aa9345e30f8bdc9a0b1ad40318cb9204d33ce81f80050bd133b63f98852998f187c8274c1d8aae492c0508c1c994b4014752935099472c0c5ed4c638d2618e462cc52117ad313e3098dfa98572e5c23b8bbc983b1ff49314ac79d4a3e1a541c30b1b31293636d90f293a304240ed80e3028122a61a588a8930f094c04844759cca11d420e48b39afa11dc1aa8a6c9153109c8198dbc901f3af49a888a08e5703ac0a246f18de23cf460740af8f8602ba378c29d101e1574a75835d143a1cac3788bc9180a1c343c78b750afa087c6ca90570e85203e2ae94eb13e2287459e8b01157a302c526886518221a943e087350e7a2174390871f0442313c31c472b8e561d7621d85608e571574a7584bb131e)))) (q (q (q (ReplayFast.packedGroup 6 0x11ac7394b0b8c422da2531c4e703c23a3498049b597522dfc5dd8b6701ae2f7a4a9cb970fb72f345b48b81163e2d3a038d11f0fb601c41574835977a11c45d540cb8196025a3edc8350dbe446a087c8af038622b2022c10f00891bde5ef86bf17d51bbe18a830710a5150e33187950a9a3f44245c5eb051d105e03d9214850b07b446f84fa850301c436e41d58676127427c4105850a2d741e28b411f1e3e341d290d303aa2da40828b6101fa126c839849b16d618ec3478b730502390a082c1d516d20a145b58f8f1f1a123c08291370d1e2dca082cf8d1f1e123c1d28b5d078a2d048698105082e4f34751839b003a294c12e93ed0aa239243ac4417874a3e345ae83c516823e3c247810505760af47c78f8d091e0754869828516ba0f145a083a527da2db45b48fe316ce098c1d08b0b01d604245ba86ef1d7200745b2860b0a86067c3f085a30bd907561428b5d078a2d047c78f8d074a001407e8b61091e041414280051f1a3e3c5ae80fd16c2123c86981d524f2059c55f87da83ab0a145b5800516ea3e347c78b5d01fa2d8424783a5078a2d047f18b670d6a434c2129237089a2dcc0ea8417112229645318cbb142a21bc6ed87030eca1f842f7848b0b7e1a0c16a922d020631c42f38f6c891721542748850882f167c3df80050d061a2416a86f70bd6105c3dc41d596ba0f141d6828516d600145ba8f8d1f1e03f45b0848f074a2d047f18b67089a2dcc91b83bf03aa29ac52d842511221efc2cf93d683ab1ad403183010342122c4da89530d4607523edcee11eca4fb2232ce99115d0416082839c850b2d747c783a51f1a0f1423288df11962dd41388b610fb62d040f68ed5246e112c7518fbd07360414142817327160e6c6db801c850b108c107830d04c64fb400e92670aa2166c30282850bda17147b54ed589e23b5416b841a9dab45ec1cd4465968207b45ae84650fb613e427a82e122f60e6c3edc49b091e2dd41388b6088cb2d040f68ed30fb63b5400e8499021213d427c82e11dbe19ac77b8141032e3ef42324edf83da3dcc9224ed596e607b430687170da21a4c5b447db83da3b4c76a801d0c1a1c5c2f185eb1dbe28c43ed87b49dbf1f4444c84d127813b560f684991462184c90287169da70cec9574d8786d218e236ecd871dfa1b72140d18910020a041ce4ec983da3b16335871a9d7b235c44c46dd8dba0072758cb7f1f3a1ad40028b8c9d4b03d41da90e11bd53a760e1810281c3038404b46df8dba1b7a74cc5eb02050d1e27a84fb06120d1a36fc6df00393a5e2f381c10039068e0d18980940f095c3c98a069d27008c7e44e8d8fee1fe400e491f923e0b522dbc88906e224141ba835108724252189c3bb043e1db438e8a1b1a6235fc39c888906e216dc28d886106253a260da81b307453a1e38e8e858e42092273ac8a114d61a4c52d8ed317d92c0e5818bbd1a962e5a4cbc3a9132d1466478851918a9265e1a58d7f132e31e272bc7d10f5a1fe43fb8e57003939ce1a98f3f1f0d39663498bf29caf06d40e192e9006e1602727cd631809392e3db85e50f7539164038f4a9c7b1edc3de85bf0b5138de7da8d7c9c6b070c00e4e07894245aa702c32b0efe09d26ecc09f014212d2494c2010ece1c7434886950592246484a89630e72256c1b0892885931d9c87b87c5059124a6100895b06960d7c49482469ba3108420d81bb096d368e3f18a9e9b0712a4253801c9a1f202c00e4cad8696395a23acef908e9323615e842098872e643798bac95f7237c8d64acf8e463fb2369c49f093a0072269c4d324b513ae1a4809d15f50dde2a982958ca61b5c147c6571b46194a142d2670f6a00542cd801c84ff2bac14a42118142201c8c6414f8b7e4774687404790d209fc06f8047012e219c128822704221ec415e87af0eb64b7c3b28c42808f09fc1bb8046827707048b04047808e15442878869018a04ec4048285003904ee1f280470aa2143c011827f10d20a3c3ad814f0eca1ef45658dcd02760cdc00e82d518850a3e023855104aa00742878869018a0a1643382d51959011e13f80df018a21a420f82850eb21d8c3b2879704a2011c5678c42850b09fc062841f0f5a1ebc06f83770a22025c128821084ff0f941bc827f03c20a3c1428291900e202400e428f84fe07840f683e510d213ac62e85bf242252dc062828f014215442f3809724de219c04d8f9a851f52dc1f2801d1bb2202419b82550b0a21d415d84f311c20014774817502064a1c36980ca84ff0f9443484eb18ba16fc1bc9211018a107c6468337052209fc14781cb028200749cb8cad22921602646c3e5296e03142788c8d10ce37446ec80a1100e1ef48f4931d195b360c65642858eb20a143b14dd99b9a21d400e4dd18376476a646c3e509e252dc062809710ce14442a88cad1b9a1ef464692e91b0537368f4830f1b73124c00e4d839526026e04d886e827713c409d82989af72d6c1dc8ba29ae72e746a4c3b916a9350e32d86550a9a19da69dc77b17d934a646b81e51daa13d2443c627110d346e3c9834305350266936925e812f025c04c481194da242a04dc6e31021026604d80990039343e3d6875899d31fcc3e988550b761ed2672d0152381333e3e9861310a1329e91b849309ed320e0f6866b1e312cbe12b879319612c9e5ba8b5b171a1d0c1e0942c963f) (ReplayFast.packedGroup 6 0x2a5458a8ad9171e32948e883a701a63cbc709823504262d1c3ad87e1114246145b083f71849408e075864a895b12b47775021976e2e3c54a8b1515b22e9465280d2a02b03cc5d5869318e94046a068c3a98df08644308382895f07b41ed84f880e301c43fa87d118de3f0c08784aea00b175c17a89209fdb1df43e2821d207525c67c98bb288030d0c464849b08023fb44b881b324a93fb624d83d909e53f967308bb3174a2e3c7f68873074a0efc1e48b7916c23f947f8d25f04ae1e4c5404fed9cc22ecc7108bb09d6b11ec75a4fe78fd611e44504e6190ca2ed473080050d262eaa730c63b25ae21945da81df1fa62e3c3498bab01e60b647f38e61174a0f7446e8feb0c6e19a483f4feb91ba03cc3368d01210207b43688ef702961c6ca7692de9fcf2e3c4328bb50d262eac07982d91fa623643c78fd907c619b44454fd98f1e23640ef80570c6e13b4334861506ae152c3888a83036e47b2730c865176a077c5d88e610b422ebc16c8b609fa74e7c7e946f587c61414333810d1fc603cc32b8fef0bce070c37a4fd3971e2ed4432886917662de47e98fd91f162d82048d1891d46495c0484fd997622ed44328bb310d22de47ec83bf174a49d47f2cd63175d3f665da88651faf21cc5d941f587be19940fa4fd3976a21947108bb29fa30d4406a83709f9f01541ef8c698f322b14634486190ba21843a94fbd917a12b46e186df11613eee4b382488a3341a439b8735043214627dac77b17393eae4e08fab0c013e8e32e82949f3b22e44574f9997f617ec60446e9875e1ba20e7c3c7039d0b2603582c884f71dac13d4f918ece4112069c3a701a50e5644d8394825322340944aef86962bba2e9c63b0ba50e1e1d38386813721b404d48a9874e22a20b8c71d02e12b1e1bd8ac69cfb0d2c73e4b3f86a6432a30dc0050c3505ce3b390f682c71d9c59f409782c6025a0b4c169012d044e089809681bb037404b40df81be025a0b7c16f012d00860108172803f007c0b94119803e046208ec01f02393e0e5a7869316b13d9660894fd118a22827adc3e51eb5245e48b8b949ebf1a4c5ed4db1970209c45d54c5180022d52483c5e917e22e849968b5917ca267c07a86bf120d2ac60f59060918b3144608444f95622bd45988c09181600045c38b55173a48842278bc2893f18845de4019918a11fc45688b11016127c00c4d5d819a03ac0a345d39aba4df43228db101ea2d2a256cdc3095a174a7a5c8c31dde12a425385d29ddf230c45888af1bcb203436f4d038d7e2e5423b8bba825304a49d04cfd958a08b266dc1df17112f4e99b932c95ff2bfc4b48096864343ec1908eee82cb059404b48d18caa196c32e85588037006c15c88748e57529400e422d845a007216bc65d19f90326247913714ba11347dd84f309ea3cb44db82d700fe251c4b480c9012e37943eb8f64835b18ec37d86ad035a4b42000c86501ce00045f686931811156e08683f50ab51c3e086855a8e031afc2ca91b6866303ac38041ad800a2fb2024c76d047e25ac4cc8a2714d609d40d6823d00920cc2069c0d31e3d10361d7834b1f210fbe13881de81cf3cec20689f107de23744678c0910ce2f0c52f8f4b18162e1c61d87bf0d262fb407394a2881b077c1f7840d11a223749dc440d97860d741f78f4b18162cc457a8ab1081a144c2908bd30cde219460488e70d262fb407393a507ee0b6405f8055173a1c3c95282dc881b340c5f0861f0c72033486f8bc306ba0fbc7a58c0b16622bd4558888d0d26239c5f6866d01ce2ec49d2875107ee0b64562938b173a336c20681e30e550fbe7a58c0b07de2194604886705b21a4c5f680e727490fbe7a58c0b16622bd45588b9d1f062f0c9108f99074a0fdc1f78b6f170e0d2c7af4f99a1be3e6433693b69f332e747c18f4b24422f0c6058b3115ea2ac4433888b170e1e5c1a583a716de3e4610f8f2e9f07340c1fa92d910ca42045e993b910ce15f45c3879716de3bdc1d48f7da29203345454f4b9e96437a7b5c34b043e3f927a5d0a31e953d8633683f50afa07b43ca879720aa3bf477b86dd22c13d2e5fb80050d1e2fb2681c8651e96340c6048f4b000a2fb4461868f17ed3d2e4338f611e96219460593a51ed630227a5c7971e9615f45fb4f6b81ce1a4c5f64f618a0a2e745c3834b1816199c5988af515622f0c91083a710ca30240c2843b19e2263c52d88911ee2363a7afc21f21be3cbe0c2843b1e5d3d662a9828e92ef1e542a68d610ebe1f844bb450587c6199c7f78c290a0a2bfc7ac45058cce30a42aa8fef038614121ccd26b09321d7c13f839924b13d6e22c84f09eb34a1c32884b29e9f070c2614f4d81e621dc50b858500393d2e37d8f3b90ca4ee279bd09f0e793cae749813484633aa4118807d195112362468b4516ee0ef45c84d65973235945ca48778cce042c43b45438a863582793c5530eb13c86254801c9e3b1b644564387869611dc1c345a1877630f421d85a114bd3c2e0198b6a9dd32d647748bd69e07079436d87149497292c5e34eeba0f22d6a5aecb5d07820ef45b14b5d96f60f1c5ae4ee9971600cc5b94edf978e2d645d08b8b17f64ebc5da4ed5a5122ef2561c80b101a00722e7cb4f17d62f345c08b9715862da2246c5cf091a2dea657c251195d390e1878ff5056e21d26edc34d130136de2408e7296db)) (q (ReplayFast.packedGroup 6 0x3dc5bf8bd18f2e16146758d6d003a1fcc70a4b7f911a42c414b80d31f6203dc16c940309024ee42c28d6d0d0a077c0a68e62953b1fcc3db4a058a361ce24e5c0e1019526d63fc87b6816312ec4378d63184602c43bd8c0517462cbc60549238f323692425c6ad0d6a212a461cda31c220e1240cc79911ed1f9e2e8920310a91e861758b9e8a2b1b7c6cc44ad852e034a24ecc111792302c2d08b74886b0d2c23b8923187503463f38db2800300046f280d0866b1094218841b01a5034600c8f4b00023bbc18b80d1118612b48e740b7862e4c9a000c867000101d63e091c08003230c25380052146206421a886503be3f7c05b88af115a1aac36f849d000201d438e92be80eb127400280d3113633cc4bf8ddb12aa297c4e2898b00ea1a4c13c40758862230c3d08efb1f5230f419a89cb18a1000600280d30862226c67980d111864afc38e897f1386297c4cc8001140a2eec5ca89b5187a342c628851516990006a078bb900ea30f45128000940b034c38e8ddb138a4fd240cc8c3094e10d48e844a7915e22b425386de8f8f22b496686de872308fc1c88e188ba7079400e4181874e37a473989c312fe25541228243137626ac52f898b1b7a102461d836f03020ab43e3906e81a3428c7a580d31136197c67986690cda03445e58b4d17be219c5bf80d90acf1c742908cbf1bb510d646184ac81a3230c25680d08247109c62b40d1800a21940688b970d262e82068c65f0cda19a406881230e3a226c6798e9d0869048e44d8cf3000a2f445a98521024627ec21acd850d56174a068c65f1e96226c67986690cda00140688bd116a61484091899913f628142e986ab0031048e66a8d111ad64afa068c65f0cda19a444d8cf31e96034c5ff900b0e3a3c84091835313863d2c06980051186197c3368669113633cc5ff900b1e42048c1a985d30d561c7477784691332275c5138435197a159c54e8bcd16961b0407a898103460e4c670853910ca30cc0688c628acf378484d41238e3a2e4c5a285210a6e191c6da89d7144e159c2b6909b0246206478d4db58e3a286c4e18db523a221a45d04f218e3a19a44fd89ff1436276c5158e9d1726148429b909b0ace206439a4e9d93f63d2c069889b0cbe33cc9bf4bff97fe2e7474e871d06a6223a74ed38517c12dde5518b43076a2dda73fc89b01f90fbe1f780d294cf379c5338a9e9b333c844584d098f361854334885b1116120e2418d98932b01544ca86150cd634242c8850b01be51440a34e338db638ca17fc74b05fe1d12522c47b148932de03d8613196d382633280551eae38240f08fef1f0a0072730c8df0686138e30a84e29a170d2c6858a7a9ca7231c74d8df78dbe22b22f0c5e70bc21a0a6b6c6e50dc2007268dc2271a3534061ef8d009ac3195c329810b04fd041e2a98555020d344e52988549a03043467f4c758cd63dca61cc49709320072010c8df08ae13d427981eb068201fa00fc0210372007a010d3a303720082612c5550ca52e9e48a80af04421cf22d8cd6d0fda39fa28cca81073507be03585b90b62146480e81ee96c319845b0471181a62ecc3888f3d174d13063f684c08da723243fa88af115a1ed42f186d2976f1fcc5d8ccb10faa2a6a5d7c7930686452c42a88df21711c46388876501a621bc5d949878d8a11ec45146dd9196261c36e4bad83da237c3a647118e222ebc0698d6317652d861ed870e968f1b4c37588b096471f3448c47118e222c8c245cd610a9a122c61c4b238e2225c47e980d3176619946a08b4692e315347d147118e2225c459180d31fad2c8e1bd80d317660eb41dc944716f203145a3497181a62ecc6118ba48e232ea47f28b8f0e2225c45b04ad98d561c6254ac61511be2a0c5298c2692e3034c4b8471184ae472c1ec8a80876f0f741db46378bc63a722eec78f1961105e11a8cb0823306fc08c40d381a61bec88640d390ce034a1aac0ef01a2061631c8b230259034e5d6901516f2034c3c787970f2a2ec45b08ef706aa4b5c31b8185082b19b446e8d0103da0fd47b081490e363fac0e085dd0df10d5680a80d30f2a1e3c5d88797175a197c1aa88dd10ca2ed43498bab0d9e105438884170c3216ec98c435596c22de40c2cba50b4231d2069cb79175a405454a8b1515b2034c5d4865f1fbe21941bb8bb7176a1a4c5d58d4701d6220c5d28c25171e32941d383550309309680a8113022a097494248838d9e197c46e93a70e29034e0698c250cda344c5d2902d16f22d1c06c8059174e187c31d9015171e47441d580f5110618dc7958521046a394a689cc250cda31d45a38b790d262eac0028df7176d3096069861f0c762de480a8a95162a2b644328bb50d261a9c3528bab000a2edc6898ba51cc230945c78ca523a240841d381851e5e08d40fc898f133635e43ad8fc922f21f8427e877311423f548b74e6190ca2e945da8b79168e37de6fb8e609a2715f446e888b07e618da069cb79202a2a5458a8ad90cd221945da86930d4e1a945d58005176e3c145d492d701a62e942be88dd1b122d1c4458b6101b23f6473083a522b644cc5d8834b0efe3dac6568d130e3e1c844c5843f1976311c6bb8eb70ee5034e80a866910ca2ed43498bab1e0a2ea4069902d86f63982696c6c71a593c162a68f04984b0dec8d08e611751034e3498bab000a2edc25d8b79202a) (ReplayFast.packedGroup 6 0x21426dec141028a19ac77b4d0f83da343a0cac343187213e40ca81e51cc2007402c8d969a1f18347a088591e8600da686c35d078604141d68b9917222eb49b64cc58686327e46f84ae98ff011400e46338226032a24fcd31069a10c41b98633093d2ec674687b6893f0d34698843106e6296c2188189138216e401588a913520d3428f838311fa24744a5897d21521a4c24f4a9394b6410a24fca5b0d4e27044d4834d0c6603544e1815b034e180496e849f1a19291e52d89c113520d345238c7e85f322a44d48d3114b610c4446834d000a2ec44e085b91526343c6628c9f06de40a416888fd123a252c4be8ed505f202ec6f48dbd02b537a6044846f1bcb42843004dbd8cfa31fa17cc431069a102c77382f92141343e44683bf1da931fe39689c29527039c0028a9298a3232c23f8c5098631b644658e7b1861318e46588051b652ec62f08bb118a3232c6d98efd1a1d30c646590e71dfa00725d8c5e1119611fa0cac4f325720652185caf9156a30c2049c85110a61d6c3ac860d0c2a0c2c049826096ef231c6de4a478cfa3fec0fd8ee68bc3001485840e78bc2039c5238e5896bf1e745a6c4611115291e2f0888d000216022f0c0e71a62296c2188005035e03cc3cb861b169a00140d785850f2e2cbc3f98d551746178453d8a4716b60b5470a866f0b4e39e25a6d04318152c2e5758f4e952f0d745bb8b5f07562d0224fc08902b5039e54b80e714b6410c9db88db14b62a5c82193b7069a10c4698849f01e6296c8218b0b07fe27043df8adf8fe62ec43db4a9781ce237424f80f3115234c452d8cd5143610c41a6835d15be410c585857d111619a432f8a97150a2b240c98b5516962d34386861f16821a9431c89c30d4e1e1480e80d522152a5e6988adf11ba0d342188b0b1116197c3348cd506ba03646318fa516ca2a5c3868b9c96cb53748208b6496171e3c3cb8c511f4a2dba56fc3a507e60fd44a240e7893e03cc13c8d3114b63354218888d069a0d7463f904317861e3c46c8b0b11160e941b78adf01b22d8c0738b48961719a432f866d17722eec70f8b48893f09e44468ed5093e42c24a2c431069a0dbc56f8ffc893f127c3498d3114b625142be878f20862fb24a2c431069a2d3c6318fa5172e0b645b4449fa57a09e444d8431069a040438e89c30bd2127c3108bed128a2c2c6118016928b34c450d821f0eda40341b942799352296c61d84710f7e18041528945097634c4218834d0d3a27243498279153a03ca13ccd31111a09e45f48a251f05251652d89a908e24b740bf8c3b0b7218041a690c1115234c42188de5005602ec48e891512fa2514349863302b6022468689c29bcb0dbc1de8c3d18a125e64bc90a89b7b3bf47468db388fe37da53ec793229522a6698869d0d262ca45928a7d166a03cc45480cd01b22c143368d3114b60d740738b0915be2b6c1d283a916322c448a49405076d039e3cb8a250afa039c3e0900e915303cc0548431069a0dbc1b98db3160a087c584879705b215f458888a9163136ce07983c118c62c24560c2d9162129f63498b250d3a2ca46988431069a24ac5828a7d0c3e18cc590836f23420eb45884a7d869a10c43498a5b138234c44e18a7d01aa1cb41b94a7d869a270c52d89c10106020402e89a914fa25244bc815b1a1a3b9a53ec34d13862b0453e871f070623d26d1c00515d108be11783789b2b2cbc0794d4585b203ca681c7930a1932de6058e21181d02c65e480b1181d329e390835912a92c9e12b829a84bf04341d1825f164e007263bd3cd27620e72593c6611c652c8e0118db285cb0b940cb807e96272eec65b8fa88ef3227c3bc88a0957b2f1c5ac88c517422f9445080f514da067c4cd8bf1151a12b2418c23d0fde11e475546f795ee1bdc35f810117e10fa633483e88fcf2f945ac8c771a211de66818c2a8e871f9c3db41af835e0a72366c6f114bd15863bc8d45215906be2b08c0b10ca304446c81af17b22dd4366847d0f1e219c6ca81df043e20c43a18c9714461d0459385050afa2e8c5898bc88e870a54675837710ba1d0c08387f31962333c6a386550b524a8473b483196ea158460588d90d9a11f40ef821f0f1e222c1d281af29d63654433886518222f6459e8abd160233cc4188a8b07c615f406a80db17462f241a5843b162638344c8871f0e4231f447a901d0d4a2c8a366c1af0cda197c43388308ac315843e08dbd01a606bc5ec886703be368c52f89c08b17042c526449d83ca329a0d7c1af08fb219460880f31cb106be54a86690f2a21940ef81af076e12720d7cb7503be087c1ae8a950f2a219460886fb167a2c045d1858b07521274069857d18a610c464f8cf316b62f9c7168c57131603d434981af08fa35dc54386cc9b7b0a5c72c4a958f2a19a409f934f152936d646e80fc9b671edc3dd85e50b5132de35f8bbc8a17106c25184a1003913b6334915886af4dbc00e413f8f36236430a8cb7027e01f42e28dfa827f32dc28586690f3623644458357027e45542764cb78f36236430a86691116142c825813f0e35142e30a88d90f3619a402b84ed0b22142c65b85289b471bc45c646ed8dda497a6ccce831e9e3e726b6c5e71d0532e675a8cb9239935ae23d81c9250532fe4a380a324f132f6a7e8c0298c710c453d4c238cbe2dfc8588bff852e53940694b7fa162))) (q (q (ReplayFast.packedGroup 6 0x1f8c59682570ec623dc29687990ade2c72162c3a5058a2c341df8b1901562c2416dc34311be2eb461c8e491a1d0b16139886f01562c243b289950ef62cc2139cf3d163902ae1398b350102020c02f808500ba01840558ded0eee21ba139c27304ef219459c42738156072e079847c815702ac0e5886710de2cd20e5c78303962cd2107c2971649072e43380ab86d22ce405580ad041e2cc43e0877f105e0da459c8b0d041e2cc410f877f0f820b1405580a7147e25b46ac904d04ee2c641d283a9046a2c440e58c390735083e16d8461161a0da459c82c504ce32c42e88235041e098413984cf163210ec24244cf86d22ce41628cb1046a09cc4b588a9162a123c93c8f8b166a0a5c1ee88db128e127e796801e890b25bc4df83bb099d0b6e2308b0d05b60b146588a9b06d22ce47c58b35052e11f63498b2488c31fcc586836916720b14230847d082e09ca23ec425015602a44b5896f115226fc58a8c45156611a42258b1907761312230c2c50fe62c341b48b3908c208d4139896b11522c542108c8f0f6e2afc0b3814e84e7087c05580a704e609dc1dd83c307821e1458c8b35160a22ac58e4461858a32c21b4c369081f219459a436986d20f0c4348b0c86d30da468a8b3086d30b141338865166a1e0c17c88d51ff22c6217cc7f30fa21edc3da885310a21f5418285bb24ee0d12162c2c51c922cd2162c7650156029c05681df0f1e1e54432821f16622c7459c87c10a4240745108a2314360dac4b98a3d0ad609dc414852d143d08465658210853b2ba454f8ae485270bcc196426f97e23c445f2423187ce0a12105c6d50da200720fdc17f196d06be15d84910835069e19e807e82ff0a740d38669035e2194608817f1cb1069e14e81af29d6069c1d283ed07ee11841f983e1171a2d6c32f8bc917460d2c5f3875d1fd1069e0d7847d29d60a744328c1103f6302c5128867034e2cbc5ad8b8d0e1a197c5d1834b07562f245f3843b1fd107ee0d7847d0f2e082c43381fb1719082e14e81af0dce33cc32f861a83f72f6460887c104162d6c02c829d035e11f416c8ba30efa1e5ca7586f10756036452f8639187a27b44f98bc9188e31f446e873d03f6084c32f829f17ce08d49fc420b835e11f43cb8bd9053a15f44338bc9171a1b3461d41fb969a06ba0d3c29d035e23645af417f81e61e5c30d40c187e6236c1a1879d19ce219c151820b0461021e32e8f048013039c17c8007181e0024698937916e9002617c80e7000e303c1ae800902fe4e4c553400981820be4003849f005a22a44d48a5b08620d345fe868f13820b442dc88fd0e5a252c4e180870012002c0fd8dfc82ff0be4549800718160d0c06080e7181e127c45489a9069a0d7446f81a7078a4c3c5ad8cc5187211a4687860125ba340c0fd82c517e6055c0bf41a785f2001c218849f0426039c6078a93181634c41a6836f034e396c5ec41a786861e7c49680d916b505fe580802d14361d94681879f0f262fcc5ec8c050e3a2b3c8678c4a81830be454980071816039c60789a91a6210c41a6835d0d4605fc8148bfd08160f149c9930f08d233145ad40078d4e296c00389c1086216e424f82d1005a22a44d4834d11fa1cb44a589c3010e12142388add1bd200240058c16810f127c4d4860125ba07ec33e800880b719843fd4007800e065424f89a9010e016c30081fb14b627042dc849f05a200b4454891901ce2be41a6872d148e00244e1405b893e00b452d89c1086216e416888a9032a001c04388fd1346039c08f84bb1a620d34240805b0e5a0f3c327408781ce2a4c60389a91a6210c4446834d06ba0ffc0bb86a302fe40a45fc840b074a237c0f684691b51001e0ca84bb093e084c07389a91a6210c41a6835d04de001c351869902fe40a44bc840b020a11a41a18d0d193e2fa4681892d05263de4437400794b6270421885b9093e0b4401688a913520d3447e891d129625f41b4872d1386001c6f48009001607ec204840f090a056a004c49f14b6270416884310b7222a4016891d12fa23f44a589a9069a42a4060815b0112069c6f24007800e021c0048aed0d1e326a1b4c49f005a296c4e085b905a222a447e894b122a09bc0ca89a9069a0d7446f81ed12f21cb455389c3020a1d34234860125ba07ec060867d02b6021c801426f94b627042188195093e2a4c698834d06ba2bd46f48bed0d3a2fdc553872d06d2270c9b391a125b1065654980e7032a3874603419584de065434e884884df039c0ca826e85270f64593419581ce10c41a68df7032a2d5c6988fa4832b039c6fb8b5705261434446835d07fe2dc40ca8b9f075636b20cac8df07b206526d6cdf701ce2d5c6988431069a36b26fbc2930a1a22341ff8979154e237c1ae83a526da06540824aa7869a127c52d843113821cb455349799a624de2149cd3112f24de4073829315922d046f48d03169d37a624f8a5b13820b442dc802d115237da4bcc765093e00b407388a91352286c218834d15f22d5c6f48bef1bf62dc43cf879317aa30041108219159e1c744e190cf1ff63efc4bc4dfb9a623a426f4cd0327e1143646f860d1bd21434073809f093e296c4e087bf1d1a087c42b834316e1143624f802d01ce22a452d89c10b720b44286829315922d3c6fbc699148e2462286c7bf1e7214326f4c60d11be296c4e087bf0fee) (ReplayFast.packedGroup 6 0x10c473a428f8c321c5a13ccf2b04a252cc13c8807003a079448f833d09f6488c15142798eb252fc15b8ae2841b06dc16c81df10ca02a40bf8797041a1f843ac82790d564b4c44e8f8925a21f0414b80d32532053447d8ad70aad09e63cb80a902fe0b640db820d0fc21d64296886504f20b144fd8c350de60a3a162c865015205fc16c81b70f2e08343f087590a5a09e445181df0512034c073933684f306dc05482d910ca077c0bf8a6d14d635e461a8279051f034c144c2970b0109e6073848117ca34145fd420d80ba21940ef8581052e034c0ed8a6d14d635e4073933715722bf45d08be526462fec79892d317ae0e0c682902f0d3e141c7cc80f911da30243be80af1d65076e61f8d65113d06de09188650f2e06dc2be8f4d0b0106de3cb854302460b6443380a902fe161402c81b70a5a154c2aa801d041e083414b86e503b609e43f0875b04a234fa13ccf3b10ca034c5bf8ba117f62f5c61f8cd11cbd09ce99b8ce31cdd076e0f281da841f1c34060420d829e079436d81db8cbe237438a414f90ca160209ac135057e1d5c3de814f0f6d072e27482a10546094491141b78f2e219416c858519221d64403801d051e197c2c08cc90dca23fc47d820682471e5c0918759100e06dc147865f0cce076a0dbc79702461d643f0875f046a0b64054886510ce355422781df02fe08341078a6b14b60b1413c866f1df601542c7900111ce1c1c6d7412390ca02a416c886703be05fc3cb81b7091a072c1068cb1046a048c14b827304ef231448342738bd209cc76a834b091a10ec4d8899914b634c44e18f71112109ce3498b96841b12340bf844f041a1f843ad823502460a5c13c8a5f133635e458989b1122e2e82091c0d3194a3a541398bc717422d640918be484e70174073899916361e9c5c88a911c262d12106c44f157a083c5358a5b01ce12b413941cb836e16143cb85530aaa150c00e80590396076c36d865f149a081c0d982510e2a21f41a441db85b202a443288670b020a5c5bf8ede8397161400e8797196209445e88865040e29342c041b78a5a0b6405485850f2e0fdc0e582770eb608d412881db144a0834793925d0cce21dc0858655037a06dc065814901ba0a246308ce923b90836432817f041a46c40ef8369133227ec4d88d6518690da60ef80e701a60a5c85841db8a5a219443381df02fe113c0ed82c514be296450e899b1af232ec10787eb0fd20da44628c9286d301741ca89b115ba2a645dd8bb91d6e0da21cac05d15aa2a445ca8c7b172620741b4c6a50a421df449086a7174d0b1643281df04f20a5c0698ca51d2a410c02e8ab915fa2f1c5d08bd717ca4c8c21383a716da23cc73e8e170a0641a419188ee84f309cc5f88bc717422f941a583a722f9076e0ed925c84ef14b4432886703be05fc3f087f3100e113c00e81db0aae083c5368a6b1af2296c4d48277052e034c65280e7041a3274a04814d11f509de1378273987a3b52107c779052e203a106d3230729076e43286670216222c52688e683970fdc3cb80550a8e152c0e587f303ab1d5c27541cb80aa0fdc33787970b0a08b4a5c8efb10ce2194054875b04a247bc776814703b6078c23a88e718c22afc23187b7017e083442740ad94ae3aa43db40a98f2e201405480ab800200142c040a98eb235b46cc405d83aa2ce402e8b350396017459a81df01562c2402e8b35158202a458c82731642075459c80ad01562c2402e8b350f2e083c5928297162a039c218848114d6315c4858b050afa2ca2107c1d50d262ce2054c0ad04e62c840ea8b3900ba2cd40548477074e4a0c4dd89b904f232ec58a91b7041d09ce056805d166a02ac58482731652197c16c8b1110ce2c340ea8b39113602a43498b251a8e0a5c0758883194a2c641d38aee84e7075434e8b3883ab017420740ad80ba2cd413b805d166a2cf4000869d1651029e0ae87b6810b078c38d4083918e394c74d88010a2902061a183f10f11018604b807e80bf0f4c12b925f0f322a0202ec873014e2cc41398b1907662c4404280830102018402e805f058a02ac5978b08814f09cc58c83bf161a0ecc58883cb160a02ac584808501060204030805d00be029c22d8b20814f0da41398b1907662c440ea8b29015202b435a870314261dec053436984e62c641d98b11077e2c340ea8b2901562c24042808301020184054805d015a017c6b8846116421ab43818a111af242640758d5f06d111861398b19077e2c341d98b1107962c140558b09010a020c040806100ba017c22dcb0704ae0da66108dec814f29044ed80a684e709cc1b440a7814e43f2139c273161a0f1458283ad162202ac5848343074a0214041808100c2017402f8f3d163a015449182c59ac637b2139c0ab16120d0c1d28273160a0ee45888d63165a095c04c87931b4a489c02c427381562c24062827283ab0e940558b09058a2c441d683b907662c345828b1903da11841a188df175a08c4234842508ae116c22386131672075459e87170d56070c7b78ae70971075630988df03aa1b7c38b446181562c240628b1d1c562cc2162c2c5160a0f141e58b0d16320da40558b09010a020c040806100ba017c230886f08fa1da46f6447d8ffa0262230c0ab16120d0c0128b1d00b221bc3b287751b4e2cb2162c2c506d3388459840a78fc202ac58480a7015a)) (q (ReplayFast.packedGroup 6 0xec01e8939007e2b741478d8907d219a42be8acd15a20edc5648aa301b204b201fc1f315ca00fc01e81f915aa09e4576886715a20d2c1d3838f133e271401e80410c92426435a827284f307e456a81f300022c040ef803f1362267c4e28c1883f312ec52c81b715e20614570828f10ca219c16c8afd15a204fc61d87c115e906160f98ae5007601040c28ac90a4209e457681f913fe276c2b687850efa2b345128af484e7368c5804185830a0e942ae811f00b207cc0db8af110ce2b441de83c107562b745668ad50f2e095c795418583e62b9430f803b007a14840c280d9053907ce0db8af100f22b340db8af118a62b843c281f31592219c56883c121fe25ac50d820b81b234920f9c1b715e207cc6298ae1007e00ec01e85050cce219c56a8ad1069609cc56683a9041509ce3cb890084171e1410f85f883e7219457e82c70002236446788dd16022bd457e8add0f82082c0f98acc841706dc578803d05b2219c56a8d4b15a107ce2d0829c836f09cc0f9820b15ca1cfc0db80f315d2188438e876b0eda2b845668f0d1df6198c5568ee307da077c56a848d0f4e0d2c79f41b78e3a06da1a4c8af115a3f0c37541b784e607cc1058ae5007e00eca388a27145e286c4b9834906d22b340db90ff256e0f0456e8af315910da61a49471145e2684516836b04e607cc1058ae5007601041b48ee320e22b821b4c3a507c21e9a1a4c1df04e50b5679e8ae0845b21bc57c41f383e62be443781f304590b161d68ad483e70b1458082d503e62bd216ac86511b22bf4163c69d15d90b1600288b900022ba457e868f15d90a764338ad0841709cc1058b0100020a3e576827990ca1a7457e420b84f2082c116c76915f1082e1168ae904162bb4432868f15f9082e020822d15d2189c01e86bf0c9635e4536863b053a09e4105863b0e7e1f843f18af511b21dac3b68ae1159a19a430a8a251116120c42c4279845a2ba4313803f007a01044378af904f2192c4ff8a2b14e909e635f86ad02fe0004576422d845a09ce6b18af8845b1cfc079420b807e01043b28a75145a27140fc41f3820207ca0fcc63b183106de0db8af5159a35fc3e081f390ca2bf20dbc71d0eca1e6c3ce8ae1159a087c64b41ab80ba19044fd869114363354698818a832b376425a83171c8502fe7588b8281670af415a816902be167403f40ad8fa2219446a8869171202b405f80b3113102b646a87d1113202b43f987d10f6a2ebc77b886516e21edc5ea88d510d22e242268ab708ba117c54d895d0b3a166c2dd900710ae18843b1833b09c2139c0198557057e00745ab88e50216050205fc86517aa23543e8889910ca1484600871d10d22e242268bb312ba0d348038621032a02fc1a1895516e22864712419590ca2adc4ae86131f3502fe02e8865089a2ecc55b895d200e18843e8886917120d342d5842518021dac290871d156a2be40ca9301181e1f847ca895510c6289c50c89ad09821d143a387390a6207e41108fbf0d0e42fc20540b3956e1f444328611015a30040598b710f3e3f02056c7f3015902ce4328195181e11345d9895d200e18841a680bf043e1db405989551ad106563e886d28167087c05f8865156e25748038621089a2ecc1a685ab084a02cc5f1895513160db47338ab70c2221942268bb3069a10943e88fa506e62d5c066866514c61472059c05d10ca2ecc3b6821f0e7e0d3455a8815111a18ec30f902b016625547ca89ab200e28644c589fb144e1afc0ca8737210a3e941b9823d0bfe28cc06a82c7205e10240d58680832b18841a583a9043e25544c59498826b1e7c8a540ad91aa02b205fc8d510ca36ac38e8c01015b1e443e8914b05f101e605485850f2e21940ef886705b2048c0db81351b1208b410580ad10f602fc3f087590eb6151c128819500f203a40f98580841b477457141f3a6ba032c90f868480f3048c09a80ad10f602a443281df10ce0b640db820b017e1f8403d80790fbe08320cac1e123de3c6205fcd8902fe076c14b81951bc607cc6ba80be83b736242c040ad90ca048c09a8d8901520b640db886703be05fc3cb8efb015a1d643f08289032b034c0ed8a6d14d6266c0738bd2815b1e5c09183f3111604d477d88651b1202a416c81b710ce077c0bf857f015a1f843ab829f0426160414b80d304e6076c0ca8a6a815b04d40918d8910ca082c3cb8585045a0fcc433875b04a202b4151833d041a1f7c2df82d50b0108363cb875b026a048c6c488650f6e0a2454d420b826a048c1f987970fe618c446d8d55068615dc42c41358246219c3cb81350fe6236c6aa83430e1a3a842ed8858826b1e5c09183f3041a23742be805901520b640db886510ce077c0bf8585026a0b14147820b04f10a3e1479337120d0b1609a812307e606dc3cb8867041a15f402c8f2b046a0b6443281df052e17a41478ba117ca31645ac8d110fce0eac66a863e851f3d7c3498ca3169e2f34440902e826b048c1f981b70f2e219c106857d00b23cac11a80a905b2077c432817f026a0a5c1088f5f0d7e328c5cb8b4f179a0d2c1d585211ffe0e3a108ca4f17c904d6355812307e606dc3cb8867041a15f402c8f2b04a2237405482d903be21940bf858501a609e409a880703e2084209ac0591e56094400e81e5051e1f843ac81350aae143c565428f851e4ae427a8469120e) (ReplayFast.packedGroup 6 0x1744206870d035e024a386c17f10ca2fc44338b810ba210342fc8be9019e236474687f3092607945f584f7063617c2049c2dd10ce033c0bf886517e22e042e8840d0bf22fa446c849d063617c45f5878f0e1a024a2f8c86717020b745b485d1172e0ea41a585f917d2033c43e821f0e3a08fc13a875312d51276975860d0c26127400e45d18bf22fa4067887d11b20b745b48867170221945f88335177a40443df85d109461284746801d0c1a045c18245d191b23b8420d841d056a0aec3c6849f04c60e8c0dc8e8d1a32007224fc78f19d9033e4338b8110ca2fc42fc8be905ba2da45f685a1177a2374067833587ba251c247849f24f1033e2fc8be905ba2da44328bf110ce2e045f685a1177a05fc0808beb0f82280410f8b970752333406784691dc217c4452879522060cd420e854b0a8e17440b4801c914b219c16e89528be323740f69104819f21945f8886717020b745b4821f02fe2fb43e08a01172e0ea41a5810117d617e45f480cf0cbe25dc5e68cf1143640ea067c86517e2219c5c082dd16d2087c0bf8bed0f8228045cb83a9199a10fc22085f917d216845de88dd02022fac5528bdb019e2d3c2be81ed07ea1e5427a8ef70926371a067c21f0be2266450d87370e3e033a441c7c10656464a440c2dd16d2087c54a878f179a15f45a783c1114a386a43ec2dd16d21e143b68bcd152a2faa067c3c110be1c84067440d977a0b745b48aa5172e30ac206487b8fd211f243bc8b51c511c3646d82dd18a61e3c57989528bf321b4803869d17e10b7643288770b0200040bf8bf1154a04045f6879d11b228944338b4f170203642fc8bdb1846005c4458bbd07c20b722fcc581000205fc5f8810117da23643ce88671702289439f863b0bf22f343348d891a12222c3df83e1160517e630f8581000205fc5f8810117da28945a788671702036438e86a5154a1574290876b1e361c3468890170f9a2ef44f883bd0bf10b7616e8b9690ef01e45f544a5890e4372181c50f060508162528d850409153e2a78e4c8c6f22bc31b87b48a9f2c2c6f743038a9e4f62102cdc3115a0abc458420184020814181484f88c2258c123484b83c647bc0a14849956e3af2420ced30039208e04f809d0ab2008c132481d838647aa157c81d10160aba40ed3610969205e1f592a2835b06b45f047fb8206007499088b0895709447494397872e032a157c4ab055d06760ce84c88fcf1144a5247e5a45a21ba185c39f073a08d418547c7853a25523d3cbf917c64e64356800517dd1e264b184608a033e345b88501173d133e267894a83a310e40e8430b88d20c2a3bcc48307e51bde2908c970e6a0b44373453388b60fca067c21f143634c48af8371081e033c242430b8a6607320d5caf70d7e1bdc5f6403b807606aa02ec05d061507be01d805d03dd1dde02e8ba68ee700ec02e916c830301740c040d180760174068475d80ba00ec8024049807601223abc03b00ba3542206c05d007610323a6c05d00763cba164c05d05911c6601d88228de300ec02e8928815f0174057431380760174189431d8076017418e45b780ba00ec2db46e98076017484a41fd80ba00ec0fe42dd8076017416e41cf807601740e7423780ba00ec11b419d807601740ce46e780ba256a36cc05d1f211b4e01d805d0ee510a601d84288d9b017401d86e88d9700ec64446a980ba2102343c03b00ba2e12221c05d08851a0602e86808cdf0174780464f80ba28ca325c03b00ba417a10dc05d0435190602e8fb88c7f00ec02e87e48c6300ec02e8b168bab00ec02e85d48c370174354461180ba00ec67d45f980760174a4745b980ba00ec36545af80ba00ec2d745858076445a2bfc03b00ba39422bbc05d2455111602e84448adf00ec7fd418b807601740c542178076017410b456d8076205a1b3c03b00ba0d9a2b5c05d1be5150e01d90668a3b00ec8014515807641a2286c05d00763f12283c03b00ba356a275c03b1be1004601d8010899f00ec47c448d807623c2242c03b11e9120e01d88ec88fb00ec02e8c2e88c300ec02e892488b7017401d8920880700ec02e8402889f00ec02e891a811f00ec02e808e80db0174036440f80ba24621fbc05d18a90fce02e891487db017461943e9977e212c5dd439587ea051a1c7ca25115604fa1b4c1e311b219b40a4888b1072070438c431990f221c2182c85724e20d12171cc010e3a0b161628c0085ab211418c4119873e04641cd42c78fea1f1a162cbb3178a2dc474f8b9e853b4dd45d9428f981e2ecc6008b9f0e3a380a13cc79919f909ce0f0810b028908b618289b683f31024208817d034902667c9809883e713ec1718346836f232c36c8714830b1b5c36d801c8133031404c886916e504b6713837f236d0266062869d16d607b43358f7321a500fe0f68c74807700ec57c812d159200fc0018adc807f00fc57a803b1c422be201fc03b15f204b4564803f159a06dc578892b10e63cf456883b915c22b5412b9227013104b601d8af9025a388457a412d80762be416a81b715e200fc566879300762be402a8873025a2b74062834315a2369c162412d836e2bc43c9803b15f20efc1d98ad115aa095c6af8f57244e4ec201fc03f00761e0c57c404194a6493201fc03b045900f63cc854d0cca358201dc1f3007635dc60c403b836e2bc40c28ae10f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x8141c382110d8a1b0c21b843919e211f450d8d8107ed09d646c878f196208d410f83a9069602ac60891231332267450d896f203a09d43df831b093d0b7e16e829718b22e840b58bd70f0a099c77b8259055e0ea42c083f504ce3bdc7be8bd685bb0964133823b02d602ac6088ba101a60b745e383f501a60d746da875111150b7610f83a917ae1e140558c1118b2109c56d9113131626f46238f9f1636302411a85dc855f087c1d4834b0156304442e862110c21ce45f8899914460a5c3a080d306e22b6c85e80cd178e03ac1ca40bf817e075a11dc16b174208ec5b981df015603cc00f862118061c746088c5917ae2ae41a581ad1386255451385810d22286451284bf1812088410c8a690a620ac211dc0ab01e6007c3108c030e3a30445d08c5904ce08fc4338b8b25aa0ea46db423984b203641a581ac840b1fac11d861682d72e845ac8c5902d6077c06c834b00f206b60558c0301e61c7400f86211f6d05ae5eb886716e62c7c5c540f7980632f438e8390817f113c4a84087830601b62fe806d13d5012604380f280330124355801902fe3e2414b886701ee01e473f80d28153148466c903a809305ac7c483e90152081402488c1035a168443380be835b06b45fb40a981520abc133816b004e01247c488c107d2223438e886713c602fc3e08767187a10ec52f8a6114b2404c50e8e0f1482082469984070b9a086416e8bdd0d62118423e856f05be08e4157884f0e950b7e27f848d06a2255216ece0f0c4e1b0431f897f109e0d442b5874a815305ac0548f888563035406d877882d701241f4888d000a239c0bf829701a605ac6b282b10f3a03cc43380bf01ce266420b89b085630a5c15880d282d70a5c069816b05630014a72416b800a012444688e7165e03da024c6ab02d636147c484ad02d61aac6c28f8902fe0fa41ff84710562359402483530fc2421c5018a6a85631aac6c28f8910ce365407e404987d205ac3558d8502fe3e240248d6510ce02fc1d380f307fe32c43ea823515362c6c54e89990f7e478a157cbf505622f7a102cb6b05622d9a0c0c0111f7505ae355818102d639347c4416b830205ac002817f00f20fba0c0c18101e63e220c0c2af05622f7c55081ad07d205ac069842b05ba1aac00288b1040a009c2348d65131a219c75892990cfe1c740c042af87d205ac06982dd0d562aa45ee82df02fe001445888ad1c9a009c234880d055e2fd431386bd1aca0d4c4338b83196a0e9c2bf8a5e85bf05ac16e83e901a6470452c8cc308e2226c7c486ab20b24b740ef416b852e1aac0b542dd85ba1f045fb42dd8f8206b2158c6b50d5a05fc002802682d70b747c4404980920ac418281ad0f8206b40bf86b51f121d941f486ab05be034c0b587970f2a2d9c5e5832b1ba90c161588f890f1e03ca158c049000a1a3c013404987d21aac158804905be22c445684a910021fea16fc2971f1101264468bf70092442435582dd916222b4254880b0ff501263cb804916d50ac635580d305623e240b5879729c90ac61f480d308562f743558005004e189c15882dd10ce40c4431867b135a102c102883285bb1c745fa42b18eca1aac3c7879717ee2dac1958de11c5d09960d18a2704c70e0453a420b97860ecc5ce41b99e8e156209cc3f1027106c6132815d136906be2a5860b0b1d06460d881b90291053e14f82df0541033e3cf8994809316840ef4027803e00040a7401f85ba17e45f4801f140221f45f6401f803e034c0bf82dd16d221b4552900717e2009c5de883510ce2e0410f834d07761d32013c1df019e2fb42fc8be905ba2da40138beb0f1e220454a857d13222f345a78c7d0782082a013c01f01a621b4067900717e210c41a682dd16d2087c25d8bed0bf22fa40bf871d00922e5c1ee8027179a34bc64b83c114322d3c4aa866d0ab617a2067c81510ce007c0bf82dd1b61024e3f58320803f17e45f4817f05ba2da44328bf110ce2e0404980cf177a10342d08bed11b221f480887bf003e128c2508e8d003a18341588304803f033c5de85f917d221945f8817f10ce2e0416e8b690b422fb443e90110f7e23642068093148606bc24f819100fe0ad47328ab31646007c3fc918a832321945f8817f019e2ef416e8b690bf22fa44338b810b422fb446c887d20221efc049840d035e127c5f588310f961f3409f8bcd0776087c552817703220fdc7208e0704c60e6c1f18b4f009a0d9c4de8d6b08fa14d42908560835f0b847a984670322381a067c093084a0b745b488671702087c4328bf10bf22fa446e8449019e2fb450087c1199a0e941e083a9169e2e5c8df848f22f612ba067c093089648dc2fc8be911ba12ec2128867170221945f8817f05ba2da440a80cf035e13841b48ccf19821e3c5f580490676098c8df8b968093087c1a583a906da29dc69887cd00910da616e80271dee2f3446e8b691d1a20ec1b4888b169e197c2f48032835f1f4c309887d11ba0b745b48b81043e4bac24f885b1d1a1e6c0f28e3b09f20fd42e740cfa46e1f4c249849109a23a3424e409390ce2e044328bf10bf22fa40bf82dd16d2033c2e88b97081a024c3df81af08d2265c5f5878f152a15f43ed41af82fe21945f888671702174420680cf0bf22fa446c8093157e07ac9ff82dd22d213dc18d88450be232c45f5409382fe21945f888671702) (q (ReplayFast.packedGroup 6 0x199c09286f5173104964338b83177e2aa423b834b074e363c3a6872d086904864338b83177e0064858829701a6039c0c740ab8baa034a045c0f3002f1a4c013400d90ca02ac608816b001a005c433812101160e3c54a8c5305b203dc13b408b802e01e40558c1110ce2e2c045828917690486055800d002e219c5c5816b0f36304455c88ab11b62d6462980d917ca4c8c00f8bfb25a604945b993330782062c5d083dd03b6217c1a68bb5052e251c09080eb13f62caa0edc37113f2262a0c5cea50885049603c8016803f362454a401782d600343cd8c030e3a08ec1c786150cd22d6443381df01b2007c00b83b706c62dcc9998ba10a5a135a00fc23b001a05ac46c81df10ce19a43cd888b071e2d6430a80ab01e6007c3108c030e3a30445e3813f07c22e84462834b1a16241c4e1842713322ed46e080eb05ae293400e8e3f284500360b5800d024a314c11d412582d600343318c0901563044024801f0c4204941338d8910ce2f1c5c5818b06f60b641f08c030e1e38cc5ac80d9077a076c1a68bb5183e31b20edc7670e3a270c4aa8a2714d6262c2d883851fce261c482884e831705ac006812510ce2e2c6c48bc70156012400f862118222e84462834b074e062c4bb8c0283171c747d38f64824b02ac006816b0092007c3108c0916e6219c4f28b8b024a2e841a5818b180632f40c6c71d19e9062e629816a824b00340b58c5306f605ac055886717164ccc60489e516e60034024801f0c421bec331855d18222ae46018cbd04e21c740918a1b07063cd40b98d810a360ac41898bc711ba156c09083c116b1048e38e8a27147a29ac2d8823d113e2284362875708b63b0419589e71da10486055801f0c4234c47ca8375176a109419a400d801a0a5c05580f710ce4c5a07bc07901e500ee14b8d4507dd00360b5800d03b600340558c110422007c5f28c0916e6219c4f28b8b02422d6406c83c10076300c65e80f717420f7418580eb1c4e27ec50d8cd51a6236040c540f7878203d41a580f6807705ac0558867171604845ac80d916e6007c5f29323181227946088211078200ec296800d0f2a3b945f280ab1822007c0b5819f0b0203d433483b7174104860b580ab001a007c5f2812102461e542be8580824730240558c111186300a090c00d0156007c09088dd0ae5048611a816b001a0fd4055886717162dcc6088211264642046018cbd0e3a08fc5d0839b237e11a47bd80d2801b02ac608821117ca00345e380ab003e30440b58d7d18d62a7c4518ba1176a1f8465e846921f21e544338ee523ee151c1068c271486003e0b4841c801b2f1c5f28c09015630445368a6f1af22904137800d0fd214ec2e58c0302462dcc4f28fda801b2f94055801f14da1a4460886951af209bc2968a6f148228745e38c0902d6157455c812107ee1f14194812518061e54006853f139a279c772882b0d1a17f2006c0ab182235e413789f126462ae4006800f0a361c7c0c6871882432f94055801f14da27c4348932318221a546bc826f14de290450e8c0902d615744e781210f8a049429f851b0e3e18e40c6c18d04b104966048c11157253f416488c28243273c5f280ab003e30445368d791c4e03ac1378a73121229bc5e382112646302455c83f302422d641028ba1118a03e407d85850c62380c4bf8e37088a0df4263412187e627c465c80ef0c6211f42c287eb08f225fc10086e90c72049409084cc840b28740558c0902d615741f18205180614fc16c88670a361c7c99989e50e7108166048c1129fa1d9c185416b90ce05aa0e4d09d0b0906b64c3830108f905ae5c5816b035a0f8c0e48ef72666083c1028667021a3f8c6148fef073e52e48f54205840a2f942c08bd702d606b41f180ab040a007c62c8c110cda236413a888b0f1e12fa107cbd716e61e1477b816b035a0f8c0558205003e188462c8c11157230242c0866d041e14145f282751b021ce428b8fed0e420ac45458639077627b45e38d7703da529c71342758c42286413a8a20841f06b40558bd7040a007c2c0866d16e61e140b583e31822300c65e871d0abe083a0e4c16b035a0f8c0558205003e2f5c60882d918061c743b581c9197a16042af866d041f1c3c5f241c9835a08145128580835b02ac102801f0c4205ac62c8bd718222ae45ac805910ce2e2c774803301b218e44f689f313ee326463e890905b2300c0d684bf0e3a1dac2b3834f06a2084c110836106be2ed41578235070a29d43a38c090a621fbc107848d063a2f1c4c281c908f60cbc26242af87c20e6c14c91bf08d20c6c2638bc684eb35dc6708e271aba18e2102cbd7015605ac6a28b730f0a219c999829701a62e2c1a680f318b230441028bc7266a0eec2138adb222626444d589bd18fa10247cf901d054a302411cc7bf15390816102823902d60f74079887f04ea1b3c7198a170ca630e4757839a84eb03cc10282390f1e05ac6a28ef710ce0a5c20a8932847305ac6a28867076e15f432f8932840b02ac0b58d4517fd05ae4338275052e034c102816b0cda08e405580fc84eb08140b5866d0b0108e603c827516b22e8462c823884eb08143368079047703cc2c042058476081403c8b72840b08ec0b580ab18222e8462c8bd71572099c3c28ef704b20d2c1d4821f055e0b7414b801f05be2f1c462868d17f609d4604832b046e) (ReplayFast.packedGroup 6 0xc0e2a9830286c30034435435f87962d6a19acc03001a341a197c00d0f462f12178c353203509a613482f083b3076418040ab893602ac458832f07360c54375432f915a4b343754329800a009a05fc9bd14da060c2668d35130e02fa190c52d1a410c4e35c8e00861b17ac2ef87128617189c4478644860b0d340aa897f2999034e0698bb282ff05fc60742779dfe1eec3db8dd10bca142a0e4d01f07e505a62b5835104ed04f60868fef0cb6154c7538fe3074612cc09e839702d23aba013c02703922e0216dc5490039076e07588cc82f70d442424027804e2fbc0bd8d271779076682e86ea82f705ec5f5802717de07245c082db03b20f0c5b4825710de472c61c8d3b244e076a16dc02717de072416d8b80860322fc72642df84ae391416ecc3923950b6e7058b968467113445f8495046622bc74c81bd18e50b6645f90e708fe2d1a16bc6b31be90b1e22d863d0b5d0ade2018a38855f231c1634297843e3812144c8530e0e215213bc62b138509d646f8f29109102ce3da806185760ad4059801d0b36168c03041a791ae2adc51884f303d6069a137c8d711321c5c0f58aae84c312446dc4211919636ca0e4c1c9042109661a183e509e508f63e583f6847739146ee929b002508464348bf08393009c5f781c910e5083e3078ec8840343ec22d86a883b73cf45e641c9804e2fbc0e48f9316d10726100802717de07243c08d3b179a083c0ed8b96841f009c5f783b307722ef40628b4e841b3b749fe420184022e02102c365112108060138bef078a2d3c1d68b9707862da41df8bbd0402009c5f7886f0eca34045f58c210eea2fb47048bcc8403009c5f783ad172e0f0c5b483bf177a2f6c1008be902f62fac4fe8bab001229ac4378765025e23dc7798bf28403009c5f783c5169e0eb45cb83c316d20efc5de82011a7621ba100c02705b62fba0f8c343050905ee0138d6317dd02ee63284608077109c1a689bd1376263c4d4836f08124c4c17d81a9017605ec01d41df93060cba0edc02717de1e0c3b48b69165e2faa0ecc02710e62fba0e4c02710de2fba0dbc2bb0039000600087a083571c7453a82ff109d064e38e87e30efe29b45378a1d12da383c520873904fa29a4416851300963b5a000c86d00022cea0c7c5230a36286c1898173056105e66b18b9a82d730345d08d4116b1056e67b9434828751643a4413f848a11cc1c541278c1a184c46f8c4d08ae25940da81eb166615d2014c029005a09f2073c66103da06da006c0010019022e047898880f30fc47a2404987a2184c3068c390041008e240918e803f07c415b400190ce000200cc6c9043a14ca00bc07d189d000600f8019002e19b403c8ef70002236402480e701161e3c44583e3024e1d6c3ac8023061a307428787bc824f00043f9808a80471d6c3ac82610046307207bc7b72406215a079c1e302120522073c8d90cda15f40f683f50292039c07994b9038213e442692b481e70fd40f688d91082371a073c66d03da2364306871a8093022c00c80170b16000446c801f00f23bdc33681df111a1e3c6758a530afa222c14a84c3003a1d6c1d2810715061bbc32a87090f7e050c066847514fe034a000c079003200040bf812707dd005e03c801703be007c14b80d3069a10c40738a5f143a263c0248a8516962d040c98785043e407464b851706e61f343e5872105610126073804914bd039e14b80d301e6077c00c800102fe410c4e093a50f7e23643c78ade8093077c06c829701a610c41a680f3003e0064000817f13e2263c4a28fa5152e2d745b2865f0ea20eda00fc0190092007c09f807981ee005a00fc79b0c2a0e3c6c48f5d003e015c36b86db02b640d2024c01900f2012400b407983be223400c8001024e05e40bf80d301ce05ac535807901e606ac81c4179803200040938d8903be05ae069827102fd007e3cd8615003e3d741b185e71bfd056e276801d0b8a3472093c297002d04961a584771f010486646841d08420ad46e640c1a536196a055c8b1240a119201dc15b024e11f200cc69d024242c40558c53018200140bf829717ee1f0400c803b188629ac52d88671969030605580c10f36198c2458120818304848588d1700322f740558005052e05fc43380d31706039c4fd8a6b024a40bc81380eb0a5a0302092cc6b177d03064558b511bd62e641ee8f6d073a126452940ab8156030409288db216203cc14b878f01a6077c6aa8af301ce14b45ee801913f6409a092d0b117ee03040b5812517b905ae14b80d3000a3d34a724125852e034c002817f0f822f3c3be8c37155218ec30f80190a061a9c35281251146310c2868d4508662dac10e8f36824b187c3e08a6d14d628744f88d7914b61cd431c81c90d51048607990b08183077c02c8b5101562f3c1ae812102d605fc092802701e60a5c06990310862039c49d899902f22e6416c80c116d621746b3417986ba009c14b903101a6036425d83ab14f6457485e84811f0e262c11a8cc319ce3afc5b58d9302f206940ec8127129d04960558125024105ae0558121000a009c092c621018104862f08bf706ba2d440bf86930116009c14b80d32062039c4cc8a6b02422e6416c827082430eac59f848122ba43ec3b940c180b22d445e780c11e1502ae5548bbf10ce2e0c0908b510bc205fc8588297015504862f0817f0242))) (q (q (ReplayFast.packedGroup 6 0x6260c4861a8bab1e1486245d18aa614422e7c1e514a50e2612b83888b9b05b42b9857e8b9718342b787168b8b196c2e2865287570eac1c345c58cc203ac1c383ab071916de824857e85af3fbc32a864305ad16d61fe839a8b6705b420e45b181b20ef47898e1b120a0fcc399851d0c7116be46a94688b530fd41c3847501d61cba2d3c3ef08fa01741fb8219210916962ba854b0039168e1fa83e305522b6c1c38d0107f5056e1d8848107fe0f8c0ad8f6282eb06f40ba45a199b60ec424d8e388063336c21c841500620fea2cdc5490cb514f67f9859a80e3201445e928f00e237ba201c45b015d090629e89cf13a6123412084028b3f321c5d684948b3700045c343af90f20ec41d783fa832f0fc427d81970289146612e85188a17209c2d9882c866713b400e41e983d21c4a005c74b05fe213c0058680858b15bc149c55b09ad086e33580550b12183c304864d246a142a0f7c85d0589019e03381ee831f1ad410d402f805e063a0c5c61f031501a6149833280cb01a403240b380e602ca2ccc3d513a1162e33c86f88b0319e42d441758cf205d2013c689004d15fe34280268afb4d74013416f82de009a0b2c165004d05860b0802682cf059c013416d82da009a2bac6e5004d15ce36a80268adf1b4401345618d9e009a2adc5a5004d152e37080268a871664013453f8b4e009a272c59f004d0b2640a8348858b217c16241ef8b6a07ba10dc7e30c95062e35a818a80cb019416440298052086a0e5c4e5039514ce01785b68803237c68743558c4a0d52158c07b156100ae01582b0819f0f54067428185021002088c7990221148601786e8805b00b43734497892e47fa0d7c791035d145e3cc86ec8a1f0f44a2e45058ffa2822280c5bd11d50a06464828089ff0f9462e44f78cc21c3a279c79f1ead13b632e8c1e80c30af4030420b84160ea2270cfb50761134ea258394898b4c3c0bf44bfa2860e5a0dac1b509a5041608283fa878b00448a8414f80aa19ac079825700aa053a1dfcf8f09360e9425f83bf078a2d246b18bc1098a2f0c4d3805518d1131624d8f8f097e0efc6b184c489af1a0c01344bf9f1e126c1d28b7b07962d0c27084d71e7a2df402a84bf029f1e6467f814f1b2e347a270cf8f0936095c25f44d7897e126c1df83cb168604247c783a519fd13463458026898b2cbc5e043a1849e0e8225fcd632941053e12b8923029e469476144b3a1e20614129810d07be0e7a0ffc17f06fa1f8c1f7828f05a6188c2a18985139e14f42e58fb2817b474424d80d307ea336c1f183b11d76109c4598e1714d629cc4d48909086a10240e884c7017a0b0c0ff897a895b0ea40bf837d1676120473644a99bea317a24fcd6310e605e60bc83b916a5056e213934c800f1bcc0038a6a801b00340ad416b801a05aa24dc00d1e491256006850089170034481447f801a1e9a23bc00d0f8d02c600680b0853b003414e4475801a350a02ec00d00b9016e006805a851f00341474473801a2942233c00d1109096e006825a88cb0034371444f801a5202224c00d28691116006902a888700349fb443b801a3d2221cc00d182910de00692ec886b003498a4433801a4bba20bc00d166d0a36006828c882b0034874440d801a36aa205c00d0ce10ff600683fc880f003447143fb801a2dc21fac00d17f10fbe0068ab487c700345e243e1801a23a21eec00d0ce50ede00683fa876300345cf43a9801a301a1d3c00d11c10e5e0068c0c872b00345ea4391801a2f8a1c7c00d0ce90e2e0068676870f00345ab437d801a30021b4c00d0f550d8e00687a486a700343d44349801a304a021cd4d092e010a197c00d29290c6679e8b9285c70034171401f803e1d62187c86f0ed21a3c5fa42af9ac62d4a132c00d01c221aa002c00d055d0006002800104ca1602157cbf90d1e3032132c7d1117600043fa8c85069218da041cf3d177100063fa88c7115e020c0008b77118e0abc3fa931100e209945e042c58e3e1c843694265801a00043fa88c716ee0abc988807118022e6c1d9800d000221cc6004071800a39340e186df16660c3c8d388750a1e38f2000c00d08d22ddc3fa88c71e3a0abc00280270e7e0d8c6c18071000218541328b9f053a2f8c5e28bb30c4e1c744e182c513322a341b48b5684cb1da41578b7706c6360c1328b8f24322e92132c7f5055e231c5bb8f1d063209945ca43198fea0abc4638b7708d20d8c6c1807100023c7400280270c4e185439f831906a6486438e89c313320cbc335837d27de31e45b1437d8f3e3d4218cc615172221c418c836706d31e7c02a866b1f41000678e800084cb48645dd4001801a00140138001023e1bec13283691bbe2ad414e8be317aa2f145d98c0d0c4e1dac215871d1ce60bc44e1895512fe091412180fb01f226ec50c89ab219e1024205815106fa25341f981d7058613121bec9750906428428b4369801a377c5cf4265801a09945cf8eb917250996002802706d21da41d98ba517722eec1a9871d0a6e189c4e1826486d3003460a8005004e2ad414e8be317aa2f145d98c0d0c4e14dc3b5842b075e1c744e1895512fe289c50c89ab14ea433c205824302a21bda000c00106cf00347638b9f07622f12000c36906ce00021b4c00d0c4e1e8c5f14367801a1c743d1829d17c6463c5ab43638fea45da059c0b30f6d) (ReplayFast.packedGroup 6 0x34e2025c1c5075a126c0258b8b156e392424d88d5092a0d0c524811c809707141d690bb038a0eb424d81590b3d00160cf849509360e940028343034e012c08ecf3d09a500b639a873d0e420b3c016404b80960fd424d8495033e0014102867481cb121c24485068097067c0028abf033e0e9424d8495000a071466d834b05620d0c0d38205175a0a1446f82e9023a19841c881ed072e0e542258e5701a600244eb89fb032e1c5c2f78843141a0394025837d1de215a20cbc6ab0e0a4fd442c879306f904761a1828511be0ba45d681ed034e0e543df87c923361c6c03f923703861834421819716ee12e4599829b24460474261856106fa188438e876b15110ac61d28495033e001424d8343034e096a102c3430fba235433141a780aa1e7c50682e70545067e0e28c870756336a09dca6d14d6287452d82050e79016e36b8c24800b016c31d8005098a04ec2338589072a0ea408f87bf092a099c24d819f10ba069c12483f50bf6096c3118cd70e6a1f8c3f48a2106d6397c2b88541009e2734486424983da198415841a7833e1624197805b0cc2126c0f6813b0c42158438984d70bb2199a0cfc05b000a04ec2c4849b04920fd433a858902760e541d4849b092a071400284c500b609241fa85fb08ce047c3df8267034e067c4eb8a3d14d6375c78b87e908b6243412d908a833f162409d8467072a336c3df825b033d09260f6866104920ac63ec82b084930e5c21b86930ac2194c38985550ccd067e50d8cd51b0e40ea080d17301f640bc71386ab0f16135a07dc0fb01f2017202dc49b0b12001426284bb092a099c0e28cdb02760e440808467072a0d2c1d483ef0f7e069c18d819f09121b2475b80fb14da29bc50e898f133635e47078a410726025426d87e3049225844af805b130620bc196826905961cdc1b9909d0a29136e24d8495038a16241d4813b072a119c00284c50976099c66d8101034e1efc84d88250492016c4b0431b8be61fa47188d2c834f1efc3f584a514de29046eb882707ea0c6c46b806f1ba5067e24d8589000a131425d849504ce071466d813b07220404233834b07521efc1d2845b08fa260c02d819f0c3e24bc4bf8c7d148229b439b882f044201a20cfc11f04ce116c486804f08c2258c23e839108ce0e541f784bb10ba14547438aaf0fae03e40bb84eb033e069c12d846913ba0e4a0cfc39107ea11fc3f8870280b7126c2c4813b08ce0e540e28cdb06960ea41f787bf092a17ec2fb83f503da235c17482b100b6096c5448515155e03540bb80a904420fda080c467072a0d2c1d483ef0f7e0e5c080819f1976311c6bb8eb71a5a129422d846108fa260c4b184db06ca08641108891049201a452f8ecb0d0a25fc314862b00b91a1642e851501f20e4c44e864489b70ea4696845b130611f41cb8467072a0fbc3df825b1e6e1cf421f8441143601a41fb8a3d0bee20ba0cfca1914b222441b2903a825b0e5c1d483ef0d2e1a640968a1914b2147c44883f306ca067c39b80f90b09067e1fb819f0fd61fa423e8489126104b665d8d77025900162c4849b0652136c62880048d071a3c1fa44db89360ca42c483a5155e01bc0f384db1586084433b4681872e31441bfc69d07e904ee2c483a5093612541bf813b0cf70fd42e1c68d065104ee02a81ed119619ac618813a86ff125402a858909360e941bf866b0bea170c21b45f583da235c557806f00f2367c19b818502750dfe1bf849b092a07142c484c5065e1efc1d28aaf00de1f642fa86778d1a0fd2334c71d0fc63f322fac1e700aa0ea406e85f50cca19a40a58faf0ca319442bf45f581a60fd41f7839108fe187c485828f1c0629b453787991af229045068edb0d6e0c6c07c882f104e14542fa87eb08f90dfe24a8589065e0ea4164803d0cee0dfa33cc1e701b90dfe24a82c9007a0e441fa84c5038a336c1a5849b074a0dfc66a89c30e4e2abc03781e70c72033477a92c1033119de30f839086ff27ec535806306fe3b6a33ac69d072d170e01e805503da19ac6419161297207043cc87150e26072c30794b10fbd03760b38c8d0332037429f80268563235c2f282b10b8601fa339c5b3003919c666d800901a61a4c2d9466d821619a63328f188ccf170c30c42e9867a0ba46e9466388be01e232fc469090213c491b80d28c97150c26b463f82ce15fa31ec01f09ad0c3638986190bb20c343dc46378cc20dda179c6bb0d72227441682cd05e6022c03445f189ca135a13ac8df156e117c22687dd0c264bdc9388e3504e9130e04e80a1098504ee0a4813b0e2907162f884d31e7a0ec20c8c10b03c252e40c88575038904ae0958f188b83199478c810b00aa322c160801d067a33e42a4807f0b82163a2f8c3b10be216267108a3a829719940a58ef9004e118c49385888bf3156c3da45f1893612541d88c87062a0e943cf8055068617c4506431581021e7c1a1831505821ff408845f180aa1e7c6df860b02222e6c6b183b08bd31e7c1a180a10c16344c16045e591ae1c6a120c24114d10f0e0b38026820b0d741e181048bc314e424145dfa46a1072271d3cd02620e721d1c16f0afd0d168788e3324b61c52170c61510ae2144170879f068904de469861524e20e8c2718857062a04da1d1c8d30c2a49c419c8307026f1854469886907460e6c1fe81371d89177600e8a531fe9)) (q (ReplayFast.packedGroup 6 0x10dc01e839108fe1afc64192c10afd01f602580351136016c0cf849500fa00f421b407d809600d41cb889b033e125402d8055038a126c1d2807d03da19ac6419161037e070488087130c1e10dc3cc81cb296201fc3388a6b0d261bcc06e80d280fb012c1fa8675006b067c24a805b00aa012c0e28cdb0696001424d83a5111a01a41fa8035156e226445f84c500fa02741c8861f0d1a039c0be828f01ba01fca5882b50257392c13040e780d20fd402a879904f204b40f080d302a212040138d050a5a1f3a04ec07d075200f41be81a70cca015404e81e702723c640a58ef90ca10276332803d00aa01fc095833d09be057411281330f76051c29f8df480fb0fd402a86ab0d5e11fc26b857f0cca06442ad8ef905ae007409c8eff0ac500d60cf804b00b6125401a849b000a01a43cc83f500aa0e94346807d025a139404e4035893600d445f84c50096067c002805b00d20fd407386ab0d5e17c2073c04b06fa126c01a88bf098a067c24a805b00aa0ea40e28cdb069600141d280e70eca069c0cb81750a4a16f42c1839102fa187c8b08f19051e43248f741a78c4219a20cbc8bf09ca4ac20bec49b117e012c24a83a509be13bc0ae91370c3e0a3a0bac37d117e01ec03483f5111a01541d48267097618ec09584df09de057489b80d30de612042568a6d14de29c49068a1d13b2290450a8245048607fa0aec15d28f104ce77c8133083a195c069852d095904ae33280550255039e073849b006a22fc262804b07520df43f1807d00f612540cf805b00aa0e941648a0d0e3a137427484ef0b820e4430f8e71051e14b420e8ee1255205ba073c04b06fa126c01a88bf098a01f403d8495033e016c02a83a9038a336c1a583a5141a19a427484ef0c4e17041c840358936001444c844d00fa01ec24a819f00b601541d281750b7a039c01a87bb240e0574472829f0532160c2738f3281cf12540cf800501cd05d600281750b8e012c24d819f00b601a41fa868d09c905d624d819f000a016c03489270c0605d40f0835682eb016c24d8495033e0014034892700fa0e940ba8899089a01f403d8055006a1eec903815d11ca136414f4175893612540cf800500b601a44938899089a039e02a83a50f32027601a87bb15360a7a034c8d71d7a3b243078ab680b7012c002849b00b6039c034817d07ea3af455b844d013a1404293409d898a012c24d8495033e001475e844d01a6065c0d3866107221afc0f688d7156e0714240842519b60d2c1d2825b013a1c5c2dd84050f761f84152934d114d0276330862103da235c75e8ab7089a117422f870502ea171c2f1859d0b1602740e181c109f206f415f80cb1f5a03343f0863918ce229a0dec8e5270212aa0d3c19f000a126c0f688d71d7a2adc226845d08be0e9438a85e50b7618149b79207003a23940e08144832f126c0028ebd089a117455b801b859e1394903802709ae06f400d417d8d1a012c37d806901ce131402d8005033e071424a849b074a04b4167817d0c3a226455b84e5004e135c2e381bd25e905f637d812d01a6120444a82cf032e096c0be4197866e202451a935f26de13c427281e700fd05f600e81e102a215fc35585a50382228c1c8840b14da187c0a289f11ee905460de81610376135ca588284825b11340078015100e0984339406981ce131402d804b072a0ea4002849b06fa01a446b83f5025a034c2268dc507223bfc34685a509ae15fc2ad8813016504ee17988a0825b012c1ca85fb06fa1f8c3b881c519b60d2c1f7849504ce126c25d8481201229b45358a6f1c1e26a452089b322e20b3409d8411081205f434d81630cdd01a6025837d01ce131402d8395038a00140cf849b025a109455b844d01a6120403483a906fa1f8c1ca81510b7618149ec415183da1c5c2f286ab0cc2229c2ca8390827720b416682ef05560cb2034c5ab07521f8c3b883ef07ea17ec8048a6d14d629bc70789a914823afc166814d00d21394013412d80b6001444c40e78652012c1d486770652126c310804b072a071466d834b033e318c232837d0e3a039c10883910fc2135202dc05b00961a0424d40d193661d1c3a28245063901a63b8815502a2055c1fb840f01a226cc24287230a621d1202dc04b072e0ea40e28cdb06960fbc002819f092a126c262836b0df607b403487e10fc61fac3f4837d08ce1f0409d812d0c76198402d819701a61204004843120864a645358f6f034e297a0cbc661002a065a096c39707521f043da83a50722438c0968763001e139414587b701a6197c1528faa82771ed4562801f0eb609441b9408b8cc2065a034c467093613140258397072a0ea40e28cdb092a099c25d87c100d23c244128365147e287481d4069872e1f041ca83ef0be617dc1d5806908820fdc045825b0275022e252889f0ada2282034c8911d96296465d84a5114201a4244808a87570e5c3e0843f0442096c79b439384a248ca1b9c661030a18dc695436b80960cba007c01500e61ed42ad853f09ca098400e9237001d0ba63f5887a85cf294c3ac42cf900e17e2165c6ab09ad0ac614287b48223044404f85e8822f1ed408b828589ca01fa102cbaf0f69069e0d4847d0ee6055c33f851512fd065e0c2859282b305b474680b2823b10142f2404b8b1212540e283ad033e126c1d2834300960a145c191c702b2) (ReplayFast.packedGroup 6 0x106c18b934881671f8c3df820919be2862003c0670136096c23383a902fe0e541f1873f0166034c4348cdb069a109c05c8007086502e6213834d0ac215fc0a69313135626a44c78adb13920fec1c38661096604941d8400799b61bec310800709660e1c06c83bd13e902ce39f80670136096c23383a9072a0f8c37d817b10d2001c04bc0b9012e07fc00a80730166061420e813d246a1154074812b0c6502e6250844f100e155411d400799b618840bf83ef0762001c1a580b9151238dc431898112fe1f143e186c50d861d046708a6d0d2a16c43188fe7017d02e61a586210e421c7c06d8cbb188e02ec69a8fe7130e370454580b900b9036e38f87210c4227b44dc898b0c721a448b7802a817732ec6238d351fce261c05d89b080cf026c12d8467075205fc1ca83e307de0e4430f806708d2110c23d847108f2034c4348cdb01b60df43f1871d2136289c50d8cd5138603967238c9681b7187c23381970a06116c04b80e5153e1f843da90e301b6007a072ca6d0d2a28743488776812f2abc5558ee1083a106c0af80970f5e0aec00e85510eb2036e1468ec306d1019e04d83950722187c12d83a902fe0fbc37d888d00ce0df43f187012136476451387c50f8633540c4863880cf026c1ca83910c3e096c23383a902fe0f8c1f7821101a6019c8db80e5110e29b434a852f143a27c431c8691017221a466d883f0381019e04d839502fe0ea4233825b07220844069886919b610cc10a811100ce1f0c3e2839502fe0e4410880d307c6336c213834d0c3e0fbc37d888d13ea036c30d4067872a05fc1c8821101a6336c1a6861f151204441ca817f07220844033411187c60e941de843919fe3b0c088838680cf034c1f18cdb084e0d341ca83910c3e05fc7f489f5070e036c033825707be33fc088839a80cf1c7c39080d319b6109c30f850307de0ec40028c57044a39f450c89d50906019c3bb42258e3e1c840698cbb188e3ad47f3846101f6258c74392128423187c1f7886919b6065c8db86bf110e29b434a852f143a27c46bc883f0c721a4484e81c189061dda0bdc56102f5065e0e08dcb02f606442b9819683ff202440384e3003a097c1fe81151b7507064048807039607020f0c0af0d95072e2b9801c838b1b2c31887c500db01b4416417b8382372c0bd41c19012201c0dec01d02da15fa0d8c0af0bfa18c4417419fa4be357c0df8194832f15bc22a81670e55064655782b082fb15840bdc4d709ca14fc91a807f0746059c64641758ac2135a0b1d1cd070d05761a7817a82ab11b455d41518e3e06020a5d1a7100a09441b48758827f058c640813e828f1f0c6e7413982ce1072095c59d0f6904662728159004d0446084819481cf122c28b8348813b089c04e40e588e224c2068c24f023102761278969073e0a640df83090969020e04e8082814f11fc1f483b31ac902761d9831881030ebc9f783e280fb097408c40638762034c14e91f48097153432e87ff0f22185479387611eee163c2548056806b10343db400f89ca1eea004c7e107521f8c007837c800b125424d8035068600140cf8081013a012c044800908fe001c19484c5072200d40e2839500c61f843f9837d113e14dc5368d791c1e03443244063806a012c00284950936029c00480070652012c24d8035015a0e5c1ca808908fe0fd4262839119b60fbc002819f023e071425d84950a6e01f43b286a101ce284452f8a6d0d46147c072806281cf35e470782630c91027601a8005033e125424d809d006a012c002849509361c7420680a7840a0df2004c04b093600d41d28495033e07c40f6800706522eb413a839719b6029c91b80d30012289c4fd89d7000a39841ca88df0df613140448391102a047c0e2826701ce29f483e837d0eca14dc53a871d05fe0e0426082c70d921922073c04b093600d41d28495033e07c40f6800706522eb413a839719b6029c91b80d3001229ac97b8469098a1f8418b88a7003a1aac0dd857e81a30e043a740a791be4ae42e58260800f012c24d8035000e02b41cb40078096001c06980a70d050206088879f01020b0412681b0814f00d4002819f092a126c1d281f1175a104c0954007809602241c881c519b600d400084c50d7e001a044c0350002029c24a849b006a0d0c0e2804b19b60d2c002819f074a1314056839701ce0df409c81f1175a1094234814725d6184c306923701a600244cc8089026615842ac85c481130e543b5871d19b6034c0048a2709822664234863b06960fbc08f814b02a226ac4bf815501121fbc06841558c5a18ec08f815503363ab400e415587da1184909893501fd054666d80d30012289c260899907de10d43008155054a03443dc87ef0b02118427e893507da03fc909414b8c5e055c69141478cc22eb40f883431d1a1fdc05b86db092609cc32c942925720b944118839053504e602583f50096126c01a80ad0ce904ce29f87b480fb0d0c42a80ad072e0d0c66d90b9026601ec303813901a601f43f08c6082730d0c1308c611d1a20f420c4133a17232a441e87b481cf0d0c3c980e71aaa33a47e38e6a81cf1e4c1a18bad20fa100452980b70db63d52053c495093600d4002819f013b044418a80a7010101f600491f080b707843364035806a012c02d817f06521a4c1cb405b80fa1aac02580351136067c24a805b0936)))) (q (q (q (ReplayFast.packedGroup 6 0x19e033808f00d5025e69e906b011f20240c2406d8ac21952035c06724e634f2033c54d1fea03a2029c65d0eca0d242a6829480a305f43ec80b88053116c0b8806b00cd00460fd80070df600a402e83e30722034c30f80531cba29b402883a500da03cc1bd83a91cba29bc5208a6d1c1e287453583ef0aba099c046834906fa1c741c291b300ca17fc4e18f9506b20d6c241801112ae279c4b38223048e32541918ed0811b1e64401406d874a0f8c14e800506ce0ebc4bf806d0cd6015438e8aaf06fa1e6404687b70f76118c2c68e4b03a9023652a82a1054608ac54d405180ba0ea41f1802901a6014c72e8a7312120e4430f80070aba1bec02880f3011a055421380da811b0dec1d483e31cba29cc4848a6d1c1e29ac1c8861f07de099c046834906fa1c741c291b301ca270a046c2671af227c450e83e308e20e4430f83a907de1e6412b8fcf0ebe0e1c043852d204e191c36380eb01de11f422d8d5f0a2a023404b8cda80a30f8c0698e5d14e624245378a4114da266c4b6847107de0a741d8861712fe3d9c71182030e3a1c7c07c8515121e253c028808f03021dfc1958de70e5a09f2047c3232386060c0c3405380ba0e441d48029000e1f843f187e90fd60df40298a6d011e0e4430f8163017f266c14e83b112fe3d9c39080be80a70ea43f1837d0fc2001c029808f811e036e4348cda80db0d9ca4b83ae80a70ea43f587e907c63ad422d894d08c2244406982e908e21f8c3f0861f07de001c2ae86fb02f60ec406d806d13721dfc40f84cd030610a402981d70a460d5428a904e82f70df40038163903203ca036c3a90fd61fa41f18eb508b60ba4036826701e721a421940db87620a740698c47194e25547b380bf8e3e03ea036c0d308e2187c1f7806d143227b44dc808d92b2187c89780af085201ac29187350c721cf4390851501aa088a036c3b1053a08944aa405d800e26bc437848b0ef602fa014c0070aba1bec09283ef07c60ea41c8861f005221a466d80f314da29ac5378a73143a266c7078a41121201b41a4837d0e3a32cc1c291b30bfe14b411a8641076202340bd805d070611140b483510cd612344b082470656087c0c9408d99b60f8c1d283bd082a0e1c1fd80550436193428984630e6a1efc3dd405d87c6336c1d4855d0df60172043c3910c3e058a02ec3ef1c1e0e441be871d0bfe05ec8d9899b0c820e1450e81730c3e0e0c02e844508f60d442468961048e0cac043406d824a0e44014886901e629b465d8a6b19b6187c1f180070df6065c1c1814f02d201b424580971f9e217c393844301b501b61f183910c3e29ac1c1814f02d2047c35f873f14da266c4b683a90aba01b4046815106f63f3c1fd832b043e381413e824b00a2244c4b34169872229b46bc898f13e20e1c713869501b2344407788890a41054630f83e307de110c1d88dc11e3e08dc71b80f902a1053e1f183bd087210540a7838680db29cc4848a6f148229b46bc899b07220ea41f183ef0aba05a423d917914f20ec41c38fcf07f60cac533818300d905a62ae83ef07c60ea40b4839082f711e41918183104e01b63e2806c82d329bc5208a6d13e21a4434a81c481e7336c30f83a907c60fbc0038a9f032e0d241be871d02d20e941de8439082a0e1c1fd866b00aa03cc0bd85c90d8e17fc29d844f003a28b42b289c5204505ee0038a9f074a10e40cb834902f6289c65983850a5a08d410d846309ae0f0c2b78aaf27b105ee5478a9f1fce01720b4c3ef153e065c0b4837c80db142c036417188fa116c1fb80af0a4608220b4c71d151e2a7c30f8fe71a5a116c230805d144e28f48d9815d12aa27b44c58f1303c1017623e89c708c21c7430f8a1b0706270c0b4815d0a3616b42844029824a0e4430f83a907c60fbc00386fb0fc21f8c3f487eb06fa065c35f805d14da263c4348cdb107e023c014848b0efe025c40c885f0e3e1ca41d88e171fa20602047c439082a20641fd40298722187c5368cdb107e29cc4848d79133625b450e83a90fc60df43f587e107c61574047847b22f229e41d8881907f60cac10f8d8103063814014895f0495023e5378a4107520f8c1f7855d0d2a023a0a7cfcf07f5023e3f587e908b61a44033405d8d7e0df430f83a907c615744c391b71afa06b4047845b08d2110c4b3890d10d2206466d848b07f60cac10f83bb00ba25ac7ee8e0500a208d408f85b480bb0fbc50d8d3107063f4428a8a0500b904ae27285c6810f20b42858086824b21a41df8872817f02fc43941118a9a1d84074c18521ad03961ac835b078902fe5e183a504160f2c0a78b54817700ac1b840b38a9a197486b8caf0f321b6c0c283770cae1d849d18113062228dc21140978c3e0f8c4f8898f12fe0d2c1d88fcf070e03641de8d110e6214ca033c9e70361001e04d83a902fe0e541f183ef08ce096c033800708d2110c23d847108f2034c791817d10d2336c04b837d0fc602cc3f18621017619a43618695080502ee38e834f06a20c746598a271436335407240b38e3a3a3c62485350a620d3c1a8805c800f019c04d825b08ce0ea40bf839507c60fbc003837d0fc621a466d80bb0ac215fc0a68d9101a602cc05c40bb8e3a1f8c31088a114da29bc5398a1d1c1e25fc5208909192e05c41a8821f0de102e60ba817d0ac215fc149853f08a60ad40b6801d02de) (ReplayFast.packedGroup 6 0x4944348cdb0752001c1fa83e3002e022401788090522169403385a88113336c1f180b101a611c42d180bc802f017404b8a73121229b46bc899b131e29ac092886919b6001c1fa83e301620e4434f861f1db61a6c41f80170112110c238808f01a50226148819b0c3e26a466d83ef0112023c06993131f2a424c0d2871f099d023e148880702da113c059408999b60fbc1d88005069638dc8b781ee802f04941f180b1002e11a4238808901a5005e003812510d21cfc00b805d012e29cc4848a6d19b60ea41fa83e30162023c19184c7099a109421381c703a6034c1c38dcb01ba064202ec09714da276449e812510d2336c1d4800707ea0f8c355847f0b52019c148805c80cf042c321865b116a0e5202ec007024a0fd405886af08fe017404b8a73121229ac4d48a6d131e21a466d873f07c6005c01781d101a6019c1a68427262616848b7836d081203541534097807602c404b889e8167108c3d98026812f00ec058805d11410216557923501de01fa02ec007024a0fd405886af08fe1aac1f1844308e20174069406799b6034c15483871a0210ca01dc1250752001c1f180b10fc21f8c3f487eb10d2005c01d808514da019c234847101a619dc0444067800e02c4092837d19b60ea41fa808f0d1a049466d80070162019c01780bc811f266c4b6837d07c60e4430f8d05107e14b40a88763046a0a5c20b401799b60df41d483f507c600140a78415077a005c1ca825b07f6105c1c385fb0ec63404296839108fe10b48134085800e02c409283e30076049400380b10fc20fd41f1808508d211c4069868d0113372c0c884550271021645180b080cf04941d4800707ea0f8c1f7802f01a6168c4c786868077336c1d487e90fc20fd423f86af113a00bc069842700761bfc264405d805e04f44048807026211d2017cdcb032211540b3857f294a169200bc76511ee122a003c00711a6022407283e302fe1f444348cdb005e0df438e801701a60d34213805d00ce188406b886307f61d0425989c9070d019e07981750ac2226432e88210afe4bfc32d405d90d2336c0698427069a11c41be871d0fa2234c1c884450c3e26ac5368f9501ae10244fd83fb054a025c05c8066802f001c072817f005e1f44044942700ba234c44c92350c2602cc0c290f1002e1c5c92d81b51d1206cc8de839d050e216a02ec3910fa2509c02e802f06fa21a466d83e311a620544468899084a48d42d58613011e0b843f08e8d033603dc335808481ef188438e838722420e1c06c83bd07221afc31083ef06a20d3c0b488a708f215ac78889fb0d2a335469881fd06e9023e310871d07de0e5412d8cab0ed627ec34a8a1b01ee1ce4018c2210c9d00be4348cdb07c61fcc017803101a611c41a6808e81ef286c66a89c31c8e1cea079c561068a2262077c2b504ed039607280e990d237e2072c007011221a44698b2f1f960be206dc51d07e502ce32e8e3311a61854276801d09421c6c09b87dd112e3b6200bc353002d0226003805702fe110c1d8886919b60d2c00287d107c6234c047837d0e3a02cc0698427001a0fec04486211bb625fc4318b6d05e2342c18289c5135629b43a08245086a102404b8e8b02ae03fc8508ca1126d022606983b110d2336c1a587d1011211144d5840900ce0a9405cc573176102ce38e886919b60d2c3e883ef11a60174a13862112fe218c4e1895514da1d044d089fb143227b463c838d07f603ac04b8391030a353c32a839504b619843b58c490e721a441c382d10b61025e35f8cab114e0e543f086150f3e2142047c86919b61f441f188d30fe600bc3db80d3054a2edc21384090eca1e443c989ab04b60fec10f91128113234c2b081750afe518c410806b0cb6198447f40678fa2234c44c85b70e2101763e888d3023220da02bc86900a30014439402f8fe61f444698015113248d43098ccf0f2603da014c3b3174500461d987811725001e008805d000e00a406d83e3077a10541c384b307f500a6003801110d20222003c05d075205fc1f183ef000e0044029865d011e019c1be87e30e3a00a40698e5d14da29ac5378e0f148229a41c2852d046a01ac3108f9512fe336c583802f04ce0cac1b180571d9a20b2017c35b0fc639745368e0f070a29cc4848a6f14822874378402980ce0df438e83a907de014c2ae86fb07fe0144310886919b600bc4bf866912aa28fc53686c30d8a28644c58fe71e2600a2017c71d0fc60dec37d834f012e048c017821f19b9025e1bd83ef0df6025c1c28a271456383c50d8a6f147e261c4f48fe70d2a00a204bc351069e1f8c04b8a6d14de29cc50e8e0f148224243784097930e27a47f3884e811f01741d4817f07c6001c008865d08860ec404780d3053a025c1be871d201229b44cd8e0f12fe2334534862101d614b42b08658812f0a74069817f076202cc450861714da08d44cd81db012d02ce3f0811101e5023e02e83b108860ea40bf83e307de001c008805300a2188404788a114da29ac5378a73143a383c520890901660df438e93cf070a25fc8c186f081670174221817f00220144003805307520ec404788a114e62424536899b131e18841f183ef0df602cc43483fb19b6087c11b834b1e2626c465686c30d8a1b32047c17f07c61f843f1837d016621a483583fb19b608d4195821f07ae26c2035c5610ca5)) (q (ReplayFast.packedGroup 6 0x141d8834b005e0df411f871d070a1d4c513402f80ce010c21983f50d1a00ba021c067075205fc003810f05be0df43f1837b04ce0fd425d83490e3a1a3403080d301b602bc08f805b021a0f3c1ca8043134a17ec2d289130cb6013c19040af80ce336c08783f502fe001c16f837d0d1a0184069834d0e3a0d241d483d904ce18ec1f784bb0222048c2ae86250c46049450c869f0c2202bc3df851d03ee086424b87390b4a144c06a8aff0226166c61c40db80ce05fc0878cdb07ea001c16f837d0d1a0184069871d06920ea43f183ef01b6016c08683950086335c18985a50f861f14073899114de40a428688a081b7019c66d810f07ea05fc00382df06fa1a3403080d3069a0d241d482670c760fbc25d838701b204442ae81230c4a188c0928a19131605cc34d9029120a036a092ccbb193228a478a824082471c743f1866912fe1bf451f8a6d0275044603383f502fe043c00382df06fa1a3438e83a90fc60e541c58cd70f7e125c2d2865310420c0c0dc410f80ce336c00283b1021e019c1d4817f06fa1f8c1a583f507de0d2438e8111002e034c24090090c2e29b45378243143a263c4bf8a4102e640a428e81c882231abc0d3410f800a019c66d806707620d2c0bf83f507520fbc087803d072a096c233868d002e034c0888a1b1a6231bc039902910ba14740578734822326644eb8a6b10ed01ce50d8cd513861a6c34f8072821f019c1d8834b02fe0fd41f7838701b21a3401a801704b6119c1c580d3090233c450d8cd51a6231bc8a986392052088434d80da82071b74055c007117e0f6405540ff98a2001a07bc0070602076482e8c63117e20142a78233021e1e6400e85e70296355a01ac0350f3215342ba827e81e730e4271406790d238845c3806716de04147fb4067800e015c07989af07b6019a079c8691c4243d2074cc3918ed016e08680e900b6353416d40e7821a28ac4ed8fef0cb6199429680e681df095c451889f08d21f841c4876301d614b48178e5f179503a63328c2880c3001c2478a5d1e4644dc15d806102da059c00e8aaf00fe1ed42f585f081cf29a482940e5955e04b400340dd800e113433c4017800e113400b40d790de38844398d4909c100d6657906d04f223fc103853f09a1005e01a8eff01ae169425e8e99002e372c0c840d7852606f204ac461012a319206ac53f0606144200bc007089a059c1e1857f0ab6005a01ac00711262abc83d80350786156c00e403b8076194a017c007025a224c01a8291005d02f628a873480d301a400340b99c660cca059c007016218242f240b1800e235c13080b1226d01a602a806907e217d2039c0730c71017600388d7089a123c064913711320f64116805c816300d40db4097800e235c0ba8561058a15fc272853f0f16023e47f88d0811308547428b1a810b1e644b840738eee03542c2405380a6119a038c00702ea158416284e521ae186455b826e80cf023404d405d9e0e2aba018c031000d00d6003844d0926226420e815f155d00c62b985f10afe21240b08aae800f001c01881250cf500c60038fbd000e0ca4018862107c60fbc434853d076200141a5800100e200d41d4834906fa034c09f871d12aa25fc23584271432262c4d5836f1d16102478980d5214218444ba80ae806300c40744035917a453c25386df19a62b0a018c071000d005e25e8102801b026c073886e800f001c00681250ced003600b8815000e223409283ef07c60fd40bf800d00ba034c238886919b60d34154838700ce00d420a83fb165e0df4451871d14da111450e81f5072a096c34d876b0d3e1ce40188734806b01740698427069a05fc23883f5006a0df4451871d14da29ac539898f12fe26a4484869f22de0db431289e080cf049400383f502fe0f8c00b800d00ba034c238886919b60aa41c386ab08fe04347f7865b0cca00d401dc82109ad00d602e806701a50036092817f07c6005c3e88443076221a466d80050696003401d80d3084e228c0ad8a6d14d629cc152898f1352242401a8b0f1e2645bc75f9183054d00ee00b87d10232005c3e88159010a177c7e18d36801b04941d8886919b60d2c002844302fe001c1fa83e307de005c40a86ab08fe1ae435d803b06fa1c7404280d3001a109c03989ab137a29b420484c71cba0bec161875d03bd02163e881590afd00ee00b87d1000e1fcc01d90190f6e1ed406990b901fa1e4c6a98e6910aa0cfc15f4073933625fc2bb8ac680cf2cbca37405d8fa2056408c8e07246a107421084a3056a007403f855b078500ee00b87d10fe61ed4272813302b200540399235083a34dc1d14017824a001c1fa868d00ce0174092801706fa00ec1d4800707ea0f8c058886919b60214069843308e23974154920d017a29b45378a71070e28744ec8a41142a07d41698394810b005c00383e1005e022491a808507861eb444c40898fae13942f8854b27b1019e00b8349024a0df401d83a9000e0fd41f180b10d561abc35c86bb10d2336c03380d30be218fc04240678e3a11c472e834d084e29b45358a6f12fe28744c78e0f13522904311862502e60e14204901f05ee169a02ec125002e0df438e834900760ea400383f507c60fbc058839108fe187c73888690a72336c34f818f143a05cc34d840f02ba19a200bc125000e0fd4346805d012e29b44ec898f127a) (ReplayFast.packedGroup 6 0x1c841a6821f1432262c6c08fe10175006e0188291058a0074058800710924d7c00d403380ce002416280b101a60d34018801d000e004c1fd821f11ae30e402983870066386c42e861f13220e4463e81750e6e13943df884880a70f6c2578307073500ce0038009058a30e403380b101a60d34018801d00260fec10f88d7070e036470d80331316264c1ca8d7712aa250438e837d00e20a4499c839123ee3fd40758579141d0146004802b00ce188402880d3000e113403380ff02fe336c00983fb09160ea446b805d11320ec455787d90696005c0f5834706fa0edc029866b0165014e0588807000e235c2268899155e07ac00987d9068e0da41468aeb0bb609ba028c02b00ce002407f817f19b6004c138402f890232ec62388a7217a1fac3f480fa8057001c00488d7015a00ac0178007015a004c3b282f9245900be0038871015900ae0098007020a0c9a011c261003a079427a400990d2002200bc7e30319002601183f50b86008c66d83f500260fec00b83b107de001c0bf80ad005e0ea4245839108fe10cc30f818b070e1a3406e8aaf01ca00241be823f241a0e1403b84870912289c29d86d908f9008e028801790d2008c003801700021f442d7801301fa2de408288728047001c056801780ce19ec4348067002610cc33b80608027004c02b80168027004c00383d9068623540118e8d093252bc27c402380a61f44003834311aa215c09a90b921c9005e00380ad0027019c00380230026040c0bf40138026019c1c8861f075200ac1be87e30e3a0d241f7805b07ea11fc3468e71002e14e4069889f0cd229b4537835b06b228747078a41090a1a6c0e680650d3e103a02dc01300ce0e4430f83a900560df43f1800700460f6438e834911ae21a40648cdb01a63e545138a6b039a08d46d084691872229c35f82c48047019c011817f065203fc33b40239136019c01580130722187c01183f508fe1a3400b828e8047004c033802b0692010c1d8837d0e3a21a4002806910d2336c1a583910c3e0e1c07a805b058a02c401180d28087019c1be839107520e54021817f01fe0fd423f914c8087187c29b871d000e1f8c6e291d91ce2157c1fa87bf0d5617c4424402b8056004c021800707b202342338067015605fc4fe80d308fe0fd41c883ef0752096c30f808910d2336c1a680728113275c4fd8a6b01dd010e01580f700ce05fc02183b1002611fc1fa873f07220fbc003861f015e3b6c7cb80f9070e031466d800506961a3400b80d3121612047018a6d14d61c8438f8515133626a424289611636252404482f703f102be009806707ea0e446bc8a6d1216034c34680168087019c1d8802b01ee05fc057811f00ce0fd41d483950bf6004c233847f07220fbc133825b0086187c34680f9002e034c4858e0314da16144ec890d211502be01580f700ce0ec40bf801307220e1c07a804380ce0fd400983910d1a3b6c00b8d791022034a015c00700560f64046802b0086001c0f6825707b2235c6d08ea3187249a49f485db0e2d010e033802b00260e1c12b800718c605fc4348cdb0722096c6888da124f627b461c80eb1aee389c162402b808600ac034c66b00d102a612d93528057119c003804307e207b446b806704b600ac1628031003a0cdc27d84f900de3f0a015c067072a004c1c880070c3e21a466d83b10696318c0bf83a90d7e02a449789551512490463e89ed0f861f142978c970c72086401540a98026019c1c8800718c605fc35f83950c3e0fc40f6886919b60ec41a5800511ae0ea4390871f0152113405884f51d7a172440384690fae1e1c53688a70fd6040407d8e548153004c033839102fe001c1f881ed0762235c1f783a901a6120434a80a91ba613d475e833725ee199c69484b881531c7c390861f0696001c2128ab71cfa27d42d5858500561ddc1108a230e82332a021c067076221a40028cdb0026010c1c3886919b60ec41a58005000e318c0bf80130722187c13c809f0162034c240913d0d7e00c2021c0670722010c1c3405b8d7e0c2a021c0f5000e318c0bf825b1a2227b46238d77167e389c0cb80d28027004c021805b000e02b4042cf6910dd016e00383430f3e23545248ab70fa204d47e08e8d1b1640946c64053800e1f441a188d507b2125c0278e8d003a1834980404f83ca126427c40438026001c46a87f30fa229f2009c86900ce010c66d800700a6013c03882df0c4200141d8834b010a096c02d83870026036431c89ed13e627dc4aa8c7d0e821cb48a9405b800e021446b81ed0492198475e8f03156e0a4408e401380ce001c0218053009e02141ca80ff02fe336c16f83b1069601c4624825b000a188439f83a907de12ec1c380d913ea18e405489ed13e6311c63e8a4122ba004c05880d3217a016c07680bd05d1004e0508e450aaa08d412883310025016e110842f163642f413480ed105216142fb83f2809f001c021806711ae336c1be804f07b212cc24b80c9070e034c06c805b072a159c310803100c70b1400e405b8cba02e2027c06706fa1c741d4804301fe05fc3f1805319b60ec404b834b0c42270c4c0892f144e338463e8a69136605cc296804f072a096c0a38531005618e2027d39509da1aac05880628087001c16c802f8086019c1fa802f00ce10cc3468060805f019c66d804307f6087c245817f0752))) (q (q (ReplayFast.packedGroup 6 0xd0c3c980d5157e038c0f38f5b028a2b1445b40719e7a01c2070c9ef01d901fe00d8085000a21cc1d2809907ba1fcc3c9807f0272006c1a1879319d2115c0658f6d196215ec141885506f2038455f407f80360d0c3c98ce908ae4ab40758dc9035e2a6c00e807f03ba259408985470f6e14a442385908227163c4238a9c81e7272c00d4005803621cc034800501833dfc055c099018d001600d80850f260d0c00280ab11be012c02c8127141502ae4398069000a01cc04283a501961e4c0ae805901d60e2c675801d01563d6410340ab88ea1a4c2d2407381560ee40444005810a21cc1d281590f260014085810705cd001600d80c510e60e9406580c100e61a3400240cb8036094468d40c18f2603040658ac50039032e06585530cb61a4c2ba40cb8036037c06586930af903063c98cea80d321cc09683a5010a281c0348143018e006c1d287910cd604ea034c873025a0e940428a0700d23e4c83a4021803603cc3fe85550dae37740a880c10226165c010412d810a49d409680c682bb406404240c798e221ba042c0c7010a306a08ac08d076602aa014c0291791021604287e4821f1aac0f4400b9456002a042c0c710e6045400d810f019e02120adc35f179105065a983cb178101a604683c900d1043e03b810f10dd04566cd83cb055d043e3b4937081933a3455f885680ef358c03b40c7818e0322068c01b067603bc0a0893f0875031e06887e4813f006c082807b11be0cec1a080ef00fe11cc09b84e7003a150c268809f018e08ba082c01b0092237c0f68ed30e2e03be2b781ca81a321cc06881151ac605e206ec01b08ae3134a2092f7062e174a068c69301a2393c43983a50686043c042801b004a1f8473080dd11be03bc2df815b04b230e42b7810482b710944488a5919760b2c44f40ef803601ec62680ef0ade30e206ec34303da03720acc01b0cc207b40f887c908ad041603d864b01df006c27f80c70afd034600d80d1020a127a068c30f0fca03bc08a8873074a056429f855b0036125c0688c7f0a1d056600d80d1004e135c0518d570a1d045600d80c5010903be0778115093d055e5cc83b916a1045600d810581320212077c7e5010a1a4c07784970b4a196c08a801d0c161fdc082412b82560b7c1b4415580360f4c12b8d5f1a0249f402c809d022502b60f685610cc202b438994ef09a104c600d83d119de4f34051857f0ae604c20a8c01b07a20e7c677865b09323aba0a7c7811771050600d88df07ce08c40f6833b0682172c27a801d037e15cc0a0843b01c6516a060d26b0181052e3c0943a8257006c1e88519073233bc2718113100e3c9a091c19f003502b600d83e70cc207b47d7812280f30b3c03c8561011619840f6857f0be220240a4830c80f3006c19480ad0c3a04ac22b814b00f2079c07183370332058400e414b8036115c03f84ff067a08a406f41498266052403f935f056615f400e4149826605849a48164827f1fcc3c9863c81ab1fcc10240058fe61e4c6a98e691aaa3c9c2d2925d040e15f406584d1000a035202fc05f003500e600d86150f2219ac1f58055007247e40d78547027e037c42541479cd60cfc3f987b7153632c209fca532486007209ec791196209740208d550a8e15cc2be857e8277010428c81e30212051406f81398a8e355209bc8df03ca15cc2394135803600942e794408097435c025818482633a5c13f412d80361e441e885191aaa14140208547008a143a092c46f2371048e00d81ed07ce19840a4409f813e15bc2b184d080f7006c46f83d100f607ac01085cb187104862b088df03da198438a410d821a039208ec0fd0055044652281ce821f006c02488df07a2013c3df8e8d10ad043600d865d1c66515403541058ab617b2081c5d705ea16e2080c35d003500d601e803481ff0fdc17440b5834202d207ec56121e103de40d80638b9a018a077c5450a9230e486140ed87f22a7c61f8ba881d7095431a40e78f7e03962b082c509ae208429f865b022a510c08940dd91be172c61c84f88067123c8d1803281b700bc268855b0241028605087f7093903662b985dc81ab2afc5d74005800a0992064c005066902f6002816a8177001477540b9800a292a059c005086d02c600284be815f001420340ad800a0e9a055c0051741025e0028396811b00145e34089800a2d6203bc005180501ce0028bfa80e300145eb406f800a1f7a034c00516e5019e3e6823c80cb00bc20e94a504c216942ad84d08077158401d40618b9a09e202ec3390511016e29f87bc80af1e4c3df87f320f9014e3f986150f221d0a028c2e9104d010e002832e8067083493c40318fde0bf2017c167157e0562015c5610cba1854a3187130afe237ca33401f8cba1854a31871b0e16061200dc00506c1005e26b853f0745004e29f85d08013158486b400791be1fcc3c886151d9e333c3ea833b00fe07ac57d85cb0395001643480070012235c009802b00ce0fec66d8017074a00141e0838703da006c03781f28037001c7518b6111ae0324009848b1132212422e820f06d2010c28c8291003e481a00bc02b00ce336c009848b0012014401983b1002e187c1c88071012d005e0338009058a02c4069834d0062007417680ff02fe004c1fd83a9002e0df4038839100361efc7b587210e3e014c623802f217a1b1c07d40538e3e) (ReplayFast.packedGroup 6 0x3c37d80d308e210ac31d8031076211241718999133626a44de8a6d1d7e049433e877280630014349800306fa007c1f180d3001e002c1fd876d0e3a047412d80e7005700149de91c08037000c00583fb001e1bec069801f02fe047c015801b005f000c1f180d300060014006837d02fe1a941c88831185a1a9c1fb802f0d921b1c23e402b800a000c1f1837d07f620c4238842b0762020422480a51332266c3f689a9137a067475f401b808e13da005c00301a6007c1f1837d0e3a05fc005838700360ec40158cc7072100ae005801b004a003c015856102ea15fc41088ff0cb5006e001801f0016009400783e301a6006c01786ab00ae0b1426b857f0a7e028c018801d04a60e7a018c05703760e842be402f800a000c006839106fa1c740bf8c6b23ca29b43e687cb0d4e35e422283f3204e0d6c1ac85e08037015c005801f004a003c08e8059003604742b0817501ca15fc29f8165157d002e0018005001a003c0bf801f07c6034c238842b06fa1c7401783910c3e002c14e8477051e111452c86c90d8e26ac53691c10d4e1024407806705f611f2005c003000a187c08f826706f603041ca876b0a6e1a9480b80310d92002c1ac86a70065002e38e892f0016068a019c00d0ed61c7406e8d6f035500c62ca8c6a805f001400786610d2615840178661007500be30a879f00aa164423184d6804b1a4c002401f800a1a4c00780270006003c1be871d02fe034c01783b1053a120401283fb0eda08fc00f83910c3e270c7398a27076a1d2c1c38537007e0e5200fc00306fa000c46f8121070e007c1ca825b04f5007e46f801e804b000c017829d0762003c37d837d0e3a05fc40a80330722111430f8a6d08ee270c4ea89fb144e00c41c3813701ea3a340d180250a6e0e52018c0030c3e099c08f80b9072a1dac29b917300623adc163403380ca05642b08175058a15fc29f808e805f003c03f8105009201ec46f8abf021a04dc0648343013d008e002800d0d4e42441f9400f800a000c1bf400d80060fba002c09700070034002808d001e000c0444005800a008c006886f001e02c44fe80bc801b0034007802f028621ca017c00d10de003c011848b18e240640388f7f10e50036006886f08ce008c007805f01ad0036006800f00462cbc175400d80661a4c0078065000a008c02c92ad019627f4039800d005e035406d80c708422afc20f87b10236207428880f2806700140398023026a003c011800513fa1a740ab88728047008c04188728047003c0118071093d008e007800510de48b41a4802300e600cc24f408390de003c3b48140805300a4031402391be00a40398065004501c60028073001e01fc65f406980e20e4a011c0830686008c0f58abf014100a624882bb01bd003e0348029001e161a034c09b001e01a204dc09d0052003c7e7809a813b26bc007c001001d00b6080802c8037027400d40eb824e006a024c0490035038640b801a81bf44d400d40dd82021bda067c2310035031e620801a818b143c00d40c1819e006a05dc0df003502e6062801a816f166400d40aba92e006a053d1f9003502666af801a8123115c00d4085a4be006a041c965003501fe1e8801a80f3116400d407786f2006a039c447003501c6113801a80cb0f9400d405787a6006a023c3d5003501061f5801a807b0f9c00d40118f7e014a007c00f018e00a4007801127de21ca008c01b000a1f943c880410946316a007c0110d26003a008c029002204544394011802201da013c01b005e009c03184e50fcd004600d83eb1fe1003e014800f007a21bc0088872807b003c437801b07d61d944018f68801f011c014801b000a00bc0078005005e00f421094a5083a34dc25b84d1037e1ecc29f87b101e6045a007c2bd191a11443e9800e808f13cc002802f007a1074251801d0ab6009a01ec01b000a114400287d3023100a601480690036015c014c029018e026400d402980360314038801b000a111c1f381f1018a052c437400d8036111c032400590e60014006803d00f100164398029008e00140008072808f006c01480aa801b006c002803d001900a643980470052001471080011ae5011e00d80c5013600f600080048053006c0148005025e0a044d740298036001409780c5012200a2002c00500d2006c4398047007a0d9c1d2800500fe095c92f8d5f00be376405b81bf02aa475c2ab926880ff056c05c83cb017500f64398047007a001403cce21041500f60238005007a34047e78047024501ce7108b55079a2dba023c005008e01a6245886e8027158400d80c50be2004a02bc0c50135011e00280570135004e00d84570a56011c009807880af006c02b80050132035a02bc005007a017c04d403d800a26ba014c76f10dd0016439800500d2021401493ef06ce00e404140118022053a01cc01b292e2afc01c402990e601a40028029010a020c00d887327de1e4c08a8367074a00f402a80a701d647e46e48f63057e29ac52d82390251001600d806910e6030400d800500d2021443983a50f260d0c03f88df01c635ec039805700b2049c42c8a5301ba07941c787c880af015c09a8025084a1f84529889101c204da071c01b11be0d0c3c980c5175a07c422b86131e1e294c0e1843a80ff21cc034807f00e2038c34e815681c701a4002808500fe21cc1d2840b0036)) (q (ReplayFast.packedGroup 6 0xc34e83f50026034c1fd801707c611c42158883074a02041e384f7070d005e0018001001600141ca869d07ea15840098ef704b60fec0958021000202b2004c005002e1a4c00440178002001c001800501a605fc3e0801309160fec1f180af08e201d4215832b14c229944418a4112120f1c74084cb070e17bc0e3804323ca19ac56c40098002000c002800d000e1574069817f0f82004c24583fb00120e4430f8093002e0ec414e8481001e1bec00d8a6d14d629bc4cd897f14b626a4520871f0e421a9401186a7212225d424183f7055a03e42089213071a054c136805080370004002800d0006001c240801309161f041fd80930c3e3adc696845b040200944f38a6114b228744cd897f1482329c38f80fb24260e34136826b105e1cf429185fc802f002c03f800f058a30e407480c5279a01f405180ef003a134429f804480130014005800300120dfa009c005002200143498001000600140bf801f04ce009c233801304b61a741fa8029058a006c22180170062228200bc00b000a000c34e83f500d200ac1c88561002d00ae0058003000a01a434e83f5058a006c1d8802907c6007c133802f0d4a1a9c50e8017005a1aac7b7401b8016000c2278084802700040038003000a009c233817f003e034c01583b1053a096c34e80330fd61fa400d801307c6479494b81a90b7100ce002801f04ce30fc018c6a50d4e29b45358a1d14b600b44484013801600040018007000a01941ca869d07ea096c233801f0fd61fa400d83910ac2004c1c38031143a27c481d87350426217431c80cd0be2024403b4031800e00140068481003e099c4d58a5f14da1a9401186a72122224410086f312ea00b407881a91432104462380c30559006e00080070006006c3f487eb08ce007c133861f0152009438f8721143a266c6bc80fb0c8a484c364809480570014001800b004e026404281bf0d3a0a441fa802b02aa048a015c00b058a0b72013c00b0006017c0bf8027088600ac002800300161a7403083f4805f0014006800714be29b4353843d0d4a3adc07f402b800e0014001800b0002009c1f1805f006a0e441d88799003e034c14e8075085647ec8f28a5f14b21f8423f899b1986388c2048387054a015402080ab0f7a016c55987b7014e139405d80e100dd009e0018005004e00a41bf40278006002c00d800500be0ec401a839101720e1c07a855d04ce034c14e861f004e30fc5368a6b1af225fc52d8a870c8e41444e686a50045009e00380030722187c1c380f50fd61fa4012899b1af225fc90980870f123a1a012c007000a003452f8a6d1d6e080200fc0070f82001200dc73f0017001400580118d260ca2005c001000602ca003c00100060ea2000c0050d26000c194800707c6003c00d8387003e002c221800104b6000c1ca83910df60ca40bf8027005e00c41fd40018006007c1c8801b070e002c1d8800706ce0ca41f1817f001e0004008802701a500460028ce5167d0006007861500021e4400387bf0022009c0a3400b8006001400d8387000e0f8c007801f00160fec1e383910002009c09e80d3072a096c215804d0f0a0d5401287bf157e00ac79b81770e3e1a9410b402580060e5400087f30f6a0b3c87180d90049007e001801b001e001c1f1803306ce000c1d885610c761bec01380d3003e000c002832902fe4a5c6ce91e523f606a408140338006003c000800904b60e542b0801b070e001c1f1802580060014006832902fe0004597802707f6034c1e38785085611c400f91c11e6e2964532821d197624243528d350221007e00087f309ae13942ad87bf0f6e05242bf401b800600140078329000e0f8c0bf80010e7e205400d83910c3e007c01283b108861fcc013802f01a60fec0408033054a1edc3df929723ca47ec0d486c705f60ada019c00500060f8c069842b053a0ec45698409063e26ac4d480bf14d634d2017c003000a0ec4194839102fe000439f8815004e034c14e842b005e1efc94b91c123ca47ec0d48a590d8e0adc66182fb081100be00087f30f2604fc02e80ee804b006c00f800f000e000402383290fe62cbc01382c51dee31dc0ca810903c602dc6de839f157e097409980ba803f003c0038001007200440018005000200e4335861507c60ca40bf802700a6034c55f810f23c9006e0078007000203f4330806b00da15542a9810b020e37d404587550002294c194802726920ae425882d4800f000c194817f0036003c37d801f072200941c38007072a096c02c802f07f6009c018c003001a00141d883b5009a0d543c2861f102a034c14e8481167e463c4ce858513b6279c3528324805f237c0008793068603ac42c813714a5001e00780070001009600f800f11be000401e80e3007e3bdc06880cf00f20244309843b0ae6032200fc003001e0004025801b04b6000c00f83fb0002048402583950ac21bec01480218afe000c194817f0762034c240829d070e01341da863b029a23fc32d852d0baa275c4ea89df135232ec6238943082202d43b982f71635007e000804b024201642b088df0f260d0c075885b10b2294c0f280368037000403f800f11be009c03d8021009249d404f804f0191002e59780018002003c0058025004d002e001801b00160fec00f802e8037000c002800b07f6007c1f1801b070e0f1c0bf837d1062) (ReplayFast.packedGroup 3 0x1400880050d26000c00380050012004c1fd800f00520f8c0068469058a113c04080631106109400588090016000400a82bb294a016c3de816f09ca1c94037400d8002000c0058007000a004c1fd832b091603dc3f082911c5e10942d94009800a1a4c0008007000600140068009072a1a741fa801306d2096c069817f0f82122c1fd801707220c6c04986a50d4e007400d83e30856479400c8f36803b001400380010006034c009848b0f820fec049839506360ec414e8481004a02a450e899b0e3e1c8481d80fb242609ac1c6401b801601fc1628c3901d204c200bc007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469611 : (runProg 6 (evenMask 217) (s2469611,get4 s2469611 0) p2469611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h44 h46 h50 h58 h59 h61 h64 h117 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u114 := (R u50 Z2541 50)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2469611 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2840,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z806 1),Z3722,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1431,Z4155,Z1431,Z1431⟩,Z2035⟩,⟨⟨(R u7 Z285 7),(R u122 Z3093 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z3901,Z979,Z979⟩,Z1547,Z2317⟩,⟨⟨Z500,Z3331,Z500,Z500⟩,⟨(R u7 Z1130 7),Z3977,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u1 Z1649 1),(R u46 Z2450 46)⟩,⟨⟨(R u6 Z644 6),Z3540,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1330,Z4054,Z1330,Z1330⟩,Z1836,(R u50 Z2661 50)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z863 50),Z3782,(R u50 Z863 50),(R u50 Z863 50)⟩,(R (R Z1479 u89 89) u125 125),(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3919,Z1002,Z1002⟩,Z1571,(R u46 Z2343 46)⟩,⟨⟨Z528,Z3382,Z528,Z528⟩,⟨Z1170,Z3995,Z1170,Z1170⟩,(R u50 (R u42 Z1707 42) 50),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u7 Z694 7),Z3579,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1373 u123 123),Z4075,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1889,Z2693⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2896,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z3829,Z911,Z911⟩,Z1500,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u1 Z386 1),Z3295,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1057,Z3939,Z1057,Z1057⟩,Z1601,Z2395⟩,⟨⟨Z574,Z3437,Z574,Z574⟩,⟨Z1204,Z4015,Z1204,Z1204⟩,Z1772,Z2601⟩,⟨⟨(R u71 Z730 71),Z3619,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1389,Z4096,Z1389,Z1389⟩,(R u70 Z1944 70),(R u50 Z2764 50)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z2928 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z945,Z3877,Z945,Z945⟩,Z1529,Z2256⟩,⟨⟨Z453,Z3311,Z453,Z453⟩,⟨(R u70 Z1097 70),Z3955,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1624,Z2419⟩,⟨⟨Z610,Z3500,Z610,Z610⟩,⟨Z1274,Z4034,Z1274,Z1274⟩,Z1802,(R Z2645 u123 123)⟩,⟨⟨Z771,Z3661,Z771,Z771⟩,⟨Z1410,Z4128,Z1410,Z1410⟩,(R u71 Z1997 71),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u117 Z2845 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z814,Z3756,Z814,Z814⟩,⟨(R Z1450 u61 61),Z4163,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2042⟩,⟨⟨(R u7 Z295 7),Z3098,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z983,Z3905,Z983,Z983⟩,Z1553,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z506,Z3339,Z506,Z506⟩,⟨(R u71 Z1144 71),Z3981,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1661,Z2470⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3550,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,⟨Z1339,Z4060,Z1339,Z1339⟩,Z1847,Z2665⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2882,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3787,Z876,Z876⟩,Z1483,(R u57 Z2078 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3247,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1009,Z3923,Z1009,Z1009⟩,Z1576,(R u46 Z2353 46)⟩,⟨⟨(R Z549 u44 44),Z3388,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1178,Z3999,Z1178,Z1178⟩,(R (R Z1744 u106 106) u114 114),(R u50 Z2545 50)⟩,⟨⟨(R u7 Z701 7),Z3591,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1377,Z4080,Z1377,Z1377⟩,(R Z1900 u69 69),(R Z2697 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2901,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z3837,Z921,Z921⟩,Z1509,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u65 Z405 65),Z3299,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z3943,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1610 u64 64),Z2401⟩,⟨⟨Z578,Z3445,Z578,Z578⟩,⟨Z1213,Z4019,Z1213,Z1213⟩,Z1777,Z2617⟩,⟨⟨Z745,Z3625,Z745,Z745⟩,⟨Z1393,Z4101,Z1393,Z1393⟩,Z1958,Z2768⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u122 (R u121 Z2979 121) 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z3881,Z952,Z952⟩,Z1534,Z2266⟩,⟨⟨(R Z473 u106 106),Z3315,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u70 Z1103 70),Z3961,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1628,Z2424⟩,⟨⟨Z618,Z3508,Z618,Z618⟩,⟨Z1283,Z4039,Z1283,Z1283⟩,(R Z1821 u44 44),(R u50 Z2649 50)⟩,⟨⟨Z778,Z3690,Z778,Z778⟩,⟨Z1414,Z4132,Z1414,Z1414⟩,(R u71 Z2003 71),Z2814⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2850,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z3760,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1454 u61 61),Z4167,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2049⟩,⟨⟨(R u71 Z301 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,Z3909,Z990,Z990⟩,Z1562,(R u46 (R u42 Z2334 42) 46)⟩,⟨⟨Z513,Z3353,Z513,Z513⟩,⟨(R u71 Z1152 71),Z3985,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1687 u105 105) u113 113),(R Z2482 u110 110)⟩,⟨⟨(R u70 Z667 70),Z3568,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1347 u59 59),Z4064,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1851,Z2679⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2886,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z896 u114 114),Z3810,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1488,(R u46 (R u42 Z2122 42) 46)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1034 117),Z3931,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1582,Z2386⟩,⟨⟨(R Z553 u44 44),Z3422,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1187,Z4007,Z1187,Z1187⟩,Z1749,(R u50 Z2557 50)⟩,⟨⟨(R u71 Z714 71),Z3602,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1381,Z4086,Z1381,Z1381⟩,(R u46 (R u6 Z1920 6) 46),(R u117 Z2736 117)⟩⟩,⟨⟨⟨Z163,Z2906,Z163,Z163⟩,⟨Z928,Z3854,Z928,Z928⟩,Z1513,Z2214⟩,⟨⟨(R u42 Z425 42),Z3303,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u6 Z1076 6),Z3947,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1615,Z2410⟩,⟨⟨Z590,Z3472,Z590,Z590⟩,⟨(R u57 Z1226 57),Z4024,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1784,Z2626⟩,⟨⟨Z755,Z3645,Z755,Z755⟩,⟨Z1402,Z4107,Z1402,Z1402⟩,(R u7 Z1971 7),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z969,Z3885,Z969,Z969⟩,Z1538,(R Z2270 u106 106)⟩,⟨⟨Z480,Z3319,Z480,Z480⟩,⟨(R u7 Z1116 7),Z3967,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1634,Z2430⟩,⟨⟨(R Z627 u69 69),Z3514,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1293 u58 58),Z4045,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1825 u44 44),Z2653⟩,⟨⟨Z787,Z3710,Z787,Z787⟩,⟨Z1418,Z4138,Z1418,Z1418⟩,Z2016,(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u50 Z854 50),Z3775,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1468,Z2060⟩,⟨⟨(R u71 Z309 71),(R (R Z3208 u110 110) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z3913,Z998,Z998⟩,Z1566,(R u46 Z2339 46)⟩,⟨⟨Z522,Z3375,Z522,Z522⟩,⟨Z1158,Z3989,Z1158,Z1158⟩,(R u50 Z1699 50),Z2486⟩,⟨⟨(R Z682 u110 110),Z3574,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1365,Z4069,Z1365,Z1365⟩,Z1880,Z2683⟩⟩,⟨⟨⟨Z88,Z2891,Z88,Z88⟩,⟨Z902,Z3825,Z902,Z902⟩,Z1493,(R (R (R u42 Z2141 42) u44 44) u58 58)⟩,⟨⟨(R u1 Z370 1),Z3291,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1043 117),Z3935,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1586,Z2390⟩,⟨⟨Z560,Z3432,Z560,Z560⟩,⟨Z1196,Z4011,Z1196,Z1196⟩,Z1760,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u71 Z723 71),Z3614,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1385,Z4090,Z1385,Z1385⟩,(R u46 (R u6 Z1925 6) 46),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨Z189,Z2910,Z189,Z189⟩,⟨Z935,Z3873,Z935,Z935⟩,Z1519,(R Z2221 u123 123)⟩,⟨⟨(R u42 Z437 42),Z3307,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u70 Z1089 70),Z3951,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1620,Z2414⟩,⟨⟨(R Z601 u5 5),Z3489,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z4030,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1795,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z763,Z3654,Z763,Z763⟩,⟨Z1406,Z4112,Z1406,Z1406⟩,(R u71 Z1988 71),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3089 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z3897,Z975,Z975⟩,Z1543,Z2276⟩,⟨⟨Z490,Z3323,Z490,Z490⟩,⟨(R u7 Z1124 7),Z3973,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1638,Z2434⟩,⟨⟨(R u6 Z635 6),Z3521,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1316 u89 89),Z4049,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1831,Z2657⟩,⟨⟨(R u1 Z795 1),Z3716,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1422,Z4144,Z1422,Z1422⟩,Z2025,(R u117 Z2836 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2841,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z808 1),Z3724,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1434,Z4156,Z1434,Z1434⟩,Z2038⟩,⟨⟨(R u7 Z286 7),(R u122 Z3094 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,Z3902,Z980,Z980⟩,Z1549,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z501,Z3333,Z501,Z501⟩,⟨Z1132,Z3978,Z1132,Z1132⟩,(R u1 Z1650 1),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3545,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1333,Z4055,Z1333,Z1333⟩,Z1839,(R u50 Z2662 50)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3783,Z866,Z866⟩,(R (R Z1480 u89 89) u125 125),(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z3920,Z1003,Z1003⟩,Z1572,(R u46 Z2345 46)⟩,⟨⟨Z529,Z3384,Z529,Z529⟩,⟨Z1172,Z3996,Z1172,Z1172⟩,(R u50 (R u42 Z1710 42) 50),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z695 7),Z3585,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4076,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u117 Z1890 117),(R Z2694 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2897,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,Z3830,Z913,Z913⟩,Z1505,(R Z2192 u44 44)⟩,⟨⟨Z391,Z3296,Z391,Z391⟩,⟨(R u6 Z1060 6),Z3940,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1604,Z2396⟩,⟨⟨Z575,Z3439,Z575,Z575⟩,⟨Z1207,Z4016,Z1207,Z1207⟩,Z1773,Z2606⟩,⟨⟨(R u71 Z732 71),Z3620,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1390,Z4098,Z1390,Z1390⟩,(R u70 Z1947 70),(R u50 Z2765 50)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z947,Z3878,Z947,Z947⟩,Z1530,Z2257⟩,⟨⟨Z459,Z3312,Z459,Z459⟩,⟨(R u70 Z1099 70),Z3956,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1625,Z2420⟩,⟨⟨Z612,Z3501,Z612,Z612⟩,⟨Z1277,Z4035,Z1277,Z1277⟩,Z1803,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z772,Z3663,Z772,Z772⟩,⟨Z1411,Z4129,Z1411,Z1411⟩,(R u71 Z1999 71),Z2811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u117 Z2846 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3757,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1451 u61 61),Z4164,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2043⟩,⟨⟨(R u7 Z296 7),(R Z3103 u123 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z984,Z3906,Z984,Z984⟩,Z1555,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z507,Z3341,Z507,Z507⟩,⟨(R u71 Z1146 71),Z3982,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1670 65),Z2471⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3563,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,⟨(R Z1344 u59 59),Z4061,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1848,Z2666⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2883 u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3789,Z882,Z882⟩,Z1485,(R u57 Z2080 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3257,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),Z3924,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1578,Z2382⟩,⟨⟨(R Z550 u44 44),Z3390,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1181,Z4000,Z1181,Z1181⟩,(R (R Z1745 u106 106) u114 114),(R u50 Z2547 50)⟩,⟨⟨(R u7 Z703 7),Z3593,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1378,Z4081,Z1378,Z1378⟩,Z1905,(R Z2699 u114 114)⟩⟩,⟨⟨⟨Z141,Z2902,Z141,Z141⟩,⟨Z924,Z3839,Z924,Z924⟩,Z1510,(R Z2196 u59 59)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3300,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1071 6),Z3944,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1611 u64 64),Z2404⟩,⟨⟨Z579,Z3446,Z579,Z579⟩,⟨(R u57 Z1220 57),Z4020,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1778,(R Z2618 u59 59)⟩,⟨⟨Z746,Z3629,Z746,Z746⟩,⟨Z1394,Z4103,Z1394,Z1394⟩,(R u7 Z1965 7),(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 (R (R Z2998 u106 106) u114 114) 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z953,Z3882,Z953,Z953⟩,Z1535,Z2267⟩,⟨⟨Z474,Z3316,Z474,Z474⟩,⟨Z1105,Z3962,Z1105,Z1105⟩,Z1629,Z2425⟩,⟨⟨Z619,Z3509,Z619,Z619⟩,⟨Z1290,Z4040,Z1290,Z1290⟩,Z1822,(R u50 Z2650 50)⟩,⟨⟨Z781,Z3696,Z781,Z781⟩,⟨Z1415,Z4134,Z1415,Z1415⟩,(R u71 Z2004 71),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2857,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3761,Z845,Z845⟩,Z1456,Z2051⟩,⟨⟨(R u71 Z302 71),(R u122 Z3195 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z3910,Z992,Z992⟩,Z1563,(R u46 (R u42 Z2335 42) 46)⟩,⟨⟨Z516,Z3357,Z516,Z516⟩,⟨(R u71 Z1153 71),Z3986,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1693,(R Z2483 u110 110)⟩,⟨⟨(R u70 Z670 70),Z3569,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1348 u59 59),Z4065,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1852,Z2680⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2887,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z897 u114 114),Z3817,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1490,(R u46 (R u42 Z2124 42) 46)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3261 u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u117 Z1037 117),Z3932,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1583,Z2387⟩,⟨⟨Z554,Z3424,Z554,Z554⟩,⟨Z1189,Z4008,Z1189,Z1189⟩,Z1751,(R u50 Z2560 50)⟩,⟨⟨(R u71 Z717 71),Z3610,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1382,Z4087,Z1382,Z1382⟩,(R u6 Z1921 6),(R u117 Z2742 117)⟩⟩,⟨⟨⟨Z164,Z2907,Z164,Z164⟩,⟨Z929,Z3861,Z929,Z929⟩,Z1516,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u42 Z428 42),Z3304,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u6 Z1077 6),Z3948,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1616,Z2411⟩,⟨⟨Z592,Z3473,Z592,Z592⟩,⟨(R u57 Z1229 57),Z4026,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1786,Z2627⟩,⟨⟨Z758,Z3651,Z758,Z758⟩,⟨Z1403,Z4109,Z1403,Z1403⟩,(R u7 Z1976 7),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,Z3886,Z972,Z972⟩,Z1539,(R Z2272 u106 106)⟩,⟨⟨Z481,Z3320,Z481,Z481⟩,⟨(R u7 Z1118 7),Z3968,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1635,Z2431⟩,⟨⟨(R Z628 u69 69),Z3515,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1294 u58 58),Z4046,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1827,Z2654⟩,⟨⟨Z789,Z3712,Z789,Z789⟩,⟨Z1419,Z4139,Z1419,Z1419⟩,Z2017,(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3776,Z856,Z856⟩,(R (R Z1476 u89 89) u125 125),Z2061⟩,⟨⟨(R u71 Z310 71),Z3211,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z3914,Z999,Z999⟩,Z1567,(R u46 (R u42 Z2340 42) 46)⟩,⟨⟨Z525,Z3376,Z525,Z525⟩,⟨Z1163,Z3990,Z1163,Z1163⟩,(R u50 (R u42 Z1701 42) 50),(R Z2487 u110 110)⟩,⟨⟨Z686,Z3575,Z686,Z686⟩,⟨(R (R Z1370 u89 89) u123 123),Z4071,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u117 Z1881 117),Z2690⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2892,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z3826,Z903,Z903⟩,Z1494,Z2170⟩,⟨⟨(R u1 Z373 1),Z3292,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u117 Z1045 117),Z3936,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1587,Z2392⟩,⟨⟨Z564,Z3433,Z564,Z564⟩,⟨Z1198,Z4012,Z1198,Z1198⟩,Z1763,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u71 Z726 71),Z3615,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1386,Z4092,Z1386,Z1386⟩,(R u70 Z1935 70),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨Z190,Z2911,Z190,Z190⟩,⟨Z937,Z3874,Z937,Z937⟩,Z1520,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u42 Z440 42),Z3308,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u70 Z1091 70),Z3952,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1621,Z2415⟩,⟨⟨(R Z602 u5 5),Z3491,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z4031,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1798,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z766,Z3656,Z766,Z766⟩,⟨Z1407,Z4123,Z1407,Z1407⟩,(R u71 Z1991 71),Z2793⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z3090 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z976,Z3898,Z976,Z976⟩,Z1544,(R u46 Z2280 46)⟩,⟨⟨Z493,Z3324,Z493,Z493⟩,⟨(R u7 Z1126 7),Z3974,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1639,Z2435⟩,⟨⟨(R u6 Z638 6),Z3522,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1322,Z4050,Z1322,Z1322⟩,Z1832,(R u50 Z2658 50)⟩,⟨⟨(R u1 Z798 1),Z3718,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1425,Z4145,Z1425,Z1425⟩,Z2028,Z2837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u117 Z2843 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z809 1),Z3743,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1436,Z4157,Z1436,Z1436⟩,Z2039⟩,⟨⟨(R u7 Z287 7),Z3095,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z3903,Z981,Z981⟩,Z1550,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z503,Z3335,Z503,Z503⟩,⟨(R u71 Z1139 71),Z3979,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u1 Z1655 1),Z2466⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3546,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,⟨Z1334,Z4057,Z1334,Z1334⟩,Z1842,(R u50 Z2663 50)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2880 u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3784,Z872,Z872⟩,Z1481,(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨Z315,(R (R Z3236 u59 59) u64 64),Z315,Z315⟩,⟨Z1004,Z3921,Z1004,Z1004⟩,Z1573,(R u46 (R u42 Z2346 42) 46)⟩,⟨⟨Z530,Z3385,Z530,Z530⟩,⟨Z1174,Z3997,Z1174,Z1174⟩,Z1720,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z697 7),Z3586,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1375,Z4077,Z1375,Z1375⟩,(R u117 Z1892 117),(R Z2695 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2898,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z3833,Z916,Z916⟩,Z1506,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u65 Z396 65),Z3297,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z3941,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1608,Z2398⟩,⟨⟨Z576,Z3441,Z576,Z576⟩,⟨Z1210,Z4017,Z1210,Z1210⟩,Z1774,(R Z2615 u59 59)⟩,⟨⟨Z735,Z3621,Z735,Z735⟩,⟨Z1391,Z4099,Z1391,Z1391⟩,(R u70 Z1950 70),(R u50 Z2766 50)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u122 (R u121 Z2973 121) 122),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z950,Z3879,Z950,Z950⟩,Z1532,Z2258⟩,⟨⟨(R Z469 u106 106),Z3313,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u70 Z1100 70),Z3959,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1626,Z2421⟩,⟨⟨Z613,Z3503,Z613,Z613⟩,⟨Z1280,Z4036,Z1280,Z1280⟩,Z1811,Z2647⟩,⟨⟨Z775,Z3670,Z775,Z775⟩,⟨Z1412,Z4130,Z1412,Z1412⟩,(R u71 Z2000 71),Z2812⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u117 Z2847 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3758,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1452 u61 61),Z4165,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2045⟩,⟨⟨(R u7 Z297 7),Z3158,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z986,Z3907,Z986,Z986⟩,Z1558,(R u46 (R u42 Z2330 42) 46)⟩,⟨⟨Z510,Z3351,Z510,Z510⟩,⟨(R u71 Z1148 71),Z3983,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1673 65),Z2479⟩,⟨⟨(R u70 Z661 70),Z3564,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1345 u59 59),Z4062,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1849,Z2667⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2884 u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z3791,Z892,Z892⟩,Z1486,(R u57 Z2081 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3927,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1579,Z2383⟩,⟨⟨(R Z551 u44 44),Z3403,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1184,Z4003,Z1184,Z1184⟩,Z1746,(R u50 Z2548 50)⟩,⟨⟨(R u7 Z704 7),Z3596,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1379,Z4082,Z1379,Z1379⟩,(R u6 Z1915 6),(R u117 Z2729 117)⟩⟩,⟨⟨⟨Z161,Z2904,Z161,Z161⟩,⟨Z925,Z3840,Z925,Z925⟩,Z1511,Z2201⟩,⟨⟨Z421,Z3301,Z421,Z421⟩,⟨(R u6 Z1073 6),Z3945,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1612 u64 64),Z2406⟩,⟨⟨Z580,Z3469,Z580,Z580⟩,⟨(R u57 Z1223 57),Z4022,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1780,(R Z2619 u59 59)⟩,⟨⟨Z749,Z3642,Z749,Z749⟩,⟨Z1395,Z4104,Z1395,Z1395⟩,(R u7 Z1967 7),(R u50 Z2771 50)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3052,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z956,Z3883,Z956,Z956⟩,Z1536,Z2268⟩,⟨⟨Z477,Z3317,Z477,Z477⟩,⟨Z1110,Z3963,Z1110,Z1110⟩,Z1630,Z2427⟩,⟨⟨Z622,Z3510,Z622,Z622⟩,⟨(R Z1291 u58 58),Z4042,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1823 u44 44),(R u50 Z2651 50)⟩,⟨⟨Z784,Z3707,Z784,Z784⟩,⟨Z1416,Z4136,Z1416,Z1416⟩,Z2005,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3762,Z847,Z847⟩,Z1457,Z2054⟩,⟨⟨(R u71 Z303 71),(R u122 Z3197 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z994,Z3911,Z994,Z994⟩,Z1564,(R u46 (R u42 Z2336 42) 46)⟩,⟨⟨Z519,Z3372,Z519,Z519⟩,⟨(R u71 Z1155 71),Z3987,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u42 Z1695 42),(R Z2484 u110 110)⟩,⟨⟨(R u70 Z673 70),Z3570,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1354,Z4067,Z1354,Z1354⟩,(R (R Z1876 u5 5) u53 53),Z2681⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2888,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3823,Z898,Z898⟩,Z1491,(R u42 Z2126 42)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3262 u123 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u117 Z1039 117),Z3933,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1584,Z2388⟩,⟨⟨Z557,Z3425,Z557,Z557⟩,⟨Z1191,Z4009,Z1191,Z1191⟩,Z1752,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u71 Z720 71),Z3611,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1383,Z4088,Z1383,Z1383⟩,(R u46 (R u6 Z1923 6) 46),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨Z187,Z2908,Z187,Z187⟩,⟨Z931,Z3866,Z931,Z931⟩,Z1517,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u42 Z431 42),Z3305,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨Z1079,Z3949,Z1079,Z1079⟩,Z1617,Z2412⟩,⟨⟨Z596,Z3486,Z596,Z596⟩,⟨(R u57 Z1231 57),Z4028,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1789,Z2630⟩,⟨⟨Z760,Z3652,Z760,Z760⟩,⟨Z1404,Z4110,Z1404,Z1404⟩,(R u7 Z1977 7),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z973,Z3895,Z973,Z973⟩,Z1540,(R Z2273 u106 106)⟩,⟨⟨Z484,Z3321,Z484,Z484⟩,⟨(R u7 Z1120 7),Z3971,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1636,Z2432⟩,⟨⟨(R Z630 u69 69),Z3517,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1295 u58 58),Z4047,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1828,Z2655⟩,⟨⟨Z790,Z3713,Z790,Z790⟩,⟨Z1420,Z4141,Z1420,Z1420⟩,Z2019,(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2865,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z858 50),Z3778,(R u50 Z858 50),(R u50 Z858 50)⟩,(R (R Z1477 u89 89) u125 125),Z2062⟩,⟨⟨(R u71 Z311 71),Z3231,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3915,Z1000,Z1000⟩,Z1569,(R u46 (R u42 Z2341 42) 46)⟩,⟨⟨Z526,Z3378,Z526,Z526⟩,⟨Z1167,Z3991,Z1167,Z1167⟩,(R u42 Z1704 42),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u7 Z688 7),Z3577,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4073,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u117 Z1884 117),Z2691⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2893,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3827,Z905,Z905⟩,Z1496,Z2181⟩,⟨⟨(R u1 Z379 1),Z3293,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1048 117),Z3937,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1589,Z2393⟩,⟨⟨Z569,Z3434,Z569,Z569⟩,⟨Z1200,Z4013,Z1200,Z1200⟩,Z1768,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u71 Z727 71),Z3616,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1387,Z4093,Z1387,Z1387⟩,(R u70 Z1938 70),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2926 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,Z3875,Z939,Z939⟩,Z1522,Z2254⟩,⟨⟨Z448,Z3309,Z448,Z448⟩,⟨(R u70 Z1093 70),Z3953,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1622,Z2416⟩,⟨⟨(R Z604 u5 5),Z3495,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1269,Z4032,Z1269,Z1269⟩,Z1799,(R Z2643 u113 113)⟩,⟨⟨Z768,Z3658,Z768,Z768⟩,⟨Z1408,Z4124,Z1408,Z1408⟩,(R u71 Z1993 71),Z2794⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 Z3091 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z3899,Z977,Z977⟩,Z1545,(R u46 Z2283 46)⟩,⟨⟨Z495,Z3325,Z495,Z495⟩,⟨(R u7 Z1127 7),Z3975,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1640,(R u46 Z2437 46)⟩,⟨⟨(R u6 Z641 6),Z3524,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1325,Z4051,Z1325,Z1325⟩,Z1833,(R u50 Z2659 50)⟩,⟨⟨(R u1 Z800 1),Z3719,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1427,Z4146,Z1427,Z1427⟩,Z2033,Z2838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u117 Z2844 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z811 1),Z3749,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1445,Z4162,Z1445,Z1445⟩,Z2040⟩,⟨⟨(R u7 Z292 7),Z3096,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z982,Z3904,Z982,Z982⟩,Z1552,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z504,Z3337,Z504,Z504⟩,⟨(R u71 Z1142 71),Z3980,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u1 Z1656 1),Z2469⟩,⟨⟨(R u6 Z650 6),Z3547,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1336,Z4059,Z1336,Z1336⟩,Z1846,Z2664⟩⟩,⟨⟨⟨Z35,(R Z2881 u64 64),Z35,Z35⟩,⟨Z873,Z3786,Z873,Z873⟩,Z1482,(R u57 Z2076 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1006,Z3922,Z1006,Z1006⟩,Z1575,(R u46 (R u42 Z2348 42) 46)⟩,⟨⟨Z533,Z3386,Z533,Z533⟩,⟨Z1176,Z3998,Z1176,Z1176⟩,(R (R Z1743 u106 106) u114 114),(R u50 Z2544 50)⟩,⟨⟨(R u7 Z700 7),Z3589,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1376,Z4078,Z1376,Z1376⟩,(R u117 Z1895 117),(R Z2696 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2899,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z3835,Z919,Z919⟩,Z1508,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u65 Z399 65),Z3298,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z3942,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1609 u64 64),Z2399⟩,⟨⟨Z577,Z3443,Z577,Z577⟩,⟨Z1212,Z4018,Z1212,Z1212⟩,Z1775,(R Z2616 u59 59)⟩,⟨⟨Z739,Z3623,Z739,Z739⟩,⟨Z1392,Z4100,Z1392,Z1392⟩,(R Z1952 u110 110),Z2767⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u122 (R u121 Z2976 121) 122),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z951,Z3880,Z951,Z951⟩,Z1533,Z2259⟩,⟨⟨(R Z472 u106 106),Z3314,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u70 Z1102 70),Z3960,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1627,Z2422⟩,⟨⟨Z616,Z3505,Z616,Z616⟩,⟨Z1281,Z4038,Z1281,Z1281⟩,(R Z1820 u44 44),(R u50 Z2648 50)⟩,⟨⟨Z777,Z3689,Z777,Z777⟩,⟨Z1413,Z4131,Z1413,Z1413⟩,(R u71 Z2002 71),Z2813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2849,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3759,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1453 u61 61),Z4166,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2048⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u46 Z3178 46),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z989,Z3908,Z989,Z989⟩,Z1561,(R u46 Z2332 46)⟩,⟨⟨Z512,Z3352,Z512,Z512⟩,⟨(R u71 Z1150 71),Z3984,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1679 65),Z2481⟩,⟨⟨(R u70 Z664 70),Z3566,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1346 u59 59),Z4063,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1850,Z2678⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2885 u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z894 u114 114),Z3792,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1487,(R u57 Z2083 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3928,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1581,Z2385⟩,⟨⟨(R Z552 u44 44),Z3410,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1186,Z4004,Z1186,Z1186⟩,Z1748,(R u50 Z2554 50)⟩,⟨⟨(R u7 Z706 7),Z3598,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1380,Z4084,Z1380,Z1380⟩,(R u6 Z1918 6),(R u117 Z2730 117)⟩⟩,⟨⟨⟨Z162,Z2905,Z162,Z162⟩,⟨Z926,Z3841,Z926,Z926⟩,Z1512,Z2203⟩,⟨⟨Z424,Z3302,Z424,Z424⟩,⟨(R u6 Z1074 6),Z3946,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1613 u64 64),Z2409⟩,⟨⟨Z586,Z3470,Z586,Z586⟩,⟨(R u57 Z1225 57),Z4023,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1783,(R Z2620 u59 59)⟩,⟨⟨Z751,Z3644,Z751,Z751⟩,⟨Z1400,Z4105,Z1400,Z1400⟩,(R u7 Z1968 7),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,Z3884,Z958,Z958⟩,Z1537,Z2269⟩,⟨⟨Z478,Z3318,Z478,Z478⟩,⟨(R u7 Z1113 7),Z3964,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1633,Z2429⟩,⟨⟨Z625,Z3512,Z625,Z625⟩,⟨(R Z1292 u58 58),Z4044,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1824 u44 44),Z2652⟩,⟨⟨Z786,Z3708,Z786,Z786⟩,⟨Z1417,Z4137,Z1417,Z1417⟩,Z2011,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u50 Z849 50),Z3763,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1462,Z2059⟩,⟨⟨(R u71 Z308 71),(R u122 Z3202 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z996,Z3912,Z996,Z996⟩,Z1565,(R u46 Z2337 46)⟩,⟨⟨Z521,Z3373,Z521,Z521⟩,⟨(R u71 Z1156 71),Z3988,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u50 Z1696 50),(R Z2485 u110 110)⟩,⟨⟨(R u70 Z676 70),Z3572,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1356,Z4068,Z1356,Z1356⟩,Z1879,Z2682⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2890,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,Z3824,Z900,Z900⟩,Z1492,(R u46 (R u42 Z2135 42) 46)⟩,⟨⟨Z368,(R (R Z3263 u123 123) u125 125),Z368,Z368⟩,⟨Z1041,Z3934,Z1041,Z1041⟩,Z1585,Z2389⟩,⟨⟨Z559,Z3427,Z559,Z559⟩,⟨Z1194,Z4010,Z1194,Z1194⟩,Z1754,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u71 Z721 71),Z3613,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1384,Z4089,Z1384,Z1384⟩,(R u6 Z1924 6),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨Z188,Z2909,Z188,Z188⟩,⟨Z933,Z3868,Z933,Z933⟩,Z1518,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z433,Z3306,Z433,Z433⟩,⟨(R u70 Z1086 70),Z3950,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1619,Z2413⟩,⟨⟨Z599,Z3488,Z599,Z599⟩,⟨(R u57 Z1232 57),Z4029,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1794,Z2639⟩,⟨⟨Z761,Z3653,Z761,Z761⟩,⟨Z1405,Z4111,Z1405,Z1405⟩,(R u7 Z1978 7),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z974,Z3896,Z974,Z974⟩,Z1541,(R Z2275 u106 106)⟩,⟨⟨Z487,Z3322,Z487,Z487⟩,⟨(R u7 Z1122 7),Z3972,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1637,Z2433⟩,⟨⟨Z633,Z3519,Z633,Z633⟩,⟨(R u122 Z1315 122),Z4048,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1830,Z2656⟩,⟨⟨Z792,Z3715,Z792,Z792⟩,⟨Z1421,Z4143,Z1421,Z1421⟩,Z2023,(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 Z860 50),Z3780,(R u50 Z860 50),(R u50 Z860 50)⟩,(R Z1478 u125 125),(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3916,Z1001,Z1001⟩,Z1570,(R u46 (R u42 Z2342 42) 46)⟩,⟨⟨Z527,Z3380,Z527,Z527⟩,⟨Z1168,Z3992,Z1168,Z1168⟩,(R u50 Z1705 50),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u7 Z691 7),Z3578,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4074,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u117 Z1886 117),Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2895,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z3828,Z907,Z907⟩,Z1499,Z2185⟩,⟨⟨(R u1 Z382 1),Z3294,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),Z3938,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1595,Z2394⟩,⟨⟨Z570,Z3436,Z570,Z570⟩,⟨Z1202,Z4014,Z1202,Z1202⟩,Z1769,Z2594⟩,⟨⟨(R u71 Z729 71),Z3617,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1388,Z4094,Z1388,Z1388⟩,(R u70 Z1941 70),Z2753⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2927 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z942,Z3876,Z942,Z942⟩,Z1523,Z2255⟩,⟨⟨Z450,Z3310,Z450,Z450⟩,⟨(R u70 Z1095 70),Z3954,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1623,Z2418⟩,⟨⟨Z609,Z3498,Z609,Z609⟩,⟨Z1271,Z4033,Z1271,Z1271⟩,Z1800,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z769,Z3660,Z769,Z769⟩,⟨Z1409,Z4126,Z1409,Z1409⟩,(R u71 Z1994 71),(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 Z3092 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z3900,Z978,Z978⟩,Z1546,Z2289⟩,⟨⟨Z496,Z3328,Z496,Z496⟩,⟨(R u7 Z1129 7),Z3976,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1644 1),(R u46 Z2439 46)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3531,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,⟨Z1328,Z4053,Z1328,Z1328⟩,Z1834,(R u50 Z2660 50)⟩,⟨⟨(R u1 Z804 1),Z3721,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1428,Z4154,Z1428,Z1428⟩,Z2034,Z2839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469611 ok2469611)
