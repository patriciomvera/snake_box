import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 69826438324327) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 3408201) (lf 30239321546787) (lf 30239321546787)) (node (lf 103916399665309) (lf 16107913328) (lf 103916399665309) (lf 103916399665309)) (lf 12544200349672429731908)) (node (node (lf 1187977) (lf 811059) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 3457393) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421857) (lf 120960977551514)) (node (node (lf 119307817394327) (lf 141303956119745) (lf 119307817394327) (lf 119307817394327)) (node (lf 62126769446959) (lf 15704580202) (lf 62126769446959) (lf 62126769446959)) (lf 118211393151171) (lf 123710025212065)) (node (node (lf 10805829787) (lf 3424547) (lf 10805829787) (lf 10805829787)) (node (lf 35737953558581) (lf 16644472884) (lf 35737953558581) (lf 35737953558581)) (lf 14027432133) (lf 7047028777))) (node (node (node (lf 303109) (lf 140203773485287) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 3375445) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356244527) (lf 16913350762) (lf 35738356244527) (lf 35738356244527)) (lf 12617969311018801217558)) (node (node (lf 1220629) (lf 141303956185305) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 3408255) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 139103322218709)) (node (node (lf 32437539397651) (lf 3350935) (lf 32437539397651) (lf 32437539397651)) (node (lf 132503030833321) (lf 15033171985) (lf 132503030833321) (lf 132503030833321)) (lf 110514274869385) (lf 9445746396616225063072)) (node (node (lf 53330676293661) (lf 3195179) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288719513) (lf 105565599039546) (lf 106115288719513) (lf 106115288719513)) (lf 7449862223) (lf 1117020816129196200))) (node (node (node (lf 79790579942186610048679940) (lf 62129856913457) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89462576903014139050622984) (lf 3375457) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691405471) (lf 53332287348761)) (node (node (lf 1237015) (lf 69826438225983) (lf 1237015) (lf 1237015)) (node (lf 11879686309) (lf 14362386518) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 140202833862875)) (node (node (lf 2214830107) (lf 3326221) (lf 2214830107) (lf 2214830107)) (node (lf 3959840787) (lf 123155503644696) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443753096) (lf 1603340847951921220)) (node (node (lf 8265006124671624773776) (lf 3408183) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9150449853405299277976) (lf 126456722931776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 53331750395977) (lf 129758144315562))) (node (node (node (lf 1679533) (lf 141303419363537) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 3506535) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588751548574) (lf 136904298930377)) (node (node (lf 118208171548823) (lf 141304359002353) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468967) (lf 12080021511) (lf 7449468967) (lf 7449468967)) (lf 56629748359235) (lf 9371950412022486253726)) (node (node (lf 14832378013) (lf 3424537) (lf 14832378013) (lf 14832378013)) (node (lf 34638441930775) (lf 128654135607336) (lf 34638441930775) (lf 34638441930775)) (lf 1053955576194228418) (lf 131407143297191)) (node (node (lf 29139809902627) (lf 3350935) (lf 29139809902627) (lf 29139809902627)) (node (lf 103366643761306) (lf 14631469140) (lf 103366643761306) (lf 103366643761306)) (lf 8855378520966094717072) (lf 139104396091597)))) (node (node (node (node (lf 1204357) (lf 69826438291535) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 3539273) (lf 56628540153895) (lf 56628540153895)) (node (lf 139101174472885) (lf 128657893703776) (lf 139101174472885) (lf 139101174472885)) (lf 12544200349672429617172)) (node (node (lf 1204243) (lf 2040021) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 3391859) (lf 102815948431523) (lf 102815948431523)) (lf 106115691323553) (lf 53332555767837)) (node (node (lf 101715094446217) (lf 9482770506746634698944) (lf 101715094446217) (lf 101715094446217)) (node (lf 62126769446953) (lf 2031751) (lf 62126769446953) (lf 62126769446953)) (lf 7896134315035445444742) (lf 141302345490593)) (node (node (lf 10671579287) (lf 3195173) (lf 10671579287) (lf 10671579287)) (node (lf 35737953558553) (lf 105565330604086) (lf 35737953558553) (lf 35737953558553)) (lf 15906480325) (lf 132506789404873))) (node (node (node (lf 1351813) (lf 140203773485231) (lf 1351813) (lf 1351813)) (node (lf 127005875298467) (lf 3490133) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738356211743) (lf 139654083887216) (lf 35738356211743) (lf 35738356211743)) (lf 122610110881943)) (node (node (lf 46732801122323) (lf 17249050861) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234859) (lf 3539327) (lf 7315234859) (lf 7315234859)) (lf 5033730115) (lf 9298167940976408625308)) (node (node (lf 102815008792731) (lf 3514795) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855234388183685070992) (lf 2031633) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906183) (lf 811043)) (node (node (lf 87046201075363972919820304) (lf 3457325) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136901614297241) (lf 123157785346106) (lf 136901614297241) (lf 136901614297241)) (lf 16040730831) (lf 13355938164705535475786))) (node (node (node (lf 6198790635083801870468) (lf 13577312605488510992464) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678565896) (lf 3490145) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117047) (lf 48933972287513)) (node (node (lf 47830836387863) (lf 1720444884026638398) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218149) (lf 15436128358) (lf 15906218149) (lf 15906218149)) (lf 5704851525) (lf 123710025162911)) (node (node (lf 4093911069) (lf 3260687) (lf 4093911069) (lf 4093911069)) (node (lf 33538661834773) (lf 16644243480) (lf 33538661834773) (lf 33538661834773)) (lf 1486246156383649867) (lf 1603340847951675428)) (node (node (lf 2885984291) (lf 3522871) (lf 2885984291) (lf 2885984291)) (node (lf 34638576050203) (lf 16913006656) (lf 34638576050203) (lf 34638576050203)) (lf 101553310987325458780586000) (lf 62129722712141))) (node (node (node (lf 9961593105864873607174) (lf 132507057660081) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 3391851) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1581121) (lf 9150593986187843240136)) (node (node (lf 118209782145171) (lf 141304358969569) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819243183) (lf 12482723847) (lf 12819243183) (lf 12819243183)) (lf 47834057990211) (lf 53332690051105)) (node (node (lf 8117414157133615939732) (lf 3162395) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11437233557518980268054) (lf 139649252048936) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315497035) (lf 127558852591782)) (node (node (lf 3020234789) (lf 3522881) (lf 3020234789) (lf 3020234789)) (node (lf 35738222026797) (lf 131955623329876) (lf 35738222026797) (lf 35738222026797)) (lf 5704933443) (lf 1080994218401956012)))) (node (node (node (node (lf 1335431) (lf 140203907735787) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 3293515) (lf 56628540203047) (lf 56628540203047)) (node (lf 139100905971869) (lf 139653010145376) (lf 139100905971869) (lf 139100905971869)) (lf 1761367)) (node (node (lf 1812127763) (lf 1745077) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 3539315) (lf 129204361715875) (lf 129204361715875)) (lf 106115557105825) (lf 139103322218715)) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91882494649641645356941328) (lf 17046757502) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1646665) (lf 141302345474209)) (node (node (lf 14966579351) (lf 3227943) (lf 14966579351) (lf 14966579351)) (node (lf 31339638497305) (lf 14631223350) (lf 31339638497305) (lf 31339638497305)) (lf 5436465227) (lf 128108608430249))) (node (node (node (lf 319495) (lf 9372026984762366017710) (lf 319495) (lf 319495)) (node (lf 8486322024707362447494) (lf 3424599) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705591) (lf 118761685827734)) (node (node (lf 46732801187861) (lf 141304224653501) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009381) (lf 12214255621) (lf 4094009381) (lf 4094009381)) (lf 6644359235) (lf 53332690001951)) (node (node (lf 120409073885339) (lf 3211529) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691421747) (lf 17046683665) (lf 3691421747) (lf 3691421747)) (lf 128106595131529) (lf 7181459523)) (node (node (lf 123705863954585) (lf 3309873) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614280857) (lf 16644522042) (lf 136901614280857) (lf 136901614280857)) (lf 14966972615) (lf 13355929156955920744490))) (node (node (node (lf 630789) (lf 13577312604388730732592) (lf 630789) (lf 630789)) (node (lf 101716705222823) (lf 3424613) (lf 101716705222823) (lf 101716705222823)) (lf 105015911309471) (lf 123709622509721)) (node (node (lf 47832447049751) (lf 141304358756543) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719403) (lf 2031621) (lf 3288719403) (lf 3288719403)) (lf 117111478853827) (lf 140202699612375)) (node (node (lf 6241624093) (lf 3522835) (lf 6241624093) (lf 6241624093)) (node (lf 33538661720085) (lf 100066832859176) (lf 33538661720085) (lf 33538661720085)) (lf 120410282221763) (lf 13208364209916567371814)) (node (node (lf 3422904355) (lf 3391803) (lf 3422904355) (lf 3422904355)) (node (lf 11584825526706189451290) (lf 123158724870216) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 123709085573321) (lf 7584194637))) (node (node (node (lf 1433759) (lf 141303419117745) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 3539307) (lf 1400875) (lf 1400875)) (lf 96716463925156082222497824) (lf 122610379350219)) (node (node (lf 7896026205551489900678) (lf 141304358772929) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040452267) (lf 13422878792) (lf 16040452267) (lf 16040452267)) (lf 98531217785703672605851654) (lf 12986944728738600517712)) (node (node (lf 4228128799) (lf 3391773) (lf 4228128799) (lf 4228128799)) (node (lf 101717107859607) (lf 109963242962996) (lf 101717107859607) (lf 101717107859607)) (lf 6241755205) (lf 7584161895)) (node (node (lf 95119098552483) (lf 3424579) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738221977645) (lf 14631485526) (lf 35738221977645) (lf 35738221977645)) (lf 12470386349580669698066) (lf 62129856929895)))) (node (node (node (node (lf 1597603) (lf 132507192058063) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 3211601) (lf 96218610196643) (lf 96218610196643)) (node (lf 9298010295745849426076) (lf 16913317990) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 52232641372183)) (node (node (lf 10134659219) (lf 17249018041) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 3219847) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7121298999747529801888) (lf 121510733455517)) (node (node (lf 7969822190145161576584) (lf 3260675) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106114751783081) (lf 12215001142) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527523827993837576) (lf 8302034753247350751392)) (node (node (lf 53328528793625) (lf 3424553) (lf 53328528793625) (lf 53328528793625)) (node (lf 101717107974313) (lf 131953610063926) (lf 101717107974313) (lf 101717107974313)) (lf 5302214727) (lf 136904835670185))) (node (node (node (lf 1368199) (lf 9372022478413690945710) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 3195229) (lf 26940786663433) (lf 26940786663433)) (lf 69823216672799) (lf 53332287348821)) (node (node (lf 99516339658901) (lf 16980353213) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686315) (lf 12885991488) (lf 11879686315) (lf 11879686315)) (lf 13624729795) (lf 69825364418591)) (node (node (lf 120409073868947) (lf 3195149) (lf 120409073868947) (lf 120409073868947)) (node (lf 3959873587) (lf 102264782405656) (lf 3959873587) (lf 3959873587)) (lf 7969930299079227113608) (lf 7315726405)) (node (node (lf 123708011454621) (lf 3473717) (lf 123708011454621) (lf 123708011454621)) (node (lf 136901614182553) (lf 116561118134336) (lf 136901614182553) (lf 136901614182553)) (lf 1712209) (lf 131407411765419))) (node (node (node (lf 9887797121271134814212) (lf 132507192107185) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402121) (lf 3359079) (lf 128104447402121) (lf 128104447402121)) (lf 140200551833775) (lf 123709622493385)) (node (node (lf 87421443301523) (lf 140754602934462) (lf 87421443301523) (lf 87421443301523)) (node (lf 3154468903) (lf 17046683653) (lf 3154468903) (lf 3154468903)) (lf 954873085387358340) (lf 140202699579599)) (node (node (lf 12684861595) (lf 3227927) (lf 12684861595) (lf 12684861595)) (node (lf 11363464594523139899412) (lf 116559507521576) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206509461699) (lf 13208364209366475784230)) (node (node (lf 11476967587) (lf 3522875) (lf 11476967587) (lf 11476967587)) (node (lf 105015911211163) (lf 16644636744) (lf 105015911211163) (lf 105015911211163)) (lf 132505178579145) (lf 132507057873101))) (node (node (node (lf 139273) (lf 9445818464107209818288) (lf 139273) (lf 139273)) (node (lf 58827026554915) (lf 3309935) (lf 58827026554915) (lf 58827026554915)) (lf 11806208975238511067168) (lf 122060556427466)) (node (node (lf 84628054252196339615170568) (lf 141304224686273) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8781505959783715651750) (lf 15033171975) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007083520195) (lf 12986944728738332016672)) (node (node (lf 6375596059) (lf 3211553) (lf 6375596059) (lf 6375596059)) (node (lf 101167352037526) (lf 123157382692916) (lf 101167352037526) (lf 101167352037526)) (lf 14027432139) (lf 62129454243881)) (node (node (lf 810740302977712260) (lf 3211591) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 106115557187757) (lf 16644751446) (lf 106115557187757) (lf 106115557187757)) (lf 51132995624981) (lf 62129856897103))))) (node (node (node (node (node (lf 548883) (lf 61030076833839) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 3424585) (lf 56627600613411) (lf 56627600613411)) (node (lf 139100906021045) (lf 2031834) (lf 139100906021045) (lf 139100906021045)) (lf 12544200349672429731860)) (node (node (lf 1319057) (lf 679987) (lf 1319057) (lf 1319057)) (node (lf 10994736881380318609451) (lf 3482023) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691389105) (lf 122060489179290)) (node (node (lf 101715094462601) (lf 141303419248833) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737416605737) (lf 16107044871) (lf 35737416605737) (lf 35737416605737)) (lf 127007486173379) (lf 123710025179345)) (node (node (lf 10805829783) (lf 3457315) (lf 10805829783) (lf 10805829783)) (node (lf 31339772813353) (lf 16912908340) (lf 31339772813353) (lf 31339772813353)) (lf 14832771277) (lf 62129453998121))) (node (node (node (lf 565253) (lf 131407411994831) (lf 565253) (lf 565253)) (node (lf 127005875314855) (lf 3391829) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244511) (lf 139653681234026) (lf 35738356244511) (lf 35738356244511)) (lf 12617996333166656798742)) (node (node (lf 29138736029715) (lf 141303956185273) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 3441023) (lf 3288703019) (lf 3288703019)) (lf 9445602263833815416992) (lf 139103322218701)) (node (node (lf 1270031589472165906) (lf 3416479) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 132504104607917) (lf 15033573472) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013063) (lf 843875)) (node (node (lf 53330676293657) (lf 3244331) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184567) (lf 109963645616186) (lf 136902151184567) (lf 136902151184567)) (lf 14027448523) (lf 1117024664621220008))) (node (node (node (lf 79791760533807327459983364) (lf 62129856716849) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582308) (lf 3408225) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117051) (lf 48934106505241)) (node (node (lf 30238247673875) (lf 210015244632158) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685025453) (lf 1785989) (lf 12685025453) (lf 12685025453)) (lf 5167947843) (lf 123710025195679)) (node (node (lf 1946378261) (lf 3162383) (lf 1946378261) (lf 1946378261)) (node (lf 1482805) (lf 126454038577176) (lf 1482805) (lf 1482805)) (lf 1663051) (lf 1603340847951921188)) (node (node (lf 8265006124671624741008) (lf 3424567) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1531963) (lf 128655746220096) (lf 1531963) (lf 1531963)) (lf 62127843418185) (lf 130857655943338))) (node (node (node (lf 918828892453732484) (lf 141303419363505) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289417) (lf 3539303) (lf 128104984289417) (lf 128104984289417)) (lf 9371810785588751483038) (lf 123709622395033)) (node (node (lf 118209782161559) (lf 141304359002337) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449600047) (lf 12080701492) (lf 7449600047) (lf 7449600047)) (lf 47834058006599) (lf 1843297)) (node (node (lf 12684861589) (lf 3473689) (lf 12684861589) (lf 12684861589)) (node (lf 31339772698647) (lf 131952670539816) (lf 31339772698647) (lf 31339772698647)) (lf 1679437) (lf 130857454854342)) (node (node (lf 2751766563) (lf 3375425) (lf 2751766563) (lf 2751766563)) (node (lf 104466155389082) (lf 123159530176596) (lf 104466155389082) (lf 104466155389082)) (lf 8855446076609906966672) (lf 139104396091565)))) (node (node (node (node (lf 1335429) (lf 69826438291503) (lf 1335429) (lf 1335429)) (node (lf 30239724199971) (lf 3162443) (lf 30239724199971) (lf 30239724199971)) (node (lf 139101174472877) (lf 131956428636256) (lf 139101174472877) (lf 139101174472877)) (lf 14564368581)) (node (node (lf 1543675923) (lf 2039989) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 3424627) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744817) (lf 1567305453124812828)) (node (node (lf 119309428007061) (lf 9482770504547611443392) (lf 119309428007061) (lf 119309428007061)) (node (lf 91880723694654925561987088) (lf 2064391) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8486430125394151096454) (lf 123709890961569)) (node (node (lf 12819095707) (lf 3227941) (lf 12819095707) (lf 12819095707)) (node (lf 31339772715033) (lf 109963377180726) (lf 31339772715033) (lf 31339772715033)) (lf 15906611405) (lf 132506789404841))) (node (node (node (lf 1613957) (lf 140203773452495) (lf 1613957) (lf 1613957)) (node (lf 127005875364007) (lf 3539285) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823350956087) (lf 2064632) (lf 69823350956087) (lf 69823350956087)) (lf 122609976533143)) (node (node (lf 29139004497941) (lf 17249050845) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 10201636888) (lf 3288703013) (lf 3288703013)) (lf 6644342851) (lf 1826911)) (node (node (lf 120407194837147) (lf 3547567) (lf 120407194837147) (lf 120407194837147)) (node (lf 8855301943827497320592) (lf 2031761) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119310502125705) (lf 7181492323)) (node (node (lf 88521357631641) (lf 3178801) (lf 88521357631641) (lf 88521357631641)) (node (lf 136902151184565) (lf 126456320278586) (lf 136902151184565) (lf 136902151184565)) (lf 13893198023) (lf 13355938164705535475754))) (node (node (node (lf 7379382255801213173892) (lf 13577312605488510992432) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 3514795) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117039) (lf 53332287234073)) (node (node (lf 47832447000599) (lf 1720444884026638398) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906349229) (lf 15704563818) (lf 15906349229) (lf 15906349229)) (lf 5704884293) (lf 140202833862863)) (node (node (lf 6241394717) (lf 3293455) (lf 6241394717) (lf 6241394717)) (node (lf 29140480991253) (lf 16912678936) (lf 29140480991253) (lf 29140480991253)) (lf 1486246156383641666) (lf 1892455)) (node (node (lf 2886000675) (lf 3211577) (lf 2886000675) (lf 2886000675)) (node (lf 94902964506261946789871642) (lf 139650862661696) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 101553901283135817486237712) (lf 62129722712109))) (node (node (node (lf 1302663) (lf 141303419314385) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 3441003) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356260913) (lf 8265118743802991411352)) (node (node (lf 118209782210711) (lf 141304358969537) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040468655) (lf 12483354682) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 53332690018337)) (node (node (lf 1302559) (lf 3195163) (lf 1302559) (lf 1302559)) (node (lf 11437260579116744491030) (lf 100067638165556) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436448837) (lf 1071984270166769830)) (node (node (lf 3557105701) (lf 3547567) (lf 3557105701) (lf 3557105701)) (node (lf 35738222026781) (lf 16644735060) (lf 35738222026781) (lf 35738222026781)) (lf 5704933395) (lf 1135037413930401964)))) (node (node (node (node (lf 1597575) (lf 132507192090831) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 3342667) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7084401006900703232156) (lf 128658296356966) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 52232775721031)) (node (node (lf 3422740499) (lf 138555109834932) (lf 3422740499) (lf 3422740499)) (node (lf 129205167055019) (lf 3252619) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728433) (lf 123709890977949)) (node (node (lf 7969714099905612644488) (lf 3195139) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97318524526761) (lf 10201735192) (lf 97318524526761) (lf 97318524526761)) (lf 44535120437257) (lf 123709622460577)) (node (node (lf 14966841503) (lf 3309863) (lf 14966841503) (lf 14966841503)) (node (lf 35737953443865) (lf 123157516910646) (lf 35737953443865) (lf 35737953443865)) (lf 5436465223) (lf 136905372803273))) (node (node (node (lf 581639) (lf 8855513644349823500462) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 3473751) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705583) (lf 999917878962077846)) (node (node (lf 83417800140907063963435012) (lf 141304224522429) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315234853) (lf 12214902838) (lf 7315234853) (lf 7315234853)) (lf 97322144410151951708749891) (lf 69825498701903)) (node (node (lf 102815008776339) (lf 3227913) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959857203) (lf 92369177608216) (lf 3959857203) (lf 3959857203)) (lf 128107668971721) (lf 7047241797)) (node (node (lf 123708011454623) (lf 3375413) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288604825) (lf 16912957498) (lf 106115288604825) (lf 106115288604825)) (lf 16040714439) (lf 13355938164155175485482))) (node (node (node (lf 368669) (lf 132507192107241) (lf 368669) (lf 368669)) (node (lf 97318121824393) (lf 3457381) (lf 97318121824393) (lf 97318121824393)) (lf 140200551866551) (lf 136903762043081)) (node (node (lf 84022336846697872777953286) (lf 140203773386943) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3288719399) (lf 2031749) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 122610245099679)) (node (node (lf 85837127663781805736280084) (lf 3178773) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11363464596172608782372) (lf 102265856147496) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206375243971) (lf 108202919607636519910162470)) (node (node (lf 6644129827) (lf 3440955) (lf 6644129827) (lf 6644129827)) (node (lf 11584834533905444192282) (lf 126457259802696) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 132505178595529) (lf 7584194605))) (node (node (node (lf 1695903) (lf 9445818464107210014928) (lf 1695903) (lf 1695903)) (node (lf 58827026571307) (lf 3178861) (lf 58827026571307) (lf 58827026571307)) (lf 11806208975238779568176) (lf 122610379350171)) (node (node (lf 7896026205551422750854) (lf 141304224751857) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226791) (lf 14227767303) (lf 12819226791) (lf 12819226791)) (lf 98531217821735768159698950) (lf 106389051217826615441096736)) (node (node (lf 6375612447) (lf 3440925) (lf 6375612447) (lf 6375612447)) (node (lf 105015642742935) (lf 116560312827956) (lf 105015642742935) (lf 105015642742935)) (lf 7315497029) (lf 7047274569)) (node (node (lf 99517413531813) (lf 3490115) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221977629) (lf 123159664394326) (lf 35738221977629) (lf 35738221977629)) (lf 1744981) (lf 69826572574827)))) (node (node (node (node (lf 873787397950718084) (lf 132507192058031) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100616656707747) (lf 3244369) (lf 100616656707747) (lf 100616656707747)) (node (lf 9298023808193998979228) (lf 139653412798566) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 12617996333166656897094)) (node (node (lf 10403094675) (lf 16712016089) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 3416479) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545776) (lf 139103053766861)) (node (node (lf 7969822190145161560200) (lf 3285391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132503030849705) (lf 12482723857) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527527676485877768) (lf 9445746397716005191840)) (node (node (lf 53330676293663) (lf 3457321) (lf 53330676293663) (lf 53330676293663)) (node (lf 101717107974297) (lf 16644489270) (lf 101717107974297) (lf 101717107974297)) (lf 6375989323) (lf 1117024664621465800))) (node (node (node (lf 1630343) (lf 1974385) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 3277149) (lf 26940786647049) (lf 26940786647049)) (lf 96111964126363120197550110) (lf 48934106603593)) (node (node (lf 117108525703317) (lf 139104127525053) (lf 117108525703317) (lf 117108525703317)) (node (lf 11611234469) (lf 13422862408) (lf 11611234469) (lf 11611234469)) (lf 111063963566275) (lf 12913153249393488019486)) (node (node (lf 837756402579759250) (lf 3244301) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3691405347) (lf 109961363914776) (lf 3691405347) (lf 3691405347)) (lf 8560226109437932765320) (lf 7315726373)) (node (node (lf 123708011454617) (lf 3506485) (lf 123708011454617) (lf 123708011454617)) (node (lf 7084382990303170461848) (lf 117660629778496) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 53331750412361) (lf 130857723322570))) (node (node (node (lf 1417361) (lf 141303419363561) (lf 1417361) (lf 1417361)) (node (lf 101716705222821) (lf 3408231) (lf 101716705222821) (lf 101716705222821)) (lf 140200551833759) (lf 136904298930389)) (node (node (lf 100615582834835) (lf 1153061708313116862) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243499) (lf 17046741118) (lf 4228243499) (lf 4228243499)) (lf 954875284410613892) (lf 140202699579551)) (node (node (lf 14832345243) (lf 3277079) (lf 14832345243) (lf 14832345243)) (node (lf 11363464596172608667668) (lf 117659019165736) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314800843) (lf 131407277777095)) (node (node (lf 11476983971) (lf 3178813) (lf 11476983971) (lf 11476983971)) (node (lf 104466222637226) (lf 16913072200) (lf 104466222637226) (lf 104466222637226)) (lf 132506252353741) (lf 132507057873069))) (node (node (node (lf 270353) (lf 9445818464106941382832) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 3375473) (lf 58827831894059) (lf 58827831894059)) (lf 11806208974138999439392) (lf 999920078253801626)) (node (node (lf 84628054252200188107194376) (lf 141304224555201) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1450033) (lf 15033491552) (lf 1450033) (lf 1450033)) (lf 118211393167559) (lf 12986944727638820388896)) (node (node (lf 4228112407) (lf 3244321) (lf 4228112407) (lf 4228112407)) (node (lf 855785096552431766) (lf 126455917625396) (lf 855785096552431766) (lf 855785096552431766)) (lf 13758980293) (lf 57731273269289)) (node (node (lf 810742502000967812) (lf 3227975) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115557187741) (lf 16913186902) (lf 106115557187741) (lf 106115557187741)) (lf 46734814781461) (lf 62129856897071))))) (node (node (node (node (node (lf 548899) (lf 69826438324303) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 3457353) (lf 30239724216359) (lf 30239724216359)) (node (lf 139100906021037) (lf 2064602) (lf 139100906021037) (lf 139100906021037)) (lf 12544182333624451366932)) (node (node (lf 1450129) (lf 203416228479026) (lf 1450129) (lf 1450129)) (node (lf 102816082665643) (lf 3506545) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389089) (lf 1810525)) (node (node (lf 119307280507017) (lf 9482770506747171700960) (lf 119307280507017) (lf 119307280507017)) (node (lf 62125695672361) (lf 16107233392) (lf 62125695672361) (lf 62125695672361)) (lf 127008023044291) (lf 141302345490641)) (node (node (lf 12819112095) (lf 3522851) (lf 12819112095) (lf 12819112095)) (node (lf 31339772813337) (lf 139650057355316) (lf 31339772813337) (lf 31339772813337)) (lf 15906513101) (lf 13282160193960348811304))) (node (node (node (lf 1122437) (lf 131407411994799) (lf 1122437) (lf 1122437)) (node (lf 100617059360931) (lf 3424597) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823350956091) (lf 16644964464) (lf 69823350956091) (lf 69823350956091)) (lf 12617996332616565440534)) (node (node (lf 46730922074131) (lf 141303956054201) (lf 46730922074131) (lf 46730922074131)) (node (lf 3020251173) (lf 3473791) (lf 3020251173) (lf 3020251173)) (lf 1597507) (lf 139103322218653)) (node (node (lf 1270046982769180699) (lf 3449251) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 132504104607913) (lf 15435874321) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035271) (lf 876643)) (node (node (lf 87045020344130017658339344) (lf 3260715) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 101717107875993) (lf 116560715481146) (lf 101717107875993) (lf 101717107875993)) (lf 14027448519) (lf 1925227))) (node (node (node (lf 79791760605864921497911300) (lf 62129722499121) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347790445215167578120) (lf 3440993) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691372719) (lf 53332287332425)) (node (node (lf 47830433718291) (lf 210015244632126) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906250925) (lf 15033475168) (lf 15906250925) (lf 15906250925)) (lf 5704818755) (lf 123710025162959)) (node (node (lf 4093878299) (lf 3211535) (lf 4093878299) (lf 4093878299)) (node (lf 31339638579237) (lf 128653061865496) (lf 31339638579237) (lf 31339638579237)) (lf 58829174300739) (lf 1603338648525766692)) (node (node (lf 1335331) (lf 3473719) (lf 1335331) (lf 1335331)) (node (lf 34638710399019) (lf 131954281152576) (lf 34638710399019) (lf 34638710399019)) (lf 62128917192781) (lf 1941613))) (node (node (node (lf 647199) (lf 141303419347177) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 3342697) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588483047582) (lf 136904298930329)) (node (node (lf 100615985488019) (lf 141304359002305) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702699) (lf 12214255623) (lf 11879702699) (lf 11879702699)) (lf 56630151028807) (lf 53332690051161)) (node (node (lf 14832345237) (lf 3490073) (lf 14832345237) (lf 14832345237)) (node (lf 11437260579666835947558) (lf 16644374568) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5167996997) (lf 130857454854310)) (node (node (lf 3557072931) (lf 3408193) (lf 3557072931) (lf 3557072931)) (node (lf 1548349) (lf 126458065109076) (lf 1548349) (lf 1548349)) (lf 8855446076609906933904) (lf 1135039063399416012)))) (node (node (node (node (lf 1597573) (lf 110620845065368920025317422) (lf 1597573) (lf 1597573)) (node (lf 56628003266595) (lf 3195211) (lf 56628003266595) (lf 56628003266595)) (node (lf 139101174472861) (lf 16644833376) (lf 139101174472861) (lf 139101174472861)) (lf 14832804037)) (node (node (lf 1812111379) (lf 2072789) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 3473779) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744801) (lf 123709890978005)) (node (node (lf 101715631349897) (lf 9482761497348356702400) (lf 101715631349897) (lf 101715631349897)) (node (lf 91882494582086001678942224) (lf 2064519) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8486466157489772093574) (lf 141302345474257)) (node (node (lf 14966579355) (lf 3162407) (lf 14966579355) (lf 14966579355)) (node (lf 35737953542185) (lf 116560447045686) (lf 35737953542185) (lf 35737953542185)) (lf 8707854109071898132676) (lf 136904835915977))) (node (node (node (lf 73735) (lf 140203773452463) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 3359063) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956079) (lf 17047683198) (lf 69823350956079) (lf 69823350956079)) (lf 122060287959238)) (node (node (lf 46731190542357) (lf 17249050813) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094042157) (lf 11275378728) (lf 4094042157) (lf 4094042157)) (lf 5033746499) (lf 53332690001999)) (node (node (lf 102814874558611) (lf 3383707) (lf 102814874558611) (lf 102814874558611)) (node (lf 8855301943827497287824) (lf 2064401) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035269) (lf 6913024067)) (node (node (lf 123705863954589) (lf 3211569) (lf 123705863954589) (lf 123705863954589)) (node (lf 101716973658265) (lf 128655343566906) (lf 101716973658265) (lf 101716973658265)) (lf 14966972619) (lf 109411845445267746617638954))) (node (node (node (lf 7379454313395251101828) (lf 13577312605488510795824) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 3375461) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117023) (lf 123709622509769)) (node (node (lf 47830836371475) (lf 141304358887647) (lf 47830836371475) (lf 47830836371475)) (node (lf 8707709976289488486564) (lf 16107044869) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926090784102505085681668) (lf 140202833862815)) (node (node (lf 4093878293) (lf 3326223) (lf 4093878293) (lf 4093878293)) (node (lf 33538930286613) (lf 139648178307096) (lf 33538930286613) (lf 33538930286613)) (lf 120410416455883) (lf 61029942616135)) (node (node (lf 3422871587) (lf 3309881) (lf 3422871587) (lf 3422871587)) (node (lf 11584834534455804051498) (lf 116561655005256) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 114912858317001) (lf 7315742797))) (node (node (node (lf 1433735) (lf 141303419314353) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 3457387) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356228145) (lf 9150562459341049888920)) (node (node (lf 6715326495144419672198) (lf 141304358904033) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11745452199) (lf 12886007872) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 53332689952801)) (node (node (lf 2214846491) (lf 3244315) (lf 2214846491) (lf 2214846491)) (node (lf 105015777091751) (lf 102266661453876) (lf 105015777091751) (lf 105015777091751)) (lf 6241787981) (lf 130857387475110)) (node (node (lf 3557138469) (lf 3359043) (lf 3557138469) (lf 3557138469)) (node (lf 33539064504365) (lf 16913170516) (lf 33539064504365) (lf 33539064504365)) (lf 5839151171) (lf 1135039063399170220)))) (node (node (node (node (lf 1335443) (lf 132507192090799) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 3490125) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9298023808194401697964) (lf 131956831289446) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 52232775720983)) (node (node (lf 5570256915) (lf 17249018089) (lf 5570256915) (lf 5570256915)) (node (lf 129205167022243) (lf 3449251) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728417) (lf 121510733455565)) (node (node (lf 7969822190145161576596) (lf 3219847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751783085) (lf 12080021521) (lf 106114751783085) (lf 106114751783085)) (lf 57729796874249) (lf 141302345441441)) (node (node (lf 8191210140627843104918) (lf 3375401) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11511056563710617518104) (lf 126456051843126) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 6376005711) (lf 136905372803241))) (node (node (node (lf 1122439) (lf 9372026984762365821102) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 3490135) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 122060220711062)) (node (node (lf 83418980732527781374738436) (lf 16980484317) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315365933) (lf 12482723845) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 69825498701855)) (node (node (lf 120407194820755) (lf 3293449) (lf 120407194820755) (lf 120407194820755)) (node (lf 3557187619) (lf 98966247473176) (lf 3557187619) (lf 3557187619)) (lf 128107132035209) (lf 7315677253)) (node (node (lf 106113677893785) (lf 3391797) (lf 106113677893785) (lf 106113677893785)) (node (lf 136902151184553) (lf 139650460008506) (lf 136902151184553) (lf 136902151184553)) (lf 16040845519) (lf 131407546245323))) (node (node (node (lf 630813) (lf 141303419363565) (lf 630813) (lf 630813)) (node (lf 128104984289447) (lf 3506533) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866543) (lf 119311441666201)) (node (node (lf 84023517438318590189256710) (lf 140754603065566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228259887) (lf 2064389) (lf 4228259887) (lf 4228259887)) (lf 117111747322053) (lf 140202699612367)) (node (node (lf 10805813403) (lf 3277077) (lf 10805813403) (lf 10805813403)) (node (lf 11363464596172608782356) (lf 105564391079976) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314784459) (lf 13208337187768711561254)) (node (node (lf 87650737709102135901454371) (lf 3473723) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105016045559963) (lf 128656283091016) (lf 105016045559963) (lf 105016045559963)) (lf 132506252353743) (lf 13429734148749316948012))) (node (node (node (lf 1695919) (lf 9445818464107210014896) (lf 1695919) (lf 1695919)) (node (lf 32438613270563) (lf 3342701) (lf 32438613270563) (lf 32438613270563)) (lf 11806208975238779568160) (lf 121510733373595)) (node (node (lf 1253401) (lf 141304224751809) (lf 1253401) (lf 1253401)) (node (lf 16040452263) (lf 14228185172) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 12986944728738600517664)) (node (node (lf 2080595991) (lf 3522845) (lf 2080595991) (lf 2080595991)) (node (lf 104465954168998) (lf 117659824472116) (lf 104465954168998) (lf 104465954168998)) (lf 7315628109) (lf 7047274537)) (node (node (lf 6641602578041397330052) (lf 3178821) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11658630518499585654812) (lf 128657222615126) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 48933972369477) (lf 62129856929839)))) (node (node (node (node (lf 73733) (lf 140203907735759) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 3342673) (lf 127004935774371) (lf 127004935774371)) (node (lf 1564735) (lf 131957099724906) (lf 1564735) (lf 1564735)) (lf 103366625961301253300994070)) (node (node (lf 10403111059) (lf 16712016057) (lf 10403111059) (lf 10403111059)) (node (lf 1053944578930204834) (lf 3359103) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595545760) (lf 139103053766813)) (node (node (lf 1269787) (lf 3293443) (lf 1269787) (lf 1269787)) (node (lf 132504104607919) (lf 13422362641) (lf 132504104607919) (lf 132504104607919)) (lf 99135754527527676485861384) (lf 9445746397716005126304)) (node (node (lf 35736342732825) (lf 3522857) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614297269) (lf 16912924726) (lf 136901614297269) (lf 136901614297269)) (lf 6375989319) (lf 1117024664621465768))) (node (node (node (lf 1122313) (lf 62129856946281) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 3277151) (lf 31338833158153) (lf 31338833158153)) (lf 106115691405495) (lf 48934106603545)) (node (node (lf 7822230220957683957892) (lf 1153060608667254972) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992683) (lf 14227767301) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 123710025195735)) (node (node (lf 981871590655615122) (lf 3260685) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3691405331) (lf 116558433779736) (lf 3691405331) (lf 3691405331)) (lf 8560262138234951729288) (lf 7046996005)) (node (node (lf 7084274890716363292816) (lf 3522869) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9150449853405433594024) (lf 14631305280) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 62127843434569) (lf 130857723322538))) (node (node (node (lf 1417373) (lf 132507192074449) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 3424615) (lf 128105521160357) (lf 128105521160357)) (lf 7084410014100092207262) (lf 123709622493337)) (node (node (lf 118207768879251) (lf 140203706269886) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468971) (lf 10201653272) (lf 7449468971) (lf 7449468971)) (lf 954875284611965060) (lf 8265145767599913156766)) (node (node (lf 10805813397) (lf 3375385) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163456660) (lf 123156577386536) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314768067) (lf 131407277777063)) (node (node (lf 93469629776035) (lf 3277117) (lf 93469629776035) (lf 93469629776035)) (node (lf 104466222637210) (lf 139651399532616) (lf 104466222637210) (lf 104466222637210)) (lf 132506252353737) (lf 139104127639757))) (node (node (node (lf 401425) (lf 9445818463007429755056) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 3408241) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421881) (lf 122060556427418)) (node (node (lf 88520954929301) (lf 141303956250849) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416622121) (lf 15435874311) (lf 35737416622121) (lf 35737416622121)) (lf 127007486189767) (lf 123710025212113)) (node (node (lf 6375596055) (lf 3277089) (lf 6375596055) (lf 6375596055)) (node (lf 104465886920854) (lf 128654940913716) (lf 104465886920854) (lf 104465886920854)) (lf 14832738507) (lf 7584161865)) (node (node (lf 810742502202318980) (lf 3342663) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 139101174472891) (lf 139652339056726) (lf 139101174472891) (lf 139101174472891)) (lf 48933972254741) (lf 69826572574799))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 69826438324271) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 3490121) (lf 56628003282983) (lf 56628003282983)) (node (lf 139100906021021) (lf 126458870415456) (lf 139100906021021) (lf 139100906021021)) (lf 12544200348022960848916)) (node (node (lf 1712273) (lf 2072825) (lf 1712273) (lf 1712273)) (node (lf 129204361732267) (lf 3359091) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744825) (lf 53332555767885)) (node (node (lf 119309428007063) (lf 9482770506747171569856) (lf 119309428007063) (lf 119309428007063)) (node (lf 62126769446957) (lf 2031623) (lf 62126769446957) (lf 62126769446957)) (lf 127008023109831) (lf 123710025113761)) (node (node (lf 14966595743) (lf 3178789) (lf 14966595743) (lf 14966595743)) (node (lf 35737953558569) (lf 102266795671606) (lf 35737953558569) (lf 35737953558569)) (lf 14832738501) (lf 136905372803303))) (node (node (node (lf 1220741) (lf 140203773485263) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 3473749) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738356211759) (lf 16913399920) (lf 35738356211759) (lf 35738356211759)) (lf 122610110881991)) (node (node (lf 46731190509587) (lf 1153058409375531192) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009387) (lf 3506559) (lf 4094009387) (lf 4094009387)) (lf 4765294659) (lf 9298154428528259072156)) (node (node (lf 1270046982769172498) (lf 3482023) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 7084346957107568115856) (lf 16107044881) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 114912455614601) (lf 811075)) (node (node (lf 87046200935750735069642768) (lf 3309867) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136901614297257) (lf 117660227125306) (lf 136901614297257) (lf 136901614297257)) (lf 14966989007) (lf 61030211084331))) (node (node (node (lf 110512261243017) (lf 62129454063665) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826474012186542088) (lf 3473761) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691372703) (lf 53332287332377)) (node (node (lf 30238650343447) (lf 210015244501054) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992677) (lf 15435874309) (lf 12684992677) (lf 12684992677)) (lf 46734412161093) (lf 140202833862871)) (node (node (lf 2214830101) (lf 3244303) (lf 2214830101) (lf 2214830101)) (node (lf 31339638579221) (lf 131951596797976) (lf 31339638579221) (lf 31339638579221)) (lf 1486230763086635074) (lf 1603340847549022244)) (node (node (lf 2617548835) (lf 3506487) (lf 2617548835) (lf 2617548835)) (node (lf 34638576115755) (lf 16644571200) (lf 34638576115755) (lf 34638576115755)) (lf 62128917192777) (lf 7584194667))) (node (node (node (lf 647215) (lf 132507057856689) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 3359083) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371806279240076607646) (lf 136903761928345)) (node (node (lf 118208171532435) (lf 141304358969585) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702695) (lf 12214919222) (lf 11879702695) (lf 11879702695)) (lf 56630687899719) (lf 53332690051153)) (node (node (lf 14832607389) (lf 3522841) (lf 14832607389) (lf 14832607389)) (node (lf 11437260579666835947542) (lf 16912810024) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241755211) (lf 1071984270166769830)) (node (node (lf 29140078370853) (lf 3440961) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738222026805) (lf 128657088397396) (lf 35738222026805) (lf 35738222026805)) (lf 5839167571) (lf 1135039063399415980)))) (node (node (node (node (lf 1204359) (lf 132507192090855) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 3244363) (lf 56628540137507) (lf 56628540137507)) (node (lf 139100905971885) (lf 16913268832) (lf 139100905971885) (lf 139100905971885)) (lf 14295802005)) (node (node (lf 5570207763) (lf 2072757) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 3506547) (lf 102816082649251) (lf 102816082649251)) (lf 106115557171361) (lf 123709890977997)) (node (node (lf 119309428072601) (lf 3162371) (lf 119309428072601) (lf 119309428072601)) (node (lf 91882494649641645491191824) (lf 17046683655) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8486466157489704943750) (lf 123709890896033)) (node (node (lf 12819095703) (lf 3211559) (lf 12819095703) (lf 12819095703)) (node (lf 35737953542169) (lf 117659958689846) (lf 35737953542169) (lf 35737953542169)) (lf 1695823) (lf 136904835915945))) (node (node (node (lf 188423) (lf 9372026984762366017742) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 3408215) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823350956063) (lf 17047715966) (lf 69823350956063) (lf 69823350956063)) (lf 122060287959190)) (node (node (lf 46732801155093) (lf 141304224653533) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315267629) (lf 12080685108) (lf 7315267629) (lf 7315267629)) (lf 5570617411) (lf 69825498701911)) (node (node (lf 120407060603027) (lf 3178761) (lf 120407060603027) (lf 120407060603027)) (node (lf 8855301943827363070096) (lf 2064529) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107668906181) (lf 6913024035)) (node (node (lf 106113677910169) (lf 3244337) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614280873) (lf 131953878499386) (lf 136901614280873) (lf 136901614280873)) (lf 16040714443) (lf 13355938164705535279146))) (node (node (node (lf 368645) (lf 13577312605488242360368) (lf 368645) (lf 368645)) (node (lf 128104447402149) (lf 3391845) (lf 128104447402149) (lf 128104447402149)) (lf 105015911309487) (lf 136904298930391)) (node (node (lf 47832446984211) (lf 141304358887615) (lf 47832446984211) (lf 47832446984211)) (node (lf 1433647) (lf 16107217008) (lf 1433647) (lf 1433647)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 6241361941) (lf 3391763) (lf 6241361941) (lf 6241361941)) (node (lf 31339638464533) (lf 98967321215016) (lf 31339638464533) (lf 31339638464533)) (lf 129206509478091) (lf 13208364209916567371846)) (node (node (lf 6644097059) (lf 3359035) (lf 6644097059) (lf 6644097059)) (node (lf 11584834534455804051482) (lf 117661166649416) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 123709085573325) (lf 7315742765))) (node (node (node (lf 1695879) (lf 132506789224625) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 3506539) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356162593) (lf 9150593986187708924056)) (node (node (lf 7895918115861830975622) (lf 141304358904001) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226795) (lf 13422362631) (lf 12819226795) (lf 12819226795)) (lf 98530627489893313900199942) (lf 53332555735073)) (node (node (lf 2214846487) (lf 3277083) (lf 2214846487) (lf 2214846487)) (node (lf 105015777091735) (lf 105565196386356) (lf 105015777091735) (lf 105015777091735)) (lf 7315529805) (lf 1908841)) (node (node (lf 88253503491431971867082756) (lf 3391811) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064504349) (lf 139652204838996) (lf 33539064504349) (lf 33539064504349)) (lf 5839151123) (lf 1957999)))) (node (node (node (node (lf 1597587) (lf 140203907735783) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 3178833) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9298023808194401697948) (lf 16644882534) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 52232641470535)) (node (node (lf 82814444134824463330082835) (lf 17249018073) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 837765199746654370) (lf 3187075) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197630113) (lf 139103053766869)) (node (node (lf 7969822186296669536392) (lf 3227907) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030849709) (lf 12080783412) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527527676485877828) (lf 9445746397716005191888)) (node (node (lf 1318945) (lf 3408169) (lf 1318945) (lf 1318945)) (node (lf 106115288719541) (lf 128655075131446) (lf 106115288719541) (lf 106115288719541)) (lf 7449747535) (lf 132506789159081))) (node (node (node (lf 1237127) (lf 9372026984762097385646) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 3539287) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672815) (lf 1777753)) (node (node (lf 86321931657363) (lf 16980484285) (lf 86321931657363) (lf 86321931657363)) (node (lf 90673421238059478307651620) (lf 12483338298) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13624713411) (lf 69825364418639)) (node (node (lf 120409073901723) (lf 3178765) (lf 120409073901723) (lf 120409073901723)) (node (lf 3557187603) (lf 100065759117336) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443769540) (lf 7315677221)) (node (node (lf 123705863938201) (lf 3424565) (lf 123705863938201) (lf 123705863938201)) (node (lf 136902151184537) (lf 109964048269376) (lf 136902151184537) (lf 136902151184537)) (lf 8781650092566125297862) (lf 130307900137643))) (node (node (node (lf 630829) (lf 132507192107217) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 3539301) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866527) (lf 136903762043033)) (node (node (lf 84023517546408279781031942) (lf 140754603065534) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449485359) (lf 2064517) (lf 7449485359) (lf 7449485359)) (lf 918844288368394372) (lf 140202699612319)) (node (node (lf 10537361557) (lf 3211543) (lf 10537361557) (lf 10537361557)) (node (lf 11363446580124630417428) (lf 109962437656616) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410416439491) (lf 13208364209916567142438)) (node (node (lf 11208532131) (lf 3506491) (lf 11208532131) (lf 11208532131)) (node (lf 103916399583387) (lf 131954818023496) (lf 103916399583387) (lf 103916399583387)) (lf 123709085556937) (lf 139104396091627))) (node (node (node (lf 927837191354318982) (lf 8892402629997261095088) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831877675) (lf 3285391) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779502624) (lf 122610245001371)) (node (node (lf 84628054252200188107210772) (lf 141304224686305) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16040583343) (lf 14362402902) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 12986944728738600452128)) (node (node (lf 4228112411) (lf 3178785) (lf 4228112411) (lf 4228112411)) (node (lf 104465954168982) (lf 14631206964) (lf 104465954168982) (lf 104465954168982)) (lf 100344827939109294114947140) (lf 62129454243913)) (node (node (lf 774711505958748292) (lf 3162439) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115557187765) (lf 131955757547606) (lf 106115557187765) (lf 106115557187765)) (lf 48933972369429) (lf 69826572574823)))) (node (node (node (node (lf 172037) (lf 140203907735727) (lf 172037) (lf 172037)) (node (lf 100617059377319) (lf 3342675) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356244535) (lf 16644915306) (lf 35738356244535) (lf 35738356244535)) (lf 12617996333166656897046)) (node (node (lf 84672462880915) (lf 16711884985) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944579064422562) (lf 3383707) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595480224) (lf 123709890928845)) (node (node (lf 32437673631771) (lf 3326211) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751766697) (lf 1786001) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 9445746397715736690848)) (node (node (lf 53328528777241) (lf 3162411) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288719529) (lf 139650191573046) (lf 106115288719529) (lf 106115288719529)) (lf 7449731143) (lf 1080992019110232232))) (node (node (node (lf 40134926082057) (lf 62129856946225) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999397) (lf 3318163) (lf 57728185999397) (lf 57728185999397)) (lf 106115691405487) (lf 53332287348809)) (node (node (lf 7822230220957885309060) (lf 2089087) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906218155) (lf 14228168788) (lf 15906218155) (lf 15906218155)) (lf 46734143692867) (lf 123710025195727)) (node (node (lf 1286173) (lf 3293453) (lf 1286173) (lf 1286173)) (node (lf 3959840803) (lf 117657945423896) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443769480) (lf 7315431461)) (node (node (lf 8264866511433774596240) (lf 3359031) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9150449853405433594008) (lf 123158187999296) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 62128917192783) (lf 1071986469458493610))) (node (node (node (lf 1679517) (lf 132507192074417) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 3457383) (lf 101716705222793) (lf 101716705222793)) (lf 9371810785588751548590) (lf 119311307448473)) (node (node (lf 100615985504407) (lf 141304359002361) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243495) (lf 11275395112) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 9371954918370892693662)) (node (node (lf 12684894365) (lf 3408153) (lf 12684894365) (lf 12684894365)) (node (lf 1499191) (lf 126455112319016) (lf 1499191) (lf 1499191)) (lf 981897982156300482) (lf 128108608413863)) (node (node (lf 1351717) (lf 3309887) (lf 1351717) (lf 1351717)) (node (lf 855787295844155546) (lf 117661971955796) (lf 855787295844155546) (lf 855787295844155546)) (lf 8265082710607389065360) (lf 139104127639725))) (node (node (node (lf 663569) (lf 811091) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 3441009) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421873) (lf 999920078253801626)) (node (node (lf 101715631349911) (lf 141303956250817) (lf 101715631349911) (lf 101715631349911)) (node (lf 62125695688745) (lf 15436144742) (lf 62125695688745) (lf 62125695688745)) (lf 127008023060679) (lf 141302345490653)) (node (node (lf 6375858207) (lf 3359011) (lf 6375858207) (lf 6375858207)) (node (lf 1515577) (lf 131953475846196) (lf 1515577) (lf 1515577)) (lf 15906480331) (lf 7584161833)) (node (node (lf 1368103) (lf 3375433) (lf 1368103) (lf 1368103)) (node (lf 103916399665325) (lf 15705260138) (lf 103916399665325) (lf 103916399665325)) (lf 51132995510293) (lf 69826572574767))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38463f788d49c1f179c3014e0d83321be249bc0590a8e282c49b4e0b84521db2704c2290ed1381e2b086789c0b158434149e9955211d4495c92b13d1380e2b086809c03139c6ffc8010e9d37f635788c29bf70ce41b34df98b8e21226fbc5c710a137d640087509be7032c6f8c41f06cd37be3448ded8bd217ac62e4deb8e4a1f342658740937f26fc54f895c9bd30ce4442419d86ca331c4e140ab833a02ac07b4de7800e263c489ca99122531e60cf80f6922b24542628c7898d331a40344de59ae2145a6f1c33106cd37863d987ab0ad2151a6efc19b085211e26eec0ab06a9344e0578d129bb70f9c23a4dd984460df26ebc93700b1374e6e98b2e9bab1aac38e4dd3910e2caa6e8c5e71b9f02bc3014dcd89921d026e5c337121d24466788740921f24444874dc989ce186a6e3c0af06a93716264874114a618026e1ccdd0e85282e54b8a0a882f12dc2bd84da882b105c02e84149b831c8c3928c17101e307a6dfc35706b20dfc1f284a29b7b088c1364cf5881a33d26ddc81b044e1d926dcc39f06e936de27f8bd89b6b06e4352871a9b67235446c844d195536c63c1877917b213fc60b4d918a0e36426d7c58b00c61a943f54dad8b0e136a6d3cda70efa1dfc5ab4dab903621ea6d4c391007e03ea6d3cbd70f022d8a6d2cda517a61e045af4da58ee61dd45ab4da38d0619e431a809d0d3a04ea6d0c62f0a4618d26cfc183031e127a63ac69d18e936762d785a310f5236e225881f11b5366e22488d89b330ecc0dd81189b2f198c38f4d8189fa1d8a4dacd8113693656192849a9b27086c1bc4a05950628126c8c8190ec5363e0ff876c9b1b137c3b64d8b83fe0d926c4c4311aa9361e21588c49b0b07fc1bc4d83902232a26c0ca9b132d35fe3578d7d8856231a6bdccc90c3528c654a8a309af3321c30d4a2d953e28b26bbc309049135d665d8a4c947b065c08c494d89ce1d3a2cbc5950b2d248618c8498923701a4490894c8d77252448d8a3d0d7535ce6b288c29ae3296454f89fe99df179c6774d419a8218226b7ca231536290a671c023003a171c3bb8ce29a7f34fc5014d6d91061812492c9b7079e24944e94d6b82720f8a6b4c2f107b52676495899c9acf20244614999952a26626b2ccdb149924b654e892d149a1d126b1c4ff0c61335e011802119ad35863f0887c9a631f846984d5f8fee3576391874e9ab71c8c3fb87710ea1356621e83769aaf088c3b24d558d5e231a6a9ca4f132d354636c8d4f905623526a6c4ff0ec533ce1118cf29a97230c6a4ccdb1481351e010801f003a03ec1ad8d459a6e257a6a1c2f300ed350651286fb1a7f24945224c7798ee2a7269ec4df0e9d34ee69b89e49a731be42cbc5971185276e4ed83f49a6f2a6c4da4d358c9a18ba699c6bd0c5d293e54d8a4e9a631f8c0314d2f98b226524b2ca4b12c9331e66388c49a5b1b1c46c4d2b89fe18ca694c8010eb1349e4df8a9f13c525a654b89689a4b064c2324d23918e16844624d218d0a19f24b5ca9912d5346e68d89b29a3f186c2cf88c29a3b1ff44614d1b925a2a744634d19864a128268bc40307b93456011801f1a27179c302499b873a0dda493c9271335344644289b3153e2a1a687c6cf0ab61a0a686c3fd07b9342e4d9892d153a230a684c39f06ed341e11183789a0b31644d94d039246296a680c6ab0c5d0e5e1cb837699ff1b4c31a4cfd874e0de267dc55d0d0526f649589bc99f30ed4192826c99ef26cc4968a9d118933d6205806299e70e641bc4929925228a2678c60514a7294c5418a2699df1814676c35719d728a4674ca4b1375339e5008ce59536288a671c7f70a3a2314670ccdb13fd337e3a28cdd991626e266dca9f15393366368863499af1c8c3a24cd595a2221c56a499195262642669c3cd139f24b44e74ccb8042007c1ab494580d2332c4a24cd19252281a667c91112d2048a666c4ed0c3616843a74ccb922a25ac0914cc99462331e54a8aa2998b13fc3b44cc3928e27ee54989fa998325bc4d2ca77134932fe198838304120d5c3aa8cbd936632ee54f8a58997313243a24cb78e461d0a65ac2d104fd32ae2d98caa99670a543e14cb18e4a1f1c3d54caf843a1e3c3b44cad901e1f0a533ca9f14cd32ae17b80769953239c46a4ca78e4a1eca652c57f0d01328e14283de9943207464fc8e111a931166228c0e993b03440678c9699370d943a88c99938a297e5418a5e992f083c1088c3b9876001a64ac3d90d05324e22b86db11b932460b383dc991f04e433e4c8d88820f72645c92714a532260658366990f31dc5164c858b161eea641c8ab11a9320631b862d186131fe46983dc98fb248c4da835498f724540548c799226001a63bc92d1441316e00381ed18b531d634d806298e711541f14c71880e3142637c7bd0f860b2c2bf806298db19543184c6b85e60772634c94518cf016449cc915127131963f8875098c72444054890f921e001a630c55d0f81317e0588c5d800e316e02c890f152e24da62cca9f137d315e46f88d498ab0afc1ed4c5391be235a628c7df0fba018a627c55b189b1b5433c4c4b87ee0f72624c4311189311e27f862c988b221c6064c4389922f42620c4f5187f155c25d4c3d9156236261dc06912262a644a24c39928a01a261bc4b70f7530d607186309867305c3b88c2498632fac5fc86391819) (q (ReplayFast.packedGroup 6 0x16249dc93b00b1247e49e8058800f247c003491d923a001a48cc919000d245e48b80069c631e047184ea58e463a926e2c7731b8932760178c9c992f00c464b4ec180763b0a745c0131d1536ce01d8db281570e3c0554d298e5634a275cc3b91e093ade01d8ec09c9b0ee477b4db587423ae26d6c7751c99236e47788da8bcb23ec6da40d5805e0352187c07d061d0c3603e830c862301f418841a580f606920d4c07b0351069e03d81a6816b007c05a430b80fa0c2a0f7c02103dd035e01780d681a700bc069421580620852109c0310425085e018821689df00cc27744f3806613ca278c03309e1133601184cc8b9301fc2e44043803a010a020c01d0081172e03f85ca808b007402240b3803e02ca2f1c2bb1e0102160428f4a810f021c75b402b805636b22f0c0870bc9143e01d850e8a1300ec284450d80761432285c03b0a15136601584d8809b00d402645df810e177a197c0870bc502f604385e0804f009c05e4329810a0ca2193c085064d0cb6042832c837b02141974083810606f20e1c0830385012601a8048809700d40254cb5854632d20dfc083037d32ae01d8caa81db00dc07640ef806e03ba078c03701e108c601c8230845b00e411640f3806e03ca05fc027017d0cae042832a83fb00a40fe41c181060702119c039046508be01c822e89b700ac26d44d78056135a26ec02b09b907ee01481fa83ef00a40fb41f9805207e20fac02903e93b9e0418ee69e07009c7814ea78af63a9a20bc02b082d3d3e327862c9e9b220419d81ef0e853d2e15c832a9e93068c1c784749e8f059c3548f4580c2106a7a1c04702313d06283876c9e7f1c7438b81bb0cd92a7654e88c49e7b06d42514f3b8b6a169c43d4f3990ea16a443e4f378ab619e279ac55b10461eea799c55b0b6d3cc61c28c8894db2a0c5364f2f89fe18d2796c64d0c593cae023811a9e531edc3404f27826e0f724dbca95136d29a654d8a689e4b055424e4f23831a0f72790c5db0e393c7e05180f69e3b1f643ed80629e370a341ed4943928601a278cc6c111b13c5e17182e106c93c5621c8f138d6a231a35dc6bb00d124fe02c8a3f127d3c4643f87408e271c4c43e4f0f90ea161443d4a8195022a0c5234f0d830e1282785c1b9093d244e489800692730c2c02c893913593c2611087689e0f0a4c1ed4f058f32199c4534f038136055c05e4f0183b207ea77fc04702213bf60ed83da9df71fbc26f87629df32a744254ef7808e199c08c4ef590422372779c20f0e5e1d42778c7990ca6229a777c80111853bb614a83da9dd713dc3184ee98da22372770c4df1dc13b9e0c08155037d3b960cb86f89dc706cc09b81949dc316e429c4edf9dae2faa72ac84914b3395452c4edd8f32229a76dc9030bba21ea76cc3e307b6056463747e780d2250c49747e58fca01843f34ed7910e2fb24fbca9713ed3b5611183749da7088c6dc4ed1867210c41e74ecf98922314766c42517113b2e114837c88c3017c02e87e888bf1184038845e9d9310e4763c6b9118d331e72b8c4894bb331c52e4ec596ba302c6088ba9061210942394ec38a1216942d988769d8311446554ebf8d461a940314ebd8d5a1be42c9861a8827017c03084129d7718e470c4eb9888e037c1bb4eb78b0a177a6e2c7231b893ad61c383391d67107c1b24a899512221264dc72b1935350e01c8d429d63207c22a88d69d5f116c46c4ead86660cc45c34ea983d63aa47264eab961201da6f4c7230e4a304a511cde91446387a6a9cd53048d340e2738773110a340c3a74943952e250a754ccdd06a53a9e25b85609d4b1d3c6ba87409d472214511861a9d4301a4069894914ee256a74fc41d11b93a7619983529d37180452987449d33114c1be4e979cf6186a673c7710992145c67386009d2b0c244284e938ee21d02512ca9514493a3e184877f1095294654a8a5092c32a544b04e299d1e2a92503ce29140d392e39187751c95280e54a8a029d231cac4008e429b1f1fbc6c749c993d62722747ca5f0e9d3a3600b809d1c093a2e00b850501da18d2744c82111a93a1e3f787bc9d0b13243044e8387661262740c1eb06ad39fe470881711a939f630d874f1cf7297c5194e798ee2357c71a88c69c7f18fc71f4e779c6a230a73ac21d0ec939ce3f787ba9ce3137c30d4e6f954a213c736ca83150139ae2738ce98b8e145a514ca2919d20d52734c4251189399e3e38e609ccb35ec4614e6381960e2470f842b1c5738ac1b34e618e4a1d0a72fc367193a0d924a3c94700d139764728d9a9493292c5244e5b802e04e47024e59945a290272bc849153b2a7472aca9f14f5394e41b87ba9ca31fc4395874e9c9f0cc41a94e4d83d632da725c1eb0e8939263e287409c8f32ec5104cc3998601a2711c6471c45391605783569c8708243a84e418c8a38fe2e386f09c7b082444287511a07340c5444e3b885635f471cc3651c6f2a8c4e1ca95138538d65518e33952a2972718c1eb06a6337465c4e2f81c60e8408c4e2d81c60462715ca351c53292c4e34a23945e2a6c54449239446248c52186f49c4f179c27384c90c36321c3004d799af2383a6bbc1eb1aed389626f85389c47068c37a4e21990e187a70fc0cb0c3d387670b83549c370c244254e198bce180270bca2d136538563f988c29ae71c943e387f31ae61d0a709cd650e85) (ReplayFast.packedGroup 6 0xf3a7fec3331fb60d540548b0716523d6c7fe89c09eb70d9c78b8f5b01a93ffe7ce8b9a9ffb27441e7894507993fee66588c71ff310945e34ff78b2e1bc2665cbc7134b2a8c4db8f8d1fb60ccc6658aa912562a844e8842507ce3f7c23983cf079a3a741aa82fd039202a40918b0712da25bc48b89a51fce0a027fac0a90c093fce26487489fe31fdc5e04cc1824633041404fef8e4a2fd27f6c1ff15e13fae0ba83669fd3212c42482ff16653f9e2f4873113093f960578f491a760d527f1c28b0f793f862f3861e9fbf0f9c0cd84749fbb179c4c24fdb86660fbc7ecc0b106a93b0e554892b1542274455189b7066610941f383cf079a0d54239808d02460b447614fc79f8e3f5e7e78c2a9fab061c24f4fd38026003c01c4fd1807e14727e7c88d17d53f363e885c510913e860f587231b5a202c7d04fcb916a31d43dd87bd0cea156c2ae82b9050e0a2c557800f1b3e027a7e4c1eb0e913f1e443888917d9251616e89449f8b16b47534fc3901e1d8a7e0c9d915513c160f58f049f7f1a243438c669f1b0ccc7c64fbd86ae3eee43f85fb0e893ee67d48c049f6f1fdc6244fb592ce298a7d9c1e103ce37b27d8ca0512c534166828aaa9f5f137c5454fad86ae33ac3044fab872233b60578ced1b9d3ea64438c029f4f17a42f5890e9f2f1a1c7cb4fa58f0232e27d1c7450bf60d5a6e7c6471b9d3e863a28c390ae6319a7cfc7d500b229d27cec0e30c5d3e6e0d286fa9f33081c1018c3a9f2f17043784f9596ca3df46124f93861211ca7c8c3a11f1f038c1bb4f8d87da3e2e0f383529f131fdc6a58e409f0f3e1c5f1863b17a13e1e31c863f17993e164958aa89f072b3c2188383041238dc7544f8186720e1c1b24f7f89ce39f27bec309071a11ca7bdc43106cd3de639588011eef27ac7bacaa111853dce2d985089ee31f2c6334f6f886a10cc6344f6d922e268c1404f6b81820dda7b4c3ed12753d9e2e3851a998700cc21988c30b3e330c2784f6580fe01ec37c4f63910e2fea54bc309152d3d8619989ea9ebf245c4b64f5d88663a827adc959128d3d665678f5793d62a827a8c7290e4e1c8c01986011c1e13240548f509eab247c4be4f53806616647a8c4f11e9b001c4fe4f4b910e3012782c33319ca34dc4f583571d3a1c9c39480b101520fb44878dd71e031a1c26586009def245c5074ecd884a346c5554ec392d630e2555c3e715553aa619c83649c4f0a1c3df4df58b4e16c429f4d5f852a3b62686cad1181a2c1c5948c2516921bd4378819f03322cce2e285bf18d12c460c381be961b0bc417a81dc9613089c3b64b0597362ec45678c2c96033c743dd4aff80ea16b43e18a9b052d2bee3c4876295ef00ec01b863081e306440784af58b4e1782578c72b1be92b765758adc95db10942188b8895d7231c5678ecc95cf2b3c5cc8e15172d2b8e3f887a895bf063409d4add974235f45c34adb8e4a1d02567c431118d2b2e03886de959301bc03586de958b216c43287ba958306440774081832203ca026c081009927160ea89c4957f2afc5a8838916652afe1c98387166d016e00a82ed052e016c0074abb81d20dda55cc329058a2ade15c87bc9567017c09d4aaf807600e43b64aad8f762a6c3f641f583b207d2555c333071a07ac1a94a9f8aba12ea54dc7bb057e1f0a54cc1a3072611ea0fac2bb03e92a5e19c841f070e08241b28a959a4e11ca549c1e9196d2a461988f4c951f1dd47544a8d8c76389a545c7711abd006e567801a95132b045464a87957e2a2a541cab9151129de5598a8694972b5c5414a3f958a29da51ccad3149528d656d8a3e943f2b2c51c4a15957628d2508caaf143d28365558a1493c32b2450845e3955a2832042cab713c100d621e8d0c804b009401a40298052178a03bc2e501090136012804c80930094024404b804a012a021c0790085010603c8040808b01e40224043805a010a020c02d0081011601680448027004c03b4011802201da007c00f00ed006e582801a951b2bdc00d4a8b95ea006a544caed00352a1e573801a95072c3400d4a7795f6006a525cb09003528fe588801a94732c0400d4a3595e2006a50fcae30035285656e801a94232bfc00d4a0d95be006a4f0caeb003501b6036801a80d701ac00d403b8076006a01cc039003500d601a801a80df01bc00d4037806e006a02cc9e100b1001e4f0800680d328fc034491d947e24724f9ca3f142124d651f8934927b29dc49e491f94ee247a48cca771231245e549891693172a4c4c5495995262562499ca93126527c654c8a3893df2a6450649a1953226824c4ca991311267e54b899e931b2a5c4c64985952a26124bfca9512fd25c654a897093d72a6c54444b3953612ca0a9ca9b02a5025e54d809693a32a6c4e84983953e260a4b9ca9f12e5253e54f894e92a327ac4a8494b93d6252a4a0c9eb128127664f589d892cf27ac4b34577949615da4baca4b12e927b65258a34856f2a0c15b41d595060752442ca91110926a65478884930b2a2c4424983950e22124c0ca8d110917c650f85f08aef28542bb44b393de12ca4bfc9f1096525d64f984b292e727b425942b793520ada0eac98303a925c64c081d492a326140ea494f92fe07520a9c97102a5252e4ba8152929325cc0a94097929e025a4a0c951012d01a64a58068927b252403440599282))) (q (ReplayFast.packedGroup 6 0x1e3460c4d0193822a841b388c70182340280dc6391aaa3c145505019876e195c80b88a6a00f2b545968b0b083a10c48068b9d17f60ddc357863901823c14517861e9f472d9c61583ef076e2cbc56a8b2d16160ccc43f85e70bd217ac5fd8657114e1dbc8069017173a401c52689b31f45401e62c89cf19b60d9446388c51e2a08043599006a02f36d4071862f0c620ddc1bc86cf0ebe1114008822ea01b10742188f8f173907567e38fb903aa403280ac3e71fc9403e2f38bfca01b221c616500b9796107c5cf4ffb9452383a7e5c983149a1d0a7b5c123079d075644381d516c93d460718d6283ab07541bf88870be60e0c1c6839117362cac5e38b491f963d4431b8c310c8a3e840718bd9088a111c31786310d9e13dc008900e9ea32e6c5a481eb1ff6231c5518b2b15a63d445fc80e31f22403422284470fde0de48058f69a01208a431a86cf1fa53d464638aa113a22a8c5188a2516922ca45838b2b15a62b445cd83330786179c30f89850c36030439287290e461c9c60f8c17202a3dac0328175019a3d441e789170d121a1c7b450158bce0b3c0338f510d0a36d41bc82291fa6208c57f8f369ed72a8c4c287270e4628945948b0716562e6c7b58e21088a111c2c78eaaa01f003c51c500d9c66289452880e31f2240340268bd909921e0465c90110e9221fc34287c50c0a22f405084810221403632a8d630c62305c26f87751ab9358e32a8d629ff72cac56986ab0d5e265c5fc8445088e038c31a862f09be32ac31b865517b23fec55188c506f24024805cc17045e200400881db183e156c3e150098452141c7e94ffb8f0213245288a251406404437385169f972d245958ad317360ccc1e1841d132e3e847b588c30fde36d41bb83750182038c06d8bf90bce187c51789eb0e4a1c8c60f8c17045208ac01b8fd30aba2bfc3dd88b50cf13e862f98f8f18613dae5518a3117362d244cb8f9117f2179c7b5861e9c43246c4a389fd12b2034c05484f118f3132430249978d5e3e3c5fc41d5910e3fec5b285f303aa107421a843108662e6c63c8c310c8e265a63ccb9b16562b4c0f585f32012402c46187ef18f2359c3fe8805182e309460f87d70f76155467a88bd0d3a31d47e58323017e0e8424d4c7983d6402480588c316522c1c5688333128601a44a38c39132629e44ac8e21137226cc4dd8c8b124e28b44948965149231e42f3861b13061ca43938f51122e3efc054880c98f3273c5948b07187225ac0348a791326251c5cd8ad106662fe463c8fa100a60fb440685e90bd6048c48b8fff84ea0f42406c60513061c9439487230e66085c406830504853e864a18a17125e30e47df90011ffe404437880550086172c3bf8843049138865cd8b2915a20ccc7ed8f8d06ae40347d08dd7015202bc5fc84cb01a6179c7108ebaa0172e6c5948b0716562b4c56883330d561acc357806917f2264c7d089b9136626ec6458927139e24a44b28f9116923ffc15083ed18ea19f433c811d07a20a8c13b82750552307c6d68555042e33d412188bd0efe402a7ffc0af128e256461c8fbf20023eac0cf85eb01ae03da7d0c33306ae31e605789979f222d220eac1eb0be60ccc0ea8637186218e4322864717b22d244cb88c7118a1aac35a86b30c5e18b407184df09fe2e6c60b8ffd0eea1c8c1f783ed197e2ca45838ad10c5a3ffc27f89c1182e293c3ba8fa0932f18dc5518aa1136e270c1ab85f713d61c8c60b84ff0c6203040718367173507560f59009118e23146aa86ab0d661ad45958ad30666403c4cb89b3139e075415083ed18ea0f3c08e867c83ab265c4dc8c8b137624a48088bd912ca26cc4e78c5917f22ca45838ad1066640543e28dad182e13fc7ff862d0c6a180c32a80c110fe17a42f58b4918f2075280ac7ef16522c1c56883331ffe180c43f85e90bd607541f783cd04e20b743de8947183e09f448b41d5a0020b7417081d5200d3ffe5fc8b29160e02a40578b491eb619547ff501189921e04300887f1971265e5fc87ef16522c1c56883331fb63e341ab80a9015e2d248088997138228047ad8b9b01c618bc31a865509be2f6426487810a2e17046338c3920270b5c1708242a0232ca45838ad1149e3c1443f85fb0e8a1dbc3c0877517b2353460b500f96522c1c56883330d0a1a24343867d023a40344d989cf079e0f4c1f682dd18d140363428b29160e2b447c68e9d1f7e0f9461c88bd100e1ffc60f900b8fae3092804cb29160e2cac5698ad106662a8c5508a51136e3c141ab887f0bce17ec0578bf90e8a2d243b7877f0f021dd46128bd92012305a803c919122e25bc4a38123200d402632a84ff15f61da43168d9110361b4c0088fd2a00f0b741e95005917a19f4801c3e5023a0f3a800c9431872375c7df84cb0c113fee4438ffb178d13062f484c10c013fee4438b651ff61abc35986b50d56332c199842507ce23147f290010f8a2aac5478b4917f23ff45cd89b31a6e305c07189cf13ca18d41e78f950a0a141c08e87d70fc23812800c333084a0f9c7f2888716ca332c46287ef1ff61abc35986b50d56400474e89b31a6e273c4f283cf079a11d4239811d02820b7403d82fb06120c0c6128ad1160e2d245fc8ffd10f2250c5cd8dd70d06038c2b185a31b42177a800c88703d62d927fec333160e2ca47fe89b318b2273c1b38f5b0122) (q (ReplayFast.packedGroup 6 0x1ffc11d8a25136e40e47c68fdb06ae07848104ee58666405211dc6ab0722191c0578db115a22b4c5958b0713a61ad43598c3904761fbc19987f3183e3b9409f83ef18a240f41e64ee5960e0e4432380af1b622b4419981eb06ae26ec49490009b6301fc03d80790df603ec4b08a448473109405783910d660ccc6158ad1160e2f1c83288f9184a08e46d1ca25136e373c81d835684731acc35a8433160e251c4ac80af0c8e0e44357835f04720fbc0cf8fdb129226ec772896501ed08e635586b50d6610cc5688ad316562c1c83286af17f2274c11d8a7f148a2304057864707220ccc1e182fd12be296c11c423b86660a841f681e718ea3eac33e86ef023a3ffa11ccb0715a202bc323839118ce2ccc81580c101d603e401f8bd90472368c6d8884f1fd208ec2b98fac9b632cac569876f0ef2305c3b18e090ed20bd42d78fd28473137c6d884ff109e305c11c8756a05718d46d88fcc85fb0ccc6728d3720723e341ab81e1205505065b281d505fa2fac4638425083a3e8459488c30fde231c2128433086a10741af8c2b15a62cac5838b49178e0e8447c8c251c2a1ff460f894312ee05045128a3120723d747c78fe117f1050619989d3148a1bd40d2813f07de050462883d1207b09c43de42fd85fa2faa7cdc8ab0cf90bf635581d5047e41ac462823d965208f211fc63720ce30c211ec6af0d560ccc17e89b7140630ac5a48bf901c618bc31a865509be2f647cd83ef01623f6c1ac838d047e08f45e3851b11f2171c6124f9b85fa26dc55582fd0d5e2fe45a486ab01c618bc32a8bd90c6a137c5838ad11856289481c8a030d661ad41998f9b178e290c47c89d1184a1ffc6d885c71872145c4b584c70246319c1f683ce85fb1fbc35786ab0666274c17e83ef079a0f3c6158b4917f209c408e80e30cfa1a0c31a88af0d3612e42d587bd0ac10bf65a48a4513ce274c35986b506663e6c1f3838d08e60f3c17e8b07187225ac091903d19d640e27cdc6af17f21acc35a86ab01c618bc32a8c2b160e2f1c5ec88f9184a1ffc2e389431f3541465e3905116913e865e38fa1169141ae3578b4917f241a620e8f8f07423fe2833c62f01c62d227cdc9771f35419621a84331871418e19c8f7aa0c315e42ef4b17962e003c00980111421417e0ba80910245417639187750e8926d60f38f8d055e26d4124505b8022178a82ccf8f0da61b3c2228eaaa0af004451c5055811617bc30f5053864621f278fc801182d351e4bc8c39034a16ee2dd86f8855310cc218843506661acc35786e9127a30e46a3896f12b6319c15483d102463b9478f50518742265a827c1e118b941362f780910c3d412e0e78216a093085c121504792de048a822c1a51d79410e054835899a7334c4d9504181620d6281fc6571f3940f61998fdb06aa02a4091503b83c21bba81cc5eb0152180a81bca5f130140d6333878d114d40ce3c988a69a3f1adc68f50318b3e186a6bdc6b71af6359a817c1e50ddd40b614083d0932f10744cb4fa187423e82815d0211fef1acc7fb50219286408461c41d583aa40a65c188871701409e1a0890ea04b132428c50238f1235327b4cf6906f140866eb84c11225407e27f876c922b34e44c18745067e245269cc7290e4e244a170c6af1fc1075662283331f723f1c0ea8b67185e34e45a5839105c22f24212901485c307ac170501d9f7e373c377c5e90bd6244a170c0af06660e4461582e106aa26ec4b289b319b6273c4dc89270c8e2cb458586ef079e0f346aa88c7118a05e416e8bfb0d561acc61c896b203a36a407b8bdb0182194c317501d82f2067c37481230bd63eaa772c09101ad1bbe1c88b2f15ae0f0c20e8431173a0e8c1ba837703fe030407b8197093a128417d82c305ce090c20c877502ce056460c86810cfa08a40c885ad1fa5165e4dd8965125226e45028c8b015e191c01f84c9202236a4377851c85c307ac1f683ef07ca02bc1c8864715aa2cb4585833306ae26e44d989bb124e336c4948a490b2e355446388c517f61ad435987ef2002202c3ff82d705c2306461382410f0e00fc6a68bda8b2f2b545968b0b083a10d42188433173a40041d186b30b2e3b9424e5019928630e44a389171bae3efc2604fa383b60a5a69ccb67165e2b5458583331f460dfc1c1838d173a30ac5e48d39203236d45fd81eb0d5e18e42f3901d1aaa2a8c55089b7146226144e883590c3e1ca439383cf016202a448b817512da048a80ec5e7165e2b5456b8b2d16160ccc20e843508660dd41bb80c10c3e28bc69b89eb06b21ca439187270152244c60c901d18713d7621a8f5c9a732d9c7d18c2b07062e741c68bc906fe2cbc56a8ad7165a2c2c19983e507de0fb41a690191b6a2fec35786390bce34e46aa8aa3144a28c44c28e0f0c0a186c30f87230e4e3efc26480c1183227e42788379203b08ac806c2290b1e3f4a69cc5e70c721abc20e8435086612741bb81970182187c51789ed145a33945538a411a7240027d1cb67066630ac7d18bc9084a2aac803c9b31a6e336c6aa88c717f61aac32b862f1a02038c5ce4fa396ce07ac8038fa31d39401e5b38c2b076e0ccc4d98d3719b640345fd85e7200e3552806c3b7165e195c80690191a022e727d1cb6718560edc5978ad5165a2c2c1998fa3200e406c5fd86572032229c5ce8d011e0a27ac322872317b6) (ReplayFast.packedGroup 6 0x1aac35a86b30d5e2fec17e8b4b107a195c5ce862d08620e0c62490070ffe1fdc7c68fdb187230645998fbf15de13fc11c864517b50bf63578bfb0d661ad447f8c27165a2c2c32382fd118a1fbc3ff87f7123630644fe8e2117b6171c3c184bf140234dc74044bf807e12fa710c78d1a990bf632380af07221abc5fd86b30d6a1aac47f8c2715aa2cb45858333086623048328e2117b6171c3c182fc9c43194c31681eb09be13fc1ab8c19136b26e452f8a8a847723fc613846915aa2cb45858333118e2b3c461841d086a10cc5ce823b0fde1ff43fb893d183225f47be8bdb0c8a26d45a58f8f17f6179c6868a45144a28c44c28fe10c3612c47104f7d965e2b5c3c687630eca13e427e82290456292c7e980e506ed3d760608f5587060d9a782c9f909dd34362e386f91a1a069225fcfd10a3612fc2794e81815e0e441998e8085fb3d543c185c70c8e02bc1c88a4514fe213c1828fbf0df6067c17e8c6714023c124dac7830b8e00fc323839111861ff483289b51eab26dc5018ccb1e0b131c7e849b58f06171c5228a7f1c823efc18289b510a136de3298c4699970e446ee8f8d18cd330e2128c7b87ce3df251ec425118d265e4448140907b1aac357903f17f509d62d58560847b330c33c423b874623d45ce41e79b6a3f4a0a0cc0d02822a8c71981d5109a2d946158beb107a0dfc1c1838d07222e6c5e38b4911f2079c35586af1806265c11d8bf9047e08f413a8faa83cf30945f581e716922f1c1998c25182e1fdc5518e3315423eac5fc85e70e4627aa0f3cc030e962d245e3827518622fe45f58aa3144a079c4d2c6890162383a13acb2b20b23ff20f3cb4917d62ca45838ad116ca2a9c5248aa113a22a8c51889b706662fe42f3861b1fc227ac25880c1134a3d744b5905f147a0fb40f383d106b209d463d4a3d9f7e3d524d2c5110b8e01343348a3d0df120f66018141154621340ea8beb16ca30ac4e183331e0a1aac3578bf91f422d244d28645047e2f645cd8db7086220f41b249a583aa0504426833316ca30ac5f58aa3199623e47828fa116921abc5fc86ab134a2ca45838ad11c663eb45cd823b20a208f47d58ffd81c60e845958ad31f1e18d46da8379088a40227d6c6b30d6a26dc7ed8f8d13862894199843106ca08041028c391f7e40e48104f698a0a28e2782cb6517d6332c47c8c25154638cc1998f69182e3e0c3fb8b9b1f422d247d58bf918623c127d5c3a1184a2d9460b877901c61c8c6c287509e0b2ca45838ad11e0a2a827b4cb6517d6332c47c8c251546270c1998fa116923da43228c311b6e2f627b4cb4917d62d944d28ccb154626dc7ed8f8d16522cac5698ad1154e292451889c306663eac5ec8e410b8e3efc37c8979034a05ac21a816f06ce2e6c1d08fe117f23e3c07184451ed13eae5a48aa316522c1c56889c315420ccc6db8bf91e0b179c7824f5d92f227e47ae84f09f432a8c4db8f7b815e3a026dbcd631ea236da7b3c725183d3d765538a49154628c403290449eab1bd4378816f034a17147aa4db781823dec5cd4db187ce3d22686c5c71c7e052c37c4141909a0502661c18d0d012bbe0d2893d12f929e637c856d0de92516115876c924b08941ba484d911a30aa41ec209182d2036424884f055e0c2a15bc033005a3d9c577414182823032154c33306aa0f3c1e680a902f225120a0cc0303aa05041548b65109a2fac1c888c7084a10cc21a88c3159e0ccc3238689015e30ac5688b0716522f1c47c8c250ffa1fdc61c894700d225ac7df899114f20fb40f383051f1a26e44d989bb124e273c494880d07a20adc091883d00024122406cb0715a209d4377880c909b2fac46188c7084a10cc21a841d159e0ccc3448c2b15a22c1c5948b9b16922f1c7d088f9184a1ff461c893d1f7e25f483483ed03ce06945fc85e7109a0d640548f5d0c3e28bc69c89ea909b230c3fb88c7086a26cc4dd8a2d1306292430d86f90962171c66142a985522d92372cfbf18710aa66868beb16520e4435986b50d561a141998c2b15a22c1c33e811d055223147728bc711f230943ff8c391f7e0fb44928f8c85532c1c56886870d120e4437286e70d6623048328ff91f7e23e41f68f8d184a26e44d989bb060a39b44e7896505522132686cd0d17d5368e4d082809a1b08ec59486af0d661ad46158ad1160e2e6c218838318923ff41f383ed178e3efc47c8c390ffe309211dc6e90d5e1aac342833316922fe4071867d0c5e04747818655009a41a411d8bc707ce0f3c4e789e3071a11d211dc0e3074204442468f8e828307541e18141160a2d946868beb07221acc35a83330c8e02bc6d88c2b15a22c1c5cd843118923b945e388f9184a1ffc11d8da3187134365f58b290d5e1acc35a86ab066630ac5688b0717362fe4218838318923ff41f383ef07da2f1c47c8c250fee1ffc60b8943166625dc0d282390c6e19146db862c84731bec5228a25138640e47ad414183aa050411c8b6517d60e444638425086610d446183330c8e02bc6d88c2b15a22c1c5e388f9184a1ff4832896b1a1a0fb40f38f8d1f5626cc2f586ef139e09d41e88053024534365838ad10722191c0578db101ea34345228a25136e40740f0835684732d9411c8bea9bbb0ccc1f78ddc84730e4435986b50666191c0578db1047223146158ad1160e3b945e388f9184a)))) (q (q (ReplayFast.packedGroup 6 0x33be1c880af099233ba7aacceb0c0939be4618e150fee304a714c887184d019e0338b64960b359470a451981421812033c0671cdd07860f08ee480cf019c7148c25185601341998b210a322f643c1900717f22c144468beb03d63d5460f87f30e4a32e47188a4d14ce336c65883c511893d565958ad30d563d54601503b8b721c7a815c83f0485406e0f583331f1a3f6c1ab8c6701523e8469c9015991626027aac6911eaa19e438e8555037233d462888bca00f1aac3088c030d2222345f585e71e7e16e47aa8c1f0fe61c943e389811cda21227aacf550cf13ffe03f807d109d3ff62198ff98ffe23127fac1bb0742127228ccb21009a3fd45fc8b0517b207ac3c18b29160e2b444468beb099214645518a51136e3e847fc8cb8960b0e441c18b491c5e2e6a28ccbd90f0601341998b210786230c58287ef0fee38bc60b8b491f060e4401f80af0c92137c1ab851919a226ea7facbd903d61e0c5948b0715a20ccc4468beb0bce18ec2648ff51546294451289b7130a3e847e486051f5a1c9c39487d318c53fd65ec84c90c76179c5948b0715a20ccc46388c3086a10cc3f787f70ffa30e460b8f8309be186c7518a2f1a7233947fa4ff98e4e1ca47d54e2f8376194471740679cde38a41998b210786019c3558c2b1ff22fe43268f7b18053fe65958ad30d56300c348888d17d607ac2f38ff90cc62d241c880af06ae26cc4c187250e46307c60b867d0cf2156c2aa855d19ea22f462887b502aa04bc095871d1472148c58480109ff307ac5958ad30bca1c6c38b81bb0bae2d2467a8391015e22f41ab8c511366307c39289829ef717943488fb30cfa06cc09d809d1a650f464a1892f0085019e7148c2518562c841e183d1169206ec3318f7b1542019c5fc8c031f671a4435e871a9ef72cac56988c711863854582841d0fde307c1d0849d0942103463782e51571019e5908333111a2fac2f38b490cc614445278d3713d63dec5518aa5133239b4033424580b22872033cb4903762ca45838b2b15a62b4419986e30efe07ac39387230e523e847d5837f07063eb47d98c671bae24c44c78a19121e010c0548dbf06b20bec1f28245093a085c20e80670b920bfa7d9c2a1060a1f4c75f88510b721c827d6c33307de41027d5c3331f1a3f6c1ab8c6398c6375a7d0c4cb0fa23f227bdcb2103762ca45838ad106660f0c46388c3160a107421a84330ffa0e8461c849d07ca23d21e8c33307220f447bd88c687a30e4419983d111863dee55189b7111a3dec5f54f958e4a35ce3e3874087a310c4219843516522c1c568839106661fbc3f987f70ffa223460b9065128e2fac4d08991015e1dfc0f58357137226cc6458927139e35cc7ca8bf909fe1db40ff8243107e3f243a184cb0e5234e47b7828102420fbc1e84f95945a18f42f38fe1018a24527c9c6511f393e0e3d187629efb10947728f85118d3d562ad8555017938a65908e291cdf3fe47aa8d3713ca39ba7aec38d178d3d565558bc683c3279c4f289e3136e274466d8f8d1d3a0f3c0f083cc9dcb0f9c7c94ec5815e1812623c64d188d39be5e383e71f2938a647d8c2a85ff1ffc17f8e6e96432c845c188871c5139be73788c49d872a8c7198a8a9d031f444284e718726068c23c4e2996422e02710c7d31095368e39782030ea135ce18287d303d2090c82587429a8f12dc2bd84d696430504617888716413436499893a85fb0bf428b4b21828230b2479c5c50ae62122398c731122d079e0d0814f0de9075604580d4828307540a081e711e6303a57cc9b706a923d60f590431a7123ce5ae8b2115f20ccc1e188f511e62efc605842507ce0e3476289e713ca278c4db89d119b63e3474e83cf079a231c0f0cd23118a07840bc82dd18721fcc6d14b338bce39c24cbc3911b8d20f640484e51c52359a1f6c07f16650bf651689fe84770e3c77241e78282079c11cc88716cd079e0a0833303aa265c4438b0b165a2fb40f38bc9084a0f9c1c68ee516963b3435a86b30d5e2fec803883d0cae3f6c5ce8ec3189234044e882a883cf301447f8c2715aa2cb45858239154628944b089b7140638cc0f386ab0d5e2fec11d8bdb0c8a171c3c182fd169620f45ce83831f590bf63228333072202bc6ee8fd11b520d5c26386e91f66373a11dc8ff184e194c31684df09fe2a2c60c41e7954e29245528e6d154227445518a31138611a456a8b2d16160ccc11d8b4b076e0bf40f3804d17b619142e387831c823e5c42786f90d120bfc182819718ce351c21a816f1fc22fec32b811901c63d545ce41e7876e28c44e183330cce0fb40f38c191f062e7473c872309be27ac2f38c3517f5079e199878d1a1a07ac3bf8d73184220944118e2117f618e40f34e219ea2358c7ae8b9c83cf2cbc56a8ad7165a2c2c2f3861b2036137c1c18769173a08a40f343ed946210742188b9d1f1e2fec1bb863901823f8217ecb4b15aa2cb458583330fde1ff43ff87f30fee308460c82fd1a1a01345ed86450b8e39047cb86f90d12065c577816f02da3f841e783d317f60fb41388657127e1f0c08c89a70aba037414081c5149534363c68e210ec62fec26f8639097f179c30d42fd8fee30643ff87fd0fde2d2c5968b0b083a10d42188943173a25dc7c78f7d17f62f6c31c8d0c84772a8c4db8e80847323fc613846915aa2cb458583330476) (q (ReplayFast.packedGroup 6 0x52623c814908e5425647188d4a12715ac2b68e188297054423a814b028e383a0a8c151029a383a848c6550c5d423e1808f17109508e635b8238a11b0c6417c42ff83761c6c38e866305fd422e10f844506f542263db83dea10f0a4c3de508588560d92841c80f20451cd667289eb0e6a1802840c3570e7e182283fc6cb194141f67d3898703dd41ee3b18769103608b283cc7270e52243a2cbc1eb0b2e0d5a7aac4c919720d5c43f8f54a0ef139c7284e1d8bce18f40578e1d1c3d398e31e8e62a0eb07ac3bf83091cca279c23950738fae1eea6e8c6390346248c6e85071899207ac74d506f8f1a1422836c44311d62362835c4cb098a3172643c6390bce387c6438dcea0d316b4340506781be044282cc18b08b941460c381c09cc307b4730504f80be01743f5504b8c4239ec3aa451b9ae2146a824c7930a81411627584ed18751046207841100c5410e4e488849d8b179c31e8ec4a08304c4340503d8bce18f40578a299452181281dc5dd0a7d40b625a850ea04b1774390501b8c7a374280bc36718fb31f44e0500d87ba0af41f14ff585b2072c13f4fb18efe1c943f987411f573a3c7bdca4f14f9399e39290151ccd399652889b70e8638be44083529b8f061c0414da988a60f6a685d0150e812c8e5918011001e28fa675c67d0d06059c2be806299971ca419a898498b7079462d4c798e520cd44f54c65873a0dd2597c35519d6180a595c18901d92c7e2ce8b1d82fe30e256bc36705be0da2051c0a3066e0d52561c72b18c927c60088013006d1c2e0dd811a8cb7203c3b241a9884a10c40338333164206a44438b9d179222245f6865b07ca1c2c31b86650c9e19845a58bfb17b602bc4cb85e711eb26ec4948c788e1723f44448bed0746229c3c38793183201345ed81eb09921c8c82e8e31149a0e444c18b4b0bce38bc5fd465b910e23f42188b9d084a2f244448bed0746107419988f5093a065c057865b0c6e193c3308bfb17b6179c6d4895f19ca31e232dc0af07220e8c453879317b607ac3248da91a8a0d5a219ccdd20b906a60338b210cb61c2c61583e50c6e10942198431086a107419988f715a22b4c5958b0716522e6c5e38cf50d46176c3f0888d17d607ac4f88b490cc619440dd83a11b6a2f645fc8f3f09420ddc1ba84c90bce1aac18e80c11fc228bc5278d3713d641740d4900d182d27c631b8391132e02bc4d989bb125227c443f85e71c622fe43268bd893e3260c30287231b82132460b88730f122f62433c691163e27c203cc07f00f2147458e470b98561094218841d066623dc5698b2b17362f1c7fa8b49072222345f580af03d60d5c4dc89b319161c2c5958ad311ee22f43e287d71a6236b460f81b9182e1c9424f898310d2216443385e70e3a1d8c3138bf893e32b0c75f470b8e16127c1918ebe8cb7109420e806706662c847eb8ad3165630ac5e388f70cb60f9467a86a30bb61f8438b87210d5612440dd887916921fbc68589968cb72b4c32d8691180525f62ed87208cb723dc6e988bd1a6206e432d49158646127a47acb9d17922d2c4818ff48f070c8c43c465b893e21a439045fb8d7a3dea2bbc1c9054a0a0211cc7fd09c639920d4c8f51871019e03381a90471152e49489a8898f0c0423941e1871e371a0d4c06706662c842fd81a9110e2c2c5968c27179210941f3838d03c10bfe2d180bc83531aac1998469110e309c0d481eb0efe0bfc5fd88890c5a2fb426f84c716960e4405783571372281452f8a8b183213fc5ed803f0c924092263c90103760edc38d871f114e160c29285a5017912ae28f84b509ad0bfe480846903521dfc0f58b2f15aa2b5c5968b0b0d560ccc35c86b7180a22245f685e709560e445a581bb0e361c7c34286930d1e16e403182a105fe268426383ef1f5a26e44d98c8b139e336c4c189151cce3ff4394812120590bfe61c906505fd131e3bf89ef18ce1f447d084cb149a29544c185770e4a1c9c2a544ab8bce24043bf8ad5165a2c2c19986e3095626e44d989bb1916336c4c1892912ca3e847fe87230e521c9c61c8c19122627c405484c7169606ec1db871b114e1a143c68e0f0c762f6a263c0a90c7a37440628fab01ed12ae3bf81eb15aa2cb4585833306ae406c0578c3920ca2d2c0dd903b05fd06a656a8b2d16161b8c31b86650cb6193c3308b4b17da2fec5ed84ab015e1ae435b8aa31ffa30e449e897d098e26ec49489651ba236a40a581a8898f1e0c05783911fb6332c0d485c3098e36a47d88fd09f57052c3454f7d8efe399a637c7251c6117ee03385fb110e309c6378bc8895700fc2f380af07220ccc5128961136e261430280f906ae37747c684c7095603148274cef8e361c842d380bc98df0e347be45fb80ce0ccc590888703d617ec31b86650cb6193c3308b4b17da2fec6778bda8bf738a43bf81eb15aa2cb45858901066622245f68c6f15462a8452889b714623e842fd887f0e4e1ca481e8fab009a2f6c1bf839107062d2c5ce81bb023238bc0608bfb0c76187a2fdc88917da07ac59789eb0e8a179c2fd8bfb180a0d5c1bf83910706229c5a59017173940f60f58ad5165a2c2c39187270e5230647d5878d06fe229a637cb2f15ae24041e188c7159e230c70a841d173a1fbc3fb8c21074630641ba822b1572128424d81b908320af46374e6783d6399a803c3911c89) (ReplayFast.packedGroup 6 0x36066c091e2a237027488d51e39ba6003c0098011155d47860c8837ca3bf2e744438b9aa3bb2d941118c169a87374c6a14fd380223f4a8edcbed185e0b845fd51d992ce28aa8ebc41d118947562188ea89c9f0e047274e558b8e1ddc3f88e5520ed474e3578e14a3a3114c1ba46e58ff61b928e7c01702754736057838506a9472e3598d66a39310ac8a350ab866242ac5314d3d9a7a14e28e3c2950f793c466728a4f1e21471610d8374a38700540134dfb883e37ea8e0c67707b90b5623a847b05aa0c328dfc7990a813c467888600a37b26cc62c8ea8a3771ca40e387429bcf379c1094d2f889236e2123c3691a5e091a798c3311e6146e671a88c8a36f12d426d4fd18f0200fc1c981a30612171c37c8a45148e26645018e6d04923f4439f8df6a36b03bc870502da09240b429f51b38aea15bc37d51b1855a0c322ddc6b30b7546be3918750a35b07f40ee51ab875203ba170c63905c146a63e98dd6a34f10ac3918775041229743a851a5954628c47f04a9d8fe62a7474751a384de09b40eb81faa34312e42854d7f94622a8c6bf519f9f7e24c28cec33106a9466e00a813aa333231c8cbc17b0c3d465635c8c3899d70c0467540c981921ae430f50318b4240c268fca2d19b6347a8c9caa3118516562ca85a1109146460ef8cb6a31f10ac644518d8aba19e2422c8450df106660cc86f4a3170abc239518986fa095c1bb4f49883a3d228c3c13907c1091612285ca9eff179c7bf4dcd8efa37328c2c1390d01460e2e384c910923dec3a0518187062a3a8bfc9eb138232228becefd045945ee26f8fc2a2f3046c08c809901e545de3a2888106ad45d629f902d0a8145ce4c98212a2e30c9443a516f881a31426e1c78103d6370c555516d8f8e1ea2870c37921c20dda200c2950f810ffe1ff840100c531ae3da82c918d63b628b5c2d51ff145a61fd813102d1459e19b8c5ca2cb0bdc23380731069458e3218f7e9b9b1f1c6e651618b16059c031413d82aa04f2717ca51136e38bc3a2515f8f1645761108764a2b7113446c515991ca455e41691558896235a58ccb190022003c0098a76a2a723e4192887ca2a32f245d98eb31739453e2ee89030e41452e3b2914b0ec5453627c803aa29713e4114803a9b1f10c46248d8f06c941a6834867ca29318e405891451ade383a589cb130022004c0078a0ca15f0cc4857514786620e041b245c58b8a1a1c899514583421a2437a4ceb860e31a2004c00919d51046004841093e300244f85009801240227e9c0091fa5357e0048d5e80db00240364ac980122b22580c009160101ae004806a806f002401b406f801201ba01cc00900712bde0048af68077002401d4aaf80122aba75fc0091d7d3b660048ed89e3b002478e4daf801236ba698c0091a6133d60048cf498eb002463a40638012018a628c00918a131c60048c70a28702bc0d1912b222603ec80e91419262011289fc16702b60f7a89ec159027544ee15d8296a273057424f513782c206fa58ec595163944d635c842f119144ce35786f098b7132c2628c5aa2630b7c006512f8c42167430f5013840e404c3a84dd58c3e375407b41e9832e1c720f1c1e903c631720a8c5e70c0a07ac89584c506ae0d6c440833702a21d0c48b82b5127544b61cf843d1da944ae0f2833506ad44a61cf837aa24f179c892c0af2229448e3ca88a6a10f209484351219042235a88fc8e111ad447640787baa2370624077511990ae1c7288bc78b1aad44563c084c919e23d52889c3f103da0d6a888c6d30c5d443e2858634a1bb43743a8510d87ce442e1998a8ea21303ac1be50bda17a08ba85fd0bf1495441e14b87bca17b0bd485e4f5583d63d544408cb8a20b2004462510390e209ba880c1a301ed43fe58f8dd6a1fb198c29c50fb885e31a287cc8e111b143de273904aa1eb156c40987baa1e719e4878c5b50f7543be41386d511b905ce0b88173118d43b6174832aa1d7237442d88d8a1d30e840718d58a1cf038c3288d32a1cb114c46e50e380e203ba870c2f3045d437e1d081bb093143760ff837ca1b708bc1be50d991de112446b50d585be435286bcdd7133e282c7fa85470f6507360e681c706a543561698472867b0cf42f589ea935f26444d74845908a11ea6eac1971ba9434e31e8e1ea1a3171c4274f8b87e23e2a867c45507b543361f8835321970aac239428392a20fc4141476b84421daa864c0a91281431e14983e2a18b18ac29c50c39a1a0102860c59d0e9d42fe4438a38a17b0bb43de50bb93220852858c2930f853f6617b846498e70a4c6394e8585320f826edc331070210a40688366963f0fcc7ec4ad38702107c6ed4a3b8fe62312345c91f14761a2a006c913163d002e3248e8480130034005800921622b4a2cbc0af0b2d42e6327862ea06723fc8194f5583d61e047aa50b7845a1d9285ac22d0ed927d64028942899b27d44978043015e1332859c3db05da0a624eec439018e0d9a1fac3f5123e27726cac8f91b2942c64438a4aa15f1c8c75150ad819602bc80b470b8cca1c2a254c4a90a8d42ae4e48368a153121438d50a781a2187a84dc13721361a0a852c6d70cf1428e09b867ca1371ee41f14e678efe399a3bcc77921354286221909f87fa0f6a84ec44311b1426e3f8872b1c79426617583289fbf108c7ef4435886a3c4a84bc8e51b65))) (q (q (ReplayFast.packedGroup 6 0x221c3638c1914122a3c46b88d90b6a207c9064a8f910e222c5c18a8f242240845e4844b1c8d408690883e7176611547234a8f9116221c5c18723181e40ac8ef8331083a22245f68a8f11aa1fbc17b881d23f605ac226818f03162f241c0902117f618bc31a86570ca6137c5a58bdb015e1dcc1aa8cbd0e9d40861c083310e462cb45858ad50bce18e48b1888513521ab44de89c9125230147278b1f06aa0d9433e81e503da02a4108868520412a3e391819323022a3c8fd51818d560cc420e8b2d16162b542258bc9070247c48b1c5e70c723a8c44284ed09d6272472f502b910e116c22c8e47a3f6207446a8a8f8daa3012504c8870d8e303c4458b831832309c8c08a09173a40ac7238a8f0892114c9074a8f910e30643638c0f184e46045048b9d2056391c1f28c89151e222c5c188d711b21fbc413916323f608bc0c88efd06ee2ecc1d19204a0570e9c81588d711b20dd41bb8827032247a2815cc89110e2a3c5fd888b170622245f6841d08b6112422991fb17922ecc41388d504761aac5a591ff2405391e4438c190d8e303c613918114122e744458b8316ce391c20e844908a62f245d9838d1dcb2aac69d8ee49c8f221c4458b8316ce07ac8c08c190d8e303c6138a09173a3224547877111ae23643f7882722c647ec0ff822f032206348d781db06ee296c1f1837f1a6e3a745d94c8988b23792547d1f323ea235c414902a9413221c3b8872311162e0c4448bed066232245fd8e4714122d9c104838303d62a3c1a989b9124e297c121883f0ea1391e8f9888b110e2e0c723902b23f648462268457241f2f241f38bb29c8f20a472388d71766112c902c3e717912826443888917da222c5c18c8917f647cc90288291c8e235c5d9844b14122f22902c88b110e2e0c4448bed205647ec2268457179228245d951f38db2209c46a502b910e23648f986db23f5391e22a8de59052235a504c381083e08ec5a586571d722f6c32284c90b8e282426f91ef0c5928263b887230a2e28044ff8a09149e32ec49587410e9e20fc2394c898ee21c8c31c8e4711b2235420e87ef05ee209c8fd844d08ae2f245d98c8907ce2d2c54b8b671d722f6c27384c90b8e37943a74e478c72179c19887230d56481427684eb13021aac8ff8bdb0c72179c3b88723165a2b54645892714be391c70f8fe11696327475c875116ce0e0c0f5902b1b59391e51b89c91c8e107446b8829104e48368fd86d71809391e1988b2d16162b5472f8f310706391a902c3311d45391e7238b66a3ff18e42f3877109ce13242e382fd1b9146064438c19184e1dc43638c0f0e46222c5c1888917da30843f887c723fe235c46c86ab0b6a20cc17882f505d648145fd91630bce18e48ef8e7d241a139c8c08bdaa41b22244438bed0bce222c5c183e507b62ecc1f38a2317922d2c1db849aa3030cc470e8b4b1d7246045b35205a3de23628ffc887184e30843e38c190fe21b1c607872311162e0c4448bed23fe477c9028bfb23062f6c3299209241647bc46a520b85ee20ca904c6d9240f13ec31652058662107439185e7110a26044e48c8b1e6248145a54c89870218e419880cb015e068c64489bf01ed47fe20e87c70fe21c8c224845317922ecc8869183047647f65b38bdb1c8f3ae45a546c79ba6221c60c872311162e0c4448bed11d21b1c5fd85e723fe10748fe88d50fde0bdc7238cab23f6163c413881d0b52308461387c70ee2481c5ce844908a62f245d98333221a342c5b384bd09922f6c33087990a6d481e3b88723165a2c2c56a8331215a2d2c332871f03762f241c09205149a32ec62c874f09d6397a902cf7d1b9a2d9c901ceb917b542b619885e7019602bc31e8385191227044e38ce512ca27b430186851ba9391e47491fd11aa1fbc20e88870d8e2fec4458b8311122fb4226845b031e061422b8bc923be2ecc756838107ce391c8568b4a98fb31f46444e478bce1c8c332871b0d0a480c5ed84e70c761dcc264874f1c8e3862901c7231c9a2d9c900cd11155547f644391fca3ff221c47488d923fb1b0460251fb9ba60044009800f1495458e6e986ab1112221c5f68bfb0bce3064391837506fa0e9c44f889d07522d9c0248b4b15821dd48b1801717b6143c8fcc53d0a7e160426d46c791d234b46e9864f0d8e18bc46a862d23ef063c65551f59ba6116c22c8d430022004c0078af713e2227c1bc51f38db2236446e88970b6618b28f8cbfb23df1b4460251ed808e09ba8f5c04704d947a617a8fd2a31f03ac3174fd39ba63f4a6c7c3391b1d06a61a181a880cf08d403345978722165a7d8c7c71f6145b645f916c82830d0c0a0423f8be608fa730c389231d38761988e1c90631f3c730482f905e01d441841a9846a06a28c1c77d230541d61c6907480cf22fc0334f558f023d522cbc7810b2d078e01081e298b7008462d5045806641128b6c34300cd050645f8140847f191c11f4f9980623e6270ec3851c392bbe03d8aeea2bf1c948b6510d871a44327c5c38d1f153e863bf8fa09f2f19147cb4a938eea2a4a7a9c4ad1ea52bfe2da8afe9bff1cac6ff50778eee41da6e6c7251b992c7640d915e80ff01fc58e51e790421db2845c39f21153e8e1768fa2a34316ac8d0513b83b244ea595c09d1655479629e85a50a8127866e98011001e004c4f04a839ba6004400780131505) (ReplayFast.packedGroup 6 0x204c40a800e9ba7374c8b751619ba6458284bcdd3212d00266e980088823374c20850099ba640226afcdd31abd2c066e98b008023374c008400f9ba6003a009cdd300253ade6e98eb69e3b374c78e4daf9ba636ba698cdd31a6136ce6e98db299eb374c67a4c759ba631d2024cdd30091012e6e9804a9957374c65540639ba6018a628cdd318a131c66e98c70a507221c6138b4b17b62f245b3866722454a062f485eb192d49fe6e983db07ba0a340988062a4fb13f43b34e2d9ba63f4c0078013002200ec3b34699874a38b234acdd30d321a54031527b86ea03fc1be52799276047c4a35277858e07ea93ac3a51f1d028e1c780a2a0af374c00990569d57374c36a86d71d5549ce614842b178949c631580f087ff1c6c38f8583017909166e983fe83cf1bc40f38244a3ef374c3c6853b0a6e199c02451199ba631443de505b8c5a18d432a80eca027374c0318c750aa219e242ac85522313c8e6e9801320b5354e6e983790ed247dc3b249db8b5e167e3418cd90cf211ae0ad918086d3064c791417b9aa641720a6c38304121dd439181eb0e8a293452b8cbb18b226744de91af0eaa0d941b4901304860d4c1ab859f02f60ab4235814d1286276a937c2f5045949b600b801509b601840fd526b919249a671a91aea3731fdc8dc8d5aa4cf1a54340526588562322931c7c10f760bc414b4e21860e3882042cdd30022003c0098084a4c30bbc14b4dfd94be2a943fb8dfca4bf08243bd8754a2470ed447f91228abf16ac25c855ea4bb00642ac8298a4b7374c2aa80630d2604ac33e49418f1e1d92053cc671226029c0908940998b1e44662525981d20df292bc82d11b946060c49180a4ab1ad461c525382620f82928c79723d5493e0c9818b0cf949364819170a11f0c9479d4a919bae24ec4a1898b1522423a4cfcff5133e375a925c81d11a949263cb887ca48f0c5c43c4ebf9ba621d443983230bb63afc67a88bca48b039c0355243831e027a920c7c50b7221ca816d02d1ba6097c024523f87723caa830c5a320c138ae21883391c5548f6218833906d548ee06c806aa473226c44a8716a46f04d4765806aa46b0e8c919c19103260dda918c2b9064d48be10f8db8a4471e1c911522d8ca64682915c0e7026a027a909c4c9242548a61158764a44f10c4912c9eb1542232a911c1930eca1d8c2d88d42a11b075c84681fca4430b1c1ed4c6b9ba615742aa81310272018c635806ca43f20048d3521d87460dd290dc22703b948662ae8508a42f374c3c985dd0cc240cc38b83b7076a0124824853f096a00aa90ac4c909ce484e3b98ea49b8b179c31d8dc4a4231e4c3308536a41f222c4438b82a41b2db419c8b6aa41315f42b04df1870237c2902c1eb16a5480e1c0838d16a147d60c7845ca3e31a0c33c815b027547be02e86a8a303027409d51019ba623648fb88d49f3330545e98ce98efa13243228ce89ce71dcc3b88bd693e3374c00789f094130bbc3e149738e463a4a363c0dd004e046a290c5210a4e16320a8c889110e222c60c8bed17062b545858b2d0e461b1c6078a0911ce225c613877102a230147398bdb0c8a13242e3897317f618b426f91a10a2e19e45008685149e33947888ce7197240e430487d30fa2317e2f481e518bd39ce44388890d8e28244738c1902a2225444b88eb184e301476c8e5f111614dc2a08e730b5612e4287862f230219f40c4809d23f600947cc805f00c204ec20d91009f3306248fd809d0ac220a446e8f9908aa1fb402e813aa303225c317888711d62f244738c0f11162e0c4448bed0afa1aa42b0805d0fda3e6446788290f7244fc8fd8bb301d603841f3833323be2d2c1c0841f1fc93e6646e87bd031e0bbc8fd4e7389be30643b88bc9181e2e0c5f686830cf21a147a3815b0d52162c73985b324121eec5fd8c210fe21f1c7288ea514b613146728f989ce739cc31784f7031202748fd813b004a440622a90af851e0f6a739c4df18321dc43918bfb0a1e12947cc8a21197639443a78e7318413e6631c85e7007a1dc43918b2d16162b546e78e0f1d7640e45a580b118b6011c5b38309071a09244ca8cbb145a1d5430d8ccd0d623e6276ccc5d0d0619e40ad85830d5131762d18579065d25ce31c85e70ee21c8c27384c90b8e145c6738a0113fe1a143448687149e339433c87450c0a150c0f281ed015225cc62e4e5f882e1a0c33c815b0b0e1aa26bbc4c51cbd054644388e711d6225c44c889511a247bc0a84923a06e3942422c6470346248c6e741518d56221c61387711792303c391888b170622245f68bfb0c7247fc5ed8ed9018206447f08a2f146628dc5188a4f19ca34dc4938967125629148a29021169642bc0a88d77032e07040af86f502aa0f742ff8bb30e820f9c42250af87020e345ce8b6706ea011c10f8df523f535de0a880a11e56046c5b3803d1aed05460c88bfb0c72179c5968b0b15aa180c302912b22261a1c2628c0502a2375c36a8b67121e47ec04480f32057087c1ba5021815e0e3c8804ed9910e22245f68c0f184e1aac5e48b2d16162b544458b8306ee0a0c8ef4e478382070c0ae8047022d2a3e6e982931db110a60b1841a85070e0419886390bce1dc439190af110a26044f5916309da13ac4de8a5f145e107c21384291fc2251c03480cf193a245c4d391af03ca1fc414183529413)) (q (ReplayFast.packedGroup 6 0x307c6b98c249f6305648c0435d9f6230b20fbc09b10f21e5c47b86df0c620dbc8c0805d02b207dc1ae9342a6c701c422588d1239f22f4447841302b2473c26d4779882e1a049b18778a66f179c733409b81364cda3bcc4170d0219e43bc807126ba1aac20e84bd0ede30ac9b3c78d26a51de6038935d08b21b44615878d0f322ecc6108bed1832309c5ce8b6717f60ce42f38778a6cb4d5c3b6536380e24d743c98c2aa6c318c49afc09d16564cdc08d535d89b2137400b8ab2a6b714b42c084dca6b3160443c53578a3e12d426c53519bd21dbc98c879526a14d263138508a0d341a4444884d20d14c8e0dc8062a57b0a3c0ee51ad88aa115c0085069a64641a400c841d097a1dbc26d841709b2017c03084010a5e14c428f867903264af40088d43051e115458493490f321e4c9aa888f23594d5635593539bd24d4661788c7269f2a8c528934d8e824d2e61087c7184d4d260c98011089e115421f828f1a861aac00a8c2b111e009c0ee81fd04ba1e5c9a480f3022e2fac5c08c2d178e2fe45cd8b490bce0cc473153498d7a1a0448583d511794d1e1ea86809f6330945b28c1f1f622f1a9a2cc1518263ec45e0534396422ec29a0c2f705de1ef2991c01909b6105c02f9322a67f240c43c533d8e8a4cee5268cdb118e30b2738c7411a16295c19c892b17122e4c5a88e71166d4c8e99193398326062c33d5323802a4c8a99bc15702754cd65908bb28c7f2f645fc863f181941a68349333911a4cc64448c2aa65f045c08c815d004d4cb63958750a6572ebc5e28b7f181608ec5a3532997d2179c5fb5327974e179c5d253258a5e147c3165069a0d201cc20b80150032136c02f932382761a0233fc6d50cfd4c7e20b8680a0d341a4444931ea6432a8c4634e01954638cc5ed8bfb1842380460c531f909a41a298dcde9263e3c7e78f8c1ea0d341a400c931b0f26136298dd06900321dbc26d841709b201843c4879726354c7e49688c4a6371004340867907b21aac36a931b03ba07f498ec88f18554c6e20e81ff185a305c9358801183d4c1e193890710f141a6983888920d14c3e5ed930f184d4c665858b2d18322d9c5ce8b83029b0cc40a65317985e2fec3578c0ea62330a45fb86af18154c3e6178bfb1842303c60c8dfd20ed41a6983906900321dbc26d841709b201842c0851f0f1a1e64988930ea62b309c6178bfb1842303c3e38741262735948e9531188021a041ec9311111607f2988c6ab03ba07fc4438c2f184239dc60c530f880220bc2db530d97f21abc606530b863e0b32983c84d260d4c266b28740a60f41a400c84bd09b6105c26c805f0a5e14c400a841d0cf21a0436786bf07aa30c45f58c2b111e22f4013902912161234243843d02364c165a4930719ca344c5fc506980321b54982906911121b5459fc4170cf1190659f9309167a19045f153098c7218f45a04b3f97e62f7c3238b3ea60b19e42a69302a0d34c141ea9068a60b4c1436a86790b5e2352983c9c117362d247988bf8a60b1b54221845300e6006400a890d0cf215342d585a3082e135c83486590c5a2244307853107b204c438c80f300c6020c08b83bd04c209741665303911a136a980c40700c54bfe098816307c14bf664b8364a5f7018c2aa8b00a5f31ef43ec8f1d048a494a97bc18f03120f8a97ac2f308c94bce0c4809d01e54bc63e387251a15145e27385e70a2e33444d4441980be018420c52ef840e200c3a84a35802228d24bec90312f9248e3958922a5db0c6422284a0a5d70c943c5826c98bf32e481c860918be1802974cc7508161a743488035087a04dc24d849f074206fa973c813102a27c2972c4cf0a7615e425d4d978bba365a861c1a10346430a951c4ff25454b8e20b853aa5c31b6c36c8fd2a5bf036c1e052dd9efa1f1c7d552db831a0f8c1b482bd05314b6607192d787420dea88fc81f223d4b5622c845b00254b4e10f837aa59b0e94966527d8f2249f2968d2af0ed9039622d80e506f949f6415927ca59f18ac1be52cd88b6037c1bd52cb8aba1eea964c5050075442622d9108a58f0e9402681129d6f141c75b844f08a2478a962d1e90ed14b0e21e83dca58333d445e52bf85d221e251ac00f002628d295ec5b503260bdc00852bb81d218d295cc825104627c295bc819103627c295ac87b10e60b14193498b931624ea959c6db01d61d8431a40ad815a0fb2958c55d24c50e661cc8ed4a55f141428392ad801e00ea955c15f01052a26009800f00222a22954c943125e0112195c26d04d60b0419552a7873240aa952c76504563602951c7910ecd4a862d28508a53f08ac22c8374a53b20ac41689f0a4b7013433481168e2b045c088815503821c5446a4d4b8d86496a643cd4b0ded0fd664380cb1c8a38743448687204207b41fa529b8bce3a8a94cc3b50936127418f816100c527d640389f4a52f1e2c8a9486590da219416652958cfa19e4098855500c534ee2398d3b06a54a4e1d483a700913c6e2028f1a9a5b238c6964dc78e42371c38b52919bbe0fb273bc8011cee2bc2738c3091ce1344655587231a213dce3b28f730ed10a461488010a51f1e44284528d905a235a945c86b0e350fee1fd83f900c54a26203840500c5462e21e8374856b0ad48c550cb8562432a19dc38706760804842528785120f6a942c8d711b20bc42da800ea2df) (ReplayFast.packedGroup 6 0x449bb53af97f62e0c5ce8f3116954eb6368862ca75700ac04253a9a6820a349d3c7bd0f82156c41b53a5831e27c29d1c6710f7616d441b5069802e157483453a18d26018a9b4c1930d9e350c00982f70ed94cf65f685e717f54b565f58bb1183e2fe460b8b810bce386439583330a9539be0398e6ea0ef30845ed8bfb183241dc6134485890a121c38f50ad97d62fe45cd8b81215a2d2295fc5b5002507de0fb8085257e19c49d081930c1a00ac00c8aff00254afe042860d25a92a5e1f38a9683ef021430681f69ce30bdc95f4e6f80ea119a54bcbb3173a2f2460c8c27152e2d9a469c76d1bd122e6039818b1d4e1a0a0fbc0850b0e12f420b935726b600ac26e80170a5e14c40fb8e710d06221c3b788b903261aac3488c7511a6004c23185b5125a223c9b4492d86464d92469c69d0d2231d43b782f705e60ba43b688d30f3a1aac17b82f30eda37a417482ef083a24b422f8cf5059a077c99e492d8d562fac17b82f3032601d436f876d1bd20ba420e8445038218c434c836f04ca223c0ef932b185a24b473748d3915621e245cc1930d2231d434288d30da21b540098d4305de0ba43b68de911720b340ef888718621d149b3ca5512522fac70c8bf89ce302142c384dd0a6214bc015935b26ae105c25e8e7127461aac20e876f18561e4c9b35345a68a2d7a9d1c08525ab105c015801720d307dc3414e71802e07dc20e876f0d06064c46888d30da21b543608d4300264b54354876d05d2112c079816502c237a443c8113269630ac3cc8bb3184e2fb45fd85e71ce11346527934c83ef056c0c5813a810b4ea444693a9249e02149d293a3273a07dc83493a709a2292a82bc06f20ad4e9e6a393a6a74b4ea483481f7010a323c8c6806d249e4e929d4c08503ee105c9d3c7c107b21a0299cc7930f1a20da79bcf37001d02169d1906903ee4ce492793a71122182c814808527522bfc007408588ce118c33c855b1a8602144f88a3506f20e7c8548140a7534e8c83481f72672493c9d484d1274b01bc9d253a99a8e1a0409d805d24c54e9e9d1906903ee4ce49278c4f001e4e964449056a7474d040fb4af995f22a8a99cc41726724e849d18aff0cf14e8e20b936ca7430bdc3dd539f9c6a4412436cc8f10da19e29cec00f0b5a46129cdcc21173a30647488b66a73318d4316865716554e5e41a91e2a72b4e345f750a9890e42a2998c62f266218b29c9cbb1185a45b45c0539197622e0419983cea71f2ecc617916d17054e365ee863b17f94e2e11d8b4aa71330b460f8bd917f2305c88284e7270f38d46ff538586660f9c1e7538397d62ec460f8bf9182e2e0419985e70e563d5c882538182260dbc08d537f80ea11729bec801119521b675384b700dd07de0fb888d10d94dee9028b6ca6f3139c75253778d9e004c0078af6a6df22449a1533181d24c7e280803aa60b147c25a8508a24f02740774b3f9842200460c486da66207da23ec52d0b02177a0fbc41703ee2cfc990889503ee105c59f867926422344447931f267241a420e84bd10da2fac893843d08fa23ec24690290d0204e4781936f00261b3c9798c31260a04542978668a6df1364564852f15ed449e33c932111a24ce448586bf267521b60fb8417167e19e499088d10d56223c98f933920d223e442d886d11ee11949b780130d021b3c1ec83d502623c0c0e09029224e133c3cb806326eb07e4166512798624d5c3b78669224e37a46168c1717d6307c5ec8bf910023dfa9b8c5e71cf9449e3c5876d009a0dcc0898beb17b22d945fc8b491eba449a9b7c41709b214bc3408139268f2bdc5645321a68e22f259fd31f03ee105c99c935720d2107425e876f264230ac9b78b3f0d564dc49ba80130b6a4d4c85ac78f21694dd635584bd0ede4d9c26c5371a64230ac59f8417267212f43b7937100261b3c35f9362a6e719145f95371882e13643c687990d0204e444e803721c14dbe0fb931f18560f0c20b933926b612f43c987950f0e136426e801300c219e42da889510f20c9c21e888b26314cee0079056a643105c99c8c4d23f54c7e0fb83c3082e4ce49ab841d097a1dbc03a82f705e610fc22a82e9089e1a0433c83d50d564c7c44788bd110e40a43b68de926d635cc35593570ede23dc36f9321018200bc66a86310a5e13742b18b2917d630b460f8b9b178e305c1989105267639dc7bc8aa31062083c7d389b721fd4dae5cd8381178d4c86616932126a3270c6f18b9aa63f4d6c9ab84bd0d561dbc98f936b0eda222c9a8536b9ece35ca98fc879112a30aa0fbc41726724d6c25e81f726e24dbc231931f26ba2acc297936b0cf21aac2da9373111e221c9b4c41d0ede4d0c3c8936888fb121c23e88bca6e723e49b2847f11794dbe20b933926dd4dc620b9339097a1dbc9b8931f26ba2acc33c86cf0d7e30ac3c99362a6e3105c9b7cc4d26db1a04559c013001e2acc26d536398421c9498a536186661de6273929a83ef4d6c9ab841720d201d403882f705e60ba4340867926ba14bc298877926c607dc222936526d61b7c4439360a6d723ec45e84810e414d863b6879d26c2223c45e927708fa09929b0c487091a4d829b2c8f910f107de3bc888700e2105c83486810ef219e49b1845f26ba14bc35582e905e60bdc03a935b26ae107425e876f03ee4d949b4cde91ae730b44638aa314a2))))) (q (q (q (ReplayFast.packedGroup 6 0x398e8f18d7396122aba078cc2b276a03c4039823d1d4e15549814709976230b45fc8beb17362f1c5a485e70672398a078c0f1185622343844099813200da384d3b5082e1c2433c41bd883e2ee2078cc2b276a03c404284bd0ede4f4c35581bd0d821afc35e8ea70d0222349f1879d1bd246d46168d73173610c45d853e389b21e4486ec88f272506f661593b527a61aac0788085097a1dbc0de879b0f3a14c444684db082e017c340918127c637a46168d7303ee230c5d88aa3086238cc5cd90dd182d4f8e09d888d0d561b543689355111e46d4936888f27c6239418c88bd11ae0f9417a82650766477c5fc8beb17024f9670e8b48a7c72e045688b071652303460b91df17f22fac6128283178d06f6615888d037a30ac26c879127c3223c9a141bd98564ed49e980f1010a1b543688ea70d02223498284db09b22acc030879122b220b40de8b09053a0be4115888f241a2e0460f8b6517f22fac99b8c24a7bf1eec17887c0a7b74f5c3fb8b99159e2eba9ebcbab159e2e52384c02b09b6105c02f80610e11389e4148e26a7ab2fec5f68b831a262d2a9dbc1f103b94dbe0388837120d4d464149323850e1ef296fc13500d546d68da9127843e0dd41be83a5224d4afe41682210ed945be46e916f0cf149ee9b58b80a39f179c685516f8b5e3a9a856c79727a928d64e883ca81e303c49da90ad111a136c20b805f0cf21a0411e87bb22de2b7a0e1cba108562e1a078d3b3038603c48568a35047a155420b8d47276e14bc9b790578366453a51ad0ad146a20548b788130022415a51ac1c301e242b43dd8555082e351c9db860b112214b45d88a35164143667e083cc946b240c8a787832645278614887bc83874ecc85681c3276e1e5c02f80610af64f0c384c68115be005493141c381e242b404281c30a5a1e24384823d082e224430789e110b628d43619342946b4f249a149e1847a155403889070cfa0644361809f21b24c1a483c12b026a436403147098e121fbc40a916f102647a49738a351e462784541837d234e2c62384c7bb0f7a156c2aa8417052222443078415267601b4172828710f2018c483812f0cfa1c240b4511d86fa0dd496f8036a14b38d4734481d8cf24f6c34041c39a8e44743d040f1a76642b4408808501e223bc46b40f1a14a0214856881d0a5e147c9d6852d257e1e5c29888110f7643ac20b86d70cee22443078415077a070c8bc816901e24bec04f8fe31471070e1de81970386045c0608bb116ca2e6c5e38b81083e0e1c569935113cd43667f1806aa14b021485691cf103a14bc29692bf0f2e313c40890d921d6235c36b8ac50f7a105c33b88910c1e105493d92fb1fc60a1c85e90a4a4f701740b48fa324f6070a9b6cbfb183237245ed520d9d5a48328e7c7892242351c56250db86ee0dd401b822513e142b69b6808518564ed49e993d70a5e14b444684db082e017c3409181031a436c47b86bd0e4222f48e781bb111e123c1bb8c2d17622e6c21890aca7bb10c45c650db98564ed49e993d70a5e223426d84170d02017c3c4936d1bd21e5c28f86ab010a436c61693dd111e2e045688b0716522ec45b28c0d1736305c5fc8beb1d5a0e0c2189162a7bb460431850dba76a223420b868109b6017c56f8015031a460431886df00ea436a9edc18d01354f664478b20a7af30ac9eac88d09b14f4e33c888d082d4cfe40d831d267d4f46115837ca79f460434053cd981a2d243238beaa7972ecc2188b9ca79314bc2968716a78f2ecc60c8c21173a200462453c5975a4dec3928744a787351c26b85870cf14f065d9842517914efe4008e68a77b2eb42128bc2a77707ac5c1536d810a30ac9da888d21d6447c20b86d70daa4db29dac69700554eae18e8878a6ab003c09d52bf8d8223b438b92678d1a00aa8dacfd3214b27c41be481d810a46d46a384d709b21e8402f85810b0e499c62690a50276003c40f831b103a21e28dac81711ae20764708c2a83ef07dc3fb87f3182507de60a880118390216042860d03ee4eac95f88b9096a12dc40e80850b0e12f43b784dd26b61e4c3cc878d236a20bc9aa805d110e1aa49dd844f27694eee00993b98d7e16da9dacc2f1bd2134452d939aa6ab107463a806302624d5434151b58032115422191b5065a1a0c0ad83d907aa018c166888b03f14ece2c3860d09b54da617782e905993a162278e84903b07dc9d592bf010a207434b8c2aa57f12dc3e09341186e0f643418193257d2076042858709ba14bc9ad881d275612d425b81f70d0a12f43b788b918561a449b493b5105e4ecc9c093b9087e004c36785b6a77331d4202846505de18b433983e0a767113c9d99380a76b4eb49c053698ede4da49c0cc311f2b4d9c60f8f9518494da69b4862ca43f1d045278a7d1096309a8dac4550daa004a40ec81d0c1a021240ed3ab096e07dc0428c2b18ea2074432c28d0f81207661581f7010a31d4202869d0d22161c26e87970f1214c4297935b275612d425b80191172207421f892d0026223c2da81f90d060f64432481d903a487c9da84650032005c22881c1111e009c9c083c12369487e2278c2d183e2d9460b8b9b243e2f1a432c865059a39c442f85b70025207622a845700261b5440e85b6a757021430693aaa76f1e5c26b48b9832622e29dad3b308ca063c0c98632a767114431686cf2763) (q (ReplayFast.packedGroup 6 0x183a296cfc5230a08f429686d5149642bc008452d9f8a08f425e876f0a5a135477e83db051e00442d885b50d9e1afc3b68de9262913567e284d489af135c0788d47048e43ee44484169ae7091c296c7932835135e12380f1010a221c26b8d730cf1135e04280f11dda470426ad1851495091e12380f1010a135426b8d470af614b2856c4010cee50a226bc24701e20214776824701e2021426b8d738af649fa296cd470cee50a41f1828d0526018c0b18a390a5a4e726a3c68107ae1f02296c191013d135612380f1252a0a3433e81370cf2156c04283db191e0b1c51c8d5f161a0042123c4d5185642b461580f11a8e3f1411e86ab09aa091c2968d73284e021425e876f27564c0c45e83db1dfa158c61688f911ee07d495e858f0d9e2b445838b291702307c5b28bc7182e50c473b81eb040e0fcc1f890fb26354eae35584bd07ca0ff46168b81183e2d94a178c169a8f03c46b980851a8d1356123879d0a5a03c46b99427010a351c3558fc5047a30ac26a888d117a0f6c77e8beb00524af436786bf185a242c6dc8b9b182e2e0460f8bf9066245be2f38f7889ab03c40429427048e35cc2968d471f8a1a0409880150f3608f4615840500c6135401383fd07ae0f94355851f0a6214bc417879d22de070498393050d9e18c40088b2b04323cac12e92bca60f086c1ba825d03b945be00a80270d561afc35e8011236a086497982f904c24cbc0419304a14307dc4614d478c1e0a241ed8405185514b66b980f1010a4fb409b90a10a5a1e5c6a38c4d0022207c147821906360be2296d0a101e24fb409b8d73048e509c04287a10a5a45bc36a9307223e0042983d3ed02620f0c25e8eab103e0a3c1ed930708360c5c17c822526314c1e40f88ef275545be042916ea14303c49f68131026e35cc00a8247284e02143ce879b0a5e14c428f93ad22de1aac36a86c100220a3c1ed83e51856101485080630382135401391b5260b4bcc5c0811317d62e6c9f28bf89ae703c44368fc509ad213635586cf0d7e4fec616460f8cf219f42bd813100c50d765cb842b1785091e0788085048e3cd4843835d052a0044305c13707c5135e8c28a3886bb091c078908706ba28e409c9185273a105c0c8860f013d0d766478a38848f0d743c484d9111a03c41ae87892786351c11e876f284e1e2c26c9185010a213451c84d700c207f4a1b86bf103201d42c093070d9e16c46a3823d230a0134a1a8e0b03fe3bf4305860f01e6091c08b848f0225091e5cd8bf917022d945ec8b49066207ac1c1803f0196091a426c7891a8e461462688170da24c146b98eaa86bb21341ae4ef99c2a1fcc77c54358b6216d43b6435d81e2509c04284bd09b6136420b935700c21e448c2823d0cf207f4a1a8a39286e16d4615876d1dfa0ff41ae5437a57a089c00854358daa28e495e875d1cc541de14481dc9ae339ac6b89076a867236446b86d5161a20caa18cc2d16ca2e0460b8c1f280250be0f58f5d100238bc8c9424f849e0be29ddd3bb16cd50b6036806f00d64e5a939d27317313cfe4818f3ea8572f042158b94a8530a541f15307a60e1e8aa13c88b2639509600882252579508e09b86c30cf54af695e8010a7132e6c5e3842b27115086200806f19bf1eec9ef883681e303c44438cdea7ff4ffc0774acb80ea2b2aa0ccc19184e2d9c5e48b9d279f1fdc8d34cdf81e2222466f4e3984560dd266fccdf01e213643cc9421266a508407884d90f1a1e643c984db00be105c0158cdf010a50649e78e39185d4f3e1d193cea83303c426c878d0f321e4c29784db00be105c9ad802b19be0214729876f283238d46175419a8324f3e9e78376a843222c078541f91862a8c51286049c7348345d98c19184e2d9c5c18b9d279608243fb8c49070638e2729d3df21e6394aa0cc8a30752371a66fc0f12832337ca0ec78d2837222426c5419910e03c266fc0f11112337a5afcb5f17822aac5bd443383d610cc5554cdf810a03c478c84bd0ede136c26c805f00c21e4c3cc8cdf11d6222c46c88d708321b5c84c849b093e0edc0df541791162fb46078c1916ce2fec5c1872303d64dce2f386391d35337e5d9888b18322d9c5e48b830e4607ac66f8aaaa69b37a49a58c19184e2d9c5e48c21269a0c243f88a4f14fa212a7c3cf87179e4dcc5ef4a97952e2f2278cc8e91e314f1e3fb8e689d6b082475a4e6b98322fec6138c0f1cd62f6a9cdc6bd0cf13fc651e8ff1118538d69cd8e35278d50560659062a77f301c5d493bf177d504e43784a0a8232e8c2128bb6a7f718fc60b8c1f17b22fac5fc88010e563dfa0d4c1a917014ef646393fb2779503e7e989f106f54fee400940495cf2b9c9fd8baca81b2ebc8b68b7ea8172eb48b68b7ca813027401b540799a22a12805d00b176950165d5842517814ffe0c893fea80710ac5d05401a61a30b29ffc1890cf5403e8078beea7fb4f6c46153fb9c2a2eba879c55b21e54fe614393f7862a0b329fac29103b94fce01b8039225143c62ad90f09fe33fc45e2536f80e64dbc369867ca7e34fbc361936f0cf94fbe2ad86bf0cf14fb633e86810daa3a9a1e5c3cb139e27fa157c84f055e21229f5cbf917d618f45a44f2582b23c929f4c25509314f9e112837ca273058c89c53e38936127c1d98ee69317262c0f753d3978a107c5cc41bd837a2e329dac3391735) (ReplayFast.packedGroup 6 0x223c96a414d829a2e6a269c0f1048e19c425e8c3721e24f7c3f78fed26b2004c25b84d289af498c02e8ac5101e223c24f84dd004e14bc2988797022608bc1be870889a71b5c3558685185a230c5518a25181a2fac75d8bf8896f183412340f1848e0214078858709b619cc8068694848f091c25b84d3110e135c33c4adfa61e2e0a26bc4d7048e12dc26a84d3002e021425e876f1ae24c149f686d715be44f402e8155272a1e643c6934d11d6127c84c88d6a72b4fb456f805f26c7222426e53059ae2135c12384b709aa134c9b18889272a4c143cc93e591164cd29cac88926c612dc00b935b260a14bc3408adf02aa2254390530580e24c129b1c4bd0ede3fb49b193598d9e1b4c00952878b6a20d27f6c6bf0d86004a6b8cfed048e12dc11e84d709aa134c04284bd0ede4e5494386d50da2004c44493590f321e3c6b85359897a1dbc9f2879f26a72254946530f97b62fb45b38c0f0b2e2d2a943d3951fda091c25b8681026208f426b86ab09aa134c04284bd0ede4a1c444930f0f321e3c9a983a720554d4e617934b26a64d64939530f80ea1b7c82884b5002e12f43b7930f27cb1e349a6530f89ba0134030889b113a222c31880270836046c1ed80ed05da0dd2943c4b7047a004c367930f0d5612dc11e80130b6a1b3c34081311112414400c8017250e226c44e888b06ee0dd401393ff045e046c3c6804ca72b3fb412384b70d0204c411e84d709aa134c04284bd0ede4e5436a86d111d6004c945928d11124ef43cc8d719f0e35c29dec01903f21e7c267921ca72b3fb412384b7047a135c26a84d3010a4e549de8895113a2fd41fd84cf278b30bc9e1d34b184e4d666108bdb17da4d6460753bd80261b3c9d5530f8f321e3c98753ab897a1dbc9b15287896a006485a9286a6872fa45fb8b991c3a2d1a945c3f707562fd27f6c247096e135404284d31e32135c35584bd0ede3fb43c7860e9fdb30bc9a586ab097a1dbc9078fed149a336c6108e15184d3fb656d8fc916c12fd61ed82e509352d165ea8b6117ea2df45f38b450bce3fb48925287897a1dbc307521d87f64a1c0314e01863a127a26bc247096e135c2698793002e4e547004fc5a6e22c845518a512789380626e805f15be1a0226bc4d3110e134c3c9939509ba018412384b7047a4d0c34081311c02021490e8fc50d9e004c44a888b09ae4a2a7e2c7950dbe01d444a8fc4a43b38042698787048e12dc9ca823d26861e5400c935b0786021425e88ff111648743678013063a227443c91e906ea4c6290ec3c30dbe01d4117921d26314e5644484d2a6871b546b980129c03134c443824709a6380425b86c30f262224982d35d0d013fb631d863d1675380612386c30d7e004c26988fd096e1a0409884d7010a3c649ef87870d7a1e4c35584bd0ede3fb4383888909ba0184700888b2517106c1ed4e019bd223f418e928b10f24e543f78e0111854a2e47e831d0376222c43c87ef185e230c5518a2527a93fb647e888926b6226c390452d9186200429644d3848e12dc26986789acb297c7f64ab3873e4fa46dc48cda5161c62269c247096a12dc00b80850d56134c6158681047a135440e8adf227a055445e888d111e4d7429785312686359436a86d111ca233455993ab0eda08ac98253ab8f3a46d4982d30517022ec41f38bc69acb12f411e868126ba35949a1c8e111ee1e5c9a1538397d6179c5fc41a997624e0c0d48b64a6e34ef4461531589ce18ec9b844d3848e12dc34081311856223c00b888d004e08f435584b50032021426986d50da21b04009911f275620b48ac92bf0eda41443d181f905da0b9c115852f0a62133c982931500c54eae88f879b0f3a133c0318405062622f4466824ea6b31c943f9918289a7091c25b84d509a642ce25e8d658d561dbc49b4b058532158e17682f10ed9134e123856300c212dc615888d26b6135411e84b500320214269878b160a359440d876d05ce22b443c4d6587fa22b47e24b05917a216c859876c8ac7091c25b8c2b111a135435584bd0ede13742b18937985a213660f8c250f8e2c122b1c78909a7091c25b86811856223c26a823d0d561294042876f1bd235942b184cf09a61e8411a893707fa213400982cf26b22b445838b29183e30b460b8bd917d62e045e38c0d1002191473b88c315462a845538a51149232e4418914503ca24ec4c88917067a084a9acc6bd224e4e246164937848e359426984cf0ac612dc26a8c2b1bd2223c35584a5010a1dbc45e88f911ee0f6c1388ad11652307c6168c1717b22fac5c08bc7181a2004322883d11862a8c5508aa714a229a452488310f66451449b4d65848e12dc615888f09aa1aac25e888d09ba1e5c6168c1f182e2d945c0880103d6230c6b2905ca69f4afc3d1531587ca0b32582cc1f184a2c1456d530387f24a1e14293f6a3832e6c2158bc6a1f7087c17c4dc98bce3722127c285049e0b327e2c013064e21b226bc2e509ad3ac614283da90db169c2da88788a5b2f0c6be8b9689af0a14178935900c5135611e90f327be004a123c24709aa43ec33c44d5848e221c078852d09ae3f1411e8247284e021426a886d0daa00446b9941d112a50cc44482c709b21e640fe4d7391ce3ac2436c24709ae507435584bd0ede35cc307cde9185e07dc9a788c28a5b135c12380f1010a221c296886d250e))) (q (q (ReplayFast.packedGroup 6 0x223c5c083c31e66144441d8617181a053464a9300829b2d947ae81eb178e2fac60b8b2915a22e6c8e0814d04120cc48d39147099620244e089c71a6e29241ab8f8b0bfe17f40f34f338d56185ca008f33010a514c9f088f919ea223c45e8b2118ea1a363468bb0a7c31aac30b9401010a4d149f0946593be1014146918714723bb47f18c9507c204dc7ec52cb9abe4b2c51c4c9588a2113c99d855b102632543df5463a1ba4ceaa30c1390d2a343c1f186d30526003aa2fc4011dda15541fd468da8ba1a322e5c05918ce28742e54e0d901213b43a745cb9872172c706545d887e110499d4f339026174c27d8f32a8b7113c99d46f79872172c0cd86f6a68b15749a2545980860922a2bc3fb24fd01f603d807d08f13c8e0078f22a8ab164c3a754538fae15542ec869b0b1905ce37a86f102e6250c50b85cb099615bc3a05301a4fe3c6c980451f9e3a147aa28cf1b18e939263ec80851c91513e103880b235d51362ba8740a517018c0dc928a9c931f642aa868f0b19277e63a92948c2f1f5c34888f70bba22f490f871702be198c33e86790302155467a80828b3b15542c6422f8ede12f4724822e8b373efc0d086fa8877166c25443c78b3a00cc0bf8069128e277c4fd843b0c2e13bc4c084ad078e1eca30bc59d0c2e12bc277544b920606ec6cb544987fa22f26e5cdcb06ad511e1f98474a88b198ca21c18128830554041543f8bba193438b50fd95e237fc0ff84df06ea0df41e0810321f950f607484f7007550ee361867ca873150c3d4543394da2a929dfd3711cd24efc3578bbaa8630314822541d8e5a1d3a2cac5950b3a29fc7198dfe8be3001c2f853a7a17a507411293a68a5318d4294862ea85f04bc33e4e8793a62a8c1e688c504e23a1aa0ec1db217932f665e8354a8370fec9615417918e230c93987f728554ffe9838a38a7f70df41ba83a127fd31561fc8c54a383470461653f78ac246129f6c13108354fa633b84bb00d94e769ce8c8ea77b1b5492553ab88a2113c00853a187c60be409b8010a72b4d040c9933aa703157425d87bb0b66337a9b1c401052a07742ad87bd05ea20da9adc4df269b38cc078534589ee12ea992c67d0cf204c42a88062a61f137c728530586fe0dd234ac139191e40341ee86830d2a43c40b3857d0d514b5e09b9247a01a491a945d0f1243d41de1fc8efd20ed491e00483dca43f1c74299871a9883310403751efa1e24a52887c50b0c593c1e9a08f06a1e31a3c9d050dda682392a859d1a10c69392e40a8a8e9c6b004c4f8910e9c0310f496b4c37887e3802306c557002514c603091ee8a3f1e0c03144ab858e106a123c68302720a24142803b0a02135a078cc171bfe307a042c2470b0e08bc042860d0a61021611780f1048e161c3428085097a1dbc2558ef521d630ac348869709ba4c949c044d7802604dc34144ab845e091c61586970b0e13743c8878921ba091c61586970d2231d411780f10b0e1a1425e876f0956105c26e88650a5e1e243169380896f2944522424f8c5a1944745422f845e221c12380f1045e021461e84b7082e091c2c384db01e208bc34186910d3a005c26e852f09561a1425e876f049e18b409d8c3100e6135c66f8f9489af12dc20b82470b0e136c078822f0d06005c34e824f02760604038869109561374297862d230231d400c8685010a147c61b8c6110be0af4a0084d68a3f12f44478c3125a9093e25b8417048e161c26d80f1045e1a0c63a935b095602142028865026e147c3ce882f0b6e004c189824e8a3f12dc123858701e208bc34884dd0a5e12ac34284bd0f2e223c3168c310a3d05365838b29182e05345b2451fa6ce134660b8b651c962e02117c4b701e20214615822f1e32397a117c4d1096e091c2c384dd18561e6428f84db0032005c297935b082e03c4042876f1cbe1a0c3499181027601cc038818119be08bc38f88a3185e0dec71a44d1896e091c2c384dd18561e6428f84db26b6105c25580f1010a12f43b78e5f0d061a4c09b806310ca20bc2db8013050a1344480928b27791346417934b1bd230bc26881f7268a296c3a881ff05f20bec90f509995da402a48ac91500c53f165f185c717991c3e387849e99471c8c4a64c91807600dc319468d87f60a3477681f906460fec16645318f1a137228fc79309b903c607882470ce6161c04285310d7a1b4436786d30d1a328c297851f0f3218c44f88c911ae3221c9f24c9199221c2463a4c9199221aa2651c68d048e24de2c384dc8c1f0fec1ef453181e2221c298808501e23c6412385870d0a12f43b7868d09ba1e643c694168a6303c4443853101e2091c2c3860f15961a3426e878d27464eaa346c88901e1183e29880f1048e19c43558587097a1dbc933868d1fda13749ef878d0c1d14c607882470b0e1e4c9b144d383d638ba18bcba316ae2f4c5c58eb5176d03c626983170da203c4859447d8d5624da18bc24718561a4425b8c3101e2134c34284bd0ede3e52078c4d308fa02141238673185631d4078853126b21c2418b86910d3a12dc25a86ab0b0e12f43b784dd0a5e1e243cb8ca3185a223c7e24ca391f233d424f849b162203fc3184709880a328a298c24718561a4463a84b709a619cc2c38685010a14c223ec24718561a4463a80f10daa1b5c470847d0026207c9234531986212f426e8789201a) (ReplayFast.packedGroup 6 0x2ca45838ad11bd20f0c4358c0d0c8a21747778e7715462a845288a2514d237ac65c8adb038e1f3c4478b810cf243f42a18689133e1eca42ecbeb17b23034322851f0992307c60b880116522c1c5688de9046a500435986b50cfa19e42a191a1111e2e04436910526362a8c55081ed1c6629a442e8af10f663efc16c8c3890db107443691c111f20ff419293e290db49d4766486b9856323c02d800d0f2e1dbc47b814d1a6219f445e813707ae0f541fe840525124c942ed8a390e3a1c5c98380830ca24e2228fcbeb183e2f6460b8b29160e2b4411a86850d3631d434882a1181a191442e841d10d611dc5d8851f0ce61b3c3698709267521ae9868a8d17f121762648de9220a4c6c5518aa114a228947198deb0c022bc462f81c720f9147e34d928918ea0c84348841d0a3e470447c93e3248d147e93a900d07b619bc33a82470c590d4619981e518be37bc4f541479fea3782059c9311431016e615800d0f2e20ec3b787a50166305c5ec872300b60d445d881470a3e2a8c5538a49111e2e047e78a51099232e43a082b3160e2b4419981e5130a3e9c2f38a7317f21f5435e8f971819147e1a88bb10fae28f456788c70a3e2f1c5cd841d11f20c941cf9233117a21b425086df1f1e103458841478d2e051c5f543518fae02144aa83510aaa16748c2886b10ba4c8496543518fae4a2493f90f52729016e006879717b2305c0598c2b0ede22345f589d71762051c02d8aa3154228c44e88e491b922fe433e8679023a46844478351170223e45e38425270939265ec86370c8a18ec606910f17f1016e8c68bb10fae28f456788c3118e2f1c5cd87ef083a23e4192839f238a12841ba90f50f7a19f451c818100b5051e2648b2915a21e9441d868518ea1a743488a8d054230345fc86451c922a8c5508aa7144a3c4452486091f2e1bd40a38f9e9c9328f47f18bc693af514c4ef495598ea19c4432485ba51222f2059cc2b0fae1aac4468beb182e1c8c059930d17f21a4447b888f1c92179c8c688bd17020f9467a8bc728ca2ec41998425130a3a1a059cc1718561aac3eb800d0f2e02cc8c6867d0cf215548d0835110b6241c64a8a39013a18d21a8c6790aaa19f48c687d7117a33d40ac863528ca4602059c79717b21aac4468beb09922ca45838ad1046a1dbc342869b18ea1a441508c0d0d661ad43229453176202cc1a88477883a10942188bc725622e6a1a8c723118a2a8c5508a51144a38cc4e887450c1218048d7808f110617a479981c712320d44058896f1ed502ce3558c75111a2fac3cb8bd90d22303432286b50d660a84342872309922ca45838ad10f4a08d441d876f0fde2304405893d123601a461c896f12aa29d44d389b1061a4bbc5e3847713a6275c5288a2514921d143a086090c021f5404786ef00aa46cc0f281a3016511dea298bb105421e5c5ec888d17d613245838ad10f4a1dbc4478b8106660f9c81783cd13ca0a040008476a5df1a4463a869b0fae4bba23bc3e7270a11dc0d08122a05f293c4f5902f0e89514e19087d7040e101485553e1823a4e12977c92d21ea177a974cba906662de2958ccf5073e3652887c69127de46348874fe38fb6230c4638acf0fde10745cd8fe3073e2aec51c855d1601147e46188c7147a2b3c3f7841d178e2e6c1cf83250f2e392448184a1093606e40d981bb00c6147c02582c70baa099410f8fd2a4870d2c3024e498bb6392262fc4c9149e339462f50fd8c1218040588deca1570a348c3828b1471411e03785609e67220c2f5907d038e07248d788c110160f4c1e6893d028a411a64ad0f5192a0042766c66f0c59372e00c92b0992b20544f0428b83e20a2c1664a19808214724e3c3b30376128a30bc555080117f634a9243001d081e2ae90f521ba135a0d4c1310d05003660b8b65001a1f1461587d7183e20040d488c3154629446d681e6835330ac00687e318ea34c43eb87a10d56081c0a6c1310cf900363d08c2b029a0034103888d16ca2ec42fe8bc711f2223c59081a90c9a17ea103c88d0d562ec45b28207178e23e44478b2103521a44a1f4207982e307c4008e69154626dc55581e6801b30ac4468c17029a307c4008c2b010a2d943d0876f001a39dc46182070412080c5518aa7173629444db8e33149203c430b88f907fa22f463a832325d1185e26f8beb1bd62d9460b8b29160e2b44288883b178e185c606888f170213440f58f5d1062131437b86371862191c61a8b488def451437b8dd70bfe372a37bd1450de2319c2c9868d94321bda30bc5dd111e185c36186bf28b643f2006c14d183e30ac5b28c170f421dbc355800d11f20ff444788bd170231d4348832328024ba42948b9b01823a441c18209215500363558beb182e053460f880118561c8c5b28b29160e2b443d0876f178e469c5cd888f170207ac7ae8617181a500411f85290182038c5a480af2042257c4b1895d149e34dc52f8cdb09a2391489580f125de441426283370019185e34888f70bba1c7445e871702be198c33e813701050536615888d0f4230ac0429453029a23e467a888f117a43d45c08c750d220504346414d8f4230ac7998b65178e05345d885fd9d9a079e4478b80829b1e846158f33010a514c288883b0786223c5c081e70bfa30340a693010326113c87a933a8bfb1b0c35f946283cf30ac3d0808528a6)) (q (ReplayFast.packedGroup 6 0x992883c0850f8e1fdc023876f0caa34f47708eef03be1aac16682651f3a389617681db0465055e60b800d184a1fdc391931d17022ca45838ad10f3a1e6c61583ad116230343b78157261a2fe471287c50fba314409f869d036a441c31b865f17d6179c73e8f7509d613b45d8813122d2506c0508b9b122205dc5178a5b1fc232746ad417789960cc439185e71eea293c65b81ed18b6247c067809712de0b840928a3102ee44ce55188c8a20f0eb4615931d1702305c39181571c4a1f14006879d0f3622c49868c250fee011c69e88c29c4b2fe4006879d0f3630ac458930d182e30943fb80470ede021471285330cbe2fac2f38f7517620ff4855859d1f6649fc2ad945ca1570ff463a831f270242aa712cbf9261a305c61287f71c4a22345f58c310bce39f426f853918ba3ecc873cbb11eeb3d847ba4fb3a30a10049c08a389c4b2fe49868c250fee303434286970d3631d45f58c310bce39f426f85390b72317419791330b52290c3df8f61051a2ec20abc00d0f3a1e6c61583ad11620ecc023865502ae00343cd8655184a305c3ce8c2b075a22c41d98047263a02147d990e7220e29347298cbb18ba38945455107801a1e743cd8c2b263a0eb44588c17010a3ecc9a28655184a1fdc1d980471ca643cc62e8555045e4dbc52f933b154a3c1c9a08bb11f1e4f1a7d9d3450caa30943fb83b3008e1a5c34d8c7519ea0c7c14590ab14722ec406e811702323c0c0d78d0f001e0cbc84585391736137c7618c4882af1f74628869d036a046c08c80bb02ae3eca873c3fd19ea10342aa8681103a460408b50c583f6099418c848b106e4c048834fb39a1e0cbc340867d082e4312766c13900dd36662c685cd19bd22c61d980470d2223ec0dd86631b32487c7d986bf0d8645e497689f0875b4c74006879b0ede3b345838b29182e30945c08bc7183e1f1c1d68c0d116218dc32f865517d64c345fc884d2142179c5518aa71ef229445248337196e451462d48b1875a00346128ecd183e1f1c60b81f70f361e740238d3d1dde441435594011f3a47021d6c00d184a3b3460f87c7178e305c0fb879b0f3a011c98e8c2b0ede1a443318d3d1cd23bbc8828bb10d5610748e090e7074a518c1ed92890bae409c45880850b1a0eb429c546384e201dc0148cb104ca29ac0ff8e3315e134f63b78d3c9d9b4c74615800d0f3a08d43cd87a5182e30945e38ecd07ca15dc6388f6c8aef1fdc3918b81160e2b445d88425066639a45518aa1136e38cc4c289d11ab62a2c2579391079a02540e582d9123a264c4d382130aee393a7b6c08525121a6c2aa86170b3a461429284bb14713b360068c25182e1fdc3918bc7263a2e045948b0718561dbca32890b1d0e1f14628813f0d3a22347948beb17620ccc7348aa314a2261465b8ecd0e813a1e0068c25182e1fdc3918bc7263a2e045838ad10f4a30ac3ce8085117a31d434e945b0542518c9c08bb1051610941f383331cd23a1c51c8aa11c66261404489d11ab62a2c25783cd03960b647b65465801a309460b87f70f361e740238c2b0ede1a4433194650f8a31443ef9467176239a469ecaa3154a29447198e6d1a79519e09892950d7e1b0c99d829307c151966158691182e1c8c98e8b81001a30943cd8085111a22f49c48beb27024fbc9f8933b1e0e2ec41998e8714a238cc4c28a8b045e179c26f87051e5a2fe2794c1311e52494a69ec8490b7208be3b787230fee08bc69e4ee18e461fdc65b8a4d149e32ec53e874f1dc22122a31c7df00ee0c4c88c87c10b5e20daa2dcc750fbe1a6c9d493009d0f10941f383331d0d514e5d893c798922e6a1d6c54d0aa2143a05cc663075a02e40db8f2aa713175c2ce510fa21e1c62990c62d09ee0e7c98dcabb238a292a977c5b910914b2e0148264a5830b1c78352b1984e2f249e38bb2a3671c5c887c5250c59435e7ec8aaca04f1a3c2eb8716816b0ff421f93e307b900360068c2c811f023c05a500591f222f425181b51a613f8e3ec86169fab0a341f04fbd8e8a33747274f6b8d561af40dc8bf9093e179c20e92249e67064c7ea4ecd8bd6316a748c3310e4607ac1c18e911c93016c52d4defa4a604c46a3c2ef07b92c8e199898293af150c4eb4b118a8619ea539c9c106c925563eb90f512aa22f4340823d1a8e4f7c206935493af1ea44cfca67149925563eb8555258121b62f38b8c90d71f8c20588bc90bb004c591451f87f610fc24f405b949e34dc7de89ea801b30ac446805b183e305c400800d0f2e2f645948b0715a237a461582350ede2fac264851f0d563bbc73b883d15462a845288a251c6629a46f58cb915b603c44a681c70f9e13845fc86bd181a191442e8955176121765948b0715a20f0c4478b8121fa1a2486b451f8ede00343cb8c2b00b6147c5ec8beb0992307c60b8b29160e2b446f4823510ba2ec44358c0d0c8a21b45518aa114a238cc6f58cb915b603c457881c70f9e13844aac35103de41f44c3902713d521b65d888011cd244146248bc7083a11dc5cd805f073e19f48c0837690d72f645f584c9183e305c5948b0715a223dc4478b81066621ac5518aa114a238cc4e8902f15b603c43e284e520ca4012435c8011cd244146248bc7083a11dc5cd805f00c2176c1cf90131e7e2aec8e28a3890bb1dbc00687971856016c28f8bd917d6132460f8c171002) (ReplayFast.packedGroup 6 0x46ec7d38dce878f307c3e38c170fee1c8c5948ad10d661ad4141847d0e8629346458cdb1976299c46280f11ab64a0416f83c688fb17a460f8c170fee2c1c56881df03ca0b34377827113f232c4277934d14d50a0e60f87c7182e1fdc3918b29160e2b444888603098a288466d8cbb130623140788d5b066a0cdc89840a38ede00343cd879d046a30ac0ab8c25263a2e040128085029a303460f87c7182e1fdc3918b4916522c1c288890b178e0e3c3f388bd111a0f945f5847d0cf2150c8af8a6b050629444db8e6517621d040518f6c850719f44468beb181a2ca45838ad1080a101c647901311620f5c1ea8a39261a2fe49838283173511f61c786ab08fa3bbc5518aa1136e399438c80a30d12316a458c407080a19f4647852920260f5c1ea93ff16551f9e0d1838f0fee2ca458386850d2e2fac05786470e32257c5218a5b14fa2a8481080fb0dea356c4258ff702fa011416987e68e33191c1c78a4f19ca34dc7888cb71b9e40e462d85fb91062c7a0a6cc1f0f8e305c3fb8723160e2b44348888d17d6053447d88bd19ea0ff42eb858d1762150c199915f14d629b45348a51130a3f9c5528a7d196e17ac7fe88c3118a21240f2891300fd05365a4888d17d602bc60b87f7178e0e3c0a68bb106660f9c57c8e68829b2f1c3488c1f182e1fdc2fd86bd029a05da2fdcb49111a2fac05786910dc6307c3e38c170e462ca45838ad104bb2fe49f585e7232224441f984c504ba179c73b8ef91ef238741698335066e379a12ec3f30bce0e3c60f8c170fee2ca456886ab0d7219e42a1915f14d629c451289b71c66332c495814b014603c48508d5a82ef1f1c9cd86bd0c9a150c33e915f026e29a40418a7d25de1c62012cc17001a30940ab8b49263a2e04615879d046a1dbc2fd8c0d004a31443ef869d04ba374c7e7813f0f8a1fdc3918b29160e05dc5d888b10bd217ac69e8a4d19b6230c355918d156534f63918fb295672ca45838ad10d561acc35a86790cfa156c095812f267628e416781c5187522c61998f751ec2260c53e8a2110921b9c6e741778c8e02bc09f87c50e462ca45838ad102624a5496186ab173622c45fc85e71222387c0bb8a2e9163343c340945d211109763d28b81184a2f1c12e910717610976628869d11610096615888d1d0e02142fd8c17001a30943fb8723263a2e04615879d17d63ca40128bb1251600343ce8c2b263a17ec0428e871e5200945d88beb182e30943fb872317022ca458381570f361dbc9a28d3d04ba017c09f840d26de2acc3558f75118617ac5518a511f6732dc62d8740804b3ecc2ae80249a7b003461287d30fa23ca45f58e8708d202142fd8c170fee1c8c98e8b8116522b440ab8c2b0f3614443ce82350ede18449a280251762097402f813f081a4dbc02c893f156627f44d890f30d564cec7ba88c3059e17a45518aa5061638cc7368a8b109e164c277425d9856003412e8d3d19e90976006879b010a4d143ce8e5321e615549b78063037e2acc99d831f272a4fe412e8498804b3ecc2aa80249e53055c5a485fb181a2fac3238e87010a305c0068c250fee1c8c98e8b8118561e6c3ce869b18ea1a7479490ab19ea0c7c05f8bb105164a2c199868516522c1c3b7934521ce28e45cd8089070a31245518aa1136e016c7888f6d9bba316a743c5fb0f4a00346128c17263a30ac3ce82350f36242c5e38e8707ca3db42bb4f2982ae2d242fd8c0d17d6191c0428c17001a30943fb8723263a2e04615879b0f3a1a1434d8c750d3a02fc7948cf5063e42ac1458bb1221e2e6c873928ba61a2fe48d9c5e71ee9439e9a290e71471443e19980af070a31245518a25136e4202873c0e90a5219cc04f4f298bf61e940068c25182e4c74615879d046a242c5e38e8728b60f942bb45fb982e0034612931d1702055c615879d046a1e6c2fd8c510fbe443c4468bf918a204fc3ef87dd0f8a1a4437187f70e462d245948b0715a21dbc5f593eb0bce46445e388fb081a4a2c79486ab21cd464605787230bce244426587f7232228bc52d8a7d0192356c42582d3060e375c7068942a3230e3c0578ce51a6e406c889868aa21f1e945c086bd0c9a277c2f28bb1178e441e1f385768bf730ac3488c17001a30943fb8723263a2e040ab879d0f3602149c485fb111a2fe45f585e7270243cc9f8933b26824c045d88f611eea2a843558c490cfa449c5cd50c593de01fa638c6bd236522c66388f288bf702142fd88b0a1430b7c8224025a1e633d493f8441004934f62aa8e52956743cc33e85291dce2cac4f893411565121e3438608804b33d445e927f1e0e121c6a193a900224e7401290c48bf723ec9c4864d117a4a242fd48b1810a4d149c486bd0c9a4fc433e9441221d0eb662e832f0b521eea117c28d230d055e615800d0f361e743b78047075a0ecc4588c17184a1fdc0ab8c1f0f8e428435594010caa441c7ce8d3d17364414624841d17620ff48b486790a8631748af8a6b14a238cc117516998ea22bc18f849aa1431f1c8508e771df22a8c0ff82fb22d1441e8838085001a30940ab8c1f0f8e305c3fb879d0f3630ac1d688b1008e1dbc32a8d3d1dde1aac33c854318ba457c29c935b14d5441e0068c2502ae307c3e38c170f3a1e6c61583ad11620ecc023876f0d3631d467a831f220e4c348508e77154607fc8b4ca512322)))) (q (q (ReplayFast.packedGroup 6 0x13142658a5b122e34dc7ed893aa1d730ac44790eaa713463496f867ca1d730ac141807f1052209c99d8bc7182e1c8c429879d17622e041998d2d21d619f4927811d031222348c48beb17363f7420f89d3270943ae5e3828300fe20a4413933b18562e046968c1710a630945fc8bb107ce0ccc3e987a50fde1c8c3b786850d2e1a4461e8beb18622e6c9b58fdd0bce1cd420f8ffb13a6279c52d9385079a379c0588ef302d94316180821108e646bc65d89e2987b20a4413933b08b630f2696c28310a61e6c5d8807f21d6431429480e11a5a1a5c0758b49181a2fac5cd9367883e08ea141c07f05064c046154b11866622144c089d914da4e14571811d16214c3605880f0850701fc4298bb1184a0a0c5e38c2b1d3e307c3e38c17271219f433c811d0a862b8c53889d9270a079a6bbcc311aed405e5338a7a850701fc61593010505379e06780a9202d0a0e615888f00fe4e246278c2b0cfa2f1c5d88853212a379c5cd841f067204748c6888d17d6303460b87230f362ca45838b8126d60f9c11d8b4926ce1c8c3b7930d0a520a0c4f080c123021f141b3813f1382293c69b8741196e03c41aa53679fba274c1e75307a6ce34f26f3d3071bcd4e266158c8300fd4dfe225844d2675379e6f388dc9fbb3f745fc535b8b5e15829aad0950d22238c33c85af241623621a2c345061538164ed8e049d1b01cc9bf4e058a52381432a8e8d01d94d3622c88dca61b1f9c774530788b62372660c073002e155c09d868282db11cc23a82d102da3302980c8e511a94bbe2b8944ca5db2f141f38b7ea58716cc2d784bb00dd4a2e03980711065497e4788d9aa43f23c48ad5191a21e45a68788678a2ab43c46a5867893b716cc4ed5141813a3a34341857d0cf944c62a18ae38e562b8a887c55b1535441e87588d89023236417b8810a1e7156c55650eb85ee1f9c2948cab13b627c2873c185031e0462862c67d031214a2642c5551909381629493ad230213dc70250b3889611348fd50ab863e1262850cbb317da2fec5ce85e70672260a844c58b0cf140765f68bfb20362e0a794ce8711ad3ad67948c169933139c75a8c9924bd404e22b869500d53fde0c0815526a931c62be868290a701fc4298c2b18e23aac7e7c455223d3996339900c98e3238446c845508ae3992429c07f185623844298c71277a3aac99d844d21d5214e03f8c2b10a643ac88f8eaa90a72f1c03f8c2b11c227a45fc888d17d62ec460b872316522c1c568841d1d0e2e6c19c88530d561b0460691630702079a7d9c7d72681214e03f88e11d0e2e6c20e89e9111a1dbc26a88530d0a223c5c0936b1aee1a446184d77982e1c8c5fc8beb0bce2ec419c89eb14b628bc4e08b29160e2b4496a8ccd1aed135647084d49edb3c7487a4f4d903e235a794ceb517353a1e22d84591ccb4ef499d4de788b24cea638c44b223d2ace40f915493d31b4455989e895271f3c5494af9802e1582559c3c70a524ef4875881f2749214e9de88d521d6214c40f88bd111e104c33c924f0c1a15824f4c6d1078e4ef4875881f0fce38d2426d3bd109922ee40f88b188b2235a426c8d521d6207c408c45b23f51f9e368818f03161a0c29490b28c3306e438e453388aa357c03644d59022235223ec55d09a90f1e36888d485bf037401b42838da2195464880dd0a51097652f8e6d0ff646bc169884a829b1f440a68dd682af14cc08d414da2560d5c7d3873f0c0903c60548c5a81471f4487e407f801a30b2012c16f034d0036615800d0f3614443ce82350ede4c740ab8c17184a2e045a48025183e028c0a680f100fe11a416f407f8ede00343ce879b0a2230ac612931d1702055c5a48025014605340788c1f182e08d45e38fcf181a068c1c787c716522c1c56880af0c8e01fc7778ef915462a8418389610e3203ec7df914081e3303460f87c7182e1fdc5838ad1046a1a1434b8c750fce2fac1508bc7015e191c23e86b30d5e0a0c2f485eb04ba2a8c5288e33196e03c40f28f4d09dd097663a82bf058a22bc45d88c5083a45a49f1839f07be514a0a6cc2b111a00346128025183e1f1c60b87f7263a2e043ce82350ede2fac0a6846904ba213473b8eef1df2132c5518aa1154a0b4c5288a691cda20c48af8849061616441a2c4a913e626c212ecc2b029a23ec0ab8b49263a2e045f580af0d2200346128025183e1f1c60b87f70e462c1c3cd876f0d56165490f819704ba2fe49f585e71222132c1a28a6b14fe2a8c8af8cb11096212446284a905a243121a2cc170e4629444b08e33130a32dc07883450c3203da12ec6910c9a31c20a6c15716924c745c08beb015e30ac34886e3001a00940518461184a307c3e38c170fee1c8c5948b0715a21e7411a879b0ede2f1c0a6825c82ef27a4882414d978e4e6c0bb85431762457ca198e68814700346128025183e055c5a4931d1702305c615879b0a221e7411a876f010a053460680a308d20f1c16fcfcf181a1f1c5948b0715a201fc73b8eef1df22a8c1698a51144a20c48dd830b203a26b203fcc0d0f8e1fdc5948b0715a21aac33c854322be29ac5368a6914a228947198aa514fa32dc4188d5b118a21240f282df203a01fa1e3c469183e305c5838ad1046a1a1434b869b18ea2fac67a82a1063e02bc323847d0d5e0f1a23ec7c71cee3bbc77c8aa305a60c2c5288a251356) (q (ReplayFast.packedGroup 6 0x2fb45468eb91ba32fec98b8bc91ba22d2a546cbed17f64c5c5468bda99db483c4458685047e4ba41bf83b507460edc44f8a9919da18b426f90eb164248145a98b39170e1c8c3ba93ac99db33b460752e9a2a20c949f2529195da2d2c5e4823b170549ce39184c912993a463ba8e90a2a3454493986a8a2a3162c8a8527382ce058425151518b0621f2676d20d21d62c849938b6d26f633b459c510d985e2fec9e5920d15aa2c2c5968b9d16ce4c5c5c187230706458a875cb21174942ce781811099cf4c5c9b64b5589ce171c67342b39cce2d5211fc23f110e0aca708cbe924e64caa63bd3cf28a52d7663b800a95332c845d54a97a5d22d745bc8bf3266e302254ad3131ef925362a5860090234a4474a47e7861234ea159c2b3183114a654a914688d727c4007932e87a340dc4a642b3847e2224159431783ca05b2159d0eb062e08fc9fc83d1056611ac3cc85290ca618b488088eb17062a5c5d9446b8fce08fa159d0eb07a248349fc8317047e0acc3cc8bb3184e2fb45b38bfb173a2e0c2f38383041211ac8598bc91a0a4542235ce6718410ace9fc823f062e1dbc56a8b2d184e2fb45ed8bfb05661b8c4748e111a590f469fc823f21d60c5c3b78d8308d60f4437188e911aa2a643cc8bb316ce2e0c5e48811221a209c9a552018666480254cc7ef282511ae11f846b0a52194c07480eb0c5a13ec27b910113e232444518459124911ae11f846b1c0a228446c8c8923e6116c71a43d18ede4f1c288879917662c2c5968c2717da2d9c6078bfb17064eec5e487230c72179c1998aab071a0c241f389b9136634dc69d892714be28b44f28423084209246668a9907a14f1e3b793c6a7f308fca328799062e1dbca3386e31dee4fe2a33c23f28ca1e6418b876f278e226c7025465862e43ac9c7546397662b545858b2d184e2fb45b38c2f17f64eeca2083330e46179c7b088851306296c55089bd149a513c7068fad1f423dbc6eb88cb0d72250aa2ec4c91a15516e33e867923424e62a29d40d1851513656a8b2d184e2f6c5fd8d2d2883309c3fb8c2ea8272b545968c2717da2f6c6968bfaa7ff2ecc5f68c2f181e2d2c5e48b83278208ea9fccad5165a309c5f68bdb185e2fec3fb8d2ca7e340745a553dd8b161fb29e3c2b317d94eb60578cbea72b1c8c2f3854a9dc330bc9dd8ee0a6f30ca4250528b83ee1fc4611446b847e3814450846a8a37146c3a751078af202f23f3ce051142236423588d50fce47cc17b8e349cd72fbc2648bdc9a5b179c264863b19464de452d87d30fa234b252cc5550d1e19e2372ca591c850ace6078bfb0c72179c3918c27165a2c2c56a8bdb0992139c2e391ff1cd6339c35686b1140227fc5278cbb19721d0465182b30dc942ce47588d911aa209c8594d8391d6366a18bcc19047e22245f6823f0e461e4c5ed8bb30f2a1dbc18b8ef717f6179c4458b8327760ccc9454317847e2ecc18b8d830f2a441a466c8cd27294e6e5ad8bbb16ea0e341998e30a72b23f43c98795009a0edc0dd866502321c7c8bc818f28254a2e4c18a4d197123361d187930f2a01340dd86650232046c46680db0d26009a905c1d700713816702862ea1d7222c11f4317a1d60c5c11f879527c9441e4458b20a1d708fc4448c19047e0c5c3c9876f1dee1b8c6f48bed17f630bc6108ad5165a2f6c2f3863b09ce2cfc2648ea50e9e1f343e78a5b1a5b33946968e18a18b4f745d24d2d9a5a181277bc64f1a66381631691a106893266199920e93d33d84907484d8d1e153433c4317847e222411f88e711aa23649de89e90f2a1e4c3b790b3109a1fbc5fd8c191bd20c5c5d9833917390c5e18b85e719324c9a18bc981110a297c4e4894d062d32665dc8bcd171a32645ac446b91aa11ac46c4d7799424cea696c14f0d151e761c18b8088d7276c90543458cf211ac34142838666248a11fcc2b10a630946968c1f0f8e2ec411f846905061fbc60b87230f3a08d43cd807f0ede239472e888d220e2e6c5f58bf90672179c4c18985124626046858a4d14f629ac276825d099632dc4258ae305560d12696c23f050601fc4138829267611346158c3d91ca2362548c7c70e460ccc5888b23124610842118a4d144213b48228c39106211b67df9038847f01fc4298a910ede30945d88bc718564d546068c1f0f8e0a0c3f78c17160e2b4411f867d0cf2223408e85430b5e2fac571883314d629c453482cf14a226dc4ec8a7d196e212c42482ab03ce4e14211846d1fb60fb211fcc2b111e1dbc4298bb1178e2a4461586970d3a1a6c342807f26aa0a0c94587ef0f362e0411f8b9b1c0a4dac20f8d76847f0ccc3b78853184a30ac34b8beb0d0a303460f87c7182e1c8c3cd8b0715a208fc61e8bf91fba3e542f38a6b098a132c49189a915c632c42768929095209f481c8ef6987b2ca4583876f0a5203040718b490e32257c8104a919856223c8758c2b050601fc4148827267605ac5e38c170e46214c3ce8235176230945948b0715a21dbc5c083331a5a2fe486286970d2231d45f58c310542179c7ee89a9110a27ac4c18d0b14fe30f44f689bd1392296c52684cb17364dac7ed8ccd152143165e38b8107ce0ccc4148827267605ac3f7872316522c1c568876f0cfa19e49279389025606242aa81c52312018c5cd936b0542223420f90c517d6379c8228ea50e9e) (ReplayFast.packedGroup 6 0x3c43aa87d10d0e4c1a3aac3e71bae319c505890f09d625fc4f38fdf12ea29843aa874f21aa1fe461c497593da25d430d86ad0a9125fe2758a311c6625fc6668548934b0d445f58b8117f2179c5e38c0d182e30c460f872b164628844d285e7182e1cac5918a21149a30945948b0715a230cc743800120721a145484e87984a305c5948b0718661f1c69e4bd186a22f445d84ce3885a202c4644bd186a20eac16ac2d509aa2cd66188ad1160e305c5f58c0d17f22e045e38c2d2802179c19983e7084a28f45518aa1154e28c44c289d114920b84396872f2722451482f904d1ebd0b561a882d51761200e401821126592b863578eee85ab0eac1a88ae1181a0d445e383511862305c5fc8b81183e179c199872b13d62a8416a8c2d10024efa16ac35117022c549b582d4962b238474390f885ab305c60f872b17020ccc5fc85e713d628bc59189b313c60f9c5948b0715a220ec1aa8e9d163e02a458a92d50d0e0ccc1f3835501522c7c74e85e7155607b40f28fbf1bae26b448782d509d61ba430d4b1596522c1c62d4ae186a22faa1d5cc2b06a3221c1d542b78fee1c8c8c187d30b8e1dc44628ce300f22a945538ae1162a2dbc59a8e6d1492068c42786fb0df216ec1808fbf24a901e63fb872323061f443e984c90ee223146718aa3154229445018cb900f20adc1a84b3ba8222f445db8b7104762cea609cc07182a304c81b8bd29f8310947348fc127094496317922d0c694406329862f287a18b2854cbbf178640dc5db50a5969a2e1411d8bcaa06f1f1c8c1502d90fa3ce42ef4d279b62349c7984ef786aa3af659189b29c6f47a41364dcba7aa15c43454c7d815e0e1463e4db38cce48fa6c1cbef17c62dcc5c690c5167a362471b8f309a07199468143b18cca0ec44534d038772229a23dc3e70666179c31c81a3015e0e3c11d81e11ff6108c21089b3137634dc5168a4913ca3af423d8c39060e3efa65fd3df22761f0264cce8d11b90ebe0b08194875708fc1d78c1917da1c8c1d58f4f0c9e137c64c89011be6222c4538b4b241e0e8c1da80af173a2d9c9dd8775197d32667028f4f09be193c3178c19176608fc64c89e91ded32665e48c2f184e51048528a8a93d323f42ee8dcb114d0eae5f68c1917660ebc371823f17f6179c4f489011a060eac5ed8773289a326428b43ab92021c8c5d992170cc2309c453877106fe0e8c1d583b521422e0ca318b6713663e32681c9010e4623546d9888b1b061fbc5ed920d1a0527a65f68bfb0bce30643918bb3075e08fc0a88c2f205a4ac44f48aa0a05b2fec60c88fd10e22f6c28b83331b2f222c5c145178c76179c391851690e323f433088a71b2e21c2702c64f0c5e3d3c47491009be7240433283b7114d36ce4808661114e0edc1da80491e3236cc90f844b2152121429e85d10026499a6f6c339071237ca6e5cd970e3e1c5c0b081830105365e47e85dd1b2e1c5c08690490a7e12d4933487191fa177438f871702c243c4041807300e240b443e887b0fb620e2389c39122491676192826d04de075c93b81fb09460b243894517a06e145a1d7c15110e2167462f8c0f17662fb46178bc927820ebc9c7924117050ebe1ce83af2831167660c823f10e2303c2ce8909114e222c5d98bed185e2f249e0944117061c8c11d91b30cae2d2a62fc3ab076a4cd22cecc1910e2222c99a8bb315aa2c2c5968bed185e309ca208b830e461dc419991b31c0a2d2c057859d173a0e146248aa315422a944db898500b639b48958ddd03da3f346f6459d97da21c45d991b31c0a2d2c3238c27185e2cb45858ad526264f0c5ed91831cbe3b643e287d30fa2317c8c686790b3a4c6c2ad936f25d1317e342853118be372c55091d7263546ce6178bfb262e46ca702c23f0cae4a4470253138ca618bc316932101d613ec974c44523f54a4633380471cbe3b642a0524184760ee45a5487190e2303a8dec33913d627047304a8d87023402438d1bd11162a344388bb317da30bc5e493c117060ccc11d8b4b207e195c5ce83811a0219f44e893e0a37b30644458a8d17662fb46178bfb262e2f245c18723221b179c875ca3d1a273d845504a8d90e2222c54683b507460edc54c8d13181d36fe21891bc9a2748346898dbf0c5e2cac33e4dbf8ca62b7a689d10d21d52a365468c0e8a2f179c3918981191613243b98ca30a2e1d043f79240951b21c46898a8d1831344e11f88ff114e194c33e867928b6468431a80eb2302017c02e8f25088a27c42ad85af0b461fac4394ced870a458a546c23f11fe229c31b88711116483c33e8a8d17662fec1998ced0cce3b9c5858b2d17da2d2c39186890bce02bc7b08983145e28844d991db1a26031462d8e451b7e0e441928b6699db2fec5ed84e717da4c5c391929a951b23fc90788a7151a2fb45d98bfb27e20ccc9ca4a8d8cce2a32438cc19181e33b447f88711116225c44c920f1c0a18b4317920709ee0d142be86a902ca05845d98b211e562fb461792e915da4a42974c62f01d203ac86d841d25234e2c5e4487199da23fc2988685047e2fb444b888b1132397c5d9929116422a3402390490a7a174c438850f04de00640fd52919ba22e0a676cced11164ba411f88a7181e2ecc5f68b2107720e9c9488c2ea5d3306490792e90cae303c5d98bed185e2f249e0938aa5d3483c34293e5181e))) (q (q (ReplayFast.packedGroup 6 0x3c34613944111964f2c1d188a70ede1e644ba94629e1b3c343c986610bba448c7f8c04922e93c364808df303760edc3328ced0f2a01348bc811b0232036c4f88027063a111489c459d876a167489145778aee2fb2078c31b01e10b5616a8de5910e3792503ca070a3937963918c189b0723fc1da83251e761b7c0c98f0c810f21ec043887497bf0f9c70e42d585aa1d564438c1885ab02ac3aa8a391dae054416a8887288246ca3bcc44b1bc90b564438bb30686221c3558bdf05aa33b47c38bfb06661de45ed4ced876e199c81942d5876e23fc6768b21064a1e5479d86df03260b52676c6d50dae3d345484bdf8686221c3558ff117be33b45fd8c0f0bce1904199834311fe1aac5968b0b16964a6c7b088851306139c51789bd14422f6c8ed93d514ea1e4c0628c5b1c8a48d41c886df211e2d9a676cbfb181e0ccc56a8b2d161630bc5a593cb19da2e725efc8ff17be360c59083250f2a3cec91a86de9fe3190435586d50dae3d345448b1315223fc458c83a30892503a7f8c5e714453d362258e169523003c0098a909c2f239c7a64df58cce011c3cc8df50dbe06440c38e4c9ac3344c7f84d2d8fe240da666c00f0026004450a4bd19c2e186a588d0cd00f52a460088a868eab1d5451cc88717651d560558ed70d560544443857797922fec8868c2e82e72f3c1f3939a81e31e5443a40ab86a2305c39180ab01e21b8c1a88bb106662fe45f585e7182e2ca4568823f185623ec3488b23149a28840b98c25186625d433c85430aee296467a82ff117a2d246288ec5203604fc265868a8aef309460b9355183e42548af83ab94da26020b9c69111f6179c5488955130a145c6168c1f0cf229ac5ec88010a8617743d4871d0f8a22f4248887c81570d4460b872301e20eac348835117622f1c1f386e306662fe45f585e7182e2ca4568823f02e630946198a39183e15dc616856511c61fbc41488271a5a4cec5ec816b271207145888b4927d602bc0f0838f137226ec69b8ffb1916297c4b289e525de25d43a787550d1650c40554b118cc606c438d4577984a2ec41f3834300ce15da51ccc250d222ec460b87a50f8e4d545888425185905ce34883e70666179c47b851713062f644d985dd03c21c5c3318b4881e30d4460b872306a230c45f58bb1047e05cc07845d98bb235823eacc25160e2ca45688a390fa929d605886890c051f567b78c6700b2232c53a880110161f5461c80cd1a790b560d784a082e730345fc85e7182e2ca45688c2b16462934510817310763d8452d8c33134a0b525aacc2d28021fdc7ba49a59e0225d46338fbf0162180a16ac5e7160e2ca45178aa117a2333416a8c3892eb1f4c0f68cb685ab3ff43fd8c2d0ea239741088b9a82e72fe42f38c2b0666309454888f9185a500428b8f7525361d340b940f186a2305c5fc8bb1068625d45ec84e7178e30c46068beb0bce2c1c5948ad118560b5461289a50eee1e942648ce916aa28045278ce519721814054814f069e03c216ac35105aa2ec21fac63907e92a763e38a9c96ab179c5aa4fd1a0fa07ea325c64b1fa131f61988c7ca1871b4c9bb407b80f6430a635c19318d5328e3b98ca2a1930cdc8645095907642526a8c821078e44846a888d50db6450a908c82111d2235436086cb11ae064c8a1cd430eda478c17787c3268215fc2af508d86ce034406792fc829b1f4c0a64f65871e450a154c5a10551172e7b285ca87eb0e141fa4d2d8efa34b2053c6ef014d3fa67ff8fe88e2b026c38a459d920616722fec1390bf93f961c78fe496ab19145aa4529870214a205ac319016941f6014908c82f71dd40bd4d7b89da35ea505c639141509763b8825c8043008483e424f8a0a093a5fac43f17e947b60c4935ea24f01c489350c3803a430a635c07125b51ede3db8c6aa29323fc90b472f8d1245222e2c6390b89019e1a18066841b1cbc10651d78eea513a389c6490e2545869638114a043191c810459f8da2167a75fc9031d7d37c61988df0a19317ac864495591f225526e4c63b1b9114ce4148532a1331b3490f50958e964a2a496c7e3125941a6834918ca01317749085001845640227afc3c32131381635e8e0490d723e443545658d82425221dc56508753cde2d89348998301d492e44a98aca12a209ec1810279320e165916097a32a8451786b1086a3f8461680d11cba2e6a0b9cc0d17f2179c615833316522c1c5688c251ec228bc5218a5b154226a44c08ccd1252322c7808a39152230b4a008d551186202c0b986891edd2a4647c93bd26fe43e251cc8f9054220c463a8955183d25fe1d991ec92eb2f441d58351186208fc5688b071652305c5f58c0d17f22e045e38b35184a0ccc1f3847b169226944bf8a0b0e4625d2505c0b10d123fea4bfcb8106fe3d749b58b65008e25fc50580db06ee0de422d84591a863cdc4138c82941728e48c6855d0d3a31d4341834518a2009c66093511fee3bfa4bfd1c504361164195420d8ff608343a849758f4a30941f3833317d62fe42f38c1716522c1c5688c3301e202a41aa89b9136626ec69b8c8b14be28b449489e5199a18147ef8975196e1f4c3aa900092eb07b439f825d200103c61f385e701e226e44d989bb1a6e322c52f8a2d1252279469e8ccd1e023f7c3e98dd712861d563fd90d50ea103c61f383330bce0d5474e81ed03ca) (ReplayFast.packedGroup 6 0x33b480e8d83223634825eac6390bce1dbc3c9904b09ce2f545ee86af2285185e4438bed110e303c26886f7019a221c30b8c19078602ae31c85e711fe2e0c56a93170e4639ec6768bdb19ce13243b98a2f26323dfc52783250f2a1fbc05587408c2f1bdc268843d07460dd41bb945700be01843ec861725f642f497387951b06426a066c88b02a2033273dcb2d173a0fd45a540cd910e2fb460786f709a20f0c60c8b8315aa30bc98b8b2d1616309ca2091ff17b639ec5ce83f5169603345b3879912cf37d494840cd819a464a1fac3310bce434c5178a371a6e259c1fa4e7b985e10f41d18d5906ea03040ff91db1cf6356a8a1d1a51ddd1bde44586f6a27330bc59f91429fc707dc4644245852a44e497c8813002204dc1f08fe3048935e62f38d78a28730645e48c2f16ce469c5ce50f582721194007939d07ba320c87a5139902a0a4c97c510da83230ba868cc8500c532963f693dd1949394e2ae8e5327024f7c9d18e5e9d330bb413347318eee43420e9c6ad0d62251c48d8a1309521ebc3d481d30e612c667e989f11d322c62875c3f318cd423e8068298a0fb109c1808478824b25bc092506589d65072812d2f3022d404e09883e29f671b5c22b88d8934b33ac4958478819b1dc431c86af0e46179c73e84eb09da29445128a311c6625d47d089a514ea0b848eb8da3127630e406689169f571a240cf86f48b37291453f884f060211bc35a86b31872166c675446f954629fc52286f9119211bc4274f6b949e33944d2417d871e1dc4424884b0dce0c040be45cb834629e42e54f599f5636b238cc33108560e0484646f7910e1bda0bec1a3015e1c6437a895f204203ec0be92a89e9328944b089b71ec93ca6180884a8def1bdc5c147ad8b7e1fc43b887230c72179c61c83ed134227bc058872f14ea244421d8a210f5a32ec7fa8ac298e7115c79445338a6604e46394f29826e50a403886d720263b762ae84d68a6720a414985331ba315743e146f78dee2fec6078c1917da2f2456a8b0b165a0544a208c270bce18e43918c2f262e1dc43978e7d09d63742710c7230c72179c3b88e7d09da291453f8aa30b8a338c89a89431c42375a6e8c7710e46230c5518a51144a332c4c289751e02459a6e2c53127b934261b4900d0852027a549d30d06a51bde4438bfb110e483c0a88a930dee169c2d88c2f0b5a1aac2c784d11dba3db487a81310f8a1a043428c0f18322fb46e88dc50e462f6c3c986671bea14dc5b393bb097a342276ecde9181e30645f68bc915aa2c2c5968b3f184218e439785e711863de45518aa1066a0cdc5128a3114d23c0430d84eb122e283c49d85470f9e1ea2684c77526e52a4e4438bfb110e483c0a886f709a2397c0d48c2f1526303c60c8bed17922b545858b2d262e308431c85e71dde3de43978aa315520cd419b8a25146224ac780936d23b6186c3c985d30182137c275853b0a6e245c949866712760ddc5a583f11e9106a62ad81a91ed92a4e37b807500e6221c0a8920f09a2119492381311eda37a47948c2e8def054444384d10dee1b7c5658369031a06440c98f4707c64034340841b00be058c04f8d088def221c0a8920f107613446e48edd185e47ec167844f1e1a491c6f491b517f6303c60c8bed17922b545858b2d167e4c5c6108b67277618e42f388c31ef20e343ba8aa3154e0cd47bf8e7d14a226dc52484eb1bd62a4c37b87449dbb13444438dc902a2483c76e91fb1e1a37a4794cbfb181e30645f68bc9173a2b545858b2d262e10ac1c0833122c53c3686e87db1e3a4a547a38dee9dbb221c0a88c2e9c4f07040af8dee9b9301c409b867d0d0615f47a385310d520f840b285fd1a1334242b08019053134262ae829500d52d5633291788fab213c3e885c88dcb0ce47ac44d189a20034372474d8ce231d44578e268dcb4c745c044d1801a483a211caa314620b82055c7c510e9029e3b886e51d1d003605582d517d6305c5d884230e9a1c8c3608c2d001a0ccc5fc85e7182e2c1c5948ad10d560d0c7b08983110a28bc52d8aa1149a37245ec8c2b0faa309461987f71ab62a2c4ba8e0d119607fc2759065083a10c45cd8db906fa13445b280c10996368c05347d591f61b0461686c30d7e4cec18e85dd1db621f43f78d31116e3daa3a6c2d50156108c3608bb117d62fe42f38c170d561c8c61690eb178d108e16a8c170e460b546188c0d17620ccc5f58bf90bce305c05586ab08463b746168f611352260c94d8a2f154224a452682e118561d345aa8c248e9b03042f38a7509da20ec78087d50e9a1dd44658b65083a10c46848b9a9dbb0ccc5fc86ab0daa3aac9bf8c2b11ca447c6198c25059e179c60b8b0716522b444d489831d4624a44f68a4d09da29d47f089a5187203440668b9b1d0e322460f4b35874a4b4a211c2d517d630345fc8bb1178e02ac60b8343166a30ac76e8c250d563aac1678c3118662ec41f3833317f2179c60b8b0716522b441a18fdd1352260c75189d3125227b452684ed1fc2269461c842302ea4e4276eceab178e0ccc5838b2915a21aac40f88e11e522e6c9b5841f22c537967d9911e85ab379416a4a39876a3b723aaccc91b910b563aa8a39110e0b522bbc66120490b5619980ab05aa1b0435f86c30d560d0c2bb890117da2fec61785e71352260c4f589ed149a2a846e48bdb0cc2)) (q (ReplayFast.packedGroup 6 0x1bde7868ab08b37012c5a58b8317922e741c7835d1af911be4438c19110e2fb40558ab5018200c41d3902b110e222c30b8ab108de303c2cd8aa312c21bda55ac617074e33f431a912506ee086c34184511a8604e498f4617874e40ac30b90ea956306a46e48e3495332f6c6108773197235d457846f797922d2c8108b828c2f0e9c8158ac68b372f2459f8b4b17062f6c61088c520421dcc20e89631aca0dd2237c3a70dee166a1aecaa3173a10ac5f689c3136e2d2c5c191fb0662451c18d8e4503fe077c134432f8c5a18bc80e84fb06b90ade316862f23423b5a03dc7711ffe335c7e687230b8e1cc47208645099232e4157851d0df20b4c344823700f624e20bec64703461be4423847880f314fc29e8581065d00c604a8079161e00c44458b4316422a645a98c77170d02564438c2e80f32c3c01883510d5602ac03c86531116483415b8e11156a11bc5518aa912c226dc4e18e3312562ac40be837f012a3bc20bed20d0c2e05f454584df0c62030459b8abd86ce418ca014ab5976a402c5f790a518212ac65d48be3177e2d045bc83e703c1185e8628bb9167a2dcc6d88ba48bef17dc1aa446fa7b62bac0e188c8856f3ae404ac887121101e64438c2f110e02ac01883510d562c3c04a8bed181e08d45ed888b0c8a38440be877d00f1025648482350c2203d432b83b91116229c60793c50ede1e9404a8c2e82fb05f45e04079856e2e845db8b6f15da01e215bc46f1676109415b427794d21f1c6588cb704ee00844f5446f8fee2e8c5c386450992171c391926508de460c5538a030fa21f4c5248ab10a3917c61f3864513ce29147ef84731f2e45146754095812a2e845dc8bc1178a2edc5b78aed095f191403c40958c2e2f9455e8af3218a2fa45c68b73174a1c8c8dc87f71ac2083c7e08e79095e02542f84617a41a185c9eb9405182a2e545e98b7b15462a9c55483810c8a13242e389b71406292449586f90a3a3e5c5884617a41a185c5d793d325da2c9c5818acd17322f5c5bf8aeb0e460e04264883d15462a84554902f138624ac8a38fdf21aa30e230bd20d0fee2ad45758aa315422a945538aa9136e270c5018e3313a239b4524892b1ffe185c5b886450992171c7cb851d055e2ac603d86f88c2f10943fb83e71f820f3430b8ad31be2393c779838103420244865816c8c2f1fdc5728ab10c2e2e2a55ac7f7156a2ba458d8ba316da185e3918616961f00c444393e5110e2424055803106a21b4c36783a7161e47ec9e2821f06f2038c025837505de0ba417b93410f86099416486771949301e7e9832a96872c845d0417da80a2d0c5bd823b175500c6055817d110e00c432993c48063221c0be8c07006244e21aecb2b00671a0c904867c806305f444393c50a222fb46078c07121202ac11a8eb91116483c60986ab006200cc617835d17922b545968b4b212b2a8c6b6c6471e91304e3179207228235b2603c17d110e2424055888b278a2c3c5a6d0bd166307dc592cc2117062f2461392dd16cd2c3e1d38ef095fb1f1c6968e8f16ad2b660d18d48958f1b3c36986291fa633f2018cde9046a00c460d8bef1796304456c8b0f166230a45a68c23212a1dc4696888b0e9e2e1452d8a6119ca34dc4b28f64806308d41ae8aa3144a25844db8e33111600c45f28a8b17d100c60fb8de9182614445638759151600c45e28c0b164e2b345bf8f65168d2b1e5638afd164a301c5e08b4316f63d963238f649827304c739874ea1d71b3c36993b0a057113c81550c38f8e3a3a5a7c381070e2d3a85ecb852153306c5e58c2916d2308c84a92dca09737a45cb8b9517262e646968b8a9fc742a45e24de38702378a6a4c6f91a923bba6a2c139056a03a4227809f07ba058c05f4b899a8a408259bcb6b17122e4c8108b3686bb3f8ca158fe31dde0d7280ec62d0c5e12e476bcb2b0d0505f6445817d1dad3dfe227845123f53d8e9b18f071e9b0b1c0fe4e7b9b8a19f433c81370ab61edc71a4e53859207f26c9c62d234219e26b6c62f240e37240764d4185d609b2690c3db08370b2c20d4ce78596329237bc0e31b25166e32b903f1f1e113c861417d815605f44438c0f179230645c18ad5185e2cb45858c27221a2d9c391877128820e347ac87c5056a2d2c05786470346166c5ed80ab1ca61bdc14a936308021ef40fe855b258220da37bc65314964404861844f28c10ad681f80e307523e3c36793ab21c105f605582350dee221c6078909179230645c18ad5185e2cb45858c2716961c8c3b89441015e0e3c32381a30b362f6c7a48ef113ce291453f8aa3074e3f34a0b91df0d6a1acc198842b20fa30e40be8fe5056a43aa2cdc4c90b8e460c6a087d10fa61a242cd8a25136e35b40a64bd59a860de237bc23501ea0ee44438909179230645c18ad5185e2cb45858c271de21c8c3b8944117b6303c30bc4c90c8a171c8c187d10fa6166c5288a25140632e428e81e50082467c87e454b8942126c0af81be815702ac7b140cd8a96373a055c88b0dee033444388ff09a202ac7a693bd1f6647ea055c88718321bdc066888709a20f0c30b8edf0156303a30bcedf110e303c26886f7087a0e8c1bb80c106ea07fc06686171bd22f5437b80cd09a210f41d1837701820dd40ff8617110e20ec2348c2f1842476c59f8a2f1466339452f932d19461dd45ed928316ce) (ReplayFast.packedGroup 6 0x12c71b4495a41e221c055800906a21b4c367803118be47ec9e28495088a2aec1ba90db05da0bd46e84495981e2fb460c8c2f1766309c5ed93cb095d0916057835884630e140ce40e785ea1f0a004c887001212540738bed241e30646178b6718423a445ce4099807600dc31a4009910e039c01880ab0012194c2ab8ced01321b3c3698ae90462091457b40998c5e481c80e8b2b0132491c00a844101d9155e05580090ca6221c24a80310aae1b3c3698231111647ec21f8293151e515c8f480610aaa07f43e092bd0b124d149a345578ca618b431784fb09ee026414a92f7111647ec21f8f63151e31540fe8b0c8133324404c9461087e17f2004c887092a039c01880ab0b36002436786d315d208c44458207048b004421f8e4a840f4d1c32b820684631b4c3679461087e003a103ca870bc6285453b8a3f141a2ac450840098156516c2988617040e006414a8245035207f428581dd273208c40048aec840f02ac2ab85550fb211bc103803a8b37221c01880ab17da2b9444386f68aaf02ac2ab945a892b222c0558031110e0ed40738adf0d9e1b4c24a8af30ca61e64819882f23f610fc18c8b030b360a3c10c93a08b37166c09c900d07c607ec74c4b03808e25fc136802903ae26d2579c3b5278a448c19287950cae012c136826f1a863f4c1768219136b49dc1ed449581562b7c36986cf0062221c1da8edf01ce2bcc32987991de240cc8fd843f06320a4c54783db07c647a424a8f0304ce36cc0ef8b2b0c62137c60c8c2f184e26d45884af381562b7c36986cf0062221c1da8edf15ca448c192879515d2195c025826d04de350ca30920a95cb1b4c3678c0f23f62c0c21f8a8f15e642b256fc0ab0062221c1da80e71636516c56f8ae4963702ac0188887076a039c3298799240e40cc31792911656491c220843f23f52b7e0558031110e0ed4073945b15be1bde01880ab0dee39ec14a840128be1ef42ad843f106d2c465c18b9d06622e0c5ce8b4b161f0e147224b03981e47ec21f829328c2292c2ae8c610f862bce3e287ef1832309c5ed872323052b969e28adf91fe0c943ca9150956b01cc038813700d6135c14c857d0c1d1bde0558e5f01ce00c4a2d8dc52702292c30bd4610272110421f8d0f1c69155e35481310d0644942ae803681cf222c018843d110e02ac1d18d5901d62aec1ba8f8f01ce1b3c315940f23d2436c17382ed151e0f6c1f183fb0cee3b9c25d84a1099e23fc9e240e781ce00c421e8887074602ac7c78d5901d614b43299101240e249400840e7815600c41d18d5901d610f455d83750c2e40ac8e28fd327e6155c28086830cf204c444386a90b06161c2c585b7153e20bc47f83250f2a21f2018c0e7110e222c99a80ab01ce0d44355888b110e2ad49ff8657241a483c36986cf00620ee456f8de918322fb461793c117922cfc5ce91fb0dee0e040ce831b15c92b7e90687a515be3062572c1ff24a12b7e5f68c2f27822ecc5e48b9d15ba1c8c1f383810dca2a8c5508aa90bd626dc4e8892b1fb63a748668ad9a70a0c5c1e64ab5910e222c0738ab526690ad607183a905692ad6443888b0156039c1a886d30d9e0e9c55a821f06f2038c9ff4ab588c6503a15acbd51f1d039e01880e7110e483c44582b5185e44e43d283c310762f249018ae4856b221c445803115be1e4c055865301ce0ad40248ab515e61aac875844f1a8a2c0c27b853f0b7230bc5f68c19181e2f246108b4b0c8e2b62581d1f915ee18ac9f34af39116221c3299101240e37249d59425005248840fe4ab5959a43ac55a4aed9a8e0f82574c55d26b220548584ae597da306456a8b8317922d9c5968b9d26320cc410484cb210a27045278d371b5a2c7c7c58f9e95bf039c1e1888711160d74443888b01ce02ac15a852c959b113c7254ac790fa21cc175832695630cc42cb452d97da2d2c56f8b8316ce2f6c235c8830e250d765f68bdb09924c62073c095015600c41ae8511046a039c443920f11922ac435586cf0da611ac6078bed18322b545a58bc9165a2c2c84a852c88d7194c44583b9008e11ac18d8e2724a2393408d82ed01ba4bfc0134ab1910e194c4458c13240e18b431783b91b9213dc06e89f115ee0c6c10c925081cf02ac018835d0ca6222c2888235110e483c4648ab1181e2ad43698bed16962f245ce80e708560cc414a8c951fca3c741f29252956b3c34903862f1b9227c2558c8870ca6222c1dc804715623c349038dc908d52ac602386cf0da611ac725831b1a864942464c653074e185c55a902b240e172e07589f08b372bdc0768eea81cf20ec5f68c1915aa2d2c5c18bc9173a2cb45858647066210ac7a48fe5148a2a8c1f283f107e6039c3558ce3119220242e540e78c5e407464880e728c243d4177918686bb221c617888b06b911be9cc868286bb11bc01888870156166c1ae8657241e2fb460c8de90def2b545e48b9d17b62cb45858b3f18421dcc215833107020674680805b13d6083c5278d3703da3e9c6f590fe86bb30645f6804b00621e5405586f70d0a3084a2d880116962e0c5e486ab0d9e1b4c461838f06b91bde5a58b8317922e745ed8b3f015e10ac5ae88c48b371e5444380ab241e1bdc35586cf0da62fb460c8ab10772166a558cbc9173a2f6c8fd87230ee613247258293063643746a18f1d04ce494c0ef83e51f79)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305210dc07901e20f0c445888704360d72112ca5328ad086e00486e300f23b7c443888b0b3a1252078c009120210f41d18d5906ea086c07886bf0d86503a078c3a3087a0024480854b01e206ec331902707f6127210dc2ed05ce0f8c25081bb223503c61d1843d0012240444592470a963c0c6f981bb0cca23343cf811a80f3222c443800909ea23f403c86bf0d86089407886610f26177445391751562086c1dd810d0aee3994878421b8f262ac45e9825e81e308941e1888b110e0d74112800900f21b0c35f84f511fa222c44386e30f2a292c02591fb0636143410d8ab125ea3f642ed826901e20b243f5421b86361e54445888715ca086c82780f08a1b155c7254225801201e435f84f511fa089433087930bba229c9499174844b002403c86bf0d8606a435584f5110e2cdc6d28acd1bd22cf20d4c59b0a1d01e627a83c31116221c004822500f20d7403c800909ea089444388fd241e1e540d4421b86362b9443a8f0f15d21faa0d4d1df17b62fec60c8bed0662145a03cc00909ea089403c821b110e222c0d48de91b4a175447e8a870d0a2f6c5fd8bed277613242f3863b1d3508963c9887080f3221c004807923f6113c34a924709ea23f428689250a96510c88d889f0e3e1c6c1be85db0cea089426e84bb0071249610d8da5110e06a4004807923f6113c6f483a9124a43841ba80c103fe282460d8bef17fa403c9c690f717b92826443888b1bd230645f693bb1531086e004807909ea23f43ca859b149621c428785d5141204e4a21911b0e3a33f434790f10436137419092c310f5282633e868321e20c846ce454ba48e446c1bb450f93e228520d4c4f50786222c44380090352294c2a591ef051a1f6c4328c6121ba105c287900914122a3e1ae8a4b91fa1e546814a09835247ec371814d0aaf107456f454b911600245668079002627c47e9850f09b628541bc900907522a2227ac88b110e00245f684f50d7e1b0c8fd8557169a152c2cdc3a72055155e36188870d7e47ec4458a8f0526155c5048ba31fb22dea2abc3db07c604c4339867708362f0227ac88717da222c2ab84f50a9730bc5ce8de917f6179c2a544f58aae20bc56088871116483c00480790b36113c7bf84f514962cc48544a4b8012221c7bf85d10cc21e64671813907b2335c52585ab043619e49db90f099c719f434193b30b5614da2cdc009110e01e42ab882f1582222c92386950b362d3266bc5d10cc24ee420b8675247214da2cdc3a7236a449c8e284f51495155e44588870012166c52985e30aae2e8c17b8b7b8fda0b2c55687b78f6e2bb22f1ca53248e1a54098927f0bc6106c25593631495294e030868f2529166e004888700f22b04330888b183251042cd8f7f0ba24fbc2ad86850d1e43c455693a919561f145bd87990a6e14fc25e804714a5166e4438c192882002403c8ac11116491c7818cd716f61f149d3837d0b360dd266bc6610f320e9c8da88a706ee4fbc3888db322352b064438bed00121b8c24a4a8f889e2a3c14991e91ad60df41ba83a9158132569738f1d0f7d32469d083db07c60b0c9f64c77a6962fb462fcc2f167e2f6c9098c1898231dbc60887c527524d2a62ac9010cc228e46f98ff0862b175c38383fb062a37bc0314c158052018c83b9303149613d48fd4c1397f638745a54c11809230646139319097a3b8212fc79304be47ec43d887d05e22f568278d2095633f64558846497a71e4c12f91fb102a21ea504c68f0aaa508c7ec8a0908c92f068c2847d28412ede39587aa953b30bc6138bc916ce2a74610455788ca1b0c09b90a30aae45525d1d3412752119487886c325292e562a8858c95bf2fec5f68ad5185e2cb45e48b9d17062d2c56f8f310c7a0fcc1f889c119ca372c9f84b7b9832309c5e48b831eb22d9a2a5cbc91706152c5aec3311ead2b7e5e4842b15bd13d62e884f50c1a4ee2529cc19184e4fc43918a531d252d56361814c968707d45a0d0130955167647e87950b3a340c0254b3d97f62fb460c8c2f17b62cfc98a4a87950e199438b4b3b8bce0f4259bc6bf162f1b0c8fd4b1397f62fb45ed8b8316ce2cdc5a54a8996263c8c5448ccd15222c5c59bc5e70e252c9e19382b905860f6a58dc2c903f52c0e758806295e743c49924ae988363ac2572c07100ea0bc48f483e307b609a409884aa95bf2fec5f68b8318fa2d2a558c2e910f52a1e38e94430cf929de647828f050a4c940364315862a147a3cfc79f04c6128251fc3b703762d5250ac3a719fa350c1bb4a119366393a506c9010376199438d486d90da2e3a37bc6e3092a2fb230bc3312399178e2ae918d21e2320c432459b8752446a2abd3a9051a320c1f0454b83ee361a24acc191ce6513460c414d815604dc34a942900d502ae03880731db901e609b8451201a43c4a1d400982a20022018c0731b910026055803100120d4436786d3110e222c24a865300f2448c99a40798ca6222c90788870d56317c5f691fb0a964cd43cc8c19185e01e43b88c2680f34cd47568c0f27fa2e745518aa114a228944db8e33184e0534545804709be01e20a6cad517662cb45858c2716961c8c32380af070a377419e814d1a79152e32982b5088a0ddc1ba862b043e0b9c0248079112a152a24ac88b110e02ac00483510da61b3c0188495266a12be47f83b522460c943ca8657010e) (q (ReplayFast.packedGroup 6 0x110421f892501324e5a018c887001200c43c693c5013300243c6888704320d4409b813907b202648c68dc518c10d46004878d110e0864341867d0afa15746e286a9268205942fe806b013302641a84031910e08640048925111600c2492c1511a8632ac3b248cd85ee20d2464c7f30f8e1c942cdc7a928662312242c2f30ed9086600482190f0e166c6c884848b370864443869500121e1c2cd807300ea206403c80f11b021d8c28185a500de08740ed8efd07c604c446488ff07f6422443948c98f0e2c9c760888b083520be98b8c0f17f62f245ce8d7f0c35166e0048787090b121441788ff110e1a5400487870b361bdc3058531156a054400984f9063a206c043448580121e1c242882f9b764b5c0084485910e1a5400487870b361bdc30584850972135c341881b02621d9435482e70b16160c43b46f7807200ec3b4460b8cf219f409b8151097200ea2cdc69506ba203c78e8aaf026233ea242c8870a6200243c387690ec6206c8f48299026e222c10dcf4707bd08660048485110e1a5410c821b00e6141c31686350cae03b41d18375113608a472f92c30ec5086e0048485110e0864445821b0b36491c09b9397286e0a3c11383db07f207f466293c48b37002444382190d2a182c10dc69500121bdc6e28679231a1ed46af80988433002424288870d2a086410d859b07ee20bc3f5807890e3225424d482f803200ac4438efd043a0fec2c1879fa78a143627e91f687ef0024a168e5f048f140c61f421b8432002424288870d2a14343cf87eb00320024443853109ea0adc2848761106a0bac58682f1048e0f6c1f283f703fa3b7c10d85e28f3f143400488870d2a50b43cf87eb8f1a4f123cfc4f50f3313e49e2450f876a088418c82668a1b086400488870d2a05346e2835d210e1e342864219890a002464782190a1e152ca16867900ea16bc078854d0b56382c3c783fb22fa1db22f1d31717f62e745a58e1d170508662428887191e002433c867d0a8604dc2f1939714ee1e64a16856111160f6ca1b822700c20f940ef81fd1fa23b7c6dc878f007e1fbc94882190f3e1ede8af8c208f3f29ac4db8b108f3329dc99283f907b5178e33e8137090a221c6478009231a4a541fc8eed007200ec557806d0ed24ce41a84485801212142f188870d2a371472f879f00e6141c79a862d0c6a1e6432b80ed113638223cfc009090a221c34a8e5f0bc6371437b8799111637247a390af272d1e66298942d259212ec2be86a9160a44fa37bc695029a421c00980110131178e64786790cfa178c283854b0b5e4e6470580988bc7323c33e888b110e04c409b85e3272e29dc1ed84ab286e182e964862d113613d22f1c67d026204dc33c8c8f231a155404c927f0aaf12aca1b4485890a01d403980090aae1e3427e8d810b52178c44386950c160064657802b23ed182e72f8c408bc7121400485570f1a03c433c4557890a002444385570b364f122abc8870aad166e79a94511b89155e00484850a1e4f122a5c07500e6183433c450f991e208c8c68d5f00dd1216004888711161a546e4850f0f1a12146e28f4706ba0f6c9cb84f5051e4532242c0090a1e1e349238131110e222c6e48695090a4e5c27a8a7709f200ec1ed84ab2435143e443854b1b8a143c9e2454b910e12149e2435d8d2a05348438013002200ec1ae450f8d2a00240a690870a1b004c1a844f58ed21d8c17a8834892b1e3c78444858d2a00240a6918d06a21e341ae803b0777357c412801086bb4b1473143518a12398c197c82523f50c5641a90b485ab1fcc5f342b78eca089c0ed860b1c59091e3c6914b0452091a12fc76d1cc6076c30542479d960dd441a83a921c508965e18abf16890866988934316fd07d65e187251fc506a65c68b9317162e5c392918282a31da48f48762807f1e3c2848caf007d03c62d785ab0ec501e63b285b30ed100fe28480390ed100260a88009241e00fc16a86bd06a100fe4458887001201e435e864f1e9e18bc0d4803f120203c49039149204e27c421f822481e31af431781a91b26468434790f107f6091c1ed843d087e0adc71a81bb0b4a1c7a01fc00900f21af4327862f007e03c43c989e881e301e4004864f0d7a00fc903862f035227c40788f4f09ee222c44381f525ea3f641748219065e2d3410dc799077247aa10cca5323de4ea4556805d08361eda0fac6bd0c5e06a44f886950bc60264417828f1922086489c41a9826e063c92340f19116221c88088c901d64eaca1281f516860f6a01fc07900121af47a784df0c9e0f0c44588871b264684347803f056e2a3c341813718ee435c2f1403f801201e435e8f4f23421a0c09b864f1b2643c4123869309be18bc443903f010603c447e8c950e3e37a42dc85d5035236945ed8c19185e2fb459f8b67169600fc324851a81e3002403c86bd1e9e468434181370c9e364c87882470c5e222c4438bed01e23dfc655837326622a6c9db8b4c81e3221c35e8f4f09be222c2f1934b18bd01e69078887001201e448080f104361aac35f86c304be19845f68b9d23f60c5462a889d17ea0f941fd868f0e4206ec609425f8786222c44386f70b3a0d7210dc07901e2002448083c31116221c10d8661147245248138225088210fc8fd85d1090a1c5c38f88a721e206ec608422587f6491c34a822507b604dc098882f0fca) (ReplayFast.packedGroup 6 0x2ac01886c302a22494244828509af209414987c31ad6157401d44898d863fb400786f6850b002405580310d86249435e9397065e35ac14282191c7246ac9e8435185d60b9c3b2432f85da0bc43b242858062002436180ab272e24940a8888b044225041788d6b007613e417889b5065d02ae4438009006216d42d887630f1e50d405583d909ad02ae004888b006216c42da87630b5a1afc03a8073113602ac79a8aad1b8a16249ce8247268d02ae36786bf00ea01cc3f28085048e2b249ce85311e8e0a648c340318062002405582850f0e23f440c85d501e221ec43982c522d10c5626e8b7e850b02ac018848906a20024244878f0f1a01341428031015612ac4438315111601cc34790f107f60a241ed843d0a1b28fc58944dd97d24ca45a38b630e262f5a244c031050a002405584ab110e0c54445801900f203c46f9821d0cf24ecc2448b1285ab0b545f44285815600c426e828506a319e42d19238850b02ac00484dd0f1e00c4443831511160a14878828909ae07747a6835107b51376004803101560c54142888700f2087426bc229043112ae2838f4e891317442864315801200c4055828500ea221c18a84890fca0214123942d02721a54341843d0b5e2822244c00901e219e4341868f027201bc28184bb0ec616a426e835d9be62404330853f1472012218ac009015600c41428887062a1f940428247285a00243c7888706a21a5218ac031110e0024055888b050a01e407886790d061a3c09c806f0836140c25d87630fde16a437184dd0cc214fc5928223008e0d72142c55b10464642055c031001202ac3c38315050a00646dd8011090704dc0194285801200c4055831511fa1e1c04c86f70c162bcc347848307f60c8c14280130882367c7714483806200240558787062a026437b8af309120a1426b84b909050a163c38071050a24941ed448389120024055878700620c5404c841b110e222c3b181510ed2206c09b86e309060f72244c00901561e1c01883150132182c37b8af30836221c44588fd0dc60b0c64188751036004c26b81370972491c3b48483883a11441168a4b15bd0c5640791ef04bf0a343ed87bc845f006400a8071088220d412f41d983ae07643b288cd07b502ae11780190062221c0558009111600cc09b8011286e0a3c18a878f112a22740fe82c707b62fd41a8c41d15390c5600c8033026e0044113828f286e222c44384f5124a0adc17583db062a0b1c4808df303fa0ed413688a70a56012a18ac019150e158433c86830d2604dc2ab422f8062221c0558009045e1f943c7888b013207e4a16841b06a22bcc030930307f24e5c09b941b0629106e9648f4e86a30d441174315813250b43c7888b03f2221c3f286830cfa12e48788315050a4da41ef435189060024445878d0f1e01340558031112a226c44e83ff06a2106c78190252885106e9238aed030a4e5a1a8c3510836491a241c0090f1a00c4443888b150e02f4055878f112a226c44e923907fe43c415e821906a20f8c20dc3751c7204dc7e94351919a113c0c291e2845f02ac0188887001213d444580990076182c25c84f90d1e43c426b8071124a08bc3f2835112024c0c1fd929903f10d46018888721e20a14349835107b50d766178b9d179210ac56f435180121d943f7888b09562c94197c2eb15ca099c1dc804a845f222c11582210fca07e49818219985e477c5e4842b153905367338b56815700c400480ab04321e34443814d23de225444d83ff030a0044a1b82c9210d05360a683ba843302ac14a8031110e00248f7888b241e086420e892508a2110409b83e107ca0b1c0ee821d083508660a6835d059250da055c00904321e34018888714a647bc05e80ab065e323c117800f1906421a197c32f155e157455640aba3de0174445888700e202ac5aa806b0bfa061405f88950cca1c7a10cc031110e002452991ef111601741a8807101562d5403585fd031e110405f82190cae34ca1a8c9250d2a1bdc2ae8013104a2ab210cc0090062221c529888b23de017410c807101562d54035924f0bfa10740c78185045e1a1405080bf07ca483c1a887690a12393420dcc2723be2d9c5e493bb06620e043f34351a41e08b47268bfb17da477c5e48bdb06620e0431d8ffa84330864492835d083649fa10cc45116a9026609c8099191d00c600480310f0e08643cf8015003236ec1a880731032364403c8d810ec6087411481db2542013423280f3111623fc43d8489090611fc45383e1216619aa50aca1517d92a1e02f8f44942b303c31c8bfa8fd72efc5c9914716f11e7e00480310f0e0d4440c80f10ec61a0c2818ecc86a300c4443821900121e1c1a843f78a621aa414c8167230d0f662ad8a148063221c1fb803100120f643f58e5f1db2002403c821d0f3d28564118cb293d316bc2d58e0a87ef00c403a8219001227a421e83f70b5e03c4504c5ab21690fde018888707b21a0c09c83f687b30f6400449e9801208640188887111601d4039846507b20fdc09c8c8f0a623d1c74243d99e6a156c6e28678813331c472d4031843200c404c8441087e004204cc88700120f643c7803113d20064004888b013250dc0fe80610a62381a4f4c00907b21e3c01888870012222c04c8011286e394c84343d98432221c0048351924a110404cc88b1b9100c610c80090062))) (q (q (ReplayFast.packedGroup 6 0x136436a8b19253e228c94643bb843600ec1af803100120eec36a8b19105a48a210dc031001223ac221888720da4a3436a91fa807700c400483f90da21b5410d878d056e00ec007845526a50ade00c80110a1220b4584403b80620fe436880f30012086c3c6878f009a1dbc36a82850076115494688df1142228c44583d88077004c42e8fd315222a0c6668f23003600ec2e391e7143e1f1c6e68f7b1d29086e01883f90daa002415b821b001e115424242b7802246b441682b6843700c41fc86d50012086c46f850d08aa4a3210dc28500620fe4368851f01e61b54004850d105a1154036876311ae12e43b2832f11160884026821b09122c4a10dc21b0d0112260988f0309124144257451f80620fe436a80090a06143600986f68a0720b403684f90ec50fe614280310012135c1fb83f909b2004444a8d4e89b300243c6828507ee002401884d709b2004c42e91e31522333400d87ef1042287c26ec725206d13660188009105601bc1238c571cbd0fde004803109ae005409c8c8f001e1a0c415855b0a9a315c1fb44d788aa495a1fcc88b07760044004803110561d8c28380f300f208746c08c5707f2353a257c8a5022112260988f030382044a1fcc04d112e22641ecd32f16250eee01880090dee0eec492925700250eee41585030ec50a16018800911d21b0478c8d4f110e11548fd4207950e3d1c9fb41f99386378a055c7c720e900c601882070d8600240fc878701561b4c6c18193026e01c491a8285101e50a485b4285801202ac0fc820700e200c436186d3026e064c3c38d83246a0a144458219110e0eec1b483e307ca076c3b4850919da0f5e2f18bec877701c426e42858f0e00641168765101e1372103c009006207e43c38219040e08be6dd8010840f02ac00481f90f0e23fc018821902a208bc36f8627114e0e8c27f84af0a0a2494445860b090a081a117c219045e0044244422f90360c746d58f0f0e0e147a0fcc03103f2064c09b80090156061c038822f0f1e403444a889d26f108be01881f90da6221c36180730d560a1411784df0a1212e411e8685077508be01881f90d861b4c1428f87032604dc11794290012221c0c886ab0ec63b7c1eb806b1ad6027c3dc80a1047a1a146138bfb17b6303c7078d6f1c7d0f5e2ae84bb126e08f2142c03103f21b4c0558193026e08bca148009110e312c36181910d560a14035809f06d2515c05081630aaa02fc11e8df50d0a00ac2c191f709be2fb45fd8a151af10eee76f8c2717f62f6c6078ce91a7e38fa142c22f0aba00c40fc80090156064c11e84f90976161ca2b422f806207e40c981370da601c4055800909ba01c40398835003208bc83782b6844f0ae414c41f983f2221c01880090fce089c1ec8010844f002401880ab03f2221c11382850fce47ec44387e70f1e50d42d685b51e6a443c11687c31572329421e83a307ae21c2142c219124a054436f85050c4e518457b87e70021089e004888b110e1af435f82270f1e1e343f3804d1fa627c45448e01147d089e35f892502a20eec35f84d7091107e64438009044e1e343c780ab0062222c0fc8895113a0a1435f93c4850b4e5ca1b8f4d17e907e600482270f1a4f1400482270f1e222c0fc87e50f1a02ac01886bd0d7e4e5c21f9303050a50b428485631ad50a1687880ab001200c435f9397044e1f940428017050a1d7c25c80ab001200c435f9397087e1af444582270f1a1e3c02693fb0a190a1621f8563097619dc2a8860e844f00240188219124a4e5c1978d6b06a20544055888b050a0064a1b822707c60f6c339867707f61f947a683b504da148401f84d90d7a17842c64285801200c410c8925272e0cbc6b58151007617f496484f907b600240558df311160fe40fd850f162502ae018800901561e1c4438219050a00646dd80110d8604dc0c983692852155a34aca15105d155e4458f47150e380a142c009006202ac3c38219110e222c142880f1f86097c97d81310aae1b0c34a4693971e21b430d4557924a135c7164285801200c4055828500e2155a142c787111608644438925050a1bdc0078485865e35aa142c7870432249400b80130bfa206c197835111fa2f5443a42198b6216d43b140ab910e02aa0eccc290efa2f72055c0ab00620024445828503b21e3c44e8485026e064c91994290431121600480310156222c14281d90f1e0044a1b828f0fce3d341ed93ab043107660ec8071026e064ca148835056d07664928011286e0a3c3f38b4103b10a16004888b015600c4142879f090a1f9c8fd81370d2601ac2ae823d1b8a1eec042875b153d12163cf828500621f940428c6b00121e343c7804d111602ac01886df272e121431392c90c5604e404f889d1c4e2bb40b18119017d121624280088f3f002405580310f3e2c5c3f3d087104a0a4c3e1867719ce2bb23cfc0310d860024142878f01564e5c3cf875f0432227422783748f3f0a1400487e5010a121605580310ac612146b593e907c5121646684848bfb1b7c9648150850b0a140558031001217f43cf86df02a22494a3092c88f3f17f41428009111600c409b869583261a4c37b855d047a3d1c1ee46938322064c684460b8dbe4abc0a845fd850a02ac018800909ea17f40388acb065e24946b592c88bfb00240558031272e155e09b819309bb423c1f142858012) (ReplayFast.packedGroup 6 0x30c435583bd010208943928bc702ba05545cd415d82e62dd20aac5e714462d22040c04d0da24ccc33486d70daa45e40e0815502ba017c0b0925b0d022be4040414d88aa447c44940ab8f1627c2042c6d126660214004803b029a1dbc32580ab111630743928be9175e302c5fb8639178a4ca441686ab16fe0ccc30e856b173217f446f8c2681571b4404293330012053401d888b08c206f433b876f0d560cbc055864109c60ea494f40ab905a02aa33bc32f0efe2d4a0decbe7037a2e92325c32f1b4d0536042814d1c5118765fb882d0d56098c26f8ea2829b4ccc042803b001205344458461975a2f0c4168b7d08c212dc5b0446186120ccc1f381eb071a34ec610841d11be4a320a6c4612666021401d80090da2222c416814d1f0e1e3425b922909c7138c30e8b7517762d6c5c783e70f8e107c83a461d8c722a5a271cba90c722e9a0a6c82d0d5605343c684e3065e02ae91480aa8567179c30e40aba41a02ac5dd85e7056502ae325841f0cee2dd45ad83e7015519de2f387250ad5192e5b5887116a115ae20f8b4f1d46221426f89c91b161d9a271c78d105a1aac5d08ba716da1c943e3832f240a2d4c3a1838d0612293452b8a2d133a090c0ff8b330ecd053619784e311be17f40a68b7517762e9c7f7817289c72f6c9a58dcd1792293c53e8c0f1bee0c245b3414d8bce4834271814d16e1138e39284e2856748341598b6e89c748342f387c728b911869998085007600245f38ba5111606f65b98bb9105a1c943e38461179a1e349148bb916e60f9c0de907516b212de110894088c3370c5ac832f8f1e27c2042d31d0109078e2f38b29160e0ce44d489831d46342c4f68a49149a137c2b584c51fc245143a18263019e078c5b240f3983e30943e38beb17f2179c5e38c0d16522c1c5688c310a2237340798a4d14aa293c3438689145a292453e861b0b8e138c6fb8ab90df1021699986d11862021460f8c25181a2e045e38c1709a21dc422a83c3184a305c3f8872b26662fac35586d117f21cbc2f382cf1cfa0c4c18ac7f10bce1cac73e84eb09da2ca45688a2f14b63f8455a8ac2862730943e38c170fe22ca45688a4f14d23a1c4188deb0002016449f8a13134e09fc33b42bf8e4a2c8a042c82d010a4ccc3688c310d56307c6128b8117f22f1c5f583130efe0afa189c82d15d22d9215fcf7d03d60e341848a4d14ae28b44ce824303fe179c6c6861a84c71e443b54085a6661b4419784d126661b4435580850d0a03ca09dcfc517d103ce5ec8c1f184a30345fc8beb1c7e12dc6e64085a666224c19780f3010a234436a86d10dae2a2428484b9002e1a0409d913d08c222f2079c6d113e2013436b882d266619a43558765105e08ac00b80f3077a4cbc3258314810b1b5436886d7056e20b4197933315ea1aac3d18221057e02143b68509141212e45ca83130d02018c0aa8262857f1e8c110882d0d561184828826305f20a7615f829c84c71e8c334826104c64a7c8bc8b8117622fe45e38beb17362f7c5a4432f8da20cbc4168a9e8cef1ebc3788ada865f115446b890d0e120cbc33b470998ea19cc38446778da22a7a197c67708aa235c486832f115a0f6a325cbd9181a2f1c5b2864b169119de22a8acd08aa235c57a8b37010a2b7c2c68677115a2bb256fd28915bd2cde22a88a911ad2cc689b849e960b2c143414b2788ae237258bc221008e09a2429c78910a52c3622c93e696130c6c87d4b058b5612e40194b0387663d0a57bc05f0aa201ac09d4af388aa3ac253bca77219d1bc62cc84a88ad715c42b586f095d31e448ae4ae58e4a308256fcdef16052b3648688d695971e441334ac998e64cea483d18d0cf219f42aa812b1e3a241a560d18d0cfa142c0c48cd8957f26d45c14ab9833633aa55ac0c103fe32741be8b9a955f0c8413782c910ed0a3e008828f235a0f6a54fcc1f184a1f1c5ec8bf9183e30346128e55182d2a7680b88488bc71b4403a85070c1a4aec2f14a99826a00ca547c44d23c52a269a78150950f23743068924950701cc3cf4a5391ba294c22c82231c5a16ac3b34a5393e21172166cbd90efa3092126c31f093209341664a3f96ca2f1c96e8b80942b309c5b38e1b17911ede53487b7184d282600b84b90ebe1a0417c813b00ba0a724f8c82d22b927a64e889b597664e145e44247848e004a452c82b2675228e0d78e82913b29443a181eb170121c65558cdd1ef921b61a285610066017c8c0482f8daa1b5c1fc47e7834211d23cfc8dd031600cc341875b89721d8a383c07111ba062c0198683003212e485a460d90563262305c817195117f622c928c853f0a7c9ba45e3a3e218344f490468b5b2f245b38bb31dca2e0a2b1cc0723d235022abcb9d083e14865d98bc9181e2e745a58b831a4e2fea28fcb5f1755143636a8d4e89b323ac36b915a895f08640788682891320948ae4485904643ca1fcc50902a10fde11183a707b3354c76a43bb81e212e40a8439d8f1e088c1d389410ed232ac76a4285974e2e949938b8721a62ce210dc8250f8500ee018803b0dae115c96b403b8062002401d878711ce35cc9de88171c5900ee018800904360a1401d835f08a60f641dd801702720fdc6b583dd0daa4a1458c88df253e14cc1ce820687b3114c7658229253a47443b288a311ad0eee018821b0076114c1af80090776)) (q (ReplayFast.packedGroup 6 0xacc20e823f181a307c5e387f50e4a1f1c4478b6506122e6c1c38b0715a22e0444e907513ce29fc1f883f310210ace03687911b0103ce0fa8457010239fc036933301e61fbc415801b801e006a079c88f0566020473f8c25266601b40408e7f03ea107422b8beb1c5a163c618814d15a22c1c5948c0d17f2307c5e38bd91702041c0798dcd26d63e543588a570d121a1c37489a4856f087403c42b3a66601b40408e7f03ea1dbc5f587a318620acc33e8685020e3e52159c45702724cec147c8d5051e01bc10e876d0b560a764558678851f4ccc2a58937048d09de612823f8efe2d920fac08111ba01b496b88a4829b1df45ec410789922f62042cc4317c5006e548885d002600446668a1f09ba006a036d33300da0024040803b00e220b492b88d508b2112c44a8a8680db30ac04082b300da2ec404081e3029a2fe49998beb181a01c403a8bc7010a4d3422c8829105a47a411f925923e2041c62e8ea70972336431680c101c62d24337853b00924a9c5c0833307ce2e240f04099969208ec0f34085810205345fc80991052021477440a791524d0204cc06d178e02040f1814d17f230345d88c1f1736107c19c8c2526662fac583807100ea1c943e38099182e30cc3f88d2d014e2f640ae886d19b218bc26f86551ca22d2452d8a63071208ec52789c906ca083c13b415d802e0ada04ccc1f26662fac038807524ae20b404c82f317b202ac6e6886d14aa3364668810589be33a204cc07100ea495c41684ff05e63364055886c80db020422a88d911ba0bc403688ad1b5101b69998beb010205745c0814d053a2f1c5fc81e3181a2e6c9b58331020a289c4b189b9163e135c5cd933317d6309460b8533183e1fc4395807501322ca45838ad100e230cc3e38d2d25ba2f647b282b720b62d24019806d09be195408e828f1ca23a9431783e514c6030472790c918b5041604084d7029a305c14e8bf903c64ccc5f58c0d1cda297c082410780ea21b4586806c810b23541778084820b115477487ef00ea0204299809909ae01c46f48c330e9e137c66c862d20b603b482581f50f3604140838e430ac62d8457e8b62856f13dc82d42258d62429a0a6cc2b029a1844999822509a10ace2258c3c844b02040f18225178e0a7622a8c3c844b05343089333044a13420decd15037a30e2112cfd7029a4ccc3088c31059e02042998455181a307c0ae8b81040f305c61287f116522c1c56883c30bce30cc3e382070d621ab461c8f6b14fa3f34424884b060e33ac3d68a75125229ba103cc33182e1cac61287f10786179c73e820706290576201815c840f33946198a750625078e40f8c9e83833174971415d94ee2bcc63a414da2b22f1c99980750c2220b4040925705e601c426b80ab1fae179c22c82ef083a23548ac8e7f18620b3c606814d0d621ab45688b0716522ec46128b9b18720ce40f180891a72057460f91410066026c097898313d607045268a2113c627046e68f01037a37b45ec837f070e2d2477f8b6483c71ab435882cf160e2ca44a38933187201d4308882d05e611645cd8ad105de1074038806d124a0adc3b7851115d22d94184838703c6279453e847902921bb4740807c83c70e1c1848b0715a2179c6728f01037a279c4cc89c303ba37b40ef9458837b052c03ec07d19d6319c1f4847282ab0fa463340ab802e02ac3b6414d981a3f5c308808124ae116417991591cfe20b426b933318622ec46128b9b029a137c8f38767183e234c3b787c701e6078c5ec414da4ae11645cd84d717620ce473f8c250bce186c5198a37140a24ac0b98c1f02aa05345b241738e4a3a8a0aec7bd223222bca1740ab897247c2040c6d50dae02048fd88871d56020604080ab02e64ccc004815d224220a411588950ec900be0178ea082e702040559333001205840ae912111be23ac2998bc917662e745b3841f070e057470b93330012448446f8c2702c223ac299888b0b5905863c7848882bb4ccc00488290dae1b5436882f305de24948f387c30f1a4862055c081015630ac472877881574ccc36880810a66134404080ab1bca30aa055cc2b26662fac3688bf90bce3094040853317622f1c6068c3110521aac0558c8904561db43a684df02ba2d944478b8117a22aaa0aec081045620a43b684df0eca11642998bb126662fac3688bf9181a30c436a86ab073205543c88b81140227fc502866917b214241f383331a6e28b452385c70aba078415986f9103a2d24060819722c102ae9998beb0da22fe42f3853317621aac5cd80ab13c627fc0ae8b65257e137c0aa415d8a6605345d8415589121e446748bd8829b107c63d81e6815728b462c8bf91736186c20f84df23ce4afc0ff8f8116c9021645487bc81034ccc0408085001223ac8ab408581021b44999808509a230ac472844b07fa0f6c17888d6810b02048ac8c2a81034ccc042881f010200249118e1681031b44040933309a202147e78c2a81034c7404286d50da21aac999808110a636ec2818017015605340aa822b08b244720aacbeb1862207c9068bb1178e2fe460f87250bce15ac5cd414d9b76207c18d822104c6053458b826915960efc293845916120a7443b414d903e00a40fd82f90592234443a40ab802e4ccc22a8139223e081c5764081a6660214055814d0102116488f8c2a81034ccc5f58bb10da2) (ReplayFast.packedGroup 6 0x303401b8081015a1354612809921de209c2ad91f31a1e313c447841d2602167c08e88af17022f1c26f84fb0f7e0f9c1998bd904e20f2c6744099815a0374606803700da020499d8099062a116c77487ef01d6336426f8c171cba2f1c26a8bb126662fac619872301ca0e645a4888f22120ddc5c081ff06fe0f9c0578333197a1d4a072c45b065d026699d8bb126662fac5cd809919b203840c78b49187a223c5e39367170102665cd8bb1212e2f1c20f84df01ca305c99d84d5184a4ccc5f58c330e4604943f7874f14c233446748bd907320262092d33b06263ba2072c305267502b606e8bb126662fac6068037010202b44ed8ee911aa10744728bc7077e039466c80e3013103964ed829c815b00dc036808126760be477490f9106602b407592b319b23b2c0728f68815b020401b806d26760be446c88e5178e3ba487c8833184a1fbc60f80dd181a2e6c0b5933317d62c1c56884dd17b20e6427f8b4919b2167c32383890346030459585430cfa457c3428c7514d629bc53882a112c2292449580f70df641f405640dd806e01b404080dd1856114c46c90e505e60a3c872933b037a4acc88440dd9856303401b806d010204941798c1f0e4a4ccc5f58c250f8e0acc66c862d03ce4cec06e8c171a5a2f6432a83bc81bb4cec28680dd16563e6a0f3c0c103ce2f1c9998beb08ae324c09b8fb301c21fbc341867d1a2e2d242a188b317020f7c810827112be29a43d742b3984a0bcc60f872526662fac1f68c17056634b427d8bd887db141c282848326750fa64e88abe878f01cc28385e30a9a167a1dfc9db1d1a3ba21ded05b1656323c34188ab0b5e0f1a14ec5ab053a2352147c5af05390376283862d19b220ac650807301ba19541478f82865f0cbc46c439981c24242197c8ab15810c1677a83051aa10be60c7818b160a336201bc081266600dc17c8c0d09a23bd441088d5065e156c79a910f07321f0c8448c251f461db426f84fd17b21fb42ad87c304e210745d8933317d64c0444788af178e33a45c0867f14020ccc1f3811d14690cbe01b82f901024ccc2688c0d186201b4615832f062a3bd499d818b20d210744108bb126662fac26a8683184a150c4478b8117360ce45e38bf90bce4dac1f38a0b077e379c1f38d3706a60d546728b29160e2b447808aab16ca0ef40f681e5261a1a146eb9389121e41e410e8d8d09650efe19c89c113ca3acc63d81ff16ca1d94947876c877b339469b8a930c010e662ad8cad221e2b147d18764865f3bd44108a8e81571fec05541db83b608b218acef51042116c8f1431391aa0c16455924e85f300dc036808126660bcc17c8ac885e70bcc99d845721362c9a17cc8270ab63134341853102624342179c82711aa156c62689df115e0a343df423392fe075c119420789ba2f6a0e9c93b1bae245c0e980cf15ad00de01b8c2a812f237422d8a53189900de9998081006e025c26881e791ca427204bc0370102025c60b8b15184a1dc49998097006e134404090e5162a223c5c087ef17d62f1c6188c2508a6305c60f8bf9181a2ca45838ad1153e081c28887c725ba0c0412e8b651096289c4b189b914fe3d947198b4915860e940ff91d0837b439422990f91065025e01b806d01024ccc2688097184a04964708fb31aed025e04b936b03cd025e040806d006e4ccc268883b05662fe45cd8c1f1862025c4e08a2f14b629f40f38c1f182e30349998beb0bce0894040806d10760acc2c78bc716522c1c5688331024a28ac4de8b1f0ee21fc411f880307da30e442487c918cd04962c7883b1866179c53a8331044a1fc40de8124812f025c0f341258fe242341b28003000a419410890191c6629fc11f4097982e1dc4672858f182e1fc45e38bf926662fac6068b29160e2b446188097146628dc7368a5f139208fc72888031de6376c822846d1871025e5fc933317d6179c6728c31181a29d426883c3044a0cc4527883b0bce305c5948ad11d0e25d46f580cf0152247c0928096856720cc593933a855313b4159423f860e1f2c42541bd9ffe34542f38225084e30e407987c91ee103ce7ff8d15109621248498cea815708448d74037810200dc47288d91a9e4dfa01bc0811cfe30940de80f317f2307c0f38bb1178e4ccc5f58c0d0e9601b4040887116ca4774154837f071e2d24966933b105608fc0558bd91b9a341c52a80db006e33440828e0a85532f1c1f38c0d0666282c5948b0715a2088c154933b259a11ec5a442a9978e0f9c6068b29160e2b442c7882b047e3a7c5ec84dd1b9a293452b8a51139e26f415485f0847f088c93e41f58f960c1442541d39286243c067912e837b020473f8c25266603cc040860d1cfe1d2c618806d15a22c1c5948c0d26762fac5fc8c1f178e2e6c5d8816b0bce0ce439287c7083e22144d489851302272449489ed14d6322c6f68f011b9a2d245ec81bd06fe0e1c5b281f5008e1e443f7832b0f561ea40ff827b04fa150c1b580cf047a3d4c34284bf03a638620dec3390bce261453589a913da24a4442892b1392107c1b3823f019e1eac3d4827b04fa3d4c0de82b38d5a12fa11fc339083e179c78b9031037907d63c88a8281e7020403680f306be4394229882b25ae2c62079c1f508ae01b445280811cfe3094447823f03ea115c07982b3147e307a11fc0811cfe30940fa845701e6)))) (q (q (ReplayFast.packedGroup 6 0x3d7c0e1432d89922f6a18ac4c912210c4e2ed8ac682e305c45f043059ebe3aa217cc3511b550bce36490b88593476407d42bb843e34ba159d00d08520f720fccd7d085607e455142ab9d9e070c462429f918a2ef42158b90853b0254616428f8fa246a2126c2231989091e27084e5187508ce25384ee840f32dc42591bb055608dc4c541e79f3a0de41bb86c90d8a350a0c7cd3713d631e41ad833701cf243c1f98dd6807303c42b0402b9f46039a001c91b13fa179c7f0861b1d42000c2784027808e0ecc0b7802b0c6e197c32a8663004d00ae29f90e709f24ab2013c1e7008e0ecc0b7942701b23f4c0d78027063e25fc16384a2804f509c0fd897f08fe011c1d9816f01b23f4c2208297031e06bc088818b032611340f38eb90446078c013803902ca13e40e0867b1805009e906818b0326018c013801700561d8c26f889322322fac5fc9401183e179c0b9402b8ec2070429d8589005622f433d8c0481b309b4135831f03f500e67e980d90071079e0f18047076605bca13848b091a09b44bf8fd321ce063c220844d0326062c33386630cbe044489d890503f6018402e8027002e49b429d8761223215843418c0283c7011c1d9816f284e0c94975897f1fa606bc0f1805d05920aec163824d0946439c0c7865f0222009c93681e70ec2148c55741e78a76218457d41e3808e509c19283b325d625fc10e81fa81b30ecc05b80d8838f0ecc023823304d906f636e800f0dbd06a60da8f2a8303309460b8ac3183d01fe007807e82e3179c5f8416f84420c641364147801e300a09dc07500e20c641368d430931036606c81af1dfd02162d485b50e3d020672c861e80db071c16982ab042a26bc185406b801e1b3c31384f4806f05c40b783668037041c5f540138e4a1f1c9848e14801f020401b80130d8223a499980090a1a01b401d921100d6006c0074081806e004c36088e926660024286806d242200ec26c800e80d7004c01b86c111d24ccc004803b11aa1fbc90888870c1638145e48bb3173a0ce45fd8bed0bce309c610934b15ca42844428a4d14f627246e68e8f1bda47f201bc0130d8201ac01b88270aca213404288d4806f00dc00986c100d6235446c882926760204615412587122d2206dc7db156e21d2040c0810025021647690f280d700dc0358085277a3092042c06b006e20ec615850d00261b049aa406b80d64cec01b80851855003e00986c1001d02b62e48848812f198c38b408580261b0446c80818d22493a037c9a3141e051a035c06b185501b641688d480d7004c360856503c620b49aa40378026238c615401b8dae3aba009c03701024ccc0048013104223544758ef50c1602b401d806d00d641648fa801b0cfa18bc03788a10ec9006e9998037007601b4040800900263bd441088d511d602b4305806b20b2006c3c687650cfa01be2988dc51f461ef2035c3150ab63cd4844848480374ccc01b80810012004c41088d500763bd4834801b0a1222543b14033936e393a00dd3330076002428688eb0c19004e99980370012020400980330036205c0568db70fde02145f64033806e4ccc004806b0f1a00ec056801309b2020401988d908b6235440b818b083a22e476c8b050a7647dc023888b0a4101ae99980370012020401988d5102e02b49a5801311b2116c3f7812500762ecc19c84d91792062c20e8b050d06150c3db89c1241e0e041b281ff0ed21dbc3c78096806701bc467806b015a00dc4738013266600ec00480811cbe3b6401980da825f3c0c08a403380e604bc4369237006504be3c684f907ee47da06dc03711ce020499980ad1db2397c035801309b201cc01d800901b621b401981811792222c44c88971e0604542ab8bb281b71e3427c88970a6d021606d8c0e80d701bc467803711ce01ac04240dd89721422035d333015a020472f87ef006e004c26c803b001201b406e806b0d06150c3db8a7d025e1da44458223164904be9a5876f0f1e2852035c7e5031204d4095899b1d96105403584bb15ee018c0de80e58f1e0fda06ec03700264ccc056800901021d845828c65031203941bd408580de1fbc056803711ce4d2c0099333010a1a1411e8543181e036c06e4085a66600dc47380ad00de1fbc01d8bed1766036c042412583522e6206dcc27040e308204bd34b0f6e29f450a406f806e004c040801b91ba116c039933300121c1c3cf4013a66600dc01d800900da006c00988eb119e01bc1e391e2802700dc999803b001201b40408d4f001f004c008800e80df006c01b9333001201b4467806f0f1a3602037d333006e002403680ad0102397c12388e71db200ec00d88eb08ba233c0928e0b012e003c2db806f0a9a19d435481651116027c1b980db0ece1e3c296400f801e00cc09d91f0812f1f94999803b0cfa19e409d806f0a9a04bc0318097111610540de4097a66600ec004878f012d06f6196829e8277003c57b8560824b4ccc01b803b015a002403680811cbe091c00d88eb08ba233c2848b050b560d1444580e5015a00dc999803b00120204683804d0e2a14b2072c3a9074e14b200dc03726660024036808111b2237447387ef1056006c007801300221e3437b408597260ce47c38bf3181202142f38725129903765f38be902762f343be8a9d22bd02b64438036813327b43104037985603745d8933317d6) (q (ReplayFast.packedGroup 6 0x772035c04b0442222c004803f002a1e3c136806b00320adc11786d3001e00c444f886d0c5d01ae004806b0c9e1af4699807908350886004888b007e039400a878f043a088409a41d98012222c01f80e5002a1e3c18d823104d6087409ac009001e00c444381d91b224b2409a84028463005400780310012222c01f878f110e092c4a08863114e04d632793fe807f221c01f8009001e00c40728134807f003c04a40158012003c0188887002a00fc0728095026b2d2c5728bb3267a2fec5e491bd173900fe00a803f11160024035864f0d7a34cc03cc4ab228101ae443800f00624ffa00ac03f002a222c004878f001e00c41da806b00f204d4118828504de143c025846d0da636da142c3b5002a222c004878f24ee07ec02e80bf245624940df849880f30ed43c789010796012c072807904dd04d6004800f0062221c0728134846300243678db7095603b2035c31900d6240401f80090f1e003c018888701ca04d40ecc015046211b4957821903b108c63698016826b1904142406b86320ed401f80090f1e003c0188887114e039431b8135050a0054035801708da4abc0ecc0f108dd005e00b8073153104d61da878f114e005c00783cb0c9e04d410c8f3709e904d618f90f10796005c3c783510cfa03c409a83f880f349dc03c403f801e00c4004803f074e0e743c782eb0ec613e40ec894103fe222c906888718422d2c6138b9d27962e0c3f9823086a30c7c8b442eb801e002401f83a705d60e74018888b110e1e3c3f783bb092a08841a884f90096076413683b50eb50eee004878f0776003c0188fed106a01cc8f8439d80121e3c007839d1aae01cc0388834874f00643c792c9102612543b482230fb50bae443800f007e00243c780310f3219043b48223050903be5728bed176646cc5c1403f8012221c445878f001e00c485f82b7043a32bc3b2883505d62334038803f01da13fc32080ef1d960a12076c887001e4f1201fc009217e08743c7803f0c9e3314699804b01da0e9c136403f80121e3c85f821d0eca1fbc15b800f006200fc07783cb1d9602543adc1c3118a2a8c4e193ae8777003c2a883ba850b30bc98b8ae7154628c41428ae516962e7499e8a2317f50cbe251849b030a44da0eccc23176a0cbc5cf83391852076473592f087770eec3ad8038902714143b143bb8b5e20d49ad807107750af619182bd1e65204636c924a8ff72f245a58b9d1706303c5f6936717651fe610e8cc48fb71f6c41a80731d151f6e970928685df0bbc4a280dd04351f6619989a88f971a8c67a47c9863a4d921bdc10106f51b0620f86c08f7f3374722447f970a2ed45e58b6908fe306a3d7c32320591eb66458cb88f3f01cc038883888b741fc3b588bb08b5027e04f90be8ed7447c36690f88eaf235c0c988d48a3f10c49be44d1a41a26dc268851e8ea7194c3c684ff1b6e16d4201474da5ba2e045b68b77117e2224018443b84fe269c4f9843a889b2364226846c8e2b06ec48184a28e130ca446b4707869e1812365cd9b21321b2a37bc1bb06b7198c39040e7a256444c073835a87d70fac3b146f188121bb647d88bc8d971b2c236438b81960e2c7158e1e8847108c8e946cd8d961b32194c5b503790ba624e84a305d20ca2366c6cd08d9026604c89a887b3088c3c583d88dbf00647b946dd90262054236423d9a9608f22b9d11306ae44ac1ad833707e641aa0c7c38d03d61dd43918a4f1a6e36b43a2911306ae15cc2628883031d1b6e0c2818306f91b5e3b887f928aa212236ac7230da31ca410a44a780e6129a261c9130986319a360c33920863aa2358c7bd0b5e1f02356c8231e811a665ae8d7c8cff064c2364677889e431a325c3090efe090a321c07300ea118a103c77112ea1f4c103446587c20f6c0c584648c4f1b6c236461d86622c3a159cf030565186614a83e08c1b240c30c460b89024aaa2b1c32b00e2158a2fec5050c5a1b14201c631080618b22f1cbf91692190c5ec4151843205422dbcb4917d619245ec454b8afe157c2a545ad832245e22d5c823104a11b22d4d26105de167e220846c80f3167c2d4849b0632092c3b28079106916a60c28e6f1249167e251849d049645943b2456b8c6a18bc27f866e8acb1fcc6124557954636222a5c7b50ec514de40787d910ee15e43dd45338fb2176c439453184461e2c32d452d815e19240f583830662391466e8f548a4f206c40c846c8a4323ec67a849c8a1b343c2ad86cf0cf2056c4118f3515363db462893dc8a0723c48ab44e385720ca21cdc39b1f1d13860238f9d01c61a640c38e4685c7230c17188c689b31e1c3c7916c89af0ecc68c44d59202229a22dc45b08d913463918984894f01d42324485808e46fa1cbc3971641120e19287971db511b6236933a88ff0ccc688447b9d2e1d5a236c88723f511863ca8cf888bb19843c9903a88b30174146911888af139c6fe8a8a88ab003c60244538c9a34aa214c1670d4d1056014807704c9100e315819102a10fde32984ff0f1a0fc6316821902a2064431843ed871a0c240f5842b1afa0cc471d8aa31a76080452889b7130a0fc41f98fa106ae1c9c63143eba4de1da21efcd632046038495b43cb9202198451c43c78d5e2e7c0078b9082ab0fac0aa43bf976600ec60243bd896a41ea1c4c6af1aaa332425f432fa01e003c0b841c3a016) (ReplayFast.packedGroup 6 0x5c640a87bd050e4bea0b3d1d7101610b452e410d8f0e196a024c46b0b2d00663c6866100321774676835d0092135427c85412766415a084cdf3076e06ec250849d08320b0c031816702c61c8438585350099040e4808b20810b0f6c015c451089e11b200cc79311fa1774015801900c2162456340198056222426d86610f2623f445380190aee04348db845c803300ac44486610f2623f445384db07520ec42ee8887102e4ecc00c84b5001211742148103021a18c438f817100ea021495a402b9112136c330879311fa229c2ee88872012412408687210e3e16c42c3802b05f24ad4236880f0d861a9c02e904f158d00ae3c988fd0bba198445384db20920434390858720121c7c2d88103021222241d483b1110e205c004855f08521a9c02e815b158e07f4827817109ee1b2404f846d156250a401593f482e31aac0b886e100e20da495a847f0fde13422c3c0610b162b1a268c1c309a244ca26dc5dd11fa1e4c330804908ba150425a85871112136a324c6491099218662b80ed18a521762d88c56909b02bc18a42d5910e0b5440b8c2e85ab0b54445884d281a005c600484d9112213216ac2d50fe617cc42e920f06862134a05485d8fe6005c5ff485388fa3324064484d8076213216ac88905a9213660087f317fd20d601d8d7090671e3c0b0880f1b221bfc483846c905f203c3de482d8fe6457a414c7911b79207e3c88d56903b0bdc9d24817910e1152404c3e718f91fae4d089ac8fb710bc78946d98d92463a2c3c05f0bb6161c6e346278db2189a3dbc903064a1e662ee92488ecf1104793475b8ba611b23a9c88900751b1636286c908d91c463c582230ecd05960b286a88dff1b4c367846c8dbf21d479c88388cd70e9433546d78c6218b407081508d97160c2ef46958a4e21da335c0e31a0d194e331914e8c831ae48cc4625888a111c23645a78f12174c43945759bae0a3c0f687488adb359c40490c08777354c1ba40b380ae15d42b683bb1f9202ca0eec65103b916860f287448a1f203c32d80db1f4513d63c5832522e221dc4819060890722dc24144e18376240c26b41dd8742077226ac5dd12060be42938d808987088c769839f1aa512de1d184d4895f0314052846f8c0a476407c412f8cca240450681bb076e04bc08c872108de06442d386e089571adc68e4495818218921f4c1e507d231e2244c1bb0742128216bc5a105ae250a241c3250bba1e5c241887d0fae1f8c6988daf0c1a06e42da8f33093e0bdc236447d885e3b1a23bc7ff085a2312237c901111200243328a0d206a06ec35f804d02361c84883881c83331ad40cc441b874a195427043f9866e02a41ab43e990fe220c02d43c79766221c5d843bd932608521ddcd390e861d040f284c2874f26dc0f042c98592180a1cecc0f0b8e309a103c057040d0e263b88f6a86a322fc34a43058c720e22175c7230dad0ade1af8304803300641de42b58e4a34b2154c3311bcd0a6e4438476852318e415442858c8e3eaa12dc77112e902ae3b880aa825b04b485f4133826642fa074c0e9217d02de05b90be827304e485f4089811242fa125cb1117d908f60dc8cee8463122409e422fa7964eba110cabb238a42fa10dd0f1047907ee31786350c9a142a008c0110522086a0f3caed08d904f623688231b01027621e909f006a0ff45fa849b093a3c9427182b900c635648e2809d217e0a6409e87dd28a211f20eec0e303cd062619881eb1306284209ac33103d63f2a097c665076e37cc0dd878d0f1e455c84c804d0d9645e2077c3a90cae3e7461a812f157603ba097c657186a141c7ce8193056903be964862b1d9503b60c98924813700240ec80170a1a058423640798dbe036201fcb1b03f60184816403197260f1c5c74017911200560048015013600c43f784b7002d00c6004878f002a026c035800f012a03944458eb9007e00c444380ef149601e200bc78f00d6003c6c087650ec6087427c90bf002e1b0c6fa409b80121e3c09a84b71aae003c01880090f1e005401f812f08da026c076888b110e003c6c884af023a088204dc78f0772199468186bf01e212bc33c834501361c4408a412f802a0ee4004878f001e01cc0ee8665149606c4361888b09ea2c140c4812e83bb003c004801503b204d401f878f0062221c445800f185e3e1c0e187650ec607fc26f8bed03ba2a8c4e187eb07122fea0eec1dd185d088661781c307d22a840eed31715b904d600a8009001e00c444387ef026a292c445852701de076632b80e1222104d600480e5007e0054004878f001e00c40768d03012a01e600781c3110e483c1558aa10f6e27a42a1811d0d061bfc340403f802a00243c7800f110e37cc01f8657012a448c9e1806b8ea6353201fc0090f1e00546f98887001e00fc4b38887002a00fc004878f1be603b201fc0090f1e37cc1dc800f006223fc19291511b0619e433e8b1d1b3a3fdc236818b09ad0056004878f110e003c4458015007e0ed447f8325163a01ac03c83cb1b06454433e86791dce3674250818b08d901e6891859d0cd501ae0048b1d01ca0c9447f83b522461e3c32786531b224544025846d010e11843698761273219f201fc015001200fc110806b1b6e4a8c369852680d70024445803f01ca00543c7806b063604d4035804b03b2096c00a831b001e00c4190829b0442))) (q (q (ReplayFast.packedGroup 6 0x136c48d42bd80fe136c49e406980fe136c03442ab89b6247a14fc4db127d016626d80588497136c49d423189b6319a117c4db1bad086e26d8c9683b32fb4572832d0e89070e43c8e71064d06ae9da8bb0830f30b45d88c1717361c8c37241718f2208c20b2c1af01c2046204dc8ef1022026a0b0c2e509c504f61e683d3028a417a06dc4a3058a0ba205fc1bb0ca5026e46d846c80ff01fc58340959b6a149c95240878f2213fc32a86d680ff221c58540798c86118c17b82ee807f0a5414681330252154c031400d91f21f5c443888f170200fc03f8079117a223404a87bb0f821b747d48c75010e1d9c15e800d068a368204acfa911f21f5c443888f170200fc03f8079117a223463a869d1eda05c40438671064611b46cf87671b42003201fc8f90fae00fc40787bb00f222f42be8fa91e6a31d434885df0f0501fe44388f90fae01e445e8fa900fe1a6c63a86910f5d021e47c888700fe414c63a403f901e00fa03cccf51f521a6c4aa406b8f2e45c201fc8f90f121f5c8b880da806311540b0878f110e222c44480e5030e00fc03583cb027a01cc03c8165112e00c43f787630eca13e410e8095035602fc0e181d900c2026c2a5808683b3157c55641c380764b7c04f9271068a19f42aa86a88357061c035878f02c204f40b2889708aa221c445888901ca00fc03c80310fde1d8c27c8765043a025402f805d0fda026a04ac1af24762c0a018c3cb012a301401d80311bea397c76c848482cb221c0c3806b07961154072803f111602543c78eb902ca1d8c3f7829f00630f1c0188aa3138608ba0b2c78f030e0ed4453806b1d72221c22a80e51112222c04a852b02ca1fbc3b0826b03be301401d81d882cb01ac27c8889007e061c1e5888708aa01e43c78161027a01cc07283b511161d9410e853504de0c7c04d87ed0afe021e04387c281371e3c3b2821d00d613e4444803f030e0f2c443845502c204f403980e511161ef4043c5a91f4604cc1ee83e507ad01e60358187076a1e3c407903311fe3f0c192852310f501ae0c3888b0f1e01ac40788ff1f860c942ce80870b4a21ea035c78f030e0ed403589011be6012c01f888711160584602846100f2087452c809b104611b40d9821b063e128c93b826e81371d8c87980dd155901ae01f888708aa4c5c4438455012a039401f878f00d61fbc3b184df0136231c14f93ca8137222401f8f8708aa03944438095154628c4349809b053e0f1a04dc43117da2fec1828c0e80d7136c44388891f0e483c602803b078e00c45518aa1144a28c49e58ad516162e745f68bfb267a303c8d9931717b631e41828fe114ea12c41ce80cf121e309c3be828f198d00c66248031118500fe4438889007e026c602403f8f1e01ac0c380e51112222c4438455012a058402581ab09be1414283846d007e3d2c01d86d30386092c15587ef0eca087496f86830cfa027c2aa8164855738a444383c711122e745f68c0f17b631246708ce88497115444581870f1e01ac02581ab0a0e0584236809501ca3d2c4438889007614141da9245043a250413587ef03be07669e58cf70495070e0d981c2807f167401f41c38c9e24041ff41ab8f1e221c0728161195e1d8c411846d180a33fc3698b2b19f649120c3c78f030e1d8c41181ab0806193c32b81d883571e3c0c3876903fe039422a888711123f0c613920f012a070c1c08c050cce3ae4023853f23f2242438687052319061e44384551112039490781870356070e0e1829f8ea630120e1c3c703862f245ce8b4b17da20245fd41ab830e05843c785050a0e01ac236804b03560764364864f05e649140c1821d07fe226419541d981ca221c4458889180a00ec3fd41ab82c211b40728889110e11543c7880f0cb6087492282f31e9600ec369883325be117c64283af0d51061e26f80e508aa05843c783b903560a7c3b281ff043a0aac525835110264abc32b81d901c218bc0c68187013e046405b8253160214dc2af4351910e22241a880948557221c04a8c2705560e064438889241e301401d83c703863ab426d8ad516162f245ce8bed17b62fec99e83e7070218ec3608529055238ec11c8d3906024652155c4fd255d0a7e26f88871112483c04a87ef101e208c23684fd0a120a7c55089d1180a00ec0e18351136a3fb408e8cfa853f0a7c01d82aa86a34cf41a844fd910e195c07088a705e624220d5c3b90f1e011c27c84fd0356203c159c7610ac506ae02383b90cce1e3c0b0813d21ce3ae4444888b110e11543b2821d2476393408b81ab03620acc4848b011e3a105c3de84852276440a29ac02916361ef222ac78f104211543b1885d10c1007626d801d1a1a0112016c4db003a00b463444f7864a13da241c4830f6d13de1d99250825b04b403144db9652221c59640db901e1f5c3de87bb10ea21cc06d82e50b4615e4193846d19ea018c45e815b191a143a26ac0eb257113468b5830a88c31b0c35f846c83af0c7c031403f876a23fc192879508c2222c13781d7007d12d632c914e88ff197432893828223044408a8663009911ae0dd87150baa3ce443d8f3b1906215222ec9030911112e36e87bc885323c43bc88f104324264413846c87632c1c5688c3a8433235c46a844b0d9903b610c80ec87531e2c8b8435d81ca002217cc729067e260a051cce501463c420fec62521bd) (ReplayFast.packedGroup 6 0x1c2e14e800f801e3ee2384d0411f7104e609c8fb88e0b066c217847488cb3c1c3e087bd08ca16bc04246f58fea3ca22cfcfcd045d118653c86f5045e053c1f983548267118419b859e8217084c0e580051bc1027e0718f9d0c6a141475b8f8f06fa3b2c085809f02664002377c4fb08d91aee0608dfa8d5b03c42a346a5866e0caa336d1590c4d113647291591a9e1132333c2230d5a1894769444387fa2394221909d11ae0ca40c68c7e8ccb057416f409b91de026c5598626813723bc8ad809a8a4710bc291464f80820d14498464b83d6192a2cfc5ef13d5153e42b885912061f846988cf50d4a06e424f871d05ee064c2da846c8a5b240c79086428a43418c4ee80c30435143601f87ba825b240c0968cf50d46176c3f0871d092221e2096c903025a143469888691e1514362ed89031d7e190c437870e825b240c18988bd0c1a34c201fc293051a00fc236854f198204b20ebc8fb19ea148424d81b903ad140e47d88bd0e3a06e4628443f887e167a10cc8f10a06426410c882b08d905e62eb86f682871b147c9408d864a1c52018c3e70666279c4f289b713a20d541e6938505ba05e40468143006113664d5830c86e70dcc6a944b7852611b2213cd051d690fde108842706c90f2e32684ff0f1238242fe80e90c610efe3778c16876f1edc270866c87470cc456b438d80d226c21c5c3b31e790d764438f1e865b17748a78313925a219a176c325138d0766218917e81e30cac50740dd81e203720d8c061062505063de923110f104be0d880df02310436264878115b504260f5861c82070cc42158a8c81cb2364919870880771e043334031824600664b582ee8013221c004401586ce26fc07c400980120054377803102060062018c03b1792205c377888b170630bc0978141021a0394018810882831bbc00488170d5636dc98b412f8dde002444483f72679043640b8c2f1112222c5c18141077d04265728699173900ee40b801511121bbc4458b8300121e4c5f68ced16960fdc0578bfb267a18f401d931702062d9c9dd839102120ccc1df410986ae26cc51689830c3645ec57240ef8c7a0e2c1fa403b8796006200ac8891e9600ec40b801511164e3a00bc13307b900267dc801717b622245f6800900760f1c4458b8306660d745b393bb0f0204240ec8a57137a043407790071695043699e810c82132f6c40b8889002e0d745b3878111164eec01d83c717060ccc0048bed065a30bc0848bc927820e341f38aab1c5e26e44e989e719160f346618fc904e2309c3e2882e82130bb41db801707462224004889b02121af436c850d0c5a189480083748213222400482ed076e1e1c480801707460d74026888b00762c4c0dd812f1b6a042408c868f257243cc31243b79112005c1ae888b096e37cc3278b1285db222440b801706ba20d200bc88b11123d2c01d83c7002e0bb433283b7102e2c821dbcfb9002b1bbc444801482071bbc44480151809005e3778103002e2d9a081c8890d76040a086cae5202a0762081d20f046a1bbc1768817185e2e741e3810d17920edc1e3834302061364453410d83d60e0c1988bdb0f02205c617888917da0cb41f38aab1c6238bc4d98ae513ce316466191d5184e07fc08642ed91120bb42968d96840b1ffc102819c8a5b2e745a58bdb11122fb42968b671e9600560188014802f00c400b8fb88ddf222417646ed89f208ba370c1490b93172402c8a1c8daf3e7461a86ab09be3b0c46146c18326350a35dc03b1f710bb60048fb885d71dc452d8a7d1aba3bcc17583451e09076e17681da8d5313246788ff28d4f268417744db815202c426d43bd87020ef2349d4070a3916ce28585b30f7502ee05d81a9876606a2346c95905d10dc61b884ee858309ac160826c8d171ff417746718fb63e146ef46678c8a41c2330c1051b1d196e93488c48cb310dc7fc46578972195a076ce8901da448232bc50119bd194e17489910425190e67a86ec8be333d498545df8fc222f21b8c9fb05d1027e1b8809e8b2b3644293922908d9159639587f70b2a230c5518aa11c6629a43a7859915c50b5616a85648b5301d41cf8625124115962b28c1e828f051ca00459d96ca1e745cd45978342066c2c5cccf045d0d461a8896e8b130fcc3f344db85e608ba1d8c2e5045d028e26d83b080ff136c03f80a2816701fc26d80b28aeb136c2ba42d789b601fc16b420789b6081a0aac4db02a90a3e26d828e81cf136c03f80e6831f01fc26d818e848f01fc26d82468ae7136c03f8572800701fc26d80028b0f01fc26d906a87db136c03f83ec8713136c1c441d380fe136c0e9407d80fe01f2079c07f01e515fe03f84db0be10fd626d83f4805f136c017457789b624e22b1c4db1f3d157e03f84db1c41154e26d87188a9701fc26d8d6c8a6f136c345453589b601fc69e452b80fe136c7b2402180fe0082294c07f09b61a32291c4db00fe1aea284c4db00fe43f227ec07f20f113e603f84db13e9138e26d807f24f112c626d9280890b01fc26d8c5a88c3136c822445f80fe1bba22ac07f1f4d100e26d8fbe87af01fc69c43b980fe3fa21dac4db00fe3dba1d7c07f15dd0e7603f84db1eb50e0603f891c800f01fc003435180fe24621a2c07f12250cae03f891685e701fc48742ef80fe136c61c42e980fe136c4a342e589b601fc4a142c580fe)) (q (ReplayFast.packedGroup 6 0x414e87cf0f9a1c9408f44e3988a1e0c11d8aab0e3e19ac3c34383937624a43928dcf0e3e00ee3358f510f0e00ec3b34291816228944db86070e7e3eb208fc5f3188a335491288cb0bce11545518761045e28944db86891f5a1cfc0f585090f0e19ac3f640018e960a743e787cd0e4a33543e291df0862223c8148001052209ec3d39225119617ac2f3845f08aa2a8c5508957131e08bc4db89c313a20fbc7ed8ed10c2e0e0c08f821501aa0daa148c0012052477c218872519aa00cc14888cb0fde2014403858b0f0e16740f584e307de334c7d644e3846208bc1778455130a22144e989c91fd60f4a148caa315423f9c4e8833d05e60f341f7822e8067477c21883c30f06204456e4001a052477c21883c30e4a3354000827d03ca0a44271858b0f062b741f380331545162e47c83a889c7477c3c3859d0402271475442918fde149c465816b15462a844db89d11f5a162c1e942038ef20ce41ea800f1f8e20ac14e83bf0012080c44791df0e4a147c550833d13a22a8c7f38e33136e10c49128aa90f9e1f3466a90291d221e1c1488455003e08bc1f78fad1da2185c1e6873b023e1c7c13d926b1aba07fc123876709ee15ba148c72504fa0794107895084070ce43bc87250f9e003c14e8fc70f9a0f544158009077e223c81484e30b261f644428b231302489449489ed137a293452f841d0522080c14d87870eea07ac82e91af1f5a07fc2c392d907f20e4438f42918be6311466a87610ea60a4453a83b48b2711a41af8cd5188a1c943e787cd0bd2179c3b08203003e117c22a89cb13f208bc34485930f0e0a6c4658aa3144a26dc7d68fdb0e7e0e5432386088b271a242f387610bd21dd40f58fad137226cc4dd8c8b14be336c524905d197246bc6ae88cb0bea07fc277841d0b264b64379819f0e3d080e392827d03ca165c3c387750406368c4a88a628b2f09f447c83250536232c5518aa112e2274453481ff0f66150c2cb429b873e0c9447c841d0536128402f927506ee03ac0df4597873e0f4c1e6811d07ca1a0440b832e89c740a466a8779188a0a7400483c30f064dc45908f75084a0f9c7e08aa315422a9c2f585e90476165c3f389d114921c7c20d83cd0ece09ec13e86450b760cac271482b86661fce44790288e9b27641e946d3911a3b7a2b7d02923be20248ce450d99461dcc3b091af03fe205a1d8c1a103360ec2268d0290f5e1e3c88b8786814b02942c3446389f618d21eac7790f8e1dc2106c4ef13f227f41a2820d05890e1e8ef83870f0d0eee1998ef6845308a41dd41d3909615bc42741b78d2211b42ea871d036e34c445e867d06ee0f5423140858cc6011c29c85d70ba210549448084816721fc0e9405180a202ca103c6af040d03be2f380ee86231344188404f80a6013a257c63d095d0dce8e3850c86df0dbc1b946818d023ee233ec67d1f711a7634e8fb88ceb19d47dc412b82563ee2339c6731f7104c60988fb8826f04dc7dc45518aa23ee234dc69b1f711b3e3698fb88d871b0c7dc46bf8d7e3ee235ec6bd1f711a463488fb88d1f1a3c7dc455b8ab63ee22b8c6cf1f7115362a68fb88abb15747dc45558aaa3ee22afc83b0d99074e44081d2816715c405942078fee157a077c6af01dd013e0278206840b10dc10245738f0241c2011c0230ae517c63f9874c804f1e44013446b920611aa04ac789012912be2f584ae847b017c11e44db80c217c200fc01f09b5078e3c881e28b0f008c2c3465f888a48ba05dc65f0175130e3c884c28b4f20642d3448391f6120a01fc295007d116e470845a8c1706143054829870245ca160c0470f220b02360d2750d82205a413c6850cf319e47dc467b8cf63ee237fc6ff1f711a0e3418fb88583088c41482c121da3b522d2cf930d8a087c40b450b8c6a16946d0850a902f038c1d28378901b07dc3b883bf0ef23bbca198cb083f31dc462283bf0e621d9a0b6c29d077e1fdc66a8edf030e01ec2f4845f135a27e42778593101902469068809078e3114814878323be2bac1f381f91c762a8455489d112561e841e6858908e6024415181cb02d9204e3b8829d077e477c2188e7890230f9c86c400980123c7a213c009084d0ede00483b69013002493d459d8012167213bc00904ed051e0048146835700240d5456b801215aa051c009014511fe004847e830f00240c347fb80123d9a166c00905991fd60048c808bc700242f145b7801216da3f6c0092799060600481808037002400d41078012041a0a6c00902991f9e0048fdc8f8700248e047b780123cfa3d7c00926d51e8e0048f948f4300249c8479d80124faa3cdc00922391e5600493928c7f002431f4793801247723c7c0091eb91e360048dc08cd3002433443c180120f023c3c00916c91e0e0048bc68efb002448547798012307a3b8c00918491d9e0048bd88ec300245fc4753801230c2337c0090cdd1c7e0048b488e3300243cd471580121e8a387c0090f411b360048c32872f422c2228396805f0b8c01740dd81ba1d8a0e9c7270e52074a092c009173604945e3466d8d9a497a286c50d0f79195e2828656889319443174339801230aa11bc339208637ea072c44901c901b611b806c8c4f19b422640e581ca2364387837505ea189a032c06502451c3e46a88b10c4d1a5e34b8fb88a37137c28d470d8d6620f2353c6a704fd) (ReplayFast.packedGroup 6 0x1fb414d87f280df3f1c002800f053a012400483bf00020f1c3bc83d506721f3c3e68c450f8a0d7c03786b311962a8c55089c31c6629a40d0926b06ca1dbc3ba878702ba223c40441a1853a311435985e90bd600241df83c70ef23354104820f0f0e1154195822f13461a247fa8ca70b3216446ff876f02ba1e0c0d08c8682bb23e419280b50dbd01be2f387610bd217ac39287cf188a33540ae86b511962a8453481db041e0cac03741db988a1ad44658aa31c66270c935836b1a521dcc06080c709be1d9c636871e82bb3354258939f0bce17a43e687251a522bc43b9873b09de27e44fe89ef08be0b142a38279194e25445384005801e0a7402483bf067200047e3877907aa1f3c39287c5130a2a8c882829d188a1de41e383bf00123de435986b50d5e051c355872513d6296c4c28a6b083a05743c1842b085a0bbc17489a113f6076c13f81cb000a34a4578877309dd076e17789ef0e4a329c6f08005095a37fc69487750ca5057662288f9111e0ff4148909f20520f74342869d0d3600a4066813700c6487438f8323051243a436f93e30272057438740959d22477a032cf510e3e02bc3f9404980020f1c7e385f30ef2003c14e83d506721f3c3e68725188a33543e280490ec2051c3a985e71d4626144c184df148a2a8c51080650f0611f48a286ed118501962f388f9111e0a44814868514ea3aec80d9039020e161c38f878915f6169c0e280950ed2206c0f1822c80930ce400083c71f8e003c1ea87790f9e1f343e2888f00ca107402483df02461f0c1fe8291213e080c1ee869d0d3600a40ed813700c6487483b852725a1048e04f80e327a21bfa024c7c5111e40a40cf8cd50e3e01243c183ef0f8501264479029188a23e41fe830f0ece080c024878680cb0f547e3833900020f1c007829d0ef21f3c3e68725188a1f14814806513ce2a8c091838287df0f1437f805912be0f266728d3705350f1658e844f04560f041ba43838f0640a466a88c51a460cbc3f78807076208bc2689446865f1f6c27c88c4824740a40cf85f3188a335447c83fd05221a14091830f0ece006c10187871f4a01245268a550e3e316449490e90a12477c2ce820106c90c3e81185a70a4e10fc15fc13707b9048e148869d0d36018c19183fd11f2077c0f5921d0f0e1bfc101858b1e5e367c2934065833e1f3c3e687c719aa1f1451289b700ca1c7c057829b0f0623e41fe82910d3a1a6c031832302450a6e057838f163e3914895822f0e7e1154302406594a2067c14e8725188a33541ef876700ca1a14344822f0522090c335878703d63e92148c8f92891091604f86ff103648a2121c9b70f5e26142fc912b08a901962f9801b0ece03d44e18a2514a218446228cd52072142430481e501624044155829f0f0e256c4d8866b23be019418682030f061ebc6f1867101a9080e47c83fd0b164a5c45e88190d95067e2f98c450fda19141ef876682471a144db8a250c124204083837f07be0cba032c72504f20794105897080b317cc622871f0ad6030481040019f8e1de4007829d07aa0ce43e787cd0e4a311466a87c51056000435581470d6a1acc447902900ca067c10189b704860914177827b130a1c942f585e9052201641558a1312de3784091874d14e10a462f485eb0e4a0fbc7d683cd03ca27540038a6d14263782122c9b7080608c41488fad03ca117a121c9b70e4a201c4c28fe70bd6047a101d0290ef233544e98a6b04860f3410183ef0dd9090e81483c30be631143bc8cd504f609f4177845f080608c409f80b107de1e8408e81210cfa1a0c051869b094a018c2b0935b0b46141c49687f509a22cba0cfc431048a477a032d029028e311414e86b30d6a1aac3bc8725077e002403288f9033e2a8c882843123be0a6c590420387a61ecc08e85430d05067e3bc8725053a002403283bf0be626dc71989851fce17ac08f82cf23ae1e1c19286df0ede1e5c4018d5d0ece477c26f850d02eb19bc316411f99aa0bbc051823103ca3eb2032c7831cd210941f38aa3154226147f389d10bd60f3413d827d014500063bc833907aa003c7e3882b04061fcc00085f3053a1f3c3e68725188a33540cf8065100a201c08f87610ea6179c4c287d913a624a44f68a751fc208c41da82ef02ea0f4a08fc7ef0f9e1f3439287c5048a047c12184e30b161e1c0f582bf149a3e94811876684871c9475e411f9a3617cc6228cd509c6162c3c381eb20463eb43b3801b045e1e0402484550e8a1c7c52683a101c636144a74065833e000414e87cf0f9a1c9466a8243048a0c3c2f585e9023e232c0f28aa3154226dc4e88a691f5a0f4c02c82ab142625bc0328de0861f0a743929224848b10943c1841d0be6311414d87871f221c7c02487670f12165436780eb0ad5090e2f9829d0e4a311466a87610ea6179c0b989850fb248945358929194e29d42cc83b4833f00042f9829d0f9e1f343928c4519aa09ec13e8593083a10941e283c90f06067c76987610ea61e1c2f3817303d61f644428929137a29d41ac83b509d2007a0cfc4250f06107414d878703d63e443e787cd188a335438f8243015e091422a89b7045e1a240cf8948848710943c1835f0e9617cc3e787c7188a335438f87ed015e09144dc89bb0706249c49484030c0a0a6c4c789ad0e721e1c10b830f0722090a2c9c27d0f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x39c411587fb0ece1f343e7830f065e4b3c4a2432f8dc633543b0863b111e40a42688573222a0c4e0a78536861f1c7438b92ab021e0dea186c0750baa206443c887305861e2c19342c58a0a12ea15ccfc705721f140008903057e22f419c42bf80021a4419c42b980020c340c482c5057e000448187c50672102467a852d0bb606cc0dd860b091e124438b812d10fa1934293870f0096471493b8265057247a2162c5f3057e000448187c5058a175418787b70e3a0ce4a25860b092233d42ec812d279216bc2c6430f80020c363e58338858b1fec3b082c50bce0c32162cedf11223b7c00082c50d420ce2162cedf058a1f14000830f0c860ce2187c88d08310b1600083fb0d3e0b12186c30d2052102419c430d80020c341e383fb0d1e0b12186c1890c4a0afc00087c506662c8c4d983390be60f944818cf50bb61a8c38e871703760edc38f89970f0d0afe00081890f8a0ce43fd888d111e3b7c81486bd0ec2179c18683e507fa0f1c15f86bf08da36d4919871f06fe02bc1dd430d920622f443387010dfa0c4c19185b50c4a127a15fc88f2052223476f8445063a117438f80af12060f941fe8cf5078e176c15f930507750b6e35f846c85a7088c89442c98baa1832162c7c505220ce215fc31d05ea21e215cc5af0cf10aae13c846c853f04dc361867c84f3175435f871c84170afc23641e98bce11fc3b086bd0e3506260c4827900021f1419c83d50d220a420c4c779001e09e49998edf23be00043e287830f86509c814880906620ce43fd83d50d221f1c3e687cf11ee22f41f292890bb6062458f89b318b2260c1b385e701821d8435e862f0cfa1c7423f944283130cc43718cd5045e08c44bc89ad03d211544c289eb1306279c4e089b306ca06241b341e98662003c14e81e51c9e26cc69b8c59130627941b2833b0bce082c3b0830d0d7a07a423841898c2e00940c4847105a60c3213cc27906710a6e1c2871e84eb12e413a427f8d7a19e433e8159230234d431a84b92342141c2b0427984f200041ea890303560f1c9998edf23be1de43e287fb04fe003c348829d117a190c1f2840d0536179c3b086bd0a5a19e433e84810aa215348c08ff7025a206c0fd429b910a27641e68ed10f4e047491286ab0cf909fe20e84310ed60a7213cc339078e1e0ca13902907ce20248ef841f03564ccc76f80010ef21a443fd87cd0f9e091413c81e504fa334c7274245a0520f1c76f8355077626cc2f389cf0ec21e8435e824484f30f1c81483e7083e3354058801f045e3f9c2f4896913a608dc82f87a0848b047433e422da00619f2113c18b0cf5076e6228e230f0500e6341867d0afa00e20bdc69d00c5056e37f867c82a71d840a3916e824f0b6c35340498d3a0122017cf9d0c5e0e6433240198ec2220c5228a411462336c68f864111061d840a3802f0c3d001641583c680031f1419c83d500020f1c002801911f2223c1fe829120520cc48ef8035087a056c1ed80f707423b9c24f82b9009103de21e83db23162fd424d8efd044d0066002888300020f1c7e38779001e0a741ea83390f9e1f343928c4519aa1e0c00c806f06620cd419b91df01ee2a8c5508aa9144a26dc5188e3314d224ac093834906960d1c05880af003e1c14239847505560a7c11785870e3e13e44ad89a71c5e034c65a876f05c21ecc3b08545095a09141d883bf21aa34a2093c7830be6311466a81270d12161c30287530fda19143b3819f08360efc0c78786824f1e0c2f98c451b9e180c303871f0ea6041c39f802308361e3c3c340f786861e0c66a9105118a1f6c691832f00760efc40383b1045e25ac201838301620fcc093815313c901be3f9833880772314403803a80931a6c031403b8fb6348c177402d8c6e3e743a94019853a1de43e180190fe61e0c217842d083a17cc4418725188a335419a833700921d4c32280e324ea3e3c1be878706fe07fc0f5803b100a1acc4618aa3154228944db8a69005a1a2405880230c0d00ee0f580f519aa0b9405182ef125e13142018043007605ec1df4049885e10b402483b105ca0af4177822f12de100c53a80b107e6289409389488093201435988c315462a845128a6914ea00b614f822f134e0bcc13f8545194d00663c1842f085a17cc4418c4519aa1c7c3f6888f205202bc19a83370032100c34482ef0b0e2014359941e803310bc2168845005a1acc00c8126805b02bc1c781a3085e10b44228dcf05921acc515802d07e6252a002c33900020f1c7e385f30ef2003c14e83d50f9e1f343928c4519aa1f1402483bf001200142f585e70ec201bc20e81a10f061f0c215842d085e076c38f87ed0fe6068c1e4838f015e257c55080f723961a3406b41db81c649d41cd8f8f06fa1e1c814837f03fe1dd40f58e49235d068647c888f07fa0a4484f83dd0d3a1a6c01481370ce6018c90e9077064611b409c849b093e14040df80ff0c6901be7e380050bce1d843e2833900020f1c1ea806f23be068447c83fd052243a401a843d0d3a1a6c7738914834301bc8ef8fc7000a17a42f587790e4a003c14e800100920efc00487cf19aa44145518aa1144a26dc7198a6903421e1c3ba8da3235e357419589a3141e3fd465385991bc106863c18fc7000a179c3b0800f053a012400483bf0342106c286876683433f1c19c85f30ef21f3c3e68cd50e3e) (q (ReplayFast.packedGroup 6 0x29444db89c3146238cc736836b237609643fb82d5042a31446e9898f131a06d411889ab10a20c2c17d806d055a128c3a1835911f60f5c31f905484b320242ce91df0ee202843b382cd001e0a7411a833901021f146518849042a08c44c7408f8b7a1ff472b84aa81031f143ff865915422a945348e6d1bf2212c62282fb05a223ec65889c71ba61de2029c809001e0a74234859d046a477c81480a10ec20ce416683310ee2335407a87c506fe0b941778953135608c404082590bce17b42f7834503ca1d0c5268a57149e336c4de8a7d10a20c441568053011e0d6212cc981130a322c7368aa30e8621440f68310810303d411a82e5125e0104174899105de1d84166876719aa11a443f87fb07ae1b5462887dd0fbe033c09f81b5075e020444681d7047a006c20e8637140e0daa040c761188a051c31f80810df108c640480a1059a1d9c8ef902906621dc466a87c50b3a171c2e18c45037623ec12c823d0c6e197423f8edf0036342c3fd83d718a202a409f86a903da08c2050c00f0b3a011c404837f0142198c05d8339023306ec47d8c511ba60e2c45a85e506321b1408c40bb83760afc3f240a1853a1dc481487c523be167419c80a101761de416a87fb044a1f1436980f18a2233542f385eb0bd21d8404383bf0aca0bac5278a6912e61d0c41681e501e212a2112c33113d6260c4c08d0b14fa2a845268a6d10963854624874310621eac416916b03ca10ea05dc0a1101216748ef829d06721f141bf8c511ba61f7c05d8edf0d3a089217ac7230fee3dda112c0bb036a011c3b880b7044a1954130811b23da0b2e315867c844b0f1c6228cd50ec2051c3a985e71b12061c3728aa3154a1e445188e6d23460b8411282fb019e214442583d70b7e1ffc17740a18b3a0ce43b8855f010e0b2c05042c3836a05a634e80b6814316742af8087028e1d84622829d23be40a4198880906fe0b0c67289eb0ff61ccc6288dd3036a02ec76f87531c32181434280a11dfe4bcc0b442cb8ec20b1e2f386d2858728bc5508e151aaa1de41b08c5105c202ec76f42bf91f609643f48585032902de098861902d202dc2ae8680847b219c47d8195047a1614031426981c2098632a8b0284b30c7c16589c684af156c33c4255881a0e2a129c1310cf909462ad86bf0cf1091635a86b31182213c157916b071a0c42115c5550cf1071e4818cf5081a0ff469887cb0bb639bc738867f0a59046608c85ad0e3504ee32a8b0301c2011c09d81c708da0c7c8f284fb00c6160429f411b8caa046c7818681082e317429c421f8ab61eea106c4f70f2e0c9417a81c71032078a0dbc797064a01d42e98695038d06b60d78526832b23ec43387208313182425e800f0a723ebc14e4185841a2a2a0c1c8f9064a454c3f08d3119ea0e2a026c04d07a9058e348867882bf0e4c1c887830de240a2087c1390cf901c67c986d925561c6a026c2bf0572062400087c5067223dc45e804d0d7e175403a807308b623dc38e87172556040408781b6809b0ce4447804d0f8a000415c833911ee0afc45e80710312116c41c8163111a057a0b1c5dd10f221cc1618797064d057e026818900020ce422d8071107211b414e80090f8a0afc47b8779117a0efc15c87830ece006c3b9818302be058c2ed841310e61144130825506e9058e16183e50e564a240318195045606b40b1871f04a2094c833415f8f8a000415c804d06720afc47b88bd0036060c1df87670ee640a40c4845b00e220e4236829d00121de41f2872b0f061b7c43c85db25120f1c0ca822b06661c7c12b8259028604bc3b0847f07a101c6026818900020ce422d829d00121f1415f88f7117a0efc15c8779266603fc00d8183111e0c6c10f87c501fe1d9c47b815f1dbe01c422d829d117a0f943958783205206141159289080e00ac2ed9189061e0dd435583a5262a371c3148760845740a476f872b078e0ccc0ca871f102e2cec3b04195a0520f1c19984251dbe02bc1c78244830b087c3b388f702be0f9443e88750bb60bdc94483c70666145c3b092750e3e012c0f082691372077c3d6418391ee0efc3c187870e1e06c49448411078e10cc81440ff91ee177473881830f3221e417a80fe830723dc2ee8e7106360b9c07fc5dd11ee223c1be8375078203fc1ad415f8eea1dcc3c3876706361e620acc7730ecd013619c804d0da5044e23685271289013615f87c5000223dc45e82b9031201342f387610d7a19f47c994430e3a176c944827e809b0afc3e2800111ee22f40c4874b0572013420282c7081e0b0c1e390290ff604443c387930f321e2c1338269074a012a088d2010f0501363e282bf000223dc15c88bd061a1de40c483e50f06060c2ee85db0ece018c944841102b2057c0b183c720520ccc02681110f0e1e3c6374111a052044476a881d222d044619987670be60612026d02906661e0c2ee87670be601340888379022606161d2871f0b6e02bc47a81e082270dfc814876718de1e1a088d0290e961e4c111836d02221c4c38f404d86fa0ddc1158223078211b402681130e0606520c1c7c5057e000447b8189030621e443e85270eba1b6c38e819323c1060e3e28001057223dc15f88bd061a0624197831b08da060c0c981911bb1060e38e8183030a3762197c7c500020ae447b82bf117a06243bc8787158e0c9c3c4885f00e2) (ReplayFast.packedGroup 6 0x204c5518aa5154e46e45288a031cda2924108820f02d9055e71292ca81fb3c0c07e83dd0c620f1c26f88128277195402386c704c1045640480d111ca0a743b883bf0fee018402f859d0102014c01480a7008e477c814833106fe157c8d187230916124c24b813b111a1d843a98edf0bce39f40a9818709be1de41ee8eed25ca04e2068c69b111a202402988bd07fa018402f859d010200a4023877106fe3b7c08a84bd0af603441df855f02ae32fc3e092631c4a470c13582650a5e124479541578e4600a4288877123be40a41988cd50ef201343f88d0b12e617ac2f485e7149e0baa068cedf078e20242ce808100a6029c02391df20520cc41bf8791010e1d843a985e7029a01343fd87d9130624a452680d10c09045676f81151012014c2ce80810052029c023858d02ae1e44043853b0ec2051c3a984df0bce15548ef9029066205cc3bc415780a604542c685431dbe16740408029008e1dc48ef902906620efc2aa8779009a1cac5718a6b1c661f9c32a85390abe4c3a08ac0611012167404080530052029c2dc8c5d0b9a223408a8157035e11b49ef880900a606348ef4157805220242ce808100a6029c62e85b900c2477c1bf811502ae06363bc83bf0ee21fc402688bd07fa0f1c2af8cc70e15055e45e83fd00c2017c0238cbf0f82498c71291c302ae09aa08ac8090b3a02040298029014e317445e83fd008e0dfc3c88115029b32fc3e08fa304d50456040859d0052202402980a7117a0ff41e3800f1dbe02042ce8029010e1d842f3814723be0a743fd86e4814f23ec14d87cb0dee175c67a40298ee20ce401480a7188a20242ce808100a60a6c1fe840b19ea1f2c47d81bb23be40a4198888d029a006c76f8011009a1fec0f48d0a8023078c2aa92630d0219e40c68010814f0ce4369800f053a1dc401483390ece029c08a88090b3a1a7434d8063063e33d4342805301020dfc0f1818b078e0644143846d035e22ac25141918ece19142f985c723be40a419880530b3a202426d911903be1fbc0a6801b1892331c5518aa114a2289439a8fbb0c11062e1468865087e19d430740a78be61b8c014800f053a0ce4029808123be1674404837f031601fc0f180a70bc222f467a85550d0219e42c6818d26b9062e007829d0ee21d9c08ac77905aa1372053c7670c8a1b8c03f83c7086222b40f185f3014e006c08a40a786322094053932327be12642aa81b500c504562f9846d035e036433e86ab0dfe064446387610cd22a8c2f38115144a146206cc18d0256062c33c90ab04a901fe1fe8017210e208c21f820a8053003c14e83390ece1dc40298809077e00a447d8c4501b20f1c1fe888d1dbe01fc15a84570ef21d8478386ff0cf219f42ad883706e501fe2e387f70eee40a466a808101ea477c2ce8235101211a434281a500fe29145518e41032b0914462407f8fee1ddc2e381a5055e1cc43228a25140638cc0ca90391de602c403f88f30982193c28e41a58c8a171c3fb877714fe2a145128e33032a292481c80b11c821bec35a82bf12f606920cace33144a19143fb87772072180c43f8f89028b1ad412340d98ece171c1df87f70eee477c814833119aa167411a880908d210c47db8aa315422a945128e3313a239b44468ef30e620abc06c8edf07a60f343228145069a01fc055c68711e6182203fc0ab0aed00a61df800f053a0ce43b391df20520cc40298081101200a41f28cf508160ff41e3843100fe1f2c3698771077e1fdc3b38777032a15e42e781f90ec2139c2f3892319be1de20fcc1bb0ca21af41ff419583761c740ca86ab0ca2232c3aa876081b3331c42782af009a0b4418587a50fd60a0203fc7710fee1ddc62285c71f6e331c550804d13a23b4408e869b0aaa1a02014c00f053a1dc41df87f70ece1ddc19c902919aa014c04091df0b3a202414d88bd188a1a1401483c71f6e2a8c550888d14a238cc76f801b04b63bcc322807e80531dc43b388090b3a02040298339053631142e388bd0d0a003c14e83bf0fee1ddc1bf888d1dbe1c6400d82b50c8a1de4187843f0d62389414a802904ce036417d803d0d2607e2187c7710ece31142e3849d0936065c17d86fb150207e215fcef3048e1cb419542479de61d443a78211048d0ab63618678802f421c8e387bb0ab615742aa843f08da0fec00b421f8ffe1a2a0f1c823043d06de12a87ba80e7078c03981b6853723ec4e388bd063e219a12cc7bb04be09562aa8062847b04dc36e837284630834035421591f61a4445e40d1869e1d1a029c8090b3a0204029833901430c9469888f904a902068ef829b2051014e040805301421d9c2ce880901a208c462240d18c8a3f1a040c0530c22003c14e80a1059a1d9c3b880f50f8a167411a8809010221fc19c80d1188a171c4468edf003617a48c187410fee1ff452a8cd119d21474279804113ee24ba068c1bb0ca2085405d4081867202843b38771101216748ef800f053a014c1188c450b8e0b3407a87c5046a02040688a0114fa2a846fc8f150ffa0b94446892f00362862068c0a1059a1d9c81487c5111a3b7c00d80d0846306ec32880bb067208563ef823c81a3293c67287071fe501b606880cf0145014e404800f053a11a42ce823523be40a4050876106720b343b383310ee233543e2837f0102023c02984390d723b240688aa3154a))) (q (q (ReplayFast.packedGroup 6 0x1a440b185550aba4a24031810f026218620c9ca69031a2b8a047c29d111a3b7c3b88779009a023c166810715b606465268a67105a06362a1814f8d7a058a064c0c90e3d023e44682cd0f0601343bc8767053a1fec3b087711dbe006c6e682d5011e179c31d80130f46295452783150d72053c4948a7d01e5062619a86a482ff108426341738e4e0ef20b7d1e71042087438a876282db04c41ee41658cd61c7a0afc5150a262b6a0abc555047a1a0206fc3a5058101e606f8078829b018c944828907b61af425385610cf1051636e8b0122321564143846c82773b54683879106dd046e0bf9196822f477c1e381ab244d04563b7878b026a1e1a046c3bf011a1a443b3877310021e94026872b111a3b7c00d921515b61d8452686bd14ce50e433c40958ece1dcc3d2804d0e56342c446801a811b0efc046871f0f4a01342ee8691012a34c42a781b90c1a0cb425a86ab0c9a3b7c3b085e71ef21e94026808d0e3e025469881b90bba183420688f7000a30dc1b482da812b120c3c388f70de222f4148815f20520f9488583c6811b02343b38691017d023647b872b022a33d41768787111a3b7c0dd88010ef61a4445e808d10d2175444781fd012a40a2046c71d011a1c8208ac88d1dbe06ec47b87e10bb61a8c4be852d0de21bdc14886370ca21aac8148767078e4d843b0408d8d56194498a876081031e943b8829d05aa474c7ba8aa3078e29444c28f7d06621e1c89691de80bf01343bc829d077e0024777872b265a37fc2b687a9176e1ad416c84ad06e1014e3c687bc805f1ec43d588050a8d005e3f7877105aa1fdc00b83be804f20242ce808100a6009c030808d005e017c31f402f8b3a202401380530102017c08d8061011a051c007829d0ec2009c8ef8767022a1fbc017880f022e0efa017c1150fde046c030808d028e003c14e859d1012009c02980810ef20ae409d83bf0f16149c4618aa114d21ea42a1802f020306bc192887d205a040426b413b801e0a7408a87ef0ece046c030808d028e1d8408b91de822b1d9c08d8061011a051c007829d0ec2009c02991df0b3a202408a813b077e002408bc4e7232628c471981170c4504ee2c58338822b202408a8026823701840468147001e0a7401391df20520cc402980810b3a202408d887f00e6083427b83bf1c4a3de43de87788237009c029859d10121fec391878d077e13d43dd408d801e009c040859d10120dfc0dd808d09c2071c19c411786c61d62030c00f1012009c0308115801a0ce206cc55d0f7502de21b880b0422196a030c8090b3a02040298027016e00bc1d481ad06fe20242ce808100a6009c05b80d90f16018419283a910fa40b426b852720c204062c18193044d03663c5832509c249342358527103a1b2422440b780c202dc013805301021674404833901b206ec14d80fd838e138206cc3c7188a009c40483390ef20efc395829d00120ae43b391df20520cc466a888d1dbe006c3b98d0b15b617ac5268cdb1976051428f40d191f212047378467117a1b2c73840b7877e0a74004802710120ae403087670b3a0c94040837f067223e41fe888d0946126c76f9213087e137c2b8862d020218d2030c59d1012009c029808100bf0834035802f91f20ce2014c1af04d1009e19c80810b3a00a402391df00a620241bf80a700be33d401388bd11ca0a744468edf00c200bc06887610bce03640b68187016e018c855828d0d6210fa06cc0a7188a011c3c8817100fe06bc1e380d908621a0418284df038103460178655008e03440da81a91606046c78182ca81a31954043804700c604ec18f848d02ae0a2c07e87c1022e157416f402f808e1aac0a386790cfa19540b2855b1e0600bc23681a91e0e466a030c88d1dbe2024029805f19ea009c45e88e5053a16740408029014e1dc481491df0ef201343fd82d501a2053408a8061028d03463b885e701e21d84030c0870d99009e34b800f053a3b7c404805f0b3a02040298029008e0dfc34e8063063e009c04386550276055c0cb84db03e20184355802e80c3167402f869d00c6014c404837f010200a4023831f004e021c0ab84db03be0efc39187710fee157c32a81650d0a029c62280611186321c55185b914a2289471987451f7617d40c4406180a6202445f814d030e0184358846c804f20242ce805f0d3a018c18f88bf19ea02040298029014e011c3b8837f0ec2051c2f3814d0516009c0c3815700eb1ac40c540618d3a018c03a818a804f011c3c8816f03c60eb423680271145017e04080290b3a017c0438761058e202402980a7028e1e4406888e5053a011c3b8837f00c205368ef902906621de43fd8f571c290186030807f0aaa053208ac7712052477c3bc804d0ff60b54112405f8d36202406888e5053a167404080530052029c023877123be40a419883bf0fee017c35581470caa223476f867918ba15ec2aa85410a721de402687fb0ede137c078892280bf1a6c40480d111ca0a74040859d0052011c3b891df00a60dfc08a876f02e6017c25e84cf0af614bc3b0801302da0b1c3bc91791606061c200923a82e70efc47290290662017c3b082c71ef21de42aa8d9882db2024472859d06fe123424b888d02ae3b7c84f85e7030d017e1df88e500be029c62280470ee208d42348611111a04ec246849702ae427c1e38acf0862) (ReplayFast.packedGroup 6 0x188435b80c1018a0bbc1728cf307ae04bc0119028804b1e0c1e38e69155224ac5528e6d1546270c4cc842519aa06ac8ef819d130a2af473081cf0e461c9c06783d7126225e40218025077a1dfc1848e1b0e6e0922012c30120fa052401240558ec21dc404280510fde1fdc3fe87ff077e015455180f30ec2223476f85e70242270c0d591df130a2af4394805680ab1dc43fb83bf0fde014402a80f383c21fca05cc12501720e1a02ac7710ffe1ff43c1847d05ca25dc1748933078e087c21287f70fde223476f85e719aa014428886e30266477c079805513c61dfc4208479029201f402281a7099612bc1eb91bc82670efc0288121903e01e202ac7710ffe1ff43c1847d05ca0f1c10f8a3d111a3b7c02a823500f103ce8ef81ab078e316417c8983157a015e393806c80ab477c0d5897713120f1c21285e719aa1b8c0798a4d1442278c097863d0c2a418c11b89c10e520f5c4e8812100ae015426587d1034e1d2456981ee825f26242f3814b051e01f402b84cb0e8218143a4872907ae02a40f740f3a3be06ac0f38982810b01a40288cd50f061dc43b081e9111e40a40798aa315422a945548a51138638cc736892b034a1b341df87231aba356c8328e0d09be07fc2a991df025e40a43c1888d06fe0e3c3c7871f0f0e011c0428415097a105c3a087c50f8104be3c190290ee2223476f87a50a221b8c09740c99dbe1d842f3879d019104be66a8e330ec20efc3918e0d025e41944e185531ab6294412d85e718f204cc3f3842f066e0d144c78213061206320d2c1b500d105ce2f3878319aa1f0c8ef8de3228e0fb434c80cf02e5058e3c1838f0f5e1e3c0d2871e825f10b4180814910961f4c0db40f3a052223476f85e70ee21e0c66a806900a206d436683bf0e4603cc1bf838f0f5e1e3c38f87870cc6011c09781630b1e1adc70684ed005611b45308b3513da12520b1c05100d20dfc3d781b50d9a1a4444681d314b635746ad84df03fe021420b81630e121afc6288cde83a744d43d28477026503ce0da83bf19aa1e9407941b783a606da079c723226a179c461847709560b94174813314b629f46ae90650c2606244c18a2113662c7c079413385de27bc17487230bce293c63c89eb0266062426284b30e8215a42a441e98ee201a43fb81b5077d07863d7878f103e1e1a0d2c0df0f0d063642781d30dc101a603481a50f061de414e8771078e10940c688c883bf13fc13181a98d8a311a0d2c069111a223c14e87831dbe0b543fd876120520f1c73485e71a25023e19f8341105101a614e804d00a201a4447808f0d9a1dc43bc83bf034a064c55041a58ef20efc2b2878303ee184437188c51c2a11dc291408f8786023c085c771015b1e0c3bc85f10f0d026600f8356811f13fc3268c470ff21e4436486c50bfa18c4131940901d20bc47ec83e280d3223c44686e300a201341e18511011e37a43668cd50f061de414e87711dbe0b543b083bf205217c42b285e700d22a8c5508aa514a202647368deb143602b2034c7790bce1dc416a8225077e159466a913508ee0bbc03482e913de264c04c8a5b0302194c0858ccb14d5026652789eb15b613140c4408f87861e0c3bc829d0ee23b7c16a87fb0ec240a42f887870132008c5518a3b011e1f0c06f879c8047179c3c18a25136e261419891df01be1c7c057838f1d8a1cf4011408f8f0e179c14e87710f0633542888a3b08ee12ac89a841d0f860b9476a8dd901be023c497837f01821c7c2628045015e11ba04cc7611dbe179c3b8878319aa08948ef80df0f3a1c7c42980af122213140478aa315422a944c28ccb14d239b40c48cb11096268c65a408f8e96144451d8477095610741748dd913f6062406084f1013101e6447879480a30a743c1808f00a201e420e842503be0f1a03cc0510ee20a743c1808f00f20efc3fb888f20521a4435e867d023a3f041e3810382061a440a781a90d7a19f412b855d080a0a3409b846d02720f6c17b89e082071f7c0d4407980a2223476f829d0f0601e41e3888f20520f9c19986910d7a19f408e938513a627444db8aab03c21e1c38f86510b4a040c8ef4079811e0694028c88d1dbe041c1668771053a1d9c3c1808f0ec2179c31d8051084a0f1c4479029036a0efc3fb87231946296c5278ce513d6490c65c4051911a3b7c3b387610c76179c0838771053a33543718051077e1fdc651921514b61f4c3e88ce51c320c4c3024051911a023c14e87711dbe0b3408381b5078e223c814879500ce01e40f487d10fa622343b38edf0ec206d41e3878320520f9c199863b0bce33543718a2900a202c429b894c83d3223476f8761036a0f1c81483330bce342c03c8051911a3b7c0da805080f31e0c1bf838f0f5e341c76a80790e3d01461e3878320520f9c19987670ec218ec2f3829d207a28a438f80b100a2088c1d28d0700f20dd2028c7270e520f1c81483e70bce18ec11c8cd523be009c63e81e70552293451089ff05e63864028857483cf1c9c39483c719b6316423e847705d201b44c886d5247906d634881b4834b1af40d241b5836a11640d281550d861afc203813103cd077e78d81a8836b209441181c7036903ce14780f2838f1b0c23641b78b92213a0d2c691036a11640d241b5904a208c0d6c46d026e19f20aacc51036d04860aa807d02420f3a0d4c6bd034b)) (q (ReplayFast.packedGroup 6 0x1de402883bf00460a7416a804d111a3b7c3b88c450f061b3426e856500c2184402f8aa3154229447198a6915b63944571823313f227bc254405f911a008c14e878300a2018430887711dbe1de462282d509ba1d9c1df804d0d9a159466a80431cd211dc3ed82e5111e24bc81485f1015a011420d871f0fda068c2a5838f015e29ac07d8fb500bd01863668779077e1cac0268771188a1d840a38ae11cee203477c801315422a9c0e5830714920182028c74b00460a743bc82d5009a223476f8771188a1e0c3fd84dd0ece01445518aa1154a2a9c5548a51146229a47368a4912561ea43d590c30a861e1c0348071010e1fb412687830e3e068c09287c308f205f442386ab104e1bea038cedf188a33543a98761028e179c211861b13d6024c0e88f5280d3430c3c38a690f52150c3d58edf188a13743b38adb0e8608fc37a8849097a13140e4859100c20b1404387f901121fb405185870d6a4512030cedf188a1d4c3b081470bce108c8a289eb0126161a028c771111a3b7c3bc8023188a0a7416a84dd0ece1e0c8e980430ec201441e384251ea21c7c11d87f280a3008c6228771053a1de48e9876105aa010c4468edf09ba1d9c1e1824d111e042a021c7c31189008e446802311ee01843c1829d1dbe010c3eb805100d201dc3488071029e1af445e864d234219f47d8863480ef223c81483c707ce0ccc21283bf0e461f5c03c4069804601dc021405783da158a028c88f20521e0c407806909a20f1c21283330105010e14e888d1dbe1e0c0308043078e01443bc83bf0e560024348804d111e40a419983e700ae053c35e85431f261ea438f83a714d5015e19983bf0e5610943b087e70bce274c5359225270a1ea4355811d0a8619ea028c043078e008c348804d0f06018447b888f205202e43fd805107961af43b3867d1f26370c13f94430f0e22f442a911680a3008c3fd888f2052223476f80610ec2025c2f381110f0d010e14e80230d220134030809500120efc4468edf11ee015c04280df00a21d9c45e85db018a48543b086bd00864aac38e4095812a008a090ca4f19ca27ac921874680e31a4435e80711179044e1468464820734dc2fb89ea81ff11541174095812a0182079c7c51a621d0c3a0813f0909037e34888f7010a216a062c70f0361015e34888f7010a22f494485db00a2015c35f80ff08d9025e348878b0446445c3b4852704ea0ab204ac88f11ee223434880510a4e445c04288bd080a4a241868f4d0bb606c4a12811303861d7c9ab879b0aa21632042c0510d2234c445b813115da0b6c33e406180461f0c03091df111e40a41988027111a3b7c3c18083077e1c8c03b83c707ce0f1c8ef888f20520cc43eb808f00f31f9c4e983cd00f209c4361844a8107223c81487d7111a3b7c3c188f7101e01a43de83c704e2143c1f383cd0ede1e243c589d3020e134c3c340618ef2223476f829d0f06008c3fd8083077e0024030808503560f1c34891df11ee179c8de8117012a1c7c35585dd012d01861df802300c20216047876080c3477c14e888d1dbe223c8148e910f0e0cc42f380610129020e3fd829d0ef21f0c4468edf0f06008c3a58083018a02143b040c583560f1c8ef85e713d6260c44289c1136627644479029004e0f9c6f191c91fb62aac9c283cd039a417c13d90bb12d9020e14e91df111a3b7c3c18023111e009c06280830ec10316447902906621fec02685e7022a27ac4e0908503fe1d940288526810b23dc44786910d7a053c33e80b904ea021205cc4130bbd023e47b86910d7a053c33e943f2342021602a86350ca22caa041c02311ee1a4435e80510cfa093c0988139029a176c38b871d0ca2020a03cc7d711ee1a4445e822d078d01de3eb88f70d22055c42d4069901e1f5c47b908704be219c45e92890bb614cc3c5814080c3008c3cb85dd11ee1a440288ab100ae1afc236831b0bb221ec9448d6880af1c5c38e94450cf90146348829e809f193427f8054808749d422781428047008c021804f0fe61e0c1c7878f0e3e16943c3404f8086008c447806080871dc414e878300a201a4011864d0086013c1df87f702060f1c7348aa31c66015c54540438ee20a743c180510046193403487c323be010c1e38077077e3edc55189c31c6637ec54580c1010901de0d583c7053a477c03c88c5033a2a8c0ff89c30d7601da03cc7ef03be01e202bc4df00ab1af4316404f809e015c02a408589be1af4319407788a6407c02bc8250d89015602784d508a5013e27f89450351010e011810300d1009623c91b108e9008e14e806900a21b8c44680850f063b7c3b083c70bce01547348aa300460dfc012807906be1dc47348aa51cda2a8c7198a5115423354288823502761b341df87231ab641940278e0d13d63d8419f834105e60e044c38a17132607bc1098cb706021f52012c37f0f0622340d58027024a0e1c4c280b90cc6011c3918c51077e1e4401287bd0f82105c29e86b10565009603b826d04de07cc7d140238ee21e0c04283c700aa39a4554892b0ec2223476f85e700a21444371802500f2008c0bf83e70fe5008e1af87710f0639a4554892b154638cc55087611dbe179c66a823500461b341df87231ab6419404789ea804708d45188a2514a21e0c21287611dbe179c3b88cd50f22088c06f87690f3a1c7c06484df097e) (ReplayFast.packedGroup 6 0x255c4d680d50336009201dd1df11061e0c66a871f024a068c0ce83f7004a083c22f89ac80330a740018009077e1fec3bc8023111a000476f8c450f06001c308888f205200ac1af80190e3e00bc35585711dde2a8c52886c11b5a1e1a017c0e31f3a18d432a84df24261d9a00cccd5015e00ec00c8eef15462a845128961136e04840c7802e807702bc4f5898312be293451089b31b5a1814017c4c90a55006635a86b30d560e3c0d18335005e10b4882859b02ee2a8c2a183f3144a006433c402f866a0cdc17480a312b2131406b812112be4082015c29d23be2d7402140198d0a1a7434d86010c06018c15080a4800f311466a8761028e054c8a18ae11af6024c5518aa1144a28c45348f01097e2edc3d484eb03a21ab2001c88d1dbe00c40118003033e1d4a001c7fb0ef200c4011888d00023b7c3c180030bce1d844478007005e0f1c02885710dfe00ac00c402fa0520a746228425164208ec0b24007a0523b7c2f3876111060a74622878319aa1f0c0138007118e2a8c5538aa914a228944db8a49125601c4866802f0e3e0f7c3b381071f2e1d1c11781e508a900be4db8c450f0633540d181db04861182003d1df0f863b7c2f387610bd6220c14e8c450f061aac35986b5000e03d41ef8107005e07943a38a4d19b631641ce8042805f17ac2f385e919aa117c05189570076035455189c30745001e76f80590ad625740608c591bc5000e03d87fb0ef200c4011888d00023b7c14e8c450f06000c447902900f2001c5508a3d118e0f1c20e805e8033048c1e240079dbe293c6728d3713d631e4090807714ea0cdc00d85870e3e01941c7911280071d2c14e888d1dbe008c6228783006220ec3b0888f205201e434c8007145e2a8432082e1097e230c46382e309be1fbc402841d057a1344388806912b61e1c07a80d30006022c88a40078ec21e0c622872f0d3233545278ce51a6e29a44f58c7902423c0419b84c5099212142c38189000e0e0417983450e86283c53289930f0a00bc3c7830304e6039c10b85ff015e133400c82410a52347c4ca407b8046051c35587fb0ef2223476f829d188a1e0c018888f205201e402883c7084a2c8c4d984e280f340a414e87830f86477c013833113d6260c4f28aa1144226cc8668f01070501de1ef866b0ece04343c3406985c212fc06084df06ee1c441e0405f80a2048c1e286fe80a3027c2b583c501d6149c23690230a0e05d2018c07700d2017c1df8031111a3b7c3b88023188a1e0c02887a5053a223c8148079078e1e542128e69047646e40488aa3154a2a9c38f8a51140639b4524841b00f61d9a03cc05f00a2008c3be806101064a2403c869d0e121ed445e40838fba155403e857119bd01de02f86cd077e00c44468edf0ee2008c622878300a20a7435586b30d6a223c8148077078e01f403c869d04a501e6944805118a201e203ec69b045501de39184251cd20ccc1f38aa315422a944c28a51136e38cc4e88e6d0bd217ac12d8d5b079a3f3416c811e80d3017c1df87230d9a00c44468edf0ee2008c622878319aa0a743a98761028e179c73e888f09d640a4397820714a2289412d8f010496062417a405f80d202245518a03136e25844479029111a3b7c3b88023188a1e0c02887a500be01f403088250b561bfc03b805880fb40a43c1829d078e1094271809080bf01a40448aa912562a9c5248aa31462270c4db8aa1111e40a44468edf0ee2008c622878300a20a743a98761228a179c17085c51996017c03e87c3084a020c1e3407d8b5605ac2f389d12052335403e8083078e4e147b0904d20be1c9c1a840838b56208c09b802b012901f68148cd523be009c1988699219a02ca02fc0510f060a7403e802300a2223476f888f0e96017c0348089155224ac55190290ee231143c1829d01060c04239847907ca0f9c0cb81a3078e1c7c22c816902a901a60448aa314062584447902900a2223476f8771004631143c186ab028e016403b85ab00d101de07083990c6a04143b34069804631140a3806901122aa44958aa113a22a8c4db888f20521d2c4468edf0f0601443d2805f00c216241e3807706660f9c9c2856f219a0d4c1e680a9062d0226018829d0112230a04ac3dd07c64a243dc869b0d010226018829d00d2231203cc11300c501a6011829d028e1aac3c18051111a1f0c2128069078d01de81483c704761c7c33587948063223476f877100461e0c028829d0fde1fdc3fe87ff111e017c0188079154601f4011829d077e40a44468edf0ee23114041902900a21e94011829d00ee01840484083938626641df87830ec2179c1828ccb09be05cc3b681ff0c961e4a02fd029077e1dc46228783004e058c3c7838f00be1d9c08387870f261c7c2e386450eda19ac26f8761028e0bf425f407980460a74028888d1dbe1e0c0188051053a1fbc3c1807900fb107421283c708b20554203816c80f3231c14e4077911a3b7c3b88023188a1e0c66a805100c20f1c11d84e30e3e26dc7a8857f0ecd00c681487710fee0efc3ff87fd0fde311466a81470d6a2304030821f05ca0f1c3ca892f07ce08ec0338031008211cc23a871f0b1201f44208843107e1bac374808709961d9c7888a010a3901c62fd8a7480d3018404f88251046172c2b5406188b2055434e8407026219f457686fe80bf1dbc6ab827680a3)))) (q (q (ReplayFast.packedGroup 6 0x12f402e822101d2118c3124089815e1a247d682850c1206640f286b30e7e028c7fe825d1549019614e802b205231144468edf0002199c1df803f078e1c8c36687710fee3354044802901c61d9c1cb91830e1a1bfc3e887d300ca26e45528fdb076a2312044d0290056311414e888d1dbe000433383bf007e0f1c19986cd0ee21fdc11a861119aa11a438f87ed015e01ec288807f0bd617a40418a4d144229ec4d9825b01563f6c89580fe8107336c65d91cb086a061203fc7230fee0bd44c280cd0dce29fc551819480f7223476f8c45053a00ac0008667077e1c8c3b887f70ece19bc8c187c50cbe1bfc31691a10cae16ca015c88d1dbe40a401391df00561dc414e83bf0fee0cc46228cd50d9a1c8c00183c708623edc0ce8aa3154a083c52889b7130a39b412d8fdb08aa167a015c027111a40a48ef83311dbe0a74622877119aa00ac0438767020e0b343228003078e01ec5278d3707d200cc7ed887f08aa0a3c3a0407b9382280455086608067293c67289eb1e0229d4019402ba3be0cc476f829d188a335438f87ed015e00ac0018767020e0b3433783c7086234045278ce51a6e0fa48bb800b0c0a3f6c0f6868701fd01e600088e5073e039203bc429000101d6000844d0c4e456410c88e5104203b422187570f2211b42d8816f15fd00ae015879109fe01c6367815080cf000421e909e8053038c033802921161bba032c0e314be28147ce86350caa137c03240698446231c461841d0fde0b4c3b680c109be3f846748bce80cf195461a403f807e0002031c001073e0ff421e80351dce427c2d490ab238a0a6201fc43d006a3c6c84f8293007e04dc098846d18a2018c3dd85b500f901965458f9917c90186628807f0001017e00083fd058500ae3fc8f2f02e22cac922855d0d05000e00083fd00be00ac78380610dfe0da4194800308b20552030c257035901762ae865709750066316862f23422cac341400380020ff402e81310e1200642ad80028057017c00088a918a202d401587090ab611b202fc0010d3a1a6c6288063051a01d202cc00100b21a7434d88b500c6078c0c54059800201fc454802b0b560182023c0010766011c05381190175015e000865f0d890156000839f0ba2175c31281d680a3000447d843f1e36427c433805080a7000447d8691029e1af402a87170af209d2019c0330c09014601584b68087000447d8691029e1af4016867d0aaa157417f8b2b03f500ee03386d123a900ce2ba80a909f900c60008691029e1af40168555188e02f467a8502805f11b4016c69104a100960128000805700041fe8441117a0f740948c50804b1b0c03e867d0c8604ac6284001801e0002011c3ab0f55000e1b481bc800300043d280311076008c4468cd50f06311414e8edf000600841e38425111e40a4199823b0e3e00ac012878f0f0e14c41df88c70e462a8c55387e714a2292420d8767020e19147cb8773228a1d1402b8740804b00841e383e706660a742128c450f4a00941df88c70e462a8c5508aa9020628944db898513a224ac03890cd06a617ac56c402b8046311414e8783006200040018021078e10944468edf111e40a411d871f06661aac0a386b30d6a038c0168f9d0c6a19543b3810700561e3c3c38531077e468439187730cf21a0c342811d24e63f049c285e90bd6202c4e980a314a21682015c76700420f1c1f38333053a109401283bf23421dcc33c86830d0a04749398fc1270a17a42f5880b13a6028c0f28e2e804b008401583c68007223476f829d0f0600c400087d70f4a1f0c8ef888f2052009c1988003004a0f1c1f388c700662a8c5508aa904e226dc4e8892b00a6393c58f90cd1da20cf418b4025806200043eb8025000200c43eb823d008600bc9a08d24805f4a241ee4003a3be223c8148331004e1f0c4468edf053a008c622878319aa0004018883b0d56051c35986b50076000c1df872300860f1c21383e7005e274c4f38aa3079a11cc73482dd05460b5c26c40438fae08f49448fd50031000e01880010fae008c407800321061ef43dd83c720c22c843c58b1d1cea21dc190829680771aac03e402f9386261425882b6805714c49ec40218fae08f401080258d36055a010c67725120f741f08451051a11b4031855b0d3a1c2200cc07d02f619f2001c00100621f5c40787bb0aaa036411e9087238e096494483dd1a4a1a740874001853a1de43fd8023111a000476f8c450f06335400183bf00120064323863900561f0c8ef8043004a469c5518aa1155217a42f585f514a2270c534892b0e8e2edc0e482a508be0cac010895713461ebc6f1914701aa3f7c7fa402b988a3b7c32287670ea61fb431b802d186a106c35584df0f0e3bbc3ba9386804b223c015902880330a740018009077e1de4011888d00023b7c62287830032220c2f485e70bd6054c012835f111e40a401d871f005e1aac7778aa3154e29445248dad228a1e1c29a841b02b100ee66a81a3071e02bc028803b1dde35245518aa114a228944b089b7031e03ec0af852a80771acc35a803a80a30e3c0d1842d02ce44140bb8aa307e629442a587730a6900ee057838f057a028c4ad912b01ae2e22012c88d1dbe17ac2f38883053a008c622878319aa00c441d87c323be010c8d38aa31552270c495803b01ea223c81480271bc6451c1fb820f08be) (q (ReplayFast.packedGroup 6 0x2c1df80290ef21fc4026872300121d8476f85e7003a001e3a98006803b00243b08029009a1dc400583bf0ef21fc476f92150ece1c8c00e8779009a00244478015a3be40a4013801480531c2c44688bf001600243b08edf0bce00a40a38003030d00a6004800b0d9a00648ef83bf0e46223c013801d111e40a419887611dbe179c38f802d00a207641e34019877e1d843b88767111a3b7c00c829d00ee31140a391fe803318ec2f384e70e4600043fb8457242a39f462287c50d561a4403e8642801722340058009003200041cf813b0c7e0b3403c829d225a0f1c0a38c450ec233543b88edf0036179c014888f20520ccc0194029940228bc55080688033002c00c87790ff6223400481470ec200043858edf0bce311445f808100dd0066446800b00ea0a748ef8009028e31143a5876119aa3b7c2f3801905c2033ca139029004e0cc400183c71b1210c43728aa315421ca439383d713862744195898f23aa25b401d82d9027900660048c450ec2000c5188557078d002e000800b09860b344479029000223ec005839f013a0f1c19980090ec200641118001002736e401686248017002c009801d8cc6011a009c88f2052477c19880090ec20b340098019809a1fec4468edf0036473a009c00100160ecc0dd88fb0d2200b4012846d0632128c2508dd32681002e8ef888f004e000410c829d205200240058013009a1de43fd82d5111a00563b0871f01960cc476f879d015e179c4f5888522fe008c51789bd023610c4897912b06aa0a9c093401382e21a44012400b8ec21c7c16685e30ece002c02687fb0da602bc2f383148017000410c829d111a3b7c00d8ec514423164a0a81b5078d0026447888d002600f414e802f00160024000835d002623e405080191bd200e481482b90ef2311400a83be803300a411840159dbe33543b3801b0ee6484c56d84e5149a336c65d8af103fe205c8ef8331130612c435a84391195002e0048039005e004c00c80010766028401e832511f2000c02786ff00fa33d4802838b0946365402481af01a2051436e80e30a164d92004c013007a0a74009803d005e00e40058019008a34c409f87e300020c943cb88f90bb233d4288804900c600541e38de90fda3b7c004871e802b0e7c32f84a30dfe3b9c33e4009a0520ccc00483bf188a335411a802723be007400a85e900ba015a031c001026202d40ad405d866202bc6728d370c2e0d5c89582b10e7a1154243822e80af10c44e08aa106ca148435988ca808b0004192879711f2176467a806b0dbe22f43cf82f71661005611a8c450ef200742f58009077e000415c8cd5002a0f1c0ae87e31a6203cc02489d70e1100562f485eb066202bc2188c9b041e11544978045002a031c10d86b30a3e2a8c52889b71fb614d200cc001064a1e5c47c85d919ea1f5c03591530dba367c7998da08017004c01e829d005e004c00080191bd2335481487671dbe006c15c87790e3e0efc004877315b619240579213149a29542f585e909ca32ec533892915e21eac3d4800b0396159c3564019807219bc0178013009e1bfc317862d003203ac8d086dd20e5013e3eb8001102a4f7c83087c8807b026c0004039807a004c0008483005e0c9447c804f073e015c01c8691029e19f48d086350cbe01648c082c908d9016600083fd01ed013e017808f0025012e000808d0ef100f6009802f011e00043eb832511f20e7c32f80390dba11b42ea9364807306cc22384a0805f223402580130f16000419288f9005e021c27f85d919ea00e4293887b04c61d6a01ccd9f1e6615aa00ec0af066226a444280cd125225944de86870d12181430e81ed090a007406180f8805f0004009878b009623e401780a10306162c83081010a4d00be0008013005e0c943c5803d0cde1e2c58e83f10dfe14142b58b2b0071012e009878b163a3644362846d008300040d986910cfa14b40958d30807b0e7c335804b1b7900be00088f9101e1f5c1d44013911e004c01e80310002004c01e80410cbe1a44012802e8083004c021803d8da600f4009800f053a1de43b8804f0ece06446e6403d911a3b7c1df8013001e0a743bc804d0ee2064c52d8a8b09be00f43b386bd1e5900f66e68a4d029e299c8984013801e1dc414e802b05aa1de4622888d1dbe13743b38235009a18448148cd5000211a4009824d00520efc366871f0fda018c1e3833300fe17ac2f48083149a288452089b3011214d2009c771053a00ac16a8779188a223476f84dd0ece1fec02686112052335401391df066200f41df86cd016e159411280f10bd617a438f82eb00260fa435a80a2807b3b7c14e8771010e1e4427f871f015e01c43f684ff0ad6030459586830a860704416803d14d6258407c40139c2a004c5508aa700b629241428484805700ac020803f807e1e52020d02900561e1c0f58277053a1dc401391df0662223476f8041077e08243918e491ab5010601580590f2900ae3b8829d000200ac33383bf0fee0d7c11a8c4508d21b34391803f078e019402e80f50052038c36b83950ece0e5c31b89cd0b8e1bfc49a86350082146a02ed0290056311414e888d1dbe000433383bf007e0f1c19987230d9a1dc41cf82350c223354234871f0fda01ec03f85110bd617a40418a4d144229044d980890a6a0a3c3e28455038a079432f87450dfe) (ReplayFast.packedGroup 5 0x1e542f380ef0e3e017c6288061002e0efc10491b91ab611ec21b843914b613b41c482ee80270a7476f90290016477c1988c4500061e1c013804d0ef21fec74883bf002a004c1e3843100361d840a385e71d46489408a8efa80373b7c00e801b026900760f5876f0f021d9c1ef84ff0e3e1da430e81ff1b7d006e76f85e90c2207ac1988cd50e86016c52b89c1148626f48ea906302123e341ab820101821c7c2fc845f003e358c4ab876703aa170435a80370de5005614e87790ff601343c381eb0662311466a877104ee0b541028e671efa384c02d8f15118617ac2f48a5714fa1acc05189bd03ea44ac05883b88027002c8ef8edf2052000c3c387791d220efc3fd804d03d60cc466a802700261d840a385e71d4604544c28885026a137c53589bd0f020fac3b183f9038a1fbc7a987a8802740a4001878703d6002c8ef8331004e0004009841d088210fc29385071b221db43b781ff00b629ca009c00107fa06841ee81311a61002e447801b0016000c00780130029006e005800f0006008400acb21078d004e00088f907fa10f401a8059026204dc1d08d31037e0a4424f83230091002e007888f053a000c3c3877120521e54033827100161d8401582d50ef23df44cf8cb0801740a414e8c4500061e1c3b8800b152a1de2005c03f0007000c385400980020ff40428214800f1b0c020400580021f5c348821510d6009420686dd02a9000e45f8001000623e40048761001a1fec4468edf0bce00148ef80070906223c00d9029066226a44948ec50e3e06ec07e82ec800f001c1df91df00121d8476f85e70006000466a88f9188a051c3a9800b0fde0ea4050888f0e3e40a451183f4801700240a38007077e1d8476f85e70006000400687790572045c4478015014201cc101400780121d8476f85e7000600040068779057222fc3a58801242a012c3b381470f2e045c0ae888f01420052002c88d1dbe000c000800d0ff60e7c00283d9077d0016000839f00121d842f38003001a1de415c832511f21d2c400921500961d9c0a387970bb233d46ca841d087a0014912400380020074001829d00f20aec3364003911a1dc400583bf0fee1c8c00487611dbe179c001804d0ef2001c00487611dbe1dc400583bf0fee000c02692150ece1de42f38001003a0e7c1af87230d9a08d447d8055013a0f1c348888f0dee40a41998f610506008c5178a5b09da09f413d80c90ca60602001c0090ec23b7c2f3877100160efc3fb87230026051c00183c71eea01ba009c0090ec2179c3b8800b077e1fdc000801d073e1c8c36688fb111e027481483c71ec2296c8d781ff00250076385888d0ee2))) (q (q (ReplayFast.packedGroup 4 0xccc348802508da0004001878703d63b7c47d8625002a1c7c0098e4510fe179c4dc87611916053c3a185550f8a190a00ac3a109120b9c1ba40138002002c016862500a20f1c1998691004a11b4001878703d63b7c47d871f015e391438989b313761d9c516898312ca1c8c1df80310b564f443b0879d2452251406085251ba9003e2188cdb18b2232c83187ff0ffa01b2004c001116a1f2c47d800303760e84251849d02c21ac43124007800a3b7c814800304ee1fec385877100061e1c3bc8f7d149a299c026800b05aa20b4658854304e2001c2f3814f0ec1001e00187871efa293409a8b2323be019c1e3400580160014000800b11f6000c3c390291dbe1fec0078691000e0a740258009004e0e44009871f19ea22dc0dd85db267e0aaa004c00b000e003c14e804b0a4e00241e383330d22000c3c381eb0ef2013400080150bce1d8481180530ece194408687bf0e3d00560f58333164629344d98fa51c8a1d9c05f871e80271a4400088fb042a153c69881b904f2189424f812d063a071a005c88f001500363fb87231c79002e446800f00261d4c000800b001a00aa005c29d1dbe004c3a9902900061e1c00591df004e1de400a8e91033e0efa009c00f1dbe40a462280030f0e002c8ef8cd500020a74009800d00561dc413b8761028e) (ReplayFast.packedGroup 2 0x2c00991df001a179c3b0803100850036005802d00a20f1c1998691004a11b41678077053a000c3c38771001a0efc018876100221f1409a87290e4e005462c800f20c61adc03640158e4e1ca419981eb149a26cc7d08f8d0131004634880250b5600b423680510002190c99180108027002c0168051078e)) (q (ReplayFast.packedGroup 1 0xe4438f81bb0012374c06d4009800236d40ee800911f602740018277117a190c20581790e2a006411485ab01ba498a006c007000a3b7c814800304ee) (ReplayFast.packedGroup 0 0x339111e2234000800b11f6000c00287872052001c006837f004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h45 h50 h58 h59 h60 h61 h62 h64 h122 h188
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2817,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z900,Z3653,Z900,Z900⟩,⟨Z1513,(R Z4136 u45 45),Z1513,Z1513⟩,(R Z2138 u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2927 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),Z3829,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1616,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z560,Z3309,Z560,Z560⟩,⟨Z1172,Z3970,Z1172,Z1172⟩,Z1783,Z2465⟩,⟨⟨(R u71 Z714 71),Z3481,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1376,(R Z4060 u60 60),Z1376,Z1376⟩,(R u70 Z1944 70),(R u50 Z2663 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2843,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z3707,Z931,Z931⟩,⟨Z1536,(R Z4160 u62 62),Z1536,Z1536⟩,(R Z2194 u59 59)⟩,⟨⟨Z421,Z3095,Z421,Z421⟩,⟨Z1057,Z3882,Z1057,Z1057⟩,Z1638,Z2367⟩,⟨⟨Z586,Z3328,Z586,Z586⟩,⟨Z1202,Z3999,Z1202,Z1202⟩,Z1829,Z2487⟩,⟨⟨Z755,Z3519,Z755,Z755⟩,⟨Z1407,Z4077,Z1407,Z1407⟩,(R u7 Z1978 7),(R Z2697 u114 114)⟩⟩,⟨⟨⟨Z162,Z2866,Z162,Z162⟩,⟨Z972,Z3758,Z972,Z972⟩,Z1563,Z2230⟩,⟨⟨Z474,Z3231,Z474,Z474⟩,⟨(R u70 Z1095 70),Z3920,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,Z2411⟩,⟨⟨(R u6 Z635 6),Z3380,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u57 Z1235 57),Z4024,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1851,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨Z789,Z3574,Z789,Z789⟩,⟨Z1427,Z4096,Z1427,Z1427⟩,Z2022,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2893,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z3791,Z995,Z995⟩,Z1583,Z2266⟩,⟨⟨Z507,Z3292,Z507,Z507⟩,⟨(R u7 Z1129 7),Z3947,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1749,Z2434⟩,⟨⟨(R u70 Z674 70),Z3434,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1328,Z4043,Z1328,Z1328⟩,(R Z1901 u69 69),Z2639⟩,⟨⟨Z847,Z3613,Z847,Z847⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4114 u45 45),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2060,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z3660,Z907,Z907⟩,⟨Z1520,Z4142,Z1520,Z1520⟩,(R Z2143 u58 58)⟩,⟨⟨Z368,(R u122 (R u121 Z2975 121) 122),Z368,Z368⟩,⟨Z1035,Z3835,Z1035,Z1035⟩,Z1621,Z2342⟩,⟨⟨Z567,Z3314,Z567,Z567⟩,⟨Z1181,(R Z3974 u60 60),Z1181,Z1181⟩,Z1794,Z2471⟩,⟨⟨(R u71 Z723 71),Z3489,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1381,Z4064,Z1381,Z1381⟩,(R u70 Z1950 70),Z2679⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2847,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z939,Z3713,Z939,Z939⟩,⟨Z1540,Z4164,Z1540,Z1540⟩,Z2203⟩,⟨⟨Z431,(R u122 Z3195 122),Z431,Z431⟩,⟨(R u6 Z1067 6),Z3886,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1647 1),Z2381⟩,⟨⟨Z609,Z3337,Z609,Z609⟩,⟨Z1212,(R Z4009 u60 60),Z1212,Z1212⟩,Z1833,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z763,Z3531,Z763,Z763⟩,⟨Z1411,Z4082,Z1411,Z1411⟩,(R u71 Z1994 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨Z188,(R Z2880 u64 64),Z188,Z188⟩,⟨Z977,Z3762,Z977,Z977⟩,Z1567,Z2238⟩,⟨⟨Z481,(R (R Z3236 u59 59) u64 64),Z481,Z481⟩,⟨(R u70 Z1102 70),Z3928,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u50 Z1707 50),Z2415⟩,⟨⟨(R u6 Z647 6),Z3386,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1275,(R Z4029 u60 60),Z1275,Z1275⟩,(R (R Z1876 u5 5) u45 45),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u1 Z798 1),Z3579,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1442,(R Z4100 u62 62),Z1442,Z1442⟩,Z2033,Z2756⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2901,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z3803,Z1000,Z1000⟩,Z1587,Z2270⟩,⟨⟨Z516,Z3296,Z516,Z516⟩,⟨(R u71 Z1144 71),Z3951,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1757,Z2439⟩,⟨⟨Z682,Z3441,Z682,Z682⟩,⟨(R Z1346 u59 59),Z4047,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1915 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u50 Z858 50),Z3619,(R u50 Z858 50),(R u50 Z858 50)⟩,⟨Z1483,Z4119,Z1483,Z1483⟩,(R u57 Z2072 57),(R Z2802 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2834,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z3668,Z916,Z916⟩,⟨Z1526,Z4146,Z1526,Z1526⟩,Z2170⟩,⟨⟨(R u1 Z379 1),(R u122 (R u121 Z2982 121) 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z3841,Z1043,Z1043⟩,Z1627,Z2358⟩,⟨⟨Z574,Z3318,Z574,Z574⟩,⟨Z1189,Z3978,Z1189,Z1189⟩,Z1799,Z2477⟩,⟨⟨(R u71 Z730 71),Z3501,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1389,(R Z4068 u45 45),Z1389,Z1389⟩,(R u7 Z1962 7),Z2683⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z949,Z3719,Z949,Z949⟩,Z1547,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z440,Z3199,Z440,Z440⟩,⟨(R u6 Z1074 6),Z3909,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1656 1),Z2389⟩,⟨⟨Z616,Z3352,Z616,Z616⟩,⟨(R u57 Z1220 57),Z4013,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1841,(R u57 Z2505 57)⟩,⟨⟨Z772,Z3550,Z772,Z772⟩,⟨Z1417,(R Z4087 u60 60),Z1417,Z1417⟩,(R u71 Z2002 71),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z2885 u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z982,Z3778,Z982,Z982⟩,Z1572,Z2256⟩,⟨⟨Z493,Z3247,Z493,Z493⟩,⟨(R u7 Z1113 7),(R Z3933 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1721,Z2420⟩,⟨⟨(R u6 Z653 6),Z3410,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1286,Z4033,Z1286,Z1286⟩,Z1883,(R Z2616 u59 59)⟩,⟨⟨(R u1 Z809 1),Z3591,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1453 u61 61),Z4105,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2042,(R u50 Z2765 50)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2905,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3809,Z1004,Z1004⟩,Z1608,Z2304⟩,⟨⟨Z525,Z3300,Z525,Z525⟩,⟨(R u71 Z1152 71),Z3956,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1769,(R Z2456 u64 64)⟩,⟨⟨(R u7 Z694 7),Z3452,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1356,Z4051,Z1356,Z1356⟩,(R u6 Z1923 6),(R u50 Z2648 50)⟩,⟨⟨Z872,Z3625,Z872,Z872⟩,⟨Z1492,(R Z4123 u45 45),Z1492,Z1492⟩,(R Z2086 u45 45),Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2838,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z3690,Z925,Z925⟩,⟨Z1532,(R Z4156 u62 62),Z1532,Z1532⟩,Z2188⟩,⟨⟨(R u65 Z396 65),(R u122 Z3091 122),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z3868,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1634,Z2362⟩,⟨⟨Z578,Z3323,Z578,Z578⟩,⟨Z1194,Z3986,Z1194,Z1194⟩,Z1823,Z2483⟩,⟨⟨Z746,Z3510,Z746,Z746⟩,⟨Z1403,Z4073,Z1403,Z1403⟩,(R u7 Z1971 7),Z2693⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z957,Z3743,Z957,Z957⟩,Z1553,Z2224⟩,⟨⟨Z459,(R u122 Z3203 122),Z459,Z459⟩,⟨(R u70 Z1086 70),Z3914,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1679 65),Z2401⟩,⟨⟨Z625,Z3373,Z625,Z625⟩,⟨(R u57 Z1229 57),Z4018,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1847,(R u50 Z2553 50)⟩,⟨⟨Z781,Z3568,Z781,Z781⟩,⟨Z1421,Z4091,Z1421,Z1421⟩,Z2011,Z2742⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2889,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z987,Z3784,Z987,Z987⟩,Z1578,Z2260⟩,⟨⟨Z501,(R (R Z3260 u123 123) u125 125),Z501,Z501⟩,⟨(R u7 Z1122 7),Z3937,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1743 u114 114),Z2425⟩,⟨⟨(R u70 Z667 70),Z3425,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1294 u58 58),Z4037,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1890,(R Z2620 u59 59)⟩,⟨⟨(R u65 Z824 65),Z3596,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1468,(R Z4110 u60 60),Z1468,Z1468⟩,Z2049,Z2782⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z2909,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1017,Z3824,Z1017,Z1017⟩,(R Z1612 u64 64),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z551,Z3305,Z551,Z551⟩,⟨Z1158,Z3963,Z1158,Z1158⟩,Z1775,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z701 7),Z3470,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4055,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1935 70),Z2654⟩,⟨⟨(R Z895 u114 114),Z3644,(R Z895 u114 114),(R Z895 u114 114)⟩,⟨Z1509,(R Z4129 u60 60),Z1509,Z1509⟩,Z2124,Z2812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2819,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z902,Z3654,Z902,Z902⟩,⟨Z1514,(R (R Z4137 u45 45) u60 60),Z1514,Z1514⟩,(R Z2140 u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1028 u5 5),Z3830,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1618,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z561,Z3310,Z561,Z561⟩,⟨Z1174,Z3971,Z1174,Z1174⟩,Z1784,Z2466⟩,⟨⟨(R u71 Z717 71),Z3483,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1377,(R Z4061 u62 62),Z1377,Z1377⟩,(R u70 Z1946 70),Z2666⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2844,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z933,Z3708,Z933,Z933⟩,⟨Z1537,Z4161,Z1537,Z1537⟩,(R Z2195 u59 59)⟩,⟨⟨Z424,Z3096,Z424,Z424⟩,⟨(R u6 Z1060 6),Z3883,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1639,Z2369⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3331,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1204,Z4000,Z1204,Z1204⟩,Z1830,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z758,Z3521,Z758,Z758⟩,⟨Z1408,Z4078,Z1408,Z1408⟩,(R u71 Z1988 71),(R Z2699 u114 114)⟩⟩,⟨⟨⟨Z163,Z2869,Z163,Z163⟩,⟨Z973,Z3759,Z973,Z973⟩,Z1564,Z2232⟩,⟨⟨Z477,(R (R (R Z3232 u59 59) u61 61) u64 64),Z477,Z477⟩,⟨(R u70 Z1097 70),(R Z3922 u45 45),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u50 Z1699 50),Z2412⟩,⟨⟨(R u6 Z638 6),Z3382,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1269,Z4026,Z1269,Z1269⟩,Z1852,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z790,Z3575,Z790,Z790⟩,⟨Z1428,Z4097,Z1428,Z1428⟩,Z2023,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2894,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z996,Z3792,Z996,Z996⟩,Z1584,Z2267⟩,⟨⟨Z510,Z3293,Z510,Z510⟩,⟨(R u7 Z1130 7),Z3948,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1751,Z2435⟩,⟨⟨(R u70 Z676 70),Z3436,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1330,Z4044,Z1330,Z1330⟩,Z1905,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u50 Z849 50),Z3614,(R u50 Z849 50),(R u50 Z849 50)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4115,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2061,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,Z3661,Z909,Z909⟩,⟨Z1522,Z4143,Z1522,Z1522⟩,(R u122 Z2157 122)⟩,⟨⟨(R u1 Z370 1),(R u122 (R u121 Z2976 121) 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z3837,Z1037,Z1037⟩,Z1622,(R (R Z2353 u45 45) u62 62)⟩,⟨⟨Z569,Z3315,Z569,Z569⟩,⟨Z1184,(R Z3975 u62 62),Z1184,Z1184⟩,Z1795,Z2474⟩,⟨⟨(R u71 Z726 71),Z3491,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1383,Z4065,Z1383,Z1383⟩,(R u70 Z1951 70),Z2680⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2849,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z942,Z3715,Z942,Z942⟩,⟨Z1541,(R (R Z4165 u60 60) u62 62),Z1541,Z1541⟩,Z2214⟩,⟨⟨Z433,(R u122 Z3196 122),Z433,Z433⟩,⟨(R u6 Z1069 6),Z3904,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨Z610,Z3339,Z610,Z610⟩,⟨Z1213,(R Z4010 u60 60),Z1213,Z1213⟩,Z1834,(R u57 Z2499 57)⟩,⟨⟨Z766,Z3545,Z766,Z766⟩,⟨Z1414,Z4084,Z1414,Z1414⟩,(R u71 Z1997 71),(R Z2722 u61 61)⟩⟩,⟨⟨⟨Z189,(R Z2881 u64 64),Z189,Z189⟩,⟨Z978,Z3763,Z978,Z978⟩,Z1569,Z2241⟩,⟨⟨Z484,(R (R Z3237 u59 59) u61 61),Z484,Z484⟩,⟨(R u70 Z1103 70),Z3930,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u50 Z1710 50),Z2416⟩,⟨⟨(R u6 Z648 6),Z3388,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1277,(R Z4030 u62 62),Z1277,Z1277⟩,(R (R Z1878 u5 5) u45 45),Z2594⟩,⟨⟨(R u1 Z804 1),Z3582,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1449,Z4101,Z1449,Z1449⟩,Z2034,Z2757⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2902,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z3805,Z1001,Z1001⟩,Z1589,Z2271⟩,⟨⟨Z519,Z3297,Z519,Z519⟩,⟨(R u71 Z1146 71),Z3952,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,Z2442⟩,⟨⟨Z686,Z3443,Z686,Z686⟩,⟨(R Z1348 u59 59),Z4048,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1918 6),(R Z2645 u123 123)⟩,⟨⟨(R u50 Z860 50),Z3620,(R u50 Z860 50),(R u50 Z860 50)⟩,⟨Z1484,(R Z4120 u60 60),Z1484,Z1484⟩,(R u57 Z2074 57),(R Z2804 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2835,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,Z3670,Z919,Z919⟩,⟨Z1528,Z4153,Z1528,Z1528⟩,Z2175⟩,⟨⟨(R u1 Z382 1),(R u122 (R Z2998 u114 114) 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1045,Z3854,Z1045,Z1045⟩,Z1628,Z2359⟩,⟨⟨Z575,Z3319,Z575,Z575⟩,⟨Z1190,Z3980,Z1190,Z1190⟩,Z1812,Z2479⟩,⟨⟨(R u71 Z732 71),Z3505,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1392,Z4069,Z1392,Z1392⟩,(R u7 Z1965 7),Z2690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2855,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,Z3721,Z950,Z950⟩,Z1549,(R Z2221 u123 123)⟩,⟨⟨Z442,Z3200,Z442,Z442⟩,⟨(R u6 Z1076 6),Z3910,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1661,Z2390⟩,⟨⟨Z618,Z3353,Z618,Z618⟩,⟨(R u57 Z1223 57),Z4015,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1842,(R u50 Z2544 50)⟩,⟨⟨Z775,Z3563,Z775,Z775⟩,⟨Z1418,(R Z4088 u62 62),Z1418,Z1418⟩,(R u71 Z2003 71),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2886,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z983,Z3780,Z983,Z983⟩,Z1573,Z2257⟩,⟨⟨Z495,Z3257,Z495,Z495⟩,⟨(R u7 Z1116 7),(R Z3934 u60 60),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,Z2421⟩,⟨⟨Z656,Z3412,Z656,Z656⟩,⟨(R Z1291 u58 58),Z4034,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1884,Z2617⟩,⟨⟨(R u1 Z811 1),Z3593,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1454 u61 61),Z4107,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2043,(R u50 Z2766 50)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2906,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1008,Z3810,Z1008,Z1008⟩,(R Z1609 u64 64),Z2306⟩,⟨⟨Z526,Z3301,Z526,Z526⟩,⟨(R u71 Z1153 71),Z3957,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1772,Z2457⟩,⟨⟨(R u7 Z695 7),Z3454,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1365,Z4052,Z1365,Z1365⟩,(R u6 Z1924 6),(R u50 Z2650 50)⟩,⟨⟨Z882,Z3629,Z882,Z882⟩,⟨Z1493,Z4124,Z1493,Z1493⟩,Z2117,Z2808⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2839,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,Z3691,Z926,Z926⟩,⟨Z1533,Z4157,Z1533,Z1533⟩,(R Z2191 u59 59)⟩,⟨⟨(R u65 Z399 65),(R u122 Z3092 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z3875,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1635,Z2363⟩,⟨⟨Z579,Z3324,Z579,Z579⟩,⟨Z1196,Z3987,Z1196,Z1196⟩,Z1824,Z2484⟩,⟨⟨Z749,Z3512,Z749,Z749⟩,⟨Z1404,(R Z4074 u60 60),Z1404,Z1404⟩,(R u7 Z1973 7),(R Z2694 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z963,Z3746,Z963,Z963⟩,Z1555,Z2225⟩,⟨⟨Z460,Z3204,Z460,Z460⟩,⟨(R u70 Z1089 70),Z3916,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1687 u105 105) u113 113),(R Z2404 u45 45)⟩,⟨⟨(R Z627 u69 69),Z3375,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1231 57),Z4020,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1848,(R u50 Z2554 50)⟩,⟨⟨Z784,Z3569,Z784,Z784⟩,⟨Z1422,Z4092,Z1422,Z1422⟩,Z2016,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2890,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z988,Z3786,Z988,Z988⟩,Z1579,Z2261⟩,⟨⟨Z503,(R Z3262 u123 123),Z503,Z503⟩,⟨(R u7 Z1124 7),Z3938,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1744 u114 114),Z2427⟩,⟨⟨(R u70 Z668 70),Z3427,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1295 u58 58),Z4038,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1892,Z2626⟩,⟨⟨(R u65 Z830 65),Z3598,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4111 u62 62),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2051,Z2783⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z2910,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,Z3826,Z1019,Z1019⟩,(R Z1613 u64 64),(R Z2324 u105 105)⟩,⟨⟨Z553,Z3306,Z553,Z553⟩,⟨Z1163,Z3964,Z1163,Z1163⟩,Z1777,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z703 7),Z3471,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1373 u123 123),Z4057,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1938 70),Z2657⟩,⟨⟨(R Z896 u114 114),Z3645,(R Z896 u114 114),(R Z896 u114 114)⟩,⟨Z1510,(R Z4130 u62 62),Z1510,Z1510⟩,Z2126,Z2813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2820,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z903,Z3656,Z903,Z903⟩,⟨Z1516,(R (R Z4138 u45 45) u62 62),Z1516,Z1516⟩,(R Z2141 u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1032,Z3831,Z1032,Z1032⟩,Z1619,Z2329⟩,⟨⟨Z562,Z3311,Z562,Z562⟩,⟨Z1176,Z3972,Z1176,Z1176⟩,Z1786,Z2469⟩,⟨⟨(R u71 Z720 71),Z3486,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1378,Z4062,Z1378,Z1378⟩,(R u70 Z1947 70),(R Z2672 u60 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2845,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z935,Z3710,Z935,Z935⟩,⟨Z1538,(R Z4162 u60 60),Z1538,Z1538⟩,(R Z2196 u59 59)⟩,⟨⟨Z425,Z3097,Z425,Z425⟩,⟨(R u6 Z1063 6),Z3884,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1640,Z2371⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3333,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨Z1207,Z4003,Z1207,Z1207⟩,Z1831,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z760,Z3522,Z760,Z760⟩,⟨Z1409,Z4079,Z1409,Z1409⟩,(R u71 Z1991 71),Z2700⟩⟩,⟨⟨⟨Z164,Z2875,Z164,Z164⟩,⟨Z974,Z3760,Z974,Z974⟩,Z1565,Z2234⟩,⟨⟨Z478,(R (R (R Z3233 u59 59) u61 61) u64 64),Z478,Z478⟩,⟨(R u70 Z1099 70),Z3924,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u50 Z1701 50),Z2413⟩,⟨⟨(R u6 Z641 6),Z3384,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1271,Z4027,Z1271,Z1271⟩,Z1864,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z792,Z3577,Z792,Z792⟩,⟨Z1430,Z4098,Z1430,Z1430⟩,Z2025,Z2753⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2896,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z3800,Z998,Z998⟩,Z1585,Z2268⟩,⟨⟨Z512,Z3294,Z512,Z512⟩,⟨(R u71 Z1139 71),Z3949,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1752,Z2436⟩,⟨⟨(R u70 Z677 70),Z3437,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1344 u59 59),(R Z4045 u60 60),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1912 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u50 Z854 50),Z3615,(R u50 Z854 50),(R u50 Z854 50)⟩,⟨Z1481,Z4117,Z1481,Z1481⟩,Z2062,(R Z2800 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z3663,Z911,Z911⟩,⟨Z1523,(R Z4144 u60 60),Z1523,Z1523⟩,(R u122 Z2160 122)⟩,⟨⟨(R u1 Z373 1),(R u122 (R u121 Z2978 121) 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1039,Z3839,Z1039,Z1039⟩,Z1623,Z2356⟩,⟨⟨Z570,Z3316,Z570,Z570⟩,⟨Z1186,(R Z3976 u62 62),Z1186,Z1186⟩,Z1797,Z2475⟩,⟨⟨(R u71 Z727 71),Z3498,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1386,Z4066,Z1386,Z1386⟩,Z1952,Z2681⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2850,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,Z3716,Z945,Z945⟩,⟨Z1543,(R Z4166 u60 60),Z1543,Z1543⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z434,(R u122 Z3197 122),Z434,Z434⟩,⟨(R u6 Z1071 6),Z3906,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1653 1),Z2387⟩,⟨⟨Z612,Z3341,Z612,Z612⟩,⟨Z1214,(R Z4011 u62 62),Z1214,Z1214⟩,Z1837,(R u57 Z2502 57)⟩,⟨⟨Z769,Z3546,Z769,Z769⟩,⟨Z1415,Z4085,Z1415,Z1415⟩,(R u71 Z1999 71),Z2723⟩⟩,⟨⟨⟨Z190,(R Z2883 u64 64),Z190,Z190⟩,⟨Z979,Z3775,Z979,Z979⟩,Z1570,Z2254⟩,⟨⟨Z487,Z3245,Z487,Z487⟩,⟨Z1105,Z3931,Z1105,Z1105⟩,Z1715,Z2418⟩,⟨⟨(R u6 Z650 6),Z3390,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1281,Z4031,Z1281,Z1281⟩,Z1880,Z2600⟩,⟨⟨(R u1 Z806 1),Z3586,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1450 u61 61),Z4102,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2038,(R u50 Z2759 50)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2903,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z3806,Z1002,Z1002⟩,Z1592,Z2273⟩,⟨⟨Z521,Z3298,Z521,Z521⟩,⟨(R u71 Z1148 71),Z3954,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,Z2444⟩,⟨⟨(R u7 Z688 7),Z3445,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1353,Z4049,Z1353,Z1353⟩,(R u6 Z1920 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u50 Z863 50),Z3621,(R u50 Z863 50),(R u50 Z863 50)⟩,⟨Z1486,(R Z4121 u62 62),Z1486,Z1486⟩,(R u57 Z2078 57),(R Z2805 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2836,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z3677,Z921,Z921⟩,⟨Z1529,Z4154,Z1529,Z1529⟩,Z2177⟩,⟨⟨(R u1 Z386 1),(R u122 Z3089 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1048,Z3861,Z1048,Z1048⟩,Z1629,Z2360⟩,⟨⟨Z576,Z3320,Z576,Z576⟩,⟨Z1191,Z3983,Z1191,Z1191⟩,Z1818,Z2480⟩,⟨⟨Z735,Z3508,Z735,Z735⟩,⟨(R Z1400 u60 60),Z4071,(R Z1400 u60 60),(R Z1400 u60 60)⟩,(R u7 Z1967 7),Z2691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2856,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z3722,Z951,Z951⟩,Z1550,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z443,(R u122 Z3201 122),Z443,Z443⟩,⟨(R u6 Z1077 6),Z3911,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),Z2392⟩,⟨⟨Z619,Z3357,Z619,Z619⟩,⟨(R u57 Z1225 57),Z4016,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1844,(R u50 Z2547 50)⟩,⟨⟨Z777,Z3564,Z777,Z777⟩,⟨Z1419,Z4089,Z1419,Z1419⟩,(R u71 Z2004 71),Z2729⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2887,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z984,Z3782,Z984,Z984⟩,Z1575,Z2258⟩,⟨⟨Z496,(R (R Z3258 u123 123) u125 125),Z496,Z496⟩,⟨(R u7 Z1118 7),(R Z3935 u62 62),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1730,Z2422⟩,⟨⟨(R u70 Z661 70),Z3417,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1292 u58 58),Z4035,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1886,(R Z2618 u59 59)⟩,⟨⟨Z814,Z3594,Z814,Z814⟩,⟨Z1457,Z4108,Z1457,Z1457⟩,Z2045,(R Z2777 u62 62)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2907,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1009,Z3817,Z1009,Z1009⟩,(R Z1610 u64 64),Z2311⟩,⟨⟨Z527,Z3303,Z527,Z527⟩,⟨(R u71 Z1155 71),Z3958,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,(R Z2458 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3458,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4053,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1925 6),(R u50 Z2651 50)⟩,⟨⟨Z892,Z3632,Z892,Z892⟩,⟨(R Z1505 u62 62),Z4127,(R Z1505 u62 62),(R Z1505 u62 62)⟩,Z2119,Z2810⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2840,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,Z3696,Z928,Z928⟩,⟨Z1534,Z4158,Z1534,Z1534⟩,Z2192⟩,⟨⟨(R u65 Z405 65),(R u122 Z3093 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1055 u69 69),Z3880,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1636,Z2365⟩,⟨⟨Z580,Z3325,Z580,Z580⟩,⟨Z1198,Z3991,Z1198,Z1198⟩,Z1825,Z2485⟩,⟨⟨Z751,Z3515,Z751,Z751⟩,⟨Z1405,(R Z4075 u62 62),Z1405,Z1405⟩,(R u7 Z1976 7),(R Z2695 u114 114)⟩⟩,⟨⟨⟨Z141,Z2860,Z141,Z141⟩,⟨Z965,Z3754,Z965,Z965⟩,Z1561,Z2227⟩,⟨⟨Z472,(R Z3208 u125 125),Z472,Z472⟩,⟨(R u70 Z1091 70),Z3917,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2409⟩,⟨⟨(R Z628 u69 69),Z3376,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1232 57),Z4021,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1849,(R u50 Z2557 50)⟩,⟨⟨Z786,Z3570,Z786,Z786⟩,⟨Z1423,(R Z4093 u45 45),Z1423,Z1423⟩,Z2017,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2891,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z3787,Z992,Z992⟩,Z1581,Z2262⟩,⟨⟨Z504,(R (R Z3263 u123 123) u125 125),Z504,Z504⟩,⟨(R u7 Z1126 7),Z3944,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1745 u114 114),Z2430⟩,⟨⟨(R u70 Z670 70),Z3432,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1316 u89 89),Z4040,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1895,Z2627⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3602,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4112,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2054,Z2787⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z2911,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z3827,Z1022,Z1022⟩,Z1614,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z554,Z3307,Z554,Z554⟩,⟨Z1168,Z3967,Z1168,Z1168⟩,Z1778,Z2463⟩,⟨⟨(R u7 Z704 7),Z3472,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4058,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1940 70),(R u50 Z2659 50)⟩,⟨⟨(R Z897 u114 114),Z3651,(R Z897 u114 114),(R Z897 u114 114)⟩,⟨Z1511,Z4131,Z1511,Z1511⟩,Z2132,Z2814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2821,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z3658,Z905,Z905⟩,⟨Z1517,Z4141,Z1517,Z1517⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u122 (R u121 Z2973 121) 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1034,Z3833,Z1034,Z1034⟩,Z1620,Z2340⟩,⟨⟨Z563,Z3313,Z563,Z563⟩,⟨Z1178,(R Z3973 u60 60),Z1178,Z1178⟩,Z1789,Z2470⟩,⟨⟨(R u71 Z721 71),Z3488,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1380,Z4063,Z1380,Z1380⟩,(R u70 Z1949 70),Z2678⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2846,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z3712,Z937,Z937⟩,⟨Z1539,(R Z4163 u62 62),Z1539,Z1539⟩,Z2201⟩,⟨⟨Z428,(R Z3103 u123 123),Z428,Z428⟩,⟨(R u6 Z1065 6),Z3885,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1644 1),Z2380⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3335,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨Z1210,Z4007,Z1210,Z1210⟩,Z1832,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z761,Z3524,Z761,Z761⟩,⟨Z1410,Z4080,Z1410,Z1410⟩,(R u71 Z1993 71),Z2704⟩⟩,⟨⟨⟨Z187,Z2878,Z187,Z187⟩,⟨Z975,Z3761,Z975,Z975⟩,Z1566,Z2236⟩,⟨⟨Z480,(R (R (R Z3234 u59 59) u61 61) u64 64),Z480,Z480⟩,⟨(R u70 Z1100 70),Z3927,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1704,Z2414⟩,⟨⟨(R u6 Z644 6),Z3385,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1272,Z4028,Z1272,Z1272⟩,(R (R Z1874 u5 5) u45 45),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u1 Z795 1),Z3578,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1439,(R Z4099 u60 60),Z1439,Z1439⟩,Z2028,(R u50 Z2754 50)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2898,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z3801,Z999,Z999⟩,Z1586,Z2269⟩,⟨⟨Z513,Z3295,Z513,Z513⟩,⟨(R u71 Z1142 71),Z3950,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1754,Z2437⟩,⟨⟨(R u70 Z679 70),Z3439,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1345 u59 59),(R Z4046 u62 62),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1914 6),(R Z2643 u113 113)⟩,⟨⟨Z856,Z3616,Z856,Z856⟩,⟨Z1482,Z4118,Z1482,Z1482⟩,(R u57 Z2067 57),(R Z2801 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z3665,Z913,Z913⟩,⟨Z1525,(R Z4145 u62 62),Z1525,Z1525⟩,(R u122 Z2163 122)⟩,⟨⟨(R u1 Z377 1),(R u122 (R u121 Z2979 121) 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z3840,Z1041,Z1041⟩,Z1625,Z2357⟩,⟨⟨Z572,Z3317,Z572,Z572⟩,⟨Z1187,Z3977,Z1187,Z1187⟩,Z1798,Z2476⟩,⟨⟨(R u71 Z729 71),Z3500,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1387,Z4067,Z1387,Z1387⟩,Z1958,Z2682⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2853,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z3718,Z947,Z947⟩,⟨Z1544,(R Z4167 u62 62),Z1544,Z1544⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z437,Z3198,Z437,Z437⟩,⟨(R u6 Z1073 6),Z3908,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1655 1),Z2388⟩,⟨⟨Z613,Z3351,Z613,Z613⟩,⟨Z1215,(R Z4012 u62 62),Z1215,Z1215⟩,Z1839,(R u57 Z2503 57)⟩,⟨⟨Z771,Z3547,Z771,Z771⟩,⟨Z1416,Z4086,Z1416,Z1416⟩,(R u71 Z2000 71),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2884 u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z981,Z3776,Z981,Z981⟩,Z1571,Z2255⟩,⟨⟨Z490,Z3246,Z490,Z490⟩,⟨Z1110,Z3932,Z1110,Z1110⟩,Z1720,Z2419⟩,⟨⟨(R u6 Z651 6),Z3403,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1283,Z4032,Z1283,Z1283⟩,Z1881,(R Z2615 u59 59)⟩,⟨⟨(R u1 Z808 1),Z3589,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R Z1451 u61 61),Z4103,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2039,(R u50 Z2760 50)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2904,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z3808,Z1003,Z1003⟩,Z1595,Z2275⟩,⟨⟨Z522,Z3299,Z522,Z522⟩,⟨(R u71 Z1150 71),Z3955,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1768,Z2450⟩,⟨⟨(R u7 Z691 7),Z3446,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1354,Z4050,Z1354,Z1354⟩,(R u6 Z1921 6),Z2647⟩,⟨⟨Z866,Z3623,Z866,Z866⟩,⟨Z1487,Z4122,Z1487,Z1487⟩,(R u57 Z2080 57),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z3689,Z924,Z924⟩,⟨Z1530,(R Z4155 u60 60),Z1530,Z1530⟩,Z2181⟩,⟨⟨Z391,(R u122 Z3090 122),Z391,Z391⟩,⟨(R Z1051 u69 69),Z3866,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1633,Z2361⟩,⟨⟨Z577,Z3321,Z577,Z577⟩,⟨Z1193,Z3984,Z1193,Z1193⟩,Z1820,Z2482⟩,⟨⟨Z739,Z3509,Z739,Z739⟩,⟨Z1402,Z4072,Z1402,Z1402⟩,(R u7 Z1968 7),Z2692⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2857,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z3724,Z952,Z952⟩,Z1552,Z2223⟩,⟨⟨Z448,(R u122 Z3202 122),Z448,Z448⟩,⟨Z1079,Z3912,Z1079,Z1079⟩,(R u65 Z1673 65),Z2399⟩,⟨⟨Z622,Z3372,Z622,Z622⟩,⟨(R u57 Z1226 57),Z4017,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1846,(R u50 Z2548 50)⟩,⟨⟨Z778,Z3566,Z778,Z778⟩,⟨Z1420,Z4090,Z1420,Z1420⟩,Z2005,Z2736⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2888,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z3783,Z986,Z986⟩,Z1576,Z2259⟩,⟨⟨Z500,(R (R Z3259 u123 123) u125 125),Z500,Z500⟩,⟨(R u7 Z1120 7),(R Z3936 u62 62),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1742 u114 114),Z2424⟩,⟨⟨(R u70 Z664 70),Z3424,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1293 u58 58),Z4036,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1889,(R Z2619 u59 59)⟩,⟨⟨(R u65 Z821 65),Z3595,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1462,Z4109,Z1462,Z1462⟩,Z2048,Z2781⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z2908,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1013,Z3823,Z1013,Z1013⟩,(R Z1611 u64 64),Z2317⟩,⟨⟨Z550,Z3304,Z550,Z550⟩,⟨(R u71 Z1156 71),Z3960,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z700 7),Z3469,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4054 u45 45),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1926,Z2653⟩,⟨⟨(R Z894 u114 114),Z3642,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1508,Z4128,Z1508,Z1508⟩,Z2121,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2841,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z929,Z3706,Z929,Z929⟩,⟨Z1535,(R Z4159 u60 60),Z1535,Z1535⟩,(R Z2193 u59 59)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u122 Z3094 122),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1056 u69 69),Z3881,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1637,Z2366⟩,⟨⟨Z583,Z3327,Z583,Z583⟩,⟨Z1200,(R Z3998 u45 45),Z1200,Z1200⟩,Z1828,Z2486⟩,⟨⟨Z752,Z3517,Z752,Z752⟩,⟨Z1406,Z4076,Z1406,Z1406⟩,(R u7 Z1977 7),(R Z2696 u114 114)⟩⟩,⟨⟨⟨Z161,Z2863,Z161,Z161⟩,⟨Z966,Z3756,Z966,Z966⟩,Z1562,Z2228⟩,⟨⟨Z473,Z3211,Z473,Z473⟩,⟨(R u70 Z1093 70),Z3918,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1695,Z2410⟩,⟨⟨Z633,Z3378,Z633,Z633⟩,⟨(R u57 Z1234 57),Z4022,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1850,(R u50 Z2560 50)⟩,⟨⟨Z787,Z3572,Z787,Z787⟩,⟨Z1424,Z4094,Z1424,Z1424⟩,Z2019,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2892,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z3789,Z994,Z994⟩,Z1582,Z2264⟩,⟨⟨Z506,Z3291,Z506,Z506⟩,⟨(R u7 Z1127 7),Z3946,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,Z2433⟩,⟨⟨(R u70 Z673 70),Z3433,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1322,Z4042,Z1322,Z1322⟩,(R Z1900 u69 69),Z2630⟩,⟨⟨Z845,Z3611,Z845,Z845⟩,⟨(R Z1478 u125 125),Z4113,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2059,Z2788⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z3828,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1615,(R Z2326 u125 125)⟩,⟨⟨Z559,Z3308,Z559,Z559⟩,⟨Z1170,Z3968,Z1170,Z1170⟩,Z1780,Z2464⟩,⟨⟨(R u7 Z706 7),Z3477,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1375,Z4059,Z1375,Z1375⟩,(R u70 Z1941 70),(R u50 Z2660 50)⟩,⟨⟨Z898,Z3652,Z898,Z898⟩,⟨Z1512,(R Z4135 u45 45),Z1512,Z1512⟩,Z2135,Z2815⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
