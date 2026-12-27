import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16175177961) (lf 286739) (lf 286739)) (node (lf 97318121824393) (lf 3219847) (lf 97318121824393) (lf 97318121824393)) (lf 140200551866543) (lf 999919527894007962)) (node (node (lf 99516339658901) (lf 3195139) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 14362484822) (lf 16040452267) (lf 16040452267)) (lf 12027664488512367419398) (lf 9371954918371161194702)) (node (node (lf 50029725442067) (lf 3326247) (lf 50029725442067) (lf 50029725442067)) (node (lf 101717107859607) (lf 12080611380) (lf 101717107859607) (lf 101717107859607)) (lf 15906480331) (lf 1071984270166999238)) (node (node (lf 106113677893785) (lf 3473749) (lf 106113677893785) (lf 106113677893785)) (node (lf 105015911211163) (lf 125358687682646) (lf 105015911211163) (lf 105015911211163)) (lf 121510599237829) (lf 132507057873125))) (node (node (node (lf 92369178460297) (lf 16712016089) (lf 92369178460297) (lf 92369178460297)) (node (lf 1400875) (lf 12080021509) (lf 1400875) (lf 1400875)) (lf 11806208975238779502624) (lf 105180088500219139439820828)) (node (node (lf 47832446984211) (lf 3178765) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751783085) (lf 17046683665) (lf 106114751783085) (lf 106114751783085)) (lf 44535120437257) (lf 15101321437)) (node (node (lf 6241394717) (lf 3424565) (lf 6241394717) (lf 6241394717)) (node (lf 66524279136297) (lf 105565599039546) (lf 66524279136297) (lf 66524279136297)) (lf 100949364644900102929465414) (lf 132506789388489)) (node (node (lf 29140078370853) (lf 3318163) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221977629) (lf 126458870415456) (lf 35738221977629) (lf 35738221977629)) (lf 119311441748119) (lf 69826572574823))) (node (node (node (lf 1302673) (lf 8389501021) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 1187847) (lf 3288703013) (lf 3288703013)) (lf 1728709) (lf 53332690034767)) (node (node (lf 18143619768329) (lf 3195157) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538930286629) (lf 136349643374616) (lf 33538930286629) (lf 33538930286629)) (lf 128107668971721) (lf 59930162274341)) (node (node (lf 2214846487) (lf 3309887) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719529) (lf 119859653066816) (lf 106115288719529) (lf 106115288719529)) (lf 53331750395977) (lf 7449976939)) (node (node (lf 30239321546787) (lf 3408231) (lf 30239321546787) (lf 30239321546787)) (node (lf 864795044787683500) (lf 139653412798566) (lf 864795044787683500) (lf 864795044787683500)) (lf 119311441666201) (lf 132507192090831))) (node (node (node (lf 1543675923) (lf 17114800321) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 10200743953) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13758963909) (lf 123710025195735)) (node (node (lf 119307280507017) (lf 3178785) (lf 119307280507017) (lf 119307280507017)) (node (lf 103915996881045) (lf 136350717116456) (lf 103915996881045) (lf 103915996881045)) (lf 14698537163) (lf 1062975421309026468)) (node (node (lf 14966841503) (lf 3342663) (lf 14966841503) (lf 14966841503)) (node (lf 7084382990303170461848) (lf 131954818023496) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8855446076609906966672) (lf 62129722712141)) (node (node (lf 126455515512999) (lf 3408241) (lf 126455515512999) (lf 126455515512999)) (lf 69823216705591) (lf 9150593986187708924056) (lf 9372026984762097385646)))) (node (node (node (node (lf 303109) (lf 16175145137) (lf 303109) (lf 303109)) (node (lf 97318121808009) (lf 3441021) (lf 97318121808009) (lf 97318121808009)) (lf 7084410014100092207262) (lf 68725987057755)) (node (node (lf 98966516727957) (lf 3326211) (lf 98966516727957) (lf 98966516727957)) (node (lf 8781505959783715651750) (lf 15033573472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15503794375) (lf 9371954918370892693662)) (node (node (lf 10404369013426501156891) (lf 3457321) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 828762948696850582) (lf 109963377180726) (lf 828762948696850582) (lf 828762948696850582)) (lf 14832738501) (lf 1071983720075411622)) (node (node (lf 8265006124671624773776) (lf 3408215) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 855787295844221082) (lf 136353804124246) (lf 855787295844221082) (lf 855787295844221082)) (lf 990910679573217476) (lf 130307900350637))) (node (node (node (lf 368669) (lf 136904768684216) (lf 368669) (lf 368669)) (node (lf 10994736881380318609451) (lf 13422362629) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12953575609) (lf 123709890977949)) (node (node (lf 100615985504407) (lf 3293453) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751766697) (lf 100065759117336) (lf 106114751766697) (lf 106114751766697)) (lf 1477224663142137864) (lf 15101305049)) (node (node (lf 10805813403) (lf 3359031) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023605) (lf 119859250413626) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 128108474212521)) (node (node (lf 88253503491431971867082756) (lf 3440993) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810925) (lf 15033401440) (lf 68723570810925) (lf 68723570810925)) (lf 999917878962176150) (lf 69826572574767))) (node (node (node (lf 1695903) (lf 1711436585126035516) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 12482723847) (lf 7315234853) (lf 7315234853)) (lf 1859783) (lf 69825498701911)) (node (node (lf 10330428900450345598996) (lf 3211543) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1387141674337476628) (lf 100066832859176) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 8560262138234951729288) (lf 1603340847750348836)) (node (node (lf 4228112407) (lf 3440961) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297257) (lf 128655746220096) (lf 136901614297257) (lf 136901614297257)) (lf 101553310987325458780586000) (lf 131407546245291)) (node (node (lf 56628540153895) (lf 3539303) (lf 56628540153895) (lf 56628540153895)) (node (lf 864795044384964764) (lf 139653681234026) (lf 864795044384964764) (lf 864795044384964764)) (lf 123709622493337) (lf 132507192058031))) (node (node (node (lf 1220629) (lf 16712081633) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 12080783412) (lf 7449485359) (lf 7449485359)) (lf 15369609413) (lf 123710025162959)) (node (node (lf 101715094446217) (lf 3359011) (lf 101715094446217) (lf 101715094446217)) (node (lf 846776247694688404) (lf 102266661453876) (lf 846776247694688404) (lf 846776247694688404)) (lf 1679437) (lf 196819964190790)) (node (node (lf 53328528793625) (lf 3457353) (lf 53328528793625) (lf 53328528793625)) (node (lf 9150449853405433495704) (lf 117661971955796) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14698586323) (lf 59930565189677)) (node (node (lf 26940786663461) (lf 3506545) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405495) (lf 12765570287955624935450) (lf 62129856716849)))) (node (node (node (node (lf 319495) (lf 1728691) (lf 319495) (lf 319495)) (node (lf 128104984289417) (lf 3359103) (lf 128104984289417) (lf 128104984289417)) (lf 9371806279240076607646) (lf 68725718605901)) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 15436226662) (lf 35737416605737) (lf 35737416605737)) (lf 14430101703) (lf 53332690051105)) (node (node (lf 120409073901723) (lf 3309867) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558581) (lf 123157516910646) (lf 35737953558581) (lf 35737953558581)) (lf 1695823) (lf 128108608659625)) (node (node (lf 2886000675) (lf 3539287) (lf 2886000675) (lf 2886000675)) (node (lf 1548349) (lf 125358956118106) (lf 1548349) (lf 1548349)) (lf 990909030104334484) (lf 1080994218402152620))) (node (node (node (lf 1417361) (lf 1024059) (lf 1417361) (lf 1417361)) (node (lf 129205167055019) (lf 15033171973) (lf 129205167055019) (lf 129205167055019)) (lf 106115557105825) (lf 123709890928797)) (node (node (lf 100066162573463) (lf 3244303) (lf 100066162573463) (lf 100066162573463)) (node (lf 8855234388183685070992) (lf 116558433779736) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 114912455614601) (lf 8302034753247350751392)) (node (node (lf 10805813397) (lf 3506487) (lf 10805813397) (lf 10805813397)) (node (lf 35737953443865) (lf 128655343566906) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 136904835670185)) (node (node (lf 125906229469349) (lf 3539297) (lf 125906229469349) (lf 125906229469349)) (node (lf 95509714816837451367415836) (lf 131956697071716) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 123709622509781) (lf 69826438291535))) (node (node (node (lf 139273) (lf 69826438225983) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 14362001415) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 52232909938767)) (node (node (lf 88520954929301) (lf 3408153) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973740197) (lf 116559507521576) (lf 101716973740197) (lf 101716973740197)) (lf 1486237360290627659) (lf 125909316706469)) (node (node (lf 10805829783) (lf 3547567) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184565) (lf 139650862661696) (lf 136902151184565) (lf 136902151184565)) (lf 123709085573321) (lf 1071986469458690250)) (node (node (lf 88858040197222780681601030) (lf 3309933) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244511) (lf 16644014200) (lf 35738356244511) (lf 35738356244511)) (lf 136904298930377) (lf 131407411994831))) (node (node (node (lf 46731190509587) (lf 139654621692128) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449600047) (lf 12483436602) (lf 7449600047) (lf 7449600047)) (lf 125908377215173) (lf 140202833862815)) (node (node (lf 6789122479188201341064) (lf 3195173) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1396149973103861798) (lf 117659824472116) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 6241787981) (lf 1612349146650951718)) (node (node (lf 53330676293661) (lf 3342667) (lf 53330676293661) (lf 53330676293661)) (node (lf 4094124075) (lf 126458065109076) (lf 4094124075) (lf 4094124075)) (lf 1794259) (lf 62129722662957)) (node (node (lf 10920724719606218145828) (lf 3408249) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691372719) (lf 121510733439131) (lf 13577312605488510795824)))) (node (node (node (node (lf 79790579942186610048679940) (lf 25233924152) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560081976655523119240) (lf 3473791) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356162593) (lf 68725987057741)) (node (node (lf 47830836387863) (lf 3178761) (lf 47830836387863) (lf 47830836387863)) (node (lf 91880723694654925561987088) (lf 16107315312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1035945575865450695) (lf 12986944728738600452128)) (node (node (lf 1286173) (lf 3309873) (lf 1286173) (lf 1286173)) (node (lf 35737953558569) (lf 131953610063926) (lf 35737953558569) (lf 35737953558569)) (lf 6375989323) (lf 136904835915977)) (node (node (lf 55528088969251) (lf 3342685) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064504365) (lf 136354072559706) (lf 33539064504365) (lf 33539064504365)) (lf 188022797295686) (lf 1957999))) (node (node (node (lf 1679533) (lf 876635) (lf 1679533) (lf 1679533)) (node (lf 128655344124075) (lf 16107044869) (lf 128655344124075) (lf 128655344124075)) (lf 12953460897) (lf 995415378645057692)) (node (node (lf 117659959279767) (lf 3358995) (lf 117659959279767) (lf 117659959279767)) (node (lf 12550840499) (lf 125354526933016) (lf 12550840499) (lf 12550840499)) (lf 128107132035269) (lf 15772475619)) (node (node (lf 14832345237) (lf 3277117) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719541) (lf 139650460008506) (lf 106115288719541) (lf 106115288719541)) (lf 1712209) (lf 9150634525732254580904)) (node (node (lf 125356406538405) (lf 3457381) (lf 125356406538405) (lf 125356406538405)) (node (lf 103916399665325) (lf 128658296356966) (lf 103916399665325) (lf 103916399665325)) (lf 123709622509769) (lf 110621361578709332567638062))) (node (node (node (lf 1187977) (lf 17114587327) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 15704342535) (lf 15906250925) (lf 15906250925)) (lf 55531042086981) (lf 69825364418591)) (node (node (lf 88520954929289) (lf 3522841) (lf 88520954929289) (lf 88520954929289)) (node (lf 99517816152213) (lf 125355600674856) (lf 99517816152213) (lf 99517816152213)) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 12819095707) (lf 3342661) (lf 12819095707) (lf 12819095707)) (node (lf 106115288604825) (lf 123158724870216) (lf 106115288604825) (lf 106115288604825)) (lf 132506252353741) (lf 1071985919098699946)) (node (node (lf 127005338443943) (lf 3285391) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956087) (lf 9150593986187843240136) (lf 140203773452495))) (node (node (node (lf 46732801155093) (lf 1144050660901912768) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 13422960712) (lf 12819243183) (lf 12819243183)) (lf 47834058006599) (lf 140202699612367)) (node (node (lf 7969822190145161576584) (lf 3162407) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1396149973036613654) (lf 126455917625396) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 7315628109) (lf 131407277777063)) (node (node (lf 88521357631641) (lf 3342673) (lf 88521357631641) (lf 88521357631641)) (node (lf 103916399648923) (lf 14228095060) (lf 103916399648923) (lf 103916399648923)) (lf 186923151433748) (lf 68726792429613)) (node (node (lf 97318121824421) (lf 3506553) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117023) (lf 999920078253867210) (lf 132507192107217))))) (node (node (node (node (node (lf 1161947396767268868) (lf 16175177937) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 128104984289447) (lf 3375485) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866527) (lf 1810525)) (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 14630469649) (lf 12819226791) (lf 12819226791)) (lf 12027736546106405347334) (lf 8265145767599913156766)) (node (node (lf 50029859659795) (lf 3375401) (lf 50029859659795) (lf 50029859659795)) (node (lf 105015642742935) (lf 139650057355316) (lf 105015642742935) (lf 105015642742935)) (lf 14027432133) (lf 1071984270166999206)) (node (node (lf 123705863938201) (lf 3490133) (lf 123705863938201) (lf 123705863938201)) (node (lf 102816351084699) (lf 126458199326806) (lf 102816351084699) (lf 102816351084699)) (lf 121510599237781) (lf 132507057873101))) (node (node (node (lf 109961364504713) (lf 16712016057) (lf 109961364504713) (lf 109961364504713)) (node (lf 25841543503907) (lf 12214255621) (lf 25841543503907) (lf 25841543503907)) (lf 11806208975238511067168) (lf 105181121531399715726917660)) (node (node (lf 47832447049751) (lf 3195149) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849709) (lf 17046839422) (lf 132503030849709) (lf 132503030849709)) (lf 1477224663142154308) (lf 15101321433)) (node (node (lf 4093878293) (lf 3473717) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136281) (lf 109963645616186) (lf 66524279136281) (lf 66524279136281)) (lf 14027448523) (lf 132506789388457)) (node (node (lf 55528357437477) (lf 3342687) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311925) (lf 128657893703776) (lf 68723839311925) (lf 68723839311925)) (lf 122609976533143) (lf 62129856897103))) (node (node (node (lf 1433745) (lf 8389500989) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 10200743943) (lf 4094042157) (lf 4094042157)) (lf 1859781) (lf 69825498701915)) (node (node (lf 31338296188951) (lf 3227925) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339638464533) (lf 10201563160) (lf 31339638464533) (lf 31339638464533)) (lf 8560262142083443769540) (lf 195720318328900)) (node (node (lf 4228128799) (lf 3350935) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719513) (lf 123158187999296) (lf 106115288719513) (lf 106115288719513)) (lf 62127843418185) (lf 7315742763)) (node (node (lf 56627600613411) (lf 3424615) (lf 56627600613411) (lf 56627600613411)) (node (lf 864795044787683484) (lf 131957099724906) (lf 864795044787683484) (lf 864795044787683484)) (lf 136903762043033) (lf 132507192090799))) (node (node (node (lf 1812111379) (lf 17114734817) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 10201735192) (lf 1433647) (lf 1433647)) (lf 14295834821) (lf 123710025195727)) (node (node (lf 119309428007063) (lf 3211553) (lf 119309428007063) (lf 119309428007063)) (node (lf 846777897163571364) (lf 11275305000) (lf 846777897163571364) (lf 846777897163571364)) (lf 15772278987) (lf 1062977070777794724)) (node (node (lf 8191210140627843104918) (lf 3375433) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9150449853405433594024) (lf 136352864600136) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8855446076609906933904) (lf 62129722712109)) (node (node (lf 126456052383911) (lf 3441009) (lf 126456052383911) (lf 126456052383911)) (lf 69823216672815) (lf 1794139) (lf 1974385)))) (node (node (node (node (lf 565253) (lf 8892402629997261095088) (lf 565253) (lf 565253)) (node (lf 128104984289445) (lf 3473789) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751548590) (lf 53332555816989)) (node (node (lf 116558702772373) (lf 3350935) (lf 116558702772373) (lf 116558702772373)) (node (lf 1450033) (lf 15301640209) (lf 1450033) (lf 1450033)) (lf 118211393167559) (lf 9371950412022486253726)) (node (node (lf 102815008792731) (lf 3506473) (lf 102815008792731) (lf 102815008792731)) (node (lf 855785096552431766) (lf 116560447045686) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906480325) (lf 132506789404901)) (node (node (lf 8265006124671624741008) (lf 3424599) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 855787295844155546) (lf 14362312790) (lf 855787295844155546) (lf 855787295844155546)) (lf 8117540287063797563540) (lf 132507057823949))) (node (node (node (lf 630829) (lf 1040509) (lf 630829) (lf 630829)) (node (lf 102816082665643) (lf 14227767301) (lf 102816082665643) (lf 102816082665643)) (lf 12953575601) (lf 121510733455565)) (node (node (lf 118208171548823) (lf 3326221) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 102264782405656) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147973) (lf 15101305041)) (node (node (lf 10537361557) (lf 3408183) (lf 10537361557) (lf 10537361557)) (node (lf 31339638497305) (lf 123157785346106) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 136905372803273)) (node (node (lf 88255274378863047984037892) (lf 3473761) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570810909) (lf 139653010145376) (lf 68723570810909) (lf 68723570810909)) (lf 972895731106496662) (lf 69826438324327))) (node (node (node (lf 1695919) (lf 2089087) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 12885426183) (lf 7315365933) (lf 7315365933)) (lf 1728715) (lf 53332690001951)) (node (node (lf 10330428896601853558792) (lf 3227927) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1387139475112755220) (lf 102265856147496) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 8560262142083443769480) (lf 130307766132963)) (node (node (lf 6375596055) (lf 3473729) (lf 6375596055) (lf 6375596055)) (node (lf 136901614297241) (lf 131954281152576) (lf 136901614297241) (lf 136901614297241)) (lf 101553901283135817486237712) (lf 130307900137643)) (node (node (lf 56628003266595) (lf 3391851) (lf 56628003266595) (lf 56628003266595)) (node (lf 1564735) (lf 136355548954736) (lf 1564735) (lf 1564735)) (lf 136903762026697) (lf 140203907735759))) (node (node (node (lf 29138736029715) (lf 16712081601) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 12214255633) (lf 3154468903) (lf 3154468903)) (lf 15369674949) (lf 140202833862871)) (node (node (lf 119307280490633) (lf 3391779) (lf 119307280490633) (lf 119307280490633)) (node (lf 846777897163456660) (lf 105565196386356) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 196819964190758)) (node (node (lf 53330676293663) (lf 3490121) (lf 53330676293663) (lf 53330676293663)) (node (lf 9150449853405299277976) (lf 119860995244116) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1745107) (lf 68726792478797)) (node (node (lf 22542605918217) (lf 3539313) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405487) (lf 122610379350227) (lf 62129722499121)))) (node (node (node (node (lf 581639) (lf 15168323762) (lf 581639) (lf 581639)) (node (lf 128105521160329) (lf 3383707) (lf 128105521160329) (lf 128105521160329)) (lf 1581121) (lf 53332555767885)) (node (node (lf 30238247673875) (lf 3514795) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695672361) (lf 15704342545) (lf 62125695672361) (lf 62125695672361)) (lf 15503843527) (lf 53332555735073)) (node (node (lf 102265185861787) (lf 3440943) (lf 102265185861787) (lf 102265185861787)) (node (lf 31339772813353) (lf 125356540198966) (lf 31339772813353) (lf 31339772813353)) (lf 5436465223) (lf 136905372803303)) (node (node (lf 1306066984232058915) (lf 3391835) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 35738222026805) (lf 126458467762266) (lf 35738222026805) (lf 35738222026805)) (lf 990910679573102740) (lf 1080994218401956012))) (node (node (node (lf 1679505) (lf 1040491) (lf 1679505) (lf 1679505)) (node (lf 102266259734699) (lf 15301640197) (lf 102266259734699) (lf 102266259734699)) (lf 12953559217) (lf 1008927827197329612)) (node (node (lf 117658348617879) (lf 3260687) (lf 117658348617879) (lf 117658348617879)) (node (lf 8855301943827497320592) (lf 117657945423896) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668906183) (lf 15504023779)) (node (node (lf 12684894365) (lf 3522871) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023593) (lf 131953878499386) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 9150666052579048063176)) (node (node (lf 125906229502117) (lf 3375461) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557187765) (lf 136354743648356) (lf 106115557187765) (lf 106115557187765)) (lf 119311441764553) (lf 69826438291503))) (node (node (node (lf 270353) (lf 1720444884026638398) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 14630469639) (lf 15906218155) (lf 15906218155)) (lf 46734412161093) (lf 69825364451415)) (node (node (lf 84122774184073) (lf 3424537) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973740181) (lf 117659019165736) (lf 101716973740181) (lf 101716973740181)) (lf 1486246156383649867) (lf 130307766132933)) (node (node (lf 12819112095) (lf 3178821) (lf 12819112095) (lf 12819112095)) (node (lf 101716973658265) (lf 116561655005256) (lf 101716973658265) (lf 101716973658265)) (lf 132505178595529) (lf 1071986469458690218)) (node (node (lf 88859811084653856798556166) (lf 3342701) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956091) (lf 139654620758136) (lf 69823350956091) (lf 69823350956091)) (lf 123709622395033) (lf 131407411994799))) (node (node (node (lf 46732801122323) (lf 139654621692096) (lf 46732801122323) (lf 46732801122323)) (node (lf 91277957943850287122169894) (lf 12885426193) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125908377247941) (lf 122610245099727)) (node (node (lf 7969714099905612644488) (lf 3227941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1396149973103861782) (lf 119858847760436) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 7315529805) (lf 1612349146650951718)) (node (node (lf 53330676293657) (lf 3440975) (lf 53330676293657) (lf 53330676293657)) (node (lf 11584834534455803985946) (lf 128657088397396) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1744981) (lf 68727060930637)) (node (node (lf 10920724715757726105608) (lf 3424633) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691372703) (lf 121510733373595) (lf 1657386792661942320)))) (node (node (node (node (lf 79791760533807327459983364) (lf 25233924152) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118005452542083208) (lf 1187845) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738222010417) (lf 68725987057693)) (node (node (lf 47832447000599) (lf 3211529) (lf 47832447000599) (lf 47832447000599)) (node (lf 91882494582086001678942224) (lf 16644186232) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1646665) (lf 1585320401457250336)) (node (node (lf 2214830107) (lf 3326257) (lf 2214830107) (lf 2214830107)) (node (lf 35737953558553) (lf 136351656640566) (lf 35737953558553) (lf 35737953558553)) (lf 6375989319) (lf 136904835915945)) (node (node (lf 29140078338083) (lf 3162463) (lf 29140078338083) (lf 29140078338083)) (node (lf 33539064504349) (lf 14630748250) (lf 33539064504349) (lf 33539064504349)) (lf 188022797295638) (lf 62129856929895))) (node (node (node (lf 112161730035856) (lf 876603) (lf 112161730035856) (lf 112161730035856)) (node (lf 1417261) (lf 16643981317) (lf 1417261) (lf 1417261)) (lf 7121298999747529801888) (lf 1008927826794610844)) (node (node (lf 1253401) (lf 3391763) (lf 1253401) (lf 1253401)) (node (lf 12550856883) (lf 126454038577176) (lf 12550856883) (lf 12550856883)) (lf 128107668906181) (lf 1892579)) (node (node (lf 14832607389) (lf 3211583) (lf 14832607389) (lf 14832607389)) (node (lf 101717107974313) (lf 109964048269376) (lf 101717107974313) (lf 101717107974313)) (lf 53331750412361) (lf 9150666052579047833768)) (node (node (lf 125356406571173) (lf 3506533) (lf 125356406571173) (lf 125356406571173)) (node (lf 103916399665309) (lf 131956831289446) (lf 103916399665309) (lf 103916399665309)) (lf 136904298930391) (lf 110621361574202983892762670))) (node (node (node (lf 1319057) (lf 140203706269886) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 16107044871) (lf 12684992677) (lf 12684992677)) (lf 11953868503918762827780) (lf 105785658228184424664121374)) (node (node (lf 101715631349911) (lf 3162395) (lf 101715631349911) (lf 101715631349911)) (node (lf 103916265447589) (lf 126455112319016) (lf 103916265447589) (lf 103916265447589)) (lf 14698520779) (lf 1062977070778040516)) (node (node (lf 14966579355) (lf 3162439) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184553) (lf 125357748158536) (lf 136902151184553) (lf 136902151184553)) (lf 132506252353737) (lf 1941613)) (node (node (lf 127005875314855) (lf 3309935) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956079) (lf 8265118743802991411352) (lf 140203773452463))) (node (node (node (lf 46732801187861) (lf 136355549806784) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 14227767313) (lf 16040468655) (lf 16040468655)) (lf 56630151028807) (lf 140202699612319)) (node (node (lf 7969822190145161560200) (lf 3211559) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107957927) (lf 128654940913716) (lf 101717107957927) (lf 101717107957927)) (lf 14027432139) (lf 128108608413863)) (node (node (lf 106113677910169) (lf 3375445) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399583387) (lf 139652204838996) (lf 103916399583387) (lf 103916399583387)) (lf 186922681532436) (lf 110016382146554406048989228)) (node (node (lf 101716168335525) (lf 3539321) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309487) (lf 999920078253867162) (lf 16175194345))))) (node (node (node (node (node (lf 73733) (lf 16175177905) (lf 73733) (lf 73733)) (node (lf 128105521160359) (lf 3391869) (lf 128105521160359) (lf 128105521160359)) (lf 140200551833775) (lf 53332555817045)) (node (node (lf 117110136316053) (lf 3227907) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 14630920282) (lf 16040452263) (lf 16040452263)) (lf 13893181639) (lf 9371954918371161194654)) (node (node (lf 10404224882845128286226) (lf 3408169) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 855785096552530086) (lf 102266795671606) (lf 855785096552530086) (lf 855785096552530086)) (lf 14832771277) (lf 1044962122311188646)) (node (node (lf 123708011454617) (lf 3539285) (lf 123708011454617) (lf 123708011454617)) (node (lf 7010609527555859234970) (lf 128657222615126) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 119311307415701) (lf 132507057873069))) (node (node (node (lf 109962438246537) (lf 16711884985) (lf 109962438246537) (lf 109962438246537)) (node (lf 58826892337187) (lf 12482723845) (lf 58826892337187) (lf 58826892337187)) (lf 11806208974138999439392) (lf 123709890978005)) (node (node (lf 84022336846697872777953286) (lf 3244301) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783081) (lf 92369177608216) (lf 106114751783081) (lf 106114751783081)) (lf 1477220814650114056) (lf 15101321425)) (node (node (lf 6241361941) (lf 3506485) (lf 6241361941) (lf 6241361941)) (node (lf 35737953542185) (lf 116560715481146) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 136904835899593)) (node (node (lf 55528894308389) (lf 3375457) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311917) (lf 131956428636256) (lf 68723839311917) (lf 68723839311917)) (lf 999917878962176198) (lf 62129856897071))) (node (node (node (lf 1695889) (lf 8389369917) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 12080021511) (lf 7315267629) (lf 7315267629)) (lf 1663175) (lf 53332690034719)) (node (node (lf 18143619751945) (lf 3277077) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661720085) (lf 139648178307096) (lf 33538661720085) (lf 33538661720085)) (lf 7969930299079227113608) (lf 195720318328868)) (node (node (lf 6375612447) (lf 3375425) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184567) (lf 125357211287616) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192781) (lf 13355938164705535279146)) (node (node (lf 30239724216359) (lf 3457383) (lf 30239724216359) (lf 30239724216359)) (node (lf 864795044787617948) (lf 136355146301546) (lf 864795044787617948) (lf 864795044787617948)) (lf 123709622493385) (lf 140203907735783))) (node (node (node (lf 1812127763) (lf 17114734785) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 11275477032) (lf 3288719399) (lf 3288719399)) (lf 15369576645) (lf 140202833862875)) (node (node (lf 88520954912905) (lf 3244321) (lf 88520954912905) (lf 88520954912905)) (node (lf 846777897163571348) (lf 139649252048936) (lf 846777897163571348) (lf 846777897163571348)) (lf 129207314800843) (lf 1892455)) (node (node (lf 1318945) (lf 3408201) (lf 1318945) (lf 1318945)) (node (lf 9150449853405433594008) (lf 13422788680) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 8855446076609772716176) (lf 68726792478821)) (node (node (lf 126456052433063) (lf 3457393) (lf 126456052433063) (lf 126456052433063)) (lf 96114251527134608856825886) (lf 6376104027) (lf 62129856946257)))) (node (node (node (node (lf 73735) (lf 1859795) (lf 73735) (lf 73735)) (node (lf 128105521160357) (lf 3506557) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751548574) (lf 51133398294605)) (node (node (lf 116560313385109) (lf 3416479) (lf 116560313385109) (lf 116560313385109)) (node (lf 62125695688745) (lf 15302008932) (lf 62125695688745) (lf 62125695688745)) (lf 127007486189767) (lf 1843297)) (node (node (lf 120407194837147) (lf 3522857) (lf 120407194837147) (lf 120407194837147)) (node (lf 855784546461073558) (lf 117659958689846) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906611405) (lf 136904835916005)) (node (node (lf 8265006124671490523280) (lf 3473751) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 846779546229620890) (lf 139652339056726) (lf 846779546229620890) (lf 846779546229620890)) (lf 990910679573217428) (lf 132507057823917))) (node (node (node (lf 9887797121271134814212) (lf 1024107) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 14362001413) (lf 129204361732267) (lf 129204361732267)) (lf 12953575585) (lf 121510733455517)) (node (node (lf 118209782161559) (lf 3162383) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607917) (lf 105563317338136) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013063) (lf 15101304993)) (node (node (lf 12684861595) (lf 3424567) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119913) (lf 125356808634426) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 136905372803241)) (node (node (lf 99517413531813) (lf 3490145) (lf 99517413531813) (lf 99517413531813)) (node (lf 95507501207548606221221916) (lf 126459138850916) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 999917878962077846) (lf 61030076833871))) (node (node (node (lf 113261375897744) (lf 8523735135) (lf 113261375897744) (lf 113261375897744)) (node (lf 11879686315) (lf 13422362631) (lf 11879686315) (lf 11879686315)) (lf 1859787) (lf 69825498701903)) (node (node (lf 10330428900450345598984) (lf 3277079) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1387141674136010772) (lf 105564391079976) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 8560262142083443753096) (lf 128108474425541)) (node (node (lf 6375858207) (lf 3506497) (lf 6375858207) (lf 6375858207)) (node (lf 106115288703145) (lf 136352327729216) (lf 106115288703145) (lf 106115288703145)) (lf 114912858317001) (lf 131407411962027)) (node (node (lf 56628540137507) (lf 3441003) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356244535) (lf 16107143280) (lf 35738356244535) (lf 35738356244535)) (lf 119311307448473) (lf 140203907735727))) (node (node (node (lf 46730922074131) (lf 16711950529) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 12215001142) (lf 4228243495) (lf 4228243495)) (lf 117111747322053) (lf 123710025162911)) (node (node (lf 119309428007061) (lf 3457315) (lf 119309428007061) (lf 119309428007061)) (node (lf 1499191) (lf 109963242962996) (lf 1499191) (lf 1499191)) (lf 5167996997) (lf 1612349146650951718)) (node (node (lf 35736342732825) (lf 3539273) (lf 35736342732825) (lf 35736342732825)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (lf 14698602707) (lf 68727060930661)) (node (node (lf 26940786663433) (lf 3252619) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405471) (lf 122610379350219) (lf 1657386792662171728)))) (node (node (node (node (lf 1122313) (lf 2039929) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 3408255) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356260913) (lf 68725987057749)) (node (node (lf 47830433718291) (lf 3547567) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446957) (lf 15704662122) (lf 62126769446957) (lf 62126769446957)) (lf 15503909063) (lf 1585320401457348688)) (node (node (lf 119857371906203) (lf 3178801) (lf 119857371906203) (lf 119857371906203)) (node (lf 31339772813337) (lf 126456051843126) (lf 31339772813337) (lf 31339772813337)) (lf 6376005711) (lf 132506789404873)) (node (node (lf 1351717) (lf 3195229) (lf 1351717) (lf 1351717)) (node (lf 35738222026797) (lf 128657491050586) (lf 35738222026797) (lf 35738222026797)) (lf 1761367) (lf 1067481769849749676))) (node (node (node (lf 1417373) (lf 1040475) (lf 1417373) (lf 1417373)) (node (lf 128654538801323) (lf 15435874309) (lf 128654538801323) (lf 128654538801323)) (lf 12953559201) (lf 1008927827197329564)) (node (node (lf 117659959230615) (lf 3293455) (lf 117659959230615) (lf 117659959230615)) (node (lf 8855301943827497287824) (lf 119856968712216) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119310502125705) (lf 15772459235)) (node (node (lf 14832378013) (lf 3391803) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023577) (lf 136351925076026) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 9150666052579048063144)) (node (node (lf 98967590600869) (lf 3391845) (lf 98967590600869) (lf 98967590600869)) (node (lf 106115557187757) (lf 15301836900) (lf 106115557187757) (lf 106115557187757)) (lf 136903762043093) (lf 110621361578709332567834670))) (node (node (node (lf 401425) (lf 17114718431) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 15033171975) (lf 11879686309) (lf 11879686309)) (lf 55530505183301) (lf 52232909938719)) (node (node (lf 101715094462613) (lf 3473689) (lf 101715094462613) (lf 101715094462613)) (node (lf 103915996995749) (lf 119858042454056) (lf 103915996995749) (lf 103915996995749)) (lf 13893214411) (lf 130307766132901)) (node (node (lf 14966595743) (lf 3195205) (lf 14966595743) (lf 14966595743)) (node (lf 136901614280873) (lf 117661166649416) (lf 136901614280873) (lf 136901614280873)) (lf 123709085556937) (lf 1071986469458493610)) (node (node (lf 88859811120685952419553286) (lf 3162479) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 35738356211759) (lf 17046683772) (lf 35738356211759) (lf 35738356211759)) (lf 136904298930329) (lf 140203773485263))) (node (node (node (lf 29139004497941) (lf 139654621561024) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 12886089792) (lf 11879702699) (lf 11879702699)) (lf 1026937276964864197) (lf 140202699612375)) (node (node (lf 7969822190145161576596) (lf 3309861) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1396146674501730326) (lf 123157382692916) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 6241755205) (lf 131407277777123)) (node (node (lf 87045020344130017658339344) (lf 3178833) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105016045559987) (lf 131955623329876) (lf 105016045559987) (lf 105016045559987)) (lf 51132995510293) (lf 68727060930605)) (node (node (lf 10920724719606218145800) (lf 3449251) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 140200686117047) (lf 122610245066907) (lf 1657386792527724592)))) (node (node (node (node (lf 79791760605864921497911300) (lf 25233924152) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123400) (lf 10200743941) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779568176) (lf 68725718556749)) (node (node (lf 30238650327059) (lf 3227913) (lf 30238650327059) (lf 30238650327059)) (node (lf 91882494649641645491191824) (lf 1015825) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120453701) (lf 1585320401323032608)) (node (node (lf 2214830101) (lf 3375413) (lf 2214830101) (lf 2214830101)) (node (lf 66524816023607) (lf 12214829110) (lf 66524816023607) (lf 66524816023607)) (lf 7449731143) (lf 128108608430249)) (node (node (lf 55528357404707) (lf 3211615) (lf 55528357404707) (lf 55528357404707)) (node (lf 68723570860085) (lf 139652607492186) (lf 68723570860085) (lf 68723570860085)) (lf 188022327394326) (lf 69826572574827))) (node (node (node (lf 647215) (lf 745531) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 1015813) (lf 3288703019) (lf 3288703019)) (lf 1630405) (lf 1826911)) (node (node (lf 18143619768341) (lf 3522835) (lf 18143619768341) (lf 18143619768341)) (node (lf 102266796671155) (lf 128653061865496) (lf 102266796671155) (lf 102266796671155)) (lf 119310502109321) (lf 1925347)) (node (node (lf 8117414157133615939732) (lf 3244351) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107974297) (lf 116561118134336) (lf 101717107974297) (lf 101717107974297)) (lf 62127843434569) (lf 9150666052578913616040)) (node (node (lf 1368103) (lf 3539301) (lf 1368103) (lf 1368103)) (node (lf 106115557138605) (lf 136354877866086) (lf 106115557138605) (lf 106115557138605)) (lf 123709622509721) (lf 132507192090855))) (node (node (node (lf 1450129) (lf 17114800369) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 1015815) (lf 15906218149) (lf 15906218149)) (lf 11953940561512800755716) (lf 105785658228184424395685918)) (node (node (lf 119307817394327) (lf 3195163) (lf 119307817394327) (lf 119307817394327)) (node (lf 103916265447573) (lf 128654135607336) (lf 103916265447573) (lf 103916265447573)) (lf 15772262603) (lf 1062977070778040484)) (node (node (lf 12819095703) (lf 3211591) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184537) (lf 126457259802696) (lf 136902151184537) (lf 136902151184537)) (lf 8265082710607389065360) (lf 62129722712165)) (node (node (lf 127005875364007) (lf 3342703) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956063) (lf 9150593986187843240088) (lf 8855513644349823500462))) (node (node (node (lf 83417800140907063963435012) (lf 3162371) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 14228267092) (lf 11745452199) (lf 11745452199)) (lf 56630687899719) (lf 140202699579599)) (node (node (lf 1269787) (lf 3227943) (lf 1269787) (lf 1269787)) (node (lf 101717107957911) (lf 131953475846196) (lf 101717107957911) (lf 101717107957911)) (lf 13758980293) (lf 131407143526567)) (node (node (lf 123705863954585) (lf 3391829) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911276715) (lf 119861129461846) (lf 105015911276715) (lf 105015911276715)) (lf 1531274456545656852) (lf 110016824881924623630434348)) (node (node (lf 92919941079177) (lf 3187075) (lf 92919941079177) (lf 92919941079177)) (lf 105015911309471) (lf 999920078253801626) (lf 16175194321))))) (node (node (node (node (node (lf 172037) (lf 16175145169) (lf 172037) (lf 172037)) (node (lf 128104447402121) (lf 3416479) (lf 128104447402121) (lf 128104447402121)) (lf 140200551833759) (lf 53332555817037)) (node (node (lf 117110136348821) (lf 3260675) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 15033171985) (lf 16040583343) (lf 16040583343)) (lf 14430052551) (lf 9371954918371161129118)) (node (node (lf 10404368998033204142098) (lf 3424553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 855785096552530070) (lf 105565330604086) (lf 855785096552530070) (lf 855785096552530070)) (lf 15906513101) (lf 1071984270166769830)) (node (node (lf 8264866511433774596240) (lf 3359063) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 855787295844221098) (lf 131955757547606) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510330671253) (lf 130307900350669))) (node (node (node (lf 368645) (lf 136904835801273) (lf 368645) (lf 368645)) (node (lf 10994520702001000833058) (lf 12885426181) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12953575613) (lf 123709890977997)) (node (node (lf 84023517438318590189256710) (lf 3260685) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849705) (lf 98966247473176) (lf 132503030849705) (lf 132503030849705)) (lf 1477224663142154248) (lf 15101321377)) (node (node (lf 6241624093) (lf 3522869) (lf 6241624093) (lf 6241624093)) (node (lf 35737953542169) (lf 117660227125306) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 136904835899561)) (node (node (lf 55528894341157) (lf 3408225) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311901) (lf 136354475212896) (lf 68723839311901) (lf 68723839311901)) (lf 8191327264458147414166) (lf 69826572574799))) (node (node (node (lf 1433759) (lf 68726792364093) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 12214255623) (lf 4094009381) (lf 4094009381)) (lf 1728711) (lf 53332690001999)) (node (node (lf 31338296188937) (lf 3162391) (lf 31338296188937) (lf 31338296188937)) (node (lf 1387141674337476644) (lf 98967321215016) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 8560226109437932765320) (lf 195719848296484)) (node (node (lf 2080595991) (lf 3408193) (lf 2080595991) (lf 2080595991)) (node (lf 101717107875993) (lf 126456722931776) (lf 101717107875993) (lf 101717107875993)) (lf 62128917192777) (lf 131407546245323)) (node (node (lf 56628003282983) (lf 3506535) (lf 56628003282983) (lf 56628003282983)) (node (lf 851282596235411612) (lf 15704490090) (lf 851282596235411612) (lf 851282596235411612)) (lf 136904298930389) (lf 132507192058063))) (node (node (node (lf 1234000593027235859) (lf 17114603713) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 4228259887) (lf 12080021521) (lf 4228259887) (lf 4228259887)) (lf 14295867589) (lf 123710025195679)) (node (node (lf 119307817394325) (lf 3277089) (lf 119307817394325) (lf 119307817394325)) (node (lf 828761849185206420) (lf 100067638165556) (lf 828761849185206420) (lf 828761849185206420)) (lf 15772377291) (lf 61029808136231)) (node (node (lf 35736342749209) (lf 3424585) (lf 35736342749209) (lf 35736342749209)) (node (lf 9150418326558640242840) (lf 139651399532616) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14430150867) (lf 59930565189709)) (node (node (lf 1384489) (lf 3482023) (lf 1384489) (lf 1384489)) (lf 96114251522628260181950494) (lf 6376087579) (lf 62129856946225)))) (node (node (node (node (lf 188423) (lf 1859763) (lf 188423) (lf 188423)) (node (lf 128104447385737) (lf 3539325) (lf 128104447385737) (lf 128104447385737)) (lf 9371810785588483047582) (lf 68725718605909)) (node (node (lf 116560313417877) (lf 3449251) (lf 116560313417877) (lf 116560313417877)) (node (lf 62126769446959) (lf 15435874321) (lf 62126769446959) (lf 62126769446959)) (lf 127008023060679) (lf 53332690051153)) (node (node (lf 120409073885339) (lf 3195179) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515577) (lf 119858981978166) (lf 1515577) (lf 1515577)) (lf 8707854109071898132676) (lf 128108608659657)) (node (node (lf 2617548835) (lf 3490135) (lf 2617548835) (lf 2617548835)) (node (lf 855786745484361882) (lf 123159932829786) (lf 855786745484361882) (lf 855786745484361882)) (lf 972894631594852500) (lf 1080994218402152652))) (node (node (node (lf 1286289) (lf 1024091) (lf 1286289) (lf 1286289)) (node (lf 129205167038635) (lf 14630469637) (lf 129205167038635) (lf 129205167038635)) (lf 12953559225) (lf 123709890928845)) (node (node (lf 118209782210711) (lf 3211535) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607913) (lf 109961363914776) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035271) (lf 15101206689)) (node (node (lf 14832345243) (lf 3473719) (lf 14832345243) (lf 14832345243)) (node (lf 66524279119897) (lf 126456320278586) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 132506789159081)) (node (node (lf 125905692598437) (lf 3514795) (lf 125905692598437) (lf 125905692598437)) (node (lf 95509714830349899919622172) (lf 128658162139236) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 999917328870719638) (lf 61030076833839))) (node (node (node (lf 1187857) (lf 8523604031) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 14227767303) (lf 11611234469) (lf 11611234469)) (lf 1017928978064261316) (lf 69825498701855)) (node (node (lf 10330428900450345582600) (lf 3375385) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363464596172608667668) (lf 109962437656616) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1663051) (lf 128108474425509)) (node (node (lf 10805829787) (lf 3522881) (lf 10805829787) (lf 10805829787)) (node (lf 106115288703129) (lf 12885917760) (lf 106115288703129) (lf 106115288703129)) (lf 132505178595533) (lf 131407411765419)) (node (node (lf 56628540203047) (lf 3178861) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356244527) (lf 139654083887216) (lf 35738356244527) (lf 35738356244527)) (lf 136903762026649) (lf 140203773485287))) (node (node (node (lf 29139004465171) (lf 16175079617) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 12482723857) (lf 7449468967) (lf 7449468967)) (lf 125907840344261) (lf 140202833862863)) (node (node (lf 119307817394313) (lf 3178789) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638307581975) (lf 116560312827956) (lf 34638307581975) (lf 34638307581975)) (lf 5436448837) (lf 196819494158374)) (node (node (lf 53328528777241) (lf 3195211) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228358203) (lf 125358553464916) (lf 4228358203) (lf 4228358203)) (lf 1761491) (lf 62129722662989)) (node (node (lf 26940786647049) (lf 3375481) (lf 26940786647049) (lf 26940786647049)) (lf 140200686117051) (lf 122610379350171) (lf 1657386792662171696)))) (node (node (node (node (lf 40134926082057) (lf 3080313) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 3441023) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356260897) (lf 53332555767837)) (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446953) (lf 16107044881) (lf 62126769446953) (lf 62126769446953)) (lf 127008023109831) (lf 1585320401457348640)) (node (node (lf 119859250970779) (lf 3211569) (lf 119859250970779) (lf 119859250970779)) (node (lf 66524279136309) (lf 128655075131446) (lf 66524279136309) (lf 66524279136309)) (lf 7449747535) (lf 132506789404841)) (node (node (lf 29139809902627) (lf 3277149) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723839311931) (lf 131956025983066) (lf 68723839311931) (lf 68723839311931)) (lf 52232641372183) (lf 1080994217999302828))) (node (node (node (lf 1679517) (lf 1040443) (lf 1679517) (lf 1679517)) (node (lf 128655344107691) (lf 15704342533) (lf 128655344107691) (lf 128655344107691)) (lf 12953526449) (lf 1008927827197264028)) (node (node (lf 963870386419859607) (lf 3326223) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12282405043) (lf 123155503644696) (lf 12282405043) (lf 12282405043)) (lf 128106595147913) (lf 1876195)) (node (node (lf 12684861589) (lf 3178813) (lf 12684861589) (lf 12684861589)) (node (lf 66524279021593) (lf 12483264570) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 8855486620552901755048)) (node (node (lf 125355869667493) (lf 3424613) (lf 125355869667493) (lf 125355869667493)) (node (lf 106115557187741) (lf 139653278580836) (lf 106115557187741) (lf 106115557187741)) (lf 119311441764505) (lf 110620845065368920025317422))) (node (node (node (lf 663569) (lf 17114718399) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 15301640199) (lf 12685025453) (lf 12685025453)) (lf 55531042054213) (lf 69825364418639)) (node (node (lf 119307280507029) (lf 3490073) (lf 119307280507029) (lf 119307280507029)) (node (lf 103915996995733) (lf 123156577386536) (lf 103915996995733) (lf 103915996995733)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 10671579287) (lf 3227973) (lf 10671579287) (lf 10671579287)) (node (lf 136901614280857) (lf 119860189937736) (lf 136901614280857) (lf 136901614280857)) (lf 132505178579145) (lf 1062978719843958954)) (node (node (lf 100617059377319) (lf 3211631) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211743) (lf 136903761928345) (lf 140203773485231))) (node (node (node (lf 46731190542357) (lf 139654084690112) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 13422362641) (lf 11879702695) (lf 11879702695)) (lf 1630279) (lf 122610245099679)) (node (node (lf 7969822186296669536392) (lf 3326245) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11437260579666835849238) (lf 125356405981236) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315497029) (lf 131407277777095)) (node (node (lf 87046200935750735069642768) (lf 3211601) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103916399648939) (lf 136353669906516) (lf 103916399648939) (lf 103916399648939)) (lf 186923151433796) (lf 68726792429645)) (node (node (lf 10920724719606218129416) (lf 3473785) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200686117039) (lf 122610245001371) (lf 16175194349)))) (node (node (node (node (lf 110512261243017) (lf 25233924152) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 11274616837) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568160) (lf 68725718556701)) (node (node (lf 47830836371475) (lf 3326217) (lf 47830836371475) (lf 47830836371475)) (node (lf 97318524526761) (lf 1187964) (lf 97318524526761) (lf 97318524526761)) (lf 40136939708425) (lf 123710025212121)) (node (node (lf 4093911069) (lf 3391797) (lf 4093911069) (lf 4093911069)) (node (lf 31339772715033) (lf 139650191573046) (lf 31339772715033) (lf 31339772715033)) (lf 7449862223) (lf 136905372803301)) (node (node (lf 55528894275619) (lf 3277151) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738221977645) (lf 125359358771296) (lf 35738221977645) (lf 35738221977645)) (lf 1540282755446259734) (lf 62129856929871))) (node (node (node (lf 9961593105864873607174) (lf 13946306041454304903226) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234859) (lf 17046683653) (lf 7315234859) (lf 7315234859)) (lf 1663173) (lf 53332690034775)) (node (node (lf 31337759301653) (lf 3178773) (lf 31337759301653) (lf 31337759301653)) (node (lf 1482805) (lf 131951596797976) (lf 1482805) (lf 1482805)) (lf 128106595131529) (lf 1876069)) (node (node (lf 1302559) (lf 3277119) (lf 1302559) (lf 1302559)) (node (lf 136901614297269) (lf 117660629778496) (lf 136901614297269) (lf 136901614297269)) (lf 62128917192783) (lf 1925227)) (node (node (lf 25841275035683) (lf 3359079) (lf 25841275035683) (lf 25841275035683)) (node (lf 106115557138589) (lf 15436054630) (lf 106115557138589) (lf 106115557138589)) (lf 136903762043081) (lf 140203907735787))) (node (node (node (lf 1712273) (lf 17114800353) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 17046683655) (lf 15906349229) (lf 15906349229)) (lf 11953940565911115702276) (lf 105785658223678075989245982)) (node (node (lf 101715094462601) (lf 3277083) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973625493) (lf 131952670539816) (lf 101716973625493) (lf 101716973625493)) (lf 129207314784459) (lf 1044961022799544484)) (node (node (lf 14966579351) (lf 3227975) (lf 14966579351) (lf 14966579351)) (node (lf 136901614182553) (lf 128656283091016) (lf 136901614182553) (lf 136901614182553)) (lf 8855378520966094717072) (lf 68727060930667)) (node (node (lf 100067236446375) (lf 3375473) (lf 100067236446375) (lf 100067236446375)) (lf 34638576148527) (lf 9150593986187843141784) (lf 9372026984762365821102))) (node (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 14362001425) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 140202699579551)) (node (node (lf 32437539397651) (lf 3309863) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015777091735) (lf 136351522422836) (lf 105015777091735) (lf 105015777091735)) (lf 14832738507) (lf 131407143297191)) (node (node (lf 123708011454623) (lf 3424597) (lf 123708011454623) (lf 123708011454623)) (node (lf 105015911276699) (lf 123159664394326) (lf 105015911276699) (lf 105015911276699)) (lf 119311307530389) (lf 110016824868412175078228012)) (node (node (lf 128104447402149) (lf 3195259) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866551) (lf 990912328639266970) (lf 16175194289))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x22da061c0910186026c5118009000e001466e8a271a46288419382cb123e22344688cbb019d348e68e8d0d9a4628f2670c571188532e62a3869a947326fc5098962818702445168cb9018632e46708a2319ba343451385bb0b6a16fc1938a31145628a45108a39056e28fc419856f188628da69fc56d1a7d32e666e8a271972002c003800502e6033c46888d3111a223c4be89a90af628ac2b385b5191a16ac31e86970c0635ce21e85889473002c003885d147a28e430a85471a8f351c2be4d6792fa281c4d34d0d8016001c6b98a2710da21844358a31147a28fc51c8d0d145618542be897d111a269c34b863d0c86359a686cd73144e0c3c00580050ace32342d5863d105211dc6868a290a8e129434d8d759a8a259a686c7190e62287c18f832b144634345104d7394360c6c19383311446288450f8d1d193a075c2b785ab0b5214c40b0804c9ae3151c2544d6f8c7a1a6a6b6c33f105135ae3c5803a921b2254486490793ea241a6b3cd670b51338618d8ce09ad3337c6494d678ada28ba6b2c00b00121b1a6b1c4710db535861fa8d009abf2fcc4904d5d97e625fa6adc7a10dd1356623e86ee9aaf1e843754d5587d234826a9c1db0e05354615d83ff0711353e69e89049a9b123c3804d4b9a8223426a4c2830099351e4bf869d1a8b223c4d44d439a82251a49bc937075d3506503891e9a7f19842d44d3d940e26d269dc2f1182a240a69cc9af11ad34de4948a13128934d644789f291b727f446d4d3393e627d44a44d318e623342697c161081d34b633e804c91bb280446e4d2b8eda1b12694ccaf0951349e27385fe9a4b0aec183842f0711348e418882b144a0ffc51f4d2185760c1a68fc9f718ca1baa68ec2b7067e0c1a484c8911211346e33984e50c0134661f78d17944a20c451e4d158c2a15f2689c9f11a23281c5024d0f8b6a20a2686cc9d1a02342e14181e09a13002c003857a9a0f159c2d54d05982a2472681c3ef1809340615b8339060d33fe2b385b10cd616a267ec009000a32b665681f299f719dc2d74cf9994628a267accf5125133be2b48cee99ef327c1634cf5912e33ce4f7881a99e3139c3004cef8c4a17ea493c895124d33ae675897c99db339c5104ceb911a33a64f8881a99cf20744f88a07123e0b2a672c2b706760c22671c8931305338666e8a2699bf15ec4dcc9b913ce260266ec861196d336e1658cd99306335e4d7892499ab2594669ca0712f933461aa8828999f315c4914ccd906e28fa665c5670b6216a43358661147e20d45174cc993de28465098a10998f1ba4662cc9513dd330e00580090d8e31bc40e4cc193e632fe4fa89e2997b19d42d74cbb82e632e6518885f196f28fc4158a3c91fb27b447e4cb58012001c1654cb3891e328a656ccad121132c623884cc995f242c4b5c89312d532b64488cab93ee207a654c47f0b32147c3744ca79162257e4f6895e8ca3194423f8598994b11dc3744ca38ace16cc2d54ca190ca28e264fc81d18db31b448f4c9d856e0cfc1844c9b873a0b1a64cc31303920b2c3778c97923a325650989be9927115c3634c918ee61dd40164c8f877a00ea646c5670b6a16a2645c6df0dba142c3c6803a990b14cc6424c898fb614cc0264c878f7a1d62642c2870099320e2808253007530be6178c81974631fe4168ba898fb1e6c5d04c7b8a0217fa63cc1f1137e284c4814c778ae217e263ac5710bf531ce228857698e311dc228844e98df26d4636ca0713e131ae0518c6981422fe2633c92f18cb279c4e24c6380d215e2617cc2f175131860ca86e098bf100c33f885a98bb01a41654c2f985e20bc2738b8e98b70fb41c44c2f985e15c461a4c5993ee1b0c62bc8911371315604d82f298a7115c2bb4c5183920bc2625c59b0af231066208986985f30ec6258c2f046208bc5448ba9105e2e3c088810f189230b435e803b0bf2313e28687509897312c3008c34989b1af43a84c4b985e08c461a8a891876312633d86790099311e35c8812988b22040014c438d7a204a620c89712f530fe37086db0e4e06d260ec003034e307261ec5710bfd30be61d8c3f185e30f4407838f101a2a242018401009a2ea44178b8f0cf2180261fcc2f187a203c1c78a8918622eac2018401009a139461a4c3d951230c45d58c3f185a30f43ac4c3f98622eac6178403071e204461e8ba9105e2e3c33d8600987b139c61a4c3b98622eaa61cc7530eb2097c280803a985f1af46178c34986f17342c74c2f951204442738759175220ac6174c35971e30ce4178ba8986320ac5d44c2f975630b63eb87d5009930ae4578c29805a309e44188a2984b1e6c375487d90fa000a611c6bd09ce1d5a610c07b183f000c60ec02d10fa27f44504c1b903a30661788c1793de30565098928981f303c4564c138b3230464c3889713de205a607c9fd12e9303623b85989817225c23e8c09937e1ba2603c4e50cf217e2602c2b907660e22601c80f17d1300624785a497ff115c5ac4bfd890a2fee270844e97f307340e78bf7800600fc4408a01115d2fd6457803e97e7223c5044bf1888610fc3a84bef89961324281856097db0d1c07c4beb815a16aa5f4c1db0e092f9e235858e97cb02142c74be3863a206a5f0c08505cd2f7e0d886de97bb0ca45834bdb97b22c1c1948ae697b30c5c18e8aea97af04ac08980410075) (ReplayFast.packedGroup 6 0x11c42c786e1099a021439481b49d6b2a7c74e8e851c7a180c0228043008200c4350885910aa21744328683153629d42b485ed0bde3ad4536831d103627c44468a051d7620c453882b9071e204c35e82349d772a7c53a8031005e29a41e483a31d73212441688310eb62a545388751101e0e2275ac63d1d3a217454d886514ea180c3508a891d0a390c5318041008a1a0c2f788591d6a2a7c018802f067a3ae275aca9f150200c4017881713de225c4c38eb51d730f246a88eb7906229c275ac2b7060e3ace048859a9d6332dc4d24eaf83920bd2756ca891cea29e2755ca1313bd3aa63f087509d4f0ae41c44ea590562a8a751c3cb072210ea750c05b00b20c3c18b832314d2298c2db8e9f810a03ea742ce851d3b2a8c74dc82b153d3a661cb8a709d2f34444d34e9590520d1443b4e9380b601640568e91869603e2747c71b14c93a362c384c49d171e6c3744e8988c61312743c3cb05e138a623b8e289cff01a473f4893912626b2742c02f006619ac33a86369d0702b46834e8186c602141b44e7f88a2163a73ec1a50d8939ee02180310d7a1d6440982bb046539e63ad86c29cef1ba464a897a994f329c01f4e759cca39ce6a288169ce3017c02c8e6f891e1c642df84ca9cdb16fc4144e6b82e61a5a734c0790595399e0e486ea9ccb151c34a492d93ea24b2731ca17138727d44e14e61834a0b1c6678c929cbf016c02c80ad068603e272ec0791b61396602d8059061e0cbc72c4e5b8d721d4272cca63015a03e272bc02f015a022a72ac11d0d2d394e0e686ea9127382444989e89ca311dc67c4e4f806206d2726c98f135e24c2725c47d08ae39262cc8c410aed391e2248443098d391602d8059061e0cd407c8a629b6336c440d4e43866a05cc40d86971a8b35144f94ccb999615e2720c29703e938fe23b84c49c7b00cc01786a10c7538ee19b881c9c73016c02c8041016602e419e80fa9c6f166c71accb713dd38ce020802f022938c604d859a9c5f25ec04d8e2d912e261c2cd4e259c4a0b22715c2970fdd38a63cc86e89c4f017402c83491b4d389665b891c9c4711dc2634e2186920c2270fcd8b192538760b4869a9c3728c45484e19905a2a526dec05d00b20c3c1918dbc9c2f362c3624e15903e31bc362494f866a207244ac895129d384e64e8a6c9c23208410f4bf397e626da707c8611545383619f82b705c5382e2a387ec9c13151c3fa4e0780ba01641a4821e9c0b017402c81db0429380e3cc86ea9c03115436141eb83d6032a6ffc09b1bfb0f341794dfb81160ba26fcc0b10b5d37de30184510b2137d60e486ee982f207460b82f29be71d9c22c86c29be324a450988ce9bdf185454f4ded9482286c027806d00ee307a65fccbf11a537ae2df85b514f2115c53e4de98eba1b0a622c16d00ea0322440c00311f628044404883910631126b7c7990fd235bc42d4de782e230ae615803e9bcb0e8c54f4de386460bd26f0c09b0b39377e02f805d006600c43e287951015377612382410849376e04d82f49bb311f42a38dd78fda277c604ca13181137561eb80a305e5374e0b583d7084537461aa821e9b9f01d41644dcd80f215ea6e5c7991b9306f43754dc786520e4c1634dc58eba36e2450c8a10059370e0d28c929b832a546dfc82d153d36f610e81db14d936ee03c85789b73115c3614db79b161b0a6dac32f103521fe66f86c290fb21fc43e4db388fa16626d8c9f919c615e26d7c079059136b622b86c3137215da68dc56d1a350f0e66786c487830f0c01a83c09b5715a42fd4da98682369e0ed821c9b4b141c28186da9b470d041824d81892e36026d0c56f092a367c38085af0f921f1c057804c9b3f12546cec7011b371c143e481de9b331acc36f4d978656005c0674d95971a16d45bd4d9386b2061407c4d91891a1c026c7cccd123d341e2db8d069b1b0ca440d4d8b98de205a6c4c2a9043d25f64be888d13e2205a6c3cd35102d36163fb870092d3279c4b44d8393ee205a6c0c7c70e0135fe3ad86da9afb18fc34b4d7788ee1c2268cc5670b56345e21e858e9a1b334c4f84cfd837a0c2267cc897130e1662676c5c3105133365038904931727d44c54ccb9882166265bca13130d28ee12d82e694530a5c0fb4a1f992a26ca061c091018628ec514809b1446287c19783351442289c6b08cb6943f28a404d8a23018628ec0488009000e33b46868a1e994322cc4ec893e946b06c439186dc946311f43744a1f856e0c1c186833b037a33f450f4a2d8d6a204a514c0c314760244514830f065e0c8c19a8a211446289c6aa8d01144a34646664a29818628ec40d8a2d0122030c51d8cf9144e28c451f8d190012001c4f8888d123e0b2c5108d011452288a518c009000e20d4517881b0ada27c4446891f059635f45104a29903628b467c8a270016002400389f113ee2234448891f12fa25a4165857b144228ac2b38ccb146235f451f8d17146a28a46504d179aee330c50f8a33069a06c46bc8d169afb20dc4198a25146e35c615c8c4299f3206c0058007000a27c44fc888d112625f446b857b019e28ac0b98ccb146128a66b88a2919f1266e4fe899a9af70a9421d4d71801600146b84a298016001423b848f094a28a268ac00b000e34526bcc2b907660b8a6bbc1c919f9348e1a682af087532ee3598702916f268c445c03f1116)) (q (ReplayFast.packedGroup 6 0x6947ac8e7c9eb705742d748ad93fa22b27accccf058d3d5e5cc85cb16ad3d563748a1f0d853d4e18e82f29ea3216c1f7887a93ab27f44ea4f4f83420e7c1634f4d807e029445989d911993d2e2bb89b90d8d3d2605c80f89e8f319c1784f4588ae128c66a85769e8721747524f41837a1bba79fc2970fe9383e4158e0e9de720ac779474d80be016423b847d0e99383e7078a7485bf0b7c36f49b793ea11444db86c29e7b11942664f3b85760c32658c5cb196135766ae857692ff27d44bf4f3993721b0a79bc9f5136d3cd62b888129e6720dc55148d393ea234a798c4450c013cbe4308a749e5b217c7524d178112345a4b3c9f512cd223e2d9888e9e573bc474e4f298f56399a499c9511265331e18e8cc710353c9e35a86da9e4b11dc791ccc7102d38f635e8e3c9de33bc454f4f21902a21c278fc041005e044a78ec6b31e313c6e24a8df89e330adc4094f178eda36e278ac2bb10253c4e3cc87529e23115c2be4f0f87960bca786c9e7138a1ba2785c35908753c2622b8a8c9e0f0f2c2114f058a8e05cc34e4f03834a0b2a780c47d1dff16643748efd98ca263277dc46309993be615e88129def3ba44a54ea180be01743ad876510161ef454a4e599d4239645364ef58e1a1c0a779caa31de3223475b4cb18e4a32c2777c4511dc53bb62cc8eeb9c6a207a658c05f00b232c2774c9e713c93b9e23e8ee58a8e128a771c8171dc334342bb4edf8c7e3b7623e8edb9cca3ac42cc4ed98ace169266bc6b303621c4436f49839306335c1644ed78f9e370276ac09b063638c41ec8e4d05e53b4e60a897a9da30bcc63582f0916322c401f4e1b8f321f1470d4ec381363a1623e859c9a27344c40b4d459cca351440f4dbd866e36f45324e458d3a26b64d789ac911b2a7c4468ec2911f159c600488d953e18e44468a9f0ae21a7c409837f1d09223635e8e188e9b131453c46398d3e00cc0178639111a2174430885f10b629d431b863b1b8215a454f869f0c0600cc018874d070e203c15d82b914da3b2453483110eb61e5c1d1846b10922824447892105920b1c03481950b1e208436f474d8e9a1d247648812911b1a7c4468e45153d3b3e447806912420b22719c75d0d89225e4178a9e911b18e434f885b112e0e2471985f11119225e54d82b914d2225c4338a9f14ea0e8c7618e19057229a415d8a6d062e1a7c3018ec90eb62064766cd131091225e54d869f112e216a765c4630e653b2640884e718460e0c3004897857229a415d8a6d062e204440787990d3e00cc018802f0c7618dc6e087cf09ce2a443008819070627bc61188970f2e26fc2358ec7994a113a75ac46b0db61bdc22746398d3e00cc018802f153e18e440882b906f20f2443386371d0b18042738e188c731a7c0198031005e18e41e4886510ce18ec31b85691d6918e674288630d3e216c762888d006600bc2b886389d8b2a7c3128ec3905e2a12760c76d0d853a1634f8033005e18ec31b85691d0a217475ac85b111b204c02280430d762232742c3b3153e21ec34f8e45999a216a71ec4e70ea133363df8e18911b1af43ee469f808238f47428e9d0d3e2a6c4468a6d199a3ae442c80b31a3933364468a6d1c8a3a740198031005e0f246668a711aa217bc3508636999b20c454f488d9c8a38f434f8a9b1d6a2a6474e8e85150218f4301804500821a8442c885515121a0c2f685ef14ea223466689a5112e261c75c8e3114c53ae602d805906ae173c74f4ccd80b6016434a86970a8e05cc53c8a630b960d5c74f488d94ea2a7c02f805b00b200c40178a6907920e8c1888ccd1d72280c5028a09112e22344478987134e248434a86970592151c0b9806914f2298c2e584cb01e611dc048859e9d7f06543624ccd87460c4475f8a65052e3334163891d123e225c4468987120a251c0f8841d05de166a75fc7270e361cc45468a9114f21db423e884919f2280a666c1a5199a2a3453c870d1522072475ec47d0b3222464c68891138a1bba666c7190e4a2a4454681c90eda069442481f1199a281275dc1731c623ab675886969c8b3a7434f8e3990c22a6a34fce9d1d0a010471c8a751c8a1a7c7568a6d01663582756ce8515021a7c531881713de225c4c38e8d8c7a38c234fce451c7229d475a8a991c7a18f4301805b00b202141a780fb0d3e17347564e458d4238e453a8e9d0c06205c4f8888d1d7627cc44789a9123e27bc44b89871d0a2a0475a8a990c7a01140208a890d0639d434b85ef14f239145368e85150238f431e805f00b601642cd85991c62024423b8a630b9a3a340794e45953e29a44188a711c8a0d0c5318d510722166c05e82c89c8b0fd402e805b006200bc722843a9d7729a440b89ef112e261c71c8a751d0a2a0474e863d00ba016c0228041006200bc187831714da1a8442c8683087617bc722c3c71d66349271ccebb140a22344f88e391b1a29a271ccebb140a22344f88e851d6a2a6474e8e3d0c7a180c7228665151239d4721881b14f2298c2e68e389c8b3aec502888d13e23a1471e8033005e18dc34f881b1c730cd47228a63010a38e275dce9d0c062a7c4188a711d6a2a6471e863d00b60164018882d105e2a5454286650ad22a2473a8e4314f2298c2e68ebb10920e441d18a69010a0ae407d858f05d20d4c23881b69d77173402f805900621d6c3b68a8d0d6a) (ReplayFast.packedGroup 6 0x31742e98fb39f662dea7f5cf950172057c0ab8feb10b60e2c5b887cf04693e062eb88289bc73dec5b7821101223e54585886110ca2ddc5ba8b790eda205c4f889ef140e284c4da89290d8a065410b821f037a007c6f18ab084232fbc2ca871d0e621cbc5b88b751f0208447ed8feb16f53f6e5bb87a1102e3f6c7da4feb96ee3e545bc80b90eda205c0af8fb51fbf1e6442d4f818e622ddc38e8b710e5e2dd40488f9516162fbc2ca841306da079c53d8a4f1f1a2dec4338b7916da1db440b89f113ee27bc50389e7142626d44f289290d8a06546bc8aef062e0bd417981bd039e085400f80b7027e3f947c04fb396ee2db43248faf9c6e205a5f7cf9516162da45f78b71091e1c742b78faf0d663f1c736870515de2ddc0de81d9062e3e7653e881913de284c49482f501223e727d7cb6917de2dc4247856f14fa3ebc1528fb31f3b16bc7ef8f9d16f53f7e42a8d2c9f673ebc21982a516d22fbc5b8871d091e3e5458580911f662ddc7ef8ab1064620644f78a13125202c40ab8389101e1c147f4c1bd05e93f7e53e85c1003e02ac265804d0a4e3f5e2b785a49f8308d41c54faf9f5e3dea7d9c71d1cd93ebe5b78b6917de2dc438e848f1f2a2c2c53e886116ee3ebc5588323103227c45038a051f823ecc40788110e0221542d74fc190ca2dd45bc876d1f2a3f047dd843b10aa0e447c14faf8e3a123c2e0801f043a07642b78d2d10aa16925f7cb6917de3ebc7eb8f7b054a29f42b78d2d10aa121c2d74fd78e523f1c5778f95161639b45bb8317103227c4503891f1fbe3f5c7bd4fe790662dca7ebcab10e5239b45bb8f9516163f1c5778317103227bc509892913ee279c4e289f1140e247c209836d14f6293c53e884b10ca219c5ba8fd71f8a06f417a82f1012e1bac7f2c7a30f4a3f8e01f8ca107c93f5e7eb843b101e20447d48465090e0e2c36d844f04a61d2c7f0c5010f253f7e2e0801f01ee03e403484390596065410f4c0f981e00fa7eec6c51fb71db45bc4d2d98be34b442d4f9d94fa3e7441a804d0cee2daa7ecc24f03753ece7d98b789faf0e247d4843a9fab121c2d54fd385720e1a7e8c73110512fbe5b48bef1f5d3f2e45188f1192206ac03a82ca97df1ca47368b7717de2dec7ca8b0b1f8e2bbc0488fcb15620c5440c89f113ee27bc4fc8a0713ce284c4d7891f13ca24a446b82f5037a3f147e88b75055e087421d801502ca03327e8c7a11f8210ec058828b02ae1fbc1c4875b101e3f327e5cfc715de1ca42e0801f10522ddc62ec317103227c44f78a071426247c49482f5037a087410d8439032a317407d4bef9f2a2c2c7e38aef0e520244372886110ce21945bb8b7516f20c5c40c89f113ee27bc50389e71426247c4f2892905ea06f45f78fc11f963f1421d80b105160a940248c5f0fde1f743ad8fcf8d6a3f3623286da9f8b0e442198fc49f971e6462f80b097df2dd453e80ab0b82007c5f7821d10b60a2c3cc8c2d0fde3f263af8b729f8f06c46bc4bef8cfa168c5f74fc5858e3f0e0ca82169f8305440584faf96de3ebc7bd4fbf89ce17e27dec4870b493ebe7ca8b0b1efa2ddc5b4849b082621945ba8b790eda3ebc5588323103227c44fb8a0713ce26d44f289c50d8a06547dd87990fde1bac1458265037a3dfc10b4fbb96f2317c7dc4faf90ca2dd45bc876d003e3ebc40b8fb593e227dc50389e7136a27944e286c50fde1bac0ca8fb49f7329f4416882f16e62dac6168fb78cea216a7dac28b037a08527d9c82d105e2dcc5b586bd1f6315b44094faf8f32216c33a8fad905e2daa7d5c8cf01993e7e22884771f3d3ea60a78129030d3e9e66288169f4b20b45b94fa38d861fb47d0c4511f3f14e42624f959f2a3df45bb4eab8fda26fe75589be9f3b19cc41a8b6a9f2b0d0415d830503b62dc47ca8b6914fa075c6aa80af009a06f440b89f713ce27147ce8b7b0dd60d0415d83050ade076c5b887ab18862dca7cec67d1c053e6e4f38799138a1bc27cacf9516f60d0415d830503b62dc40de8d550122205c4fb89ef13ce284c4e289871f32380e701885a9f3318f42cd4f95902e0aec1a08d55060a3e540ed8b710f422dd4048886f16da27bc50989871f2f19242cd4f9586820aec18281db16e20aec1828f93837a347c40b4f919a2227827c7c46f0db53e364158b789f170e3c1c3812d18713e26187831715de3e1e1d9843a9ad72b440ec8b71103e27dc4f389c5037a35ac6ab8b7a9ad72b440ec8b71103e27cc4fa89a913ee279c4e281bd1ad635645b44f85807e22b444c4d6b850a0a0c42d866b16da19d45b5863d1cca18245bc47918f1a35aa3c7c78f00721e427c1ca7d109220bc418882d0c062dac5928b731f0604446164f8389ce17f27c0c76d0fda1fbc362853f04820a6401f88ad12293dfe59e8b7910ca2dd43cc8b5314f6293c7bf8ad10e3a1ca45b88b6f0eda1b1437487ed0fde144c1208299090224544adc9fd12b53dfe3cc81c916e21c3c5b7876d0fde07a43624f7d90c23dee5bc8f7990562dea206c1db0609102e206804708153dde23e88171c6a167a7bac3fd19093dce323869b1ee3144c2cc4427885e109c1824f6f8a8e1e6c3af87ec9edb206466286ee9ed70b9c171813701153da61f980a9060d3d9e598839716913d9618c8f63879a0bc27b0c3191e8f07247a386e89ebf159c2da858c9ebb))) (q (q (ReplayFast.packedGroup 6 0x216c31e8e750d3618240b28b6b18920a947c48d6b1d1923d67ca8b0b1efa2ddc1088b5316da205c4f989f5135227dc4f389c513ca27c4503891f0a8e079c53d8a2b14fa38dc42d87990fda1fcc3af876d0eea1dcc1458b7316de1f3c6168fc716e22bbc72983171f060e4416382c9035623d44d088a9005a186c7d1c11d0d393e0e2b7843b02f605442f085a89c6f18f433a8e751a5b18245b54cbb93ca279c4d54ca181360c5417a8e4d0b3d28166888988915f06f421bc09105e9084e650803e84233dec108830f1f2a2c2c1ad8b77069a2bbc40c89ef142624a41ac8ab1086e026c17982f504262dbc4c3841306da21944338b7516f22db4457881913de284c494809b05e60bd413681bd16de1ca44fb89e713ca27c45038a0503ce32ec5b886b30e0621543e78fc91f0532ee40c89ef142624a404d82f305ea09b44c389f713ce27144f289f1140e247c50281e71ca638c44258a7b145618f4325885b07ca3e0c49d8a011f4522be4328b75109606f4394841314f6293c3cc8fed19762dc221bc21106b62ddc1ac8ab11f2a2c2c1a68aef086e0c3c1098b6f16d238dc0f38d2d16e222bc7bd4fbb9f460a6450089169f7327bc509892913ee279c4e282f50de202447cec4770b5922be209886510ce2dd45bc88af16d934b6394848f0d6615bc38281bd03b23e72457c81913ee279c4e289e513e2281c48f8a0514f628ac5278a7d1ca6347c0de81cf1a5a21547c187750ebe2dcc616813f1f4628044578917007e0a6429f87f29f471dd47e54f8394f628ac7c14d2d94fa34b4746c28904623e9268fcd1f103138de7bd88518f323eea109c211061e0d6c5bb8f9516160d34577881913de284c4c3892913ee279c4f289f1140e28141ac8ab103ce084c71b809b05ea0bcc13688511ef6104c53d8a2b10ca219c7468b7516f22db442a876d1f071fbc3f68f830a8a0eac1d48c27853200b4613891690a306f404d87991d1a2dec428859f08ee1b9c7e24e8d9d1a216a71bce371eff2dd44328f7a92af27b44ab4e3796d208447bd8de3861e0d6c5bb8f9516160d34577881913de284c49489f713ce27944f88a07140a104c0f38a7b1456219c5bc8b6d0eda3eec3cc88551f061fbc3f683ab07521514451c02d1146280448b8299136b099c13282f084270844187835b16ee3e54585881913de284c4c3892913ee279c4e289e513e2281c4da835915620db438e872f04262dc45ba8de301360bd41798f7f16f6213c71b4f7f8b2a104c53d8a4f1096219c7f68b790bba1ba43b684771f45378e397821106b6378c7bf88709f6708c41c34f7f96d21c745b88211061e0d6c5bb8f95161620644fb89e7138a27944f88a07136a126c2098a7d1f6634b43cc86eb039e3dfa7d9cb7916d2011c7dc4de390ce3dea6b7c97712ab28044aa4c918256023a5f7c01f01e1235e0b2843a84233dec7ca8b0b17de08446b78de316de0a9415484331fb63df45bb8595102e27e44d788d713de284c4c3892913ee279c4e289e513e2281c48f8fc715de0c5c1578b7508720a2c209836d14f628ac527884b10ce2de45b68feb1562177404d82f505e609b47f78fb302de05a41f2893b128228044d088a3116a324401f87ef0a2e1fd27f7c1bd10963f6c394836d14f6293c7f78b711fe312243824fef9fda1fcc374853908ee132a7f6cfe50dce05342cf4feb95de1ca453e801f01e201a41658195043607942328489011e131c38080370a5215827edc80f0d6a08d41c34de39ade0abc5ba82a505163df45bb88171bc63dea7d6c01f0bae03e26f1c9f713ce279453e8b790eda1fbc3cc885b18923eb26b7cf9516162fbc6b787291f8e2bbc7ed8391086a378a7eecd0505e93f6e7ca8b0b1ade3f1c577872917de29ec5158a7d087605947be8b77062e205c4f889ef13f2281c50989af123e24a446b8fb3043e08740ca81af037a0b1c16582f50246026c0508ab100fe0604461803b13da13a4452802d07522de27e2c70716e135be7ca8b0b17de2dbc6b78fdb07220ecc21a8aef1bc72de46f18b771f12205c4f889ef140e284c48f8929058e3f140ca81bd043e0bd400f809b15613f6e5b78d6f1f2a2c2c5f7843b02ca3df45bb881713f226bc46b8fb3043e06547bd89f1140e26d44328fdd16e935be7ca8b0b093629ec5158a7d0e621cbc5bb8b75102e27c450389b5140a247c6b7839107660edc21a83b515de2de47c4803b0eda0b2416384e90d8621240d381251f6b00b445289ed12ae116a6b7cf9516162fbc3988b77102e27e44d788d70e5e2dd438e8b71093610ec0b28fb31ade3f6c5bd4d6f887605944338b791ade2db27d9c015003e2ac404d8323019935be4f88a07136a1db436281950d8627cc4fa89a913ee279c4f28a7b145629f410a8fb50f3235bc42d87f50c7a151434b845b0c3618244ab8b6b13da3124452827d005a0e1c0d382b915dd317600f84cc84233e5458582111f8e2bbc394809117de16547f582a5055210cc05c80b502ae057c00f8f8116ee31742e986b708ca3ecc42d838b046a1d2436d4feb9f2a2c2c1088fc715de1ca40488bef0b2a3df45bb8317103227c44f78a071426247c49482f5037a08747e2801f0876054405b4de390c23de2108cde3054a0aa42198bef0b2a3e5405c8157180a2bbc05a801f055e2dd45b7821101222c2c7c08b771fd6) (ReplayFast.packedGroup 6 0x11440ca8d98a12b14ec61550938e3e1b72848c297064a1072847c70d0e4a2d72846c6b30e1a1c02845cb6721130a5c70450878ad611ac22750858d661b6a841c28d0fe542064078306a0ff151c253507d80ae014c34d4a85950a013283dc297132541e622e80038006256208dc14100ca046c0825077907a2e72465c8cb116141d60ba90739112239a838c61320df11642bb506d96da41ae5b5863f16d141a6834833306522b1a834cacd065a2baa833d06706420cb45735067958e0c5c5644a078726281a832c837106a2ca2329d06520ce2e3c3298b7ea0cf190c3248b7ca0cb2eac5c6863f1739418e1168754a0c310f42d5505f8cfa19fc026505d8a4e14c4265505b889216aa82cc5450a7e30aa82bc82d20ab166c55e809b162d414e4168b84a0a3021c1df82e4a09f026c2cf504d887e17fa825cb170eca2c4a824cbab0c122e72823c155030d41164948750a087012c29690418eb226bc119503f8e2a1c0281ec831105a2cc281dc5310a5a113a2b1c5270ac540e655f8f3f154940de4179035905a2e52819c3d307c22c1a816d02d20632f243b28bb6a05f056c089502d8d862eda815c7650d85403e8078bc30eca2ec25ebc6b51ffe2f5a814c547002e129a813cae5178237d458f50258d0214d4343804702be1f8437b85aaa04714d43f08685808e1a22340c68500921a02810c7fb10021d4280fc83110562ce280ec56b1885406e0af80b2a033166c80bce4d05e940560af80b8a0271aec3804c7d98fa2e8a012c059004940468088ac906362a92808c33106322aa2807c75f0eda2eba5ebc5690d6a11ac27385910ea226bc2ff878717ad403655a809b161d402e2c781390b113ffe34f862b1ffd4026417900790622ca2802c43f08ce400e3a889af0f2d40060d28c9a9fff17b431689af00753fce17382e51e37096c0db4da1914205044564d9f8b96284e38c8828940f0c94500c1a5058d27fe1e68319083927f635a856908d627b6273844e93cf172c4ecc725105126be3a882530eb126860b983310849265612781b493270f3418c81c905e2263e69b841c92e70c640e481f51c62006a4b7c1a30d89254635d8da092871aec6cf49358ade3c6a48dc2751fe5006e028801a8033014400c401d80a2007200dc00d003500660068018803b003400e402d928600b2001c9430005244e4a1891a91ef250c47b49019286240244fc943113d00fe4d0803e914f2764453488993b22222443c9d9110d22164f6888491e727b447948cb93da232a461c9ed118522764f6889c907f280441f490f9402265247cca0112dd23c6500890e91db280447848c194022302475c9fd11f1231e4fe88c69173281c45c4067940e019a474ca07132523665038934916b284c45a48ab942622aa459c951116522f64a888d8917726bc4c7419393ce064a41fc9ff107d14864b9852084e7244c139419391da064a45cc8eb032522d6474819280cf22ec03348b3917a019a455c8b900cd00fe45a803e914f22cc01f402d915600b2452c8a500592226453802c800722240014887910e000a442c8850005305e1918c169fcb1e847f24eb58d763ad2635c00f18d52fe60088bf89ffb0cbc72e49c58d6a2712622c32718893fee3cd8a309a4b0ffc6924fad86be3eb27b4c3431ed1029e00780a6853b015414e4c878d72321a14dc055053505d6029817482ef014c0bb407f800e01fa14cc055053106a600481a8835700240d540a5801e02920e9c01103a5074600881d083ab00440ea448180261202241c01309051176005845c88b7002c22d454980ae152200dc0050035006600280188a97015c2a5401d800a007203ec00700f93fe63928e6c9fef0d446bc4ff380ba3fca7e3c34d1f8d3a4e2e18e929c4f1c6c713456380be158a2b2c05f0ac9157602f855c8ac3017c2b0455f80be157a158c05d05610ad602e82b48317016c0c5418d80b606320c3c05b030d0ace02e82b28313016c0c44fa980b63ea27fac7271051305e04d8c169fe709341594fef857610327f6c173064e107a7f5c13b0c763f8e01c83c89fb7007c07c4fcb8a9a13127e4c4970e113f1627287509f77139435c87d10ea13ee67188ab09f2b139429b421184220fbc7bd4f8983fa131a7c1cfa516f13dfe00f80fa9efb06f423b87049c6f06bc10f49f5858e24864fa89209397281c4e54de38dc627ce0ca8cf693cb07e438149c58f0e1d4427e86da930f056c1c449298f061e1401d48ad915a00fa48fc253046908461088f7e88bf117c25448f584e209bc17842119f1a0842428c07507560b22108cf7d16ee08445a988f506b22ac47ca8b0b069a2bbc6da89ef1426261c49489f313ea26a4187841306da29ec5278b7b10ce2db42a3885116d2026c17982f504da247c32586471fc5247e34d859f02d211e47f1485184222d4c4338b6d0a8e23d41ac8f7d0bc22de45bb8ab11f2a2c2c1a68aef1b6a27dc4f389c513ca27c4503891f061e104c0f38a7b1456378c4288e370fe61fb442d82450ebe2dcc3e78b711f72394c0e78fba9d1b125438048f591ea2de26b5c4950e1123d647a8f78915300b44d088a8985b361c4f148f59efa2ddc1088b5310ce2de45b6881713ee279c4f289c511ea2da461685470f321fb43af8b730f9e28c45b84c2d9f2a2c2c7be8b7704222d4c40b89f313ea26a42a381e714fa)) (q (ReplayFast.packedGroup 6 0xf2c927c63d10b5435e1e890d6a49b1e9c32b8852823f108c08f841ca49713bc2788576a493491c20f8121023a15e2923c127024615e2922c5c10b51490e1bb8232a4830a3c47a87eea47f18fc732523d8a8e1a7291dc1d707e20c2a91cc073059148de1188752a46b0f6417852338aea0b2a918c7bd21fd48be0d28e14a45b05840ad838aa45702440b280f0a45325ac4a650f7834a43dc16552278436087c13b82b2a44b0a5c0f85223839207c2910c3a31cc128061d18a00a43f208435849ff852e27fa90ec0791c4a38c290dc0fb01ee05440c4509988ae4264732521982e636ec90bcd670d2d485622b81a51e95484e0b9921187461a7474b8848a41f116460f4c419c6231046dd520d8fa24102905c155031148263bc9207874a2122902c1a70d89480e3c487870075480604282e48f2b00dc01a8794912322442ce51ff9472129a8fec1c9013611f400b8de1131a264448488bd126607d4066841905ed47ee23f8bf6a3f3043c2ff51f780f2260c2bd51f58c8e413a8f9c09b158947c61c48251071d47be73e8f5d039226cc1d18c95182a1bac17a82f102923f928f6c39720f509ae3f68cc1103106461358191044d247e753838d04fe247a8f5c1b10db947a614b87f2a3bf06948ef51b7901a46dc36151e79c56479669e89e0a3c70e9c0b68424a3c30bcc8e183d71159477e79b86c4a3bb15a48d3862523b744ac69351d9867e327418283fd0165475e1ff8386a3ab06c43c4878705c60b9c09b803aa3a720c46178b2a983b067c60e51d1880e02ca861c6b92185473e19f8304a38b004c61491c4a39b0e7430790eca3970d3c6bc51c98cfa1f6442d51c782ae02c28e2c51b029a2fd28e1c2f304da0bd28e0c1db0692086a8dfc06b059127d61d1832713e9323e8288c8ea37b1ca48ddc01f099141064079040a3731ef438151b788a216228dac86f169d31b603c8db518da0b228d9c09123633bac2cd51af80e622128d6c0cd235722f44c851a98eda1fb285dc343217536be1938daea34f15a4312858ca34b11143a84e33834a38ca8d1c66d0cd201328d0cee90fd9467e0d281f2a33b015c02a87f2a1d343a40d28a8aa337114c251519993c21fb28cbc013001e16728cac8ad2327226400d5191805a25e2893c6b3224d463e2e286250ad2443a600c5b9180146363898828a31709a413781f4a3130cc40b98422a30f15b42e090aea30b070c3755145a28a1d4a8c1d12b0b2144663879118a3030db480f917ca2ff21ac5e7517d906e2f528bdc157022545e644e88a4a2ef10948bac895136145568aa84a2a2e71a540a2869ca2e3151427b87eca2df0654871516d8eae1d441408232a2d705c40928696a2d311c48b1516780d216428b2c46b0b21458e2b385b30b1145862db858ca26344c40bb515f8bae27628aec7730fd9456e2a38acea2b3357c16451578ace15a4329505980ae41628aaccb712c543c619390f0a2a71c646a64a138bae284a748c0ad0b863a428a8c3d321230e4c848514f8a4a15828a6c477089d452e2e5910ea26b44d42fc51498f021b6a8a3c8c300fd45164ca86dca287185c8a0c07b0af141ce34b8695028205d42a29072a27f0e4c7f6513d8a8e3994090869aa277150c3b087ec9aef06f46bb5139802e129289bd12b0bfd44d60ad85fea26705d4898c8a711cd44be34d84f10d2d44b60ee8708a25704ac044507f8026003483f8a4c9837072460d5129887e17e2893c70f1a9944968608bf49b9f11142d740a7a20a029a1cdc39b1b9d448e0cb8bf6a24307b4378511f8032129a88ec7a92105446e3bc896ea19f0e5c0b9841e8f6f29a4026476b903627e44d689f7121227c4669861517ea22b401f90fd185224544ed80010ee61dac27984f7053a1edc34e857d215a433a696c6151a5944663598d62828f159c2c74065828e019408351178292050c0665115829a191c5fa49978c4222244cb4c9f993e0b22854c6192151341e2db8d06a22701842cd4d738a761a6a683c0ad1ae6341a061c007000a030c0655111901e1c0a887c4710b110e661638399221b065c60f510b88d61622884c1430d2d441e0ba8f72a20b01cc2bc51038a3a1662880c8ad17ea43046d8857708b222840388882a1ff1c546a650fd97ea43046d8806d110543ee63e8ba4a1f343046dd50f7924a34e4671892312d201e400b845718a6365c34984a8a1eb24140f850f3803607ca878c39321b143be5a883cd163d43b64c18578a1d7170424785aaa1d3014402a81f6a1cf09a413781f0a1cb01cc6d840a785e623d446580a6a1c7114437050e194da298c7498a80a1bf16fc26650dd8fde1fb41469058a1b73ba44c050d980f23fb46a182c8a1af0e4c86ac16b083d434e03d82c8a1a3005c0fa50cf818a07d2866c6b50f121b82865c01709514326359870b0db9431e3b785450fd943160d28cf6a1871ef438050c18c2e184c61450bf865a0e6285ec07919b636ea85dc0ad01e942e60488c8ca16f1df401689d2a16b069473f50b3893a1a5273fcd3d1a821b1c73f82caa163159c2db90af815a16a2856c1c703862fda855c6072153150434a50a7865a206a852c6df0db609740da50a3852e1072850c0ad060d0e661cc81a1058d427e4ad8952a13b0a5c4d0509b9786151c5af508f8e1a1c7c8478547177542666b385769ca3206c72889eea12f) (ReplayFast.packedGroup 6 0x145428f87eca7a708cc3ac53d1803a033a5f4c71117d14f3e14b8424a79b110440953cb87b231529e4c07914c54f1e60a8c54a78b1d7470b53c3812e05a406653c18c0a2a129dfc7e708414ef66ab8aa2a777091420e53b9861a081418353b7902e31bc36353b580be016423884c6a767151c53c4fa79f4e3fea9d8c69308494ebe63289f7129d4eb622884710aee29f24bec97d0af14eae3b286c4a7530eac67b53a7901e0d0418353a5902e2a6a9d1c3a305914e864328a74a32346442a5539f92ee152a9cec0430082011430a860f15121994542539b8eda36da9bac63d0c7e4dd29ccc825043938464128e10a72f1af46e0539599c637329c9c4430b114e460f28218a71f151c22b87ed23ca1b0a9c6c6151b594e2e3df8a94a71326b473253879a7a26229c2c7990f9e1fbc3af8a94a70320542ca82ed26fe22bc2098363153e4e0474d8aa300be016c0218041008a3cac3588665270720bc54253818b2a4e0c54f8a8914fa16549bf830f00b6016402086151b6201a49c0538380b601640208085270302e407948af8b2a0bb49bf830f00860104022835306b21edc53a8de5103227bc60a89f11a82017402d8059261e0b240ca8069043222bc079537f80b601640208f48a6fb11dc861537b80ba01640ed834704394de615d901c837f0a340df81f48f530f8c3d48852a6ef32dc6d953758bf22a129b9c0850b194dc6265843d09993e1e02e805b1f0d4dbe3c384690ea214cc227536d87d24dac0958c04a6d70ce417253418e224d029b4c1a50786281a879c9ef182a0bd4050809b05e205244fb8c6512121bac23e88f523f622b40cc889921e54d9e427865a8ef720b46888cd30c2a15dc882807b0ef621229b2c3091a160c1a9b1c13901154d7617382e3026e4d729b0c2b905c64d7e1dc83bb00754d7612f803aa6b7222c4ee535986aa0d5c0104cc1852e206466087eea6af159c2da8588a6ab20ac58f53538a1a04ec01d5351857248029a7c12902294d3638b934b83b21c0a700c7771c014d2648c82989967223c659934782be02c29a2cb4f166e3d8c58e53438d720adc15c90410a0210fc22287010e12077c66b93418e2e1e5a364c4dd0ead002e00580090d914cfe244870093a735046888cd306520e8c9829105105a33dc96590d30ef7092460e84f7005a274c3bd533d903231bc6f4533b810e045299cc07b2666359c2bc533794c6013299ac31105e14c1e2a28613260d4cce0b886170d2d4cc622384c8a65f04dc044532d8f362bea995cac715f22b9c57e8aeb20f62ba2413c05d00b208644138214a6530a5461552e9834e4ba2993c2b720394c960218041008a15a42cc863f15094c8e2b58590a6430e4421252e580f205cc97280cf21f2226c00e469f902217fc34f8600a63f111421e84770d1a1a7c02080450c7a2044244849514f21a0c54085ff1e3e0de41c1837f153e0ae4346805d00b600bc408931f15323b6c30a8a7d0b22162404485cf01da10ec43d531f990e386298ec13b025e0e2a8f7c31323dd4c36407930ca6370c5c04d88511c620bcc8e1926705ea47143739170a633173404453179a7a1b0a98ac5cd01e5490e128924284af095c1595313825a044a988c24f04654c3e18b8cf6a61b1f3c384530b8d721c2276ac6491da94c2632c83dd10a54c1e3248694a60b0e8c4244c1d88b23072980d2fb25f2439c98053038b3a146c2cd52f98d8a25bc97c5301a15a2fd40f882451851439e0e390e70dd54bfe04c859b028a032297ec1ef01954bee0d192f98332307a636c32f18d93fbe1a083e91fdd4bde0cf82caa5eb0fd4979c34106154bc604d80c8a5df34342bd4cdf80f2337a976c6b90fa648da975cd3d1b714ba61d48cf6a5cf055c0594dc38e2e354a66fc45719be370a972c39f034e0b3a971c47d25c318fc2cc52df815e4b7633b85a8a5b7024418652d9874633da109c21307cd4b5e04c86550b350a4614881a303e14b56057830ca5a70eac03a82cea50307841429280a5a314e42634cfd812233f2967c1bd04354b360b980c8a597210477152c98c7e166a963c47d11214b1630a8576a58713943e08750a3831c6c8e052c18bf24afe29a8750a57b1f5433c885aa5771fec42d52b9815a355295bc0ad0b7a34fa95ac3ff10b54ace186834301654ac64df87f2a55f0a140f052ad837a0c32955c1e106194aa647d81d0a54b09b495252a7831e0b1a952c26508394a8e6698c52a54305cc721929f8d3a14542a5529d88fa152a94dc3cb083d4a6614b92978a8e1fca94ac82501e14a4e048927aa52310041c3528f873e0b1c120841ca51b01cc459523d80520e841648425024a48f414d528b8f7e21ea0a3c5b7028d4a2638b8702a50f08c41c75285a2f20062941c8f303554a0613e8752a4ff08c43ac527d850e103a6eac3111ba944360d0910ca1a70e848694d33903634cc20f527b82ca03ca93cc71b105149de1d18c6ca4eb18fc7185273874601e430a90ec9ae7191c6b9498380f2260c6dd52718eda212287bc07921ed49be17a926d982a2692935c1df0e0549a60ef8708a4cf206c71ace350b3949962b48590875f0ebc931c88912714986669857a9a0b3414164525f92660bd2884c64b22114976051859aa4b7305417a5259911224e41d64cab98ca32aa92bc1c90642347a92ac3b3070d494e2db80b0a4a3)))) (q (q (q (ReplayFast.packedGroup 6 0x1032a18c1bd285f12249fbd3971d364fdc551542d88ee123c2ce8a80a8570c6c19194299c7229d2a13c05d00b60d041f4843a9d47017402d805901f203ec0488dbf1d460bca9bfc33926fd50962b5858ca8470cac8705421802e0cc40b982970a8e1a6c4d489ab120e259c77481f721961b04704541f8d2e181479a8a84a83b4e5ca07541b8b9e463294eca41009e222c4bc929d0b31506622c8ee2a82f09141258424a82b13e4279869ca82706949db52efa5de205aa08c1271851503e2b58812a81b15c4542540b864e49caa04c5691509501e9cb8f14a80b0adc8e7540385763ec2a00c76d15321c4c75053ff866620629fec77111414fee18c81c90dd64fd64e4893324694f9e15c8f34a7b3017402c8031043208741aa81baa70b06ec10f4f2d8b6e16a2762c71b1ca3079410a468b8c923154726904e86032a7c7968e9d00b63b1402f830114fa1a2c53c85c50d6218f443393f514ea4e14728805f060229f43458a790b8a0164744468b953e1a2c75b539d8242107a6dfc06905920214534468b860229f46df85c914c61a8c9ec8e9b1546217c54d938527ea205c4f78c1513ee319434593e710b628c476b8a909b7f3a6c55188631d8a0c0453e805f00b61ac46df8855152a15ac9ce5385860229f402d8059061e0cd41948a6314d2172474f468b953e38643458a9f10c63a92345c30114fa1e642b593d908261a2c551885f1536205c9fc89f11a824e129fac30114fa2a042d893f4a7f34e5c40953f1829a2fe29c2ca9f08263b141808a7d272e010c020804510220aec15c8a6d0f6e2f641d1900522ce0b22345c7991d8a0c0453e939700be016c0208045109621cc2e386b127e21a2c2b49384a7e30c0453e8567273b3b141808a7d272e4e162c4900588d64012762c3011d8a29f29bfc3e91f0d0c0654f83011d49225e30e84530aed211e02d8059005e023c07d4421869620a2180c89701762a7c9cb886310ce217c54c8a7515364fe4180861f0c1e18749ce881713ee27bc4fd8ee9182a32dc44a937f1522211c2cd859d260611dc9f8814d028a108414b8a6527ee06f40ed8a6d063a0bda210d3850842108ca00885aa7e3212c54f868d27f6196c9c2899b10b60f2c9fe4847a6fe2a4454f889727f2217c54d88631532016c180860300be4e7435885d314f2205c4fd889513de32dc4f88d3d0c1e187430f886714ea212c05d868d272e013c50d88470f32440c42d83cb27e24fec9fe899b0cb6166423b870127fe222447381770842108ca00c397063a29c41ff8a6ca7ff0e943ba8db9083a2a34199871114c94ff654f868d009e286c47088a102ee0e9421053fb9482013c50d93f3851e4ca29f8c0a314da0ffc75b4847a6fe2a4454f889727f2217c54d88631532016c180860300be4e7435885d314f2205c4fd889513de32dc4fb89691dd2183c30e861f10ce29d442580bb0d1a4e5c0278a1b2702228445288891336227447393f10b3211dc23c93f3014605240a08a6d108e0a5c53281db27ef3b5c38448478fde211c21053f3953e1a34520804f02ee22b414793850fde216c42383cb08414fc60a585970cb614f425391e900314e063ba82950fdd4dfe54f889727f2217c54d88631532016c180860300be4e7435885d314f2205c4f78cb713ee3194307884b0d1a11f46d9859d02961ba4520804f22061e949f44e9987963a62784c1e1061534861ff8d208603225c9fc885f1536219c53a886315322a7c9fb845127e20c049f98a9086034dfc536830114ca4dec38e87111e1229e2180d37f14da016c02c82970666205c6d889f713de01a47748cb701e603ec416938501220c0454a859d08ee4c2a9bfc59500b6016402182ed17c60c749c0937f13de36c465b8069105a03cc54a80910f9e167423b930b040a077a9f8c89727f24fdc228885f1536219c53a8863153202ec54f868d009e286c35185d314f220b42298457102e2a5454689f113de27ec6698c15196e22542bc883127e229c454887cf10b60f2c1ff8a6d063a49249fd8a65052e107421183a3074a229444488c311ce01f40bb814522254fee9cb8043008201143888cd70e061edc0de9334a7f32a042de93f4a7ef217c7718a9aa7e3217c54d889708a24fc49fa93f3a7e6205a9fac05f00b62a04795866b0d614fce4f78cb713e2334c02d80590e9a15e42ce8069012203ca9f8c85f1536225c520805b00b2013c50d85bd0ba6205c5408a7913e227dc4f7847d19a6319465b85990b3a15e4048814b00c201a40788ca90dde42b45fc8a65068e29b29f7c6db0dc2083439d53ed80d203c267cc47d19f2258a9f5c0911a394fa644589a30cb53a6620e83ff1d314f8e03c82cea6cf026432c859aa4ef0d0420651038a3e440a44bd3e314c62a7c3468a41009e010c0208045112e2a144158831105a2a8c5388a950cca219c42f8a7515360cd44a7927713ee27bc5348c65182a32dc15c93e727d229b404d8e3123863154981814d116f22dc9b353e98b2a010442d87990f9e2a4437581bd01660c329f3c3cb07fe31545364a29802e0cc451453e588a21b6a796cf2d153535fe2288d7ea7b34f6453a53e39e562a0454f804300820114417882d150a2a5433093e18ada3efa78fd3970bf6204c15c8f1ea7bf06540f953dd874631b29edc2b91d6d4f6654f88671d494f5e15c82e8a7ab) (ReplayFast.packedGroup 6 0x3a8276bc8fb14f2389c37d942e9d430c049cb805f00b21c2426285dd1b82010c0ef8e7b856e15bc6234e719532010c228843f1bd2110454a8e7b03bd38e637c86f727ed389e47d8a791d362a8c76b8e389bdf3a6c5518ed711f629e438c8e3883ab23ec53c81d51d362a8c9cb8dc10f9e3a8454d8e710e322a043808def14ca389c536942b01360bd4726942c9bdf386453e832b034a0c045448def21793a8674d8aa31b821f3c70c8a7d11f629e41978e390e3a29940d2881913e235047344e39a72e4cfa70ccdc11d362a8c3e788fb14f23cac05d9397008600bc2b58463091240742c887012616022438e82b703bd377e67a82f499cb172c77d48fb83aa1afc74d8aa3006200cc47d8a9919ca2a6c6ef8a751c72299438d8a9f0f2e38649cb87cf0ea211143804e3986022a240b98547009e286c1988017052e50840fa890b1212241c69c896b1296278c06790cb094e26848c487f50fe6048c22a824b04e247126efce9b1546339471c4dbda78229f2672c30111f6205443d8dc10d7e205424d88fb19ca1cf454c8a9f0eda0c04544854701763a6c5518ddf14da50ac40d89f71dd209ac3fa82691b79377e3e793970082076c1fa92f50e12216c2d180b29b7b1cfc47d8a990eda0c04544854703aa1b9474d8aa32856206c4fb89ef13f225a460a8d39135a36f479782f49b7b0c0454484a70a3a4f0c8004ce591f62a6454f876d0d7e00c4019879706022a242a393971b7a207c4fb8ee90fda1e64380882d234a2a5247dc30115123a6c55180bb0d7e4e5c02f805d00b2010c01887c510ba2a6c4328a75153e0cd440f89f113de34f46698cb711f6299438b880b1bbe1c046a98ea108ee1b140ca821f06ca4d0c672888114f9339649e8c4693af377436248fb9d362a8c42e8a9b10ca29d419a881f13ee24244f88cd3153e075400b81f3034a29a447d8a7d106220b45388a95057215ac62348fb86022a24440c61518a5075674d8aa303aa29b4a158301151250c453c81bd272e2204384870308ee23ec38b871314ca2a6c0e081c5002e20744fb89f912d234e4253853b012603340b993a0812729040278a1b012e024c5fb493d86022a242b39325150123ee0de93971d362a8c440870908ee1c0c0ea8a6d28560c04544943114f21b9435f804f14362a642a3893d129226a44f18ce515361cf440c81e713e227dc69e8d4112d2128c22a89d7152a1d749e2826b0fea4f64120826f03a623ec47588ed185224540d4816f247a0a624ebc1bd272e220438489d70eb646924ebce9b15461cfca188a7906022a2454c8547037a4e5c440870908ee0754536942b19ca2a6c40c89ef196e1b94135826f13ae05a480091f5092a2a029ecc18f0d894006520804f1d1d275e74d8301151250c453c81d514da2a642a3893d1352278c6728a9b037a4e5c55188810e1211dca15881913ee25a4135826f1292128c22a89d714ea27c469e86bf0e061cf402e80590d3618f442d84291d7e0852797c30115122904027809701821a6c9ea8e8fa6b61eea4ebc7f515461cfc37283011512013c50d8173052a1a6c34e863d27aa216c3dd83cb13ae504420f4ce5953224f44f1943111023394a008a9e99cb3a6c55181bd272e1c0c38d8a6506022a2453c85471e7e3cba49ec301151250c453c8547037a4e5c74d8aa311021c2423b870303aa29b4a1589671a6a129c40c80171d1e2a6a440ce9b15460754536942b286229e40de86bf1e560c0454487990f8a1f3c54c8a950a8e1d743f689e31a6a220440c8a6515361c6c9ec4881802e0c045448547008601040228f3711a6259c4c58d351b8a432c40c8a7d08a22a6c9ab8a8101364b240658a8500d249920eace9b15463b5ca188a7903aa2a6c7138a65002e3a6c551886114ea0c0454481bd272e1c2438184770e262a642a384a712ce278c54f876d1e7d0756a188a79037a3cac74d8aa301760c045449397008601040178045286607544408811056e1edc04490f714fa164476b843d0e11220674d8aa3286633a40ea8045008601044408a75037a3a6c55183f5060a0ce43db94330176350449e8a71085e3a6c55183f5061a4e5c020802f07120454a0180b2927b400454f4881a86229e40ea80171d362a8ca198301151206f40b9881f13e227e44fd8d411a722254066809111020c341e583ff083e29c41cb8a9e9103010c0208045056e0aec3db8a0714e1075674d8aa328660bb40de86bf1482017402c8043008200c450d804514ca075415b82bb0f6e29c40dd8215068229d41c9881913e227ec6a08895237e4a9c952888103a1075653281bd1d362a8c0ea8a750a2b0fd46d141d5808a010c0208a6519ca1edc74d8aa3286650c453c82ed06022a240de86e51482013c50d8173103e27c44fb89f913f634f46a08ee912d234e44d68895286a0c3404880cd188a501c13681d511f623fc47588fd122a24f4a1b814d07ce00fc1c98dc70a3e146c28a84251bba128c14d9171185150de1808a89009e286c34d912f094222940d386c6a80f3a6c551943506022a240b980bb008200bc89f841f14e20e441c48115016615b4a03543586022a241e583ff227e29c2672ce9b154650cc1808a89037a339419d8091060a0f2c1fa8a75103205cc4fc89fb1a722254064841f00d20e441725433861e0cdc19a832f14ca29d453483f5056e)) (q (ReplayFast.packedGroup 6 0x87a72cc2bb2001389e02f80590122035c71f859c9c0b498c1d84d07953607545318301008601040228a9f1c4e1f8c3b6887b1f0e1edc683830f06b248bc5324d07808a010c0208f870f6e0c0471387e310f62a7c3b68a9b03aa298c74d8aa30d7e2a2402f805d00b601640278a1b20020fbc21d8391274a27c44f78d3d1a22350460a8cb710921b1430186150c32186c1d68195034a069c3618a7d1112299422888c5043e08540de8d071cb229b4702873311f617342624e59862e0bd4164806100fd341e0ea8a631a0e16dc5368e591d45400675b8a9e9f0f0c0471387e310f62a7c0ea8a631d362a8c1a78eb71e5f0fbc7c34efb88ae06542be8ea180d20baa713ca99153e389c9cb804300820114416882f152a2a1427390209c4f389c74d8aa300be01743ad87652716202a713ca9b1d362a8c4328a75102e27bc65b89f103aa298c021883114e2389c53682bb07fe3a845328333245e29a419e8307060a20b404880ad152a2a040f0937d0b393a860ea8a630d7e017402c80311d420d1c9c24e2795363a6c551886514ea205c4f88d411a2234f40ea8a6306022a2418e8e271092180c30a83ad0d8629f42288dbf0b213b5e05082f49c4f3a6c551886514ea2a6c18e82ed102e27c49cb8043074629a47508a651c4e2a443e2926a9d4334f40ea8a6300ba01641a98ebf043d39c69cb83ad1025389e0e48f6d08ee07244fb8c650dd614744f78c151d362a8c520804f0086010450d8045105e43cc17a8a8515020244708c56d1979381e669857693270d4c2e680851efd07560ea8c57141627dc4de89271d362a8c1808a89008601040228a9f102e2a6c795885d10c22a6453a876d1c0e1edc19383a3260a3d7493983ad058e0b245328a7d032a01a44c9858c9c0f4e5c0218041008a4f6c6e0c813105e50321d6c3011512010c02080450c2a1824a048a7c83ab3a6c5519397008600c40ea8a99153e370442e8a9b1c2e1d6c3b28a950f7e1d4c11983ad1d362a8c54f8dc103aa2a64432885d15364e5c7088a6914ea381c70cc2b91025384653a833525b22a7a6e0c1d515323a6c5518dc1274137be23f91f49b833a6c55181d515320eb454f8dc11c0e0c045448173272e013c0218041143601146f7881327b61edc0d281a7033e0c9c1d18e110c32186c61489171bd625244908e269c230e8c1808a890f7e4c145068a0f135a225420f83cb249e1a5a703c3011512010c02080450ace15a45408a850c7e21743048e43153537be0ea8a991d362a8c6e087bf075a4e5c02180310eb61d4c6f78a69203a0ae41194def83aa2a6474d8aa3153e217454d83011512205c4fd889513e2350419a87770ef205cc0278a1b034a0e8c428893c9bd7107c2128267053524f620f84251852099c48b829a875b075454c8e9b15462a7c42e8a7d06022a2430a81d515323a6c551804f14362a6c40b89f113f2334c4d683ad0ef21ddc4328a75104e30a44bb8c532541209e19a863980ee36c21d6c3011512205c4fc89ad13e23444669861503aa013c50d938d0d8a1b0c4248459048e20c42bc8dbb00ee30a4444897712724a841d641d583aa2a4454f876d0d861144695819506022a243f1939700be016431c8a7510f63cac4138813127a29944c9858914fa4e3453c87310999264e02e80591c2124f60d2829714d20adc15c8a6d14e20e5c4c94827888e0c040ea8a91153e1db469586c30fc618e443d8deb15023cac53a8451032a02ec02f8059008601040228def0f6e39f45328827037a24f470384c714da29e404d92c6927b114441087310e9a29e43778457138e24f453e4def902202ec02e80591bde29941aa821f042a20840de874d0dde3dac4e3893d917624f26f7c301151205cc05d805f00b20a5c1988def10460cfc2638a6d23fa29e26f7c81105c60b9c1c884251ed625242bf898b0e9a24f26f5cf2b08a20c04544805f00b237ac9ab8a7d271a29e424384c48c732a7c3b686c31a563a6c5518043008201144308a9b102e27c46888def105a21244178831152a0e441238a8514e20fbc31c8e190cea4f8270cc05b00ba3a6c55183ef087607545488a9b102e27bc65b8c1513ee3ba44f88d4108a21f8c35f805f00b22a0447d8e1914ca1cd40d284c714d229e49bf847d1bc229b270cc3011512013c0218041143601141a694270f6e4c6c5364def9d362a8c4308a9b153e1db4361845106022a2405d80430082011430186150c32182453e8a850ad216242c880691ce2177c24d8def14d2386405983231ac229b2738c02f0cea3c7c0444e1986022a2440b89f91a7227bc65b80bb00822a040598d6114da026c06486911c6137be54f881713e23504197885125d21db4361804f143600b44ac8def1c32116a6f7ca9f0eda0754548881713e2350419788511436013c974802d12b21b0c3d287a31bde116a71cc7a50531389e520804f14360c9c1d191bf10a2307a413c05d00b200bc10c88270e6229e422b8a7d0112509270cc1d515220c04544881713ee31943758ee91b721fb43f7853f04ca37be1808a89102e27c46a0807925ee27e469c8cd31482013c50d8e7d0d8a069c87c90fd113605a49e848fb88ee0c045448043008201145408599088e11149ba41d5817623ec53c8e1903aa29a46f78a9b1c4e1c7438a8a65066e20644f88d3d1c723b5c9cb87091ce2) (ReplayFast.packedGroup 6 0x10402292a1150a18fc84152a1a72e49ce2b88f18a3eb0c0454486492107207c6efd37713dd29a65328043061e0cb41998a6914ea0adc9bf8a7103c20c141fa8f3281270754546809315321c7c391870b153629946ef830f065a0cdc1908a6914c629b415b8ef3815a4d926efc09315320754546871f15361c2c548872314ca010c7798a6903c2420c8708a6d039247d40488ddea3eb07545469397247a1b842b7805b00b2204c16c82d101e1438615b80ad067a0c22841c1d5151a4e5c91e86e10ade065454d8a63002e32b40e48a6d272e3c62779c093153248f40ea8a8d0e460afc0ea8a8d272e3a4e0188e57836a1b82049c1d5151a3bcc54d87270e1a024c4a489a913c6395c91e81d5151a4e5c0188c3e9caf3cac9ab8a9114ca010c8418a6d1d260adc19f81e126ca0c1472b83cb05ca0e4487090a314e9438615b8426a1070c045448f2b26ae29f40ea8a8d0a8e4e5c520804f143607248708a63063e005c54f81ef0ee61dd430a875b1cca1a74370814502de065461481f3121625ac253847b17ea1e9484151258f4a4492870c1d5151a4e5c02d805906ae170c07d8ded14ea3cfc3ad86e105b237026f6c8611d39024e7958ef315364d5c0ea8a8d0e1a2a443938a651386024c6f68e9303920c6453a886127793a4e1878a650b2a010c53690e1056e0cc453a81e126ca395c21382e49bdb3bcc54d81d5151a1c9c38685951e564d5c0498967125a241c4698301151229f45488a650a8e47d453690e1056e0cfc74980172196114c931819503ee07cc9b28293038602446f680caa4c70adc7b551f583aa2a343868a910e4e29949cb81c923ea298c00b81f3032a497e370923d953e1d6c0f751f583aa2a343938a650e1a2a440e4805b00b20d5c2e190fd886e03e2049c92d11a629f45488a650b2a016c02c8043008200bc02287b721fa47d40e4809305ea298c04885c3011e03ca8faca65008a010c02087b721fa0c045448a6d21c201e46cb801702e6032c53a809110c20d146aa9119a30229c287ec31328453bce1808ef3102a43e63f1887a9de73bc43ad8a9f0ebe2a5424d8a9f0fc60754546939700ba016c02180310dc220ac5518ef30ea608cc1f7856f145a0ddc15c843b041a2652779d39703aa2a343708195102a017402d8043008200c401780450f9e1cec9f781b10f6e15bc42b843b07220f1c9878f1514d93bc60f78a9e98e731cc2634dc18ade204a0f7c1ef1b813a962b88a2c93ff01e418a82c88d3f0e5c4ff4585878e10ea0f7c1ef060200cc017863b008a010c0208811272e20ac416882f10622a8c54a8a8514e2139c34f85f9070621543ac41ef83aa2a340218041005e01140f7858515363cac6738ea5105e2a142b4808922c93a960ea8a8d1c1f1c9c7a14ce783aa2a34393805d00b23742457c085111b0d4c17345858b0a07bc0ea8a8d272e017402c8043005e11ac2b5888d1e5616242c885b7011206c44098f1905a63942446c56b03aa2a34235881503de0c049cb8ef30b12164444681b1010a1b7c39485de911b0754546846b0ad63bcc2c885891502161454881ef008601040178045011217340768a79093211f440b89f718ca22343918a991ff62a544fe9382911b161454881ef00ba01647a0821c8b0b07bc0ea8a8d06024e5c3888e0f1d4a11ac2b58cd70b0a2a6c7788a8119ce204c457858f0bbe4dec44682bc915f07545468711005e02242c1937b115e29b2673c30115360114021804103aa2a3466b87b7272e1c4436f81950b1216442ef806926f6339c5364ef1805e3bc42c485910b6e02226e8c1b11ba13e1e1a682e299cf0c5c673458583aa2a34795916503aa2a340178f870b9e161466b80889f0f07545468711005e3964668835f01113d0e2e78ec586be20a2707c1ef03aa2a343888489276936fe1ec9334875b376c53141ef9b7e2a6c0f78a9114ca0eb45368321103227dc63281d5151a010c0208045105a20bc6fa8a95150a11dc4fe41ef83de0eb60ea8a8d00860104022882d105e20c454a8a8514e215a415d8a2c83df36fc54d8a6503aa2a340218041008a29b4190881913e234444158aa31d8a07bc424882d105e20c454a8a8514e215a45168e0f057229d41d187b683df36fc54d8301151229b4532832110562a8c762881913ee25a477481d5151a4e5c0218041008a0eb440981df0e061c24385870f08ee20c44228a9914f229c42a38e09094e0ae40f7930f0f6d3b160ea8a8d06022a2401880330f321f3c3e28793153244649d9826a9c1f0c04544804307de077c42d931f261936fe53281d5151a32c453c8dbf14c63a9442e8861153229d41988e0e9d47497c4e44e598e1a20a2049c1c906022a242a38017120e24b44b381f503e60bd4253828d032e11ec0494e0f86022a242a38017009e286c0b982971e7e278c4f489eb120e259c4d6889503ea07dc86584a70d3a1a6c212842323c609b412384f5238936fe6df8f43153136fe022804300823ae43db85cf03aa2a346588a791e560c0454485471c1e0e8c1928f3f13c627844908d11260a0eb46df858c83ab2a7c0ea8dc1a72e010c02080451b8107560ea82b92001341e222904083ab341c74d8aa3153e21744308a9914ea1db4022804300821edc72c8a6d0d7e00c418883a3037607547ae8a6483ab341c0ea8a6300ba0164021835f1d8a))) (q (q (ReplayFast.packedGroup 6 0x2a340498a790e4220541808870875b0eb42ee8a9b19ce29943b5833314e91dae67e80910bba2a6c6738a6514362a043b58fae99fb177454d83ad19ce29941908a6d26fe29c46b08f3299cf0eb4187809314f20754546805d00b206c4394821e9437177454d83ad012629e4190833714da298c2e08e5e8ed7177454d83ad012629e40ea8a8d06022a240218041008a18fc5428a9f03de1d6c3b5872914ca0c847388a6c8ed7177454d83ad03aa2a349cb91eb14ca0c849508a6c8bbb0eb418781d5151a024c53c8f2b0e4a3fe45408a9f19fa25ec65b8f1f03aa2a340498a79075a0c3c7fc8a8119ce1c9402f8059008617742cc859b08ee024426585d714c638c40f08e128bbb0754546809314f20eb41878ff91502339c5328a1314c60cc47188a7514da21849bf9118875b177453a8ded0bba29d40ea8a8d012629e402d8059153636f439487210e1e299454c8a91103e27bc60a83ad1c5e29f454f8e7114da07243b58a630b820d3c87e476b903e27e44d6925703de1dd41808a890c2a29040278a1b0f461e943f286950d3a05140b7876a875b2a0477887990bba29d46de8a9b03aa2a340498a790e422a6440f89ef1d3a1c3c548879b152a4e5c91e8753182a1ca45328e7114da0724797834f07593cbe02180311e5e08ca778c5dd14ea36f454d81d5151a024c53c870f15221ca45328e7124ae29b2738d37f200136f60498a7903aa2a342328dbc99d733ac2bb4e2f9e56024c53c81d522d22a3270dc3e105e132c603482e48bbb2a7c2ee8a6d19622a6c0ea8a8d012629e49cb81ef10361d6c4f889f713f6334c484889519fa1ca4390870f14ca2a6454882970d3e07240f88a71032a0ae473893ad0dc133f60f7875b012629e40ea8a8d272e1b6c70d847114f932c62ee8a6d03aa2a340498a791e5632c43928a7d1de22a0467e915f14c62a7c78f8e2f1c3533f6540830115120d5c531817303aa2a340498a79196229f43928f2b272e2a7c0f78e1b0eb6334c36e89a705a233f2778c1d5151a024c53c872500be016474cc5bf1e79177615b941d153e4e5c75b85dc9c4f15bc51645dd83de1d6c53e83011512185474c8a9b03aa2a349cb881b13e2334c70d857721c62a0474c8a9b103e27ec44a89ef196e0754546809314f21c3c548872914ca1c8454c8297056e010c36b81e10bba0cf49b28e271de1177654083011512298c2ee91890e9a0f2c96d859c9de30adc172830507220f2c20e4eb78ade3c6274cc2b703aa2a340498a7906022a247958cb10e4a0cfc53e8ff922be2a04531817319fa26a44bf8a9f1c370754546830115124e5c0f786150eb64f942bb4cfd86022a249cb80430082011478f941e999b234c48380cd19fa07ca65ec3a303db0c44163409381262a6c778885d1d39024e54f81ed150247d453a88171c3627bc60a809308823bc491e81d5151a017c02e804300820114666880b0e461c2c5328a91087a0ccc74c8a6d03920bd40488cbd27053a6654f93970126110478a8eb6999b386c54f8ccd1de1386e8fa8301102a21d20f6c815060247d443a8ef1247a0754546805f00ba205c4fb8c651c36202c3858a9108fa1bbc1808a89153e47d453a881713ee31944f78cb713f622540ea8a8d1de2017491e805f1c36202c3918a650e162a4419989690126114423e84a31462129429d81ef09e61f8c13781c903da29b474c924f1eee4a740b581490845386e70d8ef0a58f0f640e493349de348f404993970086010401880451de22a547958a9f088210fc409875704660e0c2ff93829de33bc454c4de782d6379a921c75f03dd47d696381d5151a47d4049939700ba016c0218031008a10fc91e92d910d62a6454f81ef0ebe2a545f887570fc208cc921870d05720df436e81b506b610ea96cc09308824fe2963c86123eb024c0ea8a8d08d647d292fc567102547d654f8301151229f430a8a9b1dde024a75cc32925b13a4e61687ec9c9f005c19881f68127024c6dec1d5151a4e5c91e86da94d3151c3cd8eab1ff5024e0ea8a8d01262a045348a9b1e561c7c393870d15322994548847d1c9e48f478f85991e5607545468f1f08fa0c045448547008601040188045131a262c65b896918ca26a42538ffb1d26399400b8a950466298c15c8a2d1d7215c46de4f1f86022a240218041008a18f431f8a850ae23c7a890c9e31e7d393e5348a9b03aa2a349cb925f03aa2a343938e4e9d270c04544847d0a8e258c25389df272e3fec54a87530f3244843f94a6983aa2a3453487110e162a6474986d51de22a5474e81d5151a4e5c02180310f9e1d4c3a8899504660ae42258a2c9de33bc43af8a9e9d270754546939724bd29a60ea8a8d272e497c1808a8914d2205424d873b1522024c54081d5151a06c40ff820d102e27bc74991f5154619249bb51f5808a010c02087b7062e29b41948a7500ba016c018802f0b0b0fd484185849d27024c5408a9114d20114021804103aa2a3440a849b0e7606c43db881713e2350410681ff032a47d45518e9314da420c5388c9b153d420e15d83ff06093a4e022804300821edc40b89f11a82017402d930f07222a7c64d83a314e229d41f7843a94d3024c5408a9108fa0754546872314d229b45328321103a27dc6328df494d348f40ea8a8d0e464e5c749809315022a441808a8903aa2a343918a690086) (ReplayFast.packedGroup 6 0x22b449b53d1901e4f2e382901327930a140ef462f805e18bc318803aa7870a5c8c48ac306ae10741c88a9d14ba28f40e493c3166e0ae417181951a7607c29e1cdd3083a047c1788395125e3ba463286ef0dd614743d2905917ea1fd43b78c289cc7214c73186eaa78318ac2ff53bd87b2214a9dac57127674e849d6cbd5274b20bc5ce53a1905620d45cd539d979a4e5e4158bcea7174dfc3aa5385879a4e0e18e8ed0a6ff09fc119537d82720b929bdc02f08e2443c36d86df2016143412e803aa6ef271c45d86491b654dd623e8ffb1dfa167a9b7c4e304694d3601784df007618a408685faa65b1c6c381532b9852220c03880ff11654c963ed885aa63f1c2c381531b821e0e32986c48b0b494c2e29f87eca5f707240e681a8a5b30e9414a841ca59b27ec44a89f11a220e9c9ce88488a87150c22a84a2a543228492088aca53b20b457d526186be3dfa927c3e105f1490e33d87b6a47b05ac82c523b960220ac581521d8b7616928fec4571ea947ee0ee8702a3eb20b458051ef84b60e1a8ecc82b1601475e22b916988fa3d528aac85d15f944ce4178af2a23318fc34a50fd862237f287bcb33165a2b2c5978a6f160a292454650e3965a069456550ad86220c9456450a795d62ba41cb932aa10f18042fc812f022541ce01a863aa0bf20c4574504390624016599876d165940064188b209ff32bac5738aa715d23d3e18d83cd219d3b9622b8ee49e7b20bc579930516813cce5b88af915232a445d04f2f95fa4cb457c4f2b9a5a2db43078b8e9e3f06540de828b042d3bc63258a409d6b3a6c30085f9025e3a76282863a9d37148c27d85609ce310fc30085f9025e142431d4e5f907a2cda72bc599171538be0eb83049c2701e419392cc9bdb04dc1e44de5869207826dec47d08ae151c6c8d1551b65352614387dc9a0b0c4404d807902e631546f880c899fb341462a4ce78eb61d448074c7384f2087260ec15d19092a8e0ca8d2a953f2e0459f8b8715a60e8c3b683251eb92a6e00f821e95330a140224a95805e417a548cabb28162d1a3bdc2c50ef52a363b691ee95130cac87b44d58d7a1352540c31b279529f618a8c5494f31da49024635805e04ac01d46338c6600dc31a477b800e1dea53ad07d20e529c600492fa94db002460e4a65863247f2531c01323f5290600890ac89ab13549b74a1b857647624f9c32d245d23ee18a921c908f014c899476b888640123a6c3251e9d177629a90428afb15ac75a43c78f924d321d6c7cf26150c061a0923a85ff0aec8eb41ef8d6e421a0eac27d0465024e22884c280bf132429284cc80b720c4592405990ba2d82026cd91008b00bc0264043805e3522020c61519d500c65ea8f97171500be0178413075a024c53c81d5151a4e5c6de87250e521c843878a9b14ca41a454c8a91052e20644fb8909247a00c453681c903e20654370845108e212ec0f7403186022a2401781d5151a024c53c8dbd0e4a2a6c3908a990e52299414b8045008601041d687b7082641a440c89fb112a00c45318de5134100c60ea8a8d012629e46de8729075a48f49cb803100b229f42388e5680b30754546809314f236f439483ad247a4e5c01880590976395a02cc3c7150215cc1808a8903aa2a340498a791b7a1c9454d8e9b154600bc1d687211532104c39490690e1e2a4440c89ef196e27dc77489f119a6299402d8059108e017c03480f301220bfc2cd859d249e1d343cc845123d21a3c2bb405f83aa2a340498a790e4a2a6c01783ad08261ca4834881913de32dc4f88cd300be01642bd857908a2180c47d84c4878f00bc0ea8a8d012629e46de872515361ca41d6841320d2206491e89f1272e016c02c80311c5e02b42e08a7d01e601a493084511cad07be0178045008601041d687b714da0c4454d8a7d103627c4209836324c2211c9e4405d8192013e45e898480670d2c8af402f9d3a50a40498a7903aa2a340278a650e5200bc53e923d078d00be0278a6514ea2a7c1808a8903aa2a340498a790e5201140218041075a1edc02e805b00b207bc30a875b102e27c44f78cd31a823054017803314da15f45318359043e08740ca81bd059601a421b8bee8afb01140218041075a1edc0ea8a8d00f239a42be819508a21b8a217c1e5043900ce022804300820eb43db883114e20754546809314f21ca402e80590682509c10f839113e500be1808a890c2a01140218041075a1edc40b89f113de32dc6698033005e15cc31d81d5151a024c53c872900be0164187832f14c6211c2e088fb18e5013e0278a9f06022a240f7875b078e29f430a81d5151a4e5c36d84511dc201140218041075a429c3db43c7812629e40ea8a8d272e358a027ce9d153e0754546809314f21c8454c8045008601041d687b7065a1c3c548881913de305453a83c7085e29b40e482f505e20524520804f10621daa217c1d5151a024c53c87211532010c020870f03ce4e5c01783f506862a7c9218831152a29c415d842f1aa2078418680b3022a15bc243846513d916162388590878f0754546809314f21c3c0f38a75075a017402d8043006200bc0f085dd078e161453643c794ea0754546809314f21c8454c8045008601041d687b7065a1c3c548881913de3054520805d00b6013c018802f03920bd417883cb029210ec1e3836d0ed73f9492b45dd83aa)) (q (ReplayFast.packedGroup 6 0x2e345e08d5916cd564625d858c9bd32ed45e68de9178d563e4df8f6eab1b2be45788afb1ff62bb2ac5d03d166e20ec5e35589966a20ec5e2558781ee03e4098808eab0b2f445e68bc715c62c745df879b24ad560e1fa887aab0315b42d25557aaae2e32abfc33905c555f625d84ab0b4955ee6d98b84aaf3407ca9f5545aa8a2dbaabbc6790bf955d6363902b15f6069456e556daae255b2ab9d067103155c6415953caadf0d3c900556d97a62f5440b8c6f205955ae834881ea827504c581556990562efaab3d3b71769504e5e98ae528262edaab2d5512ab32d94aac8bccaac70d541714937976a297454e8bbf15c62c7449b8b00aac32f545c586491751557e5508a5f15ca2edc5e08b03151a2c7aaaecbcf170e19245d2555b88fa2e12aaccbd517162f1c5d48bbf26ee3feaaabcbab16ce2dec5e086151db955565dd847d16c1554e4198baeaaa320acaa7c82d179155365d592c516f5552e56f8bb1179627cc57e5549978a20cc5e95547978e4f145da55458c2a2e7aaa1c82b176d550617182e906a6022aa9fcbd52a7b20cc5e3553b97022e1c6f48b84aa732c2458c8b17162a3dbc5885537a53a2c02a9ac329183554ce4168bc4aa63403c69e952f905a1b0c5d7552d978a54ae4168bd0aa532fe417855278076137c822531ba6be4c6aa92c15d02ae0e3aa91c157017154865df860f1725547e07d8ff5004954760d2832503e5546e3908d629f7f15c47df551983620d34175551782d21a5c0a580ccaa2b071c3d786eaaa271db470b50f3855e1c5c10e4ca7839227dc63286eb0a3a27bc60a90f305ea0bc447a84810292329aa88c9891c61543e2b4904caa1b16440348c9eaa171f043e18044aa13118426384fb089d541e01d947528f154162e294e4aa071f3c42d5501901e0b9aa7fc6b30e021c2438881dea9fb1ae43e78d4c9aff3ba44b487ed1afe128aa7dc1ad05d54a160b88173250953e648a8298a9ef25041f354f5823a211aa79c085028d48f691e8422a9e31c2438386b30e7953be35987110e0553b619990a2a9d70a0c0ef54e9887e131aa2ac6b328a9539e203867110b55396359870f26f5538e719875d23cd538657194df95862f348148ba8a2cf180c8b354c190aa2a540ee94c1101e35aaa60c1dd298153763028dbaa9b702b41a1830aa61b16cc98654d983ae0c32a6bc19f10f9535620294d3880e0112a68c58f20160222a67c1d7061553362c880d70b11532e35194ca98071c742448c02a9971a842c454458e3a5112a64c6a90bf1531e0228491290951163ec9444a98b101ca61c0a906154a263e29288a39b01e459091cd169d530696a948f0d7635aa96ac40725a952fe1d1841ea97b0d1c01280f2a9770feca5cc3fd00892fa63598be8a96f005c22f54b587d20e22a59c1610a6a52c61438044a95f14a426254ad87e60fc402254ab8d761c22a54c7d30fa20112a53c8f311495296273916ca9470adc19d840ca943226400e549f843a086c12a82b2a93b1f5442d549b856e0cec717549996ca525e4168b5ea92b00d40db54938b9218bc2c6549183ba1014182548f8fb21f6c022548d82761642a45c0250bb203daa44c02501f1521e0d9935d0dc1521654a94838ade16baa40c48b0b594d36333934ca8ff310404d8e6911f6185430b86131c26069c1d7547d862e2072a3dc2770561466e925919a9c6b38d440b547981020b92a3bc80910020982a3ac3bf077a00eaa39cf5f26ae04dc285803aa8df51bc2fd54718ad236aca37c5f9021e137c01d546d901a1d644d781d49a8710746a182c6a8d70d2c1a48020a8d316d476c54678e62172c1a48828a8cb0cec15b935ca8c7518c556831d1551518e19a8323160d368e0ed83f525ea368c054880f180632246a95461880a4c92a2fcdd320b1517641e8b7ca8b70a5c8c454598d06216aa2bc3b7076a00eaa2ac70f0099514e4178b7ca8a30b8c74082e8a777092c9dd544f87024dfaa26c5e320114d4e5d38605173100be0179352a6b300bc9ac535d805e4d729b0c02f26c1323e0178c8ea34700bc8d15203805e480a8eac02f23a9411601790448f2300bc3c84f75805e3dd27c5c02f1f1524a6017892892a300bc4a84c89805e3222641c02f1905322e0178c8a804300bc0104023805e008a642c02f190900ee017803a987300bc61c544b858e0b2c363812309ee2292a24c1a70d8a092c16354478e2a1f1ca22c48d0e0d510e5cd883517a95106017862d0c5600eaa1fc085026604d490088110b1950f612d81baa877159c15d8cff0cd616c4057885b0b4a14cc02293e505020e3c0968114a8730d1c8505437864e46faa1ac25d05d131260178c48a8671d3461454318eca36b2a17c50b0a1a1642a16c02f036247ac36f850b26b950ae14b81f5120e252434f54299d16319c179535f805e4d7aa13c13b0789508e12f825d05d5507e2bc86972226047405e817500fa230447151918d2a45ac8c8541d8b4a16bc2e080b0983b00bc1848705183a1c0aa08c82d17715036335887aa81306c417354078b7221eaa00c56d0c0238442fc93f9825e45ea9fbc0b10b52159c04553e588020e1c140885a930f05844c353e187b20f845a78ff7166d4f6e23d853b094d24de18981c9034a1b1c4d989bd192a305448689270dd61bbc17882f521ce07c416382cb0a3a052412184150246) (q (ReplayFast.packedGroup 6 0xadc19f8ff2adeb2d1c1e68b14ad532c8c59b8b2b165e2c9459996a9164d5bce4c0896910625baab4cd6991715586eb0d8b4eade32f3430a8ba4ad1b5a345df56ef902217fc89a8112addb18944384f6583923d92b75cbbf17162f345d48ee716c9587e22895e90c06587c418962aadd302a402256e78ada19842fc56e582922fd2b71c30501aa0c32b70cb2307a62ceab6fc5c926e55b760908424adb72f1c5d192c516e55b663af87eeadaf51d47c356d5872201a417456d392d627a2877d0ef167133ee2b68cfaada32cdc595861516495b2e0af96caad9f25a486556cd82ae16bab65c1570bf95b2641b882b166d4b0627292c0ad8f0a8413052bf89ca4afab62cb0306522d42b61c2b706760b8ab60cb252d7f20c45bc56bd89ca198c2fc56bb967a2d3c9628b42aab72ee45af909b2ab6128ab5cd1970dd632a40e7803ead6f008c1b28214ad6b2e0c7188abaad672e147188abcad631fcc12287ecad5f2ac4568909d16795ab65df8b8b2d5728c45b256a98a8e11f49628cd509455a9e4188b26ad4b2c2458c8b15162e3e9c5864cb5996a2882b51c47d1be95a865848db316295a7e5b88b691b662d4ab4ec07925dd5a6e83e8a86ad332dfc30a8b68ab43568457454a7a94e06a2b4bcb4b079a2c62b48d69116155a5697781251dc556aead58ad8ad272c7c7188ac4ad230f3459e568f9c622ab2b46c61517415a2e3a882810ead5a2618b832f15515a1e41b8b32ad0b1f5c831568396262bdc18b82c8ad032de45808dcd1585410e8218848acff20c4597567daa061ae47dd867b10aa0eb43a9827d008959ee022967983ae0c14b3bc30d068e02cab3ac7db03b21c22aa2d00f08a210fc2fc86652a5a581440b89f11a7a37a43619544ace706b417156718cc23b62b37cac32cdb166c04d8b1cacd72c841ec8b04acd3072468f56618bf259842ff5667887e1ce43de8e5aaccb2e2c5df8db316c9598e408830d060a0cf480d566182b6565a5eccbd917ba2b9a1f0cb3707c22c72825cb1320961b0ab2fcb3517662f145708bd1169a2bfc3b29368acbb2cdc1e98b4eacb70694580565997662dbcaa28ee2acaf2d945df8bd1171611f4a318f6c9ff33fe457a47ab8f561e843ce8bb88f572eec3d58bc2acab399459d55cfab9e51a21bac40107de0ad41ba8812aca720b45d755f9857206e2aded61d2b7956eeadd85712bf2581c221843f2b4e592e2b8961d2c955946300812f0c7557e6221843f0ae21d5cacf8bf1070218040b095f8ac9f2f34b26c82d1785581680796030d865812b0ec4012c39592e300837f1025592611787569d832edc5e78ec117a9581e0b09606ac8f1ae4ad35645845e571a7cac6790faa3e52b21c6752b0157ee15c95faac830574022563f962e1d7c58c437586fa0dd413055f3abe657fab1ec5ed0ea214d43f0563b9a6e516ab1cd0a7160158de418961eabff15c4aff56358642306aaffc4e72bfd58ce5d58b7b16062d4490c8ac4ac6318a401d562fabba575c41b961eac5b0ba4171833d011558ae7718b78ac532cc44168b36ac170124b0556278676574aac6d58d15f958965e38b6517162efc7fd8bccac4751d4a8c562182261802b0fcee31649585e19e95d2ab7b215c29b55bbab7a56ecb0b81610bda4e2cafc8bf0ac3b19e40225617ac2e56f2b0dc3932c1158661ce839715d5585e21f85712bfd585683490111699584e4188b34ac2320c459655fd8a1211d421f85690c5a57f4300560fa8ea0b92b06c42905c9582e0258410ac132cdc58e8b4f177e2f3483d8ae2abff57fc300560782b210fc30055bbab7a10fc2b895ff2b761802b02cb6f1dc62ecab01c9bb18ae338c4fb88170aee2ddab00cb791dc62f42affc12f2bfb056408955fba6be0ba2afbc9372beb20acaf5d55f179d56f6af595bd087e57d4a5995f6abf314d402255f78ea21d5440683810bfd57d62fc85fd101a0e043ab55f382c2177402255f18ad244a2af5d5eb2b7957be5e995ed90562f42af5c43f2b364e2c02285710bf2110c2ee538b850e418c9c555e9966a20c45e855e797a6574440c4c8f856e0ce464782e2abb72d7c56e8bb9170a576c55e55e58b5e16942e191c6abc720c45ea55e1aa9e2f52aefc4912b01577659a883717a5576e23e9138abb3030c50e54e1a9c22d92aebd181167157560258408aba70adc17350e3a1c62ba2ae8cb1f062e2c0aae7c673008957364188b32ab972f1c3d58bbea6eb2d6c5898baf175a2e049ba8ab8ab932bf457b8aed158e2bd45759421154d571e0dc8260ab8b2d7cabdd57b177156fe66f8abcab7b56f4adf95a6a0571c6c9344c6f98de40aaae1c1c9184956f6ade84012b4d570686990b697bb2f7458d831116992f765ec8bdcab7f10fcacd804518ef19e463b55bd887e15c42fc95bb90b255e2818cbb716f62d9c5ea9031271a2eaaadccb3716022d3c5038ae2ab6f00dc01c83c4ab6b2d141d18af6ab670e8c7ae55b196ca2f1c5df8b8b179a2b0c58e937581364dd2ad7cb65178e2efc5c58fa7179956b60b081591b5556ae14b8b44a01f403c5da8bc70eba2f32ad4d4631031569eaa8953eab4b2b949ff8b50ab47407c41b8b36ab432cd45928c6d1555567e143827f0ea556765728bd316060cb45728bc117a6306c58f559b82c205642fe5599a03e5652acbc12b022556568c08b36ab27) (ReplayFast.packedGroup 6 0xaecb8c8937253a0e8c9bac82d1691335625d850920961b5c42f8bf30c7619ec33c93130bda17ac22886cd0e1a1c9c392972f008a5a2cac59725004a04d409c82bb202a20840798cd497e71b5c33c843d0cf656ec825885f262612ec2f7863d0c0611442c0862d0b0e11ac5f987190e3659f42218025008a1f6c4308709225a482c13e901501e64dd4ac55511a8422b0a9bad00f07160e44a8886c326e954464dd8c57135a282c4249712a6eb2ed45c08b1315722124688951097e74c4c36b846b097651042c3862d0b02412c33d86792b76217c2f785ed0a12180c5f980452d0a562a5f9d1f1101e592423191f10576405431e84510e6e0114115838b0722515c9058bf306be03d25f9d00f2b624dd45f988488daf4c4c82584bb0a12556cafc86850dae110c23a87192c7a569a36bd5f90d0a12ec989904b0bd65c5c36b95652af15c5eafc84bb2882412c22193132b76308c95f8251049a1a240aa970b10ed5c4e5d48b651cca2f32b85c823087558ae4169732abf312ec2f684432bb612faaadd313209612ec2f686cd0e1a556c81187512b4d4c4e825885d2625576eb4595a6a6274c4cad355c996462b3c5ae8b091eca2ceaab6c28104fa1c22a98c0e50875412e82595310976180c228955b2a5a58ac40b89f119a6576aaadc6a10975412ea98958b08d6118ca988443087a114482587330e7a55b4aa2d6751891412eadd84bb0bde510428486250b0210f482596431e6608acaad838aa09756ec25d85ef288247c415d82b908d618942c3862d0b02118ca98863d08a24054aa28c490f9a2194151822b24160a241c581bd0722572438b8205040e54b407d904b102d5726012972901e65854b85952aaab7515c43a5545ab4e54c625d85ed08865a2c95f80450cf612fc4389313897617b4910c443204112ee2b8843f097617e2544ca891601472e2e79372a0af0de498944bb897648823ced00f0f3a2f32799c6730cee0112637c6772b9d1b5e29a87de897f198c33380448977472c21f85710bfe043c89a95450c7a110cb9b86d72b761144b89920b2e8619e433a804518de5c5c25d87310e365c94a9889652ab630ba25dd717201e0db4221843d08a2415c25d84bf08c21c6401d97152e3208ac3618391070e26ec69e82ff057257e467189e12a46023c49b826101e63ccc14597350fde1e6cb6d50578e6e00943ed87091042208c40981dd1e920ae4ae48a892a62262482b905295132d945bc8ae3176a2ea45448ac2ae2f110c22884650e1a1c9c78a80252e4a20844118f4919a931be221843d08d6118c233881300760de46379658aacb110c21e84631e2a5592b89c6d710c25d0ab88cb110c2a2c2a3cecbc716ca2de45da879d17515b1eb8b8ba2aacb40acab251cb887e110cb9b91cb0dad5966115873710260de4afc826104f609dc38455bf96be2b7457d95bf16e5595ea2b96c70075551636b843f10ba5d0236bc43f0ae21b5c2fc4ddb9616376c55846d78dae488621f84432e6e562a637c29f10aa5c8a3cec79d271d1b5e21f84432e6e15c42ff810f226a10f4ba186790cea199402286d718de551423187332cea1cf2637c571087e17fc08784432e6e5d0c33a8665226a19e402286d7087a56ec22888650f9a482c63787150e2e1c240de827d03ba548cb2b88130bb2596401282b9011e03ccb0a971117a22d8c5bb8ae115fe48845a65711902e5c2cb8956578e2e10fc2b885ff021e110c233803b2cae51dab85c81713e227bc69e8c152e562e045898ddb157151deb9e947698df1b5c31e844308a25c2cb8881952e8a11846378bd1102e5ce64f78cb72cc931beb2c8c6f178a2d8c5bb9739174d31be40b8c6f2af55d1601d822b0546595c130570b8dae1f34221846308ce1ce401d829f2e46595e1bc8812a09727c44f796571a7a32dc825882d2d651b5e221843d08a21b5c232846b08d200ec11597452e16204c3ed871106f253c413b8260ae8b08ac36b82a304c20de4b975743887e5d0622197372b4d5cfe9af8386ae7b57e41c356c784565b1ab9dc1d7051155ee5af8c112af55ce63b2938cae4708acb918260ae6f15c489a92c12d160112b9acafd170e2dd4b8f8b1918822afab99cbb917922d7c5c28ba30f565cc69bb8a30ae5f1b34409572d8eae0e0c40944fd8bf217ec27e810f0075599e38a87172ccd5cae9db86c30eca596ab94cbc5175e2bec56e8b17034a4c3ab93c5310a6a1c22aedc82d2db5335641695db19aa5b6ab92d6eb14725892b91c1ff0511596eb2d8ae2ae432ed457189f31601017604d805cae3f5bc45ba571d97862d249e78adca6eb4dd45d8571b85720eccab75719a01e5c543618c571a7a282c4f0971915c62efc5e68bc7169e1e6c7155719905a212461797178c2a2dcab8ad65317695c4e4f88cd32db55c46b2c86c7276e580c5bb8bd10c2a2e9ab2cd65917695c3e08886670bf95c3603492eeaab720b4aad51cb90be569a6fdc2b90766472c6fd47e18ea25a2c3f0570baa5a205c4f889f719a625a4b6d882d2dd55a96b528b1aae135b2c059468580961a12b83c5692e0b59842c653fb977e2f345718b4f163a1e849fd570383ba0c12b80cac71cce2b9ab7fcb49162e2ee483d8adc9d535a2c9608ea8a1ef43dc5744bf397e61b0ab7ecb1d1eca5bee1e68319125a25249e156f995b22d148f68b12adef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c42c454878072521abd0c831169d5e7e7338acaaf3b2d745dd8e0b17415e6e5e18ba321361fb248fc2b9123d5e663338c748b4f15b433085b90b4d5e5e35a84e72eaa3efcbcac601025e480abc9c5cd17c947560d886b523aa1b82bc8c6b70dc15e3e36a878726b95e3604082ea97cb15a45f2578b8eb6318288fc89d223d5e1e14c87f2a3075dbca2091829d4b3a94bc395d6af1320c459c57518ad2021cba857879d4a568abc1c14b2f055e160488e34af0705140664a41829a2902bc0c5690c4a5b7abbfc56d2efb1adc78c57718da63b2aba4d45729693a9675295a724061e243c397712e9146862a391a0ae93043c43994572e925df4bbf874b09ca3354916975aaeff4ed42ff577da8de17f4408874b07195dee580831716395de69ce882b177e2c745a787a127795dde1da977584a60e1abb9cc6518495dc64008ea4a96b0aeca5a576fa88236aab16c035077258b2bb6cb6516a618545ac5761aece01120f1d3e709761b84bb087231d4a5d9cbb592bb10aa078abb5c4012ed3100c022576789c231dabb0cea509761b849f39760aecb2d9423e8b8aaec31c8c0da872310c641ccbb0856910b210042018813008a5d8e1bf84e10c015d8636685ef25755d7e4ca8752aebb0fb4badc3eb00894fd63258db29e5307249fa8f2883c706d412d8255132a0e1c36682bb0222078abacc5712ea93a96ad38ea509765d5e9da86b52eab139c22787512ea714cc3f05751a8821642ba7c487089d5d362b8974b8bf617e408784db00755d26b188870ae2f2f1c7458bccab3b15a4a208591263216220f1c1e305120112752c4bb0e46569cb8b8ea49bbf377c40b4ea59d4a1ad49619237008a0444ace973d8d9a1b82acec3cb07fa5672366c9950d9a06d2a83c34f2a0d5c5eaf695a72e2e3a9615c8ea4ae2f569c390872309765c5c35a88172e7a1b82ba3d63128dd5cf64ca87530f3227dc632882b2d595cbe98e863aa46f1f0c91b4fb3ab3e3ecab18c6272c615c5eab4881713de305439184bb0d6a4b0cb2886e120ce06544ca882b0ea62b8c5808b1d0f860724987804505e20e4408883cb071547be8f781b4addb18942c45667866e2b0ab2cc5890b2202142ef56518d6e500ab1ed1f1288158de0cb81c3116958be2708044a0e700e4839561f9d4e0e3413f8234aa6b2efc5718bd1169e2c74a9a8b00ab7708ac24895da8daf1aa42d246cd84b60e2a25dcecb0dae56ec25d86cd2057540cac546cdab3212ee76586cd0976142498985690e1a1c64221843f0dae1804a20843d0e361c4cb968f152cb240acaed87d92b4d1b36add8ecb0dae1b34a81885b087e1f64992958b2bb715c402281110c0155265b38bab252e2f3a366cecb0976180c36695492af2599cb76973caa9310fcaa484bb2c7a5102aa4c4bb0a121b5c3018451087e110c2b88e712c0218a401d96492aa11b3623586cd0dae12ec284860308a210fc2b88601025e5c5cb17504b8b4a16f449a4ecb9d9615c436b95492096217c738504baca23b2c25d85092a92412c2b88443087e1b5c73886010c52576aaa4cecb0976180c228963709761424765961f0ae21b5c73895490c5200ec21f84430c061144b2488632c09552625d8ecb0ae21b5c7388629087e1804221860308a2594408980492a9240843f056518976142476585710dae39c4314803b087e58f6221963cac3f587c21f85711d961b5c25d85092e5e217cb28572f8976142436b8ecb2e5e15c421f961f20961b34300812f2bb55d160978600a06740cc877561fae5e3b2cb0f84baac6f5804b1b9612ae872b4c5c18e6716195cf6228962eaa935804b1b9548ae5f3b2c36b84bb0a125cbcb9e885f087e15c4b285741887e59222f8c8110be247c2b9fcb6d0a8e2d4ab9ec6cd1d961b5c25d85090c06114421f85710c0204bc01d96492c0220b491057358d52590ab99c11100895cbe25d8509087e1b5c2b88601025e1b34b8bd63d00755c4e56881c9161548865e28ee316e53b2e36b84bb0c0656ec22885690b0218b42c394410c4a3b2c91092bb10b6208c3cc846b087a51a4b89843f08c6180439b917b02260124023814f0fba03d46118023049a093c10a81bd2e2e2e2c5b28bbf146228e4b755717ac2259fc37589c11a7a3444361884320855c4e76586d708d610f4a3492212b76216c3cc92bb0ad2118c228843f08861804b96900f2e2620b45c58b65177e45a45da5713975e2d7c5dc916917095c2e4908cbca4431b5c25d92210c5a15a4b85843f08861804aedc1130092576ab85c4bb2b4e5104b42c22f1845488691095a6abf357ec15c824f2e7d488621f92209d9711ac76595bb0dae4aecafc567d99aa21eab1ed6492b4d57e625d94412b4e110c21f96492b31556e11781b9055a515c13053138e1a1c6423a504b8e3e1cac23a4c6f84a21d5a36bd04b097617bc2f685092b76114498986d70cc219d4339867718de57e439287310e32110c02287e12af218ec09a813b263a556c13a970aabf331bc36b86730cea412c98984bb0bda142423a86cd0e1a576e3f095a698df12ec82586d70cea17b421e84432bb631baad8c54716c95596ae68bcc99ab515c1c54bf396462cac76e8b2e8daf1b5c33d86792b76412c42f9313097617bc2f6850908a22fcc31d813b19aa110c23a87310e320114430968b2b16556e1b683890572) (ReplayFast.packedGroup 6 0x1e1449483af02722dec40b89f113a6385c581819527ad5f164949300af871b1c66781ecaf8309fc1c445fd822617f2bdfc93305ed5ef61158386af7734f473c506392521f0c83157b1869a06b410a57af86525432bd4c39306521072af6c05700a61a72014d5a7005257b2bd2c5691c7a47e63c2892909ce51048fc40299d4a236cad1802910562efc40b89f113ee34f46328e7914ff15a42739645021e18b42ff405180ae014453f847d094d5d3e23e904eaddb20ac5b24d8b85760fa4327d4571c0900a601495ec8ab3156432740298e7e3a94014872f0fc620ac51e8a9d176a2d945bc8d8b08ae387c40b824913e2334c629969509f242dab33c3b9035a4c6e15c82e29b17362c98d5541806a0ae41dc81ad2a813a860ca8ea0a94b1af4a5256458d7a139c2278e29208956464188b2aaab71af427389aea8e320c459153bb976a4c6e5b28db916f14c0635e84e7258648dcaed51b5821e18028c3c2b9263600ea739c5592f5d0f4e34a8c290a2625dc1e94e1d8aea464260dc11123e25dba014c0292bd921360168c2912f22fd42a58e1c8ab70fb402243d397ea152c0b5869880533a9401488da875f5104a3842458d7a139cba74029900200a2093d4410ad25d440439590805355a4ad38029109a12ec1228ea50e720ab43f181270826568c41b882b147a2a7457183d31602596c19689f3103227c469e8d410d8e512416582c709ee048c1d743d3af26599c60d41278e7e20ac6188a3d153a2b8c5a793ff13ee3194bde81271602596c2ad412795c62d3c9ff89fb112a27e44d68333153a297451e82bf2f765e4c5618e4302e644bc20f812707a5273e15c935f1c09213625d8ea51d961ce2122cea50e72569c01482ad048a55a2156c78309be155c236862b0a1d09164008ea50e72569c014863d0efa568c415884d15c60ab45a782450f821f0c02283ed0222273caad976e855b4ffc4fb8e7318ca3292122d4570c7a09148c39471055a59128c3d55b288144060298055084539ce31e97a52ac1091631e935f05723efca20822f048a1d523bec6251f7d00a601495688ab727cc19993ff13e234f46a082c70e9a1b1c1d084f7216d0c2628986e8848b17cc1c640299d4a236c1848029048a156c739969a8ab73e342ad82451d4a569c39c95a3105630c440b8b4f13e234f46698e7920e21df41878321065a2c7458097b3007206dc6bc477d93ee31944f88d411a7a297451e873f09361f8c3be83b3183600e43c184df0aae143c30181b71b6201a41758339163a43a66538df48efb28f4580965b1cfa51243be4c1b939e5ecc1e58c1b1639156e12297a887a727bc508883713f6225442993bb0f624352122c245066643a2122d5a71d4a1ce42ad864f048a199c33183dd07a643a24e7d4750572273c60243dd90562a721e9c7e31f1a104c40c89f718ca5e9c4f88d3d1aca1cfcad1882b07ba0114580823126be0ae4bdd838718360fec58e42459d4a20644fd889513ee2424ad3873900520f4c12290e9905646d2702c389139f0e1c08797b087a70f4c87442459f1a104c40c89f718ca5e9c4f88d3d1aca156c327873f0fc6091488d89cf2775091640c89ef142220dc20989f718ca5ef4bd389f11a7a35944fd8895196e334c2ad864f0e7e1f8c41583dd16025eec42987b1048a2e2cbdc859b24923814614841f02822fd24e7d7bb07ba2c0232bc4ef0d8500a601495688c9f1e0c25d97ae8c9b512c614402980520c264158ae2848b16e48804029902e195cb76863d1d4a569c39c802906420cdc4159561163a461c56141c38a961a72014c9f718ca5ef4bd389f11a7a35944fc8d3912123504669873f09361f8cbd4882b153a2de45a78ba90c9a193c0e188ad005200ac4b781a3048a22640fb81f1003606f40e489cf26022c74580806d056e0ce42bc83090d225ed604880c893db1af44f65101890e56020e1c9f718ca5ef4bd389f11a7a359466986490c9a193c88081c311615ea620988748caf205c75287390ab65bb431e95a713e227dc4fd8d3d1212319444a8e792f525ebcbda882b2f7a21bc5a797bb0666195abdec1c70f661baabddc3cb2cba0ae49af8387071208bc0db863505d1195e4fb8c652f4e27c469e8d6513f6225466993bb2f7a2e2c32b97baaf7b18f42dc958108ee213437457bb96f22e2cbdc8659249230aa9ddc9fb112a27c469e93baaf732de422c96012f6f13e436157b587a60cccbda43d380aa01440fa81c914d60adc1e997b590de29ca1e9c05500a60f4c21157b3a8ea0adc1f4936d070e5ec6117803aaf5f1e0c26f97ad8c4e143a1e9c05500a60f2c1e9842514de0e441c3822f2f5758c47df57a993ee3194bd389f11a7a3594484873f0fc643a44158b0116f20f748da57a78026004437750e994ce0cb487456ed9d4a236e4158bb48213236c43e81092519070e4af81c29d9715a42e296ec9cf3114473c8ecaa1ab30a470290d517e9570612781b6a7774eec4b751018c9e44020e1c1c309021bbaa25c4590eee1b0a8d7c1710d39146628c84d08efb0cb43be89d1115201ec16543dd834a0cb440c89f11a7a1b1c4f984f713ee319448490e713f622546a091af0f62273c1ee93bb2b81273e19688ad139e51243be51af834a0cb440c89f11a7a27dc6328d4113e646143a6944b235e0b2a9d5c1a527555e962d99580af47)) (q (ReplayFast.packedGroup 6 0x565c93257d9ad0a5104b9b57d79b662efab9bc6bd09ce5cdabead5ff1f7d5f4e58e97d190622c12ba8c0352ea15f361288c22824f049c01d57cb8ad204260848590af931af47ff578790025e1abe3c35301f6083c17557c5909220c4b6849ed8ae227b2bd9d6a717155e1e01487bf1c795e0eb42803aae9751c45b24cc3a0fa330c88d8ca92321513e42c944f0c015b166328ee90f4a1bac13287eeac8b072c37551738f4a1f948b98bf4ab4b01cc53655819cf22202a5ac14102ed507eb309264a827090416353a9821e349a97bc6c514da1b0a311c81913e2334c69e8e150d86069c3115063913e2562752c31d07ae3b42311c45914da00b4311910494ff285c42949138b9a162246dc649277904262739660805357bc40b81091d4a00a4af78bb7179e2f545e0891317561cd43998a7f11b62c0c7da8b7b13e227dc4f78d3d18ca32dc73c88311672569c83192f717194c065fc82f4a5ef15a435e84e7089e11dc2cc86e90c7a1e64979c9af075d418e2b482449f6b1db430a88172a2627c46698d110af20b1442448db979e2edc5ea95ef069a544c0ca88da9d830074a8b4e1fa8465102631cc6305d5244eaf788170d1a00a40848bcf1d4a2edc5ea876d178228fc55095ef0e6a079c39985e313e227dc4f789f91a7a334c6888d411dd2319465b8d391d8234ac73c9063171a387c5818831034e2ce47da841325e62b1419788511c7232a44898b7b0ad218942e2858b00d244ac64f92ff0722196ca5a8e31163d4bce5ea8359030a174c00f80fb25e63b2c5bd52f380d22c0c2b985791922023c4228037193e5d24ae84e1f82122f547528bb700522f3c70f89f0904f187c4135233914230a44cd889b0cb60074bc150639d4a04245db89f11a7a39e401487330ada0914ad34e3998da21147fe4913933a268c614891309de1fb471c87f49f6b2c0c51f8aa116a25b141d19305193e13d40928575132d387e69e8d2b032a1cd453f834d11b735e480f484f807e416448c9786824304844294109805204244384659acce51022acc46329e5042675288db2ad229fc0148ea52bde1ccc39a882b0212205c5e687a113e227dc4f78d3d18ca284473c8d5710a655c444080411f5e04861e581bd01220bbc9798b1c821300a475295ef0e66042440b89f11a7a39e47654109abde205c0148f8d10562f343d08a9d14ba28f453f8ea52bde1ccc24d873503ce178c4f889f713de27e44fd8d3d19a635047748c65182a34e473c8d5b1aae11dc2ac8b01109e0104bdc86590b2e387c5618079065e36ec06480cb25ee048400e88370212226270fc68d06b206142e9801f01f61314034808f0a7215e408c96b1133300b4311c9990c45213e31e85b92b0115660de84770c7a2f343d095ef0ab201042cb8e1f1586213c7da4e1f8ba6387a7dac34d037a2c7415b95a307d20c12427c323109e0bca70fc34d030a007c07d84c5010214e42aa87f300760a2cbd84559869a15b441b8b370ab235e2653c31705e529fe0148872940304c409982e4910315b412245f5955620c45614559835a58c4ba5404190562e2a014cea500522edc5e98bd50ab21cbc020881713e234f473c901f17a62edc5e08bd516ce2eac40b89f119a622045bd8bd517a6205c4fb8c6514fd01062ac802900821cbc5b38bc10cc22e345e9863d1bbd15660148bd5203e3a940148ae517aa2f4c2ac8a011756329c2fa4d87a7523ed2653cca7176d29fe53f95508beb010431e8ea500522edc5e08bd316f6185440b89f113f234f44d68e79105a1a5c5e485f516060cb470f45f5902e27e44d689ef196e30544fb8c6513e2334c6c385f5021e59126c3c2b90766261c15f84130c7a52d47538b1f07960fac19081c9008a0bdc3398141283e2e32500c86f0ab33a9439c849b00522b945ea80410c7a2edc5e08bd3147e2a843f18b511b0e569419989a913e227dc69e8d4118ca39e488d8559175648cc8318ac52f26280458150639c8605cc30c861b20c61a6a919c63d147e2a845bd944b0c2a4ccc34a9063985225dc2a58517061115665e995a513e22d445ea8ecb0cc6199c02287e316f655442ac923326be418a919cbb71a822b945e9833314be28fc5508b03282648cc4e9506385721564118838d230e17dc08790629df717349b940418052575c01497cb00522f540208b7b28825f34aa840418c0600a40208b0317aa3a945db8bd3102e387c4f8832d19a62b943978c5316cd387e5db8bd3102e27c458192a316ce1cbc57289f3034a210c67b404180522f547528bb717a60104653cbc1102e27c44fb8d3d18ca39e44168a7f179101060148bd52f9200a45bd97c507662f547528bb717a6180c4378bab20e6205c4f88cd3105a2f249808b1f00820c3c1908ae50e5e2d9c77d8e1e808300a47528bb717a6329c3978b6708ae0102653d7c51d4a00a45e987390936329a980d7b30a1a4c02653cbc1176e205c4f88ae50c0627dc6328cd30766297c51f8aa10af201a40db82eb06722c7c65390268387228461488ad12ee05ac0e15233834a48cabe2c02917aa5f1cbe2901eaf9f06f468f57cd8f0a4c02be2d7c52f972f54be4c82d1f7e2f22be2cbd5105a2f2409d97c4af8f3a9401497c71f7e00a4af057c797aa2d445db8bd32bc220c4be38b389b0f00a46c38bd2af8f180c5ea8a5f147e2a843f193010eb6) (ReplayFast.packedGroup 6 0x21ec7ca95c500513b1e1a6960e81ff049c43d80ff102e27c42098d3d19a634444188b2d144a2ccc5378b2b164a5b44a898fb5289615e4821824702464962627c4df189d03fe07f958a909f121cb2140ff824e1ccc07f85c519de1894427814f0d6212e4765484f8c4a57c207fcf95024e1ccc39a802910f63b1c7df957d177e55d459b8bcd082615a42b9849b03ce510411d82a92b8a1e643eb8045027e03fc58e960104be5f3207fcb8b1752205c4fb8c65176a1ba423f8ee9218e1bac4f78a9d14ba28f472981cf18d62fe442788ad01fe23bc4a988ab08b601bc0d49566ab8b55f442d4ec78052049c39a87331f2a21ecae28ec72cfd4d26154843a9d8f55d47df885b0fae0114a2082a90476180c09f8799082615a40f3881713e227dc4f78d111dd2319465b904307225804763875b10621bac5998a6f164e2c140e787ef2d724d22763c60313e2344482183911a7a5104154856909763b1c3a78261032a573469596109d8f27dc63287990d7a3b1ab00c3410876053c67855f1abe2446aae2c87b2afb0fdcabbc3f9008955d62b48245aafa09127cacf952b15551e2a880490a6e55dc2fe84b302521ac271fc01f1c7d54ceaa38bcc9f2b012409380290faa1394a9995752af6400c3cb880d180e3e5443390729f2b00a4093873310f615442428f94ab3f59fc5df557b806e14342fe557589ca00a43ea8c4caa832de46dd8b00aa67139401480490ad2301c30081e38c5a044a093c12703c65f82633c47d1eca319c6fa5515a016499404185de83c7200435b81e2a8ef1e343c8810f2edd4eee35a92c2a5e706cca209658a54704b41e2522f82964fa28c3cdab24ca0564acb511bafb636aa71ec6b52b3e1d4c98886e08ff731243e697a4824f049c5e888010ff638f4a994f0389ca2a3cba28c069c3b13949794d87abfa57c2661c64b17f12a3e49492c2824f00a4432812695171e64733496f8bee143a403ca8f00a229da3b3c82d17151ce60518a62824f5f841b697870fc600a443187390c7a19d43b382bf024e205c4f889f713de27e44fd8d3d18ca32dc4d688952d36201c24d872f151620b451e8a5d177e2ed45a78b7917522e2cbdc8ae32666166c1999515195225bc61496e521a925be3b4896e9517205c4fc89ad13de32dc4fb8c6513e2334c69e8baf17722f1c5a48ba316e62b745c293f728960ccc6618578900f205c4f78cb713ee31944f88d3d2af62a2cbf48b5a824f0ae401488590cea19ec33c88010976201c4318569102611340228a332cb2143c397812726be08aca3b4a338bde58f23b3c0290e7219d431e88632f0e1f8c3b3881713e227dc4f789f91a7a35046328cb7135a5a6c519849b0e5e41a46c3882d147a2efc5da8b4f16f22ea45808b8b2f722b8cb958f0314f232a470e4d87978e2bec52c8a3716922dcc9fb89d29467205c4f78cb713e255ec519976d2d3220b4beb476780521ce433a863d10c65e1c2b9881713e227e469e8d41135a2f6424d872f1b0e126c2b997ef20d218f44168a3d153a2d3c5d48b0115c6596c53c89f32ace1d9c22d8959005a0e848b582ce9b0f41a469e8baf178e2bec5498a3715ba55d488d922f034a1ddc6c34bd997b220b4b9c50e98f5a373e63586ee97b327bc65b95c48e7300a43fd97e12f0e4ad439c849b0e5e205c6e797ef005227dc632872f09361fec95a882d147a297454e8bbf169e2c745ec8ae29b9f27dc6328baf17722a4c52c8a3716922b7458b8bd9863a43a252bcb4907465ca239cc0292fc21fec40084bb10c65e1c39c92a317b2373c40b954113e227dc4f78d3d19a6319465b918714ae5fbc545ca8b2d3220b49dd8ba894af4fdc52b51878ada317c7db85fb0bf210041c0804509ae461a6e7c0290ad25b1cb2c4bd9a54600a4bf087fb256a218cbc387e317b220644f88dcf14664fdcb0096c798be3edc2009760a7ef5b1c5e34dcf80525f843fd92b517b24a8cbc385691b5617e408884451b9e4fdcb00d7f110314fde5d78bc715f62d24194881725d25faa6e7cdcf0b4a4ad492952a3af0e180c9fb881713e2334c52b97ef151720b45bc8b6508ae580252bcbaf16e6314c5af4a3394664a8c5e38afb1526296451b8b4913a62dca519ca331516295c5da8b6f168a274c57b52a3905a2de49518b64a7ef1ce440084bb0ff600a443197e12f0e5104315823b27ee205c4fc8d392fd606b49af96672bf65b0c18783532feb01a4befd7df105a5fce5a78ba9163a2e2cbee8ac2afbf5f7c5c257eb93f622544f78cb7182a27dc4f88d3d2fd55fc64168a3d153a2efc5b28b1d17165fb64fb8c6508fa1bbc51887ad13de32dc6358e84afd7319443187fb256a4aec5ec83cb0802100cbf697eaafdf20b45da57ed905a28f452e8a9d177e011458e8b8b0a223b42bf5cbb9170a32a4bf553f78c56510431687390052317c7db92b507961004bf694f3035a57ec2c193f6afdb0114288823b17b220644f889ef13f634f460a88952fd620b40148b1d05e60244a6357eb975e2ee45e38afb1526296451b8b4917462d7c58b94bf1c024cd40e78de6afd32eb46d98b80afcf1f3402257e594622d4abf1c67502ba05646e78600afc35e1cac553bb977e2de46548bb51be62a7452e8a3d16ca4eecb32847d1462115c3b4864b0dde09bcb4a8c2aafbf2d245d18abd162e5f760b992f0afb7))) (q (q (ReplayFast.packedGroup 6 0x2bf4633c1a500f23262367cb7b13062b122c3c0ff18ce15a42c397710d9e319ca2085872ee206cc7ca46cb93865724ba145878d96319cac580ff06aa15a4ad18f61087e12ec2fc84670f2e161ca114f6181fe1cc4c1385692ea2323e4f6980309311b2e3658c6701fe568c39b8c8f2b16118c2b485cb2f261624aff89ed10b611dc3cc88611ec25a5c59b8ae315862d3c58e831f079a3d1ab4bd62b0dd21db44e188312f2d58aeb7c8b2c9ec32ccc56f8b1916965a5c7b04c8f98ce323cac54fa98f561e6c5e44c8fab461cdc23195a301fe1cdc2e597930ad2163c2c494412e721af480e95ff09ce5d6416982d70c0209647d4843b10ed1b2e633856901fe0cfc15b8c8f2ee21b2ca4394410d9f20842c446cb8d9e1b2cbc84c8f81fe319c2b495a3191e5bf43c784bb2ab35d448e7c2b71026600c22694d527f23472647c2b7067e5bf43c784bb2e72323ca33979310ee4d948e780b3090e51a28e7c2b7008e0fcc0f091ce991f5bf43c784bb2e721cdcb158c8f2ab15ce62b486250b8e1622b15d62b191f4d5c315944110ee06b464756fd8ad25fe2633c0ff2b465bf439287272eae5ce459b8bcd16ca60f4c1c8b8b2c4a11f44e388bb0b3a0244c20886118cd610619f82b726c960f63938ae30e4a2d94bb888610d6a2d3c14b983b163a07247b28319125e3ba448481f103ea065400b86e115861d6c9018e0930795ce6ac5975701fe217cb7e9739302f15b4bf85739aeae568cb7e98172e721e6407f87272b9a1c944308831164e2cac5658b0516462c8423e81c92563151c14b92b10de160fe56b8b1123da2d0ab9cc0ff0e4a5dc49e99738b05760ac5925817adfa60ecac557bf9ece2cc28ffd1ff0dd15d5ebab958aaf2f278cc0b575781fe5bf439387252ee2568cc1d9797203e5d5c5e68b8b16ca2b8c5ea8b1d24061e8423e81c907c21bc4bdf9377158660f6c1e8ba8af2f15b4bcb583d86ae175404081832a3d60ee35a9272adfb5bf4c1cc0ff1042608ac1bc45716cd60c62df8fbcadfb03fcb7e9831306b217caca499988ae28c48b489c10ee21dbc4cc5831adfa03fcc16c85f203d5bf6ad180ff30622ed45bc91250e625bf4ac5512597522e2c5e68a9d14ba28f45b2845708fa151c6de96eb1e8a191c325896512c634f464a8c930d8628c41249124adfb60c45d48bb52b462f3459b80ff15c656544308b4f305a5bf2c18d58b2b4603fcc18873110622c945918b2d08ae5aa2c19cb8716fe2d545b4876d271960c641595a301fe20c45128b3315962ce45248b2d200a2cacb68982d160a07244308b21063260bc49689c31cce1e64743885ab05f0c6414b894913c628246e98e2b1e7e49c490487a5074e4162c16c5712ff160ae5ba8ad1161647b459e55a381fe2174ad195d6b05334dc7b258278b6a608abdfcde101360c7cbdf89909ad3115c17282e300d206546b455a381fe2174ad158238ada608c2d4582582e6033a4ccccd30aee26642bd58238b4a11149fc45fd809200dc31384d70bf9572649689c32b91319e59b8b6515c62d3c6338b1cab9328c4ae44999824a2662c0ad8150b1d60861898afea7f317e49fc8600b03f026c18f82f4b03b32544a2581b879a43c2c0cc5792b4b01ecad240ff81fe57a2c0bcb33159638ac5905815ab2e1802c09cb8518aa2af2c08cba302e62af2c07c1b12c4d6036243941cb0172d2418e8b16b0132e0c3cd8b86afbb2cac5908b05164e5f7455558078af22c92aeac0492ba96016202885ab00701242709620b003096c096803aafff265461157e3965e2ccc5658b21052e5f8abfec53f0a361a52bfdcb0b15ce36ec55457b789ea5edabfcc2b7188547a65e18add23d22d22b7fc33d01653d9e7b396fe81ff03fcac557f78a5e1f72bf7c5330a5e113abedc049008e1f72bd5c5bd0161551e5978b3316462c9c7d38b30a69b238c0bb40ff80525fdc3eb97ef01fe1ad409397ab0e76551cbb880450ae25f6c9a657958f125e52bfbc0292fde03fcbb8885b1c7a18a47df57b9874653b2aa3c7d509ca583cb1895469f8b1f547e257ab81fe5fbcbb897b92f554d36b18934d0bf15fbeac597ef01fe15c4bf8cfbf20e65e52bf7c0ff2ee25f82bf5c9f72fd3319473357e39596488c58257e18ad25e54bedc789219a5f5e1278c22af9b04fc022579589ce3efcbca94a4af7306bc86657a5a4ae2b8abc3cbf90ddd5d1640786cf05c55ce624c89eca7a71ad402584e52c1e4f4ab95ca6f24b1583e27289ae9c7b480c71e5567ab06216a7cad0cd2b150916272900281ff205c1228bbf176a00a407f8867169e049c7ca873313e227dc4f78d3d18ca305465b8e792c1e2e2c6548bbf10ce2d3cab387990dd211dc4f6958aaacf2a7452e8a3d10b60f2cab393831639583e4f78c1513ee31945df856d0b72590c2d4847701221ba43cc885b07965f8c02284051ea62c72122d67f2b160914b078816adcb011405482b72771583e4f889f71a7a3194b0887992c1d5b1eae286e8ac7b30e412883c4848b00a407f88671f2a0914b1e8816ad73054c0ae80f8ac7b216c4f78cb7182a27dc63283cb10625e9c5128a6f16422c9c6549383160a559ea7384050089091609387330ada091207fd58b2ace1e6440b89f113ee34f463280ff177e2ed4b07c6e91cf25712b00c2410fdd571623b89ecaaeb091c92c5567824e) (ReplayFast.packedGroup 6 0x581cc1e95fd101e044c01b8035025e1e4cc1c85f8b07b17ec300907309fe18eca13879302720b944079839887e1b6ab03d7db10b60564b0385fb0c0241cc27f8793305b1adc36d582b86be457ab48d69116162cf4558831b16da2da459e8b0b15625b4e86795cd9a6e37fa86fd5cd2b2a217c86f55cdb05a437aad6c6ab26e137fe18d8dfea59f270c4fa86ef032a4b3aad1c311062a2ab286fd59910c25b4c86f8b37177e2de45d48b4f179a568c9e78b01067e0d541ab8b1d15c62b0c1e6982928b54f3e5e68b4f17522cdc1c993cf15860d7c1a59608a79f0e4c187817321e201e41e682c9163a35041a48947279e2b8aad1d0df169e2ed45bc9599166e5b4c07f88292c322b0cae695ad2c56568c58e55adab325b4c86f8b4f01fe20a45bc8bb52c322b0cae68ba902e62f3473695ad16ca180c839854708ae509c34e8d47135201a479b82eb032a324ab15c31b079a2efc5d48173179a2a7451e8b8b224a315404d849b125624c44968cd31a72252483880cd2786107c924801d072a45e2b0ccbbf0b86175c89255cd966e2c041c98bbf179a2ea45bc90f100f205cc19383cb079a0b2442d8b1d124624946a0879918ca34e44a38e13084a024414b830706162b8c4078811037a075c73897ef0dda57143ee50dfada65864ae6833f06aa59fcb1596192b9a0d5419f96d321be2cacc0ad83f1749437eb6996192b9a0cfc1aa981506ae4d6407f982b0ada39c475a90df10622c8c802938cb05760544188aab2f2e2c12c0ad82b16e15736b0891d301fe20a4b6998150b86175c02d967f0c2a60ccae68f4528e16056b3f805b2c3203fcb698831200a2aac9c68b231cda5e5c58295a3856e15c4ad195fd26fb180483984ff284e4df431d5797964e2c840b98b33200a29245378a250c2a026c18d9815208648241d3979713521a7434b853f0a8a192c450905923c25b144975797964e026c5378a2512fe24b44c5980705ea0bcc71893032f2d6056593809b14de28945048a0d12fe24b44c589ad300e0bd41798f731c625e5e03693f0ac335b4cbcb91d300b658641af834b21ed586630a830f302a2c845758aad2c32260ac0ad05f281660064188aaaaf2f474cb6980ff10622c94596900516422ba49c6940b16463e0455556d390ba5662affcb3b28622d22afed58f05ca0b9cadb9800ab5b03fc41485c30ada5e44ad1c2b70bf6204cac7950105ca5bdc0d692a2ab1f04ac04554dfa3a62ea2a6acb51158a502c5815433aac22d3c9f5d2191585319e5cf8b6d15ae2adc6338b10a7a75584b324f4588fa151c7a2521f958e38ac575521596062d9c90a8ae4a14f2d9c5bd938f17553be6a2f8f3e9d9f20dc57240ff81fe567a64bc3cb27d5161e57e8af515da5634ac78afa8a871ad477c40ff8a865dc407f97e12b1503fe07f959910be161cad180ff0a8656643938ecf192e487c5804c97ab4603fc2a187252b3260e476785870e4e57348538861106260ac5128a6f164e29245658b0516462cacb5496d116422fcc18981c908a60a5c1d190ed00e601ec4c783cb07aa445442d888328661e6464b8e52931f263c99a50a781fe21848534ecfab16568c07f85430e4a5664c1c886127a62d943938ae3169e2e2c23e858716022cdc1c98ecf24532f3414b8ba91586537c91489a0a7a703fcacc88610b0e150c82f8831164a2cac590882d16623b3c8b3d40b15553b3e07f872706963b3c3eb88570faa5ba47844ecf90b64f4ca6a4d87ada6129a2a1c0ff2f2e609c07f97970b0e568c2a187311b0e56647678b37176a2b8c580965b22ce487e430961aa2cf2ea45da8bcd10c22d3c503832526d20a5c1c98d431246350480783cb1212251c95e885b03e2268441187d7037a2b0ca6280449d9f584407f95a30b0e150c39895992b9a1db4430883115962ba459083252b65361e3128ecb0972487c677814f2be1150e6c38b652b462f3407f9797308260f45d4854717162cdc2c38b0108fa2ed454e8a3d0e6e079c2b48861169e0e4c7678a3123fe27044e389c31a7a35044b589ad13c639e4b7585430fda5ac43609285059a459c34e4ecfab46361c5e6979730821e643cd885b178e57fcad64d87ac22610c07f97973082161c6c396a70eda60f44188b0516462ba4595854710c22c841888ecf0f323aaa767c3a30ad2216c41095ad0c0657f4938858f1d9e2822ad6d5ad2be1361ec2180ff2f2e6104b53876d307a20c45918b2b0a8e361c755ceab1461361e2b487990f36216c5988821080a101c0228d8709ca6052c21d5a32b99610607f97972b46407c5e68bb516ca2f545c5847d1ab627049bb8d3d175239e4b9c583d8ad21894b9c95f1087e44d2b15d62b1761586eb0d8b36a1ef20c487b5797ab3203fc2c395a310c260e442f8f959f2a126c3989797166e297454e8bcd176a2b8c5d48b8b1602596c5a78a07064a0a5c1c98923123a35046a1890918ca32dc4a383d1079e07dc65489a123295e5eb0887312b9a1db441896d115962c8457491df14124c127cacf952c22016cae6876d10622cac9c68b22af2315b42fd85f9088a5792b43d687179d5d5e5ba8bb11b5a2d824ccca3d153a2f345da8b6517165be44cc479dabc220ac3ce574385060792b7ccbcd0f422f52b2ed65d21e15a5eaa08ac2ab9314343cb4f95976a44945bc4f6196ea2b7c5d88b19157e)) (q (ReplayFast.packedGroup 6 0x3f445b256f3b05e024c89196f3228961b61938aa8ade72ea45a78a3d153a2e2c5e68a5d2de62b0a8a2c09316f1375e3cd875d1bad448ec178093166e60bc049885d22f9024ec348831164e562c80f8b252da22cac31e8b2126720e8cc3686b516662fcc90c8aab00662c1439285d7057e19e433d804504c6457c42a830f06be2b2c4e28297039215844c783d701265f143ad914481272ccc5658b21074643b40398a6f144a29245048093120e1e8c89197e2b0db29bc5249005165a410c5048f3712fe441497b586b8a0e1582c34c85d203d308630196310af2441411d8c20b0cf18a490142cd9142229443e88f300e60b2416683250355619643e88e112a605d4277854708b9618e8389205228330a48609140a40b1dc4902582f91962cd441888cb17a146460039190a7870c649e156e58eda60baadec4e12b7951361b6944caa53526cb724cc186663302825c56f20954a1602992849f531f8c7d45473805e51ca9b6c3bb26d94a8617980a3014254a2005c00b25414b9619392e4a1ab440486a484da0fa2132a3fc31528fd464683e9190a5f3002c97c50dda33a43724b9cdb312e5275e3bc89d69fc31adc7f052f38ad24bcaadec4032b79436619390d88b0f1b942c3498f8622263ab25c4032c9550ae18c942aab5b1aa4ad6572b944a5caa794c3251e51412e24a904aac3f0ae4b0f5679808e59e2942c0052509547e8af951ea673185c99c4f038cf23c0a5fec57117f957e601c95f8abe71af4af954bda97a03d288cc6052231500633a9400a8770ffca1d586190223ef2bd8c2a92f613ea63728fa8ace316c4b38561d82c25872a39c25f28e5617e2b3930cb0bb14343c953c18ad24f029b6c2b726d940ce1b690329abf104c6af451989da14625eec2bf17b94dbe025936ea69f053c9a7402f84be00bac2dcc2911422fd4b22887c95370d6454d41759b761a5434e864b02e961668b8845cb0af14fc34a405580a60154212585580f6185c87658538c9661460b58696ac8b1e94b22584f8f4a4a94375584d8f462fd23d9c19f183d0f6e1ed87b310a51ebe3d7984b839e1baac24c77b1d714eee3c093bab08b216c18387cd0f965ba2b70d40b072631b45e850f1adc22d6459d8aed21e22abac20cbad16e22e845dd8bb92d522d72968c47725a15ad6b5a8b14b06b0cfc15b808b05c960c663586ea9e8b2dec7a28bceb0532d0c5a496a91675605e5628b0321e22d42367c6cf16053d165db8b8d17822eac7a28b66ad531d749c7513fa27e34dc53e48cb919657f642f9598a79f2d445d58ac521de2c7c5729829219d4df65bc93cf16014ca62b698309fc31b6c7f0844ea1bf06c410f821b054a07927dccb1d1eca2b8a465d58b21be605c4654a039f722da2049ca09140625fc60492c508ee024a711c42b043933f603c831519f9232e4658e23166e21848be4e239c46407a930c5d724c1388e43088cb9c4660d44654e239c46407a8b3c5d50841388e42f88ca9abf568c18d8aa69197357caca937d1195374648481f094cb0f340b9809b063637fc498892d1a722524066945b08460054571828b1ba1232e86f88cb14ca1adc9394a659abe2efc86f88cb10ba2f3407f8e2316f22d3c59b8b1d2b1629941ab916715c6582418c82971eca07241c8892b125e334c48485791d4207c28b3c6b5308929965b28b8b1586176c5328cd115c5388e5a78b8b17522de459b95fd163a6104711983d1585388e0b9809b063637fc495893119a634e445d8577019a167422880151c45232e6af95951abe2d3c59b8b0116f22e2c5df8ba9153a297451e90df01fe21745e693cf10525aa417696f31586175c5b2958b25461ad42a396f301fe3b74323864b119626a44f1869d02e2459c22884530db61d6c3f68e090f4a4ca2465c47d12fe262c4e191050b3a28c405287a511955bce1c9817300f20c9c8788daf21da0f441e7891d124a350465b89ad128e3dcc2128bf5052a4302b54c0ff1abe2de45808bbf17522d3c42e93cf10522f3459b8b8b153a297451e8b1d079a341456185d716ca3b449bed58b2547180c7df4ed1879a0c441c990ed1dba01ec323864b1da2252420e8295051e2fd4614845322cf5bcc2bb4ed1925a3b426afd67f203e459c86f80ff1abe2174b54833f056e20a42ed9273101a1ad4b03937d2b2e585c17281b325455aa607f90df22ce217402d8831144a29bc59596d1164e2c845748b23166611f42a3882d2d522cc422884530d6a1b6c3ad93051412282c50689671dd226b42538e090d3a3cfcc244d5fa2ce437c07f8d5f10622cac5908b23160a2174599882d0a8e2cc4b5486b508a21b7c36d819503621d6c56583191e7e5f8c48689eab0930a549424d5fa2ce437c07f883116422ba458283a32b16217435a96a908a21b7c36d81950eb607b46af97c4b08f1e944235845a85a5e568f588112f2960e6b4593110ead459e8b3901ea6fb4df42fd5167a1be21748b39839307b0d5c8af58398ae2437cbf880ff21be57f4c209839104a4d649b8516790622c945908b2b21be2ba4c1e803322cd60f64188b2115d20e8c5958b2510ba2ccc86f80ff160a6104188940b1556457c2eb835f26e22b2c00a8297039207d44c7890307963254545885aabfb0cfc15b915f2bfa15c4c1e98438d6a3c62c20ceb5101a36942b08529307f575442d583981fe) (q (ReplayFast.packedGroup 6 0xccb89588196f21d6c3af8b7330ff1ad4b638fc5237560ce4e1898b14f628ac375859b195206f40488c6b306561ee3b998638a8a18643f68f9126093de65ba8b7910ba3de2c19ccc3161505be0b78696a3cf285c4f189a923ce1a6a97bc731003e175c9b852e582d61a6a8f3c85308321fca6b2cd091372359241fc83f17e946be8d78c289c9734f466998629c43384c8d5859a99870aec7104a0382e644bc42649cda3ce39f24b8c3d906224a82478d3bd26222c2a448c3d720b101760b9985320b201dc02e85788a33026c469898b13864bc471893030dd601b466144d192fe234c49092e485870a3c3f740118026003c00888908323392c40a809303222c044158b03253a5b1ca198227b0d21eda0c8ce4b10ee392c40a809306da178c1618b8b17522efc5bc8b4f147a297454e8bb5179a4494c3c8bc7201e280c3cd89cd13c6431c3f787ed052a0a3c29f85190c964ce4454802d122225c42688745044e064400086eb143e4bda28cc53f0f362fd482c88f111f201ec99c914310fe14644bd8745192a064461251bbb0d20112501c9c31242234c4bf8f3709362ed45df8bcd17522a7451e8bc71bd238cc745845115c64b9423b8731158658648dd42c39c96205404982c330f2594a161ce4b14062054049987b0eda0b0c50491d3105a1854982987916910b0e3b68f3712fe34ac36182c31686292c539861530310b0e617876d1e6e39f4a0582c330662b4c559987d8bae3b163988ec4858718544c5897f1e6e15e48a19105232e0b0ac3dc82d178661e6a199877b0d261d6b638044b0d3011c33d8b6f89ce576a501c81501262cf45b78b75074620b45b994331406282493886032d8e011433d8fbead8f1f5c11886bd2c57139c3ac4a03905a2dcc3b68f371316270c8ef86c315a2114450154338cf24af427287d50ae231dc30090732b920e043aa4a0396e22054049976b1406216c90ac7992d8d280e31e867b2d3e58ac3988b0b1406175c76242c387461db49388d2b25ee283c161889500a93d2e83995c89c97217491d8f4b10ba2054049921517aa2efc5bc8bb52ae213949da8e4b0c0617fc951c10f0d7a2a3a725d561153a297451e8b4f17522f545c587e32866392c58e4f4b90ba48ec40a809310ba4a8c342868902be05846f2863d0fc63d2c5c58bd517522efc5bc8b4f147a297454e8bb5163a55c47258603276a139c89a4de585760c1c6f2830ca547217491d885d102a024c90a8b8b17aa2ea45df8b79169e2ed4ab0957125462c74988c2bb19c14a8e54e8a5d147a1f8c9518e4b86220f6472593111352285c34a985307b6214c3d888ad12ea152c925897b182a4a82988c97f125a262c8828dd5266a16640e79310a86755845d48b8b2866392c1a5987316c9485642e8f4b90561f8c5e08b7b171a2eac5a88bb70c2a502c5629869163e0d2cc398b6708fa115c6298f4b242a25ec4c081950e5a32544b49593094a06f400a821ab0e71cac7c0586996f62eac1d186151542297c51f8b8d062243b4c2a986913522824c298849241261cc3bb88a10c8e22b40e783d5266a24ac6a0877b058d61ce725869509e6464428b85131dfd61a65bd8bab0c2a43b45508a5f12fe2484aa69831ab4a0b1a8dac4e5236a2a3ac03c047022217ec3008feb20e60e342738234a2fb20ac58e5123a2fa232c3329122af2f1c9c8f556f38ba22762b49c041171945f68be88caa29306c4aab4093812645245e85557843e086c13b81e49be305cc18d8dff1be24bc28a4c0932c253b4635a914881273b440494f85963e2b94562969303920c7c04d901697e7555c5e747398a264642049d59f01263e1457487390ae22cdcbfc903c8e732c9c5958b2114de2894465863d160a5bcc599873916721e841ec8853142e262c4e18f970b3211fcc184739ade62ccc5828b21164e232c31e86790cf60114131979715961ce459696d117e62caa39ccb27165629bc5128a49166e5b44b728f3712fe262c69598070b3616640cc80610e715e5e5908b2b16662c9cbcb96d117e72fcc75d983d15555e5e5998b27164a2cb46de8b231a62175c59b979715555bcec348b36ad7f0784a024f8581265afcb798f8510ed61c66358c24b05f38c47268dfe9f0b232c33d86792de618f47c2883117162c040228bcd080a501468e8571037a02442cd898d18ca3094bfc8bc6ac571cc41a4882910b201142eb81d701660c2a7c2c83117162ea454e8a5d169e2c040228bcd163a098cc178ae32c5659945b2898d1322262c23e854712d224cc4d48eff094e1a6c6ff87a3003205ac7c2582f852e3d9418c892f126224b44848c651176252465489731ba63e12b15cba917162f343988d310bae2b0c532962b17695bce42e9180ad5338ac4df8e668127024caf45311839a298a049d82f01261994891982f012645f633291808007117404a8002a28b4c443a94093ab3e024c768c8611da2448eb648b389da321848c04093b05e024c59b982f012645f4c179123228a024c31e86792de63b445c54f958f365aa2768cb4f1f2a3b4401984992cca2634ac5896930df5bac9bec45113d941ee584907b159d3b461c982bf175228f454e8bcd26fa297458e915f06222d94b328ed1131226346a08969059215d4b754f95857e61bc1a58bb51f2a5864414586f87260afc5d48bcd26fa2ed4b048dbd2c32) (ReplayFast.packedGroup 6 0x39a247bca1d02e60c9c03c81e70d7e23dc4c888bd294123de0f386bf143a01e419381731b7637343098f7311ee271c69c8a4f019d23de0b9832700f2079c35f8a4f08ba033c4ac88d111ee35045259881232e2c7c535864926ce0f6c4454a4b864e394c6d78e69073e06aa50ecac50c924ef481441758d7e28744c4898d1322334c63288bd2e265f34a058a4302e92876525897b130a325445e89272e265f341d1861530a61bac6548daf143a29845548bf9062248e2525c7271496271c69c97cd281618549629305105a11443ad8f271579292e42e91970d7e5c4c0ba8327281605cc6e68bcd2f9a2a7458e8f7330b2233c04d8953182a47820bacd0913d62b0c554987b0c2a4b14729910520f1000e4788191102a024c4bf892d1316270c0018174944f21745a84175968629cc5258a2715d61afc0ba8b510c923e5c6d98599167611dc7788acd230a46545568033160e0c4c05181c901420bc41f18a62a32b36ec6e6809523293bc659d8ef1155a175c8de84512d753bc6048809b310e2c1a0bacb4315d629cc5258a27169e5aec30a8dbb220a2ab4b408acd10ba46145a5887d11c2254c0ba847d1b661bc43238ef082eb44148a186bf311661642a289e9135a05d2b40d82b14622ceaa50cdbb1b9a033c3098a4ea0c72d9c0198b1ea05362045544e45902a30bc0494d979132228400d81a103ed25c6403803314d5000e4b887e3000621da527c01d20c61172001c97111e2064440a8093000625fc5808af5258a18542bc8a21148a270c4b386bf149e2b1c8c28e45154e365c4e180332e0139160b9806d1c8a3b5e23e90289c8b21f44a9907930b2151472289e8949f270c4bf8b0115ea18542bc8a4f3056365e5188aec949f079c5108a4513862a9c0b9806d2e262b9c51889c311a6357c729809b10fa52840664003902a024c0c888f1149e2ea454e8a3d125a1afcc468ae3064a000c6cb8b1d2d3e072476b4d97938600ccb5540039386461452e8a3d11a625fc56196972d0201e40b98e130c26365c001588d9386234cbe6982b2d555f365d48ac300f20c9c70997f301220aec1ff8349060d293e4b88815012606444788a4f185d5cfe3ad875f30fe2e8a91dc82d15b9293e4bf8615220a262c8cb92c52816345440a80931386259c35f923b30f65cfcc45849b08fa014452786f12f9a06f41a59082b1171afc83c91851ca66226567803315915cfe4e18aa5230a28c483c523b92fe441440a809312ce5cfcc15880724765f34c40c5712fcb1adc78a57cd938628c4584573f938625fc530923b2ff65c4e1a48dc9210548ee4e1898b125a37543758ca917f13de66908b18949f262c2cc86470b3a052c4bf91051a12270c5fc86f292e3293c91d8815012630bc4788a4f12fe06446848f792e26262c4968970ae2725fc96284512aa24e74aaac71f1da13de64788a4f03224ec47bc51958c2641e27bcc97f179a5a046edc71f2aa9293e8aa8191232a23c45278aef1bb625fc68a89c312fe1854882885d152e2b7cb4f8b1900663de2b4fc9c3230a24b40e48dd50de24cd41ea8a62949f293c4785195a32a48ec8ca819111e25a7c61d897f1a12262c496971312e32a745ea956127a61664019847f12e22c72b89c72712fe4b1422895a71da24e72b4fc8f1232a0644490969f17522adc1d18daead3f4ec4393897f179a5a04aaac4511da2569a9d8d40b10562b128cac8f1032245544e18a4f305621747bcd5550dd1293e5778a4f1bb721745d24aef90ba2f32527d40b13d7217455f48f1832220540498b71167a2bbc7bc89eb129226a44f18a09142e23c43cd87a30f422dcc5bd86b531022de49828b6d0c32186c1d18a4f1bb62b44192829727623cfa6edd82b1bb5293e5b68a4f14f628ac5a9973f1c124fcc0b58fe78c961a6a6edca4f14f628ac5589883064e05cc7f68b0b084a0f5c9f948f1967a2db47bc88f115a20a5c71587f32e7e376c0198b0b3102236c5bd4ddb96da2cf456882970fe615147158aef0d7e2ac4b578ddb073e0e841d18fe716f523c65b688f116f662045b68ddb15621fb4c15973e9bb705cc5778327149e28ac5bc9881260a20b49c094bf0fde1fb430d8b7307960a3c82c96c7257a5f324f5c1911ef22bbc4838921125a259c4c597e5102a024c5b887a116f662045bc87a30f4a376c59e8ad1052e0c941d18b6d16e262248ca8b531c1227844f5969f1a22225498286910849465605d8ad1064a293c53d849b00662c2cb898dd5232a07d2c44cb3d15a20a5c19283a3149e28ac55896af128e252c6888ee9260a21443fa868f0b361d3404c90589bb72054049872716e21e845bd879b16e65b1c35a87e3167a376c1af982b16a65cfc23e84a7002a527cc4181e49bb71e64558832731062c2c6ed925118a9376e5588b0b209e1b9c6ed48f18c9220cc4788b72afcb064440a809316e23de4bf29832b10f37246614fe794f628ac45489d10efe1cfc7f358338fc621dabf2cb3d1ef22bbc5bc98812fca60cac31c61b0c324fcabf2cb6d0c96191c1d189c31242293c53d8a2b30c62ac4bf28ad1064a0a5c7158ef713c21a44c42cd1126095f96c1597e4b0c7618c1d1832702e63bdc42893f29def1fbc77b8424b10715c478a4e978a8a186434a8e97260960cec408b3d16f20e8c4e18b6d14622d4cc198ad11c5627ac44a86eb2d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x465c22888c90efe20fc2cd86b50c7a4ad458b48c992e2298241fc7431316465c4bf87a30f4a1e643bf859b0b3a18f423e92b52ff62c24392982b21491dfe1d18f4d02d6614c0a489a71362344444a93bf26091d0e3d187a50f3226a45049853260a1f943ba87730d3a1a54008805302e218f45fa92b5144630a20bacaef14ba2a74580884b0f320db42f1879b0f4a1e8c5e39311163a05d44968dd5107d05d65e39311163a297454e884b06da178c4d4817530a620fa11fc39f20b105d64a48b01047e2b0c1888a5d153a28f430986170efe05d457182970392374c5fa90c10e9a06846e8892282eb28244d481e702ea151c3a1477f8c7a192c348885b27e63c1a3a1c47d1b661a6c4c6816b12d2447c458423f813634149288e20844f23c440a8093032260cc113882b16062f3c38f8a1d047e28244bf8ddb258909ceaaa95a6847f1854982875b1b9a5542113c19100061e64b7c8bd52b9655543c08bf08007064440a809300062d3c4158b5126ea06fe35a80592ed61f54061d60f09ca1d642b8944e80b35b1c028d2bd2375000e0018e44804f47c411a4003902a024c0c880270186000c4f18051158e45545808e2b253a1d6c35a96c71f8a089a028c0270186000c50489e313522524478805900a20c440df83a30c2a0154c2a985321da001c0088f011462191c4e08cd31a82225c0f68a4b0ef5014623e81bf0c2a4c14c2980111e0228c4a0586471382271c669896b117634248a18897220a15e4028859d149602943bd88c9119a30a444188a7047e072c45c41bf95c64a6457740598322009c061800311e201641888a0913c626a44a4827307461854982882d00aa43b4c29875b00221d0c0df8e67138235045394743959e2b743928dcc84e71afc51e8ae3153a2974577831113c6252471582971ba61fcc46d8273130627aa139c545052e07241cf83a1115241644e883d50efe1d0c13949eb8a7e151418882971ba6615420e83d5115a336482c48db8c2e1a4ca0b8e7720b101660c880270186000c4f189a9129223c440a809311b61854c29940b1bca06fc4f580590066217458c41bfa81618541d1987b270206fa6f2d889154906fe8ce8011064a0a5cc2a90ed0fe6001c039905918522284c27889b1392006c43e890d037d236e5718b65163a39a43928ac315de0a5c71589a10eb60e4417f89950d6e1b72013c003142e20540498027160620cc46d8a4f95f64c4457340278322030c47880031412278c4d488150126009c24d847d2e622f545728a1d074618549828325039220b4c29875b0de261545e489c10d6a3c0466988f70c8e225c38f8a4e943b2f5458f82bb105a2f249da8a2c804f23c40618003142e28240c888150126009c50e88db0c2a4c145b3882d0eb61c945e48dcd8d6a23da013ca171e4e373401386491056214cab88bcd163a2b0c1e586b50f0248dc71080911bc93c9e831882b1cd1009e50b89e3135225240138f2717aa2b945628f7987464272793c9e3233a285c4d489490c9220ac98483db260e479c99c8a3d15c62974561853f27e641641cf89a0804f418c415919d0d7e02ecc449063064a38ac14b864910664c241ed93070fe64ce429f8011007e22b44e8877f004e33663a68d8f1b2d030e478800313c626a40618a67148a288466c8aed1e4e455458085470c2a1fb434e98531cca1dcc0b8864714953c9e5769731160533660618a21148a23c40018a09135225240c88815012633648aa982b16022a9c30a929d02e61ad434e988315ce357c73b805d0eea481a73bc3d5051e108a66cc0c30006285c0c8881501262c0c324883310a62bec1ec86b531062b9a47bc3a30dba23dc36d4c0ba2fa2c7a47bc451032a4b1466c81ec818706444788003142e278c40a8093018623dc73b8c0b08fa34248a18a31138e34e44b588bb2f9a01448cd91971b66502c323864b149627aa73bd7311b9b4ec45ea48f788fa2054049835f11ee217473b847d1a12450c6e68a311382271c4e48d4112d622ec49980512336465c6d98dd50c8e292cb788bcd0af20e8c5394dcda286342423e8a31138e25ac45d80512336465c6d9859d0c8e192c0488f791497151c52548f791ee302e605897a91ef450cb988aa114be11f424d88f7163e0c4451889c1138e27246a0896b117624cc8cd8db31baa191c52787e3143a0e8c30a90ed14e71dec0f64a4f9542297c51f8bcf27e6552247bc81501260aec2b88a2d2b4d030e478819103ce000c50b8a0913c626a440a8093018602ec0ba88f712f6325465b8a73232e19247cb93090b3241f41ed885308fe0f6452748f7902a024c0c888f1000626a44f18a09142e030c0ba835f1b9a418c3248853079623dc4c68c650dd606f4778982b16113bc615d83049cd32c740198b6491ef2054049817520c619241ed930901761afc8cb88f7138e25ac4b88f970b3211fc45388b1119a255c0528073220a15ec309845c9b9b236c539d82b16cd23de8cb80bb03ce23dc83186491f2e4c242cc907d07b611fc527c03f114e1bac47f88cd03a2000405248f7a32e1afc72988f71439292e9f987f2943b2f54ab093bc91ef342430a9305258a441427b907882eb60ac5b2976d260a20b43ad987f16bd030e0f38175143a01e4193817311ee25ec4c28c95196e22f449391970186384c0678095003a226443e86eb031e) (ReplayFast.packedGroup 6 0x185440a809306da4c444158b0317822edcaf58a3f14be2a845e78f45163e1db41ad89b9158a01e418a8c411b7621fc87686470c96260422c83ab07525b1461549b98e623e0228cc0111ef630ec001881501260db45df8b01176a28f45ea9561153a29745e696f91b7a2d944dc917d17e62b0c1ae8519149e2b8a5f9ce31131226446a088bd28fd293e3988f7b19b220a24dccbd507d20d146aa8ef1012206f40188efd1aad0046001886b000621840018815012600447fb81b306a20ae41d982e52b4e0ecc15c826f1c0a00ec31a83ed07d604e402287a989ca30f2008c00310d6000c43095a7000621847bd8011000d1936087920284df15c4137401180222054049800326221ad48e9882b16062c7c3d48ae5039226e440884e70c9a480c08786010c7a2fcc7c28a1986ba457a4dcc82b16064c4458f8ae506261ad49da826f28ae38141e582f1125624bc6698c65258a564c228872521491ea640a8093262220ac58f91d30c2a1ad43d4881109ce1934901810f0bfe180409a863d202a2fcc6208fad15891ea640a809300064c444158b1f23a64ed413794571c0a0fb41f5804503ca13943d4863d0bf21804448c10f0c751ea61ad87270c2a2fcc6208ac5003e388a008cba9102a024c9888b1d2df22f3452e8a9d2ac22f5451e8b010d6a146457180111022139c3269203021e17fc3018c411dba2b0cc158b648c9b139c76490230ea1146618981c920321bac7808eff0136028c4e089c71392319423f8cd3135a243450c9143260e1ea44568d9705262282008c0032ac22f5440a80930e4e00449018787076e043c702838d07961d2c42993b50bfe285c3018139026a25fc4c5969724c24f4a008c6b50dba06bc9da826f28ae00ec7028fb3021e0fb402284e5257e1802001c8150126000c0088a4f00ba2174c3c405d8ece2e12008d6930007000c6e6885d2b4d000e6e68f830a32373452788150126000c44888db2c9e403c6f2964f2e2a403c15c864d061e0d5c008805c8c9b5c546258e210c9a0e4417182e5032a01a469589b90af11936b8a8e211bb621240348a0905ce3cdc75f40119c423594625882d00222d2455e8a9315ba2c5c1d283a71d765aa4b7286470c961e9479b864d17e938865a78bc7163a1dfc5714c4b8c2a312c58e405d91b6403cb8a8ddb2e3215d46f2805d1092283c44a882d16926044b8e405d978e1e6c02e4ddb91b6376c6f2cb4318fa2c44b548ad69bb727ac625857912f625fc64a8a0910922f1cae18ae298974fdc30a879b169e5aa4571489180062054049887707fe3474048833f210606f428c8dcd149e0ae47f981e100d20a1495a863d2c9e312cb46859b18962634bb993f68a3314646e68f828a33000c1aa8dcd149e20540498877201e0ae46ed85192ac60b940ca81ad0f6e587c01b81112a46563c0c48fad2e2a2244b8f975691230b9403488910af225ec4c08c9518ae34acb1248919ad25db228cc815012630bc40a8093000637345278877201e0e44b8a88912c9e236c1aa8de50e6234c42eb85190f321e6c5a48bc7157a604458b884906363aec507863d112a4a6c42d451980ba21245048a0b1e6e270c7748d2b0dd63c7c3f7405d802235945a78a9d163a2b0c18d81731dee146414782951352017434e4de59b5a525c50e4891ad1a5bc49fb879b23ae5db469885d71aca004461786150c2e2d3c54e8b1d15860c6c0b98ef70a320a3c14a894913c6107c44887ec9bb7205404982b907fe526c6ed8235049e58b26edc81501260ffc68e900f05720e3ca92967b25ce19e4bb38571256a3ad4301879925ee5d5cb8a9499271e475c5d04dd185c20e326e6c8150126000c682c2b919c13366b0c8bb498f74fec5ea4a97989e00ea539c7972b9231ea3c5c78b1f1d293e35b8a4e8eff1e6c3bf4a5b8d2a20b484d4a4f902a024c9f3800292e300dc4b84a1d979a2d945348bc693d72c744e8c82d162d25c601a879291e329a459d48db977220b45df483f8c2a3aea3f0c0350366322a3dbd35f0076043cb0f477fab8626fc715474386ae0642137c6b50f0e137c26a87e0844f1c9c1aa942c83230ae49af936105ca06cc040803a82eb1b8425d86dc800720540498191000605d45c581bf20a505d6b498003832220540498003000e2efc0df9410800f55a45e04003902a024c6178815012606440018007169e030c42e81bf16961e6c5a440c390562d42003c81501260644001879911e2089c4258175000e45541d180c304de1d0c323864b10ba2a5c52d888b13ba20b43dc426f84d209c4137898e8e870e8c30a831121da212c3a18921125a262c0f68dd5232e20b402b885d134e2a5c3bd4743909626a4c29882d0e86015a061c0c30cf219ec022885d2d8e59323a1c85d14b5030e42e92b51631015e83e86950a2e01569ad87b8800f205404987990d7e1e6c3a1800715f61ad4b6380530cf2490a029d6c710b6100c06187b6800f1e8c3d286150f320e8c188985521da001c3bf897f125a262c41f805700a60154466d1750d3920fe8cb8dd5258a0e8c30a831121da01cc00388b112ae20fc31e885b07964cd4464c1cd17ed20fe30a8edd08ba13dc74b477f87461e944a489a91412015498287e70fca1dd43b9841d0d2a30a400891148e871e6c40a8093149e1e8c3d2879b0c2a1e643a1897f12ce262c962940b220a)) (q (ReplayFast.packedGroup 6 0x232c2b682b30c9a0ae450188128c9b000c137867511960acc28c864d2f223594a198ea91986376cb8a900f0c060db443f91d7253a170c0588e1108ee14cc7db83cb1cc6003c53d8a9116e129ee7b08c671e2229ec5468ad09e2343c4a0595fe9d53000c137864d1042475a731cf8311b6398c94e8ea923fa4e3487d4ea996c22cec5af83112851398e5d48bcd16ca3e545e34cc380963e1450fc0b1298d1936001826f0cea232c28c82b32f22359402284012d8e3edc80787990502610498e863b09fe3c4423b86e91386278c640979b105a46545bc45198092317cc3497da8567000c1378675119635942b682bb256a3c5428c8799056619345449807143e50cc80797151d5220b47314a1f8cea4ad454c844921062094b2142b3800609bc33a88cb0a32008c95a87991aca0d2466193111c5e02bc022900f30825d9caef907310420acc10f81952e2a1b1450f97129acb000c137867511965944bc890731aca457c81191e72375408e001826f0cea232cbc890732045479e2b68a2d257a0dfc68d51d78922590a8afd6c72047617435b90229acb000c1378675119659442b687271f0a3364011915f23ae012c0f28d64a3af01142008fb7153209ec9cc515f809261a4b03426f84de566286cc037006a1e5a853c2850eb141f62e185a4a0b728dc52c8a93185509be13795a6a04715b440982b9036a1b74bb88c3e84df0f6c435800307b6408c13793290cee16fc892836d0ada1344670888114320ae422895f684df0f6c435826f00063dec82d86730cee429a82dd07d04df000c892905b04de436433b867307b65d6c00191250ada416c13790d90cee19cc1ed9457008a08c41c584e70bde004286cc0030ada457cbc8502387b643647e3886b2b4e408c83e519b9a562eda86cd0d92b4e408e00183db10d619dc339835b22fa084481190a79876011411886bd09ce308c3ac875b0f3246544158bcf214e2eda8cacbb5179a4e3c5b2502380060f6c1ad917d224a3fd439390230b8609bc01194572aae06bc01d810f1e660fac118838aa1b34364ad351758092011c08895db046a13fc66a50d980060f6c892835b22fa5e4483990d922ea008c83e872d222945f62df8fd0a0fb000c2b68e71224a41f28bac0030ada0f6c892886b2f2209bc8afc63b021e33c286cc0030ada0f6c1ad91250b8639847fa8e7120fb5e445018f4b2eb1418e153903183ae08727ead3cf16713ee659b8fb9169d0f6e1ed95989cc31cb47c243db87b6569a6e8d7c1071934165df8b01169e2b8c9638b1c87b7000c1ed88771a0a1af42738f330f8649fa682c56d1ce222021edc3db2b4d280e22684491e210f6e68283da8c9b15b415c88130c9a0cfc93186b72dee5704ac78dd087b721dc1ed800314062d445728b0317aa0e8c5b3832516f639848318bb69407569c1ed88770006416c501882b1511280e43b800320b60f6c1b6864d105621fe5bc8bb516ca115c49b43db87b62eac5bd800310ee21fc39685bf19a2457c5ea43db87b6569a3d8c0af00890f6e83e800310ee1cb443f85bf19a2126c0f38f85262230c441583da89a302c47ea43db8fc62de45df8a3d15862c045da8b4f163a2a7452e83d909a243644d48a17073e0e8466c863d07b6214c3d88a0290ff41f443f90311a0a21dc396887f17aa2eac5bd800322bf3e14a6a487f90fe455668295a69e2315b4af2860090ff449483e88772b4e3e34001872d1f0a30c439f882b0fc628f45618b01176a2d3c58e8b65153a3c4403c83d908ae184c30b90d9073e42dc43f51158376555a788ca3d15862c045da8b4f163a2d9454e807908ae05cc1ec8f111a8e43644c08541073e0e8462b90b70d85330e88a8349057615b466185af060e0ff42488042a24b4c44ad3511f92f2152a88ac3491c5e3cca878caaf157a50c455c507d90ee000c831d5a720b715b435a95550f0210fc91b972d1e661802814c82b1585408e3968f8500461ad4aaa8781087e48dc3a881e50ffe08727e2c4cb0992140c2b04fb39a7a56027d6c35719d93e6659c90ef16f6605c5d54f8f8e623e161af8cec9f032cf4558831b16153d16393835522913c9e8788b229e3f3ad45a44f07973e2e945ac8dc517453c0664e80431a393bf61a48fd09de320dc5904ec9905a2e8a75fcbc716022d3c5e694e315c53ad65d1981121361a6a754cb3d30522d2a6edcddb1615398e57d8bc3139a2b72722c443099138be15d83fb1c5d388e1888319158d37965738b17160e2c64a718ac89bb72c5c5898b1516222c647ca8b089b9b0c441794dbd8a5618026b2c825293d33662b685a50b5211148e38600989715b42d284450bf129fe13d821c9373097c1e4479d8a1611d2326c2bb015a0d2c9b245198b8615b4056905b2805004635a8ea90c9a17fa001c00310c25a4c001886b0006218428c800306a2205404982b9076600447fb800714fe4db41f48d05306a0e1c3ce89b92b8129fe00880030a323dec61d8351102a024c15c83b305ca01a47fb819514fe18542bc898118ae550c695939c94ff000c28c80111ef60d4440a809305720ecc1728ff7176a2f54ab08b1d2df2449453f89b92b822b8c1c381c90796398a53fd58f1586301471883cb131629fa28cc00310c214625f9ca9d163a2fcc5614519ab4e000c4308518949f32dc7cc45198022000c61d8f7b0a32) (ReplayFast.packedGroup 6 0x1224809515f94020622878c84f0d76279442782011fd6011442785711ce22fea7f5c40126493b965b696af16e9398e5a78ae324522d926bac10f192206240794cdfab0e337666f882d1cc53106100884f0d762a025f9c5050ac12a065028c85264a0112502c7d922bd279642f8201909e1aec100464f805e202a100ca0510d615c43278feb2b4e213c33382010e1a1c642738d75226a1bdc83995c90ea108063278a051fd63c540b081112b4e30140aa815f0cee199c4278bf3145a139c89a8a81040210f436f86db214a480c017835b263a10ec3a489e484031c149e8844f06b611a47fa94570c76176c21d8139040203c25f9c64f1fd619dc5028161022230140aa815f0cce18f45f98ee508ee111489a860318823372772cfeb17e6569c6bac4e7089e11d489a4cdd804a498c4158b791716337c665835d27d93106108926310562f345da8b6517523b946ba8e6488eb142423a4bf3ab4e139c3278feb0cce213c5028161226a180c0888c050cee011c31e84890e0a113c284974903be43c41088bf3171a2c0c58f8c4115892fce1b6882b185e33745808bb517e62e2a7f5c571109e193cad38feb240e47f402291fd0e365c9c78a81dea40f4a6c9194feb909e47f425f4cf18bee136c66a4a05909e193c9038713253618f42b88e192b4e1ef4861870308ee06f496386670cee139c89a87510c063fac3ad8987057633c45c68b5116062f542cc8a05260933c64158cf125ef2d3c1ec8b1ca58f47f4022529b8a6214d43805263971a2eac5e78edb16cd490e2cc8b86a473142c98952378bee113a903d20710ed48ce344849518f5009e013838ea40f213c32784bf2b4e47f63e982312c5547de13d82770e05475e13e82810e05193e42796470c9d3afe5c68b03163e29f456245f18be258c2465cebf1769193e327884f1196569c27287d12c1e15c4b1885f89197193c43488caa24708bc3c287529197232cad350fb89ce400a465c64f109e15c446597470c9a448c3c484e7008a1f4c801464f909e1aec3274fe39fd631d2726c0371fc533c65c59561163a2c045a785991c9a4cd2327ccf10c9e569c427871321f615c48da50fb909e19346424cf1909e1aec67850f186ba284a678c64f19e215c4bb1881299e3475c67850a396a2428c5724cf1a1e2569c2b8884f0e1a193c67883811f7e3d2c61150f18c9e213c642864d21e215c40888f30990b31ec0218c850e05193e327884f0e261aec87d87c722bf124c38050fb90d643ea0c6c0b5031a058a87dc84f0e26457c2b88ed321f61114aed86010f92043c381863b04ee1434282880aa3cf111463d515fa24624a408791558ae233c287dd073109e1c4c38287010f922a642b88235022238643a5cfeb0715193e42791d722aa193c3a5915e97f7124c5fd474b809641cc386874b30ba1b6c28482352e5d1d2e3e884932119193ead39155109e21dc326864f1e9643ea327d1230f0e480c327810f263a20443a58600a3af1aec427515fab4e3d2c7dd51559f7e569a892c04b009215c4b1785f8a247193487dd2ed008943c63828701050a1f7a814c48927a13ce674d84c69da717e42fd8445022231ee3828a990e012a06244846513d9285e297852b0e01280e38185330e09213e427885f000527fe4f18e2b247527366af986c86ff18041bf89838d6e204a47dc045069238ba465c0390c4e51ba427c003002219842b6921d090e569c00180110cc2232c2b6921d088a16ec62596312b76213c7bd84772622280c61187590eb61e6447d882b17822d9c8fe8bb691f72d945df91fd1769213e2b68661243a16ec62584450c5258c463395a68023000c891800310da000c434915500211b3e5df8bd5163a341457196f90d5f5fa44974041976a2f345a78b01139a2b8a008c36d0022449463d91250022000c42786af18163dec24d868d0bc6079c47d9571002244943578003109e178c346849b1ef6302c0f388fb00821b3c31e9779142e262c718902891f72e3451f8aa1179e2d445db8bd516062b146af876d074647dc4c189ff11f6116430f8923124a315c7748d39240a4f5491946cf8d5e449460580411f7e180c4158b4f15865a5c7698a808d5f1b3c023912500220db4427800318f61744398801f06be4dc43578f488d9f4494008836d109e1b3c3988c7a8d9f569c00190f11f2a011427280030cc6213c00885d1090a1af47df89ed0c0658c422896490eb620a41878f3910562d4458183a30d9d3ce65da8f392d2d43c6892801106da213c8788c7babea31ea878c731003e0d7c75440118006213c00895a6a0472cfcb478b06802315c435a84e708ca5d54c3380109f2b199c3264f618d6a3c4623290a49d530794a4f484f800621a44274e63ab7e2eba6edc2311f15337e5bc8bb516ca2c045718cdf158535963c086b5246d2666115974c909f000c8918003109e1a844cc4c678d6a08bc9018756909f266431e8c670006178c3468f7b109e20ac5e08b8d16ce2f3c5db8db3270e3c5a661c0b901e9319ead3857109ce0042548c023043d29ee43f86db0a0200ea4ccc0031332569c2b886bd09ce3efc3138475200627b4bf784989333569c00186b51f7e18a4b18920309ce592243fc6df04ba1b6a427c999177d1936023804916dd0ace1af8ff48007000c13782b30b7e213a159c26f10c22174001826f0cea))) (q (q (ReplayFast.packedGroup 6 0x27846b9869b0d3a3824325986294ff2174807885f149a29fc6af85872c9a320465fd497105a2af45c2817308fa29a46ec809b14ca1e649288d3694ff217c42e8a4d0a8601d4b268ec9292e2174807905314d22af494a944110ba217c23e8a6914ca18f4ba64a659d6a3ac48274a4d96222c247128b0c8a8701d442e885f2022150c5328a7f197e293455d8ba117062be402c8a7782e6026c52ac3cb1a6d29361b6885f149a29545438b9f15ea2a3456b4a4d96c229345528ad315b22b3c563817301361db469b8dd907963f7a526c36d052e387c6eb8a4d14ee2bb45468b5a9c3f29845218aa7151a2ae26ebc1c9002e07d44818c1505e20f2c02c4cbf96222c245738b131592151c3b691df22412d86b638c4894ff504434fc82d0d3d299603a82b9203a21742a1901110be403c5328abb15b62e845c18b5d162a05cc14b80170136382465f80cc94cb403c2a1869f0f3648e234fcabd162e2e145af8ea315b9150e5dd8abf16322e1c83d8b6080eb01d4c13869f00ea03fc2e7882906be217c430885d17ca58e4b0d856921ee375c532854311e1299634f807501fe173c414835f10ba21845f2885f2c72586c87b8dd723a60e8c5328b27165e2ccc5828b23159611f414b81c9131e0f2c42d87992561299634f807501fe173c414835f10c221745f296391062586a34fc075304e1a7a4fec6b526f51a7e03a80ff10ba217c43085690d3e2cdc5df8bcd169e2ea458e8ac317160f340b9831b1bfe026c89f8931125a299469c8949176a03349e1801515c6387c53f469f90c2400434f8dd710be27f48e94dd78b9601d407f856918e71adc9bd49fd90ba01d407f869f0b9620a418789fd26ce3a5c1e5885b1bae15a4bed9087087e53424fec5cb00ea03fc42e885f10c215a4010935b26e23a6c2fc862b0ac2575495e469f90c2400442f959118e61a7c2b485432b151b2e35b887e8d3f217c42e802310c23d1434f89fd257a1b2a4fed5d50d9712644fe469fa6c21a7c80897bf0f364c241cb86ca98e7217c42e9361004601d4430939d271e31cc42d879910622c9c5978dd91645375e15e901c94ff03fc1aa8dd710b603fc53f852f210d29fe0228a9914fd31ce9ce80ff0ad20f2c70f8c7302b217ec3019307141e22547fc83a31fda6002639c3cb18e60c3c74bc831164e2c145558ae9013605cc69b4e1f81fe0d546398dd7808e3aa2639d5d50812010c639407590ba217c43086750cf219ec42c885500ea387c5f285cf16022efc5e68ba917160114b0d835f05663b144148bb516ca151c23e8dd7178e139cb83862d2882482c14f82071e910a7e116829f0511387e5f285cf23a6387c76290f70e4a4e1a70fd58b0b9e18f42b484e710622c9c5978b33164611f474b4be58b9e15a49b9808506ae387c2e7835717ca12ec4144e979db6180cb824e25963258fc5348b1680eb21843d9856910c2217c42e863d0cea2154ac580750d6a3ffc8a58e25166e2f345d48b1d15862e2c5b281731bfe151c936869a9c4b217cac8885f10ba19d49b0856910c218f442a958b00ea1ad47ff914b269501d603a87b3af422c8203ac075166e2c74561982f171501d62b49361273a474c9cc85cb106228945248a6f164e2cbc5828aab165a0c6c0b993b115d20e8c74b8075260e180c2c68e3100d2389203aca0f26263d9c44a807500d637743d953b18136172c6988acb039240629ced361200a1db45cf8ab917023d3c5895399a3a64d2e4188b27165e2c14591934b15554e3e9b0869f10624c22478cb4b16921d7c47853878ad2172c8a5847126f618ac224856109854d9e2e58d30a6c32afc58c8ba5170e2ccc7a7d5cd1e9d4d6e81e9263a01e498c5df469f95762b6c5c18b2f162a573434f534b82e611f42a3904f26533ac434d4f679412283c49088951ece3fe289fcb37169e2ea458e8ac3160244fc5c553139412283c490889527463fe2984cb27160a2b2c5918ea315554c1e418930515d14b1e21f84430eb14a561aa9666a4c738845e65239a472414a478cb4b11e22d2291cd2631d92376455f92391785498e5b08b092d522b3a91cca69163241ee7518ade937f26fc94c4d3785e634dca5f4f6787460b1a77bd32f0715161e2c38af891e32d1c5a188f1167d1b2e7b3875f0d962aec56d8ba1168e0a5c0b98ef68d973d9cc0a86cb13c63dbc83d8b3aa33334f42a39198a4671e3c25d522995ba2b3c5348ad29d4711f40e4831f01363a8c6fa52078fa64d2a8f3c7d1048930760ed8349183a103250bca1723cd43c64279239097541f624a907d12693f8e2b884e7210d3f063e9875899bf18042fc812f30051d2e42782010e9619ec20188612a06217c620c111080619ec02380270ae20ae42fd8fe320e63f023a5c20119be1d2c15d884f188243c433c804510465242620ccdf0e9608044278c410cf201143ed81dd1aeb1aec3814cdf90c20802648cb4f15c62d94a888ba88e97080487886750172213c3a587190e3600943868679008a5b1c2b886bb1042208c70c8cde93cb0d5c509474b840243c433c884f0e961acc2b88c7b1c320114644843d0e060764852474b93ca08048788675240e02e433c884f008a1f6c20096c70ae2404c35d84450e06475c70c81d9004a1d2c6488cdc8e971d2c2ff4c91821e32446ba920b2529481e10090f10cf2213c02291fd8fb6) (ReplayFast.packedGroup 6 0x118c03a4a4b969e2b8c5da8b3726d22c0250ed2e706191d8e42e878f00a206fca3385cb0ad220a425d8589053e216432c958a80eb06fc2e5856900ea534232cc2bb14650a7e07f92b5255e420a0dfc05110ba217c4308569037e2efc5a78b8b16ca11f43b18a77166e0a7cc21865916020e4c731846b2fc20d24159429f837e1d8c53b8b3710be2e2c5b28bbf08fa014442e88610ad20a7c50e83490566292a50ecb4f2ff2398c1c98b008ec7217c0df8ba910ba2f345b28547177e2e2c23e8861169e01445e39625143a5c943cd89c3201e11448ff89e30cb2005494c929715c60a2c39383490566087c0d889cc837f1d8c02881bf00b2299442a8bd694cb014402c846b2fc11d8e02881bf00b21d8c4128a6510aa139cbe4970694cb014419f834910ba0c3c02c88611f7e180c82f90010746410c5048921058e20c48714a218ad253423b1c1bf10ba1d8c33c885509321dac4f6476390ba01442b481bf00b20a7c3b1882914ca5fe45104a4b90ba014402c829f0ec620a45329327149529962c08fbe949701442b48059053e28864c18035191d1d8e39b82b301fd0a7e028805910ba173c1a588290e6e03fc33c867b10b2215427380452e0e075c14f944080b30ffc02c41bf837e1d8cac549d1864a2a924e6c983035e087c12c86e2930715a48c1476380a21a7e2b497e48cb301442b485cf069620a4bb885892fca03fc33c85ed093207ba0dfc86110be217447880510ad2403c3c781bf0b9e2f941a588290b0e1cdc25d85890c064c145048a0b13863ba432c80ff256a420c3cc81bd0dd65e7232cc6790cf621642f68499008a075c182880f089d06fe430885f10ba23c402880750b0e06fc1a482b32b164ad41ff82bb2fb602cc18342b38cf219ec42c804503ae406c18541bf8746403cb8a882d157a2b741938f5c80eb01442b482b7067e204c03a844d037e075c22197511892473c32c85f8837f07841428d0b26ca406c42d4075867e0adc64e91d10609014642e885f10c215a403a8051169e2ea453b81bf0cea16d4a3484771f7a2f345df8bc70f362d9466c85471d16270c4f187ed2532403c1598ae2837f01d40288a7710ba217c4308569037e172c34f85cb17162f345df8bc70f362c745a78a9d147a403c5da926326ce3b1458089cd29a22b0c2288de91eaa26cc4dd847f192a305469c86eb1baa5fcc0358bf8837f217c0288ba910ba2f345b28547177e2e2c23e8b1d10c22d3c52e8a9d147a589450e8bc7138e27244e1900f0ec21d8c3cd8d39135a24cc4f1898323fe4a64580928515c60c446ea869d1ae6383cbf981251495014603a80510cea323442e851914ce51a423b85b510c23364625844517ca180c0df82b30d6e11acb2581471f6e01a406a879926ea59344e88bb9162a2be43af8a2093a34a741d190ad05923c3449141bfa8d210f40a38069201e4dd44e8929d07464c14188915880a315a402881bf0b961a7e3928c72837f01d402881bf0d3d290e5218a608d3f1a7ca084a4d97763cfc56d469f90ba217c02889830b0e21844788075149a0c4434f8e0f2c9a2a34b9f875f0eea1dcc5c28b5f157a604423e809b14ca34dc323864b07aa416c6228d4b10a12a366408311197d1a7e42e885f00a2260c2c38a4d10c223c418883a3004a593434f85cf151a1d7c5c28b5f15ba11f40e48df5138227246a08933112a0b2417a971d00d24a4a546ca8d052e20b45d18b8516be382423e89e3138637d2546d22915ad288618883a30ad220a4bb88a20930715a403a80538572260a028c07510c2014453b937480a3014403a885d10be218453b805294ff0ae480e40538b960db4807805317ca3b14b8a941114fe2a7c4168a5915262b745468afa953f388c5d88afd2b662b7a53fcb19162637943cd8b1680a715a43c785cb00a6534425d8829061e403ca68845113a2594c36189bb18ae34e4505882d157a2e14c088afb25e24c143bfc0690c061632029d00f0ad20ae49b388132c9a504480889d100a62ebc3bf8ad880a7172c91d81c92d5231f43cd8a3714b22af45c2809b05ea24ac4968d3d2dca180c8db405180ea217442f886100a229dc478405180a2218442f885d00a601d453bca4314cf5b1c530c04514ab19e43ea86bd1c3929160c48131026a1632521c04930d1014ea088be50b0e5934526831119020e8c3c7900f0b9e15a4029835f105212ec510c5890b1e180c0348543a2b24c12029d00f153e5c547ae8acf14d22b72028c07510ba217c43085690046150c0f38a7f2d8e079470f8e2500a22be455d8ba117062c5402c89cd14ed014661796c71d2e357c0298aaf16aa2bb40b9805080a73a5c6af96c70a8e014c5308a43154e2acc55c847d0eda3aac3d187a5144248443018c0730d24cda510c76d0a8e05ac0b888b1113a0064253896512c6259c69e8c1513c64814700800a80a7151cb63817300a601645c08af108061db490880450c06301a029c1730136014c3b6987715ee295495e405382e6151c02992110c06301cc3b405382e6151c57b8a451442299c7558dd70f3234f436184510d7a139c22780530a62126274bd6c715522c245738b1302e6151c3b692110c06301c8dd4e25ad8e2afc58c8ba5170e2bf40b9831b00a3026c69b83cb00a1387e2b482b9252a0d544099441293e20849c94a7f94fe50426ebc547134e)) (q (ReplayFast.packedGroup 6 0x6fc60d8dd11911306e7f592b507fe0aec3ec8c1b008937467f58569197f189465f8cee9a971acc36d887f30ba5d32685c5fb197f17e4647c1112c5d322602881bf1fd63d443ec876507de3224b998c04991306fc02887650ad23d443ec8feb19125ccc2fd4c8987de15a40df80511ea21f647f594410c560ed4022811119aa18048f8824d088a4f4458ccadf0bbe534256fc17b1e151d96028887a837f01442b486790cf6199456f81bf0f8a011443288590c9e49942c487650bbe0aec0ee96e28ecb15a4b2c926500d21aec1e38c7d19022f6c40d89f11a8231dc58c8b490eca2d3a640cbc517661d945e84c7d98fa2d345a28aeb13e62b3263ed52d17b6206c4f88d41163231de5da95b52d052c66ab989f11a822c64580965b05952c6694e8af78746327a327d4410c5617bc11582a30aba193c1c54adf8cca19ec33c80510d6621fc36f8c7b25e606d46248c89157f0764a7741bf837e2afc1f780510cca15a433d92650b12177c07680e718921aec50b881323ee17fc82b843a957f0fbca20862b0bde33541158c48837f01440df46f5978a2e8c73a8b5e837f199443d40758d721f3c99f405f97522c745c58ae3166e1bd4561405180be172c028871910be217403a87d9091a404a03ac4630ad2162431585610912130a02fc05100be19d424a946880bf014402f86b90f9e29dc08486790cf601d4022843d2ada4b1a084d7d52a0501d602f8a7700a215a43e786b91ffe042202fc05f00a215a403a81bf0d661c344098abf08d61b7c16882bc957f15a402886b30e1a3864235887f0dbe1b6c852944103f6383c2c8928912e202220dfcabf037e01d402f80510ad2208c21e86bb10264f441aa82bc957f06fc21f807500a2208c55f8feb15b31aec50295da957f01d40df882300a22a3633c867b14cb10f435d8c7a837f06fc02f80510ad229945f282bd150129962b48a650b1e01d402894d10ad20b4c540c6bb10250ad60ec8706837f21742b480512e7201d4187805f10c206fc7f58a650b12403c3018a8117ca0d7c0ef8823056a2f345a78ba916ca2b8c5da8b012cb6151c79f8e7f13c10ad69ba964d056a1e646ba4a818ad22994430807500be01445408a8c954b150c57a4a9f82e2107a546c76306c129964128074837f15a4b9c807500be20942c4858f00d229945f2835f0bde180c807867b0cf218f403a830f00a215a441188591466011440791d707160e440df8c8110922f345b28bb51602596c7328e7f134d06fe5048a0d124226b41648af5037e2bf2532c5690b1217bca20858f10c22994540c35529a129961b082d3053f0ee46e88c4880eb01d4235856900ea217414f8581225210f40288c490fb620848094a4b90b6056430089ff888a404a03ac0752b15232e5d48b1d17162b8c59b8ac3079a1bd6ae6945a86eb1f64c1f41b9979a4d845a5407580a215a403a86b30e1a396470c887f0b9e4294a20898310aa53bcbb3867b03b2011203ac85d0dea0dd44ff80510cf219ec465856910be1d8c2b48051037219ec31e805f10c231243ed88210d76285c809870323ae47dc23b81bd00ea44dc2c840758f1e403c301944104c20e4473188491412282c5068f37120e3ba44d68f1f00ea2d2c5d28e6b157d01d652586c300ea59545a14075a02201d479f82971c6607d42508aec94972e7c7328b5a93ff15a42c4885914660ae4a6848cb90aa01140ec86bb26590dd642e805f0dea27fc2b4805110be1d8c2b4805100be21841ba89828deb217c02f805110c215a42e786f524f2402c33d802524163d221bac78f006a06e446586bb06e9232e7f5885b0fb2232c02249ff80a2217c43085690e3627fc35d8a050c5a3b4a4ffc6bb1502273620188cb822206323b1c6bb1c31150e1d185428deb217c02f805110c215a42e78be5231a49e42c4900f004a180c11c96b910b61e64465964d26ea0ad64ff8f37149627846889305253908e65228f4880bf01442b4805f0d721f3c78a84e7135e2174a20876b283d017e02f80510ad208e421e86bb10260bec411870484730cfc1a588251441017e2b4805100be008c11c86b30e1a3c7423590a50566273211cc56900a2017c11c843f056a1604a8785f9226a31dc9738821087a31ec42c9080856b463414fd233105108e6028805f053e008c37a82390cf219ec410885910aa01140ee91112e0508e62b4805110c25184410885d0f1e1d8c15a9559078208e44c146f58ad21bd433c867b20363c04a68405f80a2173c72c805e847308e4ae34a4baf361fb43f7921f2b5638cc8ad8ad68ec7076ca4f46f58ad2402c8e794d0853f0ffc15d830729224b9c013405f80a221842b485cf17ca463493c8829201e1e3c25d858900be40f452541bf9cca2bb203acad71cca2b3a02fc0510ad20ffc78a82bb14661bd442d405180be19d4a3480510ad2609c2248f1480bf014442e885f10c215a40df85cb28ce017c03a80592ff20a7c187834b104651ac3b189d9180e4af430183cb2aca2994533cb4f15c62ed459b8b01052e06941c98d4294cb417c80083a32086283c44a8831083e2cac0b98aaa93b310f47e2476380a20a7c1a5885f10ba06fc02f856900ea5fe42e594d0853f217c42e8051037e017ca3380750b9620a414f885508c615a4be4858880bf172c4ec872508e251ac02f938680eb01440df87630696) (q (ReplayFast.packedGroup 6 0x10fc02896590bf60fdc9328589225603b40738de52e99260e3b281292b16177e3e683838802216a094c0512a5a04a443281290226014409386650706510411d86030cea18f462482630bbe387c40b464f810a0baa2efc6650cf21f34200864e8707562c028952d025221941c1950f08d615a42ef82b90886204a2efc10f0252044c02881270cca19ec33c85df0576011442a84670aba26e401d45df88a204a40898051024e19d4332867b0cf218f45ed881b13e227dc4fc8d3d18ca26b4bf3969b1306119c2ae803b18920a8c405875b2a5d0e0e094811300a2049c33286750ad20e0c93285890bbe020c3c8982c93730a8c405885913725dd24c1cbbf147a2e2c5b28bc7163a11f47bb90e914610e0e332867500a215a4b2c81290226049c33d86790c7a49942c485df299a020c07680eb070634844c1803b13061574bf38a5714970aac10f825d1015260e01c911514ad25be41687ad97722e145af96a315b90e0e5df8a3d153a2e2c5b28bc7169e0114580881708fa3ddc200832913de30247b687ad037a0c2c6358b1c8253044c33a867909320e0c09485ed03dd24d61a9942c825304a4ac548f1998a3632094c38308d60e0c624867500a2199408986790932100443d86b702510e0e1c18051022619d4af488172a8e27dc63288312c49158e1c997ae8707014408986750cca18f41c186031306205c61789f713f231944d68a5b2c490e0e1c1844302260e0c624880f00a2587433285630cea15a4b2c92650b1201a42ef94cd01da020c183900f0f1e24d4b52881713e227dc6a08c652c4a563418b82cb15ee54340ca88f10722595c4b7838893072f145e58bb30eba24d21c1d61d00a2044c33a8665070611448078935102e27c44fb8d3d18ca54ec3618bad17622d6c7fd8bae926b2d8c5c48bc5174e2f2c5348bbc87070e0c62446cd93de1e6c604438380a2199443d8675022619e424c81298ad2113c2fb84db19aa08aca8a803a822704a433a81132a065f543e786b90cea3fac70e8c5f0089044e09486750ad20e0c35981130f8a1c2c7db8d8114963212089c1290706044c3ec87db2b161acc2b48813163219d415c84950b5e11acaed84db008a02ac6a589830e221b32089c3830d6604a458c8675126a2b6431681130e223a3256ccfb70ad219d42fd8ea902b25d8249acb1917ad0e0eac5838302521f1433a85691fd6306c62f8045092e16942db89348707562c0948b19070619d402885691fd6306c56c8bd70fb21aec76994410c5654b45fd8403022221eca2b8cd5092a09342d78705012205440de843b061e206c4f78c1505ea27aa5ebc67500a23d4258cc4952ce10e0eac58051070604a433a8e93201e18ac2b48f510f321f64a9680450806044440b887b0c0227c44fb8cd5099e272c77482210e8a5e6a1c1c1290cea15a42fc85fb087e0e0c58c86f72d9a57c258cc6751c490e0e2b48675163104a61c18129037f18943328fbe825304a41c181bf02120e0c3e781bf17ad04a61c181bf025204226bac7cf2a061ae402894412c1e3a4cabb887a82530e0c3e786b9037e014433d8c491ffe35d443283c7025236f627386b9204135d61c186b90f9e3ffc0df856909ce43ec2ff8037205d33a6a208a7b88d621fa4b8c6b3087e1b6c4b88a7a997f32fc130cd7520d233a20fdc2a9087607ec130411380a23a4c2b4885b2b063a5c0ef8045022636f4a784f01979a2b8c7158b4e9d932e2c5a78dff16393ad636984ba9d5315a42fc8047087e446a74bc159080e180435d844524d13a4e9928e6387ee21ea712d18710b504a601285690d76285c80987032cc217fc21e81dd0b16044ca91965906c6177c09480f09c3f27e44d6974b207a5a6c51e8a5d17522e2c5a786970d2a614c0b88541212935d66a0903d2b722ed265fc8652cbd32263ed81d91ae9320e5e68ba918fb39d45b2473d8eba3a4a1c1d58b037f06fc35c87cf2d8e312470e97692a0506fe2b481bf0e7a0e0c7f592bb0806200425d8bfa94af295c94e4bfb8d762fec0224383837e1cf42b48383288217b43e286bb2c3a312411582a310020a2425d86fb089d0e0e39e8665037e1c5c38587c500a2587462488651012200425d85692cb21aec78a881324ca01a41c185f7088a1c2413e8c7d071632041c890672e5254348fa43838d76113c2ff86fb07060a2239ec1bf00a2320c7f5873d0d661c4464494410c5618947a887d90d9b15a440982b900a211ac0228403022221ec3668cd504a61b82644c56916333fac2fd97672e651cf60df923319063fac2b48cbf037e014439e8c831fd601442b486bb17f6576c02284db08060444013976f057221eca2b82a91631320e6248c890d6615a440982b900a23c540df87110cca1f6c2008a8d08d649942c485df01da020c073887b1bca06d43708c832a5937961da82a10875320e31e875b1bca17dc26d8c8319a9379615c957313de32dc4fb8ee90ad2113c2ff84770df60e0c144828b2932490c6f287f4991306fc028873d191210f422195449913312402886650ad2100454681bf0e7a1f6c2b186bb2cea11142ff810f191137962a38c2e99131e3c43d850f28ae0a94b91803a951b510431585ef045659f20dfc1bf151a2b667f5843f15b12a3654681bf837e3fac64487c510b637462018a05940a011252bc82d14ad281635d8a049913) (ReplayFast.packedGroup 6 0x205c4f889f71a823ba4632839b28e201543cc811301da03fc4b7c83112dd26762b485fb225649924b7cb2b1666151c3f6875b11ae40121cdc13f160228f454e8a5d17522d945e68b371586151c197839b0fda1d6c3ff8bb511af1ad4403c46b0db51ffe2a396b1252e347c86386e904ca228423d88ac8933038c089851901da608c2db80230eca03fc22a805500a215a4ab38fb707f210ac2148045102e301c27289f70c5a1604a0089691c7a11dc0f2821d21ee5382071c5190ffe044c02a959f100e51c4418881713ee25a424c8b2b164e2ccc23e854701c5201e40b89f712d21264c3747ff81da01542b4858b89ca337a28cc45501da01543268a6088ab03b402a81132d8e1f5c2c5876507ee1ffca2082a1045a0a2440b81bd13ee25a4632974b2b3e115441885188fff03b47df80548b1701543eb80511cc63eda28ccd59164d11560238b8b2dd611f4228911b28820a841168f4105110dae27a84a281db01440768055189204a6b6395e88183205c4fc89ad13ee31944b48a5d17522d945c58bcd146211f47bb913d0a8e1e8c253869b0282030442340ed8252015431e867506d603b45b09470825319d431e805506d603b45b0812886d7044c5df805516c259fa094cddf2d4d03b65b28ddf1715038e9be84a281ab0cf41834055825215a402a86250bf21114b38805510ce0144a96958b00aa044c43180d52f02038ca4b81130252015443180d52f020ae402885690c4a17e40768bb9170a2af440b89ef196e11541dc8ec306d65a9222ac05502521894ba6436ba56a4f94bfb40ed8226015443180d52f0220b4071cb4f2c4a4ebc56140d58ad2014409480550c4a33bc2fc811101aa2f6c07181132d4a03b45dc8a3715262e145af8bc315f62d246c683a313e227dc4f78c9f1a82319460a80691baa469c2e48abd1462026ca1b87a3260103b641680e281ab0aec95a83ff0a5e10fc54c83052cf60c341b580d50b92162a071c0550226218cad7405580a254b4ac580e300aa03b431594410252044c15c935f27ca11541f788651f6e57e43ee85832bbd115602a80e30572497c076862b26be510409480510eca1d0422194f319b2160cafd82e5035a0da2071c05501da510411d86030252044c0718455304616dc81e85188e770aa471b4519977e28f454e8a5d17522d945e38b01166e2b0c6da832f13e227dc4fc8d411dd231944d6839b0a321b064328bcc8a33151c3cd8e7522764a5c7458c250d3a30a4132847b028a2fd222ac0e300a203b402a862b288218b430181130ad20fbc1da88651f6e14643cc84550f321eb435b846b2fde21fc022873b102e06bc4fb96571dd21d6c4dc445597522d945e38bcd0a8e205c39e89f713f22ed477489ad252e1fb434e828b0eb6059435b846b27de10ea071d58b00a203b402a94410c0604a40898765024e1d0422a88d717b6206c4f78c1513ee31944b489f11a22044c0288127025215a4a08882d16be2ebc57d8b49162e295c9828eb905561d6c36087ff032a038a3ffc7991f6e202c1e58539266a1b9c25140e38dd21bac23b81bd01c5115609480ed2882044c02a87650e8201443018bbf17522f1c5a78b01065220744f889f713de35044848c65182a2c743ff8455032a2ed40f681af2a6a2b8c20a92228e830ffc5344455969e2c041948b6502262efc40e89f9135a27bc60a89f718ca27c46a08d3d14ba2a7451e85950476212c2f18b1d0ffe06540f686c71c2e0e8422a8c29114226743a086e908f642cc8f0814b0cbd1ffe58e811316022d3c02881270ad21ffc1e59535266a329c15581bd01223cb4b5b47ff963a044c5df80510ad23edc3cc87ff0dd21bac7338477037a2b8c071c5af0b4a5adc07182168b0f0aac0d6821e80ab562c02880ed0c565104089805507de0ed4432858705725c6c602838725ce093c6b096d7102e27dc63295af12de5a922c3c051022604a407694410c56015443283ef076a180cad785872ace0aecba493e50f321f742f9853303de1eb6807881713ee3ba44dc4587876a104c1b696a50f5a56bc2c3880711af1adc53d4807862e206c4fc89ad13de3054209873b0552201c4168ba32136604c34e835911ad201e18b881b13ee25a440389f9135a31944168bb914b22e145af8ba3178644247f28a308f5b403c40b89f113ee27bc4fc8d1118ca32dc4d696252b1a504442497a7185e20b41d58b8516be2f0c84d8e85195211f46f096c50d3a028c423405580a203b4315944102261d940938ad907fe01549af82b90f5a206cad4830f26a11eb64fb8c65175a50444168b8516be602c58b847d0f5a2c647b64bad977e2e2c5b28b4f163a11f418e8df51eda2b8c58cc1bd055659cc0d6821906a6008a02ac11300a92b660898051024e04a4534805505724d7cafc8387010a08ac127824d00464e44a284a6985764ad48f887cd0f965cca02acbdb103627dc4b487e3109629a456c9411100e4dd45ed881b13ee3194bd389ef196e30544168b8515f62c5c6ea8ca911ea015256ccbbf147a2a745c58b65178e5fb458e4a6993ee3194b569411105a2e145188b5e81db04a42b485f90bf603b4647958a930715a468540ed8ad204a42fc84450bf6012c023898307ee03b462585af0b6e3edc8e38a990502562c52dc2bb084e0bfa076c0ed2b1526e6416979a81db04a44c185690bf2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x57a440b89f718ca1ba4acf4b199cc6216a52ac0e9008e5b1c7f14a2186ca085a4dcc8a31f7e03a211cc23900a9228e45180e918921f5cbe4499d97ba2f6c57f4999806e43ea451c0e911465f2a4adc40529b1228e33d867930ea03a22b1c563174e2cd45a68b1b171237c45604563902e27e469c89ef196e2f6cbee88a30ac6408a451caf5154e2b9c578829f15d503a62b480e90c4a19942fc843f1145244e00f81de9147015476580e981d2562a365d7db02b2216a1dcc3591fb508e62b48913133903a607482390d960ae4a2083b906ce1d94451804484730144a96805508c603a415c86cb28820ee43b283670c56014411c845500aa5e4c2b48045261a2ff422488171ea227e42948d3912de06b4b3396d72bf65b0c18797f48ecb1004bde46cb847203a415c85690bf217ec088974d077258bc34fc9992521115615c8569150103a602880e90d3e54b407488a3047203a402a847108aa014436587650c5651047a887990fba352435b822b10fe21ec3948cd52ae617cc4fb81ef18ca11dc41686e91771228e02a84710d6e2ff2365c765288201542388569178e2f345df879b0d962b8c92b97e516391b2e39486ca8ecb0154238870f1a9503a602880e92a5911562b485fb021e14621b3c403022247c2074c05508c60d9c315823900aa01442b480e908aa1d94ab382bb07fe5f6c4098a2110f616cca2b80b327ca0c349d381e08ecb03a422a8367201e510411d860300aa126c2b48573114653441b685b3102e1d944f889f713de3cbc6888c65182a32dcb449411260a5e9c4168a9317862c5cc0996b3029a3f92451d00f178e2f3451e8a9d14ba2ea45da8b0115862efc58e879b2d1236d468f826b267a27dc4f789f9039e14fc2a28c65196e34e4b8b845b12a6256c4dc88ad090201ac97f445586ce403ca20823b0c0608e40288c1b1ea21e6422a8765902e27c44fb89ef13f234447748c151a72212494e930507565a24617882d2bb22a4c5e18baf162e1fbc86389f31145115611c805106ce3d443ec87991fd6403c3158569178e011440b8403022227c43b286011396335426782210e8903a61b3823900aa01442b485cd0b1e03a458c84552ace29543ee445580a2015411c85cd16c2115252ac5330a5229525b0c367201e51043018055102e27c4688929d260a20b45e18baf1692544c4f9819515ba007c15483591ca111568079721003e1154ab387dd0a6652ba22acbcd177e2f1c3cd8b01201e115458e8539062e09aa58cc23906ce03a402a83670c0618b431585cd0096158458c445596022c7422a831719552c66807878f102e27c44fb8d1118ca115494e9305105a2f0c5d78b492a260654b2b4455a01e5c845df8e3f2e2d03a602a85cd0c56510402885691ea21f642b0845508060444300887b088a3a2466a945702f603a4126843a95b32c049878b1c88ab3fac02243678ad208e42fd810f00aa44a428c429f82e60c6c978423986ce08e4ac585ef28820ae414f42398472562a129ce43169d08e61b385ef0c56510402a845508e208e41f78cd51466093c129880f0dc108e61b3805508aa11c42b4823929a217b4a20805508e21adc43f84b303dd08e61b38239096f0ffc32c423986ce115402a84710ad217342c785ed0cf619d402886b726f607bc39484b71d0208e21b3d58b08aa15a402983668efb1acc4094367ab1611542b4805508e2499488785cd225617fc624844500a210043b2847114ee09d411592650ad2443c2e6912b0a321df499781312e9210ec7f0872906cd2a36ad489f91a7227c46a08bdb0e52085c10e8195002a03b41658af1154e026c065445580a211545e280512a55115642a845495170ae45194a778ad2162493285cd22563bda22acc4908aa29dcac54a7b8d76298253bc05108022a3222ac4552b1513d627a84ef0d2929a641d8b3694c312242274a558986131400f8734937354cc52e8bb529ae2c024b7c7350042131a3bec03708da146222acc490802115415c877d26be0e1c11587b68efb014433a856900aa3bec15c900f0f1e100433d803708da061c932901b00d22a0440b89f713f23ba469c887b180a35841d985f7070e143c13a853908760c3c1a6877d17862e145d78abd162e2f1c56e95130fea026c97e477d905a1cf65e68bbf176a1e6c39e44558eca11543be805508c6403c20086750c7a15a42c485190b9a043c40b85ff2e9233544f889ef099e08844e58cb712de41545c2496f8e8a6024416966e8efb01542368039006e567228cc5690b124c64932445588020154028887b0ad2118c24486bb0e12113c13e8cf081db2c445549825160d038e3cd8c250fde090497d405580a2038caf48a7700a9038e02a80ed0efa038a0f1ccb71d85038e07181e300aa1efc07697d510b50e6e3c091450db9078e02a80ed0f7e2954bb5885a822706cc86640e381da0154089805108aa0e6c28c80ff01c6298440b89f713f231944d689b903c629a43cc9471102e27dc774896e94d33edc1fc887a83c701542b48045180e078c68d49b980aa03b408998230b6e008c5618ba916ca2f342a38a6900923efc4dc860328822c740f2869d02e62d3cabe97b11f6e2a2c5714a6980aa03b42b4858b00892986089959e93734c9c02a44998d6a21fa1cdc45501da0154089851901fe038cc1185b709321e643ea80452b3e) (ReplayFast.packedGroup 6 0x100415c8f8304c627c44fb89ef13f234f46698d11121232dc4d68d090b32166c8cb969b05a220b45d18b49175e4fdc999944b24120f4a168c09104c62f1c5a78bbf17522ed4999847f1be60b4458e895b060e0c34571830f067a06f4148884d15850b4623f80a101462fd45318c290ed2150a159c6b70f161f843db42258e42062433a8131024e0894ab5881b061e2f6c25882b2844b014431e87210fc63e0c0c4849b04c627c44f789f919a632dc4d685990b36465cb4d8c2f044a185496286950d2e13d4289854b0282303a112c1310e42014431e87e31f0627c46698d0913de32dc2cc919713f226b4b4d8c2f0b36024423b8c151a7a062424d8263178e2c045a78bbf267211fc1688bb50ece2c7405080a318d608923b3c6b7080215c415d830d04fa119491b838e85a337cc53c802d185225e45fa854b25c90626a968675026218f45ec881682631c840c4870b23fa19d439081890e161f34359870303ba014433c867b18f611dc2b883c70c7a10f43b388131b320ae416881310e821d94ad48ba717122d345e88b1b107e2b023a0c74116491d9e33c867b0e42062438586b318f610f41e390a48e835a445bc41898e421d040c4476593de32dc2cc97b28313562c0c480510c7a1d9c0ee9083067a3e0c3b28bb3168a2e7c5da8ab90c2a390a3b3c67500a218f47c1876517662e045a28b9f16262d6c5da8be30c2a3b8c4f789f9196e26b485985988ecb01447c1876516be4fdc22b92208ecb19d43b381890cf21c84200867b0f9a1fec53287652a551fee02881890e4210047c187cd100212ec3b28ba716c62f4464084570c2a580c3614765857218f440b89ef196e166423b85f78ae21aec384844f04fa17dc1c741898e4206243a0c25323f9062602886750e4219ec2b88741031232fa098c0250cea01442ec867b026106260c486bb1e2906261b18cdd004a1764098cf49031204c480a948a8e831c5c644472190f61a7e028874b2b1517d68f28e088bbf205c4fc89ad13de32dc71880a301422fd4460895500fa4bbc27a845c8ac7028c050985b14c61dc42a1c19d1c2d135e4168bcc896b32a4c38422589ae298c5fa82250969135e23f8cd3267237540508a6317ea22e40cd84b5a18230a49258694856b1c7415a42dd93de32dc4f88d3d16fe0b7438e81d90b3211dc38342dd97462e7c57a8e3315ad0a9e21e90a481d33c1c5b6405181d2218c02840558d720132028c0e900a21efc52a80551f7e014211cc0470096540c35c8c8480ab015423180e900a21efc52a80512f9603a43fd8050837f06f41878d1e80a303a4432805508c612d402a82392f260a9ca2081bf00a203a4129856905ba3c6426b87fd0892130c2638583004206b4b1344d7b00a216c20380450c5a15a4c0144b7ac4e008216ec051096a015411c9793037e12dc16e9588896b015411c9793054e18aca2081bf00a203a412982b926be1d041b38765096e01143e582b926be1d940228553096a57ec59a8255101512d60348583096a1332153c569037e44a42b481bf0bf603a415387cd0f965cccac542a7ab1606fc95a823905724994034856900aa458cba88efb0bf201440748253054e154c26b852b098e00ec9af84b5804259cc18788a2854f15a42fd81110bf2011415c869f09b64d7a151c01f262908e602a84632b1606fc07482a310ca08e2151c05101d2015412994770d6e358a11cc2a7037e03a415182390c5a51043a084b7096a1f2c4e68044896b014402a80e9037e08e4a20874105460a9c28c83652882094c2b480450aa6150c25a94d08a87008424284c6896b154c52584b52c5e14da151c1bf00a2015407482530ad2173415181110a32180422287fd09850a8e0df80e900aa014412982a7130651043a0862d0c0615a415145198806216a151c5cd031201142a984cd0986007c23b848d05464c341b1806919850a8e1518bdb103627c46a08c7714ae2c045df965b15c6326458e42a7854e562a25bc0550b66336216ed5a913de30542fa903d16c10a9e07481bf0bbd0a8e57f8bd119022d345ee8542847306fc11c4261803e0862129c715024d06fe02a84631892098402a979300a218f407481bf0c060a8c43295890bea40f41298ba88547100454541bf81d22194130926500aa5e4c33a901b00a2562c0348401057206fc183830d05ba09f41c341bfaa5a56a4a3181be84c301542318c4901d201542b482610e421adc9bd86df10fe1734a209265265e06d4432944124ca562c07482a7225601a4028867500aa10046a8838b06ca09f4546952c84c303a443282610c5a482c151958a89630d1c00f9062895b0d8c07a42a381d20984a2082a30bda17bc3e6867500aa01442b48401096e08ac519901507160a244078a7b089e00bc0de812708ee202c25684b129a203e4187952d1eda236a130c0e90cea18f402a80510ad2162428c92650b9a00d4034932f025617fc2268445037629dc11b88652bd21f342b1840504c22eb6153973a94ef15a4932806900aa16242e680e90f9a01442008a771aa209d413e8865207e0d9409382172c2a228ea9695a9037f27e469c97de81d303a40df805508c6228a5b0cec9166d2cd6017943494871ba45df49b9808e3f8a451c9b901d2228c52180511aea2d843cc95c516692d864dc80e914ab556ca204a4381d2228c52a8a42966b)) (q (ReplayFast.packedGroup 6 0xb7602f840105ba1f3442d43d3905a2d3a1c1cdf314f24502125c81713e2334c68492471142092c1238e1685bb014433a96c7080219ec2b186bf04c6236c3478c2f05ba2f0c5a496c700a2205c4f88cd3152627bc65b91971a1227dc6328ee90d7e017c200826319520e0c3cc8a31072a0f4a16ec8db09ae205c4f78cb713ee3194654879b1f4e0b72347c41310f50b7640b89ef196e465c4f88cd31a1227dc6328ee9233a0e5416e859a8ac70db4131900f102e27c46698d111a12236c617887b0826158c54996db27ee2f1c5e18baf08b2212470b8fb5248e55d22b1c4d7102e27c46698d0913ee31943cd8c25105a158c5da467bad8e062233cc64b24b919d602f8e931fd6562c6de82388bbf192c2cb80a12f0d158e40b89f71dd246744f88cd31a7a4f143ae8df3031e1fbc0f482410532309c48b91430a8723b40d444b1902e27bc65b919713e2334c6848c1513ee31945d08a8716561bd42cc8e35195248ba1ccc2b7060a5bfc18643958c96222c5fa895930b23b8c34796b121810dce18e881f13de30549c243719d3653a21b7c47f18d6166a11ec395083a08f41b942b5914e231440d89f11a82184c6d88bf700fa063c6e342258d761c242b88445210d017e02f8c4882631c343598c7a824f205c73a89f113ee27bc4fc8ee319a6319465b89ad09ea15e42cd85991c62444c34b80a308fe047442381272c8a41e2093c0a108fe028c5fc881713ee31944f88cd320e2158c3d286ea817b0e44a76405f824e02f402f8051109e217435c87d72d8e0774381870d10465244273955b13325a2cae496ee80bf017c028863d0cea19e433d8263024e5b1c3eb80bd109e1ae442e8861109a20c45958a4914de2ccc5908b272da2089423b85991312262c6698d111352615c09842259666423463d8b2d0e324264591405f824e02f4028884f0252218442e86b90fae5b1c33a863d179a2e2c5a78b37163a2b8c1e68319052e017c11284770b322644499889505e20bcc8488423037a024458081650e0627941ab882129110896028884f0d7219ec33c8c7b21e227b2094c6b90e36481a05ec1272d8e19d4bd98127044a0bb442696c70cea0144094809304c618f44ad82b5102e18544f889ef13f2334c65b89ad106215e42cc859b232e5a6c34b8b2f222611fc0a080bd1e990ad631e812700a219d42a181292d8e024c426822512b621942098bcd153a2efc51e8a5d166e205c4f889ef13f2334c6a08cb7135a16642cd847701223584180876716022b8c8a1832d217e0ad43098399183e0dc4b1b42b5947a550453a4225824e5b1c33a97b3109a049cb63867500a204a404985430c7a537c432841304c6030430a883114922cbc582881713e227bc4fc8cd3196e26b42bc85990b3638c434b847f014653d2060cbcd153a2efc51e8a5d166e2c7440b89f113ee27bc4fc80c119a6319460a8cb7135a126c2cc859b195231ac05080a30962298c4568545044a0afc15a881713de32dc2cc89f718ca32a42cd85630bbd089658e8a3d153a2c0418b914305e222841b7819b15b104a60938129024e19d4b6382252f651c8623b8c12844b089440b4543824e5b1c3d98675024e5b1cbd980510cea150c09396c70126205c028863d0cea098c09396c70a86024c43d87fd05da2134acf87210fc627c44fb89ef13f227ec3b28d3d19a6242465b89ad112a004c23b847f0b3615c4b4d8d09080a1d9c4ad93331062024439f878b29360adcc218ae3061a2ed419981bd20e20a4485b92f88f170244176826316021e2cb7090d71e99256eb6388a3ab222ea2390c81716565b447218a6f149227c44f789f90eca334c65b89ad08fe15e42cd98530e41213602881272d8e5b023fed6c12f661ecc3f18263109a567c2fb801308fe205c4f889ef13f2334c60a89ad1a125a6c3fe484d965629245378b2f166e5b445828be313e227e43b28cd3135a11fc23e92c530a61a5444584f5223d1ff69c287fb90622c72098cd0916562ccc59b96d126664b14c29869509ea416409887752f891e2e18794cf20d11d9e40b89ef196e444c9be92ee8e43444c7a646f580262e84588847f2709150e09396c710f657a4093854308ee5b1c33a863d0bef1d9440b45439b7a430a25ac0512d81089609389ef196e1ae43eb863d0b3211dc1d6827d2c55049e09388612a5a19d402e812710ca0892258cbbf17522c7423f86950d3638c40518617108d08961128051024e0fdc131863d0312593c1e9c41307a629645d18bb927ee205c4f889ef13f2334c65b89ad0af2166c2cc8697017a11fc0a094f487a7205c4f889f713de27e46328cb7135a166cb4d958b05bb02446698d09105a2efc61282d1037a3cea168cbbf096a2c7215ac6171caa15e2112c67500ba562ca9688170312014409387db10ca19d41fb84130c7a08948fe863d13de32dc2cc8477056a166c4f88cd31a1227e44d684130e1e1e3c80784bb05a2552cb90882d15f60b7430a8baf15ba450c19692e91ffa29d2168c2b90bed089611282b397864fdc37a42258fb631fc41689ef196e166423b91970b3627e44d689f11a7a098c5e68b65227a37142a38479176a1a6c3598141225a59b4423418980a23e0a093c72110ba049a098c6152666614c45683a51141049eac5952d0cea017402887210312126c09881270fc618f411282b3102e) (ReplayFast.packedGroup 6 0x256e0c480e300be04221e9cb2b144a29bc59b96d1160a2cb45f1831d13e227bc4fd8db119a6305444a83d292734dfc3ac48df902e27dc63286e9096311dc2584887a9a6540a258cfbf13da09ee3018eee847b205c4f78c1517422d0c13d84b1063a24e2083c2f30142221c28d88df020e08f2489c6bd189d08d61ff82348313038c02f81890faa3d442b88f03101e33820c4c05f0312038a464c31712b508d695e8b6e831301945b740e3aa5a562c0c480e31226017c43283f510b65f6c11a81bd0f321b0640b89f718ca1bac46d423585760fd4959908281c7562c02e80510312244c7c180e3046a2194b26423580a206244898f8301c60fbc2098065185e1b0446483b3057230141c3810f1bf606cc11a48c98c2a205c4f889f713de27e46698c65182a32dc4d6882d1a2a15e446d929d001e114caf68b1700e6049c18b86792602165c37486ef0f4a2322360c6150fc6403c40b960513e227dc4f78d3d19a6344465b8579105a50444248453162e2ebc09186792d8a34ac22c824720b5038e52e8ba9178e2efc07186c09227244c0c4451b914a2284442851b0142470a489c9132b15256e40d89f119a6450c4fc89ad21ca61942bb491380a2017c432806507de3d443ec804502221bd43b4d07322e91bd62fd8811004d06260c4952c8763216c3e2887a83130624ac54383880e004a0c4c18900a2019402f92b510f61f2c4264189ab1601744f590f90762062437a83832c9e212c18e881b13e227bc4fc8cd3196e26b40078769185e185496286792bda20b45dc8453063a36c4034881b13e2334c68489ef182a27dc63289d315f61eb418e86bf17ea22c4445895513ba1ee47298885014228c417a845d039213a456e81b12bf51da65df8769122524e60e782f08ed30c7440d89ef196e2ea454e800f00be1da41e5831d103627c466989ef196e114c6848c1527051da63e5885a87071bd41c189ea8deb4dd45a7438391b60c7440d89ef196e003c1c1831d103627c46698d0913f622544fc89ad13de32dc60a89f718ca34446548c2f0c2a4b146d8882d15262ebc4e990712412115c8c886f507a749241e946f5863a206c4f88cd31a2218549049071152636c44f78cb70cf230544fb8c6507aa1bd482d4383863a206c4f78cb7001e27c46698d0913f622544fb8c651a7a236c1b6964f00be2a745d48bc7176a114c33c8df30f5e2fd445683830496244c3e5885b0796492420e90d504821da470b491380ca0144426cc4100890ec6ac5805d00a221ec0c4805f0f8a216c1e590f9102e0dcc4f889ef13f6334c60a88951a120ec45498ba327ee2f1c5a48b17301615e44e9924915f60f4c4268bae87a7344466990712412222446282f318aa028403e43b187a6062402f87c510b6100c03283b10e162812426c6b327cd0ec602f87c510b6100c1b68065185e20b440b89f119a634244fd889513de32dc60a8d3d07962a7458e8bb5008a0c7433c8df30a2249244268ee3276e1b0c9778249218222245fa8939136a107416283b0909b011458e83cb08a2115c5b28253288e12342a98c17098e244c56140e3905a038c58e47fd837a420a3e6c11f2479114e23f84528f5b073c1ea82f081c7205c4fb8ee90f3646744f78cb718ca32a46128fa713e2334c6848679039e31ac5fa859b11da0e543ae93c51c96038a3c5d3f3083919ee30197668ceb467468487ef0fda492c9f94013856e004a2fbc1db29dd004e05480d4801f004c007859d14a1146e456887d01424c0a229c6470b310dce009800f1c6a294215ac4531dc508965b68bff173d019602f804700a2019442787db0e960894992406580be019415a83f710b61f5ca9642b580ca2f4402f82b50802584a15ac85b0f9a21ea032c065056a017c4dc42dd8d664c7a15ac0652b1509ee5958b11079a2d0a112c2830449019603296c7080209ec3e68fb700b909ee20096c700ca011c025805d1f6e2a64140887b14b65b1cb278c2f00be100402880652d8e0ad402e887b1f6e09ec025804715321e642b68feb05ba205c4f889f713de334c7748c65182a46741b986b70bee2f1c70c8b17253a0ace02893f700be0c5c8828a370ada014437486eb08ee3844a0e809105660bcc28d93f08bef205c4fb8c650ada20b4745958508ee3f1c70885a5016203841ac80dd042a10ec0ca839115b10dce40b89f718ca403c3748477283a1eb48ca42dd9616084492b8ad0856b017c7f596c711b5019602885950cea019404996c72a59019633a805100be178c16e80ff06e65b0433d87cd10ca6014acf806523a620c443287cd300a2c145908be313e2334c9628451105a3b4459840658b2a098c54e8a3d14ba2ea459b8b1d169e0c741e6881b13e227bc4fd8cd311b2305465b88951bfe3d8c1798679249207340508a630bee191c45688a7056a237c450806504791d9e0ca8413260e06c4bf1476586420c5c1918ae3160224d456144d79c6a1b9c17a43738cea017c16e859500a2098c26b867b0fc61f3443298050ffa567c1b981c3a3a65844800881713e2334c962845908ae18542bc89ef196e465c32586471a1227e44d68c1513ee31946888831241229bc58281c3063a1bd603885df26010dce54e8a3d14ba2ea459b8b1d169e191c1b9468f93b61ee233dc05f05ba562c3eb8b188ac7512c6958fb5048e20c4b9544d7896a))) (q (q (ReplayFast.packedGroup 6 0x2beca4d977f15ba403c71542d1801e4adc2b6866500a22de45e38bcd15862efc40c89f11e4634f423b85a50b722d946e28bb52efe31b458042b3ab1601740078867008e19942008feb1f6e1e64032847705662c5c5a48cc717710ace007886310ce19947f5804700ba019423b882d047b2f1c58e8bbf169e2f343668be280cb15b400786651c225eac2d2405dab16003c332805d300a0a141408799080a01944338863008e0aec17f9083061a0e3c1cc8391061e024407e96792a5a014411e905300a23e94131881b24ce27c44fb89ef13f6334c6328cb7112a3424a9b94110b364a344168a932e3a2b740a2918514c508f65bc8a9d171628f45df8b4f179a2c04571881b13ee27bc4fd8f2318ca32dc44a928d08fe1bac2cd8a4129d90176a96958b00ba27ac028800f0d1a218c43380651f060acc3328799047a1adc9f38bdb103627bc4f88cd31a1230544fb8c6504c60b44a08882d15262d2457d8dd515ee394c0398a6318110b4600786650bc61a34431886700a2019415987991f0608f435b826310962a7451e8a5d177e2d3c40b8f230ae227dc4f7847f1c32319460a8cb716021bac6ea93e906dd08f61b989eb102e27c46698d0913de32dc60a89f718ca3ba46888d3d201e08f416893e507222124416861f0c3a2a4c5e18baf1692602c5dc938119523a9400542d185722f6c4168a93175e2d2457d8e170d860e8cad28c9e847b205c4f88cd31a1227bc65b8c1513ee319469e8a9d178e2efc5a78bcd176a1cf46e28ca9063a37cc168823c8567003c200866510b508f62a491e112e9019600786651fd6562a02fc31728fa27c44f78d3d19a6350465b9449228641c422986791855003e028805f001e213c3a5810900c908d635c9503110e101c2728fbb2af6479a0c6d70b1411024e05a818d02c604d463a40658d3e003e04995e900ca017c0078235056646ea007c00f00ca014411a8381237508d60498bc5012654aa071c9bf1ccd024e02f8093001e038c2b6858b2b16038e0288093001e15b4032805f01c608d41ff92b523921f2c29785330a5221ec2fc86011c221694301810f015a18ec2f08509047a5dfc02f8065046a01447c1837f253a20b47fe8abc86ff2b0c7fe8b00847b4ad43cc82bb12de1b040de851481c7024c02f80e3047a0ace3ea93bb1ea108f6049800f06fe0fbc7db87cb2c9e038c11e800f0ada024c024805f06fe0fbca0e8fb70f9601448e4852f0bf2180c7c186b71c32205c4f888db1c22024430080fd2a6e27ec94689ef182a27dc6328ee919a61e64288919d185e0ec4a9c882d05650ec651e8b1d16ca1bac65393f11ce90dfe00780e301260dfc7db87cb10f50dfe2b6805f09c20dfa1cdc6b30e161c02071c093001e014407183819a364af4a19810f070224a461140e3801e017c2b6823d01260124028941d07361e643e580e28737003c02f856d047a024c7db8f5100a25d9c27095bd0c02153c448423d801e1244049418985720b92049c00f00be01940228093031261a42b680512fe10626049805f00ca01140c4886530d201447df90732b9252920c4c09300be01940229869096903a605592448127024cac540e3ac9e403c40b89f113ee34f477480e92f361fb441695b08127003c03280512ed23edc04987dd10ca2132049c00f00be01942b6976900a20ec402281110ed217ea007c0e30312017c028800f0212024a0e1ccd31a8260c42bb400f8312038c02f800f2faa4af2060c4e50d72321cb07902103aa1c0a007c0510312038c032805f001e221c2b183f510b61e64b6088df2b3d003e0c497b300ca003cabb805101c606240e1800f0182017c032823d2d82567c8e9883110ca1ad411e80ff08262c14599881713ee31947ef86151dc611445248a250d7e394c4648ae90dbe06c4bcf40c180be019411e80512d82104cabe886501810e562cb8dce8183017c07f959f1752205c4f78cb708a6305458e8a3d153a1ad435f885b0f320304b1a92a115c60c5c3b29795160103065e6881713ee31945d489ef196e114c7748b1d166e297451e8a9d07be28c41ca80c0847b55dca81400f81c6070c028818900be5eccb60823d01fe567c1cd8ba9169e2cdc58e831d001d0e6e41886b516565b445908b05063a2f8c4f889f719a6344448492c508a21b6c76886df0eb61d9a11ec0e30312070c35a80650f9e21ec385839a83870624071805100ca017c0e188870ac60fd4432885b0f32205c4f896c119a6104c11e8831102e27dc63284b1148508f611e8b2a8ac7017c0718189096b5f541e9d28b10b5070e028818900ca212c2f1895b038655f40c497b312b601442f1884b00ca06240e18865102e27c466984b50826537c11e883100a2062440b89f119a6567ca6f823d13de32dc2298d0913ee31947748d3d13f60dcc02f8a9d179a2c745da867920e2092c0608bf50bbe3f7c729932b0ee25804362424b8f4a612a11ecb372da215e4596881713e2344469e90431666048c2b141c3af66567cb60823d0f665b040e1800f063a1fea007c81b13e227bc4fd8cd3182a32dc44a8d090ff6003c2298679079a3d8c8808c6905e508f611e8b1083872cac5128a4914de2cdcb688b05008a2cb418e8be3027e36c44f889ef13f23b8c6888cb7135a1164904845313060f4c1ea8bf5115a30a4125933324e2070a4c1cfb53091) (ReplayFast.packedGroup 6 0x14400780590212219c0258107009219943ea92bd08120f2c2728ae907460b1c16494bf29da1074ad0819500d20594565828b068e087c10b801f060651b4a6494bc823b012c0838049001e19943ea92bd08120f2c11a85f7102e08f44fd889510622b2cbdc8ae88213003c08384e502120d9c35496e6821304240078867169e012c08380490cca1f5495e84090bfa13944318329160260ec109410980a2003c43188670096041c0248665257a10245a78109177e205c4fd889513ee31944f88d41171603fc59b8b7907960474580983b001e199408385fd09ca1f540248863042709144069086823b0e4c6d782c721225ea4561819515c60a2c1a3821f042e007c0de8d5916c9042608387d50096003c33283730469041e3ea800f0cca15c4aad974680b3003c431805d020e0164ab2805d020e0474007805910ce04243d9411d801e19941ba87b105a10426007866500ba041c02c8051023a20c4007866506ea04245df8045001e539c3cc805116f2199446f411d86ea04241768b25166e2c9c59780450426539c3cc838106520cd408e4381902e27dc6328ee913f622544f78cb713e2334c022813f14de29245129249195219d43b988430f150dd63eb98048427205c4f78cb713ee31945378a4910960f2c42d87990fae011409f8ca90dd609b41094109aa0610144434107801e218c02e987702125594028800f10ce61dc2f18665020e0b442b6800f0cca139c9fc42d1801e199469f86a91f7d041e346884b020e5f448008831063a206c4f78cb7182a27dc6328a2514de2c9c5978ca925422cbc18e881b13ee319459389ef196e29bc5248ca90d1a212c1e583d707aa4fa42cd82ef1c05041e58e8bbf17162d3c5bc8a9d147a297459b8817079a0c744f889f713de27ec66988d91dd2305465b889524924d1417981cf039a028c0508a630b324fa49ea810709ee13e4675410980ba003cc3b866502110a0638891ea81b727843fa405d80ba54b2032c1af1915017602e80db2b160a04088804505a212440324367801e1994c1142d1801e19941d840db81b6562a11ec00f0cca1acc9398374823b01145748aab07062c1206dc00f10ce036c332823d05a20d9c5dc881713ee319408e830f3016420c6e592b4823b01445b98b85001e218c5e1881713f622544f78cb713e235044338b49152628dc288868d1096178c1ef900f0eda1dd43b988412596210c6d8811d114a22844ab899b0702117208ec0691692209c869811d157a2becb8e8353057250221efcb85102e27dc6328ee90092003c33283df162e0ffc95a82bb0f321bac71581bd15ba59dc84143df80a22dcc40b89ef182a27dc77489f11a22334c288867b24822a4c51b8849074e0e941ef924b0fea105495043df9526296451b88a120b6028c8f043819b663a140a5865a85a308f43ec800f0cca216c1e592b50a220124433886300a2036c02e868d06ce2dcc51b8a5915262f0c58b8b851692602c5f189f113ee27bc4fd8cd31dd2305444a924925b25d9c301857707021acca2a82d1112e2d7a1c0cbc3201e2ebc22c82f32482028c82d42d197c627ec44a92d913de305461488e305a10d9e41680da85a3440416880a301364fcc0bb842285a3499c6bb82f6847b003c431805d0cca08f43ee8519008908f602e8045001e199420186bb022208f478a85f10de908f606d905300a2036c007886310ce017402284030222199442d8799105a2c5c5a48be313e227dc6888ee9047a0e0437a870f0e22180c3568b5f23d248840b1849d2f0908f600788671692218c807823d0c0658c4982836705722bea11ec1112f32003a06dc05d001e1994431886705a2036c14086cb008a562c00786650d9608f41d8d2b50a5e14ccb9a96e6847b08f423b806481b72f1c5348bcd178e2efc3cd8051102e27dc63286eb037a2d3c77489ef196e30544f88cd317162de479195af14ba28f454e800f0cca1a342f183b1163a0ffc95a82bb21061f74bed830d0a520e640598b01068e174c06d8ae31e021ac48c2876118410ec6375847f0f5e0dbc9c183d7116d0b46168958a86e7003c332885b07962cdc35985f715c60ccc40c89fb112a42449398b0085a301741b982d105020444022849700c90dce007866507fe4ad415d87d9008a04441b396310de90b46028800f16f2218c5e68bc714ba28f454e8867169e017434685e3163a0c7440d89f113ee34f46a089cb1dd20dcc3cc88570fb2011408882d10702403c3c78bb51bd209ac228853907622c0415c8ea7071e4d7c11097ad099e1d121d8d0d30c450e06007866510c61bd44b885f10c010b46028800f16f2219c4318381201e0b447804381801e199402281110d76219c43187111d6a1bd478085f10eb63864b9e437380a2003c5bc8b8b10ce2d3c58e831d103627ec44a89ef182a27c46698d3d10c62f345e38a5d153a0174332868d10b60f2c2019249008a144417982f118aa028c0de837f15c65114a77837286ff0a5c0e2913108450dce5b28dc517690b46388871d201e0ace5da8db916c9017602e952c850315b400786650bf63cc436b405dab160acc202805d001e1994c02828505021e64992886305fe420c1c8830f05a25934007886300a201741598665080a4c94c02879905020bfc1c8828521060c3c16892b710ce20b45b98b49157a20644fb8ee91c72)) (q (ReplayFast.packedGroup 6 0x3dfc03480810bbe11dc25584af0892111428785fd0bf7219c2fd45fd8bfa576c31945fd81fe18ca287c15d01ba00e40af80472a461ac4b65850f29be1e3c60282330eb21e642fe858b2d8117f64bd8c952012290a2efc15d01ba01a4398809108c2131429c85550a0a13ecb658529a9be14a440b89f113de334c65b858b16d24b245b5458b8d8215e2294cb7717322e249648eb12231130640b8bd0860701541ac84c102f63dfc04083990152007c9b8815702ba0c0caab84c905b206b41708449088a00ec28383893072562a260c055098219ec29486648873079421c821c8a53015433d839906b2007c152821d03ae121c31144c1873201541ac801f0102034418184c9090a121c02280b9054a40c2181c46128ea00ec1548302873301541ac801f0e3a13641cc8045091a132c2948e451aa6353405c43998e3a0d6400f805502ba05ec7bf84890102132c264850301bb51d49a4803a80ab035c1cc80550b161304024843301b9130600f835907321c7426c80d70b82011424684c128ea177c17581f90e0a203c76345df8e3a36a405c44c187321c7400f8461098113660ec82a50439037606b83990e3a0d6400f80dd05d61a7c022815d0d7610ec24481f90e09130624684b38a9a131a219c3b32d9101561cc871d01ae0d6402a843305d501561cc871d06b2007c26083b300aa07e425940558e3a08740ec805507f2057c8154055a91e0154ac544c187321c746d1835901ba170425981f908760fe405c44b38d763fc21ccc0dd0b82035c1ac85fd0d9a0bac25983ef1d4e10eca91815703f20e62259c5fd06b2175c2e980d70b9a170406e801f0d9a0bac00784b30876082c8048bd116f22e2c5d48b9b102e181431f85de8967003c31982eb035a216442b83f707f20fd421580452a460c0c09e84c1096600ec29b84d92b151b362fe800f003e0d6406b86cd0b8217342e985d701220e441d988650dae27c44f78d11196e1bd45c58ba925922e6a37acf2b20851b5e40b86cb973220bc5e8443388662a6a2fec35901ae17042e985d7012217f417583b30d951b36c07872921bd1b2e61d95ef102e27bc65b901f006117f604885d70ba617042fe819503621b2a2fec0dd06b2007c157872f15360c0ca3a81b1032a170406b85d30bae024423086cb003e1cbc2ab85fd098d1b2eb498c3b2bde205c4f889ef1a7a32dc2cd80311f2e466caae46c19e5618145cd43038d3e087421d830303c91a7e0258047054a0874021843a8cf70d6400f8f7f099613240c085030cb751d4a7d803a8bfb121c1ac801f0bfa087432d86231ed2075c332c4850089196e15b862383ca011c05c45fd88ee024421c92610bf757bc71a96928b171c7435d84890e021c1414281db0bf6162c5ea45fb86b2007c40882b92a1251d417581ad03f200ec0c080f108760574208458b86b2007c38e84890d762794763881308c215ac2b8856f098e2dec5ce8b8d0aaa183c329858a8be305ec5f745e18d661c3c36d45df93e227bc4fc8cd3196e26b42bb92e10d2a1144968458b97562f4c40b89ef13f232dc4d692c924561a5a27cc4f90b96158e23885338ad6402a27cc4f90a5f15ac28cc46b201513e62b1853316a213e45628b67010e00dc2e385b5175605cc2978b1f301e0cfc57282e50a320cc400b935f173a194c5ea8b390c121a5c4d489b111a622540668c97219d14be2c584f9158a15cc6ca809b0a662d4418d85c7175605cc2b18b67006a00dc2b4851906aa2b9400b80cd119e30546ff8b39145a1eda28cc5632ea23ad42e385731b2a14cc04382e70db221dc28c852e8b17171c5d585731b2a14cc5a884f9158a10245ea45638a662d4427c8ac5010e00d42b98811056e2c7c23597510b22402c3178d950a9f2f542048baa8a6713e45628b67010e00d42b9835110d641445e78811056e2c7c23597510b22402c301862f0b6a36545d5865301363994758859a8a5f14cc403854f09f20cfc2978ac48a9f203c40680872a020b94368948c8a67358c2e58471101a402a297cb1f01762f045b380231e8a3a8c57245198e3e1acc40387812b4d13e6707802509c3021c1ab85cf287e03ea25bc319039231e473344b58632488a258c98119a625a44d384a9250a1a7224bc49124f2213a248c34906b64ecc10090ef16a20d545818b1f16f60d7c5628b39072633f45c68b03163e2d445628b7b04022ce41c98daf123a305487e80911a7e3e62204c68d0b2a2e7432986091d750f7e03483b1019246ac96443b1973a1154100438396063afc562892d12923fb21c0c81122150dce42a885702c50d9e007875920824dfc025804728b10b4635a92030dc206cc8b684ff00750916beb94a4847b08f45728bc11f52495a11ec7ab106e2cbc92b8aca846b050c0a082f284270c8c40d4109a28629b2083c00f2b4d017641d8b3880b32decc1b8bb680a32f8c66493bc801f003c42f805d00a2016408395e880b301445e8961330ee0172028c05d001e218c02c81072aca017402c8107001e219c084900100ba0164084883100a104762a88c5c80a3017402c8107001e199443188670212047407f881713e227ec69e8d41112a01445748329042501460288107164a003c433804b009219943ea92bd081217f42728863307640141228b2d0d8a203478b81950bf2180459195972b5a585c25b421380ba) (ReplayFast.packedGroup 6 0xdc41ac84d90bae1aec02d8a61008615c480987050f320c0c17081f908760fe4438430384de17342e994df0242001c1ac871d153635e4171828b22da0e44807964f0fe2278c4f0897f1a22162c37a8b788243001c38e85288087203c408844e800f01541ac800700d22fbc0b2826f0b9a175c2e085d3008600a49a794df0d96205c4fc89ad024208465bc8b8b173618146be41219e561a5c329882f1a06401a021c05506b2001c0348bef02f6110c32d801f00860874152805b88c20484022404380aa0d64003806917de05ec221865b003e118402d804302431214259405b84de175c2e9805506b2001c0348bef02f6016c0fc81210886196c68083f110e20a142ab880b0f06569a090c26f0b82174c02a8d6107e2012c1428283046e216a02dc05506b22fbc17584311535001e181826f0b9a175c2e085d3070a11dc02d82111ef657bc61d8817000e27c44fb89ef19a631945088cb70af25c7c30a869117aa5be401881211aad0846221872f0601016e13785cd0ba6175c00794df00b62f445bc88171a1a162a02dd4df0732205c4f88cd30b16084402d4399905e2e621c2c30304de17342eb85c10ba60e1400794df07322ddc5cc8b8926a618fc6654399902e27c44f78cd3196e162c5b492e116d50e162e085cd0ba6175c7bd95ef2d2630ec40b89f113de334c65b85790d221662181c26f0b8217342e985d7060611dc1c2800f1ef657bcb498c3b102e27c44f78cd3196e15e42cc86152ac10c0e137844308720c0c02585c10b9a174c2eb8055003e0e6421783f11ac20c04438444380aa0d64040818117dd10e602a801f06b205ec078804704de17042e685d30bae0e642178a9b07e20b841f98ade885f0e6414582af070a003c7bd95ef1876205c00389f113ee4bbc6698ee908a215e4263971f0c2a14e4b7c87f287e30d6400f842e873300a41c2430384de175c18183990052011402a801f06b203c4152869f05c22a6a1ccc26f0b8217342e985d707090c061ac801f0b0e0c0401d430386b209bc2e085cd0ba6175c073865b06060e16a6f83f1102e27c41cc8cd30b1641aa181c5d30b8208dc2eb801f00520c041b8857108c217e428284c68603007c2ab8461098d09be02a8359003e03dc6c98443077201a40428165060610e42a683010a1e0e14007826f0052140a287c43900aa0ee40bd801f06b21c7426c8044870b0e14281d37109923f14281858700750c0602a801f06b203dc18183b90a9a059404280690886364c2448447088a177c18083858e62143a180c0550772007c1ac80f71b26110c0428303087205ec2448447088a177c9a7804506020a949b89557043a06b417082d900862a6413e803b070a141c3aa958a8bbf003c13780290bf23a749b8454d890e16b221cc30300aa52042ef801f06b2015407b808500d2110c6c98439001e09bc0148623055200ec2a684cd08a217ea311c5df00aa007c6c9835901ee0214007826f0052110c54d81ad0ae2121472295090075177e221801f0e3a1234265854d007614a60d682a9153510e6025805507720d6400f85290e623bf421c452980aa0ee40b2801f06b203dc04280691b26143e2ef94df07e2205c4f889ef0732334c65b858b16d22dac2cb92e087e32ddc5cc8b8926a6162c31f9216860701541dc8165003e0d6407b808500d2364c31e830320ba1c74398802929be1b5c1ccc9f113f2334c4d6858b0d2e3cac5bc430380aa0ee40bd801f1b2608dc243801f00aa0ee40bd8d93046e15bc2d542378d06003c34440dd85b2204a02ac0dd0a1e0fc4055839906061cc4014805508860454056801f0a5215bc31182832f6200ec23084dd090e08dc2274623808a104424583b305720e34117803b08c23f2a294c3f7008a122c2b784ae8a1f03741818731073200a49d983ef2b1512be33e85a488870d6404081811efd08de1f8856f090e02ac056839906061cc40148055003e203c221980d098a149c022804307ee5ec434385552a0d0376181873107320fc405687290ab202ac014872f00aa0d6400f84af090e15bc262853901ba00dc01c85550a9a13ec08a8045089e0a9435e980d180a403c11b863d0a1e3dfc21d839105c208540de85290dea28244e18d35102e2f2c5de8c25178914a65e8873d178d143e407816501a25404172819503fe0e4414487990a1e34f468886c50dea2ed2287c9a713c21fb4b8f86991749037602a835901ba3dfc0c0865a81bb0d6404080d101b912be1ac84af01a20604230865a895f01541ac8f7f0102118406e43f186061cc41ac84af01520adc311866500d20204068850f07e214a422888670bf73dec97795ee87e315442aa804507e20372294c01f00aa0c0c28787310122131423b85fa8a1f1994068808100d212bc15b862307320c0c398802900aa02441ac801f0a1e14a41fa85392a52037423084850989199625782b70c460e641818731005201540488359003e3dfc0b281850bbd188e02a80850ad6163c76385091df512be257899302f602e2257c4af0171177ea6f85df16d22ddc5b58c112591177ea6f85df17322e249a9863f1d5a4b222efc5df0bfb514c5c545df902e27e44d689ef196e27c46698e35259211dc5cd8f2b258a3e8434e450fabde5a4c3298fae8053003c01444af86061cc4394872f073201540488359003e0124023817b02be)))) (q (q (q (ReplayFast.packedGroup 6 0x3ad4b9c47ab8ace173c2708be529e64dcc2848636818721a441580c310ba2eaa061c82b01260d5c1aa833f10d221ac061885d0ed21eac8ab85950ec611523d5c82b01260d5419f871312862e32061c82b018621743b48b8d0ace20c44168b390dfa2f22061c82b01260d5c061885d1589030e415886b144e20ac049833f018605cc34b878b10ba2c7a3c5c9a9131638c23a2c0350c6d1bf635c8e188deb2f543218b9a88172ce43a58b9c8127024c42e840b17aa20dc3b38b368817024c42e83b190561d9cbc4409390d2537c205941b1b3e008c38980930b0e46342da885d10d221ac37e863d0ca655842f19441076220c4ba68b26876319245a88b1f158a0ec437a46fd881646342da941b10ba030c43596930afe20ac5a88b1f1d762b122bfc57f1585102e3c5809390ba4ecc8c6941b0e26217443482730126102c3de95a68aff2d3c3d58b1c88ab1d145d58b51163e2f545c68ac516724044b69440b8ad216d435d90130e0610f42499751081608dc3f882b92c41102e2da804703be0adc3ee85831fe5024e38989ff087e46342da941b10ba21a443587c70f921ef42bf845508161bf403492650be617b404980448dfb16d4b648bab16a22c7c3e58b8c8aff15a42da957914361bf470c40c381860adc2bf86bb0fb21fc62b488128fbb5c24acd8d1c8fb321749d947b1a0922f523d7cb7f171618245be478b8e26217415b9647183915fe42e88690afd037629680e6818721a438980dd10ba334406185b50afd030e06e871319a2217443480c30b9e15fe1ac874b0f15030e43494df01862c74b888609161e1154be840c390d621a406e885d29be030c2bf87af0e960d623d7d2950f621f643d78b4f0c1211545a047d98c062b0c304974d15691ec63018b8b0c125d345be47af8f56182441583b08f573b545ea457f90d2537c42e886b0afe5b245ea8b8d158a1bd67a78b388aff3bc45a840c390d621742bf80c3169d15fe435886910ba537c37a8bd5171a2b1430a831b16f615fc3a296d316711bd642e88690d025b243a5857f88aa1a0206ec85d01b90f7e5618ae317522d3c58e8b9b16ca2e2c0b99275002e026c8d640dd8e2621ac06e918d06ae1bd41ef8ac3169e2c744a18bd51daa2e2a1efc6030f56037437a86090e260b5c2b4858905c31aec3d742d790562e7206ec86b10d21eac2e785b50b960b5c06e82e123a6172c2e7857310562d4458f8ae51b2a2b145b38399202205cc00b80cd119e30546ff8b3907be4f5a170cac315c62ea45a78b1d17aa2e2c5b293e102e60c6c00b809b278e3eaa06ec7ab0e26180c35d856b1b3a10f406e859085af09cc41282d705c20b547f942d78d761c4c30187ab104a1ec416b857f10251f2e5628df116711ec61739501102216443d7c43d1b391eae42e87688f174604b684769ab321d9e3a593b28d1711dc3454761871a0e1c0ac927c8e8b43bc819966a8e7b40345be457d96ca115c5da42dd961e0f645a042738d661c4c434876704e635b419f82b7183a15f484682dd267e125421e849303ba176c01286db008a1d843c8457d90d21fdc2be42738e7a10f442e82728e7b1acc389839b0e7a1d123b3c85d08d609ca3b2cb4f0c1e2cf23a2c6b31b360e6a098c39b0f8e04c2027c04f019d15f635987130db610fc3e487c723d61f8421e846508d2011438280250076077c6b6833f056e28043a2857d12a202bc0b08d1c8e8b02a43a24761815205e43a2c08101e115f62be84650bb51cf63fb91ea8deb21a4a6f46d78e5a3342366c049016114560eb85148d8347c46f683888d1316d42b386c10b1e10f43448d188d97057c2d246c18b6a159c360863d28d210f4a6846c1a25616d4414835b061e1b343658925135a1b5c5ea8ba915862c745808b4f02e60f64360841e8daf1b2c49289ad1246315c2da8829061e0d6c366882b147e297c5508b5117562edc5b38ac516062c7c1d181731fda42a434d869707ae0f5429d861b115a275c45046cb8b6a20a4187835b00d21a7c36585b510520c3c1ad80690d9a1a7c8ec912b00460b241d18ba915862c740b983d90596108c0ca828b043206f491a8931135a1b02366c0691292248434f91d900d22524490869f129a26b489582c90d821b2e4158b4e8d83159c1d18ba9158605cc34b93b32b4e180c693469f96a22c0c9d18bd48d134d1c2d245fb8bf6188a341c467007519ee832907716711996b39803a8c4716d42b390608bf702c42f8c15f0bbf10f4a34454d8ace5342294c1bd2b25143e4f68e292ab5141e2b493b28a0b1dbc9fe45038c2a2f52259c98b1d85110e4358b508873258c65b92e288634cc42c7442f924236bc5bd43998ae6173c8f98d94870b1414406914a82df182c0b743718fda1ba429f8547090107a636287ef27b209040f494a686b33cac5cd8ba90c0a2de2181c66929010c064178bcc84df1ae438d8c1c83f73acc68e412183aa429a073c15f046d023e10e821b055206ea02dc48908ca131a02ac01f06b2136400382af21e62a6c022817b00aa00d412e824f04b607ecb5c815d0b9a023c0784055803e001c1578a9b0376122423284c710061782003c443000e1c7402a84890601015622181210076001c23084890886048401d800706b2007c38e84d900aa016c2f8826f01ce01a422181210076007c003871d098e141c29c85d319ae) (ReplayFast.packedGroup 6 0x2a44271855a841303040038a1724061e7435c82090e021c240ec8795008a27b41fc93b2841307e40608007142e480c3ce87470f9e0d34104855b80860b8a104c6b905b24ed440941f98d720d3417581f902f60824a548a90841307e40bd8185069a285c32d85012846124c0228a75025221c4a818495046d07e61a68a170cb6140417592032846572435c855b054a082c0fc82090e06280c07887cf008a5b2c9d94a918e0207fc3844a8d8c1e2df253ac6b904fe3f04022455b869a10ec53a82e484ff4dfc13f855a94eb1ae415c96ef26fe1d643e793b2942f00dc01a83bf010254643cb479583b2080c56f80448df7204424a85aa8df305847ad46ab8d72011450b920c8ccb2b1458f8b8d0646026c8d840c1818215ac540417f869a4144a3a866481830d3406086ab02fe11ac28587950cb6021416c8a7482ff0304355880f10220d3466b878f055e05fc280850d14c2164404282d9152105fe06086ab19ae1e3c3ca880f069a196c01d80850b0e008c2448d84818305fc38e87110a161c5c3c793410ed6030437c808500465ec20bfc71d102205fc01c85010a1a164404282d90046010c17cc7110e2e1e3c1a686fb0dee0854152934282ff1c4438b878f28ea1c6c38e8717069a030404380850076008c15497b1037a076437d89ed0086138c0228a8d02fe0fe4a818867208e10ea0bfc8110b1205fc2d8887082ff0adc40882b92cb205fc21d83cb2bba205c4f78c1505f2517459342f995262b1458f809b05f12a4e41a900d161e493c5944a8d8c6e2a2e43393b28d57030416c8811010e021435c834d14ea1aac01d82a9043e008c2448a61150f1d1c3804a758a16118c01d80231b111aae35c9207102200e42809343089e298437f80230435030635c80c10ad6481ca17855d869a508cb118ec70f2e1ef49a140c18e221c5c1a694232b921e5c285932280b3137401d405597aa1aac43a855d0f021e14494871714f61ef435c8bd3078e1c0402a882f173a15c402c8a75236a030202cc81713e220bc5ce8cd3008a1114086944100b2553202ac7170f7a1ae4380847714f62c7c5e9848d00a9157638b82af150e1aac53d8b1f0f7a1ae45e9880b0e0211dc292855d00ab015487f8ac5171a0c8c04d9266950f1ef435c8783101613ec3a846ab95161c5c3558785276a2a1c38b8a8b0d720f1c35589290f7a1c045498a8d00892a4e22293b3021b04342ff46ab8f7a202c35586a51f7e4eca546d6bd27652a2e40287170f7a1ae43a8844521852a1eb1893b294f7076c38b8a768f932dec3078b9c8f8f1f243e38044891b123481f4a7989e23cfa53bc6b9237129d6025972725361c5c0ef4a6f8d724112180c301172d29b6414946b20b9264e2e6899306a650fc9054a2184c22882535c24d056129a621f85f9226a08dc960850b23cd299619e90a094b717148874a59a8823bea0eac1d50eb124e68d28789088a24e252bc27f088a1d6252aca9d15862fe4528c09707ae0bca525d441283d2926408846b29a1291e3948d62948324244b48e411efa129216fc72513ce11c49ac84cd0d56452c2c9880d05bd28de66786c28317045c0c5813c9467118c2c745a98ade16a2513c25d036d28962b5858894474f3436d4a1b8af22daa502c5b5091e1c644478a01a0ba3f124ffc60521311b5636a978c93d7393c8b790ca93af00e40da40578f4a015a4e6ceeb1d09272e38886b30e0926fe30290bc8237204408d48f98c7e3aea269c7132185046e1f7838880af27e44d686950d2e27c4474805717ea151446e88f90236134c2f449b98b7216b24cdc5890bda113a4ccd4a92c5508fe6e98e77047e10924b7c3550125256e1ec82f310a6024431e8f9d198d0b4e3b4896f12b621dc38982d292df25bc36b8876930711f49bb8d5a92df25bc1af897190521cb443b496f975215fcaca93b32b4e25bc33b864c92df159ca6880b10c45256e5df8ba90afe16d45618b1d169e2f5457181c912b62c041b08d050d9e20a4497872b0e3e24245b28bb5002e54724adcbd52b4e29fcb6442d3975215fc2da882912b6159c2da82d310ba16344a8959492b721ac4ad42d38e260b4c1aa886910ba16d42b38cb329a211ac344495b90ba15fc4348ba885a71aec42e895b10d221ac1698ba924be15fa4adc86b06c125469d995a728821ae43de91228aff15fc5c5494d8c7a19acb324285891e391422090130e0a300414291a28a07140c5bd48e3856e50b246fc57d0aed190e321800f16ae20bc5b248d98b46057c63d464396ce2bb459d85730d1a2abc793820116ae181432192188d970adc05884950d95054e1ab82b71d2242840a9915e919340245cd48b78d6642349e48704912312545f448879d9a205a426c3491fe920ee017813b0d7a142421f8c6f0075200e2b5846b0b2200bc37047fb801e2d043fbc865172d1926541800f15410b46324863f163e003c58741c78ace204c70c846b05a20e02076cb090dca2aa458885471592404407687dd2196180c302845126ae2c2a076caa91612005c0f38b11162a151c5358a23148e25b44b48967117a243444a89ab13ee278c71d8b1b0fee21845838297202205cc720918925321fd43ee80ed282e071c88b87a3282a049461547f7906a2c7a21cc4391dad1f7614b8547002e05cc34e89a91356241c4b38ee91c82129c37392968f97)) (q (ReplayFast.packedGroup 6 0x3c5cb4aff86ae173c0128e9f15fe054405c86ad8ace1ab2612c0852c2d308e0568622977318dc27f850d0ea25d4c5dc4c21862642d260fc1c90626467a60ec3250e9a363c14849998ad23c523d5cbcd272e003c18046ad86ae170c9b987ab0d5a3a7a3c7c5c306ba20a435d8e5917d62fcc24a907d2b9e266cab684bb13321e3a60dc495116d2fae2b785c3092a2faa1dfc3bf0875305e2b494410b121634a87846d0c69304e042921a981f172c5b04c078b6a1b5a5ffc5b5176720a4573c35b10ed10ae6d3842b294506ee38d8349037515fe2bf8ba895532ecc5548ae7064e2c1a168cb1105a22c325fec5cf06be49e25f9c56d0b8602ac96e41bba382369c12a81ba97d32d445d5908b15c92f7624a90128f17041c41c475d8f161a6a2fac2970eba17d47194839a06e20e45e3443793c63ba44968437130226ac2bc869d00d249ea5edcbdb0ada2af25edc56d18692bae1ec8d42954f2eac5bd8b9d137e2b124e8caeb155a27445534aeb95d60cac1938acc95d72bac1988ac697b320bc5a04bd7958636ec5bc483990722e6a5e5cbcd169e2b0c5d48f0516c92f165a78ac3163a2c045d48b7930362cda59ecb3d155a2bac8e68b4095fb2bf45638aa715ea1f745764ab196ea2cf45688ab116a63e043ee4bb18faa1f5c0224a89979a2d3c5618b0117522de45448b6500f22ec2560cac116f52f0e86d85789777338c4854bb98b4a16ac0af90250d0e14b43a844d18ade45f42df8487069216942d5815f09a12ec60b985471e0a351c4d489ab11a635fc24f80ce96bb2d1c55d8b9317762dc45d08b5d176218145dc4bbd80d2603a5dccd671e092ece6af95a315d5103e3938f851e8a0d542074bb195762e4c5d094dd15f12ebe15b849527952e9e23c84a287e7011405483f31e112e965188b9297474d1c2d54b9f925e3194484892b1a7a07246fa81a52a3a127c3634b8986aa0b9256ec83915b90ac6007882b15c9093615d843b056209341c342b185760ac413a83869127224c7824b2fa47e32ec94c4adb9e320dd42b7966284b31acc1aa81b10502087c12c8ada8dab1b549014adb8362489a366ca011f8a1b342d640ed962a2c3c0768b06919b1c9c3868ba1165e2aec8478b4717262b6cb7a817328b618144664b2396562c845558acb164640443ee4a238d6e288a294c66f0a5117561ab85d51cb12e1629a823697030d5ca3c49f58d6a1e04849493d8e4e45247fa86df097a008a368c195199914a63388044804f1c5c0ed86bb0e0a1c0c3e383c714f6009a02ec3472985009e5e4805d05763dd41868157004d110e39684430fc602ec0f385731542297ca33834917aa21ac4348b67004620a45a88bab1b2a0e8c0b986d1176e24f45e0847d0a524b3c4a489a914123fb42128d7330a6482413388ad122a37aa49eca7b2a9d1b465ea856b10622ce415d8a2d2a9d14a64348bab17aa186c30c90490c0621ac5a88173074615cc3968349105236542da946716ce110c3f1893d13ea1b444918d4118ca251c212828b043a369c29446d1832a15a464d82cf167201a478a86d10b2127d64358b5106921cb48e0821f04360a2c0de84251292270cac9493d82e60e8c1a48aa1147e24f48e0821f04362f0414581bd08fa1094c0e86ee927b05cc1d181e7057e06544fa8949037608ec49e4443865e0c9c2218bd293fb172c4fe4b778ca63992524c2bf176e2dbc15f8bb70d6a15cc707834906b62b1458f8b510ad628b42358a490db6171c6ca920317562f54204862d27512dbe35a8b6388d642925b0c8290e5621da5afc2a70e092d6e2e8887686131e8c18487ec969b16fc2d44b4b8fa23f225a4d01d2b1d2d1615c8b358ade310a598cd2b1a9e4892596c3a327c52c662cc859d0c7e403258bc3411aa92c4e1fd9286960b020c09d858c95ff173c1ab808501ed2bee3cc876b2ab651049ab4ae9909e4e9256cd29916a127ae14b8f3f0eb627aa560c605173907a6902877103d12af642f93b2881f45f40114159871a0e1c0ac840e95732fcc9b84a9b967e2d0c5a58b3b1dba2d1a54cce8b17292a4e5a98b6b16da2da491f8eb11b652a465768db315e12a1e2e3910a94eb213c9d94a0397822d4458f8ae51eca2ce22d0c33f03621e5415b93651ada02cc2d08f188f2b0adc19f9365008e0574b5f40d7856e574c3ca936501ae3dac35b88d988d61b7a3cac6b31b321b74285935c8dff1aec24a85a50cd21bee2d588d90b491bde0a886b08d971b7436d81b308e600ea355c0870c621632249c4930ef9196e02281df2e4d1576359870f253631ea249c6cb0df50be64088f6a85b31ae43e781d50759080635c8445150d07660ec820103f10ace12e879684031c6c43081290d720304100857110261aac27391350a1a4d8c2ae41f990c24eca0ecca1703b251d401783b30a0207e443093b30d725bbc79a41f983b20ecc0608a1724061d6c0fc827f801e5654007901e83f30ecc00381f904132dac4178b7883f307e440b89f11a7a402415941f9a0122f420ecc20903f2111c0ec82d9188d07661048493088a111c50b9203069a07643e787d30dee1bfc02282170552572489a93b283b30d3410481f90d72076438182e3088a124c35c834d05721d644d7904104fe0be4152953083b3082422281d91f0e0ae482042098182001c50b92030f3a1ae41a682090fa2) (ReplayFast.packedGroup 6 0x388c65a80a724822bb4567874d052e3be2053d5ed0a8e382c7048f3f0d2a1a743d18419158e2b545688645014d10de0128b01177e2de458e8ae317522d945a78313086d089e1ac89d116ba089c5e68ae317522d945a787dd1585089e5ae89d106b2089c2fe85a10f5517f657a8ab7168601e455245a193a2190c2a38bd915fa4c14a058a0b1dd240e22b2d305226514be5dd81f0857b1ad415e881301c20f320c6caf317362c3c5a0818d260910de0e482970a8e10dc70444c79592422458443cd8882429215ec78101c2023407688610f5631bc42f840506b21d6c35a8811214a10f42288465057a062c26383cd20da0d9c2bb897f14123cf2263cbbf15f22dc45a38d5d26090f361ac8a9306ce15dc54d897b12fe32dc50493051521062e54a85a481db0234637885f080a0d6407087810d6a062c1e085c30ade204c430822710420af4076852f143d03b64e884c7167a0f34076452f8d6a21844e8878118de0d64901875b18be100c08590a50f321d242288a8907160e446ae8848857b1ad43eb90a5057a10fc93f440784620a221e0c18b080a217c0708c6f0f021d6c43087ab06b214bc1b3cbbf17362ea45c58edf16c9062e39280e11ec1023607086b5011a1c94788408d831631bc42f84050c66038490186b506ce170c2b78861104a3c541e0808c86cf062c176840510be038463787810eb621842fe87ab06b218d461a85db06b2101c5df85651735062e1768c6f10be10141ac80e10f021d6c430818b06ce1eac019852f177e2e6c5d48b8b0acb3b7c734452fa8a61eac1ac8635186a0d64203c82f15aa2bcc5ab8297260a3e44704436790be10140c5878110c231bc1ac80e10eb600842fe8301080e2d741b3852f16822ab45a18acd08722cea297c9d115fa4c141d18a09141a283c4bf89ad112a3b946dd8ab7156a48fc5574407880e1c9442f80e10f121e0435a90a513b2012c3ea85dd0466216c3ac89391d36132a203c72510be03843c086b507fe42944ec8a6d2939062e2b7818a85fb2ea45a781731585062e4308c6f10be101431980e124061ad478a881307820bf485287251046054c046c08d0316011c20380af1e110bf6369843d10520bf42d54405880a038435a846b10424292202c52f24050dce6d98b5686cf2f345df8b9b15c62ea45b28439158504865ac8b57155e2c2459d860911f103eeb5a96a10b3636cc04d8aae81c3321442f80e081df18c454340e182420ae415b8c850f12480c35a80fb06aa3d140d8893d1fea1c9c20780ef01c203ac17586df025a10fc1b381b98fae1f541b9804481f7048415c82b710223214637920301f6021c235858f0b9e172c2da88610a6e2e0207dc121190a31bc901878103720d5cc1e802501f6218415b82b9004a020431984050aca059480485a08c6b2d045a1863f153516865df8ba91f7249b41084565827a548c0784405856e0ae420240fb86ae480c04085c319da03ec09986d4837331bc09082b9056e32143c38781004206e44308743098e159474c80ed0f660f362d09009166e2efc5d48ac31f720f34b1d45a18b422b2a2b2c4c706b21c9407687b315b623342b28b230b432b8ca268ad48acb131c3928359119a2c8c7b28831126226b45e54537a0222ab4566831f160d131e5e68b33289a2e5a113cb7115622db20dcc8610e8206e411384c71619089e11385372fa6159459b8aab107e2c822b2d7a11062232a29bcb2b16222d0c55b982f16fd089e16884c7044e2cac5d48ba1168647b456b44c797162e0c5938ad323da2cfa113c63f119104866428c6f0f0e1e043ad86b5044e204c09085a100421b649af885f10c214dc392856f203a0d6422084472662131c412853905ca01a461785fd0aca214c31f8ad516d62d045e18f3e8acb30bc34a89a90aca25fc2bc8b748acb26a44d5897f13163ba42bc90231e7e2b4229bc6d9190a1e1c9af879510c2217c2d081210d6a204c1138c6f0f121e0429b8ea710b618d42b7901d0c7a0b941ac830f0aca2e1c58a8abb168e2e8475d8b82970f321c5c38b7f15662b4c3ee8b3e990f1eac76e8c2e8acb2d645aa8aaf16763aec58445378f0e1e0464286d910be15949af87950d6a204c201840110b20114223844b0a6d1e563eb87d50e92011420183868db31b64411978e8db3168409086b5044e31bc36c830f06a21e5459288130ade2e0680483de964b217c6424795990a217c3ca4adb96f22daca268b248f2b1e043c38c8502421b641a887430d6a089c2d08021104a4dc236cc6b5044e16840108121190a204c3c3878126ba20a443086d90ade217c80e85db0e86111c26347438ac2149caea949c8b43048435a822718de1e2490187870f021d0ca838b81080b0e44804960882431ad46428813044e1e243c3833f2f1e4d743ca85a10e86112c643840502422b6a643c233008a1f543ac4c8598de4eca640d52116e1140e2818baa98ff18546dd404da40e013263cc7d11f8931d63d08c75175131de5ea8ba9177e5be463acb8b2e622d92637c27f18d331bc634874a98df480c087878918de58c461ec4e7187931be007878110e131a6901810f0f1215a4a208d2698830d3c0c8404d808a1f4402643038b720c0a429c5950d1a18fc620955c87c70f8c47a885298bb203c9b24153815a0d2c01281532b0d312600788769887020c316858c9883))) (q (q (ReplayFast.packedGroup 6 0x50c41e8fe4813f104c54e8a5d147a1fb43f7853f04ce049c34b8143108e416404f829315c5049e3f782670fda14fc32288b112be0dc2082c781179a2f4440b89f9135a27bc60a89f71dd227c46698b79175231bc1ac8b9b14ba28f490181190f0e1d6c082816503021a5c561863d0c8a027c57181270fde0a4c86e410598de2e6c5e88ba90f02480c0828ffd160207d66378b9b0d6a15bc41e8e19166d049e5e88fdf2b0658d458e41058af201a42098bcd14ba04643ad8ac3020a2d9473285471c16147c32298470d3904162e090bb163a04145808ca7012258d41dc8ae2820b285cb1a8ae281e731bc54540f1869a0efa04fcffd0af22c040349622813318342778ee280af020c5c5836717a2015c5618c6f17361e045e68bbf24061d6c26089f113ee27bc6698ee9182a20d45ea8cb70ca2026458e83231c62026c4e686550b3a2d940798ac30136297408c809f05ea2de4373867481331e045e68bbf18de2e6c1b38b8b2406130441a8bd513ee3ba44f88cd30106297408c875b0ca202642cd8e850c7a19545b28867169e027c1ca8b78813f18c42b58a5a813331bc5cd809928860ffc72f409986ce2f4440b8b8b00ae2b0c04a809918de2e6c5df865101061a343c08bcd153a297490181190eb627c44fb88e91dd2319441a8bd501e21fb43f7810514621ba42cb809e820b0a3c079c867169d027e5fa888b11ba25e404f40f1977e19443468a9d14ba1e947ef8bf5111618f44a688670d461a9446e89791b6616645a78477013e3cfc571872908ca130a04fc54909d613c42f4883d0209020e1b3878110f631bc20c8ba90f020d9c5c5805715862e6c35a84c113e227bc6698cb727664b8496496651c6211dc0488b1d1ac20fd40c18b0129ba2de404192ab0576397a041c4710ad61ca497a86df03fa3ce4227405797161e045e6836717a22efc6378b9b2406027c5d4841901e2015c209818101e6205c5c58bbf153a28f44f78cb70ca24b24b32809118d6020a079cba9153a297451e8b7906b2049a041c9f9135a27dc48480830b9a11c4151931501ea164c5718015061e180cbf581f50fd21a5202bc0f106ce2f4404f8c6f08322ea43c08b9b17162f345df8a9d14ba28f490181190eb61cfc5a7831d103e27bc60a8cb7106a194496496650cf24e1402b85cd0ac5015e5d48b9b13de32dc32889f71dd227c46698a9d14ba2de41ac80570ce903c658e809f06ce1e0443d836717a2027c3c08c6f240604640c080f32766020c0c083f5030603c4a4e804501523da40b18811025e4592078c1830d6a03c4298852d03dd03c61a1823701ce0fcca6280f103fa081c46c41838096011c11b837481e70d0c2098419175202ec5c58bbf173629745bc881706b227c44f789f91906334c65b89ad0b164ecc32892c9042201a41fa80910282211c5f782631e11027e6378b9b06ce2f443c087892406027c6378b9b106a219c5ea409f830604643ad809f010615aca49409f969e1a3405d8b8b179a2efc54e8a5d147a1afc5bc881713e227dc4f789fb19a63ba465b88950ca220d45ea80f3163a10142cd8db32cca02442e984ed15c63c0479f87a52496152421b89770292050404f84c689db007c5f644d78c1a3b8c27685e8898f25544608c2908ba0a549778423065201f221bc59b17ea3d344aa911325de15e4306845c880b2c743288cd314ba18f432a83958cea1e6495a8e5e81e72e2c5df881713de32dc3288c1513ee319477489f119a62de454e8a5d147a0c7420286750f4a22c444e80f309ae32dc328839481e70c745df881713de32dc4fb890916f202ec5c58a9d147a166c6d996650b32024400d85d308ee0dbc7208ae3003e46f407984512e19101632a925c86cf31bc9d983018eb61e04901811918de038404680fb0782217c1ac81f9060208241b38a2f15e62e6c5c98b8f16822df415e8565305628245058a0d16ae25fc77489ad086e3b721b3cc33105e2c041b38b4f0832101221bd5ed0c9618fc3238a5316ae225c9f98e0888332e6c5d4863f17151016c1593ea878303ec046872701c231bc90181190f021ad47c28b25080a0f042b78f15201110161ac8a3d179a297454e8b0117362de45d48ac329ba261466988bd112a269c9d98861169e0bf45e583271c26486434e85bf1dfa052c3208545163a4fcc11f43c198de03ec5928359011a1c9c7c280e10eb64ecc430840522662aa41e085fc880b31bc07d8208878320bc15ecb4128162ad207dc08d0e4e038407d8f850b6a0486235854c81f702347078c6f157a31bc0fc808d01f615ac35a8f1501da038463787810eb60c044518121119218fc15e83c12e950af64d4898b2012599207dc08d01da0384637920302321e043ad82bd15520c0461a812101f628bc5418af317362e4c5298b0f16ae1cf45a08ab50a8e0e8c0b984b3242234dc4a489a90c320f5c2128d7327e504865c58af10f5e2d545598b3f0a8e484a07dc63f01f6262c4d483c102422d921e0c63f0a8e48fc34d860905f90af663781f8844f2924aeb40ed8e4e15ac4fe408d98de02349d940a7a5ee2f52046c0ed011a31bc42f840501c2480c08c87810eb60af41e088610b2a1c941ac82270f5610dc61a87ab0e4a029c57c8b47211e4c147c88a4c814f02ec5ec85651412282c5068a0f12fe248449689671dd226b444a907f098e) (ReplayFast.packedGroup 6 0x1c6c52a47cb90be16ec3468bdb0f96296439b84950b4a19849d94a598b76217c4368f8522ce29645ea81f527f5296642f85bb0f96459c3d58f852b3220ac1b681f52abd1f2e2dd87cb14af07d452ac5bb10be4ecc3308c4b0c4a213a3e5c85f14aa1f2c9d94a5590be1c3453a4a4d822a0e2a525c7a530992906587860f16151abe5a78b1d177e2b8c3578f6485f30a1cb20408b90263fcc17c94950115287e55a807916d5285e38d8d5293fb15ac78a49d98cd2617a4ebc33d2401268e2da834b067e1532344c72d180e3984344499b8f8a317a4c9d55112f7003c41c47078e2e076c3834977801e55424b8c451207525be66984c692bf4db419c83e91aaa30144adc1570229254634a869709e6379a4a6c7a30fca46bc8b9493d8e2200a249cc07919b523a61a58a1291bb1c6474a424598de091436e48d98e322fac2df848f22a6008463c48cd9e0a1f744d548cb8ad64dea460c9e515fd1b2e07786ca82cf0f5c0b3842281670cfc15b8305193a057405948a386623902429c2b7150109be601826e8fbb0cc400b86b31212290484b8a288f67123c2b686610b49054e2e181528f5f2ef42bc40f78af201a407b46058c0a3b7a07bc3572a3e03dc0b2809124de1a723cac7251ac51d96238986b0ac2275c3714385899a1324292986b0ac20e146b147438d6e238a304c6090c7e3ab49714741869225c237fc5cf10511b9e59b85a18b42566236cd7b728311b563d0895a8d9b32dc33c465d8a3e09a4456465588ae1dc414a8e0713c23822328c75b2e6d190e2b790e10a32075c8d146399e7e478ca2f42858b7e34c40108719091e35b426482850d9918d6bfc878a8c1b402459b45fd88ba35bc2a545e98c3e18e22dbc07325dd168600790088b171b140cf88828acb0a5c6e9811f0f9a22b42828f3e8ac7480c36540c1818247aa29bc15f295114662de90ae89db12742bb404f809e15e2275cba90a8e2f321bfc31906fd07a6bd3985a805700ac0f4423d8fc608f21efc53707bd135e63a8bd4898f15cc2c5449786222baa22fc571133510de0079758881315ac54344058ad2292a1f9c82b08110f6e30a8886831715bc0c540ef8ad603ba1dfc007132507664b781d887730c9c596439592a256621b8c00f092d0ad62b7980c848715a462142078f7a29ba0fac56f0dfd05a62b48a58824f15c45fd411d801e0f6a008c00f002103ce007943a81e30aec58940c7856e299204fc7cf1cb502662b5910a80c70cc43ee40578eca2d02016d20306ce2f4404f8b4f020a2efc02b80c701e231bc5cd8b790f0216545e68a9d14ba1d6c40b89f113ee27e46698ee9135a00b4306809901e63b8c2bc8f3f0fea1fb45b2845115c60a3c3cc96f90f461e84394812702d221ec3468063023a07d409f888b134619720fac6b5008a15bc52b85a4823b154424584c280c7205c4fc89ad0c1a3b8c0b483cb08a203cc5b289ef182a27c44748a3d09ae20f40318b3718be4ad42008b1d008a0bc408e8a5482d318f433584f51751049e0b496f8805b1e045e6836717a22efc0638b79013e205c4fb8ee900ae03c4637875b276600b43f78127079605a6a068fde824f1e045e6836717a22efc4fb8ee90eb6027c3f787a30f4a1e644fd889513de30549018b4f020a015c54e8a5d147a0464211841d024e2c740b48b01073e36846e6416983ea015a093c78117a22d3c35a887b0cd64ad459b97a91d6e2c02082c333066a0c741948ae315862c745808081301d00b63c09203023231bc5e88b4f179a205c4fb89ef276630544b48b9b153a297451e8297052a229444e802d0f461fa49f981270c7a19147ef81051751049e3c08bcd0fd22d3c14b881713f226b44f78c1513ee25a46378b9b024e2ea43358fdf020b0f2c335813f0f3220f459b92b508022c74022831d05e60bc404880970dce0c0c00c84a716c900b651e8a9d240604645a78781179a0a5401689790eb631bc5e8881713ee3ba49d989f9135a2e6c52e87ed020a4fcc791847702d2049c5d4866b1fad05a632285e50a92127477141278c0a6142082c81713ee3ba43f685131e4503c663793b30f02501c3c08bcd17a22de440b89f9135a27dc7748b4f18de2e6c54e8a5d147a480c08c875b16ca03cc08280f10c7a19ac5d483591cc904163cc87d70faa1fb43f780450a7a04fc9f940f18f02216c43d85bd01e103ce30682b481e331bc5cd8e5f07fe317c2008a1e818f027c3c0836700ae031c2d8887a818f015c2b385192405027e6378a8b00ae027c2b385730f020d9c5e68bbf18de2e6c54e8a5d147a480c08c875b0d7e2ea409396f90f4a1e8c07986030c0e081c2db85b3158613045b289f113ee27e42a38d411dd225a44d687f50516041431e867d0d3655f40b2816917ea2554614845f0526090412180c715c60b1c0788b00820b1e04b7c87991fbe560c7a883f9020a37e2103c5672215049e5d4856717a2049c805847116ca30b47054127975216cc2608b65234227da079c5670f022f3490187992df203cc31e8fdf2b063d441fc81051db2494c2d741058d6a24e2079cba90ace2f44079900b08e231f2079cba90b6613045b2938913f1027e3c0836717a2015c2098595179a2efc6378b9b153a297490181190f0e1d6c5bc80f31752205c1ac89f113ee27e46698ee918ca26b49d981050796027c7ef863d0d2e)) (q (ReplayFast.packedGroup 6 0xcac5b3801702b22a8451f8a5f176e06945ea835d0fc62ac44dd890b124a07dc0f992d31cfa09943bb8779114a22a448c829d074646fc9538884956322ec5b380ad171a2b940ac8227158a2edc1ae84d31562194c2cc4ab196ce2b941138ac5015a05645db835d0ad22ac45e083c32622575a558cae5034a089c562832b16ce005c05686b90e26204c53b81bd03e6240c60a8a6f0576575a269c47708fa134c5e0435d97aa005c5d58bcf0a8e4eb41ae896b0952129c202c4512b890d763b681a513761b12141cb6717562b945a88ab117d1089e0568ae511a22c7c3f885cf15fe2c0c1418bd5044e06944358b51074632f44918c6527665f0c2b484510b120e545e081c92b25089e3c587f105062edc4358b5111a22c7c57f8b0315ca02b45ea85cf171a2d9c11386b50f0227d45e08195132a072423e8ac919790a0e0ac88d1163e1fc457f8b0315ca0c4c2e780ad17562d9c5c68bcf0f16151c1ae8b51052e0a0c5e081c908fa10145db86b5011a2b2c370817508a2194c6c84acb95ca2d4414b8195132a07c43a989070f32278c56c4405839229248ab8ebc85070d743c588d1163e1fc457f8b030b9e089c35f828286bb1e2c0ac88d10fe22bfc2e780ad17aa575c1b6835d2bd61ae49d684e7080a2b2c3159441005e400c11787d10fa6576c9168044959715a435c8a690b111016b9b964928810d7646887f115fe2f3c3c58159163e2c0c5728313015a0d745b385cf17562e3472c8bc1011a072423e84050d6a11ac2c786e100d206544ca82cb15931d4c7cd892291a323443f8494395d22f52468c78b26f2575a202c56922ae1ec476e42cf810a2f9a056c02502b20b3c2e188d116f6159c4a18beb150e308c1a58e831d2202b4857900b088a055462e8531241652b4343886b1aaa536c202878b0e6e1e24940494392862f52524c1c90626069461090f492870b3c4688b7b0ace29244a18b5110d61e3c9d249439492009416788d116f61ab45818a5508262c7c14187131285292601282cf11a22dec3568b0315ca2c7c2b385c316ce2f048c08a49176e557c3d581a5184221ac48289c116a2307c81383a3093e5f0a524c025059e23445bd86ad0f164ecc07d86b52ffe05d2468c5730fe30ec45ea4795909e1fc43c542cf859e1da22f0c29717562f54281806311262f043b68bb70b431c3446642cf95ca2d9c562801702b22eac5508a3f14be16d42b385e10f2a16aca3480910c7a16845a88173066226cc46888d31a7a35044d48a4917aa42a434b86030f62186c9ab8f5f00d22b2438f8d6d16060e8c167943722192b262288bd5087e40b4988970694932eac65c8bce8b43159c1a2886b1a1e1e2c5ea85a10d723c54acc45a18f161cdc35a8f150b411e5621e8794936705cc19880cc8f2b159c2da85e10a9a2f5441697f9179117862f087618ace16d45d194688bc32b945628b67002e05645d584770bc22f3c2a384a712c6325424a90268bc317843b04767984227023b0c5b5087a15322f0cbd515ca2b1458f831f02b221ac0618bc11faa2d14aa7415982b221a45e7422796062edc38682271cb105663c58159176e32143c5959927661d2c31297368b3b1d2c9d243c3971a3a8c58f415997aa05643f1876d0785022e19f82b70115102e2288b6704624b1c3cc87d322d22f021e1c6bf0f162d9c80f93b30e9615a431296bd2e7209e4228843f171a1b0cb8789b3008a325411892c70f321f4c5188bc082b305649d9884f05bf118cb9c415982b21e2c35c8bd505be407c1dcd3b305761aaa16fc2df10d22c7c436828285bf1e2c35c8b032bc61b9c15c86ab276505664368b510f161ae42e8871917aa0ee45818d6d05be0f0c3c388310dce4d7c15c81590e92475c93543c396f62c7cc1e8ac50e32178422888b708ee123c5c6809b0b3a26244c88cd3126615dc6ff860f08150ee64368b510f161ae438c8bd5078600cc6428ac50bc21e5436e845116f606541dc939512490f0e5ea85a110d21e2c2e88719163e21b414186bf1cb229243b3428396a22f3c5ea8ae5176e06943b683c3197905661c3876102b20a0c3814ac7a9760e1a55dcab3143221da55bc3551fe92ace4f3887706a20d6c010852495632a244f44aaf88a2200a556cb9d155721845a04aa58096011c11b8fea9537172c2b594e495272e6c5d4898d13163ba44d48f3f247e2b8c5fe83589523026c18d91e111412a26198801702e6151c69c896b135a033c8658f0500d237da536c7010e0611dc0de8a6c950f0d2c37f4a83971a194c3ae4a818d6647aa53ac35d0dfd29be5c6981f163d29b62538caf1c81299615c86b724bd13861ab85cf09c2304a52dd6f9177d296615d8ef294ab1c3460d48038e1a42123f8c6b91f622ebc273849521e2010a3e5c5b50a9919b6173866d05d51d963f687f5048209a4613452588e21c942e584cd099214943b246ab8fe21d2a341c9cf0f0618acb9b466d901e200a334c46b0dc116ee3b886c485f343ac2e080ab0aba169213cc5670bbe16ec0eb82790d4218c468b946884f34d5c21e885f2ce24eca0ebc5bb0ace1aac2ef80230f9648742d586690cda532c02280b1067e0adc6b681d70e6e0774b8186bb05f21c220ebc1d7293609e410a81ad0d051f2e21e97391579177e2dd87cb14aa159c9b994f30d42177a52ad5fd0e962af23e5ca590f96) (q (ReplayFast.packedGroup 6 0x12665bd8e5d17a510be007842f01161264438854f801e58c45ea8539af1220b45e48c6f2d091266217886f0907003c04583c30d6633a483981b501264322217c6b3001e1c4421794410c5a18945fe81af191621c222ac1af086331bc0ba442f885e003c3888b7b08620154ad34431801e2f4c5ea860310e23b8c416963108a212645e4442f801e1fc220bc7270051000e001827b801e024e63795a68007003c0018b03012607640ba81af28822f5416a8bd3127a09ec36d42d5801e1d2cbc441d98d6a1e2a049c08b15ca0cb45e94003861e003c0018093036606c4b18808b10e22f4c1e18417005e0b545114093aa020bac017817480070c3c007842f17a6022c55b86a90b06000c04986b305021e2c0ec8876885f04e40078815085e06cc01d96310a1a142443883c3305910be187800f085e0b8c407817518de5782217c02f0d6e05d220bc30f05ca0bac15b81b1163e0c84572427b801e09ec2358b7a87871c2c01443b1a0e644921d7c11118b502260448a3286bb450c9074339856e55fa0f5c195171a407c1d982b91af20ba4187834d067201a45728b1f14de026c0f542fb8756186c42442f799a6450a14ed135046e17e2142cc5910310a0e3878028845b120c84f845a821b15c409d84e70219070eb8196e9060d070631281110cce36aa0acc7c30ea608b4a9340c38e965662059cb950c1e2dca056cb5b1ad9022e056808b0e4a1e2c35a8fcd011632143c5408b815a2b945db808b160602cc3f885cb01862d440ac872b17aa070454380210f16575c3958a8716062d445ea83a30b960c940d281c308a23d6436341c3857610c4266912b0aa61b0407894b883830e8c5db8bc115ca069458f8cbd2f86248c228890918ca307c813801508ee13220acc0c316a202b43f885cb176e02cc5e08ae501162c0c5e7878b052e46043739379163e15ac52440c397aa022c435878b179e02cc4178b9d10621b9c988955e81671e2c05687190166122486140b3815a1c643c586b90186367c0ac881301660bec7f841598ad6030e3c586b9015a1c640ac80c3091e23649e540c396f6030c0ac8bcf01162c0c5728b51064a2edc0d280ad09362eac5508a3f14be2e3414180bb11d22c7caeb874b173a194c5609339038625fc4838921220a15dc912874d0382483a0e1cb5126722b9414b8325034a28fc52f89491352374c34b91190a8a14fc0e1839f082e1f340e28d3b2449070e5728b51052e0c945508a3f14be43b485181c307aa24144568d9685072f3c5a88b0317562b14141874b0dce0e4c217894921390a0e5d58653158258ca061c86b015a2f5441886e70b3a172c3c586b9015a1c640ac88dd016712249e5408b815a02cc061808b06a22f546cf83b08187279414280c317a9022e05680b313ca0a0c19f8d9f01161e2a141c0b30f16056405689e505061c6411386b90d561152113c2b7205102ce056815915ca2f040598b51044e0adc15c8b1f14060724497890918ca1bbc733851d053a11542eb82f6853b11dc15b8b1f0632204424d85950b7e61842d5848102be2584058889f01760d5c00d98731c822f3a113c0b316a22f04056815915ca089c58f8319053a0d741d78fd517a90ebe14e8b450f150d762df82f786ae2d8214ec0ad053a4ecc1ab884f02d2021451d9200853b2e340598b5115ca089c58f8319178207245db80ad02b22eac51f8a5f00422b140b9809b0506213c2e5856917aa115414e8bcf06ba14e42ab855326be0ebc1e582f7126234e44d6829f0efe1a721d7c3870712305c115973286bb1cac672884e853b026c18c81c9052e1db492d8b312d52277c4a281a30f4a18e2141cac5171a2c7c2a78b50844f02cc0568159067e2f5460783b081ff15bcbfc40b3816602b45db80ff0b7e21ac3c5835110522f049d98795044e3ecc4e0422795f61baa059cbd517822b940e48b1f01664e9207fc0ff17aa407cb8d83b081ff02b40ac8ae517822b141138b1f063e072414185cb171a0d44414878b17aa4e9414e863d01fe0ebc7fb8a272d090a760e4809b063e4062141cb8d0136213c3299018844f4ecc059c35d109d02b65728b67015a089c562829d160613e45e083c30506258c64a9593037a02ca141c29d16062b945b38159015a089c1418ac509f22f045d58b8d1dae45fa27cc7f1094b1e2c35c93ad0ad23864acc4283853a2c0c1138ac502b22eac5b380ad171a2b945a8817317aa0a0c2528bc10c120f0c5ce884f0ad25df2252c2730d661c345e7878b0bc213e42b1428382b22f545a8829d1606089c5628b6717562b945db87f1094a030c5e794210eda455c14144a582b202b414e8b030fe22b945ea8227158a2d445d5817316ce2e345e0860907862e741aec5690c69022e35c808a853b1fc43c5829d0d6a2b941138ac506560afc5b38017015a2e340ac8bab06ba1d6c252896312da32dc486877717824b8c1e195d713322e723bbc70d16be1b740de93de894b089c562815917562d9c0568b8d15ca12945e785471dae1ddc86544a595ca2d9c1138ac5002e02b42528b8c86bb0a745728b67044e2b1400b8159015a2e341ae896b0ef21296269955508a212923bccbab179e151c9d68ed7219631bc3bbcaaf17810d7614e86b5057e2d9c0ac8bab13d20d745e793ad1c1631bc3cc975f02e90d7614e846b2aa90a765728227158a) (ReplayFast.packedGroup 6 0x24b404d831505e908760ba87690f1608742358802843b31bc9d6419382ea1da4435878b0d72022c1ad871b179e172c5b385cf00462b142b98d950b6a369c10f821d163e06540de809b0ad6078c581831505ea24ac4988d41135a0b2c0c98069004e49942358a6883c713e40bac1e310d6078c20987690ae636542e58b67178211f42e78023158a2eac04581e7147e2a845e7878b0a8e2f544688b1f02ea2c0c7a28bb70eda4eb40138fbf0c7a5d3c76d8989131a186430d8d3d1dd21d94695423b8e4e1d0a0f1c7690b9e2b1404581e3160605d4221887683c721dc3b48bab0ae636542e58b670b9e2b145a8817317822f543048b9d03c60adc670954e83c7022c39687690b96173c01183550b0e2eac2b98d9516ce2b145a88173178218245ce8569004e16d458f878b1e9e2ce4a3786830d0a34ba0bacbc1158a2c7c2b985b50b960e646ca8b6703c626944a2891d119e258c11d817516a232f45ea423b88fa2c7c562831517560afc04581e7147e297c550823b16a205cc14f8c451bba35cc1628383084a0f541eb803f17ea2464614829b0a820dac782423b88fa2eac15f886b179e1e2c2a384a308a2064c013856923b649920c9cbab173a1ec491f4175963e064c2b985cb1b2a05d45b34193963e2b1418a884f154d05d62ca8bc1158a0c5424d847d0bb6078c48e8963059621ac0348bab179e151c25184a708a20314541802724c9030e4378bce8183205c4f88cd3220a0d747714093801e009c438800f178258c43128bd5001e2dec0138bd30c06205c4f889f72aa2381c632805d88a2143a013c003001e022c02e878b012603045e78bb717fa2f045ea876d004e3cdc36184511386143ca204027801e000c5db805d179e022c04980c117fa2f9458185cf17aa1db43128bab288208ec3c580270c06178c32489a913c628249828b510552030c5c68f8f16ce382c3cc955a81872d445e08bab179e022c0f3860314be030c5b385470325030e398801f07e2012c55c40c1801e01745e78003176e024c5ea876d0c4a2eaca20823b0116009c58f81e70c06297c2f18649158a03045e0887708260d6c0618b8d02ea2d9c0cdc5cb1fa1064e34a87ed0fea192c3d2865d29f105d62a38eab08fa1e943d18edb0c9622b448a82991c12278c4c58de08187003c0458603004e017404994410c4a030443b835b179e2f045d5878b0b6a45f45b38cd90ec2151c31e843d0d2a26a44e1850e8183003c02e80930c4a21dc007808b0f16024c38d8bd528820d6c1548d9f0046087c12e80c080bb0174049c00f01850176007862d0ad2022c02e85cb01260d7c1aa80888127003c04585cb0e5a20a202ec00f004e189404580030d122e345d5944117aa2c7c4358b5100ba0d7c5628f4f1672569c3c2968480bb003c045886b16a20aac5ea872d0dfe2b140118f4f043e2ce412e96852b4d009e007808b069201743968027109e51045439467158a008c221858716050176007805d0576566202ec00f0116017438d884f00cb40743c5405d8f160194007808b0006213c3a583710d72481c0ed826f0d521c1423a8495024e57cc02e85da80cb003c3c5862b0c4a21dc6c595988007003c0328bd50126000c045884d0f161ad463786db0b020b52001c00f17a62f5403280030a9e21c440d89f119a6407caa886b51aca4eec02283fd0c9a18f42f585ed0cb23ccc5c6954d18e23bb2049c00f17aa01940ba870d0e1621c4b188629105a09ecbc48bc90576319c1178fbb25da17cc02283fd071d0196007809302ea01945ea4175801e00a420b808a80cb003c03286b52a9d0196032809302ea064c427878b08aa51020c9c00f086221c20bac00f011621c429c963081835a14bc44065801e024c001806517a6030458187e12c6205d2060c00f012601940608bd280cb003c0458065109d030600780c119d22dea060c00f018221bc5d58413163e024c5e080030d7e180c51f8a5f0bc619242b988311036439459c89f113ee27bc4fc8cd305ee32dc4d6827b12ee35949dd8045027e193431e85ed1e661a5434b86650eae2e34aa6924b017608842298db320f241d45fc819b0325030600782bf0fc6024c00186030bc619245a883a301822dec4278bd3059a2eacb18878d0ac503060078b1f0c5a0194645808b032a4c3c5e94093801e000c2f18649018210bc5e98093175621e43f18483059a0e545bd42cd96062f545a88a5f103627c46a098490d3d024e0078b1f018210bc2f1864914be28fc30186bf00062d445e9963104762f543128b7b01262c0c24c8ae5059a2d9c14183a304f6158e67584511bc50b361d1881d13e22bdc9878cd31a8201ec0cb889705991266007862516f603042178bd32c62000c3018711035e09ec371845119d510be359800f011610bc218d631035e10c43c5442f801e022c359872718921da4032d4410c5a0192060c6b3001e10bc241808b0e4e03043f84483801e2f4c04986b300062f54438870b0fc205d6a20881b13e2334c13d86db08a25532049c6b3001e58c40d9809302e910be2b1886f001e158c4358b03085e2b1400186030932158c38586b3288218b464581af0905158e007842f158a2c0c2b18583288221c4559808b0e4e0d6c011873a8b07003c581842f158a158c00780c310e1158e0018603001e18942b1886d17a5158e0078e5d16f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x302a1cac00f1e410e0e1588321105e2c721b8c82b006d0dae4178b0f001e4d521aec5550c4e1ac2188c811010a28ca158c00715c60ac4003882f15a90be6767836d001e2b5456e86b70f0e1374c1c42af855e297216cc56f18010b561ab8e590e1a175413986b3126a096466b8a8103620ae4075843f0a16508c156887705b21e4a166ca8912150abe157882b14bd0abe007882f14a50aa6207835504750a7e2cc8b7c853b1b9c804883d1735089641786e917250166117810b00b106361868307068e4a020baccfb0cee471c8aa4129831a1c6c35c87cf0e0204a40ba8811053d0636154871b0f9e0d7c42e87ab0252218435c8a17053a2ff4007885f06b21c0423b8a13044a27140c88445013e1d6c1568195055e20bc0c642af8f562e2c5a7841916ca13ac5498598855b10f436f4225801e0d6435c87cf0e0211dc15594530d721f3c3808477001e08945b68b6b16a618fc76d42258d721f3c3808477001e089431e8dd12a0508962cc8e49131608944d48e65105e2d5a155c359171610645bc857d1c910aa642f871b0f9e218435c8a170e0211dc38181bd053a003c1548ab5105e2b0a154c2ab105e0aa45a0831b161d0aae5c58b4f08322c7404d831b20310aa641791d316fa1cf4587901716310a9e5d48b9b169e2c7456188f917150a7e35c87cf0e02341c409429d8f9e2f7214dc61d20dd0a0e137800522f20072006c26f000a0034615426f84de0f74324427d862234da13dc56f091e0be2137c82f153906b62b581ac843b1ca447141ad810a22bc0d69492840f159c2e790b11d22055452241eb857250140f0804b04fa2b1a06bc33f01ae35b20f1c4630b11070642f81af9056009a0c9c6b9092a1c242d285370b5505d6223881281db0a9c9e840cb832a544a060c2b726d5024e35c923080ab4a7c34b4037a03e55449d9803701164eccaa88c6f203e00dc0608929276a01541da8a7306f2338202ad3b5004e2f4c9d9955118de2edc80f8037018224a43ad8f9500aa2dec52f8aa101260aec15c8b032bce57444f88e151a7a334c6a086c32b4a0b2442298188127024cba384bf04620fac1c3409389ce556cbbb83eb296601142fc87d1012503069d98629021e4ed4693408b8d7a139cb9b96492c6100de02a8b7b23024eccaa8901f0826009c5e98bab10e2140c0458037102e3b8c4fb845118ca009c43893b30182081cb9b8bc10c76485448940c189be5e0a01bc4132aa24ecc8c0805516f62eac01388710a06022c5e98ee308a200dc35a83c30db500de02a850316f6009c5e98bab102e27c4669857900d2554480f93b3006e362c58f83b710e21f8c52f8aa1176e030458182b92c1a273a060c81713e234f43bd86c510864c3a045c02717a628fc52f8aa10eb631bc4948bb70232385c77183db08b2091c92c819f018101569d99551203e009c2b497d900aa47e44384055804e2f4c40b901f276607042b495510c4a5af402283eb0462098c346808b15ca01545b3802717a65f646378bb70eb615cc2098a3f14be2a844f889f713f234f46888d411dd234e436286c31c02065422880c3160603b456280cb179e39cc494810f19a903b631285690b921622065c82f065e2144974899718521d94424853d09420b145fa80cb0282033a061c34d1af1022e0138bd32766554480f97d918de2edc3ad856913e62c0cb8d83b305722b1419b881f1c2e27c44f789f9032a34f460a8d3905d21b0c0f5808708a224a443886252f45015680f955127665f643ad802717a60154572808b176e27cc581971b158a0cdc40c89f11a7a1b0c2288ecb2ea224a4438408b8d6a31bc1418d6280ab4eccaa88055176e1ca435a8c6f1ac501569d99551203e009c5e9808b10e21cbc15782ad00aa362c5e080c307da0faca8580450aa6205c40589f10eb610a4ba18d3d1f861b12061c569004e1a0caf389f708c6220427389ed18ca121428794410539022e9d985692aa2407c0138bd30c4a070404596bd008a030c40c89f11a7a1b0c2288eca8187009c5e9830f1c5e2c7cae883232f022b12045c76d0185009e01381750ba203b40458bd506e24e92076c08b02ea2f540c98bcf0f1603b45db876d004e21b45a881af28ce2c7c18882bf0ba24ecc8d3973900d2114451b869e835f022c0ba80270ba234c4581417582ea1da2077c6db0dba11cc0d780ef007505d60ba8abd004d064e434802682eb05d45db80270c4a10220bac0272e7215a431285c70f1610fcb5e9707226a5b9c0228b8d0ca2102a013c08b02ea064c0138ae724f1009e0f1878b0116009c5db872701f6235a013d3b303262f3c5ea876d178208745c681e302ea2eac01385690b12114436189bb12d63b9c2318b66843b078c0c9878b179e05d45d5808b17fe159c393873117aa2edc5b3876d2766009c2c4876b1cf21e648cc41e383c605d404584911051078e045871b1285064e3b495a7276605d40138193158a090c49497368327009c0ba85690b1a022c0ba80bb004e1b5c8ed41759756022c3b485730b9e172c6ca8ac516ce05d438d819316a2078c581821d08862f5458f83f3004e1e2c7df8a7709a618f40de8ca0843b21dc0c9c1750ed2064c2528b028327064c145817501160d6c38d8bd50ed221ac5e785cb16ce173c0118ac50ae636545d582bf043a2edc047876d1c1206f40ed89e3163e) (ReplayFast.packedGroup 6 0x1246088838923e2137c086803a85871e94161448fa0ce2b84c108b1a890b394c13a86e8890755545e34475984224aa239cabb0ed10dce1b98b9288db0e8454f445583660362229c45719261b0c12483c2888705d406c4433ab9600d2218d2fb0d8d09be1379074885f09bc3b242af84de0abc4a64417855e09bc4a8441184de0abc548440f855e09bc525440b855e162a204c26f055e1592015c26f00550fce137850487e309bc157910c87d709bc1578e8e847f0abc11f43e384de373a1eec26f055e1ffa1e1c26f294d0dbe137836e877b0abc137851a876b0abc13793e886ff09bc157837e80bf0abc137805e82130abc137810887630abc33a43af84de0abc6eb439984de4a820f4c26f03d10e561378c2687070abc13793f286e30abcb72436b84de0abcad2435d855e09bc8b9431184de496217cc2af04de4e0a005c26f055e002a15ac2af04de1dea150c26f055e274a13fc2af04de29c213dc26f055e478213ac26f14c5097613791c484ab09bc4cb4253855e211a127c2af04de2fda11ec2af20b108ae1578882836f0abc44241b3855e21f20c0c2af04de2fd20bdc2af04de22c20bac26f055e22b20b4c2af04de222a0a8c2af04de229a01fc2af04de00fa08bc26f111103d613788a881d309bc45240e584de30a206cc26f1141034e157826f1fc903461378c6a812709bc5fc401180225cda040d50b208900d65718b1d177e5d947a340118c4a0042018c031091e003c54a867f0fb6157443280812ada20e47e0875309ba1e5c01a81151a060a72040c00f0d7220e2018c0310102123ca8183ad29fa1c74a75408192f600c601882b4809b1c7435c804c806315bc01887150d76020411388128103123c2b785af02a21be40188d2328ea024c2308a6109b620e2018c029091e15bc2d791c70df23014ac58031091e011c35c8d4d0e121c740ef40318052123c02380490fbe05d49d940298102219c01880810b8200a43d993b280530d3c0188081030a170440a80d10cc200a41ae986128ea094c2d382e501a61324ad6843f2dcd0346545808181ca02041d9829c810300c4243834f01b20bac0688081006217042d580d308c2131427d855a81b303440408039006217041b582b1000e06dc13d846f090e1adc22784dd103227bc60a85ab1c320244b1482f511b6072417c40d18ade00c2040c0310ade039401885c101a20364129808101d205ec343827520b903a612980310b8216ac04082530062039406880d90b82001c1a780ab0d0e4174293853501a6130c1758117069e0bac072803106d60ac4003803504aa508c127895b0876202c0b4838d2c150206129803101ca034406c85c105620d3cc30822b0b5a02ac17282e32a0e02040698195049e09740d9825512b6132421d838d08a210fc40c8411271627c4af08d3d0d8e554a06cc0e901ea219424385c10b56036450040f5952a0fdc33e85c1000e0d3c21d88650542158401d808101ea0bac2d184c3022f11940db40e981d20ad2068c03106d60ac4003834f102a045c0c0803b047a0344432827e81a3060401d8a9507ee215440c89ef182a121c150834f0b8203442d5824f01223fa4144427f8b826184115848f09561cd4ba29486847b03949d940d185d603442d541178062121c07280310ab217041b582b1000e0d3c40c89ef182a045cc3085ad01220b8ca8382551e1e10ea08bc633069e20549d98a950cfe0fdc21d823d10aa0a84a3d803b010204f4a5587351882045a11ec809087503961a780e5047a51d401885c104a60c441b88045073209fa1b8c5c10ab219ccc3083b12a0d0c4605586770b59094e2438030847b039440a800f10e200e4018856d0b820d3c40a82530aae09fc1d98399090e3ccc261850909f9039640a8031072a121c12980e50ada170411e8557099609d606c85aa847b06042b685c10ab218ec2d580d922f64134264422b8b8261842d680d105c903962b6848701ca3ccc11e40e585720ecc1a783eb1fa608ac11887b705ca155c0728e472a1108f62b685c10b4906262438a0082d3170440788110572618424388190b5627bc04880ab182a0bd434381bd0bba5c9c11e968680630ac40188169000e0d3c4338865103627e44d6800f06b20c440c4860d07660ae41f7838704ea10ec0b28697186909d613a8a6a8313003c20c9453001e0d641b88db100d21b9c1d9818886e32dac31f8b6c86230db414e4169801e0d3c2e680852e360c44173838328ea11b42c78593101a00bc27f9839107100c69d980310b9a05a41de838280634ecc1b8836b0562001c1a780bb076a10cc7c682af04de126c209881b13f226b44f78cb7182a28444f88cd31a7a0afc1e196991a1220ac61896c92ac22b8c01886130c2e1b341f180a107ba01f42bd83af115a211c4a9897511421a6c22e81a30b76152a1d7c2b9075e14447b9804502ca0e621eec2af04de22fc46188ad11ca441a1e1d6c91b620ae465843b5806e2f521b8d3b32b3206141b885d3076a001c158978106ba51d41e180450aa21ac4301834f03220f740348db11ef50f7615c82eb01ea5704a91838c878751d4acc82b9075d0ed61b8834f030a174c1ae9475073256621b8c6630cce01141b8810717aa20dc59b83b307d608c47e9439987d63f4c13a843a86d70dac58e4383862255ba158c2b106420e0c5878321001e)) (q (ReplayFast.packedGroup 6 0x1b9c1ff898b03f508ee3b68173145e192c11d89a913c6282434e82c324e248241d3823c8477191c325876d017628bc79b897f1316270c362944b0af20654034806d00ee589c0f48b0f163206741258274846706bc10dc1290f1507e60fc82078fb22e5a0fcc08d1722115c70389a7157a2e3c9d98f05155507ae0d78b9a83b32e6c03c857912fe28240b38191905613f20b3c08d17222e5c3b6882b260a2ab20a3c6b50ace1c3470c809908d62ee409c81470f95023604680ed83f22d02046c8152742009c42f885d01da2bcc0468b570e4a60f40c8802102ce3d5c238838482cf4e84013885d032203b4579808d16ae60f4010872510be07ac412816708a207641034167945e4e840138b9b10be2e3c42e8b9701da2bcc0468b57307a2ad40c88ad506b22dac0f5833f161e15dc198829702e626146698895134e42748f181671cee1a741d2823c840f21fc36d84cd040e36943c942078db613342648787229d07ae9d0802710be2e3c0768af3011a2d5c5b583590e4a07643c581eb19a6131c2bb829d00d2114415c86db05ca0eec90141eb8f1602345ab87251cda2df49d0802710be2e3c0768af3307a2ad41ac819115aa0cc442e8b97052e05cc5cd8a2f128e269c84e91e328b61a74735985307220e5c1d283cb047a18f43738e772a0607ac587419181da2bcc0468b570e4a4e84013885d082634c40d8821b097a076436f408d81da2bcc24d808d0a9e008c0c8820706aa08ec7a24207a742009c42e8b9703222e4c42f8b8f01da2bcc046854f156a2b540318603040e208404c420781da2bcc046854f156a2b5400b93a1004e21745cb81911726217c5c78b9b03aa2c3c75181c916fa50ac53286e683ab035c0ca856b059a28a20c8d3a1004e217c5c780ed15e602342a78ab50936008c42e8b970a8e104c359870d04b22b5400b83310fba29b446a88571366124c0488d1d0e79023624d80ed15e64e84013885d172e217c5c7841306b203ac56a808d156a018c2d08b92811b4e84013885d172e104c0768af3093603ac56a82971736217c1ac8b8f105a2e5435a802516d6151c1ab81910e1a20845c9808d03aa10fc3708113032a4a04103875304662c3c0e483190a5e09da119c85f02a6420c0c1823284ef072418c80f6840f21745cb829710be2e3c3cc8857253250144f18b0f120e12d20eac4132742009c42e80ed15e6126c0758b9715aa2e6c42f8b8f105a2e540c8870d011a2e4c35a968b0ea21e6442b87d5008a004c0718b0e83234e84013885d172e03b45798b9b10be0d645c7882d172a1ad45b58fad16fa038436d8451087e15dc04f8981172625a477340e186ae1ad407087890f0e08043e78ef503220752075c72706aa06c455b821b004603ac16a950105d65e5c36f825f08d203843c940eda742009c42e8b9710be2e3c5cd84130f160a7435a820716d60d6415e80ed0e4e60ac0948f8516ae2e4c1b38b7d1dba1b6c47b82d108823c52076cad504ee4e840138b9b10be2e3c1038b6b0f161ad414e82bf079a3c545168b0f01da023447b4277864a4e84013885d172e0a5c5cd841310be2e3c1038b6b057a0d641d187251042208c5ab854704ee0594a8f806921d909de8bb869c840f4e84013878b057e03ec5b782771042081a07dc6b50e4e04a407d880684ef2ad43c586b5057e4e84013885d172e217c5c78b9b15aa00847bc85251292252c5ab890712ce3ba42a389ea840f1e2c9d08027053a2e6c1d182bf10ba2e5c42f8b8f0826383c56a8297064a2dbc386872510462e4c13b8b57004a2c3c07181c90f32263c1e5820710b605542b58a44840f547c07c806901223f749d141538066170c4268025040e054a2b2c7690e4a172c2244563932a47ba13bc6b513f9086e0d8872706aa086c10f827704b2095c706955686fb4ca46d9430195aa0f2c9d9829d10722e6c1f7840308020ffc35a8b41008a2c3c3ea885907322e6442f87270252474c180875323d60df4579940f11ee08221cccb410fc601145878815063a21ec40c8b0f063a4ecc41c87d50a222e6c56a89f113de334c60a82f305e202440de94ef17260e6467f830304122d5c44b856308ee520a2b1c9ef182a0bc45c981cd13f6225496c82f313ee31945178225023e039406c840f013a06ca08fc9fb112a4b343f3811e87332c3c18e8a2f07322df2142d00910721eac2b182090ad620bc9d985651d4e35441c4838b15e62c3c4078231062e011414289712939158e2b185658722221a2b1c82f107240249d98ea707162bcc1188fb5008a30bc337949c8ac30ae492a455b8096011c11b455982f623f40e845578ad616d435b846b1e321532224c47109921124998937a8aab17c431145539ebe4d5c03497b50c45154615c940e8a9f173c16745418ad6452a29cc46b134514de33e985e8a4f14a442d451b8ace4582282c0390e89140e1ff8a1d1aa10b3e2b582ce89271ab42b385b5092513f642e802689f706eca33802289f302141a981b10cd9137e434885d05a5136e35990a489a71c8c19d8742898b2d945c59765146228e489c44c39b021f1c8fd804489572e2c2d88ba8843b0cec35b821c894b012c1a094ad1af512862b58584834306841d4930e820f041c2b4864d09ce1af489a9441045e592412f922c87db003cad383ed022215a427391352782510424cc22f19a9) (ReplayFast.packedGroup 6 0x3cfc228875b100507565e680eb15c62d9442f8ba9001e2b0c4308b4f05fa018c38680e106b22332031c33110be2ea45b28bcd09d6003c0468bbf00c610e430183591716154c9ab88d508a25b3a098c861169d038638686b301d603845b140fb892a1bea070c70d01d600945718b6510be2ea4007886104e62d3c5e680e10a9e2b0c0ea849307bd03861398bcd0e1a21845a780eb15c62d9442f8ba9001e02341ac88cd15863eb45c58b2f0f321e2c0708bf1100503ae430827d01f62c0413980ea81f71c9c13b8f85158621845a7827d11222c7418d86b3001e023407d8b7910be2ea41ac94dd00f2334c4df90ed134e06541c98bcb055a2cdc4cd813084fb1c9c13b8f85158603ec5bc885f001e0d644308ba9011a0aa458094dd19a6269c42e8bca84ef003c07d8b6510be2ea41ac8419043659944c589a91cca2bba07dc0fb0f15013e19381e70936217c5d4800f011a0d645bc921900f2537420c86410c8a013c4c2917d003a22541a48899163a39dc0ba42598d6e08ee2b78e1884731ad438687cf2a0608e48468ef5088a26bc3ac937f256a077a096c12d12b508ce375938125f501ee039807b08a9081eb7e884e83f30d3c32741eb81ca0d720e0c6b72a3506be07a891881db023440b8b98811b2e6c9d9886127661e2c0d7885f172e2e3c0768ad5011a2d0414b829d03822ad40f58f7913424624579839107960ae41c483872b822d2417441eb853a06bc5cb808d17221db49d9885f01da2b544a489471e6e25fc8ef8d110d8a2bcc0ca82b903d62dac1ac88492daa15e20f5c1af172e03b456a808d17221db44a491df15e60a7453f878a838307e44a480ed15aa2d040d78b97011a2e443b693b310be07e44f18f3f171e0a5c7048b5703d61a4c42281c10f16109418c8325161e4c9c57941f983820a740d78b97011a2e443b680ed15aa3cdc8ef86c515e6065415c835717c107060d78b9701da2b545a08297011a2e449d9885f171e2dac1ac81f903822d5a0fcc76d1c12115c70389e083834ecc42f835903d625fc0e041eb853a2d040d78b97011a2e443b693b310be2e3c0768ad5145e2824982884915e60e4415c835713ca0b8c5c995c106e20bfc58741c1a766217c1ac829d035e2e5c0468b910eda03b456a8f3723be1b14579819505720d5c17380691435059e4188b9a81db03b40b381f906b103b60e080ed03d506464158b9a81db03b455a8f430e5a2e5c0468b9117fa2e4c1af823b02ce180c5cd876d032237647058b7d13c626dc9ab419181da2ad47a1872d172e02345c88b9b0eda059c30d861910c22d041af823b0a8e2ff45c9860303ce28bc3cc878b0f4a1e8c0c8820f16fa11f4103864b02ea0e0c44c8e090032361a107c76b26ad081e2a3847d0d3633e4253816b003222740bd4191811a2e443b68a2f135226ac79b898b1dd21b0c704845107064d5c9fa8b7c81db03b45798191056e01920c8c0bb02ce180c0c88b7d03b317ec9ab4191811a2e440768af306aa08ec0c88b93161e07040b38a2f1736186430d82d710c221745a08b9702e612cc2a3876d1352278c6b98e091fce0e0a0c8cb9b040e4eca076c08d01760afc1078b9309f606445be81c101da2c3c76a81d8841f07040c88b7d02ce02345c887d9172e083c013886117362d0430c861b0eda08cc1a4823b10623764373879921060ffc42d81bd0c7a3af2119c3a3064e05cc5be80bb145e2c3c39e827d07aa0f5c119894913c6109414a8383047a1e8c8d442339e6e234c4c59205019a37bc006420f8382260c5ab823b28ce0d6c5878ed5168106460b3860326ae3d7c5cd845100d206440468b910eda20ac3618027137a21844938b41064e4e8a0ecc21b004d070655e8b8e82cf059c0d7c85d03d5059e5cd816703822e3a0b3c1d916d606bc579820f17261c6c0b38a0d135a2e5c346823316820d6c430823b1a1e2dda119c68d0466083e5cb808d17221db40d78af303b22dac40a8a2f1056009c42f8861171e2d041d193051412282c5078d111e6e24844e18ee9112a481469586c30586067c228820f16ae3d5c11d8ec528ce0c3c55a8b0f237e3fb411583d706120602107cb97011a2e44415802710be2e3c3b68a2f1ede382c1078b950f322df49ab81d70a0a572427f8c4c847720545ab8f571fa1083e3b683af1c0228c40b5817103f7039420741d78ace16d49ab900b0c6d06be0ec8b6b011a2e441aa936716ae06bc603856703ae343c5cd8b97171e20ac0138861168207ec7828ab509c253cc04291cb041e142431b813b05d507ee4d489a71e6e34446959271201206541c8931a835f1f640fc8b7d173607ec5a08861035d07ee5cb81fb04672e4c2098877040f04a481a41fb83b22dac9b38b57171e151c1aa808d172228bc23e8983004e21845cd8b410eda3b6c4168eab0c962e543cc840f03f620a41038ab509c20214107888d05d654042b582b9160a58f2103c76d02e6224c1d782951a7a34447009271074e03920fdc08d172207645b5936716ae260c0138b9b0eda21845a08355145e173c4108ab5004605cc44983af051634f4551821e832306445cb41d9840e2e6c0fc8b8f03b22ad40468b910eda4e34c3e8b5683f3217c0f541d997360764579808d172207e45ab8d310ba216fc5c78b7d035e218442e8b41172e08cc5c9823b107e39ac4188b0f1352))) (q (q (ReplayFast.packedGroup 6 0x217c007808d10c22d3c02087710ede040c20c8b8b02522b0c09885cb28ce3bfc6b6802113a211dc7e28a01293a0f2c1ff8a6682632e2c20c8ba9147a0d645bc8eff08fe39ac4d4897f1316270c26392d700ee01b40f441298bae1082081c039176a005442f800f1cda0c3c1a58349067e2b0c580965b02060d645bc893917ad040e736946b0b7e217c29b84871f8901064308b4f179a005402085bf0205010601c8861002a3bf46b680408207038c5df8b8b10be003c20c8015175202342e585d71dfe0d645bc8ac308fe39ac4d489ab12fe262c77484c725ae01dc1d840e3802a00e403a878a813b217c5d4800f011a23e40984039802a1c94395809d201e1c645df8731179a00e44308e20813b00543988ae30e322efc01c8b1d03921cac5e68725176a217c5d4800f011a28f44308b4f0632054c20c8b8b01c6003c04681531716217c20c8823002a1cc45718039163a21845a783190e562f3414b8719177e07243928bb5175228f407f8129057207543d187a503ae25244a28907131648944b981950332226444d82e7045605d4034809d020622aa0ebc0150e322efc3958bcd10be2ea43928bb50e622b8c01c8b1d10c22d3c007815308322e2c07f81d50f4a1e8c09482b90176208c18c82970392126c6e9817511323fcc00d8069010a39045bc896f1209075618c82971cce271c4e489c31176243444a89e312e64f0c6e987f311320f5429f817482a700543988ae30e562f3443080390e322efc3928bb510be2ea407f8137968a04a658e8b4f0632072437396fb268903fe5718b1d169e0c645e68297177e07245da8ba9147a2c04b2d84b7244a30743d189051206242469e8d41192a30544a58e7d03da0b2c17a8dd30ede0e8403081e881ef2b8c5a78297163a2efc5da86af096e2cdc5a2965a81d72e2c20c8ae3163a2d3c18c81c9175228f4071cac305fa0a9c93a875d0c1613c44c689910a7e24244998291082100e6430878b002a1c6401c800f10461cc414e885f030603aa04cd7f901c60264075c1e12105038ebfc880d2b820784a0288570eb21d4c28082b28133203415b8e0d05ce04dcadb83c526ba0944225875680731e2c07f80150e562f3438c8bbf0e621c9424d885f175200e43d187a500c62cdc15d8b3480c72d3c5718b01064a2ed4b2d829706da0e4c5038a67124635041e88909128e05d40fb909d232500e65a780150e622b8c58083250e4a2ed4b2d882310421cac5e682970e322efc42f8ba9147a01043b880390dce299c1c98a0707a20f3c4918d411dd2251c3f9842502e208f201cc29714b2420c01081bd244a241448189071a7a32544f186c70dda3e7c3f9401590ba00540ea8bb500722f345b2885f17522b0c275800f011a20e414e8861169e0bf407180630f3202644ff869b041226a4107892d0a0a57240758a9510b208c498e875509fe18da075c7991fbe4ad464683cb163a024418d82f28133018c3cc800f10be2d942758015158600e40ea886105fa038c5a7829d011a18f42f28fdf256a2f2c1e58b1d13520c6c4bf892d11be0bcc85c820880c7003c42f8b6509d62ea400a8ac300722f340ea8bb510c20bf407186e5169e018c571808d01d618f42f28bcb013226a410489c3194a51a2075c00f053a02344ff869b041226a42da856713861ba423b9469095e16ac33f88fb0161038e5d4841906fa2e2a01cc00f107221840718603177e00e400a81d5176a2f3442f800f02521f3c648876b26ae1062071cbbf0f1600545618b6510be038c4d588611795038e0948ae3002e2f3442f84eb121225a42538477075a06f443088a3169d03865718b012cb60cac0f94039979a2d9400a81d5176a217c56184eb001e0d645bc88df0afa260462b89691b8a432c5e3812915c500560988bcd16ca217c5d4800f147a03845df801506b22de401c80e3176a237c6d6865519a61dbc4d382ae81c700e43cc878b01c22efc5b2885f17522f34007808d002a2de43028b8b0b860d6420984eb01d6054c35a83c115c6009458e87530ea20a5c18c81c9087e1b840ca899503e22eec07b403981c22efc5b2885f17522f34007808d002a2de43028b8b06b213ac01c809996ca2ed446f857d1b5a19544c0876f1dd24a64258403996ca104c42f80391751005600a878a807303ac0a98ae301c62c7200ac01501321af401c876b0aaa2ec201cc85f001e075c9ab803909fe57243a8968b0faa2a5402280ab1919026600a85cf01c2217c007854f0d6a0f0423580990a0a30fa00ac5cf16ca2f340708bbf10be2ea420984eb001e023420c8b8b2eca0df4971817102d626244c6898b1a7a3ba44b48c6513523b9c253923f2156114400a860309c21624580880d03f603ac04186e115c62654789929883f72efc51e8bb5148648140fd40e190be2ea45e6841316ca13ac007821b17fa03842e78ae3004a2ed42708b012cb617d45e387cf0ed608e479f875b013e289442f800f09fe14cc31b4239979a2ea42fa8bc70d720c944f18907131648940de870908ee35ac20c8e56843708e410d8ae284732d9442f8ba916f2003c1ac8bcd09d602340f38277247e1a545c5863d17d608e45da88df0afa260462b89691b8a128c5e38477075a53aca81423996ca217c2758ba9179a003c1ac8b7904ee1a5431e81e704721e2a13bc9a9135625fc774857711be) (ReplayFast.packedGroup 6 0x173c05d892b12ca269c4f0911d00821e3c9d9404197522e2cab0913d1cca1a6c30182350b12094c2288ba6806b2c744608b0115c60c4c0198713179a00445da965b002a2f542e780bb147a2d3c053953f052e125c1cf83a1006a2414495894713c228549128423037a071411a819317164934204837e806b004473f8bb480672c7437f8357160200442e7830f002a29d40538ae3176a2f5441a8b9b0ad200cc5df847518a100ce37f83570b9e00545ea8a75061e00cc5e69181166e20d45cd82430f1629dc49492ed03bd00ce0088015014e1f8c53388772a7e1b3c9d986b92e7218942b481072d7a10f463d4011806a004438686b3008200cc2ea8e0f16c500ce00880350082171c0298869179a1acc3868b4f00662d9400a8bd51586018c57187dd1296013c6b68b0122a20ee459b404f802200d402080530e1a018c2e38e590d6600545ea8361288620cc02786ca80c7004401a80410d661c3400a8bd501de20d45cd8833009f31bc5e3401180720d9c02780350022018a01ccbc7002a20cc5ea403580a6013c00a8bd5006a15fc01c80630ad201dc15d8a2d2a7900e600a8053009e00d42bf8ac3013255845d48b4f00662de42ed8d6d1602486401c8358806b026401a8b1d150e010201ac0150132020c01a8ae31e861da2041c0150a9e1da201ac05303ce0bb404c8015006a2efc43b82e109b500d60298b4f0632079c00a8bd507b20bb402780330dca027401a84330f321ad4041975f13e9014e00a93b3002a2f54020856910da02640568bbf0d66014ca9e8f150489014e020886d002a02b45df809914ea00cc0118bd500a60d6c26c8837166e0fb4235812680a72c740568bbf008221b404c8a7515862ea42b4804f171600545ea8ae3063e02c402983e10d1622da058c6b301322d8a056c86d009e00cc00a886b013b135c5e64099809e00cc00a871f0e1a31da027c04f10d6013c04e8273013215bc5618b010d661c7c4348ba9015a00e42da84df25be130a01ccb4f002a2f5401c8b78815b00540278869169e0264561809d04e62c045d486f5015a2de41ac9218815b013c04e856f0e3e1acc6c085b501f5026604e809917d6295204ec09915c6013c38f8869002a2f545df809d0b863eb4676886b16020d2c5a78b1d1e5220d45e38b9b0d6a1e049dd811d04862fcc0ac8044813b013c4358ac3009e1c7c4348b4f05fa0274056811d0a72343a056c04f0e3e026400a8bd5015a16d46b68b6f2a7902b6027871f10d22ea400a86f501322b8c198803316ca005c5bc83591cd648644d48b01056e035c19f86d08133013c38f886917520054730886b15862d3c04c809d0692343c5bc884f06b21bd4735921913522c044bf87ae813b005426f85b5109e510a04cc015009e21a44358e6104e6224426f85b5178a1d2ca214063802a510a027c0150ed2013c43685b5009e018c6878a7506a20482031c6b700c601de00a959480c70054ad3846b0e1a16d40a38c6f086d013e00a88770b6a00cc00a85df009e1c34393806303b21b3cad386310d6e071a031c0330bbe155a027c5b514ad00ce00a8769006616fc392856718e5010600a8768806700543b48a9b006500e63a5965d0dcd00ce00a803900660d144f38768806700e400a80332de651ac2b24033969e00e40198ac30e4a00545ea8ba92ac20bf402085cb109e2de41088063243226a4580897f015a15dc41984510905010600a956117522d3c01c803315861c945b08d6d28d62c04224884f16f2018c90c4039802a2f5401c85d730fa60f450c86cf10d220d45cd811d04861e440e04039802a00e4436886b08e500e600a857f0ed2463c9d9401590be00540718041009e00e43c580831f9d018e301854106b1013e020801501c600e43c583c11f9d010642e80e3177e00e400a849b10be2ea45e680410f321e8c3d2804f10c201dc73685bf069251ac19f8063166e062495a4077802a00e4071804f10c22efc5e680410f4a1e8c3c5849b10be2ea403b85cb28ce35b40319379166d01de42f8ba9002a00e4071804f02522b0c5c58bbf001e02343c581830832218417e8b4f179a01043d18bb5147a0d645bc8211243226a44d88b0112fe262c44a833f056e131c838859b25ae02640348077070602fc9908b88809f005442f800f163a013c56180b10b7e172c04e8b8a8163013c5e6804100720054007808d10be20a4430830f0162334458084d105fa2d3c5618b1d175228f420c8b8b054e49d4305875d13221fa444a823e8163038c01c88611052013c5df8bb5179a1e2c42f8ba9001e023457180eb026e0d82027c0e30072005442f80b08083038c01c801510be01040278ac30163175cc3e882910c20d5c07f404f979a010409880bb10be1e2c43082fd01c600545d48bb501ee2d3c01c8e6d06aa2c0402781e7061e2c74007808d147a02c423b8a431382271c4e489c31a7a34e44d6889513c6481473b8103218e18f43208645169a06040488c4501c9040e58e885f1752003c0468a3d02de1a6c11e8097225e040a058c5bf01763b64651867f016104c658e8bb501c62efc42f8ba9001e023420c8b8b24ea026c4c4898d1322262c69e8ee918ca22f44d490c71cce05bc081809d86b20272081cae301762ed400a849b10be4d9c4308b0115520bf49028283019901065da80e3177e2f343c58039002a)) (q (ReplayFast.packedGroup 6 0x48145ce810315e6013c07b4129863a03ac00541218c3e491c938411d93de32dc4fb8ee922064f547b8826a82071db4007882d1b722e545ab804d080619c4a8140ff811a2e6418e857303620b9c1718069072236c42bd804f08a2335c5c940fb8572212c1ff833b1c5e0c142068529037a380c07bcbc1001e2e4a077cb91001e2eda075c0a305e605348d840e18af65a5403e405b8e1e11c401080e11b32122402d81fd1395038624480e081c721949d940e180421c3c2388d990d66358c1cd89cb0ff23e22010c0e10e1e1acc6b180210f021e442b5937b0b9a172c23890a5044e021cba88591005e04bc172836910ca247c33d40e18e1e1acc23880d7056e429206bc6b3281d008638786b30ad64dec2e6802100b715aca8284710e1e1acc6b1805b14c2148cc3540bf82be1bda059c03f29ed02c611e869c815b2f4458e82131585029e072882f145d027604e86110c1e28ac072409d945e2dac30e80e4809f21040468b99103227c44188b2913ee3ba416189fb112a27bc65b8c651a7a2dac30f861d145e34b4415805700ca03949c082950f461fd42128175076a23844ba81770a9238c478b804f04b22e42032c6e5081e06043f685130449015e4fd889513de30541eb8235083d008e5b5861d0c3e210481b93b306b2023c3d5808d1732206c4fb8ee918ca35040328a1f10ce015c04c857518da2b5469e86c31722008c6408abf0602149a011c08d1732206c4fd889513ee31947748b6b0c3e18746968a2f058602743d180ad048237740538022815b28bc0468b9916d6187430f881b13ee3ba4632809d0f462e444fd889513de30544b4819515aa0394074889b12ba0604479801903564a9c37780a705161fa42548b5709021ca400f8dd5043e0d1c52040a7883a050c212409da7021bac074818f2505026651787990f9e1f5c3ea8c81008a1ba409f87ed0fde144c1c1408f90c64eca03cc08d17322dac03c8cd3065e35042bc8065908a0b22027ca8d16d100161998819052e27ec44a806506660a5c40c89fb112a00244fb8ee9000a21047154009874e5b72002c333103227dc7748009052e242400289fb112a013c0a18845084900263b98a78800b001400481f6809f09c41e58333103227ec44a89f712123ba414b8d2d105e020c01f815102d205d44a088e712f220c406c8775074a3cfc416882b084a15241f583e702ee0724027408386b2147c3d187a70a3a1e7c64087c91dda02cca81866b16f901de199881913f6225414b8065908a1072031c0e52699014e0bb8424809f0cdc8684041830a0cf41d983e910de093201cc31d13e2350416489fb112a27bc60a928f194e3fb40748061228d00d63eb8a94806700fc48c401580c20bca008c01500221da2011c04f02ed004601180330b6a005401a801110d621a41694023806a0044019801510d6137c2e3857e802f05a44bc4011802a00e401185b500221c6c0fa8bfe8023008c01c80330042005c0088a05111e1a947374011802200540204017804600e424a8015002200cc01c802300c601941a28d0f0b6a2b0c010805316ca09e42758567176a3b642d5815f0d76005c022868703ba117c0c99232802f1aec57180172e4e40ec0de84511a520382032c56710a5018e0118039006616d424a856717463b62029c86d1409013e0a888e68047008c2e3801517aa00e4019953f0d7220d45cd856923ba386403b4023802a2e2c01c803315860044ab0804f15c61c6c029835b0336008c2b58063163a026c03b87631602023c18a81bd2031018e1ad871b085606ea029c01510ed013e00a8b8b2ac200549d98569009e2c740088bb503ce00cc561801517aa00e44198837178e2cdc0838e310ec62624b2d8d3d0d8e1b14228875b25da049a027c01517aa00e49d9856910662f1cb6486b91e2900e600a80392765010613c8876807300545ea80412dda172c02780390e622eca01cc01517aa004402096ed0b9615a45da8bbf14b62b8c01c8b012b2a014c58e93110f15014e3b38e6680732b8c00a8bd5177e296c0198ac30072081c58e831f0392399c4e489331c3629fc59b404f802a2f5402082df2dd901060088bb5177e005452d80331586126c0208c3b04f25ce4bb28451098a2b8c7aa97390b8e1d6c80784bb19a24772020c49b177e00cc00880150d1a02742da8041009e1cdc74a404f8b6a2ffc3a0804f0976155421e947321b2061c25295ce809f16d49ab854d0c560adc0bf4041802a126c5df868d013a16d40198bcd0a8e2f540ec86030ec211dc6ad89c7135a1a5431e8cd88067019400a93b300663d0c396987d16ca2ff40088041002a2efc04e8ba9101e2ed452d8bcd0f162fcc02786e908ee573c273968b0eb6382c4f180431e6e39e2027cbcd1382270c69e89e31cf2382c3ad8436808300445da803317fa2efc00a8f430e5a296cc3e8b650bbe2e2c9d98a312e725eec4e04033806600d600a9599002a2f5441a95a726222e6a019cae30b9e00445da801517aa2c7401a8bbf039200cc4358bcd1aae27049d9856917ca30845804033806a00cc00a8bd500822bfc39593fa80832d3c5718b1d177e072400a8bd500222ed458086cf1b7e1cac5cf8b64806b00542838b1d11822c04571831300222ed4b2d85cf1cfe230400a8bd5163a00d4019871310da1c645b284eb08262c045718313179a) (q (ReplayFast.packedGroup 6 0x1cf2067c33b256a38bc0a940c9811a360c5cc400b811a2e6400d8af30016180cbdb861d0c32315c5b58b8f13ee15ac4a78097adbe2ad200dc76d0652067c70a400b811a2e640058d1324e1002e3b6808d1732002c3628e151a7a106c06d400b8eda002c3fa89e31a6a03b2005c19915aa06541c8876d011a2e6420d8415103227c44f78d3d182a033cb618b0e801302345cc876d17c627c469e80830d8a27dc7748c6506121b0cb6289ef182a344418e82ed145e002479f87f5052a002cbdb9271260a003420a8af30352006c17988ef156a025c0ba400b8eda2f8c4f88d3d0d8a27dcb628c651dd2344418e80c9108a015c032800b0a8503263b69271260a0e9c1e14009811a2e643b68be313e234f404186c513ee3ba463283090d865b144f78c151a220c7451784ef001249c49049305074e0f0c0728c5107ae0602004c76d011a2e645f189f11a7a020c36184ef0d8a27dcb6289fb112a3194774831d108a015c03288ed121e002c5798233009e1fa42b9842500121a4c310400b97c627dc774876d18ca0c244f78c1513e234f418e920515ee04940054083811a2e645f189f71dd227c46888d3d145e0c743b6808327021fbc8d4828f0d8a1b0c06484ef15e60e8c57b930500ae0dac092823d04a903263f1808d17321db44188b2917262f8c4fb8ee901061fbc064828f270205044f78c1513e234f418e84130d8a40dc9d987cf02dd03260468b9917c627bc60a89f11a7a0c7420993d9019e1b1491a83cb033e2e744168af3172a0ae435c87cf02b2540a041c08d17322f8c4f78c1513ee3ba44f88d111a7a20c4594831d0eda03243cf8517172a1fd40bf80cf0d8a0f2c20a819f24e22bcc53f808282ff02345cc8be313ee3ba43b680c90a2e1fd414a8a2f10621e9c5ce879f172a00f43cc8141172627bc60a89f11a2234f4594831d08261f8c36286c302de2bcc57b930506d60494bdb82550d1a21ea0b7c6b9057e0ae40d488ef11d6074c17883cb10b605667c5823102a714a443d4141811a2e645f189f71dd21db47158f3f0a2e03260468b99105a20ac06440cfa7b20bc2064cbe313f622544f78c1513ee3ba44f88d3d063a1db492087bb07d6277411a83d71202108c178829727b2074a036d24114a20faa00dc195011a20c459482b908260e4400d8b6b035a5142006c08d1732385c0ca814107462bcc1cb8b29074a0e9c4158b9d171e02345cc8391145e205c4f889f713f234f46698ee918ca5b1469c89ad061200345b583591e2e116400d857901ca2ad4036889b03020cd413f8ec0801b0ae451782e305d20c3c0348085156a05cc06780c9001a04fc04b933b1aa22c3a006c23d001a5edc34e414190562e740468b9907222d040a08af3102e544c4f889ef032a091c6698c1502a6048c80380c3956a02345cc8b4106722c3c19182b90186340c1748ad52676495c3cc8eaf18be1cf2091ca2f16d60d6422c88310af2048c1884153832a0e4400d81f916d505060468b991c2e20ac5ce8b41073a2ca41f7808d17322e3c7da89f307520eac51782c1058a20644f889f713f227ec7748c652d8a26b4184815302821fd470484ef029703a44ab845a828334f44f987e305320e543f48915122e5edc0ba840b027e0a1407e88b30282052c34c41538fde45c41ca4137826e1fcc37485130301051e39486b51195050e14b828f011a2e646c689ef182a27dc6328195145e050c030806f00d6273455a8b57052e2b5400f828b13de30544fb8c6513e234f40468b99145e1bac37481bd08fe098410a8729068e2e44587805704f60e0c1f9865704d5050e37586e9031e09d41158dd5255104de3f987ef049213cc0724131811a206c5cc412190de2d0205dc08d1732344c0468b990c3a02ec5798329260a206c27b8ee0817702345cc883116520ae405d8333063a0cd456a8b0f156a50e41ff93b2817720c459493b3011a2e6440d89f119a6212c15c829b01de15bc516903680fb18741948ceb103613dcc4289f0803702ec15f8247011a2e64517876d102e27c44fb8cd302523ba44848b57053604dc587802902422d041d380d901ca275444d801b00fa38ac79f8e41105a20ac28b918b03921eea03ec29b048e045c46283c3000201f40984137811a2e6440b89f119a60e440ca833d05d601a4098c8450af104be0468b99025e2bcc16288451b6104be5a08247011a2e6440c89f102522d5c66982ed145e0afc0148ab50bd20a6c418831082531db4975412185da34f40468b99062e0c8c18e8af3156a2d040148db916ad03ae0468b9916fa205c4f88cd305361db42b98a2f064203ac002861f168238540468b9906420bb440b89f91a7227bc65b8c1513e234f45178199034606945798db90d862d5c2ba8029077a4bfc55a40eb8642205c4f88cd3053627bc65b8c151a221db42bc8e171092048c0cc81a301d60ef2011c08d17321db45be881713e234444188b2919a6048414d89ef196e27dc774857300460ccc0028e2b1b62385c3cc93b304fe4ad431e9112804702345cc876d102e27c46698ad500460e441d18af3067621142bc8ea11c2d008e56a808d1732205c4f88d1110622ca44fb8c650ae60f6c424882b0d8a2e3c3e480fb15e60ca40114103811a2e6407689f119a63444090876d1a7a0a6c4f78c1513ee3ba42b9831d023a04a44159209074a) (ReplayFast.packedGroup 6 0x2df43cc8ba481072dac02d808d17320a7441c808f05722e5c40c89f71212025c90186310776021c04182e8812f2dac04b862f08d6044a04bc6b516d619a4041c05116ae2dac5458b41032a06c456a856b1452025a02dca8b168202345cc8329019101465b5805b1726020c06d8a8b161e17140288b9d024223240468b9915162d0418e881913de30543cc879b172a048c5be87a50f4627ec44a80050d1a216c1e581250146026c0ba88e11736047c0bb8a7f297e2bca092c9ef182a02345cc8a8b1ea62d02091c08d17322a2c5a0831d000a33fc4ec885b012205746fe804508022ca2090c08d17322a2c5a0831d103227dc6328e6715aa2a2c5a085c5173620e40008147172101460468b9916822c3c18e881913de305450882dd0f42014466382f30daa165c5be408380b62dac41c85c517260484317808282432e6c0468b99000a01044158b9d10622ca415d92b507fe08bc3cc87d5024a4ab468f4103905a2e6a02dc08f00b603ac425808d151621ca075c005173a03865cd883116524ad43e7883880b72a2c5a08b0f16d6016c5c88b9b0002036e0478b96800b023c00240838ad6078a002c00503222e74294812301b62e6c4188b29057620e4118801f8d7a3e2a004c2310d6a3e2a002c08d17322a2c5a08b9702422df431e8a2f161e0c740028b57103e27dc4f78c65003600245c88083173500260468b990c7a04845878a8b16820c7440f89ef196e0024060401b996e11f4604859f0f460f8a004ca8b168218f406d8121172e06445ce8529161e001400485c9011a2e6418e8b5716fa207c4f78cb70b3204845be847d17261acc2b588130d420e02004cb5716fa02345cc831d103e27bc65b89f7121227c46698263145e2dac7188eed23620dcc23b8479014602843598abf02f61c2456a88c3036e06f414b8e4103e2127c0cb80e0800b02345cc8a8b16822c3c18e8191173a19c42948b9702422df409180db0c7a2e6c06389f713de20c46328cb7165200045c88005101a20447188ab50d4a15ac5b58eed08ee007c2ae8ad51726570c6ed8b94800b2a2c5a08b97161e2e6c0008b91000a1714350910e800302345cc80010012006c5794005961e2e6c0468b99172e2a2c5a0831d018e20c459489ef196e27c4669812116fa18f45b58e311dda46c455a84770122174c35286a7003e2b5400280eb105a15e45c88b9500d21ad470c84ac803f174c5458b410206007c5c88729099503260648af2824319ac090412585762b1c096838e82472164090d3a11739045e0208b9a81b721549d940cb86860aec0e14059846208bc02c936f0089031e020813081832df45878e311569021608b88e6808302345cc80db018e01045b580c91682032c56a833706422ad458780850b920b3c6128f1b0181032e0658b9701b6031c0208b6b019204945a040cb81b6031c0208b6b024203260468b9906660c7419a8ad5161e2ad415b81ac80830a7406380db061e02345cc82b9008203245c881b11f8e0b9c5a08069063a0cd45878ab50c86087435b8b7d16ae238c391871125de2e5c5c984511f4e47545ca40c981b6031c020808d17320324587831d0246032c5a04129825227c2064c0db018e01040468b99102e27dc63280fb05ad008e0118c570191032e5ab886f08ae4e6c5cb4041811a2e6456a833706660c8455a8b4100822c3a063c08d1732031c56a83331682036c06580ed87664022065c0db011a2e640638ad506422c3c15b8337156a2e3c18782e513ae01a45b584c71a1a03b2063c08d01b62e640638b9101962c3c18e81591681032e06d80c7172202345cc80cb16d60d64c07806912f905667e39008824702345cc831d06462d040038ab4818f02345cc8b8f01962dac1ac80db061e205c4f78cb702460c7419a8831161e2ad459482b702b21db45cb93b307fe611406383070c7a3acc5be4159902e27c466983db1c2e0e440ca8c6282472e3c04680cb16d62e6440b89f119a60d6406d82bf168205641ed8e171c0e091c09141598eda05060718b968197023406d8b9901962c3c18e832316822ad4b8d829c8197036c0468b99056e05045cb881713e234f40ac8ab50196401a0b7c5470eda46a470482690531056606d84f9115e2a8c5c8414181b60adc0468b9902822d5c18784d31722205c4fb882d18ca2e5453d8b9301c62d0419a8ab5010a4804457856b04b606549db845129e616445be942708fa1bbc3fe93b28197036c187808d17320cd40658b408283036c80493b302822e5c3fd82b9061e02345cc831d066a2c3c55a83ff077e61120a0c08d0fc621ec092d00901b60c3c0468b9901973f1c6bc80cb1721036e579808d17320cbc55a8317161e0ca45a0830f01b64ae480340db907202345cc8b7d065e2ad418b8b0f065a2b541948b41061e40249d983e9057614546aa8f69102e024402289ef149e5272067c0a104e900060468b99063a28bc3b680c90106002440c8c571dd231940e689f113de1b0c3628e530dde344460a819d05e20f5c2078955001649c402797b7000215cc24e845a80170e9c20a80e509de1fd2000c76d011a2e640648ee90fda1e6479f8ad50fea002c62b86c5033a4f6400d8af300020654632830910562e7420987e3145e03b44f78c1510622ca415c80cf161e0c7417a82f10122052420a81e9009e186c4578b8f19fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca415d83ff001649dc56a8865172e0014579800101c253045cd8041103627e44d689f11a22334c2ad863d171e1a5c4168e6502ca2e545ab86b90f9e006c55a8dbb16d600845c88023834a544a00dc2bb24ee0d0c7b4824d019651541c8852d19ce2122005c0e10c7a53045be808d17322e6c020881b13de32dc75982ed01c218f4a608b7d011a2e645a0800b15e6006c5cd83a302ce2ca41ff82bb00820c342b581db15aa1df48628b90803702340008b9b1732010440d89f9135a27bc65b89f11a22334c5c78a2f16d60d648a1940b00fa166c87293051d72614c0528249118e0362005cb4102ce2ca41ff82bb011a2e6400080e129822e6c020881b13de32dc5be863d171e002c1ac859b1c86024406a8ab48017059c59482bb020640745ca4005811a2e6c02080e129822df431e8b9907ea46cc6804001a766002c002801b156a16f45cd882d172a000442d8bb1015616a2000c02315e600f45878a8b168202345cc832901b62064002816716524ecc5cd800117220e8c4fd88950796100420194ed0731006e0118af3011a2e645458b4100364f745cd403d811a2e645458b410036008c5798329103227c40058573000a2e6c02880791569008e464803d0046013c0468b9915162d0456a833301b620644fb8c65161e2e4cae18b950572002c5cd80011c4e2e4201ec03d00a7040c5ca403d807a002a027c02300160adc5cd882d172a39ec0468b9915162d0456a8333103220b45ca8831165227dc632800b000a2e4c4158b9d256a1e645d88dc925a900f62b786fc8047008c5c9808d17322a2c5a080db000a2e6c020803d17220004418882b161e2ca45ce833b256a420c3cc97ce807b02345cc801b1736010440c89f718ca008c5c9800b036200f45ab85b90e5220c4594804f17be1144237970d2bf5013e00580db000a203435a80870b4900f60d8808d1732036c00d8b9b007a1d6c3af8b950d6a1b8422892ca807b036c0118b93009e1e6c5ca86b50079013e5458b41003602345cc80db1736010440c89f100462e4c4fb8ee9001602ec6328cd30fda016c5458b41003602345cc80db1736010440c89f11a22014c4188b2913ee31947748573000a4ecc41c884501324ad40278b0e80b713b411240538c3e0e9c424403d973620c4594823b0015008e005808d17322a2c5a080db0036001451782d916ae205c4fb8ee9173602ec0118b9103621acc66b87110502142c3ad946503ea2f7482585bd0f3204fc55a87ef0fda209c29e83828047036c0468b99003604a440b400b9736002c0468b9900362a2c5a080db0ae61a345178041103627c44f789fb19a6305444a924925b200f4587802315e6373403e8079297e0214a5a4023811a2e6400d80db00822a2c5a0881b007a2c3c4188b29276627ec44a89f7121227c4669800b0572008c56a829700ee53b4416857907222e5403482e9032a07c40de81c91726311c22383ac804702345cc801b01b601045458b4116fa206c01e8b0f10622ca415c89ef182a27c466980231722002c07f835318aa2ad201ed3b3206a036c005804115162d040468b990036206c4fd889525b227c466992490ae600143468a2f10622ca495a8bb1027e00f4579807d00f2018ca5f403da06a001406d883116524ad45d883ff2a060aec1ba808d17322a2c5a08041103627ec44a89f718ca002c07d801315aa078405e85028017036c00d8a8b16822e6c0058b910047008c0008b0e80171afc0468b9900362df45458b4101b6045c40d89ef196e014c3f18873173627dc6328ee913e2334c002868d1062002c594803d07aa0a3c138826d161e1fccb6c87ef256a492c5ca88410f9e33ac5c986f109da11746b7854880a705240a6859a8017002c5cd80db0fc6023454588731062212c00d8b9916822df408b881b13f622544f78cb70ae61a3451788410c3a04740c08175076a02cc4708e310c3e0e0c04e83a500a5002e06d87e3011a2a2c4398b9b00362e645a08117103627dc6328ee913e234441e58005145e33ac4168b952a062e4c02d875b109201941d2800a80b72e6c06d87e3011a2a2c439883116522e645a0801b16fa045c40d89f11a2233ac228882d172a1ad402d8af3057200141e595031726212c4f78cb713ee2424370819503622b54940829703e2072458780b325b64c0a02dd3052f163ae2028c56f0a31006e9d08b9d0036218c5cb401b81062bcc5458b41011a2e6c5cc8b6b00b620644f88d41011e025c587800127462e44034801b10222f9a00dcb9b15162d045b5882d172a025c587800117221ad492f8b7d0036035c5c9401b811a2e640288b5715162d040418af317360e8c5b5805b1032025c587805713e235049d1930f13de30544fb8c651dd24e843468a2f00361eb41da853d0f46050c3f9409797362dac02d808d173201445ab8819105a2e544fb8c6502ce2ca49d08b9d000a03cc95a809716f9023e5cd8b6b00b602345cc805116ae20644168b9513ee31940b38b2927422e7400285b116fa023c58792b5012f1e643e78ba4811f2dac2e48ab50b622df45cd808315e6016c0468b9900a22d5c40c882d172a27bc65b8c1527422e740028a7d1d860f2ca818b92810f11dc54c408396d6016c0468b9901062e4440c89f718ca036c0288b5716d64e845ce800515162d045cd829d00022c3c07992b501d6) (ReplayFast.packedGroup 6 0x14e0068b41074601040468b9900022e3c67b881b13e23444982824913f622544fc89ad13ee31946a093b3206e20c44158a2f0f321f3c3df8bb117262e5c09f876d0ee6613c11286eb254e5ff40ba815111de036449f81ab08da07241f34015801a2d041d18041011a2e640008b8f103627c468893050eb6350416489fb112a27bc60a93b3201228bc026805307960ffc20194bf083a2c3c542816b136a4cd400a8511254e093a029c00d168202345cc80010082206c4f88d11260a1d6c02693b3206e014c5be8a9507a5014e81b800d168202345cc8001171e010440d89f11a224c1424d83a319ee09246a082c913f226b44f78cb727660f4c31e887b0d2a16643f184f30e71013681b804d201101467158f3f0a2e01b2026c2310eaa11343a9403d8dca126c31e8a9506e62df200dc08d173200045c7800d16820ca440d89f11a821d6c69a8b950746059c5948b9d145e2e4c002809f25da2c3c2678cbd0072015c12483cb07aa03d407283d30302276c31e8a9510f614ec5be87e308f21ed4290400d973640dc5cd800d1726006c4188b29276600c61f7950280372e6c81b800d1726006c9d08b9b011a2e640208031173a19fc40d89ef196e2df400280470c7a1f3c60694fe80374ecc5c88b9b011a006c579803d034a2e644329513172d00f600d8af31736023400080c713e220c459489f9135a27bc65b8c151a2234f45c88031027e18f4020800d17262e645c78a2f15aa3fbc58793a1173a19fc4328b7d172e4ba43b682fb1c2a1b0c0cf84f5077900c69d9800d172600c431e808d00022e6c0208b9900362bcc2098b8f145e001454a8b0f0fb600f435f8abf224e2b545ab881d13ee27bc4fc81a112d230544d690a910ca2e5c73a85471972185430d823501d209bc4ab94b6807b2e6c418800d172600c454a83f717362ca4432899300671ae411892ed1f82436408a850119a900c60468001173601040068b931732006c5798413171e28bc340855b170a08dc40d80050a6214b44f889f71a7a34447748865172e00cc5c8803125d21db40f382fb00a61ae4026900316ae13a40d7816e806714c400694ff172500c60068b9315aa00145cd801b15e62e449d581df075a2e52006c00d173500861ca81368033205c4fb8c650496017a006d00727661fdc046800100822e6400d8af308262e3c40c89f113ee27e46698ee9135a00345b5835905ee00642a280510d2a1a743d187a5028a31fc1294019811a2e640008b8f00362bcc0068b6b0042010440c89f119a60d6441682f713ee319448489ef06da28bc00c80f515aa24440188579058a439c114963700f500c6517808d173200045c78041103227c417b8cd3220a35041f882c680430ea43ba83da803302345cc801b15e60104000881913e22e3c0068b6b1f6a0d6466985770af231fc0f382f713f226b44fb8c6512d23ba42098a2f01d2227400c807b01d2255c072964508ba0e549ed929706ba3822006c01b15e602345cc8041000220644f88d1113f226b401081e7206e00c401e87a50f4634e44fb8c651dd2104c5c7805b0752210c422800d1722018c2a287f50d3a1a5414c81450065018e0f3800100822e3c51780e901ca0e5444e80651c1200745ab9517028e173455a400d808202345cc8001103227c469e800c80b7006c579808d17320104000881913e234444fc89ad0042079c018803d0ae627dc7748d411a7a104c5c78a2f193e0b1c034805b1092180c30c842f0a8e2d5c2508b91240a052c361405b8f4602345cc8041000220644fc89ad171e28bc3b98775108207aa01ec08d000201045cc8b8f05f6186c1d587e500c500c601081e7206e02345cc801b15e60104000881913f226b44fb8c651dd227c46a08d1108262e3c018805100b600f417d861b07561fac031cfa3193d016e1d4941280a315148ae403d945e0e5413286ea806300045c787ef252e1d6c3b68b5717221ad45234021a06e0db456a802100474de45874021811a2e64020881913de305420981c905e20bd40a480d324ad006e0718b9700360a72006c00d0d85006e0118b93173602345cc80410042206c4f78c1513e234f4587801b172a104c1d98031009e2e444158d2b007a2e740ca8b6b03f2030a027c2b9145900f6020808d173200045c7876d1a5604bc1ed4031973602345cc80410042206c4f78cb7161e00045c7856b006219e42b78b7c80630ecc15c802317262e6c0468b990082008440d89f9135a27dc4848b0f00022e3c5178b6b06b236c403482e905ca06541a7834d156a2b542f481c903e232b41468293018a02c2011c141276600040118359173602345cc80410042206c4fc89ad13de32dc60a8b0f00362e545c78031007a06f474395030c7a0304732802916ad00f60108b9b011a2e64020881b13e2334c0118b6b00022e3c01884c700d22df400d8b950f9e03b435c89ef196e0eb438184771dda38d458c863d012200a41a795030bb2522c21697c680630004011835900362e5435c8b9b011a2e640208021103627e44d689ef182a2c3c5c7803116ae399431e950307f23a1c1fb81bd16960112011c01b172a15ac62382b9053900864af829c80371cfc41c400b85fe4ad41188a94800b00045cd801b06b2059c594800b10ca2e5c0028af305760ffc93b8ad5011a2e6401180d71721006e0468b9902ce)) (q (ReplayFast.packedGroup 6 0x1346978091016e3e5c8d88989062e34f45808db9000e2d92029c00d17a2010c2288db6809b00345bc93b317aa55c43d48a8f026a04e409d92c3007a2c74025857109ca1804301959927762f447028d2f207611443ce8ceb08520c8c5f78ac2807b4eccacc803d2a1600e402284e50ae24a8c02686630c0101360069599276600f4a858039008a01045c58bd12ac2205c4f78cb70b3602440069599162e21d2020c5711e661af48da403d801a29ec5df82bb17a2011c1fe81110c9a0e248f8863d02be3ccc2b88491021a2e2c89a892900761424ae28eed0b320c3c4c6830b210231940de87510f321bca01cc23107f62eb2013c00d17a21f8c5618b4f066a2e2c51e800f0002218c5d482fd0832206c72189ef13f227ec3058607196e26b444a92d70b363dcc970869b012a11dc0138bbf1b66007c2a58ddd12ea05d40d981cb044622d2013c7c50e0d008e35c823125da08047e0401188ce00ec4079740801b0044006800080372ec493e40178ad25d743d484e50c5651043009457045e52cc1c6880f2c1d004600780271056004200ac13b079100364178010800b009c5e9400197364ecc81b808d000200349458023000a2e4c804801515e60ae49d99037008202345cc8001171e00345a0801b027e317c2018b7d07a6206c31e898710f627bc4fc8e4326be1f8c60a8cb7135a2ad42748db30b321a54009847f161e152c3d680168047402400a8af3057240dc000901d06b1006e0468001001a21ec00d8b6b2012005457982b9203a40da00fc0e5273d006e00f801b0089007e804801515e60ae49d990370462100400f401b811a2e640008b8f001a2d04020881b13e2334c2bb89f9135a27bc65b8d111b621f8c0028b9327664024288801b16fa008c58792b50c7a1a546d984f5232248242fe4023801a2d040008b8f008202345cc881b13f226b4c2989ef182a1f8c0028b93002a2bcc416903710561eb401f89db0f725fac56a8023101a00e45c88781146900e60ba8975030200345a08001171e01040468b99103627e44d689f11a22334c629920920e201540b880a68047005457990371ae2402200dc041011a2e6440d89ef182a27c4669801515e64ecc81b90090cfa4ad4a4e8b0f07960bcc2b78091009e16bc5c8848b18a62d5a002c0230ade00e40468b9927660014587800d1682000400d8b6b17c627c46698359206e1f3c8048aa5008a21ec2bb84510d7212345ab8c5317221c2c7684039811a2e649d98005161e00345a08001171e006c5b58be313f226b44f78cb713e2334c1ac90370f9e1ae48048c5f08060f4c31e887b0d2a0a7c23b84ed207e2d5a011d0372012005437e8af2803740dc35c801515e615448044015a76640dc8048041011a2e640008b8f001a2d0451783a3103627c44f78d41196e0b2403480150c060d6430a861b0c3215ac00d8511004600f40028b0f00720f2c1e9863d009a03a4461805318be2df48898e3100fd014e0228231258e164201ec01b000200541ac8603001a2d041d18041011a2e645c7881b13e23504164806913f226b44f78cb713ee31945c98ca9007a2df428b851f0d3605cc28d8ab4807b2e4c00d8001002a0d64301800d16820e8c020808d1732206c4f88d41059201a44f78cb713ee3194654822516fa11ec5ab85b32849008e00d8015108202345cc804100022e3c40d89f71dd24ecc81b87990f7e4c2c5cb401b802a21040008b8f0c32186c0468b99008200345a0881b13ee3ba49d99037145e006c3cc87bf17622e5c09f83830fdd006e81b8001002a0d640468b99008200345a0881b13f622541d19009003600f40298425297e099c0ba80570045014e5178001171e005430c861b0036013407488c3007a18540068b41074601040468b99103627c46a082c913f622544f78cb7182a4ecc804816b02e605d403f8263254a444c0308b7d05ea2a54031404d800200541ac856b0c0600345a083a3008202345cc881b13e23504164806925d245945c8403d80022e3c00a86190c3618541ac8603001a2d041d18041011a2e6440d89f11a820b2403489fb112a27bc65b8cf7145e22fc06c8ddd02e62ad403f851b22262df200dc001171e005430c861b011a2e64020800d1682206c4fd889513de30541d18cf727664024517863d0d224ad421294bf1bba2c3c4da83d7088500560468b99008200045c7800d1682206c4fc89ad13de30544fb8c6513e234441d18cf7276620b481b9009105628bc982875b0492014c026801516ae016c02f8a85003618f495a8b0f00ae00f45c99503013e0f2c2959335037a0eb201ec7ad02a200fc4cf89db0cbe28c43dc8773055d006e029800d168202345cc8001171e010440d89f11a224c143ad804d002a2d5c02d83a319ee09246a082c913f226b44f78cb7182a4ecc4169009105628bc854916b082e39d415a801b007a1eb4031d2b5161d017e029800d168202345cc8001171e010440d89f11a224c143ad804d002a2d5c02d83a31a820b244fc89ad13de32dc66993b3105a40244158c5f16fa017c31e90a922d61a542cc8db309da006a02fd3b32012317c5be8403027e27bc60a89f718ca20b481b882b008200345a08001011a4ad4a818b0f172621ec3d687e3007e1a3c518405b811a2e640208001171e206c4fc89ad27664024288853b008a1a5462f864716f9) (ReplayFast.packedGroup 6 0x293435e8c388067003400587ab000600044178bd1107a0a749d98c5f10b60114335823110f61584209803316025c845df8317054a206414489ef037a305468f82f505e20524069401b8eb6001c0018001105e2c7400593b30096006c54a885a803700343ad8003000220bc5e88bb51b6e00343ad8003000220bc58e8bd1176a0a7402086c518ae27dc40c831d062e0c8c5a78b0115865c6c014801a80831d6c003800327660104433800d0826000c000882f1716012c0248b1d17a21eac5da8a3d053a4ecc6178419102e27dc4f789f91dd2319465b89ad24ea4b8433c92c909ea2b0c23b8053177e1ae401887010cb6079c38e8b6509d644f42174053801a2e2c58e8bd1147a092cbb280cf0052067c580404180060004417804b007b1d6c0038b1d00164ecc01cc00d02a6216a005c00d000600044178bd10f562ed414e93b327421cfc1e5840108060fbc0228b4f0a220c745f18e15000a27c44fb89ef031e34f47748c150d864904179809100722e2c051800b007e0fac47f8cc103a500e60068001105e4ecc43d8cff0606006e2be8208801700345e88be313de305451e82f8800f00343c1892900060004417875b17a20a749d9800705760ffc95a886510c630bc400801b001600e454a8027102e0d1c4f78307196e024401b400b801a0aec5e8972126be354417f800b025608c417281e1067a140a00dc00d00064ecc14e92b5057600044178bd10d7247ec6e1929b2e4201149af8986800f00343c28783000600044178bd1053a4ecc58e800710c6219435c8c2f169e0c7400d8ae325124d041e390c308ee33cc0de8003000220bc9d98c15196e0bc497083cb17162a54a81401b801a000c000882f053a4ecc4328b4f0f062ed43ad8bd103ce4ffcb908a2713e20ae49af94511a7a0824361857d0e2a01d2003c003000220bc58e8bbf000e00340018001105e2f443f193b327421cfc4328b4f063a2f8c1ea83d713de32dc00d8f6d1a3e14743dc816913b9006e001829d27660f2c4318c2f000220bc0de82ef003600de9648b8a800f00340018001105e2f445df8b1d147a0a749d9800710ca2d3c18e8be3000a27dc4f781cf039a319460a8cb705e6024401b84010806011428894c71716028c050824e806f000c14e93b3002e006e42d8805080e2a5200bc001105e003e51e8b8b19520342003c00d000600044178b1d17a24ecc0de8865169e001618e8c1917c5000e006800f2b32000c088810f0bc6139c2b88041000e005c0028bd5006e17e440b89f11a7a00f43cc950b0f5621c4045876d00361b0c07b84510fa6049a01ec6bd2ab62a5a01bc00d001e005c00285e32b32000c020800709ce1af408785ef2e6e24a443884bf04623f043ac8bc10f32205c00dc75b0ae2139c35e89f70036319401d86e90a16453200bc5e3001e56640018041000e15c427386bd0222043c41580171f7e5cdc3ad89290f5600bc4f889f71a7a31943618451089e40ec23b80451ab608c47e08bbe805f00342604007976a20ac0774003801e5664001915509ce00f2001c00f000e20ac002857109ce17fc0018bb72b3200bc15d82b92ba220744f88b03147e180cb189441185e2dec01b8fb505422d42017c00d00a6003c003882b0ae2139c2ff91550c7a1af4acc838f071247c4118883b005e58c4799844f0ea221c45c684770f321ef477f8bc080a7003c003882b000a15c427385ff0c06455435e9599296605843ac8fff04622dec02289711dc501360488cf51b99001e2738571000e17fa01ed55b0a6a1af4117964904be0e2c91694b0802f003cacc810f0be61af400b401f90320aecbbd401b93e227dc69e8c6500ba1b0a003c00f2b321af42738007021e005e0888081001a003cacc8007008217bc00b857109ce1af43018bd1102e27dc632801b2c6218945bc8ee308a215f42878a61177d006e006800f17a2205c4f78cb7179a2e2c2b88ba92ac239d42cc8b6508ee27b42318e70800f003400b8b8b0ae2139c35e8603001e56645e891550c7a001c083816116f200f41c4883b0e42113a003d1550d7a003cacc801b2ab63ffcb188007046d006e5c29631097e022c117825f050e0e2a00bc4e70d7a003cacc801f002e455433b8f33046203c4b458759005e006c1c5401f89ce1af40079599021e04440208081003d0106088810f0ae2139c35e8c6918ce5a2c01d84d50089007e0068bcd001e139c35e959917aa2f445da881713e227dc69e8c65003e27b422885090d8600ec3ad9648803f11dc24a8d5b177d005e0079599187a007ca2080170c56126200fcc3d0c062de400795990d7a139c8aa80072eba007c0208f33007a2e2a020c2312d16143466a401f801e566461e80072eba455400f838f04623cca01ec00d17a20ae415d8b01163a455418b863d1dda1014675401f801a30f45c5800f2b322f448aa80072eba0e2441d8c11003d001e8aa86bd001e001c33192bf18de3d2a00fc63d2b8a1662003c00d276615c45ea95710fc62f4451e85110f824eec27287a9000e2ed4300860315c618f43318ba9102e27c44fc8d3d135a1a5435e8a8f25863ffc08c875b16f2385c6dc86d90346007a003cbd52ae21af40068bd52ae200f458e93b317a2566402580410ae213943008663175214c4024863d17164eec5da87a9151e4b0c6278fff02761d6c5bc80531c0a))) (q (q (ReplayFast.packedGroup 6 0x4ecc00287cf177e0a745d884030fae2f441c480fd02ae042ca42803b00462c7400d8b0100320c741918b4f158655bc01488672eca0aaa00cc00d09d2000c000882f17164ecc00287bf0f561f3c5df8bb1027e1e645e88a3d00325d9423f8461089e15ac10480091a3e27c44fb89ef13f6073c06880931a7a3ba460a8cb70b360bcc459807100560972011c00d0f322f4418381bf0619006e0068003000220bc5c593b3000a1f3c5df8bb1027e1e645e88a3d062e0064bb2847f08c2113c2b582090012347c4fd80d1251a024a00cc003000220bc9d980050f9e1e645218c6513ee0022005c00d000e000c000882f276600143e78bd10f320a7415c82bb00862c0458e83170022002c6558a42802300340018001105e2f4414e82bb163a0ae4580831708a220449d980050f9e2efc3df87ab176204fc3eb8799147a165401a94850b4a02ac56180ad2d3a27dc5bc8ee918ca16cc255801116ca04641ee400b801a1afc00193b3000a1f3c000883d105e114449b87d703ca2c747ec8b010f7e1eac5df8bd1147a2e2cbb2846304120064619886712362882003c00d0006000441793b3000a1f3c5df8bd1053a2ec4201813f0f3228f43a7843f0896001c1c3838b05fe48b415c80fd02ae2c742d78b0117160c5c0048d1f13ee27ec0e681cf18ca290c2429765019e4a34459806b16f201a461b8ac2800f003426e844b000a1d3c35f8003000220bc9d987cf177e2f443df87ab176204fc3eb8799053a0e44a2b935f169e095c580943d0652363468f89f113ee27ec0de8d4118ca225416392a71486613cb2d81a5000e5494a428b8b2eca11fc51082ed0ab1001e006821704321f3c5df82bb14420d94bb280df006a16ba002c00d000600044178bd1102e00344f88d410016000c9d9829d000a1af43a98231152a14a43a8852d046e0554201822f09ba00ec2228001105e001c5da8bd100362efc38083ad0046261c1c883b726be2d3c43d8b0106521c5cb2d82c680470aec1bb81df040a1c5c101843b0071006e006800b000a000c9d9829d0d7a1d4c1188a950a5218f4000882f17a22e2c4f78cb70b3630bc9708c1513ee31944f887510a5a08dc201813f01ce112c110801b000e2ed451e86e51952008c58e80a101a21bac40982b916020c5c47a8275033e22e2011c00d05763494186818d10f6009c0f0401b8006001414e86bd0ea601643a8400b8d7a002a00bc31d062e2d3c6818b008017000c005885b2765002e00180050ea20a743a982312766100c271804480130034000882f10362f42003c00d000a000c000882f17a20a749d986b50ea61d441188007169e002495a8b1d063a002c2b78c5f10b6013c02283cb160214ac02685ae8017003400180050d6a1d4414e875304624ecc0058403008a14ac28883cb000220bc5c58009256a2c740038b4f17a228f4a7f8bbf102e27bc60a82f88017000c9d9885b0013001c001829d000a1ad43a982310ea24ecc294852d152a08dc21f840300120ae437086db00721c8c4ca400980064ecc14e80050d6a1d4c1188a950a521d442968237080610fc000882f000e01641c4839100122c0426e935e80130034000882f17a22d3c1948008800f000c14e80050d6a1d4c11893b300162a54003400b80064ecc14e83ef10b5001e0068003000220bc5c58bd1053a4ecc00286b50ea61d4402c8d03160208c40038b1d062e0fbc294852d185e08dc21f881b13de32dc93a8ac300160ddc37086db132a082c56f400b8d6a261c1c8800998c233da003d2b510ce349454a80dc800b00340018001105e2f4414e93b3000e480c3c38781005a1eac00283b710ce00c4617863d00120aec2fb94c112be5d2417f8183130e2b8c5808059046e5154196853116ca07bc0054009801a000c9d98001105e001c016829d000a00c431e878110ce30bc1f787ab0f0e480c5e8800904622afc5528023263a158466a856f224e1b4c247812b16ca1644005c3591a8900260068b1d17a22a54a7f8b8b08ee14c497082371176042c4fc8d0310360c5c5804005801a000c9d98001105e001c0168781053a002c002887b0cd63fac24a94fe800b00340018001105e2e2c9d9829d000e1e04016800b163a480c5e88b4f020a1b943d581190eb64e8439f881913ee27bc7748c15000a011c2008abf154a008c7f5800915c61a9c351870f057202e4028802506c603e45614005801a00044178bd1103227ec44a89ef196e305458e8b4f27661eac14e803929fe0f2c2018477000a0bcc62a804525c206f4051851129de0dfc571400b85760ffc0048038800f1d6c001829d2766001c86c800b07fe4ad400b8039008e04540784017801a000c9d9829d057600044178bd110ce257c61797210a2a2c5c54a8091182200da005c00d000600044178bd1000e1eac5da875b053a2c7400d80330016011401e8017061e0c5c1918b0115860ae4b8d82b1076608246b48b64802f00340018001105e2f4440c800d13e234f43618003000220bc5e886c513f226b44f78cb7182a334c4fb813f171628f414e93b3002e2efc4338031185e10640ad92e1259213d408e8d0301422c04084819f034e08b489e83bc802f31947748413000220f49d096c50612054449f83e505e2005c179403d8016000c000882f0079002e0018001105e1d6c0038b1d0016436414e80470462) (ReplayFast.packedGroup 6 0x515c26e8f25089d00460068003000220bc5808391276600143eb87cf03ca2c745df8bd10f7e2ec43cc8b4f04ae495c9878cc715c6065423b97652d6e02aca42400f801a000c000882f276600143e7829d17621af40038bb5005a2efc5e887bf0faa1e64228843f08ca11ac234883b2c920824a2b803b0abe5a745a7813315863b8c66383592eca19c42de86b0801700340018001105e0a7400293b30d7a001c5da87cf177e2f443cc83b326be2d3c23484dd229a331a004c6eb0dd2394c0e78274800f000c14e8001105e4ecc0028bb10806001c3a48009070e1f3c5df9525071e008c58e80310f7e1afc86c825f007603f43a3802f0fae521400c4009800a1d1c3ad802f003e010c4f88451262d001e006802f0d7e000c000882f276600143e78bbf17a21efc3d5829d1762100c09f87d70f3228f400387330e6a00240078b4f002a204415c82bb003e2c044ce8b1d13e227dc4fd8d1f198e31940e681cf004a0f4c008874f071603f40ab810b029e52145c580cf00164a340338b7900d217141518088802300340018001105e0a74004801505762c7400782b9133a2c049d980050f7e1f3c35f802f000e1ccc5e8804308a20044231801d0b6e082200ac003053a4ecc0028bb1080600bc00d400f80060a749d980051762100c004802f000220bc0078b010572005c2b0400f802a002400193b3000a00bc14e8bb108061f5ca42800f00370e1c00bc22f0e9e006a007c00d0006000441793b3000a1f3c5df8bd10f320a7415d801f10ce2c744fb89ef185e0c5c6328cb7006e003c68f40158012000c9d98005005e0a745d88403000220bc048815707160e2408d874f003e113c43389ef002230bc65b80368013003400193b3000a1efc3e786bf005e001c39a81e7000220bc5df8bd10f560a745d8813f0f3228f441e93a10722005c00480270066024440c8d1f13de07340e78c1505e60054209945707660f942748b01127600841154015801a000c000882f276600143e78bd10f7e005c14e8bb1080600bc0af95250e9e08bc0ab800907221afc39987d700524d7c58080150d82327c1e98039001a0bb400193b3000a1efc3e786bf0e662ec4000882f016a00742e98073017e2de425c85928053003400193b3000a2ec40af8009005e0a74201802907a5008640c8d1f193e4c3c4fb81cf00de069c7748c65004100ce017800700064ecc002829d0066515c21a81b906f61b22019c00d002e002400193b3000a1efc3e786bf0e66126c0178001105e2efc5e887ab053a2ec4201813f0f3228f45a788191a3e331c4f889f71dd2319401283d300661a3415f935f09d200d44dc8b8a806b34f40e781cd0016033c23f816902ea25644bc88ef0a921fb4b5883f30862040422d807100cd009600193b3000a00d40124033801a0e440018001105e4ecc00287cf177e2f443df80171602327c14e8bb1080620644fb8c6513e2350400487991a3e073c35f87350e6600bc09f8a3d07a600cc2429483171500ce03491bf00e62b0c5bc817d0545009e006802f000e005c004839100064ecc00287bf0f9e1afc3998001105e2efc3d5829d1762100c09f87d70f3228f440882b906ee0de400f8b010eae27c44fb843f09ba35046329457059200cca428b8b004a002c0b183d3237e009a019c00d005e000c9d980050f7e1eac000882f0f9e2efc14e8bb1080604fc3eb879902be0f4c01980398b72062a019c06905da28f45c580b50016174c039858f16f100260018001105e0a7458e82bb0011005e0068003276600143df87cf0d7e1cd414e8bb1080600044178031163a0aec9dc8157002d00c6006803117a1007e0068003000220bc5e8829d0572007a017c00327660014000882f0f9e1e6423b8a4318ca27dc0174031863a0c5c5a783b3160100ae1638b00803b00340018001105e4ecc00287cf177e2f443df87ab176204fc3cc8a3d171620744fb8c650017092c2424007801a000c000882f17a20a7400387572c92002c00d837b002e002400e8091103227bc65b802b185e370401b402b801a000c000882f17a24ecc00287cf177e1e643df829d000e495c57187d705da079435f886704ae00a49af8fd91442085c10c80df2d6d00a60068003000220bc9d9800510ce1f3c5df8bd10f3220644fb8c65148627bc65b89f11a7a347c0e69257147a393415f8029089e15bc5c580190bce0dba014c00d09d2000c000882f17a228f4228846708c208245b2969508a5007600193b3053a00145d884030fae52140128163001a05940128003000220bc5c593b3000a1f3c5df8bd1053a2ec4201813f0f3228f441e93a124ae206468f89f713de27e40e78c65182a34e42428a431462028423f82f302a205d449f889907ca007420980cd07a6009e0be8ac2804b00340018001105e2e2c9d980050f9e2efc5e88799147a18f440e8eff1a3e27bc23f80d11c5900260018001105e4ecc00287cf177e0a745d88403163a008c0068003276600044178b1d072200143e78bbf17a21efc3d58bb1027e1e6451e883d274202a40578ac31716002468f89f113ee27bc4fd81bd1a7a319465b8895084e32a45a7984f02ea00fc05988ff1a6653b40e8816d07e64f6200bc00d0006000441793b3000a1f3c5df8bd1053a1e641878017163a3e4c8414017801a005c5e8401b801a1afc0018001105e)) (q (ReplayFast.packedGroup 4 0x2c749d980050f9e0a745d886bd000e2ed40168bd116020c5c0048451087e11ac2349649041200ecb4e810b158620740bc89f119a615dc2bd860300d204f2004c00d0016003c0018001105e2f4458e8b01062e4ecc00287cf053a1af40038bb5005a2efc00886e1000600044178b01276600143e78bbf053a2ec4201879900122b8c2b197eb003d00260ca800880232ec420186bd0fae1e6440c89f718ca1ba423b844f290a1d3c0ab838a801300340018001105e2f4418b881d001a000c000882f17162f4418b93b3000a1f3c5d886bd000e2ed40168bbf027e1e6451e89f113ee350463282cb0dd20024bb28073148e2de2007c00d0006000441793b3000a1f3c14e8bb108061af40038bb5005a2efc5e88799102215bc22086e10db6158c39497651e45002e0068003000220bc58e93b3000a1f3c14e86bd000e2ed40168bbf17a21e641c88031001611043708195103a59a44f88ae31a8206c4015400b801a000c14e8001105e2c741c893b3000a1f5c3e781e50d7a001c5da8bbf17a21efc3cc800b1602003c008801528ae095c92b930f15c606543948a20802b000c00293b30d7a000441787cf177e1e6426e8e4d089e219c23b84871716106477f4011801a000c000882f163a002c580800f053a00149d986bd0f9e2efc5e887990022) (q (ReplayFast.packedGroup 3 0x2c04007830d060e06f40f083410dd623c45a7400f801a000c000882f27660a740028bb10f9e100c35e8007176a00b4004800b16022f4415d801115860cbc5df809102ae02bc1c48b8b001e27342328b64802302a40c6400f8006000441793b3000a1f3c35e8007176a00b43708003000220bc9d9829d000a2ec43e786bd000e2ed401680090016096c0da86db03fe0834841400b8576100c12c8f190026110437081b12502420c16d8502801300340018001105e4ecc00287cf053a2ec420186bd000e2ed40168bbf0f322f4458e800b00120ae47538387021608bc01d84690dc206c4bd24009801a002c0018001105e) (ReplayFast.packedGroup 1 0x78b001a000c00093b3053a20bc5e880050f322ec43eb87cf08062efc35e8007176a00b400482bb0016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h81 h97 h122 h123 h126 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z2896 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,Z3868,Z983,Z983⟩,Z1575,(R Z2328 u125 125)⟩,⟨⟨Z459,Z3319,Z459,Z459⟩,⟨(R u71 Z1152 71),Z3996,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1768 u33 33),Z2429⟩,⟨⟨Z587,Z3506,Z587,Z587⟩,⟨Z1356,(R Z4061 u126 126),Z1356,Z1356⟩,(R u70 Z1941 70),(R Z2641 u123 123)⟩,⟨⟨Z777,Z3712,Z777,Z777⟩,⟨Z1468,Z4125,Z1468,Z1468⟩,Z2154,Z2780⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u128 Z3095 128),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1004,Z3907,Z1004,Z1004⟩,(R Z1611 u64 64),Z2351⟩,⟨⟨Z490,Z3372,Z490,Z490⟩,⟨Z1191,Z4013,Z1191,Z1191⟩,Z1812,(R u128 Z2464 128)⟩,⟨⟨(R u6 Z648 6),Z3566,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1384,Z4077,Z1384,Z1384⟩,Z1979,Z2685⟩,⟨⟨Z856,Z3756,Z856,Z856⟩,⟨Z1493,Z4141,Z1493,Z1493⟩,Z2200,Z2811⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u61 Z3166 61),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z3940,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u97 (R u65 Z1675 65) 97),Z2384⟩,⟨⟨Z532,Z3413,Z532,Z532⟩,⟨Z1280,Z4029,Z1280,Z1280⟩,Z1842,Z2560⟩,⟨⟨(R u7 Z691 7),Z3611,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1406,Z4093,Z1406,Z1406⟩,Z2022,(R u61 Z2702 61)⟩,⟨⟨Z900,Z3786,Z900,Z900⟩,⟨(R Z1529 u126 126),Z4157,(R Z1529 u126 126),(R Z1529 u126 126)⟩,Z2258,Z2835⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u128 Z3297 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,Z3979,Z1105,Z1105⟩,(R u97 Z1720 97),Z2409⟩,⟨⟨Z562,Z3469,Z562,Z562⟩,⟨Z1312,Z4045,Z1312,Z1312⟩,(R u97 Z1889 97),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3651,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1422,Z4109,Z1422,Z1422⟩,Z2061,Z2756⟩,⟨⟨(R (R Z947 u67 67) u81 81),Z3827,(R (R Z947 u67 67) u81 81),(R (R Z947 u67 67) u81 81)⟩,Z1547,Z2275,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z2903 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z989,Z3876,Z989,Z989⟩,Z1581,Z2332⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3327,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨Z1158,Z4000,Z1158,Z1158⟩,(R u97 Z1775 97),Z2433⟩,⟨⟨(R Z604 u5 5),Z3512,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1372 u123 123),Z4065,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1949 70),(R Z2646 u123 123)⟩,⟨⟨Z789,Z3718,Z789,Z789⟩,⟨(R Z1477 u125 125),Z4129,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2164 u122 122),Z2786⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3102 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1028 u5 5),Z3915,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u128 Z1620 128),Z2359⟩,⟨⟨Z506,Z3378,Z506,Z506⟩,⟨Z1200,Z4017,Z1200,Z1200⟩,(R (R Z1825 u44 44) u52 52),(R u128 Z2473 128)⟩,⟨⟨(R u70 Z661 70),Z3572,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1388,Z4081,Z1388,Z1388⟩,(R u71 Z1994 71),Z2689⟩,⟨⟨Z866,Z3760,Z866,Z866⟩,⟨Z1499,(R Z4145 u126 126),Z1499,Z1499⟩,(R Z2219 u123 123),Z2815⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3184 u58 58) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z3951,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u97 (R u65 Z1682 65) 97),Z2388⟩,⟨⟨(R Z550 u44 44),Z3424,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4033,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1849,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z703 7),Z3616,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1410,Z4097,Z1410,Z1410⟩,Z2033,Z2730⟩,⟨⟨Z907,Z3792,Z907,Z907⟩,⟨(R Z1533 u126 126),Z4161,(R Z1533 u126 126),(R Z1533 u126 126)⟩,Z2262,Z2839⟩⟩,⟨⟨⟨Z421,(R u128 Z3307 128),Z421,Z421⟩,⟨(R u7 Z1120 7),Z3984,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u97 Z1725 97),Z2413⟩,⟨⟨Z567,Z3477,Z567,Z567⟩,⟨(R Z1320 u122 122),Z4049,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1905,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z746,Z3656,Z746,Z746⟩,⟨Z1426,Z4113,Z1426,Z1426⟩,(R u121 Z2096 121),Z2760⟩,⟨⟨Z952,Z3831,Z952,Z952⟩,Z1561,(R Z2298 u41 41),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z996,Z3880,Z996,Z996⟩,Z1586,Z2337⟩,⟨⟨Z474,Z3335,Z474,Z474⟩,⟨Z1174,Z4004,Z1174,Z1174⟩,(R u97 Z1783 97),Z2439⟩,⟨⟨Z622,Z3524,Z622,Z622⟩,⟨Z1376,Z4069,Z1376,Z1376⟩,Z1958,Z2677⟩,⟨⟨(R u1 Z804 1),Z3724,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1481,Z4133,Z1481,Z1481⟩,(R Z2168 u122 122),(R Z2801 u126 126)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u61 (R u57 Z3112 57) 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1045,Z3923,Z1045,Z1045⟩,Z1627,Z2368⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3385,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,⟨Z1212,Z4021,Z1212,Z1212⟩,Z1832,Z2483⟩,⟨⟨(R u70 Z670 70),Z3578,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1392,Z4085,Z1392,Z1392⟩,(R u71 Z2002 71),Z2693⟩,⟨⟨Z886,Z3764,Z886,Z886⟩,⟨Z1506,Z4149,Z1506,Z1506⟩,Z2250,Z2823⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3231,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z3959,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2393⟩,⟨⟨Z554,Z3433,Z554,Z554⟩,⟨Z1297,Z4037,Z1297,Z1297⟩,(R (R Z1874 u5 5) u33 33),Z2577⟩,⟨⟨(R u71 Z717 71),Z3620,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1414,Z4101,Z1414,Z1414⟩,Z2042,(R Z2747 u125 125)⟩,⟨⟨Z919,Z3816,Z919,Z919⟩,⟨Z1537,(R Z4165 u126 126),Z1537,Z1537⟩,Z2266,Z2844⟩⟩,⟨⟨⟨Z428,(R u128 (R Z3311 u126 126) 128),Z428,Z428⟩,⟨(R u7 Z1130 7),Z3988,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1733,Z2418⟩,⟨⟨Z574,Z3489,Z574,Z574⟩,⟨(R (R Z1344 u25 25) u59 59),Z4053,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1920 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z755,Z3670,Z755,Z755⟩,⟨(R u61 Z1437 61),Z4117,(R u61 Z1437 61),(R u61 Z1437 61)⟩,(R u121 (R u97 Z2107 97) 121),Z2766⟩,⟨⟨(R Z973 u52 52),Z3859,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1565,Z2309,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨Z162,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z162,Z162⟩,⟨Z1000,Z3884,Z1000,Z1000⟩,Z1595,Z2343⟩,⟨⟨Z481,Z3351,Z481,Z481⟩,⟨Z1184,Z4008,Z1184,Z1184⟩,(R Z1797 u67 67),(R Z2459 u64 64)⟩,⟨⟨Z633,Z3550,Z633,Z633⟩,⟨Z1380,Z4073,Z1380,Z1380⟩,(R u7 Z1973 7),Z2681⟩,⟨⟨Z849,Z3749,Z849,Z849⟩,⟨Z1486,Z4137,Z1486,Z1486⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2806⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u61 (R u57 Z3122 57) 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1056 u69 69) u81 81),Z3931,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,(R u128 Z1633 128),(R Z2380 u126 126)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3401,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,⟨(R u121 Z1249 121),Z4025,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1837,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z677 70),Z3602,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1402,Z4089,Z1402,Z1402⟩,Z2011,Z2697⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z3780,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,⟨Z1512,Z4153,Z1512,Z1512⟩,Z2254,Z2830⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 Z3247 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z3969,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1710,Z2401⟩,⟨⟨Z558,Z3439,Z558,Z558⟩,⟨Z1303,Z4041,Z1303,Z1303⟩,Z1881,Z2586⟩,⟨⟨(R u71 Z726 71),Z3641,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1418,Z4105,Z1418,Z1418⟩,Z2051,(R Z2752 u125 125)⟩,⟨⟨Z931,Z3823,Z931,Z931⟩,Z1541,Z2270,Z2849⟩⟩,⟨⟨⟨Z437,(R u128 Z3315 128),Z437,Z437⟩,⟨(R u71 Z1144 71),Z3992,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1751,Z2422⟩,⟨⟨Z578,Z3498,Z578,Z578⟩,⟨(R (R Z1348 u25 25) u59 59),Z4057,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1925 6),Z2627⟩,⟨⟨Z766,Z3696,Z766,Z766⟩,⟨Z1460,(R Z4121 u126 126),Z1460,Z1460⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2771⟩,⟨⟨Z978,Z3863,Z978,Z978⟩,Z1570,(R Z2323 u125 125),Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u128 Z2899 128),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z984,Z3873,Z984,Z984⟩,Z1576,Z2329⟩,⟨⟨Z460,Z3320,Z460,Z460⟩,⟨(R u71 Z1153 71),Z3997,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1769 u33 33),Z2430⟩,⟨⟨Z593,Z3508,Z593,Z593⟩,⟨Z1365,Z4062,Z1365,Z1365⟩,(R u70 Z1944 70),(R Z2642 u123 123)⟩,⟨⟨Z778,Z3713,Z778,Z778⟩,⟨Z1471,Z4126,Z1471,Z1471⟩,Z2156,Z2782⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u128 Z3096 128),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1005,Z3909,Z1005,Z1005⟩,(R Z1612 u64 64),Z2353⟩,⟨⟨Z493,Z3373,Z493,Z493⟩,⟨Z1193,Z4014,Z1193,Z1193⟩,(R (R Z1820 u44 44) u52 52),(R u128 Z2467 128)⟩,⟨⟨(R u6 Z650 6),Z3568,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1385,Z4078,Z1385,Z1385⟩,(R u71 Z1988 71),Z2686⟩,⟨⟨Z858,Z3757,Z858,Z858⟩,⟨Z1494,Z4142,Z1494,Z1494⟩,Z2214,Z2812⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u61 Z3167 61),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z3943,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u97 (R u65 Z1676 65) 97),Z2385⟩,⟨⟨Z533,Z3415,Z533,Z533⟩,⟨Z1283,(R Z4030 u126 126),Z1283,Z1283⟩,Z1846,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u7 Z694 7),Z3613,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1407,Z4094,Z1407,Z1407⟩,Z2023,(R u61 Z2709 61)⟩,⟨⟨Z902,Z3787,Z902,Z902⟩,⟨(R Z1530 u126 126),Z4158,(R Z1530 u126 126),(R Z1530 u126 126)⟩,Z2259,Z2836⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u128 Z3298 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,Z3980,Z1110,Z1110⟩,(R u97 Z1721 97),Z2410⟩,⟨⟨Z563,Z3470,Z563,Z563⟩,⟨(R Z1317 u122 122),(R Z4046 u126 126),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u97 Z1890 97),(R Z2593 u122 122)⟩,⟨⟨Z735,Z3652,Z735,Z735⟩,⟨Z1423,Z4110,Z1423,Z1423⟩,Z2062,Z2757⟩,⟨⟨(R (R Z948 u67 67) u81 81),Z3828,(R (R Z948 u67 67) u81 81),(R (R Z948 u67 67) u81 81)⟩,Z1552,Z2276,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2908,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z990,Z3877,Z990,Z990⟩,Z1582,Z2333⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3328,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨Z1163,Z4001,Z1163,Z1163⟩,Z1777,Z2434⟩,⟨⟨Z609,Z3514,Z609,Z609⟩,⟨(R Z1373 u123 123),Z4066,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1950 70),Z2674⟩,⟨⟨Z790,Z3719,Z790,Z790⟩,⟨(R Z1478 u125 125),(R Z4130 u126 126),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2165,Z2791⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u61 (R u57 Z3106 57) 61),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1032,Z3917,Z1032,Z1032⟩,(R u128 Z1622 128),Z2360⟩,⟨⟨Z507,Z3380,Z507,Z507⟩,⟨Z1202,Z4018,Z1202,Z1202⟩,Z1828,(R u128 Z2475 128)⟩,⟨⟨(R u70 Z664 70),Z3574,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1389,Z4082,Z1389,Z1389⟩,(R u71 Z1997 71),Z2690⟩,⟨⟨Z868,Z3761,Z868,Z868⟩,⟨Z1500,Z4146,Z1500,Z1500⟩,(R Z2220 u123 123),Z2817⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3211,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z3953,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u97 (R u65 Z1684 65) 97),Z2389⟩,⟨⟨(R Z551 u44 44),Z3425,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4034,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1850,Z2568⟩,⟨⟨(R u7 Z704 7),Z3617,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1411,Z4098,Z1411,Z1411⟩,Z2034,Z2736⟩,⟨⟨Z911,Z3803,Z911,Z911⟩,⟨Z1534,Z4162,Z1534,Z1534⟩,Z2263,Z2840⟩⟩,⟨⟨⟨Z424,(R u128 Z3308 128),Z424,Z424⟩,⟨(R u7 Z1122 7),Z3985,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u97 Z1727 97),Z2414⟩,⟨⟨Z568,Z3479,Z568,Z568⟩,⟨(R Z1321 u122 122),Z4050,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1909 6),(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z749,Z3658,Z749,Z749⟩,⟨Z1427,Z4114,Z1427,Z1427⟩,(R u121 (R u97 Z2098 97) 121),Z2761⟩,⟨⟨Z954,Z3832,Z954,Z954⟩,Z1562,Z2303,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z997,Z3881,Z997,Z997⟩,Z1587,Z2340⟩,⟨⟨Z477,Z3337,Z477,Z477⟩,⟨Z1176,Z4005,Z1176,Z1176⟩,(R u97 Z1784 97),Z2450⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3539,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,⟨Z1377,Z4070,Z1377,Z1377⟩,(R u7 Z1965 7),Z2678⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3735,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1482,Z4134,Z1482,Z1482⟩,(R Z2169 u122 122),(R Z2803 u126 126)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u61 (R u57 Z3116 57) 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z1051 u69 69) u81 81),Z3925,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R u128 Z1628 128),(R Z2376 u126 126)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3386,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,⟨Z1213,Z4022,Z1213,Z1213⟩,Z1833,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z673 70),Z3579,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1393,Z4086,Z1393,Z1393⟩,(R u71 Z2003 71),Z2694⟩,⟨⟨Z889,Z3775,Z889,Z889⟩,⟨Z1508,Z4150,Z1508,Z1508⟩,Z2251,Z2824⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z3961,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1704,Z2394⟩,⟨⟨Z555,Z3434,Z555,Z555⟩,⟨Z1298,Z4038,Z1298,Z1298⟩,(R (R Z1875 u5 5) u33 33),Z2579⟩,⟨⟨(R u71 Z720 71),Z3632,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1415,Z4102,Z1415,Z1415⟩,Z2043,(R Z2748 u125 125)⟩,⟨⟨Z921,Z3817,Z921,Z921⟩,⟨Z1538,Z4166,Z1538,Z1538⟩,Z2267,Z2845⟩⟩,⟨⟨⟨Z431,(R u128 (R Z3312 u126 126) 128),Z431,Z431⟩,⟨Z1132,Z3989,Z1132,Z1132⟩,Z1736,Z2419⟩,⟨⟨Z575,Z3491,Z575,Z575⟩,⟨(R (R Z1345 u25 25) u59 59),Z4054,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1921 6),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z758,Z3683,Z758,Z758⟩,⟨(R Z1449 u25 25),Z4118,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2117,Z2767⟩,⟨⟨(R Z975 u52 52),Z3860,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1566,Z2311,(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z163,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z163,Z163⟩,⟨Z1001,Z3900,Z1001,Z1001⟩,Z1598,Z2345⟩,⟨⟨Z484,Z3352,Z484,Z484⟩,⟨Z1186,Z4010,Z1186,Z1186⟩,Z1799,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3551,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1381,Z4074,Z1381,Z1381⟩,(R u7 Z1976 7),Z2682⟩,⟨⟨Z850,Z3750,Z850,Z850⟩,⟨Z1487,(R Z4138 u126 126),Z1487,Z1487⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2807⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R u61 (R u57 Z3123 57) 61),(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨Z1057,Z3933,Z1057,Z1057⟩,Z1634,(R Z2381 u126 126)⟩,⟨⟨Z527,Z3403,Z527,Z527⟩,⟨(R u121 Z1255 121),Z4026,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1839,(R u121 (R u97 Z2528 97) 121)⟩,⟨⟨(R u70 Z679 70),Z3608,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1403,Z4090,Z1403,Z1403⟩,Z2016,Z2698⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z3782,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,⟨Z1513,Z4154,Z1513,Z1513⟩,Z2255,Z2832⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z3971,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1715 u33 33),Z2406⟩,⟨⟨Z559,Z3441,Z559,Z559⟩,⟨Z1306,Z4042,Z1306,Z1306⟩,(R u97 Z1883 97),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3642,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1419,Z4106,Z1419,Z1419⟩,Z2054,Z2753⟩,⟨⟨Z933,Z3824,Z933,Z933⟩,Z1543,Z2271,Z2850⟩⟩,⟨⟨⟨Z440,(R u128 (R Z3316 u126 126) 128),Z440,Z440⟩,⟨(R u71 Z1146 71),Z3993,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1752,Z2424⟩,⟨⟨Z579,Z3500,Z579,Z579⟩,⟨Z1350,Z4058,Z1350,Z1350⟩,(R u70 Z1935 70),Z2630⟩,⟨⟨Z771,Z3707,Z771,Z771⟩,⟨Z1462,Z4122,Z1462,Z1462⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2776⟩,⟨⟨Z979,Z3864,Z979,Z979⟩,Z1571,(R Z2325 u125 125),(R u128 Z2890 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 Z2900 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z986,Z3874,Z986,Z986⟩,Z1578,Z2330⟩,⟨⟨Z463,Z3321,Z463,Z463⟩,⟨(R u71 Z1155 71),Z3998,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u97 Z1773 97),Z2431⟩,⟨⟨(R Z601 u5 5),Z3509,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1370 u123 123),Z4063,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1946 70),(R Z2644 u123 123)⟩,⟨⟨Z784,Z3715,Z784,Z784⟩,⟨Z1475,Z4127,Z1475,Z1475⟩,Z2158,Z2783⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u128 Z3097 128),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1011,Z3911,Z1011,Z1011⟩,(R Z1613 u64 64),Z2356⟩,⟨⟨Z495,Z3375,Z495,Z495⟩,⟨Z1194,Z4015,Z1194,Z1194⟩,(R (R Z1823 u44 44) u52 52),(R u128 Z2469 128)⟩,⟨⟨(R u6 Z651 6),Z3569,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1386,Z4079,Z1386,Z1386⟩,(R u71 Z1991 71),Z2687⟩,⟨⟨Z860,Z3758,Z860,Z860⟩,⟨Z1496,Z4143,Z1496,Z1496⟩,(R Z2217 u123 123),Z2813⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u61 Z3168 61),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),Z3947,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u97 (R u65 Z1679 65) 97),Z2386⟩,⟨⟨Z538,Z3417,Z538,Z538⟩,⟨Z1286,Z4031,Z1286,Z1286⟩,Z1847,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u7 Z695 7),Z3614,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1408,Z4095,Z1408,Z1408⟩,Z2025,(R Z2723 u49 49)⟩,⟨⟨Z903,Z3789,Z903,Z903⟩,⟨(R Z1531 u126 126),Z4159,(R Z1531 u126 126),(R Z1531 u126 126)⟩,Z2260,Z2837⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u128 Z3299 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z3982,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u97 Z1722 97),Z2411⟩,⟨⟨Z564,Z3471,Z564,Z564⟩,⟨(R Z1318 u122 122),Z4047,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1892,Z2594⟩,⟨⟨Z739,Z3653,Z739,Z739⟩,⟨Z1424,(R Z4111 u126 126),Z1424,Z1424⟩,Z2063,Z2758⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z3829,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,Z1558,(R u61 Z2279 61),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2942 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z992,Z3878,Z992,Z992⟩,Z1583,Z2334⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3331,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,⟨Z1170,Z4002,Z1170,Z1170⟩,Z1778,Z2435⟩,⟨⟨Z610,Z3515,Z610,Z610⟩,⟨(R Z1374 u123 123),Z4067,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1951 70),Z2675⟩,⟨⟨Z791,Z3721,Z791,Z791⟩,⟨(R Z1479 u125 125),Z4131,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2166 u122 122),Z2792⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u61 (R u57 Z3110 57) 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z3919,Z1034,Z1034⟩,(R u128 Z1623 128),Z2362⟩,⟨⟨Z510,Z3382,Z510,Z510⟩,⟨Z1204,Z4019,Z1204,Z1204⟩,Z1830,(R u128 Z2477 128)⟩,⟨⟨(R u70 Z667 70),Z3575,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1390,Z4083,Z1390,Z1390⟩,(R u71 Z1999 71),Z2691⟩,⟨⟨Z882,Z3762,Z882,Z882⟩,⟨Z1502,Z4147,Z1502,Z1502⟩,(R Z2221 u123 123),Z2818⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R u61 Z3225 61),(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u70 Z1086 70),Z3955,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u97 (R u65 Z1685 65) 97),Z2390⟩,⟨⟨(R Z552 u44 44),Z3427,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R Z1294 u25 25) u58 58),Z4035,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1851,Z2570⟩,⟨⟨(R u7 Z706 7),Z3618,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1412,Z4099,Z1412,Z1412⟩,Z2038,Z2739⟩,⟨⟨Z913,Z3805,Z913,Z913⟩,⟨Z1535,(R Z4163 u126 126),Z1535,Z1535⟩,Z2264,Z2841⟩⟩,⟨⟨⟨Z425,(R u128 Z3309 128),Z425,Z425⟩,⟨(R u7 Z1127 7),Z3986,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1730,Z2415⟩,⟨⟨Z569,Z3483,Z569,Z569⟩,⟨Z1322,Z4051,Z1322,Z1322⟩,(R u6 Z1912 6),(R (R Z2617 u49 49) u52 52)⟩,⟨⟨Z751,Z3660,Z751,Z751⟩,⟨Z1428,Z4115,Z1428,Z1428⟩,(R u121 Z2102 121),Z2764⟩,⟨⟨Z957,Z3854,Z957,Z957⟩,Z1563,Z2304,(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3052,Z141,Z141⟩,⟨Z998,Z3882,Z998,Z998⟩,Z1589,Z2341⟩,⟨⟨Z478,Z3339,Z478,Z478⟩,⟨Z1178,Z4006,Z1178,Z1178⟩,(R u97 Z1786 97),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3545,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨Z1378,Z4071,Z1378,Z1378⟩,(R u7 Z1967 7),Z2679⟩,⟨⟨Z845,Z3743,Z845,Z845⟩,⟨Z1483,Z4135,Z1483,Z1483⟩,Z2170,(R Z2804 u126 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u61 (R u57 Z3117 57) 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1053 u69 69) u81 81),Z3927,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R u128 Z1629 128),(R Z2378 u126 126)⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3388,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,⟨Z1214,Z4023,Z1214,Z1214⟩,Z1834,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z674 70),Z3591,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1394,Z4087,Z1394,Z1394⟩,(R u71 Z2004 71),Z2695⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z3776,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,⟨Z1509,(R Z4151 u126 126),Z1509,Z1509⟩,Z2252,Z2828⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 Z3245 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z3963,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1705,Z2395⟩,⟨⟨Z556,Z3436,Z556,Z556⟩,⟨Z1300,Z4039,Z1300,Z1300⟩,(R u97 Z1879 97),Z2580⟩,⟨⟨(R u71 Z721 71),Z3633,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1416,Z4103,Z1416,Z1416⟩,Z2048,(R Z2750 u125 125)⟩,⟨⟨Z923,Z3818,Z923,Z923⟩,⟨Z1539,(R Z4167 u126 126),Z1539,Z1539⟩,Z2268,Z2846⟩⟩,⟨⟨⟨Z433,(R u128 (R Z3313 u126 126) 128),Z433,Z433⟩,⟨(R u71 Z1139 71),Z3990,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1745 u66 66),Z2420⟩,⟨⟨Z576,Z3495,Z576,Z576⟩,⟨(R (R Z1346 u25 25) u59 59),Z4055,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1923 6),Z2621⟩,⟨⟨Z760,Z3689,Z760,Z760⟩,⟨Z1455,Z4119,Z1455,Z1455⟩,Z2135,Z2768⟩,⟨⟨(R Z976 u52 52),Z3861,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1567,Z2315,(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z164,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z164,Z164⟩,⟨Z1002,Z3903,Z1002,Z1002⟩,(R Z1609 u64 64),Z2346⟩,⟨⟨Z486,Z3353,Z486,Z486⟩,⟨Z1187,(R Z4011 u126 126),Z1187,Z1187⟩,Z1800,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3563,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1382,(R Z4075 u126 126),Z1382,Z1382⟩,(R u7 Z1977 7),Z2683⟩,⟨⟨Z852,Z3752,Z852,Z852⟩,⟨Z1488,Z4139,Z1488,Z1488⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2808⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u61 (R u57 Z3124 57) 61),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),(R Z3935 u126 126),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u97 (R u65 Z1670 65) 97),Z2382⟩,⟨⟨Z528,Z3410,Z528,Z528⟩,⟨(R (R Z1263 u73 73) u81 81),Z4027,(R (R Z1263 u73 73) u81 81),(R (R Z1263 u73 73) u81 81)⟩,Z1840,(R u121 (R u97 Z2531 97) 121)⟩,⟨⟨Z682,Z3609,Z682,Z682⟩,⟨Z1404,Z4091,Z1404,Z1404⟩,Z2017,Z2699⟩,⟨⟨Z898,Z3783,Z898,Z898⟩,⟨Z1518,Z4155,Z1518,Z1518⟩,Z2256,Z2833⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 Z3295 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),(R Z3975 u126 126),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1716 u33 33),Z2407⟩,⟨⟨Z560,Z3443,Z560,Z560⟩,⟨Z1307,Z4043,Z1307,Z1307⟩,(R u97 Z1884 97),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3644,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1420,Z4107,Z1420,Z1420⟩,Z2059,Z2754⟩,⟨⟨Z942,Z3825,Z942,Z942⟩,Z1544,Z2272,Z2855⟩⟩,⟨⟨⟨Z442,Z3317,Z442,Z442⟩,⟨(R u71 Z1148 71),Z3994,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1754,Z2425⟩,⟨⟨Z580,Z3501,Z580,Z580⟩,⟨Z1351,Z4059,Z1351,Z1351⟩,(R u70 Z1938 70),Z2633⟩,⟨⟨Z772,Z3708,Z772,Z772⟩,⟨Z1465,Z4123,Z1465,Z1465⟩,(R (R Z2143 u44 44) u58 58),Z2777⟩,⟨⟨Z980,Z3866,Z980,Z980⟩,Z1572,(R Z2326 u125 125),(R u128 Z2893 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 Z2902 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z987,Z3875,Z987,Z987⟩,Z1579,Z2331⟩,⟨⟨Z466,Z3323,Z466,Z466⟩,⟨(R u71 Z1156 71),Z3999,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u97 Z1774 97),Z2432⟩,⟨⟨(R Z602 u5 5),Z3510,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1371 u123 123),Z4064,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1947 70),(R Z2645 u123 123)⟩,⟨⟨Z787,Z3716,Z787,Z787⟩,⟨(R Z1476 u125 125),Z4128,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2161,Z2785⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3098,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1025 u5 5),Z3913,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u128 Z1617 128),Z2357⟩,⟨⟨Z496,Z3376,Z496,Z496⟩,⟨Z1196,Z4016,Z1196,Z1196⟩,(R (R Z1824 u44 44) u52 52),(R u128 Z2471 128)⟩,⟨⟨(R u6 Z653 6),Z3570,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1387,Z4080,Z1387,Z1387⟩,(R u71 Z1993 71),Z2688⟩,⟨⟨Z863,Z3759,Z863,Z863⟩,⟨Z1497,Z4144,Z1497,Z1497⟩,Z2218,Z2814⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3178,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z3949,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u97 (R u65 Z1681 65) 97),Z2387⟩,⟨⟨Z544,Z3422,Z544,Z544⟩,⟨(R (R Z1291 u25 25) u58 58),Z4032,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1848,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u7 Z697 7),Z3615,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1409,Z4096,Z1409,Z1409⟩,Z2028,Z2729⟩,⟨⟨Z905,Z3791,Z905,Z905⟩,⟨(R Z1532 u126 126),(R Z4160 u126 126),(R Z1532 u126 126),(R Z1532 u126 126)⟩,Z2261,Z2838⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),(R u128 Z3300 128),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1118 7),Z3983,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u97 Z1724 97),Z2412⟩,⟨⟨Z566,Z3472,Z566,Z566⟩,⟨(R Z1319 u122 122),Z4048,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u97 Z1895 97),Z2613⟩,⟨⟨Z745,Z3654,Z745,Z745⟩,⟨Z1425,Z4112,Z1425,Z1425⟩,(R u121 Z2093 121),Z2759⟩,⟨⟨Z951,Z3830,Z951,Z951⟩,Z1560,(R u61 Z2292 61),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2943 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z993,Z3879,Z993,Z993⟩,Z1585,Z2335⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3333,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨Z1172,Z4003,Z1172,Z1172⟩,Z1780,Z2437⟩,⟨⟨Z616,Z3519,Z616,Z616⟩,⟨Z1375,Z4068,Z1375,Z1375⟩,Z1952,Z2676⟩,⟨⟨(R u1 Z795 1),Z3722,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1480 u125 125),Z4132,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2167 u122 122),(R Z2800 u126 126)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u61 (R u57 Z3111 57) 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1039,Z3921,Z1039,Z1039⟩,(R u128 Z1626 128),Z2366⟩,⟨⟨Z519,Z3384,Z519,Z519⟩,⟨Z1207,Z4020,Z1207,Z1207⟩,Z1831,(R u128 Z2481 128)⟩,⟨⟨(R u70 Z668 70),Z3577,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1391,Z4084,Z1391,Z1391⟩,(R u71 Z2000 71),Z2692⟩,⟨⟨Z884,Z3763,Z884,Z884⟩,⟨Z1505,Z4148,Z1505,Z1505⟩,(R Z2222 u123 123),Z2819⟩⟩,⟨⟨⟨Z315,(R u61 Z3227 61),Z315,Z315⟩,⟨(R u70 Z1089 70),Z3957,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u97 Z1687 97),Z2392⟩,⟨⟨(R Z553 u44 44),Z3432,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1295 u58 58),Z4036,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1852,Z2571⟩,⟨⟨(R u71 Z714 71),Z3619,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1413,(R Z4100 u126 126),Z1413,Z1413⟩,Z2040,Z2742⟩,⟨⟨Z916,Z3810,Z916,Z916⟩,⟨Z1536,Z4164,Z1536,Z1536⟩,Z2265,Z2843⟩⟩,⟨⟨⟨Z427,(R u128 Z3310 128),Z427,Z427⟩,⟨(R u7 Z1129 7),Z3987,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1731,Z2416⟩,⟨⟨Z571,Z3488,Z571,Z571⟩,⟨Z1339,Z4052,Z1339,Z1339⟩,(R u6 Z1918 6),(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z752,Z3663,Z752,Z752⟩,⟨(R u61 Z1432 61),Z4116,(R u61 Z1432 61),(R u61 Z1432 61)⟩,(R u121 (R u97 Z2104 97) 121),Z2765⟩,⟨⟨Z963,Z3858,Z963,Z963⟩,Z1564,Z2306,(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z161,Z161⟩,⟨Z999,Z3883,Z999,Z999⟩,Z1590,Z2342⟩,⟨⟨Z480,Z3341,Z480,Z480⟩,⟨Z1181,Z4007,Z1181,Z1181⟩,Z1789,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3546,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,⟨Z1379,Z4072,Z1379,Z1379⟩,(R u7 Z1968 7),Z2680⟩,⟨⟨Z847,Z3746,Z847,Z847⟩,⟨Z1485,Z4136,Z1485,Z1485⟩,Z2188,(R Z2805 u126 126)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u61 (R u57 Z3118 57) 61),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1055 u69 69) u81 81),Z3929,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,(R u128 Z1631 128),(R Z2379 u126 126)⟩,⟨⟨(R Z525 u67 67),Z3390,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u121 Z1246 121),Z4024,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1835,(R u121 (R u97 Z2522 97) 121)⟩,⟨⟨(R u70 Z676 70),Z3598,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1395,(R Z4088 u126 126),Z1395,Z1395⟩,Z2005,Z2696⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z3778,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,⟨Z1510,Z4152,Z1510,Z1510⟩,Z2253,Z2829⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 Z3246 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z3965,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1707,Z2399⟩,⟨⟨Z557,Z3437,Z557,Z557⟩,⟨Z1301,Z4040,Z1301,Z1301⟩,Z1880,Z2583⟩,⟨⟨(R u71 Z723 71),Z3635,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1417,Z4104,Z1417,Z1417⟩,Z2049,(R Z2751 u125 125)⟩,⟨⟨Z929,Z3820,Z929,Z929⟩,Z1540,Z2269,Z2847⟩⟩,⟨⟨⟨Z434,(R u128 (R Z3314 u126 126) 128),Z434,Z434⟩,⟨(R u71 Z1142 71),Z3991,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1746,Z2421⟩,⟨⟨Z577,Z3496,Z577,Z577⟩,⟨(R Z1347 u59 59),Z4056,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1924 6),Z2626⟩,⟨⟨Z761,Z3690,Z761,Z761⟩,⟨Z1459,Z4120,Z1459,Z1459⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2770⟩,⟨⟨(R Z977 u52 52),Z3862,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1569,Z2317,(R u128 Z2887 128)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z187,Z187⟩,⟨Z1003,Z3905,Z1003,Z1003⟩,(R Z1610 u64 64),Z2348⟩,⟨⟨Z487,Z3359,Z487,Z487⟩,⟨Z1190,(R Z4012 u126 126),Z1190,Z1190⟩,Z1803,Z2462⟩,⟨⟨(R u6 Z647 6),Z3564,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1383,Z4076,Z1383,Z1383⟩,(R u7 Z1978 7),Z2684⟩,⟨⟨Z854,Z3754,Z854,Z854⟩,⟨Z1492,Z4140,Z1492,Z1492⟩,(R (R Z2195 u44 44) u59 59),Z2809⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u61 Z3129 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1067 6),Z3937,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u97 (R u65 Z1673 65) 97),Z2383⟩,⟨⟨Z530,Z3412,Z530,Z530⟩,⟨Z1269,Z4028,Z1269,Z1269⟩,Z1841,Z2541⟩,⟨⟨Z686,Z3610,Z686,Z686⟩,⟨Z1405,Z4092,Z1405,Z1405⟩,Z2019,Z2700⟩,⟨⟨Z899,Z3784,Z899,Z899⟩,⟨Z1519,(R Z4156 u126 126),Z1519,Z1519⟩,Z2257,Z2834⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 Z3296 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z3977,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1718 u33 33),Z2408⟩,⟨⟨Z561,Z3446,Z561,Z561⟩,⟨Z1309,Z4044,Z1309,Z1309⟩,Z1886,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3645,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1421,Z4108,Z1421,Z1421⟩,Z2060,Z2755⟩,⟨⟨(R (R Z945 u67 67) u81 81),Z3826,(R (R Z945 u67 67) u81 81),(R (R Z945 u67 67) u81 81)⟩,Z1545,Z2274,Z2856⟩⟩,⟨⟨⟨Z443,Z3318,Z443,Z443⟩,⟨(R u71 Z1150 71),Z3995,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,Z2427⟩,⟨⟨Z586,Z3505,Z586,Z586⟩,⟨Z1354,Z4060,Z1354,Z1354⟩,(R u70 Z1940 70),Z2639⟩,⟨⟨Z775,Z3710,Z775,Z775⟩,⟨Z1466,Z4124,Z1466,Z1466⟩,Z2147,Z2778⟩,⟨⟨Z981,Z3867,Z981,Z981⟩,Z1573,(R Z2327 u125 125),(R u128 Z2894 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
