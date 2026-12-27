import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326211) (lf 155653) (lf 155653)) (node (lf 810742502202318980) (lf 128655343566906) (lf 810742502202318980) (lf 810742502202318980)) (lf 69823216672799) (lf 14765744282)) (node (node (lf 1302673) (lf 3227975) (lf 1302673) (lf 1302673)) (lf 102816082649251) (lf 13624729795) (lf 7315726373)) (node (node (lf 6715326495144419672198) (lf 16912449541) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751783085) (lf 129206509478091) (lf 131407411765419)) (node (node (lf 12684861589) (lf 16912449553) (lf 12684861589) (lf 12684861589)) (lf 9150449853405433495704) (lf 1008921229322190992) (lf 508967238012370992))) (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 14631370824) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 139103053766813)) (node (node (lf 1319057) (lf 3211615) (lf 1319057) (lf 1319057)) (lf 7315365933) (lf 47833655337027) (lf 131407277777063)) (node (node (lf 119307817394327) (lf 12885426183) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 7315529805) (lf 7584194637)) (node (node (lf 12819112095) (lf 136349643374616) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 52232641470535) (lf 1153058409375531192))) (node (node (node (lf 1368199) (lf 3293473) (lf 1368199) (lf 1368199)) (node (lf 31338833158153) (lf 15034171488) (lf 31338833158153) (lf 31338833158153)) (lf 292768064666468384) (lf 1843297)) (node (node (lf 1677893651) (lf 139269) (lf 1677893651) (lf 1677893651)) (lf 4228259887) (lf 127007486173379) (lf 66527500755017)) (node (node (lf 32437673631771) (lf 16643981319) (lf 32437673631771) (lf 32437673631771)) (lf 104465954168998) (lf 5436465227) (lf 62129856929839)) (node (node (lf 123708011454623) (lf 139649252048936) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187757) (lf 5973401673) (lf 2089087))) (node (node (node (lf 9887797121271134814212) (lf 3211569) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 138553901154406) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545776) (lf 1153045214162190496)) (node (node (lf 47830836371475) (lf 13422362629) (lf 47830836371475) (lf 47830836371475)) (lf 16040452263) (lf 128107132035271) (lf 136904835670185)) (node (node (lf 1286173) (lf 13422362641) (lf 1286173) (lf 1286173)) (lf 106115288719541) (lf 1071971074416656582) (lf 131407411994799)) (node (node (lf 3615787041520735256611) (lf 109963377180726) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1564735) (lf 66526426767385) (lf 141304358969537)))) (node (node (node (node (lf 548899) (lf 3227913) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 139650460008506) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405487) (lf 6510321741)) (node (node (lf 1433735) (lf 3195211) (lf 1433735) (lf 1433735)) (lf 837765199746654370) (lf 5167947843) (lf 57181181870116)) (node (node (lf 18143619768341) (lf 1187847) (lf 18143619768341) (lf 18143619768341)) (lf 864788446912544912) (lf 120410416439491) (lf 129758144315562)) (node (node (lf 1302559) (lf 92369177608216) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 679955) (lf 679987))) (node (node (node (lf 565253) (lf 3277077) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 13422690376) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751483038) (lf 1135030266232520860)) (node (node (lf 1543675923) (lf 3162479) (lf 1543675923) (lf 1543675923)) (lf 12684992683) (lf 56630687883331) (lf 130857454854310)) (node (node (lf 88520954912905) (lf 14362001415) (lf 88520954912905) (lf 88520954912905)) (lf 34638307680295) (lf 14027432139) (lf 8389501005)) (node (node (lf 1318945) (lf 100066832859176) (lf 1318945) (lf 1318945)) (lf 35738222026797) (lf 423386749323591750) (lf 8389492796))) (node (node (node (lf 79790579942186610048679940) (lf 3309861) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3837174995301750308872) (lf 16644784248) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744829) (lf 436900847076180048)) (node (node (lf 86321931657363) (lf 10200743941) (lf 86321931657363) (lf 86321931657363)) (lf 7449468971) (lf 8486430125394151096454) (lf 7584161865)) (node (node (lf 102815008792731) (lf 17046683655) (lf 102815008792731) (lf 102815008792731)) (lf 104465886920854) (lf 5302214727) (lf 69826572574799)) (node (node (lf 123708011454617) (lf 13423247432) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665309) (lf 66526963769431) (lf 8523595838))) (node (node (node (lf 1286277) (lf 3178809) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 138554169589866) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 811075)) (node (node (lf 84023517438318590189256710) (lf 1785861) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416622121) (lf 128107668971721) (lf 1925227)) (node (node (lf 4093911069) (lf 1785873) (lf 4093911069) (lf 4093911069)) (lf 106115288719529) (lf 53331750395977) (lf 140203773452463)) (node (node (lf 93469629776035) (lf 126456051843126) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956091) (lf 136903762043081) (lf 1157564759124410592)))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 123158187999296) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372703) (lf 68725987057693)) (node (node (lf 1695919) (lf 3178833) (lf 1695919) (lf 1695919)) (lf 3020251173) (lf 598085) (lf 56631493189671)) (node (node (lf 3246879176145877778452) (lf 11274616839) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3691405331) (lf 1053955576194228418) (lf 68727060930667)) (node (node (lf 6375612447) (lf 105563317338136) (lf 6375612447) (lf 6375612447)) (lf 279256166205636650) (lf 5570600981) (lf 2072757))) (node (node (node (lf 1613957) (lf 3162395) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 14631485526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356260913) (lf 69825498701911)) (node (node (lf 3422740499) (lf 3342703) (lf 3422740499) (lf 3422740499)) (lf 15906250925) (lf 98531217821735768159698950) (lf 1908841)) (node (node (lf 6789122479188201341064) (lf 15033171975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253966913945638) (lf 14027432133) (lf 138554371817676)) (node (node (lf 35736342732825) (lf 117659019165736) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 119311441649815) (lf 17249050845))) (node (node (node (lf 6198790635083801870468) (lf 3309863) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 128657893703776) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744801) (lf 436899747296051232)) (node (node (lf 702645114753925252) (lf 1474565) (lf 702645114753925252) (lf 702645114753925252)) (lf 11879702699) (lf 48933166964805) (lf 7047028777)) (node (node (lf 120409073885339) (lf 1474577) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023607) (lf 7449731143) (lf 69826438324303)) (node (node (lf 2617548835) (lf 15436513382) (lf 2617548835) (lf 2617548835)) (lf 106115557138605) (lf 8120967257) (lf 140754603065534))) (node (node (node (lf 1679533) (lf 3277117) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 17046683760) (lf 58827831861283) (lf 58827831861283)) (lf 6644342851) (lf 6913024035)) (node (node (lf 118207768879251) (lf 15435874309) (lf 118207768879251) (lf 118207768879251)) (lf 62125695672361) (lf 8560226109437932765320) (lf 495455339820105770)) (node (node (lf 6241624093) (lf 15435874321) (lf 6241624093) (lf 6241624093)) (lf 106115288703145) (lf 101553310987325458780586000) (lf 1144045712696787118)) (node (node (lf 3020234789) (lf 138550679928886) (lf 3020234789) (lf 3020234789)) (lf 69823350956079) (lf 136904298930329) (lf 1157563659344150720)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 136352327729216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015911309487) (lf 123709890977997)) (node (node (lf 270353) (lf 3178845) (lf 270353) (lf 270353)) (lf 4094042157) (lf 109964384813188) (lf 468430992672604198)) (node (node (lf 88520954929301) (lf 12214255623) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 6241755211) (lf 7315742765)) (node (node (lf 6375596055) (lf 123155503644696) (lf 6375596055) (lf 6375596055)) (lf 279255615845777434) (lf 50583441129492) (lf 17249018073))) (node (node (node (lf 319495) (lf 3178785) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 14362214486) (lf 26940786663433) (lf 26940786663433)) (lf 35738222010417) (lf 69825364418639)) (node (node (lf 10403094675) (lf 57349) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 118211393167559) (lf 7047274537)) (node (node (lf 7969822190145161576584) (lf 15704342535) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279253416822489110) (lf 15906480325) (lf 1957999)) (node (node (lf 87045020344130017658339344) (lf 128654135607336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11658900736126696767532) (lf 118761685827734) (lf 141304224522429))) (node (node (node (lf 368645) (lf 3244331) (lf 368645) (lf 368645)) (node (lf 128104984289445) (lf 139653010145376) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728417) (lf 1153045214430691536)) (node (node (lf 47830433718291) (lf 12482723845) (lf 47830433718291) (lf 47830433718291)) (lf 11745452199) (lf 3837319128084159971336) (lf 66527500509225)) (node (node (lf 120409073868947) (lf 12482723857) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023593) (lf 16040730831) (lf 110620845065368920025317422)) (node (node (lf 2886000675) (lf 16912908412) (lf 2886000675) (lf 2886000675)) (lf 139101174472861) (lf 8120901657) (lf 17114710206))) (node (node (node (lf 385055) (lf 3309887) (lf 385055) (lf 385055)) (lf 129204361732267) (lf 6644392003) (lf 7047241797)) (node (node (lf 100615985488019) (lf 917509) (lf 100615985488019) (lf 100615985488019)) (lf 91882494582086001678942224) (lf 1663051) (lf 495454789460115498)) (node (node (lf 12684861595) (lf 917521) (lf 12684861595) (lf 12684861595)) (lf 106115288604825) (lf 114912858317001) (lf 62129856716849)) (node (node (lf 99517413499043) (lf 117660227125306) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 1117015867454455960) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 12483166266) (lf 1368103) (lf 1368103)) (lf 96111964126363120197550110) (lf 120960977551514)) (node (node (lf 1433745) (lf 3293511) (lf 1433745) (lf 1433745)) (lf 129204361715875) (lf 111063963566275) (lf 7315431461)) (node (node (lf 7895918115861830975622) (lf 16912523388) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751783081) (lf 120410282221763) (lf 130857723322570)) (node (node (lf 14832345237) (lf 16912621692) (lf 14832345237) (lf 14832345237)) (lf 9150449853405299277976) (lf 1008921229322158224) (lf 508966138500743216))) (node (node (node (lf 73733) (lf 3326223) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 123158724870216) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833775) (lf 139103322218701)) (node (node (lf 1450129) (lf 3277151) (lf 1450129) (lf 1450129)) (lf 3984766962290204688420) (lf 56629748359235) (lf 128108608413863)) (node (node (lf 101715094462601) (lf 12886007872) (lf 101715094462601) (lf 101715094462601)) (lf 34638441930803) (lf 6241755205) (lf 7584194605)) (node (node (lf 10671579287) (lf 138548666662936) (lf 10671579287) (lf 10671579287)) (lf 103366643761306) (lf 52232641470487) (lf 2072701))) (node (node (node (lf 1630343) (lf 3178789) (lf 1630343) (lf 1630343)) (node (lf 3837174995301750325284) (lf 15436824678) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064398032928) (lf 53332690051153)) (node (node (lf 1946329107) (lf 1187845) (lf 1946329107) (lf 1946329107)) (lf 7449485359) (lf 127008023044291) (lf 66527500754985)) (node (node (lf 32437539397651) (lf 16644104312) (lf 32437539397651) (lf 32437539397651)) (lf 104465954168982) (lf 5436465223) (lf 69826572574823)) (node (node (lf 106113677893785) (lf 12215287862) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187741) (lf 8120901719) (lf 69826438225983))) (node (node (node (lf 1286289) (lf 3260721) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 139653412798566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545760) (lf 9445746396616225063072)) (node (node (lf 47832446984211) (lf 13422862408) (lf 47832446984211) (lf 47832446984211)) (lf 16040583343) (lf 128107668906183) (lf 136355080093896)) (node (node (lf 4093878299) (lf 13422960712) (lf 4093878299) (lf 4093878299)) (lf 101717107974313) (lf 1712209) (lf 140203773485263)) (node (node (lf 11208532131) (lf 117659958689846) (lf 11208532131) (lf 11208532131)) (lf 35738356244535) (lf 123709622509769) (lf 141304358772929)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293449) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 109964048269376) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405471) (lf 8389402717)) (node (node (lf 1695879) (lf 3244363) (lf 1695879) (lf 1695879)) (lf 1053937981860438178) (lf 565315) (lf 59380205125668)) (node (node (lf 13745439023113) (lf 1105937) (lf 13745439023113) (lf 13745439023113)) (lf 864788446912512144) (lf 129206509461699) (lf 130857655943338)) (node (node (lf 2214846491) (lf 12080840728) (lf 2214846491) (lf 2214846491)) (lf 33539064487979) (lf 5839151171) (lf 6577340466))) (node (node (node (lf 1122437) (lf 3162391) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 136352864600136) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588483047582) (lf 1135028616763637916)) (node (node (lf 1812111379) (lf 3211631) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 56630687948871) (lf 1071984270166769830)) (node (node (lf 119307817394325) (lf 14362402902) (lf 119307817394325) (lf 119307817394325)) (lf 34638307680279) (lf 13758980293) (lf 8389500973)) (node (node (lf 35736342749209) (lf 102265856147496) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026781) (lf 423386749323591702) (lf 8389361724))) (node (node (node (lf 79791760533807327459983364) (lf 3162407) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824421) (lf 16913219708) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744825) (lf 436900847076180000)) (node (node (lf 99516071190675) (lf 10201636888) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 8486466157489704943750) (lf 7584161833)) (node (node (lf 120407194837147) (lf 17046757502) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 6375989323) (lf 69826572574767)) (node (node (lf 7084274890716363292816) (lf 14362771542) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021045) (lf 66526426882121) (lf 69826371108926))) (node (node (node (lf 1679493) (lf 3211577) (lf 1679493) (lf 1679493)) (node (lf 1400875) (lf 139653681234026) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 811043)) (node (node (lf 84023517546408279781031942) (lf 1785989) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 62125695688745) (lf 128107668906121) (lf 59930565173291)) (node (node (lf 6241394717) (lf 1786001) (lf 6241394717) (lf 6241394717)) (lf 106115288719513) (lf 62127843418185) (lf 1144045712696983758)) (node (node (lf 1351717) (lf 128655075131446) (lf 1351717) (lf 1351717)) (lf 35738356211759) (lf 119311441666201) (lf 1157564759124410560)))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 126456722931776) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117047) (lf 8389369933)) (node (node (lf 927837191354318982) (lf 3211601) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094009387) (lf 630853) (lf 61029808136231)) (node (node (lf 3246879172297385738248) (lf 11275395112) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3959840803) (lf 1053962173398221003) (lf 62129722712109)) (node (node (lf 2080595991) (lf 109961363914776) (lf 2080595991) (lf 2080595991)) (lf 279256166205636634) (lf 6241853509) (lf 16913465524))) (node (node (node (lf 1105927) (lf 3195163) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 123159664394326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356260897) (lf 53332690001951)) (node (node (lf 5570224147) (lf 3252619) (lf 5570224147) (lf 5570224147)) (lf 12684992677) (lf 113812943986883) (lf 7584161895)) (node (node (lf 7969714099905612644488) (lf 15033491552) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279253966913945622) (lf 14832771277) (lf 138554371817644)) (node (node (lf 53328528777241) (lf 14631108648) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311917) (lf 14497276102) (lf 17249050813))) (node (node (node (lf 7379382255801213173892) (lf 3326247) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 15033303136) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728441) (lf 141302345474265)) (node (node (lf 810733704834072708) (lf 1474693) (lf 810733704834072708) (lf 810733704834072708)) (lf 11879702695) (lf 3837319128084159971396) (lf 66528037642313)) (node (node (lf 102815008776339) (lf 1474705) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136297) (lf 7449862223) (lf 69826438324271)) (node (node (lf 2885984291) (lf 15704948842) (lf 2885984291) (lf 2885984291)) (lf 106115557138589) (lf 6510288921) (lf 17181958334))) (node (node (node (lf 918828892453732484) (lf 3309885) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 138555109113976) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033746499) (lf 7181459523)) (node (node (lf 100615985504407) (lf 15436128358) (lf 100615985504407) (lf 100615985504407)) (lf 62126769446957) (lf 8560262138234951729288) (lf 4058770143806306730026)) (node (node (lf 3394471143134332141588) (lf 15436226662) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 106115288703129) (lf 101553901283135817486237712) (lf 1144045712428351662)) (node (node (lf 10773096719422698307588) (lf 139650191573046) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 69823350956063) (lf 136903761928345) (lf 3162371)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 138551351017536) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309471) (lf 139103322218715)) (node (node (lf 401425) (lf 3195229) (lf 401425) (lf 401425)) (lf 7315267629) (lf 112163408068740) (lf 495453140528185382)) (node (node (lf 84122774184073) (lf 12214919222) (lf 84122774184073) (lf 84122774184073)) (lf 12685058213) (lf 7315497035) (lf 68726792478797)) (node (node (lf 6375858207) (lf 126454038577176) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 48384015106068) (lf 17249018041))) (node (node (node (lf 581639) (lf 3211553) (lf 581639) (lf 581639)) (node (lf 57727649128487) (lf 136353804124246) (lf 57727649128487) (lf 57727649128487)) (lf 35738221944865) (lf 69825364418591)) (node (node (lf 10403111059) (lf 1105925) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 127007486189767) (lf 66528037642343)) (node (node (lf 7969822190145161560200) (lf 15704580202) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091735) (lf 15906611405) (lf 62129856929895)) (node (node (lf 87046200935750735069642768) (lf 11275206696) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11658900734477227884572) (lf 14430027926) (lf 16980484317))) (node (node (node (lf 368669) (lf 3260715) (lf 368669) (lf 368669)) (node (lf 128105521160357) (lf 128658296356966) (lf 128105521160357) (lf 128105521160357)) (lf 141300197695665) (lf 1013430876934635680)) (node (node (lf 30238650343447) (lf 12483338298) (lf 30238650343447) (lf 30238650343447)) (lf 12819226795) (lf 3837319128084159954952) (lf 136904835915977)) (node (node (lf 837756402579759250) (lf 12483436602) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023577) (lf 13893198023) (lf 110621361574202983892762670)) (node (node (lf 3422871587) (lf 17047126142) (lf 3422871587) (lf 3422871587)) (lf 7084401006900703232156) (lf 66526963769417) (lf 141304359002337))) (node (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (lf 102815948431523) (lf 3615931174303144902723) (lf 7315677253)) (node (node (lf 118208171532435) (lf 1089648) (lf 118208171532435) (lf 118208171532435)) (lf 91882494649641645491191824) (lf 1486230763086635074) (lf 131407546245323)) (node (node (lf 14832345243) (lf 1187952) (lf 14832345243) (lf 14832345243)) (lf 136902151184537) (lf 123709085573321) (lf 508967238281003088)) (node (node (lf 99517413531813) (lf 14631256122) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 121510733373595) (lf 3227907))))) (node (node (node (node (node (lf 286739) (lf 3178761) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 136351925076026) (lf 30239321546787) (lf 30239321546787)) (lf 96114251522628260181950494) (lf 14698496154)) (node (node (lf 1695889) (lf 3342663) (lf 1695889) (lf 1695889)) (lf 129205167055019) (lf 1613893) (lf 59380608024644)) (node (node (lf 7896026205551422750854) (lf 17046683653) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751766697) (lf 129206375243971) (lf 130857723322538)) (node (node (lf 14832607389) (lf 17046683665) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 712787) (lf 811091))) (node (node (node (lf 172037) (lf 3178773) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 126457259802696) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833759) (lf 139103322218653)) (node (node (lf 1712273) (lf 3318163) (lf 1712273) (lf 1712273)) (lf 11879686315) (lf 47834058006599) (lf 131407143297191)) (node (node (lf 119307280507017) (lf 13422362631) (lf 119307280507017) (lf 119307280507017)) (lf 34638441930791) (lf 7315497029) (lf 68727060930637)) (node (node (lf 12819095707) (lf 139648178307096) (lf 12819095707) (lf 12819095707)) (lf 104466155389082) (lf 47834326425623) (lf 68726792364093))) (node (node (node (lf 1122313) (lf 3195173) (lf 1122313) (lf 1122313)) (node (lf 3837174991453258285064) (lf 15705260138) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292766964886405152) (lf 53332690051105)) (node (node (lf 1946361877) (lf 1089553) (lf 1946361877) (lf 1946361877)) (lf 3154468903) (lf 127008023109831) (lf 57731273269289)) (node (node (lf 32437673615379) (lf 16912449543) (lf 32437673615379) (lf 32437673615379)) (lf 101167352037526) (lf 6376005711) (lf 62129856897103)) (node (node (lf 123705863938201) (lf 12483723322) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472891) (lf 5973401625) (lf 8523726942))) (node (node (node (lf 1417361) (lf 3309873) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 15704391786) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 843875)) (node (node (lf 47832447049751) (lf 14362001413) (lf 47832447049751) (lf 47832447049751)) (lf 8781505959783715651750) (lf 128107132035269) (lf 136355080093864)) (node (node (lf 6241361947) (lf 14362001425) (lf 6241361947) (lf 6241361947)) (lf 101717107974297) (lf 62127843434569) (lf 140203773485231)) (node (node (lf 11476967587) (lf 14631223350) (lf 11476967587) (lf 11476967587)) (lf 35738356244527) (lf 136904298930391) (lf 141304224555201)))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 117660629778496) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117051) (lf 6510321693)) (node (node (lf 1433759) (lf 3293515) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 5167980613) (lf 59380607778852)) (node (node (lf 31337759301653) (lf 10200743943) (lf 31337759301653) (lf 31337759301653)) (lf 3959873587) (lf 129207314800843) (lf 1941613)) (node (node (lf 2214846487) (lf 100065759117336) (lf 2214846487) (lf 2214846487)) (lf 34638576115755) (lf 5839151123) (lf 2072825))) (node (node (node (lf 1220741) (lf 3227927) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 138551887888456) (lf 127005875364007) (lf 127005875364007)) (lf 9371806279240076607646) (lf 1135030266232406172)) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (lf 11879686309) (lf 98530627489893313900199942) (lf 127558852591782)) (node (node (lf 119307280490633) (lf 1785863) (lf 119307280490633) (lf 119307280490633)) (lf 30239992635415) (lf 14832738507) (lf 139104127639757)) (node (node (lf 53328528793625) (lf 105564391079976) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311931) (lf 396364601467912214) (lf 68726725247036))) (node (node (node (lf 79791760605864921497911300) (lf 3211559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 17047437438) (lf 128104447402149) (lf 128104447402149)) (lf 106115691323553) (lf 436900847076114464)) (node (node (lf 99516339626131) (lf 11274616837) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 1646665) (lf 8121032777)) (node (node (lf 102814874558611) (lf 10201735192) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558569) (lf 7449731147) (lf 69826438324327)) (node (node (lf 8264866511433774596240) (lf 1786036) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100906021037) (lf 66526426882073) (lf 141304358887615))) (node (node (node (lf 1417373) (lf 3309881) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 16643981424) (lf 58827831877675) (lf 58827831877675)) (lf 5033730115) (lf 7181492323)) (node (node (lf 87421443301523) (lf 15033171973) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446959) (lf 8560262142083443769540) (lf 61030076801067)) (node (node (lf 4093878293) (lf 15033171985) (lf 4093878293) (lf 4093878293)) (lf 136902151184567) (lf 62128917192781) (lf 1144045712696983726)) (node (node (lf 2751766563) (lf 12214730806) (lf 2751766563) (lf 2751766563)) (lf 35738356211743) (lf 136904298930377) (lf 1157564759124213952)))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 128655746220096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117039) (lf 8389369885)) (node (node (lf 1187857) (lf 3244369) (lf 1187857) (lf 1187857)) (lf 7315234859) (lf 112713432342723) (lf 495453140528414790)) (node (node (lf 3246879176145877778440) (lf 1474567) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3959840787) (lf 1679437) (lf 8389501035)) (node (node (lf 6375596059) (lf 117657945423896) (lf 6375596059) (lf 6375596059)) (lf 279256166205571098) (lf 6241689621) (lf 2039929))) (node (node (node (lf 73735) (lf 3244315) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 126458199326806) (lf 1384489) (lf 1384489)) (lf 35738356228145) (lf 69825498701903)) (node (node (lf 3025491222364862709779) (lf 3187075) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15906218149) (lf 118210990497987) (lf 8121032807)) (node (node (lf 7969822190145161576596) (lf 15435874311) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 252231819058266134) (lf 15906513101) (lf 130307833036972)) (node (node (lf 53330676293661) (lf 123156577386536) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311901) (lf 14497276054) (lf 141304224653533))) (node (node (node (lf 7379454313395251101828) (lf 3162411) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 136354475212896) (lf 128104447402121) (lf 128104447402121)) (lf 106115557105825) (lf 141302345474257)) (node (node (lf 1237015) (lf 12214255621) (lf 1237015) (lf 1237015)) (lf 12819243183) (lf 3246987285079943315464) (lf 66528037642281)) (node (node (lf 120407194820755) (lf 12214255633) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136281) (lf 14027448523) (lf 69826438291535)) (node (node (lf 3422855203) (lf 1474672) (lf 3422855203) (lf 3422855203)) (lf 139101174472885) (lf 8120901705) (lf 140754603065534))) (node (node (node (lf 253959) (lf 3162431) (lf 253959) (lf 253959)) (node (lf 10994736874783114616866) (lf 139654620758136) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570617411) (lf 7181459491)) (node (node (lf 118208171548823) (lf 15704342533) (lf 118208171548823) (lf 118208171548823)) (lf 62126769446953) (lf 8560262142083443769480) (lf 495455339819909162)) (node (node (lf 10805813403) (lf 15704342545) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 101553901350691461298487312) (lf 62129856946257)) (node (node (lf 95119098552483) (lf 105565599039546) (lf 95119098552483) (lf 95119098552483)) (lf 34638576148527) (lf 1117015867454570648) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 139650862661696) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866551) (lf 123709890977949)) (node (node (lf 663569) (lf 3277149) (lf 663569) (lf 663569)) (lf 4094009381) (lf 112163609419908) (lf 495452590436827174)) (node (node (lf 119307280507029) (lf 12482723847) (lf 119307280507029) (lf 119307280507029)) (lf 12148056213) (lf 5436448837) (lf 68726792478765)) (node (node (lf 10805829787) (lf 128653061865496) (lf 10805829787) (lf 10805829787)) (lf 104466222637226) (lf 50583441014804) (lf 16712016089))) (node (node (node (lf 1122439) (lf 3244321) (lf 1122439) (lf 1122439)) (node (lf 31339370061861) (lf 138552827412566) (lf 31339370061861) (lf 31339370061861)) (lf 292768064666533936) (lf 12913153249393488019486)) (node (node (lf 84672462880915) (lf 1089543) (lf 84672462880915) (lf 84672462880915)) (lf 3288719403) (lf 127008023060679) (lf 62129454243913)) (node (node (lf 1269787) (lf 917511) (lf 1269787) (lf 1269787)) (lf 101717107859607) (lf 8707854109071898132676) (lf 69826572574827)) (node (node (lf 87046201075363972919820304) (lf 136350717116456) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 11658900736126696652828) (lf 1777753) (lf 16980484285))) (node (node (node (lf 630813) (lf 3309867) (lf 630813) (lf 630813)) (node (lf 128104984289417) (lf 15435956326) (lf 128104984289417) (lf 128104984289417)) (lf 141300197630113) (lf 1153045214430691488)) (node (node (lf 47830836387863) (lf 12885426181) (lf 47830836387863) (lf 47830836387863)) (lf 16040452267) (lf 128106595147973) (lf 136904835915945)) (node (node (lf 981871590655615122) (lf 12885426193) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 16040714443) (lf 140203773485287)) (node (node (lf 6644097059) (lf 102266795671606) (lf 6644097059) (lf 6644097059)) (lf 9298010295745849426076) (lf 53332287234073) (lf 141304359002305))) (node (node (node (lf 647215) (lf 3162439) (lf 647215) (lf 647215)) (lf 129204227498147) (lf 13356277955) (lf 6644342821)) (node (node (lf 118209782145171) (lf 16643981317) (lf 118209782145171) (lf 118209782145171)) (lf 91882494649641645356941328) (lf 1486246156383649867) (lf 131407546245291)) (node (node (lf 10805813397) (lf 16643981329) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594024) (lf 123709085556937) (lf 508967238281003056)) (node (node (lf 774711505958748292) (lf 123157785346106) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823216705567) (lf 14765744330) (lf 3260675))))) (node (node (node (node (node (lf 548883) (lf 3211529) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 138550948364346) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405495) (lf 1810525)) (node (node (lf 1302663) (lf 3162443) (lf 1302663) (lf 1302663)) (lf 129205167022243) (lf 4899512387) (lf 59380608024612)) (node (node (lf 1253401) (lf 17046741118) (lf 1253401) (lf 1253401)) (lf 797232803100295312) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 8117414157133615939732) (lf 17046839422) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399027) (lf 680003) (lf 811059))) (node (node (node (lf 303109) (lf 3227925) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 128656283091016) (lf 100617059360931) (lf 100617059360931)) (lf 7084410014100092207262) (lf 1135030266232520908)) (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (lf 11611234469) (lf 56630687899719) (lf 130857454854342)) (node (node (lf 119309428007063) (lf 13422878792) (lf 119309428007063) (lf 119309428007063)) (lf 34638441930775) (lf 7315628109) (lf 68727060930605)) (node (node (lf 12819095703) (lf 12080971816) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 52232641372183) (lf 8389492828))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174995301750325256) (lf 1785968) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691421857) (lf 53332689952801)) (node (node (lf 10182728842672787832836) (lf 1187973) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4228243499) (lf 7896134315035445444742) (lf 8121098345)) (node (node (lf 1270031589472165906) (lf 16912539772) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 855785096552431766) (lf 7449747535) (lf 62129856897071)) (node (node (lf 123708011454621) (lf 12886376512) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665325) (lf 53332287348809) (lf 8523726910))) (node (node (node (lf 1679505) (lf 3309875) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 136355146301546) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 876643)) (node (node (lf 84022336846697872777953286) (lf 14362386518) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1450033) (lf 128107668906181) (lf 136355079848104)) (node (node (lf 2214830101) (lf 14362484822) (lf 2214830101) (lf 2214830101)) (lf 136901614297269) (lf 62128917192783) (lf 140203773452495)) (node (node (lf 11476983971) (lf 123157516910646) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 123709622509721) (lf 141303956119745)))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 14631305280) (lf 56628003266595) (lf 56628003266595)) (lf 106115691372719) (lf 68725987057741)) (node (node (lf 1695903) (lf 3342667) (lf 1695903) (lf 1695903)) (lf 3288703019) (lf 5167980613) (lf 1892455)) (node (node (lf 18143619751945) (lf 10201653272) (lf 18143619751945) (lf 18143619751945)) (lf 3691405347) (lf 129207314768067) (lf 7584194667)) (node (node (lf 4228128799) (lf 102264782405656) (lf 4228128799) (lf 4228128799)) (lf 2287666513556575436826) (lf 6241804357) (lf 2039989))) (node (node (node (lf 1351813) (lf 3277079) (lf 1351813) (lf 1351813)) (node (lf 6715398561535624495238) (lf 139651399532616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1581121) (lf 53332690001999)) (node (node (lf 1812127763) (lf 3309935) (lf 1812127763) (lf 1812127763)) (lf 12685025453) (lf 98531217785703672605851654) (lf 130857387475110)) (node (node (lf 119309428007061) (lf 1785991) (lf 119309428007061) (lf 119309428007061)) (lf 34638307581975) (lf 15906480331) (lf 139104127639725)) (node (node (lf 53330676293663) (lf 109962437656616) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860077) (lf 423386749323493398) (lf 17249050861))) (node (node (node (lf 110512261243017) (lf 3227943) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 126458870415456) (lf 97318121824393) (lf 97318121824393)) (lf 141300197744817) (lf 436900846807679008)) (node (node (lf 99516339658901) (lf 11275378728) (lf 99516339658901) (lf 99516339658901)) (lf 7449600047) (lf 44535120453701) (lf 8121032745)) (node (node (lf 120407060603027) (lf 11275477032) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558553) (lf 6375989319) (lf 61030076833839)) (node (node (lf 1335331) (lf 15033860192) (lf 1335331) (lf 1335331)) (lf 139100906021021) (lf 6510288969) (lf 17181958382))) (node (node (node (lf 1679517) (lf 3178813) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 16912449648) (lf 58827831894059) (lf 58827831894059)) (lf 5570601027) (lf 6913024067)) (node (node (lf 100615582834835) (lf 15033475168) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605737) (lf 7969930299079227113608) (lf 495455339820105802)) (node (node (lf 6241361941) (lf 15033573472) (lf 6241361941) (lf 6241361941)) (lf 101717107875993) (lf 62128917192777) (lf 1076488969238724782)) (node (node (lf 3020202019) (lf 136351656640566) (lf 3020202019) (lf 3020202019)) (lf 69823350956087) (lf 123709622395033) (lf 1157564758855778496)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 12885819456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117023) (lf 12839492374438441746460)) (node (node (lf 139273) (lf 3342673) (lf 139273) (lf 139273)) (lf 3288703013) (lf 918844288368394372) (lf 495453140528414758)) (node (node (lf 3246879176145877762056) (lf 1474695) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 11289668611578869858322) (lf 5167996997) (lf 7315742797)) (node (node (lf 4228112407) (lf 14630977560) (lf 4228112407) (lf 4228112407)) (lf 270248416591036442) (lf 50583441129540) (lf 17249018089))) (node (node (node (lf 188423) (lf 3277083) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 128657222615126) (lf 26940786663461) (lf 26940786663461)) (lf 35738356162593) (lf 69825498701855)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 127007083520195) (lf 7047274569)) (node (node (lf 7969822186296669536392) (lf 15436144742) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279253966913847318) (lf 14832738501) (lf 138554371571884)) (node (node (lf 53330676293657) (lf 126455112319016) (lf 53330676293657) (lf 53330676293657)) (lf 11658630518499585654812) (lf 118761685827734) (lf 141304224653501))) (node (node (node (lf 237573) (lf 3195179) (lf 237573) (lf 237573)) (node (lf 97318121808009) (lf 138553498501216) (lf 97318121808009) (lf 97318121808009)) (lf 141300197728433) (lf 141302345375905)) (node (node (lf 30238247673875) (lf 12214902838) (lf 30238247673875) (lf 30238247673875)) (lf 16040468655) (lf 3837319124235667931144) (lf 62129453998121)) (node (node (lf 120409073901723) (lf 12215001142) (lf 120409073901723) (lf 120409073901723)) (lf 35737953443865) (lf 14027448519) (lf 69826438291503)) (node (node (lf 6644080675) (lf 16644472952) (lf 6644080675) (lf 6644080675)) (lf 139101174472877) (lf 5973286937) (lf 140754603065534))) (node (node (node (lf 647175) (lf 3277119) (lf 647175) (lf 647175)) (node (lf 102816082665643) (lf 139654889193596) (lf 102816082665643) (lf 102816082665643)) (lf 6644359235) (lf 7315726435)) (node (node (lf 118209782161559) (lf 15704563818) (lf 118209782161559) (lf 118209782161559)) (lf 91880723694654925561987088) (lf 8560262142083443753096) (lf 486447590205374506)) (node (node (lf 10537361557) (lf 15704662122) (lf 10537361557) (lf 10537361557)) (lf 136901614280857) (lf 101553901350691461164236816) (lf 62129856946225)) (node (node (lf 99517145063587) (lf 109963645616186) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148511) (lf 1117012018962432152) (lf 3195139)))) (node (node (node (node (lf 873787397950718084) (lf 3260687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 117661166649416) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 139103053766861)) (node (node (lf 1187977) (lf 3162463) (lf 1187977) (lf 1187977)) (lf 7315234853) (lf 1630279) (lf 131407277777095)) (node (node (lf 88520954929289) (lf 12483354682) (lf 88520954929289) (lf 88520954929289)) (lf 846777897163456660) (lf 6241787981) (lf 8389533805)) (node (node (lf 10805829783) (lf 10201464856) (lf 10805829783) (lf 10805829783)) (lf 104466222637210) (lf 1761367) (lf 16711884985))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 139652339056726) (lf 26940786647049) (lf 26940786647049)) (lf 292768064666533920) (lf 12913288357932668928030)) (node (node (lf 1220629) (lf 1106053) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 118211393151171) (lf 62129454243881)) (node (node (lf 17044376608787) (lf 1106032) (lf 17044376608787) (lf 17044376608787)) (lf 105015642742935) (lf 1695823) (lf 62129856929871)) (node (node (lf 106113677910169) (lf 138549740404776) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187765) (lf 6510288983) (lf 1153060608667254972))) (node (node (node (lf 630829) (lf 3178801) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 136354877866086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 1153045214430625952)) (node (node (lf 47832447000599) (lf 12885991488) (lf 47832447000599) (lf 47832447000599)) (lf 12819226791) (lf 119311039013063) (lf 128108608430249)) (node (node (lf 981886983952629915) (lf 12886089792) (lf 981886983952629915) (lf 981886983952629915)) (lf 11511056563710617518104) (lf 16040714439) (lf 131407411994831)) (node (node (lf 6644129827) (lf 105565330604086) (lf 6644129827) (lf 6644129827)) (lf 9298023808193998979228) (lf 66526963769369) (lf 141304358969569))) (node (node (node (lf 9961593105864873607174) (lf 3211591) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167038635) (lf 13624713411) (lf 7315726405)) (node (node (lf 118209782210711) (lf 16644087928) (lf 118209782210711) (lf 118209782210711)) (lf 97318524526761) (lf 120410416455883) (lf 130307900137643)) (node (node (lf 12684894365) (lf 16644186232) (lf 12684894365) (lf 12684894365)) (lf 9150418326558640242840) (lf 941365585509941392) (lf 508967238280806448)) (node (node (lf 810742502000967812) (lf 126456320278586) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823216672815) (lf 120960977551514) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cf43e24bdb87c21f225ecc6cd15dd2f5e2c28598974b028c04f834b06aa2e925eac22b0d5d2f4e288860497a31d3434a4bcf8c621f12588c49116212f361868332979715bc3c14bc98e9a1a5a5e3c36108d12f1624786849787162c3f94bc187c60cca5dfc20d0d311c5e333871709261a125dec7150f512eee48488c3012a03040628ab497730c343c54bb78cce1c3c3638684958f002c42687f7916e1fda3fcc7f909162b1a5dac1b51037206c03f4bb3853a0a5c2224bb18ade1dea37cc6f90de2146c27d4baf8e9a2cfa3fac7f5175b1e444a94bab8dbe1a9a406c80d00c12ea61d387aa974f1c443d34ba584ce08944ab4ba38e2a1e9a3fac98312ee1c543fa896f173f182c3d347f5930625dc5cf879912fe1fd44b385e312c6199c38a8b9b8d9a2e5a3fac7f5173e1e644bf86c712f51fd65cd89771306230c04a85850cce1c5434286870f161e9c3d48493053a075430a896b00c217f440684f90fea2b9437b885507160b241394ba18d921a123f9c7f50fe52e7e5cd80a50142197a5cec4a70b512e6e303897713061e9c388897a97331c343d34b9789221a125cac07f0eb2208445288ae910f22d44434b9388fe14ac24d4b9186d22e3e1128266962b0f6458a4b8d86d20d025c5c1c70c4a19725c4c7cf0fa6105c5714b878a6e126a5c2c047022d2e0e30285fd0b7602ec310815a958b18845624b8188261f4a5bfc379039204e25bec4bb0d4d2dee46188bb0ed21d9c0494b79843609925bbc21d06892dd625c85b89147228c4684b7384061aba5b6c5c3164d2dae24f86ae9147228c2de879112022dac2de80011192179c5b64b7184060cc25b7c3f916612d1616184429147228c5a28b6b964e23925a2c0d50b69228e58080d50b86228a59fc3ef0f8d2cee3188afe961f1d0c3e24aff87de1f22460c07f0806207c4568876904719b435d84d5894e1a52000cb3b164e2bfc47e84d511aa208c46e80d511a20d841a2800106ba233411288f100af1ad4583400189aa235441188dd01aa234458b8413120a0f8459d805711820094011800111721f2408b819916d603ac0de882b116a20e2411caff11fa0d6c4728b3b01aa00940118117036e23b447c8b0f11e2208c2dd4b0f8052008c35d85b50bc62c3c4704af18a8a2cfa26ac0d516762bfc47e88d1168a2bc41aa88e5004a008c08b81a9163e23b40148025004613525b4c3e10fa5227e45a889e89ab16d42f1859d11c2181c2dd865f093e158c26a4b4591a223945b48af111ba2cec5a289050fc62db658f88ec969b0c0c22f48238052008c24f84bd1046238258fc029004a2c7a5a2c023004a2bfc47e83551676045c06d80d500ae230401488b916da23b40de883911f21fd440c8b450f8e1f141ff807f0b6a153c2a285e316992d1646088b916892db63e08aff0f4619043f44b6b80520094322859c96d32bfc59d80d511fa0d544728029004a008c08b81b711da228c2f188e10b7623e424f88238da6135a401c07f1006208a451c5b511c91ffe40f87ff114618f25b3c3e116612d962b7864e9677171406a8b3b11c92d8e0ac83a496c31d543e24b5f8c6a1f2a5aec413162d2d6e3a18b598cca1a525abc6650d312d5633287430d661a5a5a9c40706852d4611286a8969f1d9c3e74b4d89aa23825a5c4bd0d4d2d261128b12968f0b7c0494b458e921d2c03f4b43893e1a525a0c6350c9e2cfe2a387c4967b178c2da4b3b8b7a16d259cc4bd0b712cde1868330906322d44184b358f92154c3e34833916e20ca599c71f0d662bb2598c6310f912cbe2d485510f892cb63a487c496570f2c1cf4b27805200945934b298cda1a5a593c5850b352c961d687aa964714343024b21878a0e7a58fc60b0b392c7626185ba963708941a24b19881a2a9258bc36106851f5e20b87d6962b0f5c0394b1386c60d12588c56f09b52c3e26b8b0d893e16ea585c7430f8d2c264788b078052009c3328688960b0b343e34b0387c20d22427c8b3109d2c0647e8aff8f1e234257ec4ab0b52154c34a4afb897a1ab257cc0270046092257bc81d110322cc4404af5895616a2579c7e30bc61982578c7911201216e41b88ad10b52bbe248868895db19943434ae38abe2b8a575c7690abe024a574c2870e152b9e333870f0de12b9633387150ddd2b8e171809295c31cec5274adf841a1a5a56ec70f0d092b6e07280e315b308441098a97952e002a56bc4210fb12b560ac860095a7127c2b04ad189161a12567c0df06652b361068330959714ec3814ac98f621f3a563c7f700152b1630f80729587107c1d24ac18e0a1c2c15b852f00e52afe16f81e8901f01840dd880f116e20ea40dc81b157b018455dc7f9101d2ae639d86968fe71fcc0054ab78a1e1c2255ac00b00c21fcc45a880c95671b1c3434aad955a2062558c2ab07392abe4438aad916a2242555c699149d2aa6397872d00e52a9e28685fc954b0efc1cf4aa387f21f1a550c4bd0b652a7e2488a22953b12cc54dc50909052a663d887d2952f01fc3fb88b710352a5640d807e95270dbc09c4a9181ee16da547c2250d592a363c889ce9517277c544c35913512a1e5438a330bb6287a543c5c90b96288a542c9c315070d444e34a8194fe297c3598a6c94ff1ad43638a5c94f729ec53ec5d10b8628ca53dca3b0b7e295253cc02d017205dc0ad808100e5) (ReplayFast.packedGroup 6 0x12a024c0350091013601a804c812722fc0494017802e024a00ac0150125004e0098092803f24fc00f491f9256007a48dc923003d245e48d801e9227251c00f490f9266007a485c943003d22ee4a5801e916f24ec00f48b5924e007a459c917003d22b6487801e914b24dc00f489b9226007a446c91f003d2226497801e9107242c00f40898112007a043c087003d010e021801e8083010400f403d807a007a019c033003d21ee45d801e8117022c00f403f807e007a030c87b00c1002e43d800a90a721ec429407f914a01fa43ac8a51119219e452888290832294420480b914a202a409c8ad1025200645688008ffb22b43fe4863915a218a3fdc8b30ff5211e4598846905b22cc41648279166209a404c8b31011215e45b889a90ab22dc444484b916e215a422c8b7108920ae45a8874904322d442a481f916a212a40bc8b510550c5e433831680ff208403f4813903e01fa030c81700c1204640880609003204c030400b9002002a3fec7fd00151fee3fd800a990b172c6424c698d6e31a256dc03715b52b6601c8ad898771af461d4c3f802e30fa5c4c043171131ce3328c7290471cec4114c7d808631f2638c36b18e12e2e3f28b8a95d7010c57540e9806e03a217dc09b05f50be604d82f885fb026c17e41b9813206e20dec099037906ee04c81ba85ef026c17b41f3804e07ca075c03701d5039e01b80e6842f00e410b42158072085210cc039043112b601d84ac896300ec25844af807612ba2b8c09d0ae1012e011804a8093008c0244575813a15d22b9c09d0ae515de04e8576809b008c02640c7804a031a665c2a719952e1e0518d0a806300c45c34583814a160a265c0430995131e02184c68993010c26444998062126202ac03d00a9160605285808aff02942bf40d1805a0342069c02d01a50c1e05183068617028c18541cb8142072a028c03d00a1014e01e8052839b02840e64ae380862b8a080c03f0201040e01f8102845f01041174105807e0412184c0a3061108060178200846701041194231808208c224dc0310935125e0188496893b00c424e41ff805e07fa0fec02f03f932ae0508caa999b00b46664c5d8a5631725c9c031172534460fb81fb0515343e2e68be49a1b1e1c18781f30d0d342e15283089a130614316807107bd341e02781389a0b14343844d038af213ba680c4c50d5d33fe32f8659039217da67ec50d0e0533ee0e1846896e31ce45b886a899f314343af870299ef12f42dd4cf587fe1f1a679c04f027533c60ab839e99df09fc1ce4819903201fa64dc4a7193533b616782cd066133ae2008ce98c6e1f223ffc7ff00fd205603088a51029339e3c2868499cb1c443d44ce3893e16ca670c71f0ef5337e1d38ca299bb12f45d547f78fee002a66dc6070bf9336606a8b0c99af035424f85b895770bdc0308abb10c1335633286950f1611d42564cd385820afc1984cd1850a0e72667c3a70739333605c817701a5332e0f281fe9993013c0984cc78a8e1e0a662c1e70739330e3ae87d8998312f465fc5eb0b6532f610886710d2d32ee3a687c4955b2ab403f4cb9995a1a5a65bccad0ef932d6143839c996717ac2da4cb18bc616ca657c2e70406097a656c7390fb132ae0ce81750399326e64d8694995312142b184ee994f1df40f582e704bd32961d387a899471c7c3d44ca18e3e1df264fc739192d3276285848299371e142d64c998406325e332869695830e941ce8179158132561df845e8e671c3438247318e6201c4399487d916a21f2649c225068132461128b8c991f1b2c5f14c8d861a0fe41c94c8b95461f1c644c3e913bd321e1158348990b129c2d74c838c221eac0b4864a9903100463fc63b0f9131f620d8ae28c4b188c312807298f718bc3278c798a8616a263bc45308920d0263ac5bf17bd31ce35a869898e31044637c0f3068531b6336878a98d728041d68a1498d319945cb4c67861a31961f1833089a313442678648968f01045a34c63925e024a630c4250fa5317e332866714b5206645a881898bb11fc2884c5b86a20cca62cc7d90f9e10343f84c578e3e25ea454c8b51151315603f80e7103e22b44174c5387c21f62628c41d0691313e17a8782989b181c5924c11814a027c24f84a71821312e35986849893181c3d34c4785ea110a5b9c73916e531161f087c6986b30d44bd4bd3803602ec5e94c438922134a620cc03130530fe00d84c3020216ea61ec75d0f9d30ee3328c398e3e2e5a61bc203171930d65d689831867181c6014c3186ea254a617c37908bd30b605d839e981f303c2da4b5b8d662d6a5fbc5c717ed30ae39c87c69853127c2d44c27894e30962b784d2984712142cb4c2187d21f1a60fc75d0fe9307638786670d0d306e197869a98330ccc56d8330903b207403f4c17894e16b25d2c35d174a253a60ac7dd1701304e00d815917a530462778962981f03541994c0d8e3e1a125c8c94f172225ca605c66512e530263328bbe980f1e1c34b4c058ee61c0a601c71f0f4d30061d6895a97ff1cec336869497fb15bc2ed8648886710cc3254bed8bbe2fb25fdc70d0d092bde57b807e97f3173c5fbc56f0c912fd62c28b9c97e70bd41234bf1893e13ba5f7c78f12a52fb60db864a97d71e3c4bf4be98b862f9e2c285aa97cb037c2d54be385ea1df25f0c4910b2d2f7e2c2859697bb)) (q (ReplayFast.packedGroup 6 0x206454a8d671b4a16642cb84930916203406187f6877b254448a88d11b122a5403f88af1b260ef44c581b7087e0eac1d48d87018235943fc43bd99aa2722120c9a7021e1b3c59889cb0ba20ef40f681f10cf20d7468f8241131603dc2dd85b5093e17ac4e48da98922135a33cc7c90c6e1f1c2a98951122a234433c898b1b5e1d2c4ea46799662272c3e3895311a619e415d8757059a274459b89c306d603dc6388d97068919e659889cb0f9218dc3e385530ba2254448a88d1152a359c66a89c9092236942cb43bd885e269c08786cf1662272c2e8895311a603ac1a5835d1a3e262c07b8da918e216ec2da8345081e17ac6ca89c913a2199457740eb8d9e2cc44e587c90c6e1f1c2a987390ba2254448a88d11b122a5403f83bd115e364c4e48cd5131603ac1868331041a080c6d689d081d71b3c6c486370aa617446c780eb0b32183433c4cd58bd616d406a80f7179a270a1decd6510322a5403f886f0ff2214418a80a90156030c19983bd0725043e2e88951122a23441f083fd07f20fec1f489c3138e36a44c58cd506ba043c6d8c1ed03e236ba66ac63519aa1f126d7c5d110322a546b38daf1b4a16626d7c0c50182193640684890fed191642a8a94821f0fa44e386cf07f2270c1fd83fd07c217444a8891511a219346d4898b021e0e5c3e286450b32183433c8cd58e92275233cca9500fe361c3fc8851115e0c5433c46458f0a161434480eb0b1e36121cbc3fb07f20ff42e88951122a234431a86310f862a5440189cb110a03ac2cc859b0ff2191424883150222272466a80d519ee2742075c81d105a2a5441987850f12162434380eb022206cc6c38147052a0e5a087c6cf0ba2254448a88d1018235943fc8a950c6a2d045788b610f8a042408789d10e7215442d5824509b2272c10189c91b5b12f435747f99b561e2c34483130ff136ae33586690fed36a61b58da90685193636783e9138e0fe44e183fb07fa0f842e88951122a23441d383871b56262c6c787c51b5a36bc2cc878b0c1a199c33289d50e9201fc3268851115e19e26d7c7850d0e1a24150858f0c9619240b48af11b0d36b606280c11aca1e2c33586690fee1fcc426886f077b36b41de4d8f8d9e174431a863110322a5403f881d10de21444168dad077a359c0b4816d1b1e16626d6c2990542090c3438aed043319ac10c4dab86d61184173824304060d1c6d4c0d501ee36644e54da797ae148c2cd4da58b0e16243fb4da390322a5440e87fb101a359c2444da183ce0a22611c6071845367e2c28a3e9b3b28741f189f29b3703dc59c4d998c622f9a6cbcd950b752ce62f58b389b2b08ac2628d4a9b271b442488aef1b161a3433386651ace1c8c3ac4d918922166a33cc59b0f16199c33586650cf208643ac82f10485363e2c480eb0221363609e86009b17124436885970f0a2bba6c4c2c3059a090a238c4710f15361e40c8a95101a359c249859c8913161c24485969a5b0ccc6768d2d01d1361657886489b0712443464d818e86284a42dc14710b609d26bfca150e7a285a6bec667146d35ee13e87049af306bc21f4d4b802e004c020464d952a01fc55e88af0eb21c842b6868d0f06148c1738d4b0c9935de02382469aeb043c1234d73808e136a6b8c7210ada1dea6b7c7530f8d35b639e8aa29ad7293c3a18a529ad30b9c3c04d678c1a182455e4d658f0a16443444d638e862a8a6b0c49f16b5357e2c385890fe535763048d4c9ab71b445774d5987d21f226abc73d0ef535564b889351035354e0db81149aa303dc2da4d4f8416081c54b4d4d8ad219226a5c1a908c9352617a843c9a8f0dac6a2c0f70685350e124824703a2086248fc2f5123d3506532856f144d34fe443880c9a7b0fe41994d3b97ca27b2175c2eb0f0134e61fe83fb103534de3fe8828854707c41d482ef04da0a8a69ac827102134ce2b784d895ef00ec1fd87c50aa22bdc2574d31813a02643274d2f8cca199c4ff875d1401318e4b58c62906b1fec41a42a38e320a8a696c82d103934ae0dc8d29900220fa2a4c03b0a9212bc00588849a4f1824692c4930b2d348e3fd888a9a43271c1ac89a69a3f269c1a989c29a3b293452086311461346e1438ac09a3315b42b3881a9a2f345c4d4835d1319345e1aa83531311345638a89ea9a270d7402382489a170b7417081e8991308a435745b7808600fc2db4bc98cda2f22570cc8915c1332e1f483f913bd32263e4894319112e1e5c38c098e2a29aa5fac73b0ddd2e1e4a58a6a9643317c38a868495c327d457f89dc9297199c34249478e3e1c54532494387f21f2249fc9c114c630244f9493b95c2294202ac09f00a924de07e834292671aa435784e30dcd24be02180410d5d1696332820d0f161a642d2833492571c0c4918736924f143c24149238e060aac385491f836e0d5c222491b83e22bb22e0c5c117e9007e47d801e922f239c48f491391be246a487c8d7122d240e4818912921723bc48748f391fe242a45dc907117522de47b88b6916b238c45a48b391a622ca456c8cb1159229647988a49137233c44d488d91b62232444c8eb1111231e2038b208127231c0494883918a220a01ec02b007900ce45e803290f7008443d48bf805e332a04bc2d1170d0156015805480a300ac02840538056014a025c0970095012604b8048809b025c026404b806a) (q (ReplayFast.packedGroup 6 0x396e3008605030a14b403944cf8cca1acc3a184cf0d29396601d8e5a899f1d0c3e2854f099e00ec3e38e5903361acc332871f1c621dec40c880311222214342854f08d6147425686310ae1396e55e8e50899f1d0c35986650e3e1dec26786849cb30b2c5aa4e578ece1f6272ac7e30fa5394e0d181009ca3153c727c19b1529393619982cb06692ae63368ab892d7005400b803e91d7072409d46258c3625ac47586249c9717846b94e4983a60a4413a4e47895e16b2722c0d517d1390e38f87829c830abc1834e3f8392197271ec5550afd125e26e847d092d38ee7148a949c7312042ad84c69c6f1f145ee874314b538d644885709c671c3c3bd4e31813a026c3c04e2f8142029461a865e9c5b0fec6d84e2b891a134a714cdab0f15389e01d80370b59389639e87c69c4720140254e1f8ae2018444b4e0b8cce2b72702c5e71aa137262e58dc89bcf20fc0de4ddd83b209d26eac5e3154135366ac89c6821f1a543c285a881cf039c4ed8951122a23444e789d5021e18dc31a8d4d1b621fe2399c7330f0536c63a587c69a9b18d431b8951122a23441fd87f99032351c36b880d0fdb183c39287a68daf18442b4c3b10f55043e4ed87c913b61f144ed83f913860f844d389cf01ce15a408787a30fda27543fc8d4d139636c436b898a9b630db46a246d78bba1b5a6c7c7271abb0bc43c14d4d8b8e0fec1fe891512a21d2440c88d11a8e353236bcd470e9215bc36b8951122a23446b98c03091e184469c4d4d990635344064d47875e2bde39387a88ff327243e483e107f2270c1b687c512a6234c39c874313a21b6c35486a7045608b425b84bb1c0a01022b4c0e70f461fa408743bd8b66127c5ac43978e3a1ea2073c9d90f1a039a10cc35701d706dc22140e793b2276c4a8891511a2273c4d3810f13ae174407386d901d6271c69083e91ab22cd43e38b310c6e272c10c898b077a0e5c4e143bd8ba2351a1cbc0f70b76127c24883bd0ff2135c323823f088508661f481b71baa110c1d583a905d22a546b38abd0ad21942075c9d7139e269c4a8891511a210bc4ea80eb0c6e18d431889cd139608644c583970f8e35743a18d1f13a203dc57b84c50b7535764ea873d13a61ce44c589cb0ba2254448a88d11c02143457b89c31a8f0c341998d2d0b1202a40578de70b312bde1b58d45082237721cbc3e107f2351c4e14219939e15bc4eb86d9099a174408380470bf2338c26c40eb8ade1b642e88d5d17f21f243e2860d1c161d2469c82f11a260a7c3c140e793ae273c2e889a713b62724075834b1a3e0d4c1ae898b13aa363c4c58951122a1f243e283e107fa0fec3a18749103a351441689cb17ce3724073800715ed03ae4e489d7139e17444d389db01d6262c1cb83f91386275436a82191b1f18c44e58cd58bd6354210cc3e9138e262c1fc89c306d60fec1fe83e112a2245446889a70f8a1d0c3a48d4f103a3514416884f139608642c28dc91ace165c2358af6872f2cc466a89ca81d7275c4e789db021e1fbc4d3842f13aa1b5470f80eb154635c43e3839705e21c8c3be43978c6a254448a8d4f07f618dc4688daf157a07b40628d8f072d03ae31a863712a2245446887c30e9636c40754e218ce2081c34b4e1f934e1b542e88951122a23444a187c90f8a0ff41fd87430e922a5440e884f043236bc6b381ed0cd619243ba868684330bc439181f1048608643434e0b8f921f1432783fd07f61d240b58e0a9bab0fa46ea4e1d901220421f3c3e507ce2a5a70dc56d0a4a1dea70cc6730ff5385e2508e0e9c2b02a40744e138cca298a708c2c1048d37c66f881ba9c1f162c2d44e0d85e21c9c3be4d19813a3462705cd311be6193a704c5850b51381e36d8b4a9c0b352c07c834288ef11dc2574e03890e12c2700c7030f6a17f2055c0ab073137fe2ad85109bfb15b43244dfb904209d26fcc66714cd34a63258649031a06e42b68d2897ef171c2b78bf702d6193a6fbc20316d537d602384d69be706e46f8c813107d37be327851f0c9537b611686ae9bd7089c1a04d33807600d469989249bd319ac33485271569379e1cc839305260b246b38a949bcb09ac3824de38f6218026f0c09d0132194214ac3af0f520a541c842eb8e960baa6a7c3fd07f62a52087cd4f021d377e395891a9a7b0c3469e4ddd881e35d26edc7c907f60ff43d587a70c9236141d78521103537661c88395062a051a6ebc3af0e561ea2607c30d07f2303a6eac1b7087d35d64a98013002e00544594d4f939e182c6e942fb8ba2182c54a881900fe36bc55e885f115e001400487250e36148429282fb0eb219442ce86c31a9e35d26e9cc0313a9064e0c980af028d37460cb818f0229373e33286b90d11373600a889a9b9700544794d4d8c1e35326e4c5af0b5202cc0734dc7815216342d54dc5957a2a5431a8d8515e2183c695864e9b8700940118001022537060c7864a8ddb1bb413a4dbf84062d52597c639165d36f62a885a89b7718e45b04d858c6a3612326c8190c9a2a52087c9db13b2043c3c689d69b73199c4e94db793aa1d0c4e84db593a636ce39e89d48483031408b410f92a2245446889cf134e174408786cf0f8e1f2459885530c6e272c12089c71a420ef40f681f10cf20ba41668443166e191c4e187f91b2706dc4c547f999aa03dc4e485bb0922127c26946798ba2) (ReplayFast.packedGroup 6 0xd944594f0185de07c41214239822a08e42214eff8d72129c77ec4911be93bc60238ef09df703fc1a44ef9899e007a66fccdf04613bde0ad86009d8b0a243824cdf85c23b12017c74d0f8d00b60168011001e00340178cdf003d3bd657885749de720140244ef18946135a777c41d0fa531d63058c749ddb0bb468c4eeb87e6206a774c60b17bd3b9e2c2878a9dcb182c3d54ee38b0a16b266fc8d30f220c7c66f89029dc31d8c3ec4edf831e06443e44edd85aa0c2276dc36b1db303dc5a94ed7890e166a76ac41d0fb1241e1a4836b020523be16f823091d70dac473c1c908bd235e16582bf087900ae01588fa84770c442c4878a8127150c2ba40698ca215142b9402b8126235c008800f001a08ec479802b0b7a23ac03488df118a008448388ef196e240c76a88b50bc617bc47388ad0b0a343c06f83330b5a1e1c2a786c70e3e300c3d48e610d0a1e0c2ca843b02213b56006800f002232dc481871f047623cc03488df11ae00ac2de809311d6231445e80211daa2e6c3c3866b0cd21ea46018333076a0ecc30980a915693b5638f8b68996f1e444694b6989222e6c3c2859a920f0044007800d11a63ac43c8890281270044007800d047623cc46987911206024c00f86c70e3e32da049c8fb0022003c006806911be235c46983e3111a1e4448183ef120e0f84049402b801a003c00888d311ae00ac3c8890316d2184c30a830f06221e1c03488df118a22f4010878f11e63b541d987a51022211c3fd848b0d0a1a2c36781f29dab0034007801111a61e44769c9030f523a1e38f88fa96d3300c47d402b96d2235c03488df00560fbc48388d30f221e3c1f08de98fe21f4a5b4c06911be235c01583ef120e0034008800f07c622341f08de911e62da43ed8903003e1c7c3638cb701272ef404988b6996f235c03488df07de241c1f08431196d024e008800f001a0bec3ec86070ec61d944448e8701252da601588d700d2237c1f78b69120d37a646b806911be0fbc48387df16d100ae01588eb91a601a446f88d706a223aa11dc78f11a500ae46988eb11a6003400780110f22240c46b833301aa0cc403488df118a22f40168021005e00ac21f8443074e0ed41d9823b063e16d447380df01c6170c46583751136081411b8e751bd100ae06a802d00560044007800d035204cc45680df0b6a245a768c56f0f013b3e20f839c958f2b1c10b4ecd852e10f2765c1b5087d3b2614283a49d8f153c34a4ec585b21c12761c84f042d2b0e171842a919f0a14561423b85ce080c015802f0d6208ec13188ce9d2318e425285a89bd3231445e802117be1a346f48688955b200444e861691ff3a443e442fb8e3e1eb2034c00f001a004403488ff0f1e22ca034c8d7085e01a448382fb070a0034007801111a61e44481802f005a0efc18f834b06e2226c1b988ad11f61b3c46288bd18061c7c30586130c2a1ea476181f1053238346c486870f06344c3a487870ae239cc5564ec3918a00847574ec18e7a2b9a667cccf0f513afe3a888189d7b2bc42b84ebb8ab61aba739c401066606643e44ddd8a461e9a471c40101b60cca46dc80110e10bee008800f001a0bec481879111650bee46d82fb11a6238c475c78f11fd238e46b8069120e00b40158011001e00346ee834b06aa232c0e488eb0bde04c42de85e711c6041447384910346161473985969bbb0fe418688c5117a008414a87c712862cd4199833119da066403f881910ba37741d8880d0e523ae630987a69bbb0e445de8ddc91d700b401588ea9cab17c447542fb8022003c00688ef116601a448388db11ae0fe4186842f118a22f40168011001e0084006802f0f1e23cc3058ba9063e0d2c1b88373113622b43d386d7052a33ac3e38b3519da0bea2a6c54d08db11b427d406980d239526e0c6331b813ade07285aa9cab003c00680111caa22ca739c6071ce53956016802f0fb21f3c224844b063d01a603484171caa105c47787d30022003c00687dd1206007c758c60b18053abe4008871076d01ae0ab806b0c093a1e0ab860080d71c041d2406980d21054008876500d602442888011001a003c00f8011001e00347584069812615743b1806891ef0f141ce406991ee0044007800d003e01a43ee89031d5e2e9a034c069001a3a1a75ac40d0fa53a1e3e98e87081a056a759c3bf07393ac63e987dd1206300c757c011001e003430385fd11113a1e008800f001a3a1a756c2d7060d33a61fe8ce897131f745c44b5f8e922d7a755ccd30f013aa62e18bd69d4f110c0b4843c9d4b1f6c3e74ea38a3a147c5ef4ea19d3e10fc0b5816717ad3a7e0b8816d17ad3a763a486350f893a6e1768ced0ef92cb631c8b2c9d33088c18182e49c7b072432e865f0bde38f274bc221081e0d1a74ac3ff19da1f1a749c2850e093a4659a87fe9d1f0fbc1984e8b9d161e9a746c67d0b353a2e3c5867b0b2d3a260d986509d0f18144444e859abe210c0f94e838cd219ac3f94e818e861df273fc6690cd62ad273ec4a717fd39ee2c28e798b8a2f9273bc71f003d39d6249848b156939ce30088889ce306942134e6f8e560ecc3d64e6d895212ac54b4e6b82a2180a734c47d0995399e1cf82a907490b1616281d904e5399617a86d50f01398e1998e4d07da2062730c7a90f4e0ed41d9851f1c3d397e20e839c9cbb25bc00a80131215)))) (q (q (ReplayFast.packedGroup 6 0x3af479487809723028c04f86b10d761b545c84f658956150c4b98e651692253a6dec5531b791fd65d6842f0f2a1fd43f54f61921202541f883f315291fd65d6898312f61fd44ad8c0b875a328a3facbbb0142310430380a50cb625342c2878b1ec21fd43ec875d18153d8e4bf897b014a027c3ec87390eba25cc35d86970d2a080c24f84a70682258c1b186e509e13d861f0841d159e255a620cc4112f53d7e1f88f5d8eae1f1a620cbad18812eee05280a112ce30d45dd897f0bca196a5ddc94d186a259c5d68983014a028432d85e312c6315c24886cd17362da43d487a70d1a19a43358613053a2eea7adc061114d3d661d687a89eaf15142a9877a9eab0fbc5674f538a1e17f27a8c2f508893d3e3c88d749e9b13e42fe4f4b8daa2f8a0d6c1ad0c953d263bb84409e8b0a6c21e42538692094c1a14f4382b20e8a748c7150d0d36ee24889629863182c5d34b978d922e5a5d2c1590c0516be662822e86fb1ce43ae877d0e2225da031cba500c61e542cf83210b5e10bc3c8837c80c70c840318bdb814a028461a865a80c7260c4b7806300ce18b42e4859f0142027c0418081010a16143058599017e04cc08280bb1e852e962cf8321186216be050809f01023702250c5c31dc5042e2e1810a862f028c04f822506de099a086c3731ae9042e18b897309421ac461a8dbb0b5e258c5ed80d50142027c2c284911d22165c2cd80bf02de254c099894d021a037c06e810b12ae136c28f8909012a230c3e487c507c20b3c1a48b17152a080c112895f157a3c044a744a18b5e258c18b897317b603545d28c350d9a36ec06a89090142027c04a88c30b0a12442d485970b36127c25080bf02de371c099894d01be042c4ab84db0a3e1ab41018225129e0d9c1224ba58142027c5d24dc1827604e405b810497b730d46dd8be88b5f0c5c4b98909014a027c46184cd186a36ec6e086b10dbe253c4bd8bdb0b5e16ac3e2849f0f0a16342c5874909de12bc242887f0d1207b43fb4bdb862e370406a897312f61b7c4a786b1186a36ec05280a1013e2f6c4a681331e92255c07280e31e8a1214277849f1c113d1605f8f450b353d2604f80a10272020c04080851e8f0d946ba4bdb81aa25cc61a8dbb014a027c06f80dd01b2255c5ed8f4709dd2f6e3518bdb06913d1e4bd86b1090a1f14484809511861d2c3a48a951b561a1438f8bad13053d16484809511861e142c587c50d121d2c3a481ed152d3706052809f00ce13d427b847d093536ee05280a10c62196c4b74ba5869604e45d2894c862f3d146e083170c0e2eb44b78dbb13053d162e4831712dd370618b896f0c620c5c4b785c91b813d0e3008c629b83020c04080850b0a16a46088b930bfa318a6ddc631121202544618c830f4e2f3c6dd8b310e561ca43ab8dc110350c5e05280a1175a260c32d86b50d1e167c48480a5013e025404286070f4e1c3438a89770b8616142cc8597062e1214248873912c63d0c2774e6989ea39a427b4f43899612043814f4180fe214410a4c958146028464a4f3f880e3cfc0bb8aa49e7f01b42038361063e0d041ce839f03ce05d40fe824b08bd3cf61d689dc87b30f645544f3b87960e7279cc70f0ddd3cde2ea8be091df0d1447783429e6b006c0684f33850e1c22798c3c7079201ca797c80311613cb631887c50b5215442574abf8df60ad455f8ac09e57107c3b287d89e530b046d84f278f4e1eac39283b110192e5e3878b969e4b14ec0c280729e4705d40ae4f2182ea056a78fc2230d512f163948bc49e3b12dc3564f1b882e1f4a78cc7dd0ed210543e84f1792ae00540098017121d3c563e38b351dbe0b0c54a4f139436281c63289f096d317545b44f118052009c3464f0f84760c3c3fd4b7387f22a8c5b98330915b253400a8017002622b22b6c56d0c120e1a786c1b50c1a192a781c73b13a5396e179881a9c1f11ac707400d801a396a4b5c00d12d536560068d949a9700346a54d97801a365a68dc00d1a3502260068088810f0034043403f801a00fa045c00d0115010600680408b6f00342db4043801a010a497c00d125d2b060068ac0962b003458a4ac5801a2b12039c00d00e52aa60068aa89da71b7c3564e93854e0a22743c00d1d0d393e2a28e4e9d0f1ce43a1892f114932de0ec8216923718ec1f987ca870f18c432443178f561f143e38e8b03361e1c05683870d2a1a5c2a781db05960ca403f831691f72bf446fc4a911a713f423d48cb8b5a153c2d5402d95da246c01648c581ba16ac0c8811086cf07c4016c1ed156900ae1b48407192500861b483468023037c088400f81fe0d0a006c02b0022003c006802111a600b41b3836511e61764456402180560044007800d005a008478188ca917b1d84749457784063c02010ccb71e1a0044007800d005a00ac469836711e60d8c44d86cf06c2237c462802112063b4c1da8e87117a15dc743800d001e00443d389028aef182c3098abd112615dc62788fa8aef231401085771cc2151c64748bd9d0e234c769800d001e0044481802d00560d8446f83b51e1a0d9c479836311361b3c46288bd00422e6c2488b690cd619a46b980c10f4e147c55a4e87801a003c0088e8712053b4e008800f001a3b4a786c011001e0034016802b11a60d8446f8cb712063c2e3958f0987661ea2783c1a302053c1606a83489e07) (q (ReplayFast.packedGroup 6 0x2f6c2f8897f0bce259c5d6898300ca257c2f78963165e11040418081010a028c30a897b021a17dc4ab880f012a256c3fa8d7492131f24461c1970b5502564618095157a242469c8e2d0f9218ec54a480f9a8e254c4ad87f5880e32522fbc6d3165e242404a88c3190233d454a8abd0e4e1ea4246c29d1b0504360418081010a0432051c063130e042c5ed85e712ce123431c863b014625ea269c7391889028e03189870216179c4b3894d088201944af8bad13062424051809511861e9c3d582a1074e3a7c406881919ea38b44ab895b080e23aa246cbad130625340858bdb0bce259c03189870882242404a88c312f62cb43d387ab0f8a1f242d582a11d3e1d2c0cb881a88832eb44c1861308821e9a243c967186a179c32d4441975a260c392897a80cb2eb44c1810b17b616f42f385ef12ce258c2c2809f062e019204fc3b50c2a1eaa032c10b17b6179c4b385bd0b0a018c4c38bad13062cbc0328909012a230c04f8f0b157a20647b087c70e9625ea04fc09f02162f6c2f789630bce259c2de8063130e2fbc4bf8065175a260c0838641012a230c4028839112220340dd83b306fa0d641a8894f0092255c220897319260f844bd82f30bed110636084a70f5213643938ef486fb0ecc3d4829b0889027e0858bdb0bce259c2c285ef12c616f4031898717de25fc0328bad1306041c3208909012a230c1a58b2f013e0fbc3e38ea112a60dd44a786d9062e0df454a8819157a0bbc2fb437d812a230c1748d89088610f414e880e862f184c2468596813f042c0418081010a3d1c4ab406580c6261c1f987c900c6261c085863b1775018e0858107175a260c05280a11c5e1f8c3ef897b12be25fc4a68bbb0b0a018c30386150c26196c2f789630da601944b9809f17d216b4465849f062e066c0c8837d05ea253c2438203044a255c1a8833686fb0df422084430fea1f6218bc7c1175a260c32084d30c7e0df444f87d907c217da04fce2f129a2eb44c1810b17761f7c4bf897b00c6184c30a85850fc6257c0838641012a230c04f87391b7a1f641f0831709a62bdc400883f0376110422187f5875a0d444ad841d12ad17de5d689830c8202544618839101a06ec1d9844089a7242404a88c307070bb472d431787c203940c68957083a256c1d68f490f51027e03289731c5e25345d6898302162eec3ef897f12f602840318607014a196c2f789630da6184c30a85850fc6257c3e081070c8202544618067101a2044400889f101220fc04f85a9093e129418b80e5032e06344ab838305ea253c1128487983e1aba1c1c77d0f4a110218bcbad13061904484809503762064176837d0efa1f643d283e10881027e36981990b4e18fc2b284d91cca0122033c72705e61df2032ce2f129a2eb44c1810b17761f7c4bf897b0142018c30380a50cb617bc4b186d30b0a1f8c4af87c10c82242446184a7173a16b40cc80670d2a0194338866f0b36134c054854500161fd2032c4a70da616142d680d50c26185448480951186121c032895701c632f43f98af71019019e48480951b7a1d1c4bb40658102020c0428c630c0e01944a782f506b2019c7a3834280cf0f8460040658142027c1b78131172201940338a790c01018e717810b177616144a687df12fe1f8c4af897b175a260c54784850706018c2fb897280c7018c4ab8be1129e0c5c36f8dba97c3018c4ab85850142027c36a82f50b3202fc099813b06fa035419e8b6b0b590e0e08583831777259c2f38bda951f2f7c4a6c5bd17b517de050809f0b8630445eb85ad017e035409943838bde258c2c285bd17c1042e0858e2e84731e3c6ba410b8102020c0428d7517d6253411c835b06aa257c085895684731e545d689831882184c30a8607177616144a685c50b3e190448480a501420254461838312ae037c5f285ad1196196c2fb84cd151e1e9475e83b300c2203440888a71cc61e1c78784a9047201e41f5863f160a0cda11cc0951212230c4068e63061e20544288abd1cb22a5419b81ab0472085a75ec0df11961904484809512be1f8c4bd89871ed63af414c8cf5103a200c4098809112e20fc2b881bd0f06045436a804c99eb1d2c67a4ebd921202544618061157a225c54a85710e963ca43bf4a8f975a260c3d48bad18ae260a4bbc8030feb229c31f438397762eb44c1894d0b8a1e5462085850216257c3fa8787151e232c59780d5130e25ec75e8f650f5210f4222871107c23d9c08489770686166c1c184851ec53d9646580d51b7a1e944a9877f1eca15142d44f6787c20d0c1b189529d7b0bd44a78ca3086210ec21f83ad12a6256c1b18b91883a0d0a547cbbb175a260c4a685c50216257c3ca8c410c26185430385850b3e0294050809511862e444bd865b0bee133457b8abd100e2a3c06e81ab0b5604540cd8c4700992bde1d98af6951f1f045d689830c82242404a889311422a542b8863f05da16a424f8ebd1cca1e044a786b10d762a3c4b94ebd8e720b3c3ec8c01887a10746004b91975a042c3ca87ea82171e545d689831882184c30a8bbb0b0a25342e2859f0c82242404a88c30fc625ec4c3810b165e17dc2668b911ece1d2c7b58a9510322af444887271d7a1ea47b6c2990f053dae06e863b0b553d9e5d689830c821f1431d8f671ed31c9c3d482990ef93d9e48480951186018455e8897152a) (ReplayFast.packedGroup 6 0x37ea729c04f0be9381e100879298d32a9c4e64c398cce1e2a5ccc417082a35d23f3c58517711e863338b9a84031e3c10089d48f3303ec04347978c162e622f6c3fb1eb917a67ac89c68bcb18044e6436d84762b62100c78f0f1a276438f836d139608044e884cf13b6394c2f48c69139108061008f890f4108062f2878f06da272c3c689d913a2133c4ed8e530f9e1e6410045e58f1e0db44e58c3913a6381c3d086071f0a17944e68f810c0117963c78c3913a61e344ec86070c163e144e789cd0a1a141c28785e486db1e3c3c689d91872274c2cf85850f42181c3058f85139e273428685070a1e18047c08f9913b6133c4e887970db617b47c486a7093e3df44e387e706da38f44c585c50b593df63c7878d13b21c7c3d08607139a30e44e98f850c023e047be4f898f1e3e644ed8f850f1a27644e68c3913a6181c3008f81138a143439c8f931f1235d47cb8aa313851e5e30084c70afe1e5c35685e51c5e067432f87990cb53e663c7878d13b2182c4e787df0f9e3e243e947a18f1e1e341bdcc0313b10db63f387a106da0dec4e180df13153c861fc830d06711e7607680868bcb18042bf87970d4e131c2f285b50cb6068c05d8f208f2f1e743cb86589f2f1e3c61c89d30c0e3e144e686010a1e068c0aa8c87010d3e5607389c49f271d843b289d113b63e4626789d49f1f08845c64bf997f2272261cc78f187227527c6c21f04c93e2e07d815501793e26171878f0c0e3e144e6855d1f0f18040d28d749bd72e5c4e44c398f1e1e344ec8c390e723e1a2f4c5e91bd530e63c7878d13b230e44e884cf13b61f3c3ef89cf1ba7182c5d14c398f1e1e344ec86671f12276c3e787d90fbe1e5c4e786a71872374c4e44f898f1e1e344ec873d1f0f2b9427c8ba31f0b1e3c3038f838bfa27327c0c06302b205440ab850d0a0e143c6ba807311660a0c7c0870505c6342c159839c9f03018c287850702a205640398abf01113dfe38289d29efb3d644e24f75894e1adc5ac4f73974e274a75ec9c5061a270a72dc52d0a2137ae55082009ba71e3c3c689d90c161aa425d84bd05be2dcc4e58421084a16142df89c513861e7e1868e8a8f37069c21343df8c0a17f40bd815a84031e343c785b30b6a3ddc3cb8f751ec23dac72d855b0146120427b83df0fb2069c5a3879f12d60b6c16a879b01e2013c2db81e9040201c415a8f730a211e6e03185b30902156c2da8f770f361e5c3c6878f1bd60144608801904c218040ff852d0fc301b431643df8f1a16cc2da8f771eea396c240855b0fc23af43c787cd07be068c30086071ba53dee38f8a0287bf25ac3b282dd0a2201bc038852d07be18041ce8f798176056a7bbc0630fa639443e74f758f1e27327b9c7d90e0a069c16d896a9ee32894612c6c90922173c6124f6f8d6e1acc514496b80c6004c4b54c4b8cca312a781c9d51e062742795c60b148137ae031896b0b6e04043cf8dea9cb7018c2da87970fc23af43c6878f1ec23dac30285fd034602ec0bd8d090c5a056c29d8e5b1e5613dc25c84b51ede25aa795cebd0f1e3dc452e8c691451396e03189471cb63ccc795855f002e16da7b8c9d1187627227b7c03d083e0a041ce4f6b9eca18142fe817b1ecf14cc3164f658aaa14a42c04f638b7e1acc253849118493d865c986050bfa05ec29b862c9eab03d42da4f4984420d027a3c063050a2b0279cc6651dcd3cbe21187d09e1f1d8c3e747d18eca1f42783c2e30edd3bfe25c85b29d7b1e343c789d89d2f12a460c4e9380c6005400b8013120539f62658e6d89e613d4298849a9ca71f7c72987d29cb71c3438189469ca7018c2f285b50f9e16cc728c1a715c51e7e031842508462d1c00a8017002616dc4b5879f0689393e02782689c5f0b845b94be181fe16d25b9c06317c1169635c85a496430c345b9476d869e3d523b5c6e9164118a63b580910ed9189e313806f0c5134a66988d289be71e1c7874ddf8d922ec261cc6c918710d9e01383669b771b0c56f4da1807639b26ccc5c51dfd355604c8df29a9723c46aa45498cce3ce2239c4730a91344e36c8d1297a319b45e84ce78d72377a5cbc667172d325604e8e4e98af00ec7284c418eba1aba61ac3691d2d307e16c8da08147156c0514c1d83ca3a4a608c0bb1ca5300603180150026005c4524bef80c60054009801712252df65be8be497d702ec7834be580c6004c00b8015125d2d1e0318b4697c300546a54bdb94ee110451e4bcd988a0d025ddc3f9166d2ed60d78bb4975b1af473e4b9d8c622f725c8c41d06812d0e07b836506892a3e39d877a94f3006c0ad4987957a393a4c1c63516c125fe14e8299048508fe6c1823f09b5236e0f281fc8777236c1dd497b968613ba4b9c1eb0b3a02fc18f496f850e1c124b3cca508d1258e10e834092bf0f8c5e642c1887e111416082f892b710343e8495799ce165a4a9c7dd084d253e42281f2814319ac050494d9e5e1d6a042c4131719020e387877c81031b1c60e40638106020404280631ae9203e3ab87c70596325a3fac29d1035018e031896f0f22260c62b8b9e8bef149c29086508be30a6417c44878c6e0fcc3e444418b7e3662086c7231019042e39e8c8e814b09a413381e303fd028e24084c881430744343409582d610fa032c01902b5018e031810b014a02842c2848680c7253403189870216))) (q (ReplayFast.packedGroup 6 0x2b12575c06315d50146031805080a7018c0294ae380c62b8a039c06300e52aa60318aa89f8f0a847574fc58b0e162456c4fc380c60e741cf827f02a201ca7e0c4bb0d553efe0318b730026005c00a80430d553ef633286b50d09305e2e58c16828320440a0881c9d23199c7484fbb856607fa7dcc06304be2bec0294fb786de35126e5c063002e372a7daca7107de285a0b2c35102c93cc60318f309f670adc15a831e9f63110431885850b92182c5e787a70b2e16643258c830f921eac2928109059e0a846e24faf87c605927d6c06315521c127d5c5b30b7617ac0804dcd80c6005c6e64e5180c60d143568e510d513ea62ae8fa78c0a16ec2fe8fa582f62daa7d1c0b702013e8620f839d05ba1f627cfc2e1045d3e766f988109f370fbc3e54f978e121c0c16e82889f27018c00a8013002e22327c5c3e31f0f0d4460c4f8385b60a227bfc61d0c01142e00e850b05153de6031850700e618740a1c14b0c0102d655e87f70186050c05a4afb8dbe2bea780c0fd069136ce0468091098e355e00d81029a6f1da43ec4b6b83463de2269c4d316d604fc4ed83e1139a14347804b6b9c0e134c09f89db07c22dac4e68d370abe1c0c2fe89d30c3600bc4e789d1166213144e54d3796d604fc4ed8d37139627546ab87390e7a1c0c4e94d57939a381c09f89db07c21f2c7c186310c36273a69bc9cd16d6381c269808f027e276c1f08b830c0a0e6c3848f0096d7273470387bb0bf9137e38889d289a708043c9806316d61c346ab8b67139608044eb84d31392175409f89db07c2124426f859d0f8e02fc39c89cd1a6e35d40d381a515063e2c2dd86050a5a2b1424085111af622ca69bc13f13b60f8426989c90f8e1ce45b5870d1a6d137e5b5870d1aae04fc4ed83e112a2234448a8607139a2a0c6ba82bb05c60b6c26f87051ace274c3e387510f9218dc54a4b6b9aae08044eb84d31392175409f89db07c21b342488b9b12ae199430387c70f9227444e687390c862a0c6218b4716d5355e100879300c6355c4e689cf09a6272410089d70c362a0c3668d83173635d45a381eb0cce199417182db03d2274c4e886010e0a1c2c3578aa90902053c4594d57939a273c26989c90e1a381c30d8a831aea0b8c69bc2db0e0a274c5cb89d4988717543668c4289bf1c3438c8f7e89a7137c69b89cb09a62d9c4e7813f13b6273410089d71f0e18040d28d7505b61e4c6d987af00c61c3432c865d0ac605d44ea8aa90d8e355c4e94db3827e276c1f08db31efd3e1e10089cd0c361e4a26fc4df09a704fc26989da89bf08043c98d3713962d9c4e7813f13b60f844e6861b09be36cc4e9870505b63e1a26fc13f13b60f8426f8f0193a636ce6d987c689bf018c3d78aa913aa04fc4ed83e11a6e272c4e68b67139e186c3e3874313a218040d28175168e197c26f86ae9d2f05441d14b67827e2d9c4ed4d379a6e178c4e78e9700c608044eb813f13b60f84468891505760b8c16f82db1b5a274401789d30e0a1c343c986b515da2aa44ea81610e861f2c3be877b0c6e0a5c68c4e979aea069c2dd849f097a274409f89db16b6275269bce971a6e35d274bc2e305be36b44e8813f13b62754671cce316b534de0d385b498d303dc5ba4ac786aa270a541c1a50c01207e69b80c68bcb013c12f413f8402275c70385e513a21ad440f8f9913862e644e38a8318d22b1c4e987cf0fb6273c4ea813f1e061c3c2b3877a98d3207c7cc89c30402275c5418f97158f08044eb85e513a21ad440f8f99138619941f0895111a2245439c82e30d2a35d424f81a708423c042dd89c513960c342c28afd1d2d207e2f2820113ae14fc56389c7103e31a409fc9d513a22544468891513a63c0c09f4c699c0e3e6c3e787b118d1207e10089d70bca274470389d51f361f3c3d88ac7138e270c20e89c51f26199435a873b0e1e207a7cdcac7138e275429f85e513a2199410089d70d6a254446889150e721d8c4e9870f027e270c20e89c5103f0204378826f04da09c440f4f018b7a170c2d989ca903f323c64b81f3042a207c421413f8e1e199435a8dbb176e124c248848b15da1df465e8695052e0bb40f98843109221f440c8d5f0fe6205425680e5027e0c4406180b4958f381c4ea853f0bca2744332820113ae1ad446889150fba104c20687cf1386271439c876313a61c3c186823b0f161c5c5db85490de211bc23682711a45179670385e5138e1f7420b84150f9e1d9c6ba45e58402275c4ea86c70d1e0f8446889151e023e644e183510bca1ce4171875d1aea274c21086670e1e2edc4e28c8f0efa122c59b82ed047602845634f99884a108c6ba45e59c0e27547808f9713a6199c10089d70f9e1f6c4e785d10f621b1c1f08951122a020438b8bb7172e122c4e485e51aea2d1c21186a90d5e270c36f84bd06a2269c4e5823b1d420d9a7cbce070f9e1ec43d7870505b635d42f2c1a50bc93c0670389d507c21d9c3e787af0fb6273c78089d319f22732780c20113ae1b1c29f842f12a2234448a8081172e1c3c4e484bb0d4e1abc36f82031a42269c17a8f01191e07b42218741035e19e27c9cc6913a53e26106821103e53e161d982f308793e061da80950f5938ae2b58e2a9efb20344088819108e343474d4dfb839219820b2c3ad061a2c947ac8d47166e0e4c1c8852702ca1c4440688d703b2) (q (ReplayFast.packedGroup 6 0x45065098f51136d446e009814f2235089e1138348a27f294455c8a4ea27b01b40a78089051144ee698896ca273182c519513788c211941bc8caaa26b1a2434287231fe73fcc0f95133942e0f8c4f651318b3605bc2cb512f81c6368205bc0b7007d44b63058a4ea2571c0c16e8708a237446c03951299df21d0c4f691279286280a77cc9ff128627a2709c0131df130367098c0c9df33a4c60080151df23ffa892c2790112448e10d81e8a2431c7c7de511f83ea07a287fc08d0ee643fa88ec08d0ee5446e3b2911984f21c1288bc155010d42f65398a5f217a29b2850d0a121d9445685887c4a14308841a0834906de4282889c7eb0cbe06740e55111899e27b2887c4cf142d44364fa83ef13b92b361fc8acca2173f4c38250ff8296055487f8072a2132e4c3815107829e1802882c20d2075440e5068bcf142144064e289c306660f8c4e350ff9af6021a87ec343068200fc113896aa1f71e447ca50f9845a0d2287bca550ba6268287aca0707f227c2879cb6b04a543c650383e9143543be009815aa1db2dcc4b58348a1d714dc2fe50e78f562e8c63550b1a1621d0c39e8a5aa16329743a68a64873742c486d839b21ce416c29b8607090a1ac424e86db0f1a42ba874c2db05aa0ae2873d0b121b6439c1cdc47f0e120e6c30250e7a0b614dc24e84e721b611f430384850d6243962d98e0ba0aa42cc5338e0b14d942be62f90aea1c7317c84950e184fe1c22606ca71181a29da86fcc110b7143762d98ae30f9d436e018905aa1b341f413f87050e1214343b950d7834e25aa86ac27f0571434e39d8be2a1a3275c85989caa19f0d4c56650ad8036143c85650cd8c3a01ca865c58514793dce7b989d4a177023c85d50c993f2037c4c750c785c61f3a862ca7b01ce41a42cb50c383d20222860c5d90b8626526fdc7e31bf5341613e8d05002942fe0d381a5017a021a85ec665181942ee048842ca1731abc62f50b7a1061e9a858d05b172642c401850b5947a29cc859c5850b86165a858c01b215b42b430250afa1061e9c56e50ad82f606940ad50ab8736180a854caa70025423653a8a73211a297a6dacdb513b5428e2da90a30b65429e4ff8743140523266e188c8a14b024421350a381fa12fc02150a18176040a84fc013003d42761068ab8a13728045028bb714054266534866715b9425e0f5825ea12b02e4543509395ba251c342505fa0be29ca848c0bb18222a1c09d508f928e1ea2846c4cf14d9422e2ea8a2689cb1394298849ca11307e415c5083928e420a843c28103d1421620f84210029420e534870f14dd42065358bb714e141fe3e487c720c61d0c832507d85c60b6c382507b9eb2287283cc1a50bfd41de2128423002941d62678a02950f05dc0ad45c7950e28ac51d85c714a941ce0fb81e8a0e31c443be417d826e04e40be80d2a0df161451c506d94e629bc53489bf13e2298439d866d1b753f962098fe4a0d7161451b50698b0a27e226ec4e709ba16ca833ca77147a18c452b5065949e18c451a506394e228e43188a52a0c329742538a2895bb29bc56e8a68a0bf29b45338c3114a9417651d863114a9416e5c985fca0b329bc5399057810229a282aca3b14722edc51b5053a0a616fc2e28998a0a728cc2e98994a0a317f4827c55d0f9d41363058a10a09341244eb504b94de2edc534504993aa2edc4e943cf879e01ca823cad90661411639490438542206a820cf311d2d40fe16f842aa07b068c05d8104a0771ad464b43f787ea0fdc54a50398e7619b435d86949fff00547ff50378e3e1a1a81ac79113b540ce24a84f1206314a42414f8d83ee3e32817c3150f1540b607d85baa0571b4c17a8bcaa05307ec18f502781ea25aa812c8790809408e1ac8d48a0430b7c117501f972613c280ec4250fb1406e19f86aea0333e643e9501781ee0dac1a3501584420d22809c423084a005a805c36f2015404636f8fc0a01f0c0c12f500d884a03e41a44fc18ece3f02805c42501e60d1a804c5d90baa264a77dc4251df531f62628c7d0832106c5f25007836e29627f6c4c50822103c7f6500589861aba801c36916354006203839e9fff004c00b88ba9ffb3b341778248848306c41204ffb81fa16ea7fcc3b115753fde2088b4706c2103c4b583449fdb00547f64ff58ec21d7c4b54ff3908e20427f8c50f1f2d3fbe1b18c929fdb130c262801300853fae00b8013002a245a6cbc22d1b2d363659283930c0e3632049c4d70126136a184c26704ca0ab41844fe986c63d227f3c7670ed225aa7f2c7f10f9d3f8e16983069d7f1d4c75f4fe186d62d4a219c5c90c62182c3d5843316613f7e2f78b4301ee35146388b75168d0f4e1e983d100e53f7630085fd02a2141c0394fdb879a33ba7eccfd913220d444c64fd986b60d544ef4ab5933a0d6c50a439587320e54189831507620ebc55a4fd794721d0c51a4fd585ea08620b2c3e302c93f4e141801487870f0c1e080729fa30f3c1e680729f9f101c1a04fcd93620d645064b958f8e2cd45ca4f4585423d12766c29d1d993f2e1a6830f040a3a3a7e4c39b1f050f6635a86cf136d018e03183d8957f018c55f4f2580c63c925c4c06317110036031800c9b2b018c6ca4d9780c6365a68dc0631a35005603180148027018c009401780c6005a63ec06318f92b060318ac0962b018c58a4ac580c6) (ReplayFast.packedGroup 6 0x3f0c7ed83cea43f1b5c69c45698c2a15a2900cddd2401487689d85d112d9486e6ee8eeaa43306dc2ef85f70ca214747de52179fb62b12314c4930c2618a290ac6350c6e174430588191b8a1eac4488169242715cc32851df86c212e425a8ff723bd484631a8637152a2af430883b50f55483e7988fc2a16b124c85a920d8a4e1a12905c6190a7902561da80950f5537763948ddd1f79482601d80390d31481e33291f9101e2c1c3e1819b192e1a5401c854f23fe1ffa902cac51fb9480e283853c9af314943d34bfb80c22af444b8a950ae63b7c32742e58d6212145fd82e491b72af41dd8d79152921e615388da81632fa42e18ee70b0a065c05885a9065601fc6d088790626100a900c5d1173e182c6418ddb1f8e1eaa775c09f1dd547fe31d85c3152a2af48fdc61523f547f631b8678a3f73a7c3d551f989261ca434251f78a9611b25d7c791137d1d363a6903b17a200bc5d7854f07e2066c03f881d10a2220410a847503b61e2a72cce910ed62e8c5de8bd1101e00bc14e852302e2396223ac54f0b4211d425651f586c20d020e5c19d02ea072a8f9c407073947c65d190e515c947be7fb8342a3db17544fb51eb86b20d6c4c451e994ca29446a0877aa2d345a44e251e3a3c617f28f3c9ed1352408c4ef51e594062a8c4f651e389f21bba8f0c6150c2620328efc93721f9477655189eea3b703bc01f51d98cde1a5260dcc1b229316ec27185b4983703f407f8c1b007d326e28683de98370f7c28691488b97172c2538c1b1935475e043891301120d848b045759006225c2ba51d583324752708c20b1c2147560c881148aeb135c26c851d0ae9474e4d5835313b947461e19000a31f1bfc1d1518d8f921f148c787432319473e85887c695630f0455844798dea1bc423c866d09f625c469f51cd8fd211a2889c7eb0cb217bc88951a1a34229d28e5ca2d2393182c51151c7884235d23f0c7e10bf9471651684a71479470e20d84190029470628784830e06157c8bf447f82b211fc56a51bf896a120a8dec1c90cb5467e30085fd02a2140c0395171989217f28b7c49f17fd43963038f4ca1c7056456a8e67073e181461f81850a5a18b286dc26b073943460ab90cd9cce00341cf50c58cbe13a432e4a9d953a022a6e5c0131b95305e2c28c16a17b30fc7ee505b8692243a668d07d19a130fe30c90cc9533028c2dd47e18a12022a36dc509002d198603887e0892f17448cf447f8c0a14b4798839f07460b6c145439787660e5a1cdc3b31e8a1ea2154d05b0a6e0b9436d82e520b614dc303839b090a1ac41548cc3093a1374705447d802e055c30242a985ca416c1548537093a1b7c30d849721b611f4310847f0c0a2dac2dd90c4892f416c1548ac50a6e181c24286b1092e2e4c24e90e109ce4392154d05b0a6e181c1cd84971532436c00d847f0c0a05ec5b5815b00e606742dd8c3f156e0aa4152848509ca12747b090b509ce198486887eb08be0dcc8608c03237930fe29b849708fe18140bd8b6b0b76181c61f50af8e521e9a61fc4850d62382a54cd05b0a6e125c30384851726127427385b31ec242d430e807321c242da3efc5b30bce30fa172c7df0f1a416c3ef839b15320b92314d0b314690b965c9905b0a6e126c3ef86050c42006c24e84e7092e181c24286b105ca16cc0ad808f22fe382a172cb9320b614dc24d87df0c0a2b14272849707360f3487081570dca18a42b0801705fe0b923efc39b215e438c3ef8f60a15f416c29b849b0036127427384e51726125c303839b090a1ac47b086050c3a438c8dd90af02b6067433087e3216a45bc85e50e3a0b614dc24d8f610c3a2e4c302801b090a42bc0ad808f22fe1ac487150afa0b614dc7b0861d00e62e4c30384850d6243848574ccb999636728b7d171164a45ba8ded06f0b2d46ee3e991b98ca616ca8dbcba7116d46d650d8a6114d22ebc4f846db8db612728d9c56f145946c61e183a0a35f175451250c58c0e12143c890c4a35b182c4f351ab8c1629428d4c39d05a211828d3c9d5234b2f744e951a385b20b7435751a193de0fbc50c519f8baa288a172c27705ca0ae2545ca8b233b0d441a989aca3370a941ce519984ee0e728cbc9eb07de28528cac1570749464e1d3908ea10f421c114801485cb0934172519194de1cf453b518f9f6a27b28c6ca1307de27a27a8ca65142a3d444dc518b850e0e928c4ca7b2126199c7745187979e28da8c2c59d02da1eaa8c1c1570bfd4606843821b1c25421e8438014a2ff1c0c8958772a2fb022404580871c2545ee1168340980b44ac5538c04a2f3284c1f189e8a2ef44e451e517594de182c529512da25a29823efc7df0fa545ce3a18c20a2e342cc4fc516fa1662832613ca61147a29bc52b8c27145945b6079896aa2d735646c087c4a2d330844e3516781be34f28b2c1971529458e0b584449dd329a451b8ee914a145865b9896b068d457e6cf859aa2bb02ec01f44df89be27526cecd9d1411456e503860b13f945664ff83e914251a8e35185baa2af0fbc4fa5155a0ba29d28a9c7111eb145460d185baa29f068c2ff514da2521f128a5c27906020ae2566c30d06a62b328a4cfd32185451e7e981e8a28b00fc0208020a28727f431889f89b03360450b50ff954e43fc30050c38e0a38bc861877285371e0414d877aa183430451d85c51341))))) (q (q (q (ReplayFast.packedGroup 6 0x2c413d8a7714c629c459986650e3e24144c286e5046a1ac450e8d9f23f218a63d4809f0f160ecc40881d5108e07ca13dc0b114ee298c5388b330cca1ac4606871f129224144c2827b085e47e42b9c7a90f4e0a7430a8eaf24d6203213dc6e3016229dc538871f0fd6312488940b18d621b8c266908d016209ec2b9862914c2419c5874629899e486a2b9c97911f224f45378a5d14a6418c51c86650b92377464192532466203c5fd427b8dca1b8c846827b016215cc31489d48c872c3c530462993b2133c4e845738ae618a4587921a8c5329bc529842f14ba24f447c8979240115ce26686b10c5215cc5e68a61149e1c7c31a86371806190c30786110f061dec3d482c30532352a5e6c3710b3e133411a86b10e86133c48089451302295c4d186350c6e35c45ad8b5504062f344f88665197a084c6d7881d00b6220489a8bf1891612b22b9c97911f224f45378a5d14a6267c33286350c6e177c6ee9253101e2064448880d0ae618447444629885e013c314921a930f133c52946298cca17ac266862905ca2d6c7b58bf08c531ac452e8a53101e29743328a6f127a23e44bc81070d6237749299214816302c431489d0926f14547e146298dca09ec05886e3211a298452e871f130e24dc51a86b10f4e1ea43e287c902e21d2c3a48e37133628d4478893512e218a45f4819701b2352c54a8dab24a538de1b881c90bde013c7228138926f27445308a5d06e21e9c3e28e370f92181c1f085fd172624da4c3ca6114ba190426686b11cb228d431c8971126a18ec478871f0f4e1ea44c3874b1032224431491ff1e8315c47b64e5994c2297438f88f1126a25c435887a70f52261c72c89d0930f05c43be877b0f8e0a64794851f130d39661b88a6114ba1c7c3d483a70f4e181c3588f570bc6167c49a89710c8242c43a58aa70ffe18040c481990322300472c899b1e82477c4f44f418bb20d5473981110f0e16543424e5986060724027813b08be102484a40b1816239648da421b8436403a72cc0b114de1d0c4c089451202199437186e5046a2d6c5aa849f0a9e32c493985850c7612a41b68e1d8f8e1e2c16581db1e812a1e45f825e816309ec84686e30dca2a1c332842f0d620b9440787c5222a1f245b0873907c202c449b922d06d2387489440b1899e24f447c89790cca02c493949378e72178c9168e1d225216cc49b89630085387668d90e322f92a1e26788f912f21994320827b211a1b8c37286b11cb2377453282e5101e387454387929c3b19943e39253240d2a1e267893d11f225e433287390eaa1f0c543927324a647fa543c93d12f219042cf85e3245a1ffc0c481991dbe3874543899f06aa477c4f64a878bc60dc40e4804f1fbe2dfc09d89ed01e202dc0fb918114062a1c7908b230406451a8c0cae90a1a460270ec19911f225e4266823524ee267c2ec91d50222494c02680c51c3949de2f183710392013c7ef8b7f027627b405b8d3d066e07dc5018203244f0a1c0f44f918c1e1e9a13dc6e5211a09ec3c98f9124372974530920fa25a300a7c8c6b11f2229bc50d8b55040629bc3a187c707c20fbc4f8836306813e46267897911f224f450b8a53244e2d847c851b5961e29ba7c8cb070cca1f143e48d810e861d5c4bc8a6f24a6486a13dc27b13a209ec7c889d884f719043f5908d0dc61334358827b14ba29845098c030c0e184c889871f11e224d44b88a350b0a170c5978f0b0f5239843bd87830e9610c48ff87c884f709ec3f5908d0dc619943588b07241244942678ddd101e25e45018a1722d6375c6108b250eaa181c8ff911324e544965378a1b22e6281a889c5e30cb213842d9427b8fd6423437186e524ee49e493991b515aa17f4300815102ae444c2be857b00e64494398827b0a220bfc36d51259ea6449470951b58c0e186461f8ea91e6202fc18f8363241e420c3d391b4a41f3cc4907827f0746055c2fd8ac3125549e633286b10bc649d42d9849f09c21a545ad8659216229bc3038c3f241e1e9c38690d8a4ef07ec0fb8c3f233e2b548be52758c3215f432c52739472133c51e5137878a102489b839ea4e31624063526fa05e203247dc6650f160c4c18a91f90c2a2034443926b0fe61dac47d502f9abe40bc3f9526d893e2d5a935c48b0b1e1e2c934c31506261fca909c80d157a206444981af2425499e74b815124cb0b6c1cf51dfa3be16ca72ec0171cb9498e1b881fb04bd0b1616286f8a4c31e444e9525f895a11d42459130a4bb0da44b189372289496e50f8631144549663c889caa4af200c4428474a4ab1e444e442c182d60b02929c72b0d0e0a743d452519746296a6a6cd4d1389493e5e28785062d487e6eb921ea15f183c857524d84fe3d0c92488f284f72b5403883c703f60ae413d82772499201e40388930092024a926c6010bfa055c36d924b811614427f8c01d1fe149260fa827d0571491e1bc81c908d149162878922a48727fc920cb25142548fe305890aa47b41042838708a08341040394c998e72326291dc739040640ea91ccf59143148de3c889d6a46b3ccc65a850707853bae1f88eeaa4671d542558694a463106c20c8dcaa45f2c94502508984fa4222916c50f237d48ae1e18fc2a4530ca43c552279bba3c2c4079210a44b0c546d040998132026c22152238f2227426e6c0131b9948862a18694879f) (ReplayFast.packedGroup 6 0x1ed4182846084f709ec0a18a6d02ce299c52f87431c8909ee0a18a6d02ce299c52f86e50dc602c4006813306f2187c5628b15060a09ec387804f0d6217ac57681eb0572097c6a8828385b2079c1194167801a02c40a18a5f02ce1b8c099905d161e29b20b3c6e50dc602c40068379009e17ac0b386e50dc602c45fd800d0266050c52f82a9050617ac1578a6c850748b42f58a6d0e860de4027861f158a2c541829249249a23cc50280f1026e04e466681bf1646004c61a91dc82872fec0a189d082cf2aa431081c3027605dc300414382863db43a186650dca1b8c058800d02660de402786b105062c1c7188b5516b6080c0b3870f14a228dc3188441246612a43e580d515b60f8401089ea850717ac67141439eda1b9437180b1001a04cc1bc804f17f61ac414185bd09d2139c2f58b550406059c3868143162a187c90141438e861ac45aa8203160e195c0a141678e86329c5764143a406470455387bf0d622d541018b5b0cca48243a18e31160e0de44e7816700e6070c1ed874d02863f4a3a6c1e90e0a09643b982e308bd0f6e0ff825f0606113c3b983cf1d89059e3a18379085e041c14683052492097c45f870507b61dcc25581670c62110415d8d6722ca1f2a32bc379085e041c3038ac5051a1cbc182924904be22fc55b83db02ce273a1edc9171e8627e4551907f13c60f84077834682cf18c42208ea90c96059c69442839eda1b94371804f05061c344bd428385063db437286e30162003409982af809e0aa46028f651ac213ba141cf6d0dca1b8c058800d02660de40278bfb0c3e2b14397830516aa0a0c1018f650b02097c2ac88bf0e0d06060ac808a82f315e48bf41338c361f940e490c4801b1b8c006813302f206042f5827ba0ba44520c0c179026600345338a5f197600bc8aa8d51234105e60998a6d001a299c50c8a5f21621b8c372804f0162186c2f78c21005e28141f091a11c0a06041ce8fd10afa49d43db82a90a7a38dc277413397f627440bc81330d621b9411a86e3099a2fec0068c5f0e9a42c4058827b142228543878a930bd62f3c506427b846a013c85886b1099a1d3481d80391c623084157827b2162013c52883db0bd628dc31884410f9603541f08253232d0f6e1418f650bf90abe30f83db1fa21c3c50041798d621b9411a86e3099a003462f874d216219040bc8a5b0e1e0aba0bcc6e30bde04cc35886e5046a13340068c5f0e9a42c402780b11e9a1c3c50a8283184215f47e88a0082671b943718bfb001a317c099817887b7273c4e9897b0bd62e744e5417993a21ac411a84cd0e9a42c44e982ff0e1e02040f5817885ff134c4e982b3873a06061358ae682671ac437282350dc613340068c5f0e9a42c432081330e1a060452d82af976e1dec3e2851d0a8a15c43778891110e11b20c0c70d0dc61ac43728235099a003462f8f4d0e9904ce058861b001a42c462f86e3099a1b9411a86b10f7e1d340998a5b0e1e478a099c6b10dca08d437184cd17f6003462f874d0bde02c430d804f16b60a0c24f86570c0216cc666813b02660dbc81e400d801a025e5fd89d6801b02c404b87bd001905e63a1804f0d6225ec274877d16aa2d7c657400d83023db404b82ff0dc61b940278bfb016230147b285071fa227445af8dbf055e0f6c0bc800c855f0acc157825e96bf1d0c027836f0506322c2f589f513fa27744fc86311f35060604b80b10f7a1b8c2f78f6d012e0bfc372804f17f602c41548daf1fa227443a18f7f07b607140c08b5f02753dfe3a182af05662d54101825f16bf0dbc5af4f6d97f6275204bc2ff17f602c404b87ef0f7e1c34554816113aa274437282350d6219943a18687004e3ef4718877d0ef62d5414b851d183702847f94a9395261b8a04bc2ff17f602c437186e513aa306c04b870d13a23d3637185ef15271b94027897b8e861ac43bd856305071ac4332874305ca25ea04bc097038a01bc2f7804f0552470455390ff15260a0c1b789d10e86396664589f5167e2772141c139027625ac06480b70506430a549c06f24ce3f0c4b58a930855025e55482a923822a9c602850700e643fc04b82b904f235d260dc6e501622fec17f86e30bde013c45f824d04b6306c0e2813b02ee3dfa60dcaa9154e3eb439c877319a241f41a08b5f9916271217fcbfb01621b8c37286b1158a186c1468e5905fe0f3415789d518360dbc4688db716bd306e027825f13aa36dc6df8a13184227fa17fce590162186c562872f051a188437186e5009e2fec3588e8913aa36dc04b924905720bfc12f836f11a22d7e7188c8b123a27fc4fe89f513ba325c1f78cbd1f36084c5af42ff81623a24562872f0552470430d86e30dca1ac4101804105b208cc60d80ef04a60f8464b90650f95025e397809705fe3eb4384855d0ee53a26562872f0c3e43641e74e598162186c562872f051a18845fd86e50d6222fc126825b05663eb438487390aba17ec3b983a3057641f41a088d123ca322c718891d13fe27f44fa89dd07de32f47cd8b5f96be47f2722cf4d0a9138de27f8503099536be2be920297f71e44058474da16225e449e8a5d142e29943a687c484f71d3465d40b1816209ec5fd4c0d8b5a12a456c833497f729645388eb114ed09ee0588a7714c629c459986b1181a1c7c3328949120a261413d842f179b1e9c291857284f7)) (q (ReplayFast.packedGroup 6 0x3e1c7508009091644d2569d01d08463a4a172ca610d62178c2d985b5093e035434a87390fb20f843de8e93084627c41868c5a84a7003405887e304b6094c6b0425b94ba284c60589fe84a7003405887e307b61b8c3728ad30f9a1ce411a86b1160e15cc3b287390d62199464b82e50d2a080c24f8927179a0d04129900d04b600fc0f4870104fa30fc8a74b078d62178c1de45738cca2c1c26e92090ae52b4e00680b10fc60f6c37282350d621f645698dbe9c8b06840d381389b7f1f643328b0709ba48243038f531c8a2f3421185739b7e38dc38f8b331f7a3d64291895d0ae536fe6df84dc9c8b13743038a829b7f199450189591ef62ccc3d486291f792f367c98bef1cee3d62569c6e3001a178c3de91490b6625ac270842315a6181c26e4ad38c02196c5b581c5182113763d387ab1ef609b638f83ad142d02c637282350d621fc421784dd18be420c5698a6f14c2281c534873b02c2412c38b86ef0de21dec3be854108da09b405882f695a713741ed8ad30e72420c3d3860722ea39144bd44dd8fe20f6c37186e5001a1ac46df87390eca1f3426e8a6f120225144c08a61140e295c7498665192e35c40c4869505ca080c5c689f1179a0c3465e82131f3628f42c284ab09522a5456d80b51d131c8c3438c37852e1df25e6c203093e2e343328cbb245a3e9c8168507010e18b40c181851e9a276226ec6e307b600346df87650f9a1ce43f8842f0dca1ac474484dd1ea63b147bf8f9b186e45d47188665160e1c7c5999209179a3ef261bc6b1186d3e6e30081a322913dfe8ad8f6d9ef61e9a762c013002a39dc91f87a689bb181c39c86b109ba387c61bc7a70cca1c7c64b8c371c6d39de00980151ced137630387650e721ac48a484dd245a25ac07d81a3010e18143808ec50f4d3d361b881f7063d3b1638f8c9713aa080c8394e1d853a3aba6dfc7f107b6003470e8dbe9d13483c52e4e37a0de2ee44f64e1f94063ac44fe4acb8a0e2b2a70ec3db15a71b9400686b115a61f620fac1f503d209449244de589a61f626dfc7d919c7105420b8e9299170c1422f4ad38fe2105420b844f0896005c0098c0116e6005401e801f0cca425c81b43db8dca08d437186b10a7e322c62f908307b613ac569873919c629bc5308a691976412c55c8ae702c242d42a4832108da076410a8daf90a6223a671cc8b07b600343f18d6095a7003437183db0af61f8c645908318be1ac46718a6f14c229a439d854917fe13e45694d61a106317c671cce30bfa13e469487a914260eb44ff4d298f5231ac377873b1a47280c7ac8a1699c7181c87344eb897232c21edcc8b2106317c372800d0d6213ac53d90930052338c6918cbb0f4e1ea48ad9177075e0f6a691c7d90aba18142fe817b21e5338e62f90830f9a3f945af8cbb0f4e45d48968ccd8e7647c265dca07147a1f9c4f844eb8fe2322c8418091011e1b8c372800d229212e47d385b30aba17ac27587d9089e3f942258fab1822006430082330c0e097c3d381eb195f415c5374c8b801a1d8c2868c8b1256329e29d85fc9917143400687630e05315e21090e3010d05d60ce817521dd306e0cc8976983313fc0394c058a5a18125fdc3ad1eb20e443868de496bf28dc50087e713d52c8e189926e9533170c51e46298a460a740b88eaf0b1e18a22a6cba30ed62ef438a8e910052148c1d38171053a0e74406826b110e1bc42a686f695271a64196878a92f746ac53448fb8b7a29ec2d98f770b6922ee2128e928f7b069c0d287bd0c0922ce873915b23561c547ac8dd314211ef68a48a988f6f1f3c006474d883e346c04445e98bd2271232bd13d02b50bfe00982fe89cf28f48bb8a0d164a27e21edc5851c4e44b4305915b12da23ea17fc903111a244c91f8b24855f03c401f42a99f9218120b3c94f10c105863a38c97057e1df20a1c27f02662adc45d40979a4613ea006c00d17f6276a006c00d012d02c643a8864801b2fec4e886b101622fec006816702860584154417986a20fb460c41618dca1b8c0588bfb02ce1c3411a8aa902c2199435889d51b6e25444688179139e1a1c3be8d7116aa0a5c60d417991a2254426686b10c8219943438fbd0efa1dec5ad8493052e150c70f41438e1a181c562861b0e5e274485889d512a2273c4e9814312ae1c5c2a4877d16b644540178e9d08da3ca442a8c5682cf2fec0b38179055342c413dc9d51c8a274a0bcc16718be2fec05886e3099a1b9430f861b13a242c411a817913aa254448a8b5b04f62d520bcd0b11fa20bfc4ea416797f6274415486e302ce05e435886e30dca08d40588bfb0552059c1ed8665099a2c543df91c10fca482415789d50e862d6c5aa8e3104f50abe5538b151f86102c15743db87b605e6283817924050f6e1ed8fd109cd0f6e1ed84e793aa1d0c8b443db9f86436490242af962a1efc7e18cd108962d1c86c801515aa00f41ed41678cca2fec05886e3099a1b9411a86b10c3e2b1430d9209055e2c544ea874316aa2d6c718816704f709ec3e2416784fe2adc0b342af8cca186c9048e8913aa1d0c5aa8b5b1c62353413dc54f139e271431b8e2d1546495c70e4167860a492409988b28287273c2ef898a826709fc7a1400d81621b8c372800d06f204cc0a18a5f14da1d0c0b38a67222a45542f5827b1aa227bc0178aa307c228141e28e45158a) (q (ReplayFast.packedGroup 6 0x3c9a2e5c6c10b95411e3e0907e82171c3c0854f3f8d7e42721e4c3c91e7d3df619980e501c6411a6edcf111ef934c66988dda91b7026446d40b59b4a02d2016cf1100593cb62e48f2c9cc302747304fb188663ec278ac09b1e2944de18191369a1b3c446864fa586c23e920b0c6b302c11ede46c87b69d0b009c74247df89861f7a8d4c409235142460d190909c27005c7094abf850e2afa778c6b5101d15b62df856c8d8b1b1477851818ce2460273bc0171ced2e362088b8ca3af022c8eb4fdf86ca3f7a81bc6c7206d38ae3648e2a8e9b1d943a650ad860a498a791d0ad1ea531a62f58c689b2b08b46ca4ccb870a332a28bc51723ed142e048850a88db145c236419d833a3c8a792c2b71e49470655e880d152a46043f94e4f86f2393a8dac64708852ece14b829f1766191c3c151978c6606bc32551818e8e083c34b51718e8e235c34b51658e8a2a528a4c47b0b5218bc27e505398be1e2a69dd05320de28e44cf90631a75451e2978734a27b284450a8a0b226b1c3c6ef4bc38b1a2f0a88ec5710f0130768958c1d0e113bde32b87d8930f0f8c186834f159d210e009801707be210c037852d1ded05de52b8a4f130e2962068d12d223902e605c817701a144a65928a1ca23b27fc9208a60a2371c3c4e95113934e323c4e350ff946e110452850fd8f9e1d8c45d417d92d6004c0be50f39c6e280a877c491145143664ea89d9099e276a862ca6f0e8629da861c08f223942d629d8736a14b300c5385097802a427a849c55520eb14a42bf5073892228ba80cd0751411309e52b8a3d0b7e28b42488c26a01f16144d84fa996de26c27d2cff721f93dfe7bf85b4816308040584f7f8b66028c0aa4de58c3213fc2fe413f8ec604fa583c30d0cca1614342849309161a5434b8cbd0956084c56d80b515292b263e78ac90fa51f5e76287d695932f4c78341558bfa3e9430240b18162297c0aa8f7f160d05566f28ac9016200343b187651b96105c0aa81758fba1f4a0aacde5001a02c456487630eca372c3728a6d14e61c7c0ba8f530c0217f40aa814b0a0e1bec4798073060a32949244175816205d26f2cf7f016228645028a6d181629ca564c0b1001a3794564905d14be2c1e5398a6d199a299a564c0b114da3794533870f14be2b2458385fc959302c45368a051bca28645648a670e1e3d645394de59bca3dfe3c880b113ad2b26564800c9bcb02c45368a730e3e281400687d902ea2a9c30081a51eb2372c20a8a1882eb29b46198a72827f105420b8dca81630034058813f04a605d242dca031efe26aa421c55d0a2109ee51b8acf1339094e752861b0fb617f42ae8f070fa505d609f8de51d8a1b8c358827b04a618042fe84f90aba216c53d817484f704fc6f287390dca094c2fe855d1e0e1dbc7f4827a84a7379439c86e5046a1b8c09f80b1001a1ac43038ac5051a094c70587910052317c4e289d313aa274448a8c970916020438781d1201e40bc42142538f62094a6f2c0b1001a1e446f2485ba2922dac05d806f1f5612d428846f38102280a33cca1506a227aa0bac67918be216c71b8d2f1dce0c340ba89e88cf3317c4ff8a0314021c3c5db80810e7619e414886f29a5f28e42a48b5f946a1cec51c46798052317c48e89ff140625644fe8a0113ba27e4834870f09161cec65e816115722bf433c8adb0c6616aa47dcee71419216e62f8b5e8caf023c85241f588461f62041cf03010627520bac73b0a9104fe37280b1001a1b8c09f87db0c36431475287630eca05d4300413f816200340fa87dd0f2204fa0fac00d0cae1d943b180b10f22216c3008f530bfa141c37d87011aea2a0c0fa87b30fa507d60a5815500e607d4043485b81621e4400687650ec61b8c3588607158a1ec414688fb04a61f4c1f09019150a3ea439c88d9123a27fc501895913fa34bc7c989dd0ba2062481d821104261a5433c85670a9e19220c5c43d087e0af40c5885aa0bb1f743e74657816200343e787d90f621ebc70086011ea62a9c54187050a0e446c8858656a0af148c906504b8cca2742807c9d103e62bb27f2c9ff1e7227e27d4c9c7051a02644e88915139e23444e586650b0a2f7c7508ee71a4e2c8e2458b229f3729944dc8e6514293e2e1b281029eff2f8c4fa4f1b84e249ba09fc13f0fa53b16047808d0edd36fe3f18b809b5f179c0804d618fc63c6a67ec76319f92fd661f8f790bf92f4e2af8fa8979b02ec5e986050a5a1802583c4f915a719b45fa47b792b23aba172c50d1245096e7f287d88163003435886e50dc608d4058825b14c219943e78253216a2b4c45d8cba84b7003437180b10dca1edc1728253046a1ac4583825b0fa60b8c2b9c4171799096e2b9825a979b3e4c6008feb1e2e0c3479c4b0797021f4c1719013084a2f32129c2530fa52b4e33287390d2a127c64b8a6f0a7e1d8c2ae908314d2412c7d38cbb02c202843778321042a36bc23648bb8fa60b8c45d47b781621eda3dec50d12550f6e2548ada85cb1d8c2ae908322e1094e17187bd22922b8c7d4896a8163094c5308665001a02c43f18a1b140e0f6c37286e30d620b9451e8a99216a161457e8a610cca1f8c50d8a07130225144808a6f046a2b4c39c87cd0d2a1a5c254820318b62c1c4f84c5b861a3e2a583c34106c62762569c6651302251448087d907c22b4c4f8830d06a2) (ReplayFast.packedGroup 6 0xc3c77351f78bea014473643dd8f5e1c120bfc46108ce0f0c1e982b702fe0f721edca6107b627c28a0ca3718f628e289fc48b0d960d9c7484e1d9c3a0202084c18d0212355280ac6b50a993df614e83ba98f745dc5d38a3c848716142d580d50576108c1a18349202a0d2c1b28203157244fc509899b136e3c345f681b701ba0bd4121860918f6450414e8d4a87b72bf41ed8ab88b1b16343c4835126323df257ace2723ee1e2c18a830d0626002c4f4888f15ea2b4a8fbc9ff13ba2bf48fb531386a20c341f1823b0f160cc4766836701423a12252c56f094a2f2c989864ea5ff27f4333878b061a4bfc4f3521d94f62a04070c9d50107487462f89d3122a23444e78f032236271c4e889cb01061a5c6b891d9021e3c342558be905e60e0c050880d01c21fca557c585176e122c38b8a4f12762bf48f18e33155e15c29a7c58518714d3639f8e649a83122c1b344d194f6382c51186491a82134438786672699134651484d125b94d369a68bfd13914d365cd8a28a6374c6c51286d314b94d2e046809125a2330a99cd3390c09089e2118226a693103491553478d9e26ea9a2c9bf0e3e26ea9a1cb5914c14d065ac89d09937023c64d5309a6121f6299fca8513ad40562119014958f2b1c4c5533d9956117a99dca6914de2b4c53053398ab6120472d519fa1061e9c75d450386f2341a0adc06f0a06021c0ad5199883e4662767d19f1d9d4cde6668a5ea66b0a9422f533384d613e437b4f1f8dbe3c7a998c66714d14cbe25b8482a65b1b1c4ea532b8dca0144278532994de298439d8e32a64f0e9c4ea89d919ca274a7c4c73b15721df414b8f88a64b233c6e5532393ee3dd44fc53218fb24c7e3e784170fe145467a98601099245427fdca5d13fe3fec4f4531d86ca0d0a98dc6bb0d8228a298cc3ed15b12a3e54090830f4e298452b8a2d14d229bc2b78a8ea62f1fc4564531598ee397a989c1af07053fee4788971142605945304bd5812213149808ffb17a94b2e27c92caa607023c98153118d8e29ba987ca6f137e2f8c50d530d8f4e29bc52b8bb114594c2e3b48d3726131f3c20a87f0a5973aec8478ae518d53aee537854914d124be96580168db71b6c27c892f1912087c3b38eba925f1f8445b892f0e722b947494c2f837e30ba983c2f517962722982c1550a22396c0378b6aa6071f640d28e5b0c0a120435353018ece3bda97fc42321f12f561ef86db17aa492a97ecbeb06914bee56989d0a5f3004c00b803ca517004c00b801ea4f74a2c717927aa5ef4afc30252f58ec23c7a979d2bf09024b02978c50f07bd39e64fc906913ba39e44c752ef8ec21c2a976ca03166e27b2975c42121a14b960ab842125c9322600e8015098e1da464452e9883e34da973c76709821a9a684cac51a114b96046926aa5c714dc24e52e1854a0a2a96fca1b07de27c296eca3920de16a2935d26b07494b6e16b82d30d514b6616c82dd0d514b5e0fc9040a5ab42dc4ec52c79d224b1a969ca290e7a289a602c159180a2b52609c50d0ebe2ba25eac55d0ab62f52602cc0518254b469608b4715c61aa2967c2e30ee14b3639e8548a58729449618a64a597130454d52c9802e005494c52c79b06289a962c091011e1b6c2fe52c3984a289a960c6ad1c5e1a9a95fc55d0ab61a9a95ec6a90abe1ab295dd22b257301c430c8fdca56f298c51792b5987629c2959d2a713454a8e951910ea56319b437846bf8d7e2f8a8cfcad5050209dc8cf8088a55f27fc5048a03099e281a956c1c7030d4aae2c289e2a55349cc51a52a79336133c4cf510fa21e284a952cedf087d4a8e8588b3ea22327cc88889e8a543483c0ab90e32316021a907c08d011e483a94fc71f14e1436686c89d0a53b01bc0368736a53723d449c897510354a66021803f0b75377e5378ddf14594a5e11082668d6f298433286b6a4cb49941d1529581fe25aa949c7ab0f521c544bd5291949e29846e98a5a8d6f1adc577528f8b6616d4051927ca51b13d427985310b01455e1998d3d22ad288e5298a23172e2942945cb730611396e3028e5b0c014a2638791dd191e26ba7a4c4191e914a1e3878c8ea50b0d344d3528393d627a44f389ed23ba278289ed13d142d4a0688d89d4a4ff27ac38789eca4fb3044302527b85ae099a5bbc0f716ed49e629c849c974b1ee47e88507174949de01f8041068934466888878a25b05dc2df912d17ad315e7688c571fd549d62458df2980f301c1984af589f6145c57a50d38d7e434a920c0cb01da02f2768c74d002a42149204acb959601ca35ec6bd1da138663178633103a200c447846d0dea1bbc0ef8e189c1f383c2574c5196e625ac6288f1685530aa4385526b9cce0a2a8ecc4a923b1499e386871114a21d3467e88cf1cb9498e21087d2a49b49343275257835e193a926c7cb086e1e02924c60b1ee5233e21092408e9b1d340ac88cea483055c8c58c57811a483c62b5215883e10845f7520f8a1e11f23a6c765050a1d34287870aa41b198485a52078f921f141f087391a35444688889f0a25f039489752038402480c4eb413f8fa604fc3e752038f2229cc52a92019d6229b28ffc26904ca0b4c11951fd832632328fbcadb157141367ac904d0f4d478e2a4871709f51f4620a87d0a3bb1cec89a509d8026005c00a88b4a0ff154c2a2877e805b1ae40164f279a8e)))) (q (q (ReplayFast.packedGroup 6 0x1f4c3d98c28824b107c3ec873901221d3460292e9011a317c5408695093e16ec2d98fab02024a0c89e86e3024a049c56f927b13724a244dd4cbb896a3eaa070c0e1240530360c9838e87970f2c5014a8994d219b465d42438d6a16145dc860b048627d43cf89de848731d424584930922182c5eb85851c4e18cc3178b27164a39bc4ac89dd2426200c40e83510186223c6f98d351819038654491490b3e038453d8a812632090a5dcc9fd13ce2b763328bb88487486c2c28c5f21061e2c121908f0f4e45d44bd915b0e760e2c57342438b0a317c3c590831c4e2c9c15d8a6914de260452b8a0713b22b7490e873b062a386412153198eca4c2297fcb271d3e2034150829d0d0d45260708a890e9a45228ccca4f0d76294a86dca5714a6499c528893b23324ac41d390daa333295c52992670f5145262cf8a7b05762a049489149233210bc90e8a691d62299290ecaaf1ba629ba8ccc41f1bd145262c68a529fcb16b419686989d6f18cc75b4a8981c24c2a326c3511511048e459933119750386326859f024603847f28a1714064d641e54fe58c9a048c54080e11fca4d6489dc791138d34d631986650b0a169c07186991a6a2b627f2d13b1fca285289dc58524060aec5578a1313fe3054850c9e920c30c348294fe5882a05d2091c64d01c20aec3a681231e3e286450b8a8118b53c7e20f817498b727444e98aaf8e762ae40b3c0810e1e07443be8237052e059c17b458d98be29445cb8aae8797299452e866d011a024471b89d503ea108c78f43a586a20f8c1868c6506661e2c07180e50ce619d43fb884d152a085c2b3934c81c319342cf80e12406161453d82bb0f822a045938e27074a1d940fa8c1b079625e452e8a0313da0d441868c65075216342d443cb8576167c53d864d01c2480c1d2876503ea1e441e543a98c5e0f8c62d800707513e2e59385850b3e27743328d271fca08ec79dc30f1be6368469ac48b2291228e59388a31529306e2c28e27164e293c4b689fd26a219942d484a115fa306a1e5cb2713a2273c69a89510c5e18cc2178a851d7a16147138b270b3e2a547f283cb138534d62c28e270b3e44ec2d4935526310e961d28b638f2227521d2c3a524c12bd61a08f8b06910f2e1f192fe874b16142cf8a7b0c9a03849018a8118be10bc1d28afd1c4e2c9c15d8bff0e762ae4718820307962d8c121863300fe200c4248851111e34d4379870f0142323c7c4821484871cec7188bff09522ae462f8b27085e16142d582430b1a49fc342871715e92d8e2cf8a7b15021cec718858518be2bf47138b27057648743198803111e34d44e243cba40627f49a8870f15a6108c1a484f902a90e962c28e27164e0aec4b88a5b149e27fc5db870f20a62744186831513d207d412187391c31038607089d702470f2c61440e1883e1d34217859f0c9a29ec15d808d01222a0462f901f0e7238bc16e8f3b16c603844e8869509aa127c4e9919926c22e441a483a50206428409381230dca4a349449060a6c3317c2c289d109aa2bf48cc89d50c6610bc54285851c4e38c403f884913863cfc65e922581022ecc0f9519998be2abc529501f883e1f62070c59f01c13c7e7178e2986920d041b28bcd0205371e8ec8c5a9a6b1cec5ff91d90b421be43c58271244932267b2901e98533b3c8cc8ac48b1b12a4255858d15b616aa326c59f14f60aec69b92e90ed23c6421182df0b0a1934508895d124223744fa8a1913be0c3469a849f0b521284319862f01c638ea326c59f0ed234dc16f808d25d241fc2c2842314f60aec6e38c290c6618bc32688fd128225f45028a6d13de2a541868c89014e38a2644c62f0c660aec4a0897d152a02442cf8769084627bc1f0808d0112322478f89bd069a250447e92ff8b0a349c451464d8c5e18cc2c2842307c23c6415d864d014e0ea44f689dd123223544aa8a951a4e228c3c88a8491473a848f343a98c5e18cc2c28351164e389c750809910262a5440c8837028e228c186838f130e4bfc406438f875210f4147838ea5ff204c4148609018e16628f3c09907062af41d4843c9147280c3638d271b562af45d987230d0d1936048859f0ed20b7c2c2842307c21a3c15d808d01121abc96881cf1912127c35884cd1e3e128401b88a30c9a27744aa91e7152a349c74f91b787522af2326c0370b0a0d4407180df1d42026403f8a95103a2144404804b236e2cdc10b8ffd1ace19328dbc0991356349c7fe8abca0ff006c85c86ae9853167c53d85851a6e0b7c3b48c290d5d371e2c2859f1a6e108c16d82df07c21da43e792e914f629544f389fd14a60c341a8833301aa03946e3849f0b5241fc97f8a510e0a441e7d687b5220d41fe9748d3705be371c4b6893105b61da434782bb011a02443e092d10d6242e426392ff1e3e29444da870505ea1c3483f894d0ef942e624083de9b8f1da43574d35988242e43c54bed802600548db45bf8b7e16145f68599190631d43d58dc70c92031c28e83b31a694d7e36f84f0a6bb00dc62a535b8dba4bd2084c60b0b0a320c5eb8e0917d2389c324864b0a860422897c98114c2240450389f1061a16143c586711c1244bc5f453598fba1f429abc9f1235a2c929aac4ab0952316c4e153538f22270a9a8c03b149e279c25584a918b54c6683488d913fe27e44ee85a90b56038c0728da10ce2) (q (ReplayFast.packedGroup 6 0x3c4438b80990b0a3a8462e8abd0e8236f454a4d8d946627f43f389e6953f1a3c5428ebd11a2272c4e789c7138a446c4e98915138625449968585153d31763878e331dda1df260cc03b006e12844944a9f9d360e9254ec6df2605236e4e4849120911ece6978a14824b025c09283211daa10743b390d118a104960928421012e31743d98767002625823d9c097024a0f842108c5d070a1e8c53d8d8d0f6625e449e88f914a628e45368a1714ca26ec3dc864d0cce1b3c29f87171d42236a3d9c7910f6604942108c5d1b1a2a7a3d9c125084231746c683e1070a1e8c53d87b312f224f447c8a53147229b450b8a6520de26ec32686670d9e1c5c7508dbd11b7236c38c8ecd0d0d236e46d83bb05d210f23dcc421210a4a2a3d9d2370f2204942108c5d1b1a025c8e389d306161f3c3878081176e07ac24287b30cce2b540ac87b90c0a4ccc1d147b389762a7435781e70f9e1ebc3d887b3057217f474b8c189b1b025c36f8b7c98bb0494210809718ba1ce43b380e18026038262ec79113aa025c0928a2318ba089c4e989c70e1e2e5c98389ae98bb089c62e86010c0e36347054ddf843e4af26c6c491139131762108159125e31746e5492f8f9e24bc045821f0d5e156c65dc7b10bf924be96292e3125d31762109085002e427445b8bcd89222eda5c1caeb268e29b2575c6cb0d8e26f2092c1250fb21d9c602809721a2258254fd11b222525863b387391b962fbc5758017002a4be445b801f0e1e2edc64786c70ef612146e6856326bd04963ec87670e72301404b80e102ae18045958607024a13461138a6d0d9a28a2113c6c70d9228aa092ce0b21de29ec7058a9f02821344092864725021dea0a0c49114550496328856f1391038672e8017002a427445b9135003d025e100809714aa03845398125082a1f6453687651862299a092c0971432038452a8a730c1637a420f922e81c3025c09280e114760234048814103ea108c3b287691c5e02c478083df044e3d9462e84810b7616cc07b85f909e201447f489d6828325843b281410fb1258604b812501c228ec52a8a6714da0234048896114be2a048ee8a2b161a4c148b785ba961b006c65d496194ce25845cb8a2a92c302340488d370ed212f416f85bb20fe4c12092c41f0fa61f6416e81250f66397a092d2e9012e038452f8f1f1476049452a493b8ba227f22a0c30d10bd025e2a08765012e4c2242fc3ad1b191506048893b01c2025c8a0808d26164c2405893171e0e38bc2a090171e020f7c62e885f044f024498282270111217e7b590b90b6617e4278808500a1164675d860b233d150604b93090e7244f415d809701c224ec8a093090e724c2c98b842f02e6024404692910d76150462f8ddf0d2a2f3458645419c6223b452b89e714a2351c6728ba720e23cfc1d8921282e727f45038a011862280a04bc93b012e1d943e78173011a024417cc7af221505ce17c817287bb2e4c7b28c891ca613b217cc7650fb21f3c16d910720f905ce04692f1011105063e782db07b903ae61289c8812f24ec04680910a82258404b81f5084638bc78083df1eca31740758a6514ba19b452e81f50e72108c5408695093e16ec2d980f702822752075c091011a24ec2a08097084607d47178f0107be31747b2896101d6296c35d8a5b03ea1ce42118c5f0d2a127c2dd85b301ee274c0a0c5f91fd24caa075c091011a24ec2a08097084607d47178f0107be13e439c8548812f024449d854112c22b243ee82bb011a025c49e88f914a629745018a1714ca27b4899866d061a0d44867878b25da0ccc10880d51abe16ec2da885f0282396c264813d0bd60e3c4cf82f901d5025e930893b0a82258454080968283006c85c409795921f7415d808d18be3c6478d87d907c2025c39d8b82812f23c44b88935149e284c4f48097061a0d4411d8081176e1c5c39f878b06623b340e8848b0b22163c6af87fb101a05040da83ab02e53c6e56487dd1e32317c04687391e362e0c04bc8f1126a293c50989e9061a0d4411d80811c662edc38b8549066207442b3848b012d3c6e8bc8b8397fe127c5c184f90a913c66046809113fe30a45ff849f0b762f347d54d3393fa279c1f18a1099b32ffc66c833292c3150449d808d012234dc3b48f1907c2108c16f907f260a396c2dd85b5027a127c25e85bd12c225e449e88f91406285c53289ed1452199c5ec830d06a21b343c5871707260e642c38ecd07563c6a4b0ca2325861b1c6978c29027a34cc5cb89e1061a199c38780810e2e0e4c1d58961176e122c9894d2f972e282a614cb9713ed150649d80e1011a024451b8a3913f230a451a86bb1572080c2a084231c52272a2a0ca35146e28e435d866d16be24a447289e3061a32f411d878b0b0e1fec4458a39146a1aec5af8d2f1c6615048f14c2993f228dc494896511ca02340488d370ed23c641f0842305be28344f1907f06a20c346be86c70e1e02045db8ecd0926122c59b8e5b014204f481783930756203249dcc29083e023404887d90fa638bc16e87f1262a107c3a68c290fb21ce449d913d94de47c4532493b927630a420f80e10e9a44f48a087d9011a1ce487192e91bbf1aec62f90830d2a1dec24f856f1f56377c8e590b6927730a4974874d14a6294449d9148a427184c55d5149a3e2295a89ecc2925d21d349484c29883e) (ReplayFast.packedGroup 6 0x27c4387ca07061a18ba35fc811101a1fec23980e31c9918be998878a8b7f025c62c83bf0ece163474943e78ece434474940e18106038482f4173884a1912070c0e102e6020c45940e181c2025c04183e7147a05cc5038a1b14d229843368585128a24044c0832114de096c3b7873b0d7614fc59491d900150f9e04181731166020c07087f104b62d3c45d417381c2020c20e8de881c3038453d808302e60f9a2c6c15708420e7a2a4d2e502ae007472d43e792f224f447c8a531472285c53289ed14ba29bc8ba866d06a216fc773862f0c660c441878ee5013e1e9c1d98da30e36204410983eb0e9e1a721eecea1074b16146938e6f0916200440888291be60ccc56780e3018d05ce0418a7b01c20f9c1ee817309ce3fec1d28a89164e25d450a816513d50f9e35d929087bb020c1ee8c7b146d0f7653d808301c21fc49488c19164e0f744ba8a5112f629a450a89eb0cf23ba444d91970fa60f847508f8507ce1d1c40e929b091237cc7c343e7a3b2386c7ce8f8687bb2c9c39d8bff1046048c2558a571422499c0b3ce610ef5048e61888a313e1038604180e10245049650a89eb02ca2802070c0830fe21f3c39c8b4f012e498c009896101c1020e0928083182a0e2c0b3826f98be43ca0b3c1250106480c62f8c150fba29ec04b87d7150209bc29f816713c628dc42d8a3482cf025c53d81250106305462f87dd0fae2a041c5920304de14fc058842f07ce059c52889eb140216147b1830d1d6e289c3e983e1219e26e460a89eb071625d447a87dd17121f3c1ee873923b21a5c56c80a707bd059e62f92090e762ae443388a324fe05840b343e7949e16344ff438b8fba3ad2137cfeb1e2e300472e80150026005c90488a3116d020e91b8b6301060c8409280970a9209bc5068a3716be28d44fc86bb15720e2c29f86bb146e1c4c336892912ca239482a870f0102122c35f80a11d0a002a1c5c76f203a3faa137c1250a9202c40418a7b012e488c35d88350a7e161460c8b2704de28544fa866d0e7647644c4426f94f6049404185492446025c058883524c21e44190853f0b0a1aec60c8b270cda1cec55c8e3123b22714005c78b062a0c4c1f3831506261fdc005884d111e1be4137838b2046085241ac76f0fb2109483b901300264be402188b7104622d46ba928d24ee0d942fa458d94b6161449a897111e2414c5db8b97062a0c4c24587f700161fec43f888f095e478c70487410c6620722a4c791139604943c889d10a92285435d899d155d15263c889d314f604940418097083a3b543c8858d13a21ce435d876f0a7e157455c820317220d241a580d5106a2fa435d866d24122ae4718911b0d7e058405085491529267638781608b1b274435d858c854f0a9c145483599b6465a041d23701062d8a34ec69d066212a46f94083824a29ec0418a51146e27ac33c8a5b106a226e2558e96906b296c35d8a1514a2226c41a821307d6301a41ac5851d6e25d449c8a95103a215441a489b8f223c0a41ac58514b625d449c88f518be1e2c11d8d271e750e962c2889b0d7646644788971126a27fc50989e922f20c341a88ee70ce619d41d2807904de3934750839901c620d40a3489b8b0a3064593886711361cec33691d915fa228c4ee89898f160c5418987fb1116478a451c73b1c6216143368afd15723adc1098a95108a1c3c7c480809137161485089fe90cf293c3368d8c8107020c92c485b8d762ffc82a870f01022e5c2458f89095a219c424471385e61c4c3be40838f22020a2a4c84524490f967188b270efa1dec7518382810729ec0928a810106284c62d83e513bd020e2a4870f0efa0bb49b080828a931cec4e843e58e760a8e1098c96824b025c09287dd182a1f4c5a7840d082e3fac78b8f93002a004c00b830d269e22da092c12516c509c621290772026427a092d237227609c404b812506b60d64151842524c21e446908d75113637aa151c34b0fb21d9c8b082a31fde0d0c079898885473484591898a824b09c40928a7b012e228c15184250fb21ce442d83e50a9229444e98fef13723f544ce864581e64c722a4c09918ba062458986c7176e38cc2a48ae70ace11b413786449627317451986c715390f9662e84250fb21ce40c483e5162623d45288a3713a63fbc4dc8f9b191e1c8c68c81b51d3e3d42591c22520152c4e3ec873916463fbc5758b1313621c3c5f14c5d807600dc77189289647272c589c5850cce2b9c54fc38d0f15216e50086c70e1e216c7f789c4914709c43b387d907c21e444514a9d9d422c9c04c866701022edc38b8ee71d9a2c8a451ca7b139e274c4e585851c4e37ac44d89a718ba0bd40d784429137089480842a39fd62dcc009896b1cba005c00a8f931aea16145938e271626220c45b889b0cce02045db8af51a4e0bd415181ed09160f84753926e88e720643f980e3119509c609282711472280c53289ed06130c349a74271824a4c043478a7b012e2a7c47e894112fa29546e58a3b14ce28644f78a050312161418686670e1e0f8c4c38d27172e268451588a306960d344de8a9d009e1b7c39c83090de21bbc101826f04e213e419c80e30bfa11cc3038e091c322f7a451c30d07c60ccc72980e30de21bbc137827108e6228c74bc62f1c112a7e0928791153d394e18683e30b0a33b46de88a298bb020476686c70e1e))) (q (ReplayFast.packedGroup 6 0x4d021fac0f519650e9604b805102660f7466183a5187904ce028809707ba15243ec876f0266014404b83dd0a920fd43ec8739044e12f47d385bb09f2068c3008607233d089e1138a6f14a6374c5324227a106089c51191e90ef630c48d94549834e069499c85ba87eb025c02887d90ede04cc1fa93050b7612f4239c79111b50fd604b80510fb21dbc3e983dd098616ec0d18de287bb004c964406ba40a1cbc13f83cd1e862adc0358cb5253104ce0288097180a1524964406b8842421400b929880a3480c028806b02661d8c770850d05ca1c2c7c1801919350bfe1b58c6e841f351c8f08f26828f0c3465e91d9178611cc3f9821307ea038c19c4133828e01ac028809702660f3c17f84130fb21ce41079177147a300c51c420f950229ec90d8c1901624764593858504860f7444d85730c1631d436b8de10f561e9c1d78e770a4a2af44068189152a199464b820f205d15ce53d8a811d264d0c6138c97093e080c1b68b8d18e247da1eec585164e25b452b8e5d14a619940c48d47180647e43c58afd0c2a0c548e04243848627f217fc09700a204cc0a3806b1bd23c8c83b842505fd04ce0a3806b00a21ba404b87c10bea04cc2b9806b028e17d490d83dd22ee28f427389f887bb17d40a3806b243616145dc824307ba182c273c665180638da1eeca7b00d6051c540921b0b0a2ee4121889b164e306402886e9130229bc4f88eb71a4e0a8c8978803152a223c69a84a1095232b41868cbd016a1c8c61b8aec85471d1c1514243940e3ac4501413394f6139c06885850266090c4ef8add13e9090e12183dd06a24d5a1eec585164e4d5c62e889b1d6e0c341f18c6501323a84199821304222a540718833181a368a099c9e70d6a04ca121c9fd11b224744ac8a0722b627747c981890d6a199485984931cde226c1ee83eb152a206455e92ff1e1a0bec12145f5828e014404b8cc30eba4c7c5f245bf861a2fea1eec58513fa236448e8959140e456c4ee83510b320f7463a442783ce08ba0a3c051028e1d8c2868e010f9d051e92c8147084e1e447cc442780a2025c0a383cf150201ac21380b10fa61a4c2df84cb0d421ce47ba8c9704060d2407985f502aa3d945c984ed24a91a8604b90ec8d27025c1e792228b7f1ec47a94427812e0f3c05887d91e4609c483b84250996004c60083df1cba4be46448f6321390f3e661875d084a2f920a3c14702ea1e445cc414780a20f3c3ae8a8114f601ac60c87390dd21f040a3935286db3d4c6118926828f2c9c2c281331d6e051c186836d12ba285c509889b197a476464b821315b619946938a951d1202d21b6cb270266051c2c28eb706a20f8c04c836d2445051e2c28eb712b227fc4fa889b23b2325c0a38ad906223e1a099c133149d0f3e3ec905d012e01ac21383a98f9e0e963d88a8286db0d4444d8b27028e2cdc6e382130d260ea4704414787c60fac54a881d10aa3e2a099c9fd142234cc60d830d06a2084c1984123861a0ccc07187fd0d7e20dc0a3838e80d7014404b812300d60aa4992406b81c2372c210806b15ad048e0288097024609bc0998c5705531d8c28685fd0c0a19840a88aca84df0c8420e8ee125423142099c12300a204cc3b18c58826704cc2108123012e29ec7498f170026005c00a8e5d247e1084749840d242a31d41a883e11d4216142cc8013002a005c441803310f60e92099c12321c6014495080971dc2005c00a8e5d003e3ac4749412380a2025c09980e102463fac210826e81c31d8c07087ce84df3b843ec806b1fd504ce190841d1dc23f6c1e78c51158a141c8c1412380a2048c3b18739012e020c53d8a81026610841548c008267025c04187d304de04cc154d1d9164e161472e8f170026005c00a889b1d6e220c332836d192d09be6008133a41e055c8c58087240a2e94099412395ae01443e780e1012e3d3a070c50d0bfa48143da827f0e0d020e661875d08422f942868c1305ca0aa2028c0510106417a028c0e10106025c028812308261f6439c876f0aba09bc2c8820302aa0d22137c0e10246014420987d91d8a020c871826f04061ce42c8cc5f15021a5c948426f8826241c5c841238106450402881230106161413783088b1b393c0f1823284df317c3c5826f13d60c34500426f9ba636320b0c26f14f60c240b0886714a10c265448a608247020c8a08a7b0106014409183091146294a184ca7b010603840288123081a0c240b0c60b0b0a420c5408e0b1d5230c492887ad113627ac0b68eb702c22ccc249829d25350c2686d8a4e8247251452b8a6914c229bc35d812280a3038404180970612104c5c0825b0e721d9c2c6805114a6275458b815509f21642028c083012e0384184825b0ece16fc459860b10b63dcc12d87670e72104c1b08fef0c8a0d042fa80510d421a94946908315d64c32459c097082639744e78b170faf068c61986008b1b0c843eb8c508613020c2df858d0612228e30590b6861328cc4fe89e70612294241ac30d187116362df80e10106025c2068c5921c61d9c41a83bf0b1a397400b80150c16216c00f4835881a492441a485b802e2fb241ac09721a239722dfc0e10106025c52b8a6914de16fc209825b0e721d9c74989d906c23fbc32283410bea014435086a5251a44d451647d78826055c2c6926b045631da2dfc08301c228f42c289d90b7e) (q (ReplayFast.packedGroup 6 0x4941d283a900a21f6c53787e3143628f454c83e707be1ce43e689d91fde26fc36a908317c50f7e51e8a9907ce281c5378a69128a286c3ec83e126624c4454e8359137e0f7c5a843e78b0a281c53489451202260450d89f126020d4418683e31d263b9c0c486730cea261c5e08ea101c6048c3f98825018e369a1d2c0510fb604941f383a502f2055c0ac8e93098a06121f3c0510fb610741f38ed4874b01443ed8125074a1f341f3420985ea08246f88442874b049402887db0fb210845378a6908922df41d2447382b24bda224c0510fb61f6451e87e3143627c41a88a9907c23a842c2838514de29a448089810d6218bc3c383df137e408c65787171ef90f7e36f9083173628b21edc0511d4a0b8c3e94125824a0f2e86387d284b716144e5412580a21f8c3ed812514ce29cc5368a190e220aa402887db024a29cc536825b14cd05e60288601267246e2092c17900a21f6c3f1808d024a108c0fa873905c23c041e592cb07bd0f2e02887db02f204942118d3703ea1ce416e8e5f074e423c113c05114d229bc530866d0d761a5424f85b30bc60e92092c17900a21f6c3f1822707960f6c20f844911ea25d4092441f940644cc20f44498e223fec3368d2921ca439a1edc3cb011a02440288dd51a6e1f7c1f093050b6a16f42f38fd91192107c1ed8975140227ac7d78a14883f280c50b854113d90f6e6728c29075a1eca1e5ca69140e27c450d8a6f061a0f8c1a883cb14c21aec66c43cb94d201441d4cdd5074b2e5c516422782f201443ed808d083e4ba487187d90e72061424f822714ca296c35d8c5f0d29089e02887db25d202340bc841f21c6061424f87d90e72089c52e866d15021a52113c0510fb64ba40468179083e438c0c2849f04b629a4530903914dd061602885bb1b5e16ca0bcc0510fb61f8c1138179030a0e944ec83cb13a61c442f443a583ea0b84211808d012238a20c2c05102f207d417082dd08461f6c04690e31cbe2bd4993417980a21f6c3f1817914ce29cc5368a190e220614154cf59140906160bc8a6700a229b43ed825b14e505e611380510fb61f8c3208179030a0c247fd82a913be277468a8f58855316142e18b6d055225d45328a0102ca2852154c66d18da43cc5d6830d0e221aec39d89f50ef62bf4730417980a21f6c0bc8a39146e096c51e417980a219043f187db044e407c39c841f18be2a0460c817913e225542a689ea82f305e48c98fa082f3170c5b68c5f0b0a26045348a61143629bc9949343172e476457e83510e2e0f6c2b88891112a37cc731407b8b0a170c773866f0ce21afc03d817884b72e9c6728607074e3b3a113c0510fb61f8c97487691a6e07d41f09083044e281491c8a72844f056c0c2c8e512ca27e451c8a0d147a05944f1415ba10616140ad89f113be3d644ee415b8e1e056c188830d061e236448e8959140227d450186f306a202546018af72136184c6a08ff282b7423c070cc3918d5025e24084c6810b005c00a806b8026396c1ef801302b61442028c20100a22954035920114e501ae91b8051810a01440358bd3012e038412d4127811e13145ea84ff1f4d025e028806b010a2f4c07080970a1a2a9c33090b50e05025e028808501c2420c04b8fa709f2049c90d933b216e25ec5699174824f01ac028808517a61f3c09980971f4e142427f85b30b761f64224844b01c2023c09385eb1f5630447d180190c02181c33092d5063e2eac0fe41278b6616ec2fc80f10d5e492c353821f0dcd025e070806b00a212e42ad84c50bfa181c547408581c201ac0288097024e09bc20e8ed50fa6395c2ae855f0ab21fc42fe86050b7616cc0a880f70c5a17e429b8ed50e724cac2c882030109049e070806b05520384035808f00a20e94093840d0fb2438c39c8fab044d049e02883a50b6616ec0708f6100d6023c04b87931536061400c81011f56049c08e83a909fe17f429985610e72089a1d4cf31063e344496b43a581c201ac2af8c58830b025c0458ad50cc20a2c23f8d091e8504ce5e98ef681c301ac02881330a1a03847d38791093e12e44e780eb13a904ce0288133030a2b2465d84f90f2227544e9911b25f506161d2806b083a061476a43a5826601ac028808f012e0e945e98ac912a61f621d2c13300d6023c02883a5075212e42dd8fab18222b5430287b1209d0ea62fc928e874b01ac02884730bd63bfa0c2c7d30aba32ea099c06b00a2395c26287670b76406c028806b098a16ec5a787dd011e025c980813302021ec456a4133898a16cc2dd8767011e03c42f5892f0dce1a9a068c5d90ba22662035c051026601ac7b0809707ba233c1d280d1082e0ea42b9922d0fb21ce45408f6b0bea127c8168fa70b764cac94c850703461804303862d030a060c7a6837b13a917d65ac921a8ae717e47bf43a9919e03d41fa85bb22a2132433090b51fe103461d28133012e01441ee806b119e37a40d385bb093e03441d4873915022d621d4c06b00a2025c99083dc874b04cc04b805107ba01ac3ae932080d7014404b83dd00d60e940d385bb093e2a041d487390ae50ea6028809707ba0ea4035c0510fb21ce41d2809707ba2a0403580ff0b76127c3c8834904061a6c4e841759ee22972035c13300a205d404b806b07ba17d42dd80d501ea1e447ec8ebd220117d61d28a810fb21ce424f85738f22) (ReplayFast.packedGroup 6 0xb4092805100d618bc5008c611ac227ac1868167142901ae092802d00d60acc028808502b50ace0288dbf18c22fba0adcfeb1ac22832042c051024a00b43e9800b024e056c6b0808482b70f843d1815a82cf0f8c42f406b8016049c03582b313f101ae092800b005a049c02887d307c2059c630901320ee01aa0b3c5c30c820b140b389ec858b059c5018e37075a0c342a08f58824f00b4092805124c63bbc09387d30f9e0f7457190dd0aba16ec2f3927c824f00b409382c51d6a2852162c127005a0494931862f169e3bbc4f5800b14ca2bdc52d8a65146e25d449c88f5030b1aec1a8854d08f1049e0938125001600b40c28eb5142d049e092800b005a061409380511dde498c32087c1058a14fc4bc893d11f228e48378a5d13da170c636866d06a20e2c6f984a9091216b445380e50656200c3a7832c858b10bc162438b813e0e2c3d487a70766184c408438b8e361c74408432d8b8616146f9869d09520cb42d64185a4c6049c0c28ba70c0e41420c2c76f12b60b12093d263169e1f3c3e98feb18a2005c009801516f60f842068585110600cc00f89130e22216c1a88f810c262bdc1c58810805b002c3d1812500a21f8c0168127030a31ac2b9418594ca05e40ac815707ba03841d48a5b030a12e461d8a26824f00b402887e3001604942ad8127142e164c6668a128b2701446ea8d2e824f049c2c987111eb233344ff412782f201443f187a3024e0f742a481a30fb216d439c8653259617f22adc02d024a05e40ab83dd02b20ea40c2855b0bfa181c2f4800a87530ea402840e1898a395c20e8184805b01443f1800b005a0384314462f802e004c00a88b68c5331ac84740e1805a01443f1800b01c227e450682b3a2a628e2070c00b005a0acc07045c1935a0d744c840e180a21f8c2c28a1711ba27d44ae820f142e1c443d488dd124227d4070831506262edc24587f28567002c01682b30b27280c1d6908e8ae7420c3d445418dd60e42159c125001600b4159853f0e22014432087a9075a23644ac854082e73e4c4e2898f02e62772159c0510c82170c0b3c7110f522bdc1da83ad11b224744ac8f9320d206242a6880d02ce1cfc36382279eae31e43bd41678e220e0c40c874120e21dfc3698e60805b01443f1800b044e0acc0168a6514b61aec0b3834b0cf22e4464c8ed482cf28dc0288a650d761f8c50a8975127223d429f87a30c822bdc2a6847913d63b5439c908302cd11fe2e0847f182d059e2e1809f0d76059c1f285c10332305a2a6c7251d7111e604f85c30b0a204403d8df30f0e12a47f2402d80160acc0168a35199a28e2016c00b0566089c29f80510fc600b450b8a1312ba2374388866d0d761cec34a84a9174e339456992b10c2a184c27d82931a7d00b6159847914ba19b44bc800b005a27b420e901489134b742d6847f833218fa016ca5d0cda002c11d809f070a17a430988f9127a25e452e87a321062a048478fbd15da122c016862888f30144320800b044e14fc159847906960d4423f841d17221e8c8718ba719ca181c1d38cc50fc111fe38889e911aa1aec23f447980161c44113853f05662bdc3d483a7076a2db45d3861309121ce43e6839d04d611e2244cc53044e002c02886410a7e2db41c2854c88ff1cec41181668567002c23f82b30b8628e45db8593180511fe113876700a23b543f1800b0ae623d449c897514ca27ac51b8a150cf217d43b380510fb20f8475085850a7e190456a87e1039e0f9c06f80e308fe184c244881f0b3111fe7c28abd107611fa2b9c051044e14fc1c287e3001619042b988e512ca28342a08a388ae7002c2b985f58c0e17a63d190b68ae7014411387671daa1f8c00587a30ae62a145458125011e2b543f087670fb2377c10f81f70dbe07a436d90aa8ae7089c56a87e1039e002c2c2876700a21f641f08ed50fc62db462e857313da285c1f3809501be038c4bc87a32106423c3d383b30c26204441387fb0b23031c245859a8ae7002c5b68051070a1f8c6728ba71d3e184c2b9895d1c3915ce5b6876700a21f641f0853f070a19042a6c0990a832e9c67287110cce1b1c0408b97129618a4255ce61189d11fe04c83e701ca037c1c184498376110a1f3c5ad1bee0cda1c5c6c7129649d461c422780a21f8c0058125044e1dbc56b82c5870a3fac0098017002a31445f78c01003e21ec01988b70cda1aec39d869515ee0b12113c00b024a4bac11342b38b8628da113c013002e005445b801f0e221ea41d38be50e721f34159400b824a0144113800b0fa61f3c2a483dd15c6157486e8bd30b7618142f3841d1821002e092822707160f9c0288449061236fc0054449824a089c1c583e71d6a002a1f3ca99147a2d3c3e787d31d2622ec671842107cd0e2e028825307be01447528125169e0e2c42143df80a21f4c1d2c61b15050e2e0288b4f0fa6186c752812524c60e2c3dc8ad5210a005c4b088b7179a22d2113c0510fc61f6c5348a6f074a298439d822700150ea620e8ed50aba157c8dd85fc801729bc5348a610e761aec33689451202260450d8a3d0b0a1a5425584a90d2e0ea45038dc700150ea65378a6914c21cec33686bb0d2e080c50d8713147a1a544a28901070a0b144f8841d1daa438c7628af513b10b163368697095212ac2c2878b1be6216444582c4874b01443ed8a6f14d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d62042c00b01f60212091c70d19f903ee02887db1bca1d8c3de40b58a1a1d8c0288ae9217a18149228180810b01443ed87e30016021407d8123024e02d40aa8a39140629bc4bc893d14ba285c13885c3075a1f6439c817302f23ce43c38a810d2e235c099417986b62754322899e82e7005c84b41558016021405a8051024e1f6c07d81230fc6055450d8a0d13ea257449088dd14262fbc35d901d0e72083c8ec92691e7102d60938123252a02d20aac051001602143ed80fb024a302c02887db024e048c5308a3d15323a4c3328051203a1ce421287db0b0a1aec4a289810d2e1a540998203093e082c806836d137e240c4ec836312c504ce028901d0e7210940c485850c821f0457e869712ee080c7828be8824b049c09183210c82236448e8959140e27e483489ff1f26170c35d81250312407439c806702aa3a8409987870a9a2bf426a8abd0706224c88e415586b605ca099c6bb0b8647640338ea10b863e4c0c48959123a23643e0854d0f162034338889f0fe604cc465863f17cd04ce06c8172824f1d940fa412592b223643e083e10fb21ce43b28f9303121aec033854d013e203455e882b113e224c202807d05da11fc88e41239986108c1e740fb8e9a09ba042c0510fb61f8c0058083010a03ec20f8a6e80f7025459282950c2601ea07dc0510fc61f6c041802d016a055428780fb13e2277c4ee812312d61d945928f590c0e1c34300910b0176243a091c1a3189a180207dc0510fc61f6c04180b1005a02d40aa850f01aa03ec50d89f514260c343eb896b0eca1f641f08b4705aa433c4d6833306962a147ec826704c203c40fb803c81f701443f187db010600b405a80d506a2257c02887e30fb6020c01680b501aa03841a888d912b227fc35d80fb061e153404f8123066e3e141068ff31665048e3c383e1065232e207dc35100a2055428780d506660cd41f08203041a1f644d587650e023e4c7bc80fb223e4a62070c35112be281a05ac0510b6a16ec2f186531ea61322016c6e90c821f0404c80e1024628344fa895d1242237450985850b860c343c58d47041e153433786710fe6038c25080b5119600b2091c125061a048a092c35102460eb41f18d4718ca2f0404a839107260764057818a8247236448e895913f201ac4ff409993e2298451e8a99143626044808945140e1aec2c283e306a20c347508f130666084c10880e501c6368470489771b7a3d5c8ec81230a4a149c8594085801601443f187db0106330c3ae83e1010a280c53789ed0b7e285a042c00b00a21f8c3ed8083010a026407080510fc61f6c04180991baa04944fa895d11ba282c186820f1a8e208438f89f519860f8437487a70c0e180409e8e7107320aec13a8e4903be2f62092c09900a237540928787061a27dc7bd8b9a824b026466183e10eba2fec0288dd501320d4466183e10fc6236448e895923da27dc36983331f0a03542da85e70ca6263c300809f01ae39c483e870d1736493c73f409980a2375466183e10fb61f8c4f88a1b140e28b41a8830d1e262f0410180d5188216d42f386531346180406b813d1ce20e3c83e870d093e175450389451202260450d839307562e6c7158e7e810b002c02887e30fb6020c6618f2307c21904042809901c3277c60589dc81330144320800b0fc61f6c0418cc307c23c8c042875d0d1e1ba43e08099141a27d4070834b1fb246741a981270e3e0492093ccc30d621b4c9a592d114161e6c0d085ef1a0d04962e18585061a23744ae820f1a8e15343d4883111520ec455e8861024e1df417b82bf057a0492093c30d1b7a1d6c16482cd024b0e640c9833881c328342e18585061a2374490895d11f6083c1f380e31d05026666183e10eba0d4404c8789061a0c4418788d9123a25644fc85c315ee02542a683e7101a204406f87f3104e164204cccc307c21d7404c8bfb13f102661a8805119863c8c1f0875d0c8216142e183e706622b3c072820317f6389c04c8c411ef63e04354849f098e1ac42d486df1eae08244d540858eba27c451e8a99143626044a28a0706a2161418689871e262f04750820301ca3104354849f098e16a436f89bf041236f42a28e6481071d340418ed1119e3a4c00b896b002630045f78f17110621ec019801f008616ec7f5806b95ee0612005c00b14da002c533806b010a03845398b4f266d03865a7825300a10216035800b14ce01443f187db14da28645398711010a03841d482a881c302140bc800b14ce01443ed8a7314da1f8c035808f026605640709336810b002c533805114da1f6c53993370016299c02887db14e629b438887e3143201ac3b387d9010a1074154408580a201ac3b387d900161f6c3f1808f024a195c04292e7024e377c3538b7d0d524afc185855703c6079c4eb87310932482c8208f310571049e03592e700a21f8c3b387d90cae002c23988f2810b002c4f78a3b010a0c44187812682cf1c4438b913f1295049e00580510fc628645368a670fb629cc4be894111fa33942a6809f076620443fd86b10e22122c4a5408580164d3c533406b801604946e5806b24c628141ef8a7314ce01446b08a1922a629b2035c00b14ce01443ed8a7314da1c443f18a190552002c09292eb1b9500b634883f70671002e016806b001617d4828406b805a049403587d30a920f72035c00b024e) (ReplayFast.packedGroup 6 0x13bc24a83d300e607ec85690e9046506161bc80cf038633ca0a2c4e5090614a42aa8512824302c407a80f1023a0de40278145026612d42779031023a0de40908cf30386051a090c379019e04640904133826600fa0a2c0b101ea03c408e8379009e051408c81c31dfe25ac0a38495007e07dc10d4145816203d408e8379009e33cc0678121092a02dc099c1f7043603ce77f896a816303b407786e1001a04741bc80b101e604cc05f80cf02321e441058213028a12146fd908d027e170c0c242138af615f44b5840f02410516027811d01de1e4410586e101da0354277849f0289082e09980bf01da03bc370800d03bd04ce07680ef0dc2003408e80d506f2013c0998cf2816303b407786e1001a047406a8379009e02c46e08133835207243c88a7b02aa292451884a1093e292c7958c7519521942006c00b001902c607786e1207a03b408e80d506f2013c047808d034e06fc67980bf019e04840388133093e13842658481041602c431281459bf60512058c0b108fa2cac31340b194f6181c05881790b31082e32d820a8267069c09080bf0dc204cc05b849509de15f429985290417453c3c881df94f607d2099c1a702421b8400e8791026629ec0ef84ef1eca14cc8a781f582f206042cc41df803a12145c98031229e29ec0c2c59b02f31614518415594a6295c7958c02826715f427780310cb5048e1d381f481df03b408e804f01de023c07a8123003a39f2091c11d06f203bc0df8cf301da03cc0278105863a47fa077c0ed023a03541bc804f020a33cc0aa81c90f1e048c4b584b90966157c099801901de1e448ff823303d6099c22e844d0faa29ec0c24123823a05540768379009e0c0c727826703ee088409180f1096a4a62082c0ed023a0de402780cb019e04640ef80b702f213cc25984b512d60414181929683bf00740fb8b79002a04cc25c8e6c82f302dc24a83d300e60c140bc40ed823a0de402786df057e03b44b584bb02aa13d4065855916a22d2c08240ed8dbe0de40278f8d023a03b40d381bf010e33cc25b80cf09ea13cc298812187a6322c039411d86f2013c0ef86df1f1a047404782b3057a0f4a08ec04f06f2077c36f82bf0416047409085ef0be625ac25d821307a60b14154831e858b0f4c3c891cc8427077c36f804f042609ba15fc2230606099a15ec0ed010e12dc81942b3823a077c36f8379009e3e34090831f02b625ac07681a7010e117c25b82a984961ab2137c4bb04a715e42784213823a077c10586df06f2013c7c681210bde17cc24a8537007e038405d879104260c7c0ad896b257a092c8e6421397260e9c30181f4841704742f783790016084c105831e842717cc0ef86df06f2013c7c685ef03d6094c1ea826f0606092c109426f80161b7c133822304de105c661827084df3f9c5be425383be1b7c1bc804f1f1a04840ad8213049611a422f87cd082e2df2109cfc112d603b478e808683bf04842f5811d06f2077c109831f04a610341cf845f185a40f40d1824b15e9094e0ef83790be617bc08e85eb0242013c10982530fba002c137845f0606292c7958243055225ac17f84e724350aa677090b684df002c12987dd0c4e0c7c0fd8f4d0f9a105420b8413089e25ac81e8179030e13a427180730ac21404137830884a70c7c0fd81eb001611a42318303082e104c4b5903d0f22189c0c380730af2094c138d05904df3cac85b42538ec614047bb85608427077c00585ef04170e9c1ea81f594963cac3d541df86f204742f585ef01aa077c18f83a707aa05dc7728bda83bf03542de85ef0bd607ac3c88185827e05dc2c285ab17b611048318b3314c506067958a4a82f3056c133845f067e08ca0adc091011a0c0c1338b4708bd05561bc804f19e613d427981c30a62051e1e9902900e5048e1198091011a048a0a2d08d094204fe9548a3e826700fc082812783ee08741324125890a2e4c29c8f9715024622091c4cb0036041207dca77166629c2070c0ed037e332205acc93044a394204cd0270b69021600589fa810724b44b487f913f501e60c7818d0665019e00589da80a309cc37b402d8b862832005c201001600b403380b5140a01443b18ea514e61f3c3f180fb1431019e0168079001630f40708a3b027e1f3c3e98a190eca372c2108425024628144f7806714e501e601680510fb601e45028a730fc628641d68ca314d901ee1a789a080cf062453687391502019c52f8a6d12fa250447e8a810e3e2c1a03cc02d00161d34992402d80160214787800b010a00b403c80510fa235840b9407980160214016807b00f2020a03dcf2f18c205ca03ccc3d00f203844bc893d11f2285c51c8a5d140627b4899830d06a201ea041c085024e00b45374079824e1d341378082805b002c0428051187a04cc09380e10132055401681250dd21f3c3e987d102b6358439c83e11e4616142e18f93002600546008f17110621ec01986bb061a1e2c33786711a8e083c2a68821028e1fcc03c814504ea0e520aacf2f0565049661e80e10132049c50d8ce30fa5038602887d307960f740d381a502a902660938133013210bc0288c3d005a302c0924099885e014461e86410f8243f44f8809901c21f4c1e580d51ce205562da85bb0c0a178c0514133824e01443a6826f01064ae49a441278f220f6c3e98d7502470e9402840fb8246)) (q (ReplayFast.packedGroup 6 0xaf615982bf058a42742cf8239007a005400b8013008625ac5b986ad17ca400c35887391e2e007c5968aa3111a0af448183c50b0a12442cb86070fca1efc386877b0ac61eec67f42bd99020af2162c015002e004c0218b731da60afe6008017002a004c00f82c50c5e1d0c00b801500261f1c1f08889228a3c5c55182be858b08e46e586bb002e0054009866d17ba2f245e8802f0b420f843c5914506523c5a15fd2bb11190af64b58017002a004c15e890f169235d215ece770f52005c00a8013007a007c60181710b0a0c5c11c8dcb002e005400986cd110621ec019801f1cee33d43d487f51b050ace7ff817d8016318a01ec2b30b7a005400b8013007a0af47f585c5115a0afc3c7817c857f0acc15e8feb0b8a22b41bb8d74857b005c2de8013002a16da159c0150026005c2de85b71b96170c7f542719f4a243a137c06d04fe3eb2129c58b0ce61e2a11bc017002a004c59892991fd508ce3208013002a005c441887b006648fc2e887c919d60ffc6418b9f0f56361482242218c1629da10dc0c50b31084e2b786cb1ae5082e52581f58302300a0f1cf9f0d59077e0058a46830b18c44f98161801627920afca1d0016283a0adc3ab236d05562488a20828b46b44f841378b0a28ca099cd9f001605e2095c9df1e7a27c2092c3a3073a069456141219b3a332c886411d966e432419b410d892228b2082ca0316b627fa07dca0f07de2792079c721021903be1128afa81db2bb43be80a1052e08dc7f940e18cea1e2a058d2bf0a21020e40188850b0a2f9c2d48c55000e12ba012c137010601cc02780250dbe0de415f80b101960384009826f0a6e04740f580ef0bde12ec64485f30f221a9c2fe875f04e102c609b808300e600941bc804f0dbe3e3415f80ef0bd617bc079826f016212dc07640f38dbe125404580ec816304dc0418073004a0de402786df1f1a0afc07785eb0bde09bc05880ed9216021c48b88891f7e002c39c8bcf1ffd02c6077804f004a1b7c2f78c89265d020e01286df01e500963c880ed017e0de405880ef0b7a17cc2f785eb026e009466481a9037e03ec090811d03d62a040418a6114ae292c332800b0d12419c2ca864a81070de407680bf01de17bc0588cc9035217ac2de8083001605dc30587a70c961c7c831408386f203b405f80ef0be62a042f780b10b7a17ac09b8025199206a40df80fb0242055479580830c96057c68e840d077e2d4c7d087d308ba0412090c6b1001a05545258f2b0106192c0af8d1d081a0efc1ce831f0fb23e8400987631a2103ee058837901da02fc66481a9004a03bc2f985eb0bde16f407d86b1001a06740aa8a4b01073cac32586511a3a15145ae8a3113ca290c523863305462c6404140fb81620de407680bf199206fc09b8147009e03bc2f9811d03d607dc07d826706062a040908903114a022c73b8aec82431254090801681f702c41bc80ed017e33240df8137028e013c020849501f62d1c090c4b304a503ee07785f30bde0de407680bf023a092c07d81210fd21182090c0b116ba041417082df0fb103ee07680bf023a092c0f580b106f2332407785eb0bde0efc2238459162e041417087d5027e05dc888921b04862dbc07d411d81620de4664831f08aa393a076c0ef0bd617bc2de80ed093e07d4005813f02ee16142cc8e090c16419a076c0ef024a04ac09b813301da02442f585ef0be616f4058804f023a04840828e4f16ba0c643f48bc6824b04dc09980ed012203bc2f585ef0be616f40588379009e051c08e812100e215e413381051c9e13c47f081e3024904de0588379019e070c66441338162013c1bc81bf0262023407785eb0bde17cc2de811d0242393c0828319082230ba090c11d05ce07d4540800b027e05dc2c2912d0b3612142cc84f122ea182c2b190c50f0104161bc804f0b1a099a076c0ef0bd617bc2f985bd01620de402780ed0196004c0a38303186a041408ec00d03e904160098267168e38bc16c81f51912002c871908d027e0584653870681db03bc2f980ed020a002c0068e130162013c1bc81310606056c18c8e4e820b03bc2f585ef0b7a07d2076c04f06f203b407785eb0bde16f4095814703ea17bc2f9804f00160034644917d092a17f429984f081df02c41bc804f026e2dfc28180bf019606fc3c880ef01da0474082813302420804006928c8267041407780b10a0606fc02783790dbe0afc00b8e6c824304cc94641058162013c1bc81370196140c0df80ef01da04743c880bf030a2dfc02184b70902048408281338dc2077a082c0b10a06013c1bc8137019603bc0df80ed008612dc00b8c3502090486100800d0bfa3d9c734411d8b7212d42db40ef81622dd408e804f030a03bc100800d02420c14039857909fe43ac27b4121823a02c40278379026e080400680cb030a099c72781e3008207ec259903300e504760c2804f0dbe12ec27a857900e603ce0fd83051c9d03be10087910162013c1bc8137017e2dfc0ef40ed83ee086c00a40b18f22048409980b101ea03c407680ef0dc2003408e818502ba03dc1bc804f01e6051418182df04be42b40fb8073007e125428291be828b25ac21684b9077e0e8c13f828700e600fc24a8d0281e7105407941338242047405880f501e20de40278731026604740c280b101ee03b407786e1001a013c00e84b5028a) (q (ReplayFast.packedGroup 6 0x10963b187650025108e6f589d48843087c57d42db85b637b404b92ee883f188c58a40f98922289205ec0bd010d00fe07c803e882f09cc42e88750a2d104e5a180f718e2365a206c00b13650a2629d8f250511101622f919b1fc60d021fbc1c90bde198a0f1c1e30d4d0f9e3f287be80cf272c4e6863100cd0336066808687c7118c23482d5060d0f7e359874524421dea1eec6650cd6085a0b9cf85013e05ca1edc7050aba1c221eac75f1a010f3e1b48b528753106476443a5811e024421440ed8d661c8c0764395945228b42678a24863b0f8464942a987460e740d2842a802b15bc00a4289873e2ac40bd807284c33d4c12ecad5010d096614383a284ab279c4a189fc845308a468586a884a3130c2d9424f8bb2267a0aad0c102aa16f42d940d181a243da105c2b503f9055686084bd025b40244d085d7145504a63be80f1a3ca29c2020c791004a03c405f80cb008204a4043878f043e07dc0f482ab0dfe1cdc85a85fd0a6a04b42628fd31eaa179c1058a46825b0aa42de91bd0b8d04a6078831d0082130424084c301e21e441b881290e721d743b0869f0d4a004c1328261037e04b41828737216a14d42fe81550cb634720aac7c5149904a61b880410982022424084c3003a03c405f8791004a093c354892b0e16248c29d83cf02520c0c12e8013051206fc2fe839f02f20552127c0410982088c00981bf01121204261801d01e202fc3c8802506e224ac38589230a760f3c60f85fd08be0e7c0bc824f02ab40f409c85bd02a9010607880cb004a49e4128875f0d5e087c64e804084a303c406580bf004a1e4493c837104b21a9c35786dd0446087c128825500820e540098e45124e06fc20b85bd08d21fa42f382a982f205560aa859a84b303c401292790df61bf4065831d0906021c10f81e88497096415440f186e20c7c07881bf0496093412bc75f0ec2004a125c0f1037e07241b88791253a051c297831f03d63ecc85a8f4d004a1c3412580910982021c854878f03021e9c1d4424b9e9a0dc400983db06064d6c2308cc30fd103c61b88791253a051c297831f1f6642d4012927901e20c0c12c824b04ae1aa435692bd026204ec39c875d093e004c06a914f0b620f7472a8a4d1a3a1f12078c371063e3d3422f83a50f1e0f541ed875f0e163e0c7e48ad5017a0354078824d093e0f761ee8a48849b1a9c12686ae87bb128451843db879e4bbc00943d5834a49021d2c37108be0f847a68087090613041e7870b0e722b8c83c875d07490f3e7c182db0797102c00943a994e628b49888d82874b1f1c526412988be04a412f4395844609446178012871f068485d92d0871726941aa89f286ef27b41aa899e86db16ec2da84bd0bf10d3e3638a4686731cf4536408b948a020452340899fee3fba043c08701160224009432d834a117a185c5290e050c260e485ef0a050bfe1068c7285df1f9458a846285c31b3c54a8803157a22c43948ddd0eb21e9c15fc51f189d0af60058a4885670a94183427194ba27b488289ba8473007403885391f2d08de4fc830d13c508ce1b28d448433250c2d18d3c80871fdc6d2846b0b3500f63e282cf0f9100ce2488992803f3dbc34b401794c6002c5214015836e177432840138566004c5b98015002e25ac0198c01003e010c01e417d8c261c6c3d341738a9a2af2021c73917c9007e7a78e9302e61ce41198dcd006630045b98015002e004c021817d0d5a1ac400f8e0d070a220c43d8e7718061ea43bd81710a3e3aba0bec017002a004c44682bd07c20fe4196417380660c2201ec2370f8d00ce00b8015002625ac5b98033121e2c0c0be8fff161605ca019c2391b9608cc6e6827117de0d64361803d02fa3ffc00a80170026010c441887b006625ac10683ef1f960cdc74787870f120c4457f83290f8e1a642d381990eae3fac54a88130b721fdc41784a308d603a484e85e31cba165c10c82ef1acd09c60098017002a09c47a7890284e305f47ff82331b9a08e46e58017002a004c15f888d1aea2b3413842bf857e005400b8013007a08e46e582331b9a1b0c0be8fff110621ec01982e10f8e1f2459a875706160d4c10690cf066e0bfc3c38311061e37cc549819908d636844018597114e0d3a170c17d1ffe0b84587817285c30afc00a8017002600f411c8dcb04663734361817d1ffe220c43d80330f86066c710833906160d4c10682ff15be0b8419487870cde200c19a87fb114e02a42cc834f8c1618f2185c017002a004c4b58b7306150ce60be8fff07c2005400b8013085e0ffc196c90f23ae35d215fc2bf1ae90c2e185890e857f05f47ff842f002a005c009888300660afc0be8fff0466373411c8dcb0d86005c00a8013110600cc1f091d71e2e08341ff84010652207215fc7c70f922cd43ab881d0c760afa194cb610eaa153c34d430b880e0d2217fc7890f0a1b0c56f87c3219d0b8610683530d861a5c3c383350662065c337869b1c42172c06f80e31b421fcc7118e1084670acc1198bef002e0054009896b16e608dc15ec015002e004c17087c6846f0f841f7905a84670af472e817d1ffe0bfc6ba82bd1cba08e46e5817d1ffe1e44749823704663c5a184cbe518010bfe31882be846f0af472e817d1ffe005c00a8013046e4512170ce87003d08de1f08236858b36146aa864a857b0af415fc3dd1fd5) (ReplayFast.packedGroup 6 0x1aac23586b113aa0bd43428ea701e517164e189c7250a273400584591396134c2e285b501aa304419990cd1d7917164d3820113ae271c4e6800b13b6134c4e589c3250a18bc22c898b0c6618fc4e480470db23ff44ea89c7139a002c4ed895111a2245417a8fd50e921d2c8118ea70b8a1ffc40c83a7101a24dc6a6463f8bc627547ea89ce8c6727340058db48c5f1f04314c4590f8d189e5378ec114d1180e2678a428beb1d1c8b245f385c6435a2eec3f32549175e7ad863c8b9f102c67845cb81fe16ea070c30f01c116a61b780f71635163631d89088a83103c208801289773fdc119415d87920d842038b53154a05740d1801882bb45740d1815c848713142d941cf8c92192c2908bb4810b2d843aa8ec6802339441a0400d8a82271450380110402281400689f70baa23644ac891d0d9a124492780850c0e182c4fd800b1412090c2cd8b690f0a161c83485890e3e1cac38a86890bfa0d9c0308a011fe6143c3008897039e457477a85bb093e310a121ca07010a0804502800d13ee1754366924f04863dec3d44243817e27ec0058a09001a27dc2488201140a1b3400888d912b224741d387a51b061a140f5829d03ae1e1c334831f10221edc1a587fb085e02a40609157131e0d944ee40858402281400689f70baa1b34503924f0922004446c8959123a165c4ab859d0f561e242c385890e5602fc6b283a70f6e27ec40881eb06ce002c3fd831f135628240e8834b06c63a3c4ee40118402281400689f70baa27143c88a07092218548c2400d801a27fc2c68201140a27e4008800d13fe280c36f89ab0d62133446c89c50f22281c1218f7b0a9a300c32080850c0e1854504847f095627d42d489dd0b960d844c7835d0975172e4fa89c50f22281c501854d0b960dcc25dc9c50f22281c008800d13fe3dec3d48a030dbe26ac35888d912b227d4757897f1c1a080c39c86af068212ec7fb45cb938a1e445038011001a27fc7bd87a9140615341008a0504861b7c4d586b111b225641ac89f51d5e0a643c1856308f9003610080110d1e00344fd4011938a00444ff8791140e021480c41bd840228141a881bd13e90046008858d9baa156a0dec321040228141aa91d3138a00944c74011837a1904042858d002210bc4fc84cd0a8216a61008a0514061b1c5048c8111b2256448e8a071ef633d47b687a902e2153423f88031d5e225c7a045938ae21e0a0dec0850b1a28244fc89fd0402281464085410b5100460088a0706421e4475e8085040228144fa8351064228240908b711cb100461008a0513f227d41a8832111b2256448e87a3013e27ec0058a090242004421981bd190239645708591020e2004406883f073611222c6c54913f2164c2c64197832e1f222c9c9dd0b2631c42e54593840228144ee85c7135627143678361085e23644ac8a031ef63db42a687a90c2a3abc4fd8e0d0b261ce48bd8b7c8b9727e42a08a07040228144c7842f11b225643c985cb1d5203143d387ab0b223f1a2e5c9dd0c0e27ec2c98b1717d618022c9c00b141227741b083e11ca20cfc2c987c68b8f089464883691ca117161f681ab0885040e0d381028b7f18dc92b44a58d9215bc2e78631165a3824926864f094a1d2c0d7881901e516e682b8d248b6f170c4fc42279b7a089a2d4ca0911b2256448e8fb1140d0e6e2a9839a8b4f15bc5d887831eae0e6e1618818823b1b2439181f11b0500465038a05131e0d542cf90c912b224745f4863b0c72004454a83ff160a0472008c59f219228144c788d912b2247400841bd87de0e6a008c5850b8616842c88abd17d218e431d86310e563c2c3d387a9053a004406085951b561a2a008c3550b8616142cd8011091606f441c883d103237cc72645a18c2a086a2c9c9dd0b262c5c4e2459393ba103c208800b14121ce42ad85a10bfa30fc49185928b433e4c0058a090a1a164e500873d140516463098d79216505f604f817d101a3bac75f87c68b1f3774778881a8b1b080404289f5140a280c50488d912b224744e28791140e2bdc2a6809f08fe15e440d858b87e631fa2bcc74b07e21f1a2b9c2011409158631b8edf0c9506b631b81ac8ab7387c2a44557968a1f1a2a4ca070a831e444e245398d8e27b2299c7e307ed14c652b856f14dd08261a6820881db017c07644c98f461322289c7c123190f7e33283de8287002c0a1401f8cca007a27ac6c71c650a8e005917e82b3176c5b2414d8d660a8a043c14d010d054e0a9808681fb03f404340c98192021a065c0cb010d034e0ac8086814f029c043401b8036034a0aec01b02b9006600c815c8203006408041038032040a279c4b90bd616e2278c57b097213b2273ccad218913963e2916b214d138e0e3865c89c34b7c53b445988b2270a265ca57143606dc4d144c9a09a456a263c22114b112ce53b90c50f8d0a9697a82a4895308044eb414f829e021a244c5b50b76178c264447f8b0a170c597447d839217bc32d42a580261d7c5be419d8f1217442cc40bb880e23dc46383c52352118423182b3054a2d4c4b180bb010e0a2c0ce92171ea511e63c287a70b1e1a120efc1df20c504262e4803d021111ce7f684110d5a0cfc6cb4459938e0fbc4ed418593ce06144f14455a1064cc45378a2d021a2e82226c4c30d4d111e3a5829a8883443c50d442da5662692215c7271d01)))) (q (q (ReplayFast.packedGroup 6 0x141449880770076375449240358aa22504094890d0bb201d448884d712920f4449a8039006a00dc60c803b124a12f4077891906aa3c8419b8113022a247448a83e1017e06a41df8371063e092c22f412987a224d403b8cc1124a00ee2a889410baa00d401d85de80eb15444a086cf00e901de2a88c19128101d62a88941183215444a083d1126a01d41a9835d06b2246448689150826248203ac915013604a448c8035007209140f58247052e15441e8893500ea00dc45c807712420d843c88945082605544868113022a031405f831f074e0f4c3d585150c1620046f3407789ae252421b891d0252246401a8039048a091c14b83e90f920f4449a859f046a01dc5a180f704660d946cd822b0b76365c0d080550986032c0984077813615441e8893500ee00d403a8037117205544868113018a1a4431e87911142251455e8613164910de04d8129123200d401c824503d6091c14b859f09ae25242a883d1126a01dc03a803711721a641198155121a044c08a80c50f22251423889210d2210dc21d87c90f521eac29385d688e30efc2384699807200d4203892117e624f2325d01b0b7511c61b08ed91f9e0f24203831f068608ac79a80fc825300d401c8245048e0b9c11a84d7129215444a083d1126a00dc1908f21066a0cdc48e89150f120f841f78921077e11c449281290ba20554498837311cd04a61e88935123a248425e83bf11721e441ce8945234606942d786af0e7224f4601871f0c2a04a43d444718aa2250401a803b0baa124423845df8d9a36a22a8c78f1229141601a80370bbe354a22bc36f16ed0f461008941007200ec639432d8b86278a16dc09b17d2038c23f87c9007a0cac71d42d7874a10a417182da8573170c2ea8a1e856b019c4e742ab850e09fc0a981490a0a01ca151c78d246d09e60df879d0a0508be55181850f89081e22b826704d2087c7dd41a58c263492011c09b004600d440d409b81360692043c08700e502761b182251fde1b7c728409b92a2081c4bc809b0139081e3638978813b1e444c0409b8136027472141a592fa1e3c4a841a38d5e3fd41a241439e520bda094ce310efa0a5c75740cd8f522bb423c83b1075e1a847f9406580ca276a053c6c714e10196053806503823d4c0a18129019a07ec60e8507055601ca066c1c100ca04a455380a706e23d4c1038fff2256141c1e9831f229603340394129814e01940e081f70d4a068c55381288347068c1e88bf483472fd418290888253442c6858ffe814f01940e08f530d4a276c05387030e0a141c286822f07a609e2053c0a700ca070435289db154e1dcc16b82dd1ea60a8c28383d302520ae468582b4825307ac053820114ea29c45318665206d029e03281c11ea6050c4e089db0d4a33e405387390ec2004c19687090a0e0f4c5fa82070c0242240d181a505ce080453a8a710daa276c58b871f02510cb605381c10e0217f213cc2071ffe09e415a422f9af62fd47e940a7845e080453a81431412270453889db00ca1c0c28383d30e0a33e435281c11ea624144a4898510f21b9c6ea8a3f0266170c60186a10c2a184c6a3820f065a27cc18683530f1619a474186bf014e06247e9432d86c23fdc58b831f0682079c05b422f80ca1c1467c89db03823d4c35492d903ce004c1178a83007e2c5a15ac073019a053c95642ab829e1802103d1170c0107a6710820716ae1544256406980d2192a0e0c607214901963868c4900c901b62e88a5880cb18043d180650e6e141c65340658286282434c89f3061a276c1008a7514e21b1c352870d120a25244c2806d056a0aac0e0834b06e607a40328a79014e11e436e820e83d3080453a89a513e60c34363870d120a25244c28f53222e07a4101833508f2083c06b86dc83830ac41e88fb3212a0704196469993b61e8c352814306c22a9c30086ab07a20ac47d9869901711aae2a0873700de09765b58b168287050c386825d050a1024667425d82860974355828904c11aae12e840b1ffe143430286ff01a50976143825d1ffe1b24553425d881646520a1c143246a3ccc355840b0a1a3ffa0a1c6a502861bcc61f825c8dff143c36485fc82870f040a146f38a1e3d4c8708c3e8dd70c1403946e18fc61f443f18f0f1ac2004a36ece830f15135e005892c88e31b6426b446f88de11c2315c07100da18aa36dc1fd063d1b2600586a5001629c430d8c3314ed1b0e45e80128d6727cc1a989c08d5b081419a46ab881244ac283922a8d4b29c481a8a77098e300a350c66b0d3f0c4c3c5469da2f645b41a1411782d205b408b46998a8223aa349cc4713611a460db8357022904961ce812505520b7c35440dd873a106c20c801281b3037406c8a96881b10344e0468b96a62fac8004679948e1cf45224657a18a2982329ca7f255e44440788e311546241453b8a631f5e300c6a3871f0cca053482b877d0f522b7c7fc44f381ee351447784f3238518fe06680bc8c671b7c5c7415f8c62057a317c6df16a111ae3918ab288b3273423589d10402275c4e189c7250a269c00584590d86270c106898b219e1e1c34c8337093e035406f85bb1395171610183d488d708044e189c7250a269c4e685c51386262c06f89d70b9a002c4ed862f0e72271c22c895111a224543b68fcb066e1e1c3c4831104060b345978c810b5a2a5440c849f0fee) (q (ReplayFast.packedGroup 6 0x250c1fc8d3d1d2a39cc2a98d2d00fe02cc057885d0f1632341cc82930dd904f61df84b50972004c2049265073a0a040694065837e001c005879106e61e543f48cbf097204f40328012827b00e40038791037e002c08981a9020e10bc25e84b900260aec04d80350d4a45340bb92af0ca6174431b830d07f2195c5cf85f7163e1b5c14a8dc480cb0efc8d440078f22044c00380650016291c09e819283830b4415941938016292c518800b030210bc3d587a70a9a04c209ec1810f2a29ec0bc830d1d16292a032c00b004a0dcc0e485ef0fc601941d383d30afa14cc30387ab1495019600583e30c561972021c5c31471001e0c98065022600e40128373020e13343ca8a7b0d4a1e44003813d22ee25ec0218253013600d474a8c811dce11fc2c28b6d0cea19b4401881d110a092c3fd404392f645dc3ca8a7b0f122cbc0e0804314ad07063c4863116620cac2d54043813600d4188830f0f1232043ca8a7b020e2db430a81c107fe0cac40c8a950b5a209406380428383026c01a83110f121e5453d81070f8e1d4c75f8825018e0b942cd413d8f2a29ec0e08789061a166405f813d063e003443c839d07c21f242f49066827b0e9c1df87ab140d001e3ca8a7b000e0e9c1e983bf0a0e04f43d581c1061a281a09ec60722b60c341fc8393027a17fa003c4cd0f2a29ec123826122ee11fc6408b6d0b0a001c2cd82c5061a456c2e782e505762a9c00942e5813600d493a881c858b026c01a847f19022db42c28e951dce11bc4018a95110a36ac332824b81c6391a003c09b006a45dc3ca8a7b08fe32042c280bf02de0c7c43c824b1d2a3b9c40c8803103a2094442884f018e001c07185ad066a0f742d284ae84970c348ad85cf049509860e08789061a166400680bf0b9e0c7c43c824b873a0f8420487c700261ce41728fdc848f1e5453d86070cc207043c4830d0b32003405f831f10f2483491e41c1806a026c7398e95038228cc52b88ed08fe16443d587a723f6410a0e0c09b006a3a547398d85103a2a5441681c111ca26c451e8e8b0b12369407486ac838300d4739858516da18c416d419380ca044c5268107085e1e443ca8a7b1a3a06043e48401149629040b0c035007a320c16241318136170c5b683d080cb1e440328641022600942668a4d146200d404d8c810b862db423f89b31496291c1a7859123f633d438f8819112220342b88d5c80cb17bc0e482450f2219040898039004a13340988193002615ec32d81c100ca058464081dd846e39ca0e0c1c90bde04c426680250072044c320824507a61e440c980130af6196c303837303ba02fc0e08ea91479077618f813510f240f41d141c1987e181c00987a70e1a251c2868d050de6034c302419387a606242e78065806a026c0328a07141227e446c89ab140633d423f85c30b221b544018a95112e15c48fd824a80cb026c01a8373061a019469e8e9507f22eec0c98aa280cb026c01a830d120a29dc0328a3f026629c46048a6b0b8615347738d470f4e1ea4129867502e21afa0b0c1c114ed04c62f781c90f22044c01c8373011a37040228373039217bc12283d30262190401284cd02c229dc0328133141220d45354161813600d41b983d302620aec0b08247061a34f45dd83f9154639cc0c9c0d5166a23fc09a881300fe0864067883710ba1e2c03981dd051a1bb40b1c3910732058c0c94247813600d415d842f140e27e44d58a03190211fc2c886d51006225c2b881a10f8e389439c8a01048e117c83e870d0f4e1ea43c1817105e21eda123c2e705a21cca0d0c3e10f8635a422f416192861f241f0813108be27e44d58a0305ce2fa436a832f048d04c6204839d05a2117a089c09b13ca002c4f981130f2227c41b981a1007204c43d587a7004a26a446a842f13da058439289e3065a09841e8ce9f1f8d098604d80350f560ec43d382a1074e23544f192ab065a3aa423f85910b1a02fc69c8abd063e1f1c54a81eb1b1104c64f281130c0e1e444f881a1004a26a400589f30c2a184c0b08035013627b446a8107099a278c09886390c7611f42b182eb152a092e6c78abc8343009436789a8822727b43c889f1028a300a01cc03906a6044c3c889f0822700e41a989ed00720d4c08991ad1805044e01a809b00720d4c4f686d50bde1e444f8811313e6072446a8025085e06844f2824507a605844f186390c7630cc23e85630af60bac409881910ee083c8e984030b9e1f1c71280130e7227ac2048d1b04c105862f7879102c109162be86190cb5068601c835313da044c4f98107099a04c401c83530bde1e44089816195424442098c09b006a278c955832d161e11fc01e858d010504a660189ec822700e41a9816080ef11a415883e2807718ac1f14039804a00e42de85c30ba226c44da81c90f2226fc03b89bb022600ec4e041138fc6197203bc039004a17444da87910392170c4d8837300ee27040058af30fc618ac2be83d307c501de01280390b7a170c4d889bb0f2226fc01dcaa1099e26da01cc025175e00ec0128039006a026c4d9800b13821e8c4d488cd099a1e5430a86130c1626d46ea89b1201e26ec9a28aeb0f5211fc2c68cf510062a5444b8f41157900ee01289b71366002c01d89c080eb26dc01dc4cf137500e660189ba806f1b4c5d840358aa225041e889350252243401a892106b6) (ReplayFast.packedGroup 6 0xeb408c89e517c6313c41d88930e72151c2b8877f1dbe293476a89fa8a870d6417a878f0daa0afc57c860b0f46060430387451c1a39945f181130232158c3d2883b112611140d4818f03761e542ec87930a8615947048a211462178c32d47938f2606823cac893066a15143c9c2cb0eda15c23c7c3b522c51d161f086d506b20afc17a8af90e8a0fcc6568a4c857f1c9415f4745859e0f8439f81a115ee044a39fc7450e921cfc5218a4d0f1b330c52240798c160d6436a82f5087a1e945f18c4f0a8e147c2218ea71f0a23a42558119023e175441d88270efe06ac03c878906220f440638ed68eff0bd436a81bb0ee60b343b647738eea151c3d4876f83420ecc089476d86ba35da202c1c906ca0efc20384048ed3265c4fd835522ce0fe418688e30b591d9e1008a5e8ecb01fc432437986f233ea102cbbb040a02ba3b1c6b51e8a3b345764097a57e025a215c2f308551d7605483328e9f108c4e9474d85e634323a3c3b105891cee0a9839e8e670874913471d8376057c41f45158ae2018444b44278152145216cc2d9084d1c6e72084628e2f212c123471598861dd45cd470f942e0d444f64701897e327237fc36f23b60d12379c12310c91bb64168244855b099415682668ba71d2412342138ba6124410946e58092202412246dd8af216b2364ccd30a091ab624086ac8d7f046419a46ad897e45fa355c245109e08521cdc39b02250f9e58a83e68d3303f44774691910e044a33ac375205119b63af870a8cc32154123433d867a02f2329c1a11c6918f617a89a68c571b4c0ac8bcb035e0e0a2fac7431eae1f1219cc2010671024604883690a822d322efca752076298a19cc33914cd0af615e91548baf347c4eb424b8496091216dcd6d146d0a7e2488aef0d0a0a7c2a840cd8342044a01ac03505b5026e04d80cc8b9f026c69540d9806a026c06c45ad806a026c47f41cf806a026c0e745a7806a026c2fa45a5806a026c2d344a5813600d4252439b813600d41cd458f806a026c4604581813600d42c7417d806a026c0be40ed813603b20adc09b02b503ce04d80f282e7026c0b942e1806a026c1704575813600d44a64083806a026c0414553806a026c73a455181363fca299c03501361afa297c03523cd082604d803504110f9601a83e4841f026c107406b813600d40354167806a026c0b3451581364d72282c09b15750e0e01a809b070513de01a902e89e3026c01a921e89db026c55644d781363aba264c09b006a1ffa24dc03501363baa238c09b006a484221bc09b006a15d220ac09b006a2e52209c03501363afa0b2c09b02c9100e04d8fc687eb026c01a8dda87c7026c7e243bb81360eea1e8c0351be50e6601a8f1486cf00d404d8366866b00d464a432f813600d4731432d81363682195c0351b490c1e01a8d5e8603026c6b342ff806a36aa172c09b006a361a168c0350136353a162c09b006a34e215dc03501363712159c0351aa90a9601a8d1884e300d46984261806a026c6964253806a1fda125c0350ff5091e01a809b1529091601a809b1039068604d80351031064e01a809b1005057e01a809b102501fe01a809b00fd04f604d88008247026c40a40618136018208fc09b1021046604d8abc8227026c406410381362b62078ca1102be2832059c4c90f4d01961a28103068100ee77c8a6280731b7c15240198f4e1c7c0784007800e33040038019039217ac01c824507a604f4658403986e6001c00c8791039217ac012879500720efc01d87e300ca181c31586e5149a42d40598cd1060e117c1f0840b0f8e004c39c910909e102ce3ca811e80cb006400381c90bd601942be865a80cb00643c8800706e600e41df803b0fc607240128a4d08fa158c03280b30f8e195c3018a4681670f640d087c304e101961df8373222a1f2490383e104964cd41ce4039800e00643c885eb0b3e044c01c8025020e01941e9803b0fc62934957819319ae34f201dc791039217ac0128373007638fa032c019000e07242f5857d0cb600e40898007003207242be8af30f2a17ac2cf8025020e14dc3728246803300643c88065024500660328791000e17ac089802506e60464059831f04a612f425a84b90196006408dc11b0b6900661ec849f003207f60df80f502710066037801900264994685800d24360c3413090531fa61c2c297910a816704640388025016607f2130c785177e26ca059c1e5023201bc03280070bd6167c0898039004a041c2d983f51dfe2a8424f801900260e8c0c9849f082a02cc3ec87851366290c39c8dba816710543ec80b30eca418208fd0b720d90466129800704c2047c3c885eb022600e40128373093e12f425a84b90566070c03985b502320abc0fc831e85671e542cf8373020e064c2da80f5002610243f48462823f17ac01283730b660fd458685b50972004c20a849b0b0213dc08f845f06023ab43ec4261800e00943ca8cbf097a1b92129ccbf000d019603283d3000e17ac09e85b2849701cc06786da827b002c003859f022600e40128107093e12f40c985cf0279019603287910f2a002c00385eb0b3e044c01c802506e6041c03887e907c60efc2d9849f097a064a09ac0cb055e04d2123c4ed093e064e04d803507b224fc059830d1546250c1fc80af1ce6154c0028d2c816727fc17f89aa815f026c01a830d1546))) (q (ReplayFast.packedGroup 6 0x40a185c7c703360b2c264408b81162732155c703010f0a1413f82ab00261404285808685df1bc437a86730a32152c34884fa857f14d418541c78fca2c541778461038e1baa107c7e50f7e197c0e38aa882bb10241e5408b8116291a04dc7290231022e188808b085e0c4c526832914860d3c0ae89e5086227ec15f820f07c2102420587c90026026c64081990ae9026e3208311062629340ae89e50862083c1f0809b0402292467a88e90b5a167c2c285430f1e1c9c3d383fb0f5115d651885c5066d10c60ae89e506220c4c526808b11d20fe41868b351ce605e2107c42f06220c4c526815d13ca33d4107859f165a32040d0886f0e3e10c22a1c09b23f510c64f287a70f5205c41db83fb853a1e6a15fc8e9148a19e43888ce5174e41c43bd81710532147c26b420f86262934188834f02ba28c4107851d1441057615f815d13f50afe100831106262934045832914860fec3e387c90e7210c431d8a31057e288425d8fef046626cc4cb804702aa475225dcfed0c9510c61898a4d06220ca452183fb166a23a40bc434f84020d3c52443fb86c223a41f083fd22f62c5c0bc853f165a004c07f8a3086530c4c52684cf06210c4e188842f06261b8452243138402292436388e919ca2edc3338e91174605c414e905702261f0426b848b062613da188c7911495083e52386030c82178c10782011492001c25e90df1549083e1008a4913ca001c4cb8355041d0afe2cf864106c23754521815d13f6291c58583fb057d0b862a784c8857f08045248b0b0e861aec1f083fd0f8a0d0426482030651083e4fd820114921da40ebc30d1d29060663484ba8137080452485d101362902045ca470402292404589e506aa265c4e68351141e001c51086d30a39022e0c089cd05c2026c04541799c5a0684107409b840229242e185d50bb228c451087b9132d022e17082bf13f627341008a4902f20d7452389b30402292447486c70e3e300c30986151a8e026c23c8a430d423fbc2a884110116360c01c8a2082f30b8415f89fb030227341008a4911d2265c0bc89b31b7e1b3c5268a470e3e38b410784790f52075c6c18a211fbe28c423f858d034105e64cb82e1085e0c8415f89fb030227341008a49046a3814012835f146205e4510886b092242cc8988dd70a850b860c082011492283c1ad89970f6210c215fc9cd03020b841c28201149223a415f899706b60d5450789e50056290c52386650d6a47e438f8c0316661ea430a829d09ad0afe4e6818105c20804524831113ca0afc51086cd148e147638f87ad1b050c460c08e050622283c218c2fb148d0fb608c88068623080452489cd03020b84012802b1442290c2489121148d0b861008a4913660d741ac8353132e283c20289e4857f0804524835106aa283c012899683031e8c0c087a70e3e291a0f7c665010a16020b2c2cb0d3503ee1008a4906a223a4363871f01f60afc108830f1f7a2bb465e81ef06620fb42d38ca3076a10c408c851d0f0503ee1008a490d8e1c7c52180fb0efa0b846708c030a3e0592170c20114920d44050830f0f9e3a3c1f08431149a2ef43c640fb8402292436383510e3e03ec15f87cf07c21cfa15fcc030c260596474820114921b1c38f87a907660d44601817102ca3a6c08c884d0aea2bb415f8217066210c41f6877d0ee61e0a15fc20114921b1c38f8c8f189e151c07d416584022924363871f0f0e300c3d4868702e20c4207dc20114921b1c474816506a20c84217871f19460ed41d98741057e15e407d87cf05c21e1c188868685c30d441988e7305c23b0c12247cf81420c3c19847418e3e2e9c748894b0cce1d0429181131042221c23686f703a609ca15fcc030d8e0d4465183b3076a1c7c15f8787061e1a1c82b857580f2154215fc71f1d361d6c2ba88ab11620fb408c885306620afc3e6c0a1042d1f0638f820114921b1c33387bd88f21e2a188c20114920a7438f86c711d21e1c0ea83110aa61a123dccfdf000d1ede0b684d68f6b074435547b38f2227323d8c20114920d4470289e48cfb375451041d784022924474871f0d8e1eb423c8a210cfa27940038a0f076a075c03c87a683af069414e81231092154468681d70f1519f61008a490d8e1c7c23c81a50f5a288414e83a703d623a41b2831f017e166c2cc848b0cfa3cac30a878b0bde044c09e81d51aa221c427b82fb076d1eb638f820114921b1c23c81eb11d2175418b87a909222da45cd83a7053a165c89880bf0cd619a44e6855106ce0c7c03c80c1141e0dcc4cb479b8c2a182c19081790402292451885c30d8e069438f88e91b0640dc3d48a210f360d541a889cd132e001c507479b8cd61e1c36385c3044e1e6c19982990f061df467686528f37170c3c38669066614ca17dc20114920bec03c8c0285f70804524871f0d8e28c47ac89fb0b860bec0bc81a511d226cc7848113139a0804524879b149a15e42c5847f03410bee30a8e9f05f51e6e3e0841d06c60d046498203002e327c3ec4795875a080452480790f550cce072833303362fa23c9c59b2262031a3c7cb2f0b2203323bfc33f1ca11d163848705218615747174649850a004a0b0c56102c1170603f902484e3320c32487a70f5609c429084028acb47ac2e0454391d2184c08c407986b2182c36a82f515f20afc3c78543087a3e1422180790f4a) (q (ReplayFast.packedGroup 6 0x18dc31a87c30f020a6c79487650285173e0f185fc8adb124426d44ad8e861aec34a878b161e161c2c285890a9e18dc25644ef8a0e1c0a13cc5ef0392013c660821f096e09e46e040318fca1894331401b8bde013c23e84ef0306006c0184447958e175c320800b085e041c4ea85c9031a27245ee89d30b0a1d0c6de874b088e062475b803913d1111e7048be70b0a020c12280e3104e22047078792831b15b431885c90da615bc5fb81590bfe2cb45f3818d0b9e111c15947c18a1e17f23cdd17b0f351ece06980788d3f1a7c27b46d18da237d23d8c4c309051eb6286853300e51e6e00780128043089401044ff89fe17f2296c15700f1086e10d8012890312046ff40b18c0a01e429680b08f2b1bf43e3421184223c823c6c15100e509ce16382728eff126c01744f989f217f2365c407073a3f3c8d48461198a4b8235cc61900e507961d1926503c9193659a82468827104c3e3421b82ae0e7a0d7c60d043503360da81af019918860608028895b12b443f888504a646040c9461f996a1cea2a2c2030d2d0d3632686ad069a1b8a008c22b002114862a28ea3099113ae3be85210f010bf6275801285bf2d0c16f8232832f18ec0cb8c8481db1e14076414382860bf202cc05b00b107a635c81e8821318c408446018eaa4262155c96f05550cee19d877e80f3180403c461da22e01e20a7c14f00f1142628480788c37188403c45fb8bf601e20a5c14b00f105460a8807882af055c03c46198c3e01e2299c61d00f1143e30d80788a1b186403c45078a1a01e227fc4ff00f1114e287807883c7141c03c401d803a130c0f140ed8f0e14ca02cc05901d907a600481e8840f114c10341678d96059a3b6c7a3252513c685784f08e8f0ebc3a346d9870a45322d0c5d90b41171e65786908aa71b643b6432986ba0ca22a8c6b515d9036636c8e4a8003000406c40298052154a013c0270aa1103e2078f8e86271504189452b8dbe171a143c36123dd049e1b18126847314ac11c414786e2051a043c287010d1c3e38786aa814f029c21d45398a721ab2127c24f0d551da699684a8805b00b436a475d927615ca3aad3110d211d0654c86908e7f474c2b9471ba3da15ca376d08b0d7d1b0655a86be80af015c58045ff96da2c02156c04f055917f62fe8078863b17fc03c400b9a4208041a589c706b6262c18e82b500162724027853b13b60ab41a3c9d1161e2752156c6df0559002e18e89cb0d82002a18ecd210402271c1ad898b09a63eda005c9cf04020d2c2cf82b5068e274469082010696273400589db063a1f221a3cc8501aa2d9c1a346c19a42080411289d10b3e0ad44ea853b161e276a302c60500f1043e36084a7021e37243aa87570dd918ce85e8078855b089431982ad1dba324a34bc6bb0d2d062e0ec818a8c87190c53745c5855e17121a0c34106c20da4073420184024cfa2ebc2010bad1c5e1008b828bbf08042ef42bd84020af21b6c20106d91c461008df889a30804268415584020552096c2010259034610080d0828308040a04709840248c237ec20123411be6100908c8deb080486046eb840224ca1c0c20107011b9e10087ea8dc708044de46e18402295236ac20114311b3e10087ee8d7f0804533437f84020dfa356c20113dd1aae1008a6c8d3708043f44691840229ca33ec201145519e61008a3a8ce7080453d45f9840217e2338c201134119be10086e28c970804373460384022a022fbc1f7224517867e18078812f025c35345338cd219ac299407b84023f644f7807b14310aae15587048b8b032405e45a7832622c22bac4c30d5915761ad89a488cf28745098b0b142d0a9e38d846683cb079415342738e2e09ca2acc3d1023d150e16c9021074114ee00580788a3b39ac03c450b8ab2196a280c53b0a5a1c1a069c0d300f1067e0cf81cc8877080453a434999a21c2438282a90aba037219ec333048d054e10a81d900121be2097c0f71aa216ec2618c7d1a8a0d24643812f067a054c6ca439983420e646418def02250e6623883378bee3e420b6c337104a02b4063816d1d9502b6056875c866f205c0d08e15059a0cda130c78904c106762e88599033a09862c48260851f0fa41cc843b106604641478dd8800b2cd418680af000a0982258c6690961092636a824889ab1e14746442b823e154c4138792884b12e4009407980f227321dbc3e119210a9615285cf0c9d0c4665b816285f708941ea8541192107d61f1878a82d31a5c34d866f095903ee14d82f681530ffc7ae4069854221bc44883b700ba05b40b4859d092201a203cc791148e292c03c81f4811702a41294079939a0c4403c89e5148e022c07d8a0e80f3142c17d8791149601e46ea8501144101e61008a49148e022c50789b300f22e9c522879513f6135417d88e9148610ac5268ed5084a3bec5d4841d1cbe1bf465a8cde885710ac3a1854d013e1f1c3e285790d7e399228ccedf0885142e3c8850b14860804524808b141e291c52580fb1816133c4f289fb149a0d8c76a923b1721142e17d8dd514421e445258501948e147426ac2fb148e080452486bb0da619f452144378d0e2e6c766851485f7291c0458a0f0f66292c17d80fb13c910c6329878287f70fcc26443cb8e862cb425384d50d3619c4355434f83423bcc21b43298bc22e12189c36b0d39035e69e88e301ae) (ReplayFast.packedGroup 6 0x33d43e283350f8d029610f922680c722f44b787030a0e114c0f1815d00260f0c39d40458e96174a018c75f09dd006e100801b139200c44e785d70a76276c03e8235085e2754369804480630adc10081c9003627244e180a5138a175c29d807d13b203ac01883a700c608d421789d50192272c2f3813109be22f4121815d0026094430f41318f4e181c2d985fd0cb6131483a40c993b615342ea89c5074e234474f813109ae1e4c14687391b6a1eb406480fb80de1c0a00dc0a5138a175c0758031074e0adc100834b009e1b7c66081c7139e07242f7830919e603ec81e8463074222fc13282790036195403c41c7856e03ac66089cb0b92019c100853b13b601f44ec88d1085e182c13840a5938614ec4ed80eb056e0fe405289c91982272c0e38b31139d071e15b85d701d602944e48cc11396013c4ea853b13b601f44ec88d104020d2c0e485ef1b8206240b4c47f02f102960b482e713aa270c03e89d900620ebc29d89db07f20adc100834b0da602943e4860b0f4a1e0c7ab848e82d3275401889c300fa27641d883af0bae14ec4ed80eb074e234415b8235040210bc1a580a50c26182c3d289cf0392117c07d89c90da61e4c3a587490a0a123c3c140fb809e33042f78e451b8102964ea837b00fb175c4e1853b13b6080415b806300620e9c0a689cf01d6174403e8cc113960ad42238be680fb270c10085d7056e018c01883a7029a273c2e889d50a76276c3d180eb0d1e041c11a842f13921b4c2b7818d00fa1ce407d80a480fb2a8c14d8781077221bc439887110fa202c431804905ee136c26c807d1c0505363f292470f7e0c1431240eb8062270c29d89db00c608044e889d51b6e436426783a7085e2d545ad814d1ac60c9402c83b90f9621bc2a781a107ae18dc4e7406f83c601ca022c8d113b21c7c3eb403193aa14ec4ed82b7006205a44e780450e7236dc0378cc1014b1a9c24f80ea808b01144e1848d13b208042eb853b13b62a8c4e2834b038e0294133c1510c3601e2052c0a500e5071e1e2861909a60e7c22f8157060613fc00940a58402270c2eb853b13b62a8c4e283c50696134c64540458ed208041a585d7056e018c4e1848d13b205a44e785d10a76276c4ea8aa3138a0f140e3845d006201bc15f8267014a27240228b10857f08041a585d7056e018c1e281c708ba11444ea826708463f6c4e94267809e330413389d1209615120e3c7bf09a6118c23081c3060a1ae20b4c9c3091a276429d89db00c608040b48aa3138a0f141eb4169840212344ec87e5056e07242eb853b06961ce46da81c70c460afc03785e70cc500c64e1848d13b2175c29d89db056e08041a5806f0b3e03ec4e781c90fca179c0b487391b6a071c03882bf006105a63e38aa307c227141e2846281f7270c4ea85d70a76276c67a86b1056e041c11a8201085e174474e8ceb048a01fc404888110ca012423489d11b6e1f1c07d832502d111a635885d70dbe2c444e440fb8ade03ec35e4447888e0c9c3e543d78fca143c3df406f891a276415b85d704020d2c27181c90fca01bc1eb830508d1138e4e5853b13b6273c15a84470f8901be4e1848d13b214ec4ed89d500c608043f2862507ce1efc03783c51d7a27141fc8d6d15460e444e9873904d63eb2246cca313a90ffe23f8c81048d018e03182b686471a14346866b053a009a15bcac709510a9671e85fc852f2e2c554420783920adc398406380c612a20a1c1c30c360322031c1070e1a270c100842f0bae0d2c4ea853b13b623440a1806313b2436466089cb040e273c53e82b518061f24308860f064e0ffc20082a50b561ea414e87851565081e660804f039217bc6e08e45040e3c9464590b4840f1b7c32e865b040e15f4645873680c7050c2eb89d50402018c4e98db9052e273c0e485ef056f1f9415b87350a6a00c214bc4cd138614ec4ed88d10c8238945ee8323056a330425689d080c7050c2eb820106962aa439680630386071c4e782970c3603244e242978a76276c4e18aa316de36dc66089ca8193054412c81870192114c18e4143869608042eb823513862344083853b13b60a5c4e789d51392050c38680371b6a018c0ac85db0ade1da467587c90b4a2014024856c852f050c4e487690bae14ec4ea8201069607243f282b7091a0a5c6da872d038f134c0e3448d8c4a1f9401884e30a6a01ca14bc5d70a76276c468870d046a080421785bd0bce272c248858521661a34898877b0efa0a5c28f8f290a09050e4e489c311a2175c29d89db13aa1c3411a8201085e27640a18c030c2a1e4a0a1c9c913aa175c29d89db0e96276446887690e1a08d4100842f0f4e1ea40b881430f061c342eb89c30a76276c4ea89d90f521e9c3a48201085e08d43b488d10fae0d2c246848f8a3e158c0b88607139e07244ed88d1085e135c1fc87d10cb5050e14c850502862f1424788610cd6253c34647d78ade00dc3c1874b18061844307850505321ea23e8c9d911a2276c3e887c9139e179c4e587d58c7605e23e9ce390bf9140e07a85eb0a050ade18282b7248d1f462b786d30c82276434d878305ce259a3c9c6d30f5215343be8cf505321412383c7ad0d9b141c2fe450b8cb615fc2aa850b0e0d063e2f3825082b30f842b785db0d9a10bc3b28bfd02b206a40b5818f08be0b9c3c187810e461c843a582a48ecb))))) (q (q (q (ReplayFast.packedGroup 6 0xff426440c3800601340f985e3020a375453183bd00060fec02680c30bc61ce428787c100f22f843668d510b6a114c0e580fd05f21972061c003009a030c0828a0913e6257c06a8b3c820b030c001804d16c615e42cf8641041230843e287c707e637541708104841337540fac7911b6d07ce2f18aa10c05075e50188f913da4bb41868e7303e9030e17183fa80bb110c2f8843e809b40d415184fb0006075c89d804d0c0613bc02e89f922e628d202ec4cd0bfe1904610858b0f8a1f1c2bc8b2d0b8616144ff83ef048e01fc0d08665108a214444886970f16030c0ed805d083d01360268c2113f1013626686411842162c3e287c70b86280c46c863907e21b1c0d0880511220f9402e85711cca1e044d5804d086a090426f41d7a27613ec1fd81d71fae17fc374858b09ca18e40f98743244507ce2c28a0314ba1a843ab8665048e1e2c42a8315065a094c245847b09d63ef20ebc73909f6000c0eb8a3903e60d641a889b10c5e278a0f9c9f907d21d2c39c84e313f20fa41048edf0c5e1a4a0ebc3fb0d1e1ce437480030b1607cc38b86c708c618bc501829b13da075c20a41f380060f743c8834d00360cec69040c38342224407980c3092614840f9868c87bb2d8c2c285c30b161d2c3a481a1008a17fc3c889c507d21a841ee8ea101e507ce342866b03e513ee27d82a289fb091c0d0811901e6124c62544eb8a3613f2176c3f105da45c475384eb077513ee27d913a89ff14942938bde89f71e4427d8b6307f6272c00184cd0c8217fc05684fe8a07078c29e44ff923616142e186c708fe1f1c2bc83ef00fe0684428889107ca017489885710ef6399433d878b03b62d544e841db83b6085227dc3fb0f2202b46db44f789ee22420f9c783189e0bcc0f944ef942e3084501424b8916092a1eec8450b863a84297805f09263a8c1ee868c89bf3964610833b131d118e50b834b0e1e0d6c156899e87f740d43c892810006118c3c88dd50c0613344ea84df0d7e1d9c2fa86d52162167c32087c717ba15e41fd44df93a6180c4e3864121621f1c2bc83f30ef62edc57884930ca5118e3c8864100064a0425489db1396271c4ea84cd0d8e36d42e185850efa1dec48d82ed1d46089c32943cd9122137a171c4ef0a1e1f0423180790d9a114c1e6827f02ae004c069839d05c6442a277c72f08c5000e00182a2896315ac2938782891f19947ba84a70e29000e001903488d322a43ad4003800644ea045c5d50b0a385c5f38d910d42022a1fbc5850069000e00183e907ee00341f08fdb08c511760d08383870603cc3be43e581e60f92001c0030f8d02b628784690ec21d7c055c52d0025000e5b183f70156167c3a1873909a202b40c4850f0f8201e436681e30afe004c76f80031c0a04b40e5865b091e11743c8834c88bb110c464845c891f28946f685b10f22134c87c445d8e921d0c25840038e7211745708199091e000c4fb8d3d13c1000e2ea8edf0b3e1d243a18003088612c6258887f10fa13ba258c7790eee310c2588b9a8007167c00188d51b8602bc46c44ef900a146424885d50ef21ddc17a84db17362da402480c105fd138e32085ac89bf03cc061c57107061e0a056c74b0c82167c2d640ab87ee2d8c26880ab0b164962055c0ad05721d2c3a487430e721ba432087a3008a091442b880908d202ac1ac835b0092137c24884db0eea15ac7888b9b16d2255c17f80c30c2d137e51289af13920b5e7f78b49034e0b5a26cc4911e6e136c898856b0c2d02ae2d6884b03420ae42ff85851d4203cc26c89f70d4214bc02f849304ea166c055868489b3215c4228f371736360c30b866b1d9a15ac1eecc4f03e502b6374864109b202b4104c20906a20772104c58b13c5077607281dc815b0ae43a58749008a091442780ad13ee287c4f0830d130e0d446338ee71d4208241ee40ad815a0d444f189dd11aa108a056c1a10b5a17fc056842313b9039631d80e517d1136639c8468891f1e4400d448da262185a056c5ff0b0a3a846c880f3015a0bfc5cd40fb955203ea234c26f08c7143c3e081e308a63f4403987b302a2096222ec1890a1e1f0403c86cd03c605440098aa9223201ca228c33319da1142187c787061e415c14f44518b4e1d62223c2ff0f15108e2488b350af21b4c2c2858b2262166c03f8247034203cc42e8d8317363924055c78701560bfa20fc5711cc90fde3c8874e877327844f68b9713d50e86839908086f70b2c2ef436f9b26271a192c32514210d364e3835b13150cee1b782ac866b274c940876912950c9652c83e913f90c260ea8026851f232421e843f051e401c4d2428f8f921f1c59a8edf058613240db81b5051e263a14dca7107d2280a0d5c43d087e06ac14d42f78a1217f2141c53b0d9d098e337828304c50af60fb82bc85cf324c58d86df0675087650e83591381019610e8064857b08744b1834504be069c16a8428830b0af4078835103090b761a68a8b0da90afe0cd88c2856f08ac032429b83620e0a146c1df1c4a28da13cc6f70de21d4427d4271a59e1dc416e8eb280c70efc03140e982060914790882d01d109462298702837f06fc281421f84fe0f6c0ae421b87b6071a100c283150d05363f2814d083e0fdc2be8b14838f09fc870815d0bf646c2075c3c500c7018c45e875f02ba086a00dc01b095102662f380988193) (q (ReplayFast.packedGroup 6 0x8bc36c87c3208d02864e180a10e86358c99140c38002028c029814d0036030a050cebd0036270c0e391431eae38b45dd8e73048a028476141c7928639e2051c00100a6053475e80d111a2006c0e3860701460034103856103fd028e00085f90145081e52989e701c627f2100c4530aea120a051c5b30b6a028c6088604838f0004029814d0036071c00689cf19d207fe4e180cd8b3e2a8c1fc80cc838f17e42fe80790146437a0a6c003078a03bc0a487bf01d60534225844f02ba08041ed414d8cde000c1e28cb51fb623dc0ff91ff08b6098a0a4c0ef00061ebc5549137029214742838012820702b42d980a30bf903be001861b0c322aa4039827f043502b600180ad0c3618643dd80730062071a056c00301d61ebc0a4825701dd02064f681df224d000604080010bb226942ea8a2f0b8628fc00187b913b5020604080010f2202b470285d91315020604080ad02060532040c0010b7a02040a68791003602b42cf8243040e00342ec89c3040a269a0a6c001041e02b600085bd00061f9437a81c90a1e1972040c001015a02040a6420780061f940ae8fdb11ee1894103414d800616f415c86f5052e0532056c001015a083e2de80030fca143c3e085b30cb214a424040ad8b7a000c15c80ad0de902ee021824f0baa3304514400b8596154a000c79113b6002c00080bb16c61e442cf864113a2412c6db8b0f16aa02141854207829219220f9c9d11386412c6db869716162c3c0cd81148207000c3f2850f0f82040c03c81e308a638f4608848880170004040800a817707cc26840818006143c3e0810303c637542bf8b15041d002e81a879116c6143c17189d280031e444ed80810002002c00187e5017600345b182190f2219043d1820684331e4412d4207939638b4596858d048e180c3508b0920960bb477341038a1e1b3205dc003078a101c46380bb11ee32d41b58369050a08c497e400b80061e444ea860300362c2432081030f124aac071850f20d20f141eb8aa902a2002a081c79113961e444ea8603161227448258db713862d5457e91d901ca08ec0814081810240d2056c207029902063c889d504b60202000c79113b608643c889d50d8e09cc056800d1c5a096c00042db99220a9636685408003000c056800d0d42143c16d825711a21a3c3f286410f46272c2698b2f0b1a3244123824511020bb43c5866905f2133425784a10002262c06082a485f3192c04b85fc85db215c3c383150b72094c245848d216509ce3c889d50a1e09cc83582e389f24b32139c79101031b1c4e98db52502272c0408c391c4a2b9c113858d03a60e3414882728433143c3c8821913b50b6e1768002843308645b187910036234432080ad1d7a00344e180e39c5a39cc1fc8943154634f42d6804501c6168c223421996c61e4400187e513b6270c00d82e31d7a0be4834821905b50be66dc878a85c7000c1e287bf05c6274a0a4c003078a102c3df839f02922aa2176c0c100f20f9c0a58aa885cb1f4c59042e39c4a0f842fe8ab1228d0b8638b894b14c9000e29d8002859f0d441f58ced0f0e10da137c1af0c41099e0d088250ba2015c35a866505ca044c2dc921924e1085e0da83ab087d07a62c4858702260d9c43e830715de07a20fac6670e3207c4343411587c648a207dcb4301ee080c93685ba819b34f400280d5020e0db2060c6190b9d008e1f983f109f9000e3c880030951002e8c7851c800744ec3d180030d4a008c3c8800b139e180c07d89d50ba22c246b880cd0b3e030431b86351ae217446108b0913a2412c81d8b5b00b20bb427e824703260f94442856f24bd03ee00186a503ea008e011913a81df09bc13380fa80bf0d2c173402381de017c17085d116c6000c35286c70f2235c431488d1004603063e5924d1e1a0fcc1f8856708b9008e31b86350d8e35c400585d10f8e0fc41239169025e262c1b7836d01aa044408a80c1018a008c17f8bb308d503be02f82e116c603362e880030d4a1b1c3c880cd0d8e35c41de85d100ce1f2c78683f307e21172066c6350ace493202fc2e116c6000c3528739019a0be43c8800b042e1d2c3a485d100be1c8c39087750b7e011446883e480bf1d2c3a487390ba23c441718f0d0f920fcc0d082cf00be18ac4e480ef1b5a15dc4d342e38ba218dc3e1804505c60bcc8da878285c73c4418089570922124c4e4811901de18f475342178e720be43c8868f077a1d2c3a485d100ce085c391834c842f17441de80671e1a1d2c3a487c907e606840c982cf110a272c02f85851c1212941718f2c819b2d8c1bd80030d4a0b849a9874b0e920fbc1a88791042e1c8c390877708862344066421786a20fbc363868f0f9e085c39c89c9097a2eac2d985eb08b10f9606683dd860219421dec5ff11c90dee00186a505c24d4c3c8806715fd085e1a8874b0e9215bc2ed902b179616fc179804500fe21144288d0d042e3a3a1a6c7210eea033432742f98d622d4438b42e388ee2b42170c00315190b3e78681130c1237f215fcbb708da4b32151c6a51afe440a120c2bf0b820b3c1bd42099d2a1052082c7e71411030e00685fd1c722c844e1407d86a227ca026cea30a29000e1518003009a01f43c88e05069901f6001879100f9000e5b1800307f601340f9859f0c82030c50e8dd51426360433282e313ea38b48b587c7010a) (ReplayFast.packedGroup 6 0x32635d874319ea03220b2c63b07fa1f22064c1190a0a03243c040eba08e1f14832819b03be496c0758a330796129c0b244858f1a4742087ca7d06d609cc15a810f0515065e53e89f9228627dc087c197021d120e25a84b90a824972240c6d719d207ba007c41b001d11ee2ee84c888db0424506446b8a9204244fc4401802613040d143318e9601143e68401066111962038edb20020e7465581c108c9118e3d3845d8c0e02aa22dc3cf081e4a52000c0010c85116600092ae88ab000422a444f80024a72225c0012389111e0008626888300048c8443f8002195a21bc001098d10b6000842c886b00042734425800212ca210c0010a61107e00084ca882b0004270440b800211021cac00107290436000810c87f70004865412b800204aa110c001044104fe000813e828b00040a2417f800205fa1f5c00126610f9e000934287cb00049a243e3800248321edc0010b8d0f5e00086b6878b000498743b780021d521d5c00122210e3600090c482ef00040bb438780021d021bfc00112f50dee000912486df000490d436d800249ca1b5c00120cd0da60009174869b000437c43478002180219ac00122b50cb600090828657000487a4313800243c2188c00117b50c2e000892a85ff000448042f980021b9a175c00114d10b9e000869a85a700044f842d180021a42165c00114350b0600089a2857f000453742b58002298214bc00114ad0a360008a76851700045164273800228f2135c0010c59098e000873684b700043984253800226fa04dc72b013508be283860480bb1ad44078ddd0cca494c1178edf07e60254379805c845f1ad43328085101e07bc03f83b510ca0b043d5421b8f120c542c6832d0326091c44788d304a5086610c86c90ef9086609188af19da1414663875a841f000453486010c4e4b345ee8e25058e152c28b819b0cc10826296820780621b0a0ffc3f11add07ce229870a838f0fe473982088013044c01388870012074c13c41bf848e01145788ce0831b161423f804d05d6039a0baccf50f52039423f80e703420a64448859282a7034466a867282932f445e4802f05960cb20a1c33301d9039e2c6878e8187000470340c18bfa114c3d940ad88a61ec2050ce670f5900063c8800081230344003849681172e5c33e4001895214ec3c8800113b5019e4f68ceb140647941fc8b6f000900862a0879a803711fc04582d080031e444ea87910001000e2a0869c800302b4010809100360c84000800300ce039c11a80a12162317c0618e2d19d23a7488a8245032618c4832884f111e28dc0a98b54814316a41db87c916620a32033c0ad0042024400d8003138a101c76d80a111ee42c403340a180060dac0008edb06263f847e780d50456476c2608509090612145db90fe80cf09ac57391868043024400d8001000602b405080e7004219cc24b80f7018206fc61a8424804300840838321085e38b46748e9d0186019c5878a35031a020a061c0f71aa216ec2f5849f02e9008611a86c706d6041c2d482e714fa38b46748e9d0342201402480211622496a010c2250f921f141f0873900421abc06a849f17ce309450f40a1803602844e240c18bd62a42056c001139d028606080028123000400d80030186024407389c5080e23dc1358db515ce274a048c0010186000c00d89cf015a02448e78e9d138a0284168409180060da41e28407118e32ac47b80911916258c14540ad80563a744e28e2d19d202b2050c8550141030e000801b0006030c07389c50183101c4638fdb02a2030403940c38002006c00189cf0d8e3a7406181f3099a050c58482350642071c31b89c51c5a09144278db713a2412c0a4903a83e7273c0a18175093e17e40e385b300cd05d65ad8174838f0d1c0a1c2fb00ce0edc3e441038712389200dc791003503a618686650bda1e2c11d858701d1006e4ea8791003503be6c58f3703da0caa01ac9e713fa0c3447682068037270c00080351f2a000401a801b1d7a234410382351d3a33d47398247048a20cc42780ef138900d63c8803513a903ae2b78764806b1e4401a89c30002273c74e8cf519d602b60c9888f01430afc4e940358f22000401a8a8d014202b44688e9d03e502b655480eb0005028600183c5028500d601a80a1000243ea01ac79113aa270c0508035070a469438b8db52502274c19a89a71b7233d43778ab30de207d40f68416806b1e444ea80350002028406889cf0c6a345c46480ad03e500d63c889d5000203440508d171192273c4e18103038e26542c28ceb0069071e73d89ca8207000405080d1139e000c1e2810306fe345c46492070f8a1f2474e873907c2071c6d681f2838f16bc169933d0a85040e4e785f90206181c5fc414983b612b2077cd63177634f418683f9062102863c889d5000202844e791a70c6a36d44e989c309ea0afc42a80c88143000407780a1056a071c4e140a18002006c46880ef1d7a028410381490c6a06cc0f989d48367108467b803918221e640a6c4530c09052607780a1229a1f1439c8cdc81df0004061c003078a03bc0a48cd101571b3405540a18f2202843a740a3973627da050c7910002034402984d1046a006c468814d1d7a028c69d80a10186181c0ff822f1c5a081c74e85610eea06841c38651132a06cc07941ffa28639e2061c00100a6053405180c3001a))) (q (ReplayFast.packedGroup 6 0x28dc0c689b884df41bc53282e118721a8418a802884ab375435281038bd2423c2ad83692356040c7604039849600140aa88c904aa10bc26680390e2e02043208dd504ca099c51f8a71026626944f9871f034a351c11385a1009a0c3408c84a90679099e06b816504ce09b6596817884cf267c8b389ec810300140aa88c90d4a156c04084bd164246b44f389ed0ac236140bc4039800a092c12a842f036600e40f04265899a28245018f7b13ba27e4834859123f61b1c0ba40398186190400281b302aa00e400681ed0c0e14cc2868147017e16645eb80d7026507b606180790bfa02e40a581e3028d07860028155119207b42ad40818d4a29f404088c90e3e1e9c3d4817103c227f44c7914313ba27e48578d0f0f0a062a0f0ca7d119207840f48d471c5a05948b3848313cd0956002824b029b030c1b080310a820a1c8fa917b0f362fac115803f8026053401f424b8186001400383730006092c0618007000a0dcc0018c69004a1c5c4a3908f0f4e181c0068f11075e0364127c6a506d244e48d58e2d173a011a125c031000900b60168f590b6d08de83d8a08844307c426b41ed83da078206dc0db13e507b60f481ed14b227cc11081330f3d07b68b380db891a279a066c0050bd2251c21b8335235a34f40f680db0199086e143821797d601e20f6cb9f133107a651f8a3313c608dc6eb8ce9215e1b5c1fc8e95023219320f0c9a5133226345b78994800b14ec00241d781860d8c03241cf8e3e294a0c5d25309ad054e0e5865e8293089c0264139818607241b985e70271015e3a18f68800b015c15a8665000a09cc146854905fe0fec1c380f98f161a8435a866524660c542c685b90bda0524125821a81af01b44f1403ba0ca00ea02bc005001a015c4788a63146a170c2c28b2f02ca05e452e4057801a001433286b51612494c02b8a3f02661a843c591f90ad2170c18a811300522bf4443869f0ed6237a02bc6b50cca494c584800d000a133c778813f008641bc2b480e6808f28cc339813709650016023800500ae048406b8a63141228744f986650d6a0eb418680950476494c5de83910726062c59b40d7808e001402b812108b2035c47880931425035e023800500ae1164090859f0d6a2c246eb848100da024c4ef4005808e167c2a4828d000a0b4c320806d87f20c3407c894280af01b402b8641008e167c06b89ff13d20fe4186803b01f33a5459a846e81af011c33286b5099e021422c81d707f20eaa068c61509ad031e061871b0bb2001c4c740578186011c04886a5008e015c4ff8a4f13d2375c30586d719d642bc6c2830d0949015e023859f0cca1ad402b8ef124a6021422c848113ce0954186846e808f011c15a828d06f6030c15a828d087e40ec3e3820307c247d2023c04700db298c48280d0808f011c03688f113fe284c8ac8093875a2c9404a86131bae356461085dd073610f2036c04700da19042cf86650d6a37745848ef1010a1164063840b09ca09b423d404780da180c04989ff14c623c421783211bae03e44db8a5d180638b42a686151c0a035c08c899b235e28940df804723aa12b207cc0f90e3e297207cc2350f4e1ea4309861507fa03e419140938d6a2c2404980d194124a7c33286b523f2031a049c6b5161219940368641099e3774068800d1c0a031c1f2824f085a035c1ca80470922356c04986c503da13da06bc0c30bc62f848ef40d181861ad46ee8b090cca0d840368e0508b20ff402980c70e1a251c337839517b207ac1348265060a307c3a240c78d6a199492987a91f7a0ec4245811308f21a7a036c06d05fe0ad42a4828d052e17b46748983048e031c1658313042e1d8c1808266818f0ad4146843f090901b606b83d9161201b40f082c90186199405987290e56167c7788085018e1204508832501f60eb4068828e818f02cc4fe833513ea1d7423881ce80db035c1ec8b090b3e054c5318a59141201b44e0843719ce19948fc86d7027a07a441486a10f1616642cb831504de031a0a9c0d707b22c2422c8dd7059a293c5cf85d10c161b5c6c290af0e1a251c1628c2b02a50b366eb8485090235aa0a9c0c306c2094434c87030e0a141c0f385410681035e11a80d703c21ad4059871f03c22c240a982c9941210dc89441538e56054a0f0ca4f0c16490a0a9c05d13ea120450840d7818612bc98d8153004a035c46486b513fe293c6eb8b9f0c161b5c6748d85215e0464089867f0d0219dc12384f10b2e1f1c3c4830705920b340f044af8d4a2c2422c817706de2e7c36b8ce9130617b404d824688df39cc26440d78d6a298a017cdd7090226d456689e6800b0bfc15a8549051a0a5c169832b0d6a199418680a90f8e2cd40178ce9177634f403f815f000a035c42e883708de058c7248688894b3a546a54485a0761f1c10183e1068111f604f83c38af2039a1e0c5d50bb2012a194c50d0b9d05ae1e1848504fe47ca08bc3c119dd03662bd847c8017173425780470016045c3d5816b02de0ca2005cb2d008e03642528119008a091c3e38f290015129631d84a4896b046402244b3a3f6039a257c72705e21ea414e8d1281b31c942b587a70a460362256c03d0f8a1f243a48dd102f2163a254cced1d5512966e887c8891b04244f144898e1a118a241ce9d048e1fb408c43fd8bc6120c2d943cb9e8e2b04055827f0f59) (q (ReplayFast.packedGroup 6 0x192c17a86a70886127c0c88c250db905a60618363044a2d242d4900500a60af407e4167818617541b080390e1a113c6c18b6912ae07ac05f8607063e0f4c0f182a504ba0c720adc2bf05d60fac2238a9f1c49038e01682bf051a152417f800502b60b4c5518bbb0e72080c6d6827316de038a0adc02d057e0a342a48e2d076e0bfc002868f06420274129816705960c4c6ac82f520462cd42218ea7032201fc122824703422144404815b01e6350c2498c4f0782147c4ab416781860afc146820f1c5a0edc266868f0072113c0b3827307f62cb40b286a10326091c442816901aa2c5c14383e10ebe141c3e489230e0e0daa0b4c3fb070e09cc17f831109420bb423b8ee682cf030c1b0809d097a37540a68d9b02ce068c173833f039a08b41534167897a172a00dc297051a0bfc139836b00362cc209cc113058a104a057c1c90bce02bc32d90930639035e2c280e680db05c416440318f561edc2ce402d8a7600c401680a3006200b426883a102061904847842f02720ebc4a38f110f4e181c0b880050d1e01b415c814b0c9609bc1478167172e035a0b3c169030e059c2a041878186085c58b416981860d840018167a57e17f20a5c0c3046a03fc55187c707720f847f740ff89a2251c969924f016501b60618641074200142cf806d07720d840a5864b0022053407f80fd25e617f20a6c0c306c20d1458b85bb082236520a5c0c31fde0f8461584ba8147251c3d48c6b01460eb43d08a0a8147199c0514143a0e62e1a09cc9471e2217a43d481711402199c82b818a820b1c7c788409381860d840088473162e1e6c07e875f089900c629d802d0062137401a82b9077a024c50489f5140627e48348f0b08f9024e0498a1d181629c2049c02d09a20ef415c84dd0126348c3d48f591a8e38b40b88a0d08f2039a049c71f0125025e7bd813880cf0b5c06140358c0e14ec17c810500f217f4849865f0cb2179c0e54031805a001401880670e1a1e9c30380350c9617f437d8096806b14ec01684d100ce1c343d386070f5205c47888031085e1ba4002868f046a0b6c01a86410272035c53890730a9a0c8a09cc7a70f5205c42688a0313ee1534059c4910645019e018842f0a7600b426886e9000a1a3c01c82b9077a00d432080670166035c5389073147e27cc6a3854d0e3e15a4342830d0285035e06b816504da04e2071c30d01c504e60b389ec816700b41de82b91412280c4fb8f7b13ba27e405189ab03ba15348fd811d01d9019e061853b085e00c40028039006a190401682b900ce181c28685330f4e051c7bd80bf038e3aa406b4067846a14ec2178031000a00e401a8641005a13441de86e90d1e00340338a71145e27cc601871f1a8e15a4309830f0431019e06b82e502ca05a44f64035877a1a942ad80db03d22dbc01a4031818600b4268800500621c3422787a70c0e003409c80670d9a01e40598b6b050d019e061802d000a14ec018870d0f4e181c93c80ad001a04e4325806706c20a941a1801101f904e6061870d0f4e181c3d483a7089e010403c85cf025302e40a34031800a167c29d802d09a200e4018800d00ce190405980790c0e04a403690a48167190402a80050b3e14ec0578155182216ec24f814d00da067a057c0c306e6179c0e490910271019e2cf802d09a21a940598067020e051410283f9015e0f943e740318186001401c853b005a0dc411b800d0062181c3d583a700ce143429987ad028e08e418281fb211202dc0298fb90d4609a2033c0c3005a1e9c35280910166073c083806719d23a7458f81788063126401880cf03da01e42e7825704661c12059c6a5016617e46078128819f00c406780990bce072403c85cf0ec208cc28540cf818614ec17385830a060f4c11c83790386033c18181870296004a11cc0c307a601cc0a383052112032a11bc53b040208e424e423384a208cc039911904fa1874009423384a2052c885814e8417030c1198b4304562d1c06590be838f41cc8af419f945e27048398df51349059e18681c6829b27844d48efd131902ce0a285f9181d00e60618361029a00c4001402d8a76082c1de802d0e3e067a016c20b00720ef40b380b30f5200b4320812b04ca0c347ac8a1701c62872105c005097a059c01c8dd50d4a156c26e8b210289078666081b282cf00e40028167013a1c5c0f08f11033e08dc01c802d0f4e1ea40b880b30c8213341058f59075e26b40c68a0c841700e44fa89f920d22bdc1e1419f833e280a0f0c1671ef60ef438f819f807229c4049ca170536024a04ec09d0185059e01c80051baa1374082c0b301031c7c1b440398a7600e412d80c300721c342178005020a001c0aa87a90f4e23240b8808103c2190413283af04ce28fc5388133134a27cc05382270c26037c1868119066639341234081800a37540d98717010104160618039089e001438683610a561e9c30387a9074e033408282b704160c7c79a85fd016e141c1434105818614ac1b08dd505ce0a9403b819f162d033606183610d9a000a01cc039049610bc0b3800502aa232406681e10c8209941338a3f14d627cc3338104819b00146ea80cc82cf001401c824b02aa095446484cd128e17a484781710a561c5c00683af049e1904137828f138229ac0998167062a30e2147c3af02e20a3c164c73d17ba38941c482ee851f) (ReplayFast.packedGroup 6 0xcc34780030a7e011414b82bf06d6006c1398ce91c5a020a022c005005e10bc2ad8019046600cc352810300720f8c06640338d4a03a40bb402f8186041c2ad82e70d4a00642178005069600cc3258497008a085c0b08103028a2c7c0a38739005e0dbc35482d901c61c141e98263056201dc1c7817e805f1a9438b802e808b00cc00c864b0d4a1c5c002834b1a8a0f843e3873900763fb4353403b818603ec1b7403381860604003401f83de4a9c1ae8074803310bc00282350032190401d801f0716082c047837700661c7c60186c7099a1ea430a8613075e3c44716850502321df43c188930e9215c2019c3770416134438f8c030f5218543098323092208b4019401f818600ec00c8641046a10bc083802509a2007c15c80970a920a34169832b057e0a2c1fd82730f9211fc31d8aa319ea011412288571012012426c401f8186009400f8019011204340328346812f0ae400284d1012e031c51f8133145e41cc53891fb0e3e0c5c09340c785720ef426880c71a8e38b42a6856902460464436835f07f2250c1ff85ad143e0654248871f06463232063c4d1145212449278dd70ad20fb2044c0c3004a08d42688089141241cc538871f015b1ea460183b10c260c8a044c0c3004a022411a8097003e00642b480650296423a044c0c3003e02ec01d80c7004a022437685d51ada2782044c01f003201960618025065202b201dc01f0a56134401d810d0516059c1a3403b8186007c075852b044a014c85684d101123fbc002834b007601947c1814f0286141c336414f818603ac00f801902aa14ac11a80970112033c2f4908f0c2a052a01dc0c31fde0f8480182fb007630ac0a140eb8186007c044853f1fde0f841128321003208d42178005020e0094702835f10d221ac436880b0092053c2a480eb0519053e26882b9077a025c0758a3f145e29c48fd924f1a8e0462075c4d105721f1c39c86af093e03ac71681a102ca36a450f40eb89a236a4514408f832e001200fc0c3003e00643208235000a11641d580eb004a00b42ea814f011e04220a7c163051904263018b090ad204a408492b48253180c52e854d09221c7c093c3230f5104264a183f90ad217b42d686651bba0664108829e805b0e54517401f803208d400284590c0600b421685d91612007c09f80db8b0a023c15a80f90519023e2c2860323f6016c5318a71166619940d292530d42009a02dc603161211fc0b281790322297200fc321046a103c02d808f0a7e0bf406d82b5051a0a2c21f800107ae10942f6801f03361ed206dd2b70a7e180c58480cf0bd2473c84786130e8d033e06186cd0a0e14cc28681290c0900b60618603064208d42178107004a38141af813f10da17fc03f802d056a10fc22583e680ff298c517848f14e100b623f816500fe05e42f68a5c803310bc084801903721a942ad80db077a0fe44a18b3503be300c3ea91388033042400280190416053c3058c0306ed0066061812709a204243528235020e02442ad8019052e0cac145810d057e10846748b351c5a1b9426d40198186049c01681090d4a040c05680190e1a3294020401983c6173c38186070e720062056c0c307a6127402080ad019e08e40c1817b1e9a1712093c0c3021200b43528005000e082c0f081028213030c01686a51fde400c1f080d50f921f1c39c803b06d6077c7128c0321fe181c152403b9fda406a016c005005a00ec075c3ab06aa10b201dc02d00764c6c19086a5046a10bc0bb8127027e03ac084843e824f030c029866f024e103c02d85f9214508de21282b480771a942178177007603a609f86310212000201dc6a502ee180c584845919d2133419082350b3e103c02d853f06de17b40c98247110a00ec15f843f07ce19945aa8bf10f6a1a2201dc6d701362e7a016c235005a03a43528177007606e20b1c2b506561092074c0c30b3e00b4012931b020e1a9422c817707560fe43e486350c6e2c24074836e805b030c0168321004a041c352817702c6043a016c0c3004a4c6c3528005069635141f087c7005a10fa119c1610d66085c06d83531f5108b61aa89e083730a3419581b8843318fc061421784a60d4c169420b85a60d5416042059a8a0e9407b8b1d041507be129835d058103e633280f883db0b2c1a882d280fb01f450e41e98b863f320eec58b03dd07662ec8990839b157450e41c785960d6412941c3935a10cc4da41b986d61f220cfc9c106ba26920cbc98f06aa277201dc0c30076260c53e842f000a041c003931b1612065c36b85ed19d206841598869066e0d7c15d830d07f20a520cbc005228627e40cb89f70f920c9c64241919bae07ba0b1c0c3046a0c8453e842f000a041c012835f263621ac4368841161211ac67486d703720cdc6eb811882c326d41a989e6828f051c3e3414f93ce0d544cc414582c2250c0a241478c6a13c2038c9b506ba2662016c0c3081e016c5a180f708ae080c2dd849f097e157c06580bd029e051c0388c1f01c6317c0168aaa81c714042e7405b81864a54143402d8c1617a2002c53b005a0afc14685491c5a0014169832b061a35b45dd8d3d1ce62cd40af807f106e2174186816303b209d4149805b23f9024e04982fb0c950016002802d057e038c14586d3051a152417f820f0dd204342ea816705960c4c6108d5908461ce4139816904a6)))) (q (q (ReplayFast.packedGroup 6 0x30a041c363018501fe1b280c280eb0dd4061407186e6030a036ca3514b61614597839702f9010614585d5051a001c1658107052e121c01e841505a62cc459a87c702da09846c8403d851a001c1658297090e0a2c2ea8107000a0c84020812f07f609cc1b583111b222cbc01e84268083030c190828d020e0102014c94714d62e1c23c866703ea038411d802880d327ac4f1847f0b1605f2033c9df00a22852032ca37146a02143bf40518cce1e9c0b88005070a3c444a5905724a6018409184d7111e21741f78aff167e145c3e7875300a1017e0e189b080a711b45084041821e03ec15a403b8c261ea40b8832308f24b1c248848b0b2a135414e89e10ab21e2a00cc947000a0e143d480190bd20ed41d991ad06fe0d441f787cf0cce3a4482b80268073030c1ba86b1016a4c6a00fc0c303ee1cca00dc22f0025001e0618005003e14ec00d82530e2e0dcc1df803903921014020800708aa0a2c086803b12e6362a01dc28b057e047432082ff000a181c01d84ed02de44c45b483fb0e1a02ac2f385cf050a142a01dc7210ad608fc25840398186001400f853b00360a3415f825305fe0dcc1df829705ce174401c91a9000e0b4c1078e9d051633ac67a80ab048e181c077401b8186007c38b800500761014003804100ae072400d805280af041447c401b8e2e493c248842f000a0e1400d861500ae251c847805f258d015e9278491085e00141c280570e3e1ea46c1805f84420c8a02bc0c3249e10bc0028385137627b402b8a5d00c61c343d482211b05015e248820d0cca373c639823b09460d9a029c6410e2e28bc01688e113c228a4601871f0a9a185423c8175143e179c09840418186001400f8405000e192c02a81c906e616f415c85d5027607f401687df0486019409a403b8186007c38b8005085e0e141738039000e024400c803b01861c5c2178005070a493c02080630e1a1ea47888b9f0f4e360c0b884d703e226d2020c71702ee2c24305801a807728a48e48c028073030c1b983bf080e11840e091f2803f14ec0618005004a00e408683470076030c14680250516007c33782b5087e01047ba836c8077030c1468005004a0a2c15f82ff046a0dcc1df8107052e056400f8236807314ec061802509a2001421783850072251c2f4908f1e22185430984d7053a4b1a01cc0c3004a001401c803b0c82134411a842f020e007c337802d1612010409f858500fe2cbc8fd858d062e04a42538c1701aa0f3c1d580a9069e015c064404181860dcc1df85e70c6607ec1828675023609a201dc0c3000a072401283730b7a0ae42ea802d0b66007c12184c301320574138813505023a6201cc0c3004a1344002842f070a006400f80c3000a10bc01284970d4a05dc019860b173e158476d87ab07561c7c018c60b1b0a00141c28a5d00d202a40d0401f81860efc020806280371eac3d382a1000a0e143948491006100664a385e90eda3c448e481712356199c9298bc509ad00365848005070a251c2f48c5f0f52415c0b8818a800b14ec002801900362a2c10e85650696007c10280050032006c10e802f038e07a47e685ff0b0a2cbc2c68179001900be50b83591375007e0e3840b06b201d200dc0c3000a006400d807b069600841128fef16920e942f981a708520b54017805302d2097c00f8db303d6068c1ed402f800a006400d807b00be00860e6840b06b610b200dc0050032006c0f6807d02421c3c0838235004200d43e4802f0e3e06143d4864102560d4404b40358d8e1c3a017c005003207b403e81210e1e1f2438f87a9025604147ab8351037a01c45064021800a006400d81ed0042330401a84dc8043001400c801b0242119c1a883aa8037030c00c801b0b520cec7f783e105720ef400f854905960a2c139828d057e1f1c2208422803f006403380a2803708d422c801b1c0a04fc2ff85c301b5006e301845900321a9420583e90076411a00cc0c3003200141a5801b005e067c0f78d17003e00841de800d1bae00e438f8c030f52181c036821b077a14fc0bc81650d9a28da01cc99f06ba26ea010c0211baa192c049814d002217a407e860705ed00be061801b0c8200642178005020e00e439f86b3042e001c01780c706a623544f689e300ef2cb4038c16502f100be06180190072001c3258055000a0d2c017801b0392179c0c7805b02690196061801325a24b6c114831908bd016e06185e7015e16cc3d684c503f208a404c4039800a0d2c00c802f00361c5c0018039051a29c460180490c0e03640a14039805e00141a580030036381401c854907f6056c024c04d0e0d00e600d8e0500321c5c02483bd005e00141a580030a7e00e402d854d001a15a46a38179058a05947128a1f146e12440b3405b80321c5c1de8a03145241bc51c8569249e12446eb858d0272059c5324039839217bc2bd8038809b1d7c2838922809300bc002834b0006006c70282b90af616f40e480398cb6181c2f487a70e1a00e2017c0c30036190400c800508b200bc09f8e050f721acc10b83ab072a0d4c084402f8e2e17fc2c285c3005e0a3453189c114e215a42478b330cca339c38f823d15fa01160268782805f170c2c2802f01f20ad2017c56900b5006e00c80050d4a006c0f78d1700e2007c08187970071006e2ad86a5003210bc002834b020e00bc53e82330642) (q (ReplayFast.packedGroup 6 0x8d400f8029044a03a47a484010dfd00a600b8321002210fc15a8c970aa2074410a40198a7601fc00882bf000a381409780d51a8a003c14b843f168e00dc634828a802f004415f800705960bfc083853b051a005c0e3825305ea15e400c827307f60e1c23f858b048a068440480f322621244341804b04910066008853b00fe0014702812f09e600f200bc0110a760a3419082bf000e0b2c17f8235002e09cc1fd838708fe162c2bc82450342213c0799131021a19ec19d878b087e0ad40ed8c96802f14ec03f8011000a04bc6a282b507c21092008c0390e2e01cc00c8007007200441de853b002e1a3c320802f0e3e013c3d387a90a9a287420689f3147e04cc30a83b3191e313c01485c3022636f416786e908d100be0398007007200441de8a8b0a76041c5388a17137627b47da8a3920de010c01785910b1a3d1404f8fcb01da08ec2154011800a005c074807f0072006429d80730c82001c08d802f009e28742068a3f120a04cc17a85c30f061ea41138e61074e13345b4864b074202fc008820701b203e2027c02f0072013c2ff85c30b0a1ea423f8e9f0a9a163407b804f0b86001c2c2858d0a9a1ea474f847f003219040028385135a135c08e82f11c1a1e0c3a58652809f01cc0038a0d11ca3f344d88c0305ea184c30a8f0b1e96313c2bc87490ee6126c28c402f8072006429d80730c82001c0838a71142e26ec01788f91472010c3d385910f5218541d9847f01ae04f424d858b05d2023a01cc06b0d8e005c002807500d6134402780070a760be400c8073007217bc01a807d0f4e181c32e81a90c2a1ea41de853914e2285c7da8a3901760ecc22187c70586035a03ec70d065a046c10481571c8a0282035c039046a14ec039800700d602cc04a8a1d00fa27cc51f890502661e9c2e186130c2a1ea457b82270646047c1fa848b07a20cca04ac0950bfe170c2c287a908fe3a7c2a6858d01ee02542e18585000e16342a687a91d3e11fc00c8641000a0e144ef84d7064633d414c84910861025600b868f00e6001c50688e513c60d441f787a7012a184c0b987a91e161f1c4268323023e026c19840b380d600e400b82350a761a3c039800714e2285c47c89ed1f6a1c3c51c80e50f9202542c887a90c720ecc08f832302fa1f1c228809b89160f42035c71f000a005c08d81890a764a7c00c803900e619040038107142e23e44f68fb50e1e28e483780bb012a1cac04d878f107606ec2ab4039802e001403a82350a7601cc00382ad0072036c15c83e10832106c08d87a90f4e181c0b880ab028603fc3e3404582e228a430980b2802f011430180c300e6006432080070a7604fc2ff80f101ce287400b840d091e03ea022c073000e14ec02280f1027e17fc0738a1d00d6005a022c53b01e2006411a8603018601cc3208007027e17fc2e187a91d3e03d40738a1d002e123c1ef83b30872011207bc5790edd03d600386030a7601cc09f854d0186170c3d48e9f0b0a00141c2822701ce287400b82410cca2ccc3b183091dcd039e06180070b861ea474f858501ce443a078c603018601cc0038a71142e23e452e8a390f520ecc1da81dc818701cc003853b027e4a7c2e185ff0b0a443c23f809f0b16026439385790f1d026652e872b0b01023e41f8448811b02fc08140738032179c00380050a7638140398dd50b6616d412184c301ea004c15790870502023c048864b024901ce0028007003200b43d380191c0a14ec1d58603000e0be400285e70c0e18542fe852d0cba19640e290930a5215540668073002609dc1ce903f05aa023404c92a30052103204cc0c10132489a046c075012e1792016c53b0e1a0cb4319827f01520d2200cc0c30f4e030c003853b0d4a03dc1b491ad003244e43d485ff19ea00b407886310766011a016cc810bfe0fda00cc3690c0e030c003853b0d4a001407b802d00321ea417183a7235602ac04682850ec23d1c092903f1b5a192a00cc3690d8e181c061853b0d4a001407b802d046a330400c80ab0f520a143b083a7020a07cc06983a2818714ec3528005005a1c3419681cf023622f40c481570102030c05580f516724b8c302820103c6033413582590b89030e53e80f7000e014c2198d850186278a07bc005005a03a4003810901ee0a0c77786a514fa1c5c02b811b0f521e9c1b4913902e22e7c508813701cf15e41d980e682371c34103832c81d3106c07440f780fe001406a80f7001e365a084c02d00fe001406d80e10b523d2411283e1083a106c35280130f921f1c0ef87390e7a300c35791ab0982007c8ed402d8a76001c352802d02ee04fc219910e81f70f7c255402d8b3e001c002853b0d4a05dc887860b0ba217a43d58561074e1e9c6c2870d01860eac06a8109005a08c40f383488187041c1a883ef0f8e05b40ce402d846a180c003853b02ee1a94887860b0f560ed466a802d025203ec061410f84e2030a031c0630185042616f80c2820b17dc06141038cea030a07eceb3018503e636d80c281df04d406140eb850e030a065c0cb0185009601280c281d3191406140e39e9a030a070cb490185036e7f780c281b33ecc06140d59686030a066cf31018503261e480c2818f0d8406140b5954a030a057c31f018502a61e380c281470efc061409983f2030a04bc1fb018502460fb80c2811f0c6c061408986e2) (ReplayFast.packedGroup 6 0x143038007003e37542fe852d0c96424c03c92f3004e034c00d8101257e4b442da810f198a1baa013c2f902a5007e30386a506fe0b8c1b4401b800e001480091f3018e02e443c80ae80330024003800b0032006c1c0801f0f4e181c002800700f202ac2fe80b9117a078c06c8262803f002400c800700360e0400580050e1a046c45e815708ba1eac1d382a904b209fc06080f90c0a060c037401b800a006c3d487a7074e181c06086cd238632d200dc00500161c3408d88bd02ae106c1cf83a708ba1eaa006c0050146001c063868a8013001c0058155004e423c2f481710036002400f894700f608d430984790646165400689a5147e29c44f98a1d118a089c1d983f4801b251c847800700f600340334027800a002c010802700521e9a013c0050016008400d8009003e1c3408d88bd02ae11743d583a705520e7c13f80c10c0a069c3d681e308a6086413540218122029200fc007000a020c07080db03ae2fac20d8d57016e007c84783a703ca02ba00fc225000a001c04180e101b6106c5f5809d034638e4302401b8012001c005815500ae00141c2842f0056003c4a3908f0bd205c4305861309ae0a7423c92531b063a446be8a6513d605d45354013a11e0a742f486130c1605c44a3805708f2494c6c18e911afa29940ba89ea801f004c0024009846a003c00d8007001605542f4908f128e015c0048dd50075006e007801b0016001400381b3003e1ea43d383a70c0e02ac3b08223050a0414932900501a5007e0058007000a00b408d80810bf2055c3d585b5074e069c1cf401b846a001c005815500ae00141c2842f0032251c84785e902e2184c00484d71baa0a640a1804501fe1df200cc0050016004e00b848900c5003e00580050106089407080db1e92003c1f08013098a0f5480d87390f8e02740a14011800a005c055400d928e1ea42f481711e22184c1d9811f108e01a41f7800700a2343413d400982e2251c788837f086e3a44333829d20ae0022005c53b001a00141c2800b128e317c84787a702e22c24929868520ae046426b8113110e00448589115239e145c1f983f115ca06fc53240119382298c53890d314d5002e003842d001a004409f85cd161216148fd801b0aca00cc00c864100162704531929f14e2339c6cc8149189d002e003842d0b9a00348fd8b09003e29744db8af70016063200fc5cd23f63d7c78580d68037001c2168011027e1734002801708ba00ba008c007085a001400685d9161200442b280190c6600b4054827f0f4e181c1a480ab0bfa2afc0604011801a001400b80ab0c0e1eac3d3870d00360044319401b800e1e9c94f8005014610bc21685d905ce05dc23281ad0756300c01840198066001c21681770d4a06dc243837d16820e647af857914b9004610f8116801b14ec11a80110032251c62f800d0066423c3d38ab3076a0ecc309802703aa1ef2006c01918be251c0088235000e006c00f87a9161217a40b8800d0c260ecc030888f004200dc342848b0d0e1b0413c81d3004d00860998020806f00644a380070036007c37a87a9046a2c2400683b30bd2184c62f806500ba162c036401b8032317c4a38011046a001c03d87a716121ea400d817108f2069492980218d0e0c243c5401f8032251c00380050106003c7a480130f520e9c2f486070bfa01e428480b901a602440574019802208d400380190dea2c24216813f004216148fd802f0c26007c1d580df119600cc01b87a90766047c08988471a1a0cba01bc007085a4a7c3d2858b07de06ac04c403388162872017d1fb0b0a2c2400283850f4e1eac94f84ff08060a842c58b2f0936035c6d88098803f001400f80298c0e030200cc01900222c2400280290f4e181c0558285020a0302014c3ab000e10b42ec8005253e00b4887851307de05dc040809f0c6e18d43e381b701321dd43284019802200140418f49001e004c00f80190156054406986070e021e9c29b802d04d5006e00381d90bb2269402e899a8033020c00783a900350046217800d000a005c0038011085e00cc05587ad019e057408b4011885e0034008800508c6005e204828501f90046002870d003200442178007253e10b41d586330102300c00b40198146025c18290d4802f17640e78081035a00c43d54011811205ac22d840724ba3d2438085370155001e00883b70022005c00381ed057e0b2c083801904a60bd401483c5189e151c01782730a760b4c165828d082a15e42c58b3b1d4e1c74221402f800e004416582bf05ea07b42cf82d3059614ec14684150af22bfc2218edf0c8e1322014c0110032094c003801703da0b4c15f832d0e421c8c01483e1082a330c15a8665086a2b7a014c00700220b2c15f82f505fe00141c290231d4e0eea00cc235000e004400b81ed05a60afc1658107000a14ec14684150af2083c58587c7166a0ad439c8019005209cc2c58b3b048a057c1c38847109e20fc75087cd03763a3c3a68442805300140038011002e07b415f853b051a083c20a8b0b056a1f1c39c801919ba0a2c020863316d202a404640198e1a046c128896f05561e7406580bc802f004400b8321057e001c16581070a760a3400c827307f60e1c597820f0af2162c122815f1012213c44e8029038e094c1e282f5189e0e347518d43009640ac79b8b6902de185a014c07f000a))) (q (ReplayFast.packedGroup 5 0x8400b4029801e000438480da804701240074019800200640118572804f3d6436a402380020504268800d000a004411a80ac8033003c000843b013a006437e87c7001e000404e843b00321b540f086790d5a0014003800d013e3c2c2a68c810969007e36a8c0b0ae500660078001000a004400c801300372e7c37040198002003c04e86ad03c215cc551800d000219e43a48015801a00140038c8102f10046006871f0009003e29d80010699003600086aa801700043388c110b76127c3684009973e0012003c00116010016168800180020edc00287170001001629d80110002001c2688009128e0554002800b0f5217a40b8860b11921b1c5388a65142e294c1d981ff1baa035c51c400b8002001c363800d142d001600080070022002426886b1000a028c2f486070a5a01e405c80e301a612dc17b92c0801300042688011013a003c01a80a7000e00440aa809d000a00840f0800b0182181c28687ad0f4e0334004827f012e1c3487482a8801f003c008c603000100361ad899e8017001c4648d3b00a615e457b80471d3a121c1cc81b50905002606685e0800314ec0048005070a0a3400682cb00020bac0ff82bf07b611041a38447259a2f7438980108003001400480070582176400682cb06b600540008641051a0afc2bc82ff0016094c17a801904e60fec23f858b0342226400d80f3189e3a8c30b8f370799006e0d88e9f088900666ea86330c9602a413f804d01ba0492005c005051a002c01087c7002f1ce406087ad015209fc49185fb0745005615f82cb051a0bfc15a843f0cca2d540428425040601641f08415004606c40628f0502210006004828d000e0b0400682cb057e15e4002835b0bb20bfc14b841f090e3a740d08193110a000400a83e10016094c48f8213074e0a2c1cf839d196a055c069808704ae4cbc24a830a802b15e474e8487048e1f1c22182f30ef20f72000c2bf051a0bfc15a8001087e2d6c6b883830c1a06bc00a8474801b00241468005070a003417582bf07b60d1c22392cd17ba389416382910023074c20b400d801a00140088013802e018c05582890f5a01340ae4011800a003403183e3002100362178009056a199414682ff000a0e1415f8001087e109434a819b0a9e2d5440781150b1d002e1f080db0829002629d8007001600642f48607211e0e9c004800500360034013801e801b10bc00380090016055400c85e9211e0e9c006801b02e2015c00283850c26135c14e8e91002629aa006c01b0019007e352837f0546017c0858368801b00140068607000e007c013c52d00f2072c17c85fd004e197484985290aaa13a497985108037) (q (ReplayFast.packedGroup 4 0x2e430280b5016214240ae40158006003c00080150daa10ec19c80170dc6311406d401780060034005800108760ce49434015801e000c06380151f9e08ac20380c9014600ac8f990010d96070443c80d305ce23ac79a80ae802b00042b98013802600040068005000e10ec03b867880270004006800b0032022a005c00300021afa001c53b001e000400680050006005c371801b00261b5400583e11806181c011870905ba02ac6a483a7001e1d8400788bd050a49940f9870b01a6078c55f8262801700040068005002e1b8c17a871707961ce46504003801a0004002801f1d621b842b9843b0e3e002c33c8c030c0e00540018026802b00340008573165a00543564003801e031c02485410006061a005c00d000a000475886e1002e15cc371800b0daa0fa41d68d4905ba0d5c702867080170004007800d000a19f475886e1002e192c02a81410dc6024c00e8021025a002c61980788043003c2f381c900e2016c077401f80420034000801f0009008600085730876006433c80210d5a0014003800d190209b2010c00f018e006c0248541000603ac8bd82b717d600fa00dc00d0002001438f801a80330034002800f00021c7c6ea801a802f14ec006800f0002001421d80191d621b84009802300521bf43e3800f000a00340008eb10dc2) (ReplayFast.packedGroup 2 0x53b0002000c00a843b06721e540018001000a00440098711085e0024371871723f21a1c0f8800b000600140038ba301a2423a004c0110002002c00680130ae60024370808b001e000c0518017012e02440f287ad01a60bdc25b810f0499005e00780030112009436f80a3015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h26 h42 h45 h50 h58 h59 h61 h64 h106 h111 h120 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z897 u114 114),Z4085,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1553,(R (R (R Z2325 u105 105) u111 111) u125 125)⟩,⟨⟨(R u71 Z301 71),Z3645,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1041,(R u65 Z1679 65),(R u50 Z2554 50)⟩,⟨⟨Z521,Z3935,Z521,Z521⟩,Z1191,Z1881,Z2742⟩,⟨⟨(R u70 Z676 70),Z4011,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1426,(R Z2061 u120 120),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨Z929,(R Z4104 u45 45),Z929,Z929⟩,Z1576,Z2365⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3752,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1077 6),Z1748,Z2627⟩,⟨⟨Z560,Z3953,Z560,Z560⟩,Z1322,(R u6 Z1921 6),(R u50 Z2765 50)⟩,⟨⟨(R u71 Z720 71),Z4029,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),Z2181,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3473,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z965,(R Z4132 u45 45),Z965,Z965⟩,(R (R Z1611 u64 64) u160 160),Z2435⟩,⟨⟨(R u42 Z425 42),Z3899,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u7 Z1118 7),Z1784,Z2655⟩,⟨⟨Z583,Z3973,Z583,Z583⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1962 7),Z2810⟩,⟨⟨Z775,Z4047,Z775,Z775⟩,Z1509,(R u42 Z2225 42),Z3211⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3546,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z4156,Z999,Z999⟩,Z1635,(R Z2486 u111 111)⟩,⟨⟨Z487,Z3915,Z487,Z487⟩,(R u71 Z1155 71),Z1831,Z2693⟩,⟨⟨Z633,Z3991,Z633,Z633⟩,Z1402,(R Z2005 u111 111),Z2845⟩,⟨⟨(R Z814 u145 145),Z4065,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1534,Z2243,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z903,Z4089,Z903,Z903⟩,Z1562,(R u42 Z2340 42)⟩,⟨⟨(R u71 Z309 71),Z3663,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1051 u69 69),(R u42 Z1698 42),(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨Z528,Z3940,Z528,Z528⟩,(R Z1213 u120 120),Z1889,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z686,Z4015,Z686,Z686⟩,Z1430,(R u57 (R u42 Z2074 42) 57),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3417,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,(R Z4109 u120 120),Z937,Z937⟩,Z1584,(R Z2378 u106 106)⟩,⟨⟨(R u1 Z370 1),Z3818,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1091 70),Z1760,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z564,Z3959,Z564,Z564⟩,Z1333,(R u70 Z1935 70),(R u50 Z2770 50)⟩,⟨⟨Z739,Z4033,Z739,Z739⟩,Z1483,(R (R Z2191 u59 59) u171 171),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z162,Z3495,Z162,Z162⟩,⟨(R Z977 u148 148),(R Z4137 u45 45),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1617,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z448,Z3903,Z448,Z448⟩,(R u7 Z1126 7),Z1795,(R u50 Z2659 50)⟩,⟨⟨Z609,Z3977,Z609,Z609⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1971 7),Z2814⟩,⟨⟨Z784,(R Z4051 u26 26),Z784,Z784⟩,Z1513,Z2229,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3581,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,Z4160,Z1003,Z1003⟩,Z1639,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z496,(R Z3921 u45 45),Z496,Z496⟩,Z1168,Z1842,Z2700⟩,⟨⟨(R u6 Z647 6),(R Z3997 u45 45),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1406,Z2022,Z2850⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4071,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1538,Z2257,(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z4094,Z913,Z913⟩,Z1566,Z2345⟩,⟨⟨(R u71 Z313 71),Z3689,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1063 6),(R u50 (R u42 Z1707 42) 50),Z2610⟩,⟨⟨(R Z550 u140 140),Z3945,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 Z1232 57),(R Z1901 u69 69),Z2755⟩,⟨⟨(R u7 Z695 7),Z4019,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1450 u61 61) u157 157),(R u42 Z2126 42),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3441,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,(R Z4123 u45 45),Z947,Z947⟩,Z1589,Z2388⟩,⟨⟨(R u1 Z382 1),Z3825,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1099 70),Z1772,Z2647⟩,⟨⟨Z574,Z3963,Z574,Z574⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1944 70),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z751,Z4038,Z751,Z751⟩,Z1491,Z2205,(R u122 Z3196 122)⟩⟩,⟨⟨⟨Z188,Z3505,Z188,Z188⟩,⟨Z984,Z4142,Z984,Z984⟩,Z1623,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z469 u106 106),(R Z3907 u26 26),(R Z469 u106 106),(R Z469 u106 106)⟩,(R u71 Z1139 71),Z1801,(R u50 Z2663 50)⟩,⟨⟨Z616,(R Z3983 u26 26),Z616,Z616⟩,Z1382,(R u7 Z1977 7),Z2820⟩,⟨⟨(R u1 Z795 1),(R Z4057 u26 26),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1518,(R u42 Z2235 42),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3602,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,(R Z4164 u120 120),Z1022,Z1022⟩,(R u1 Z1650 1),(R u57 Z2503 57)⟩,⟨⟨Z504,Z3927,Z504,Z504⟩,Z1176,Z1848,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u6 Z653 6),Z4003,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1412,Z2033,(R Z2856 u120 120)⟩,⟨⟨(R u50 Z858 50),Z4075,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1543,Z2268,(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z4099,Z924,Z924⟩,Z1571,Z2357⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3742,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1071 6),(R (R Z1743 u106 106) u114 114),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z554,Z3949,Z554,Z554⟩,Z1312,(R u6 Z1914 6),(R u50 Z2760 50)⟩,⟨⟨(R u7 Z704 7),Z4024,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R u42 Z2140 42) u58 58) u170 170),(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3469,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z957,(R Z4128 u120 120),Z957,Z957⟩,Z1598,Z2399⟩,⟨⟨(R u65 Z399 65),Z3895,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1105,Z1777,(R u50 Z2651 50)⟩,⟨⟨Z578,Z3969,Z578,Z578⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1950 70),Z2806⟩,⟨⟨Z760,Z4043,Z760,Z760⟩,(R Z1503 u26 26),(R (R Z2221 u111 111) u123 123),Z3200⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3521,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z990,Z4146,Z990,Z990⟩,Z1629,(R Z2482 u111 111)⟩,⟨⟨Z478,Z3911,Z478,Z478⟩,(R u71 Z1148 71),(R Z1824 u164 164),Z2667⟩,⟨⟨Z625,Z3987,Z625,Z625⟩,Z1393,(R u71 Z1994 71),Z2829⟩,⟨⟨(R u1 Z804 1),(R Z4061 u26 26),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1523,(R u42 Z2239 42),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3611,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1034,(R u1 Z1659 1),(R u50 Z2544 50)⟩,⟨⟨Z512,(R Z3931 u120 120),Z512,Z512⟩,Z1186,Z1852,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u70 Z667 70),(R Z4007 u120 120),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1418,Z2038,Z2869⟩,⟨⟨Z876,Z4080,Z876,Z876⟩,Z1547,(R Z2275 u106 106),Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,(R Z4086 u120 120),Z898,Z898⟩,Z1555,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z302 71),Z3649,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1043,(R (R Z1687 u105 105) u113 113),(R u50 Z2560 50)⟩,⟨⟨Z522,Z3936,Z522,Z522⟩,Z1194,Z1883,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4012,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1427,(R Z2062 u120 120),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3390,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z4105,Z931,Z931⟩,Z1578,Z2369⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3754,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1079 u150 150),Z1749,Z2630⟩,⟨⟨Z561,Z3954,Z561,Z561⟩,Z1323,(R u6 Z1923 6),(R u50 Z2766 50)⟩,⟨⟨(R u71 Z723 71),Z4030,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1479 u89 89) u125 125),Z2183,Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3488,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z973 u148 148),(R Z4134 u45 45),(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1612 u64 64) u160 160),Z2437⟩,⟨⟨(R u42 Z428 42),Z3900,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u7 Z1120 7),Z1786,Z2656⟩,⟨⟨Z586,Z3974,Z586,Z586⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1965 7),Z2811⟩,⟨⟨Z777,(R Z4048 u26 26),Z777,Z777⟩,Z1510,(R u42 Z2226 42),Z3231⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3548,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z4157,Z1000,Z1000⟩,Z1636,Z2487⟩,⟨⟨Z490,Z3916,Z490,Z490⟩,(R u71 Z1156 71),Z1833,(R (R Z2694 u114 114) u120 120)⟩,⟨⟨(R u6 Z641 6),Z3992,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1403,Z2011,Z2846⟩,⟨⟨(R u65 Z821 65),Z4067,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1535,Z2254,Z3300⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3357,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z4090,Z905,Z905⟩,Z1563,(R u42 Z2341 42)⟩,⟨⟨(R u71 Z310 71),Z3665,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1053 u69 69),(R u50 (R u42 Z1701 42) 50),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨Z529,Z3941,Z529,Z529⟩,(R Z1214 u120 120),Z1890,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z688 7),(R Z4016 u26 26),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1433,(R u57 Z2078 57),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3422,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,Z4110,Z939,Z939⟩,Z1585,(R Z2380 u106 106)⟩,⟨⟨(R u1 Z373 1),Z3820,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1093 70),Z1763,(R Z2643 u113 113)⟩,⟨⟨Z566,Z3960,Z566,Z566⟩,Z1334,(R u70 Z1938 70),(R u50 Z2771 50)⟩,⟨⟨Z745,Z4034,Z745,Z745⟩,Z1484,(R (R Z2193 u59 59) u171 171),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z163,Z3498,Z163,Z163⟩,⟨Z978,(R Z4138 u45 45),Z978,Z978⟩,Z1620,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z450,Z3904,Z450,Z450⟩,(R u7 Z1127 7),Z1798,(R u50 Z2660 50)⟩,⟨⟨Z610,Z3978,Z610,Z610⟩,Z1375,(R u7 Z1973 7),Z2815⟩,⟨⟨Z786,(R Z4053 u26 26),Z786,Z786⟩,Z1514,Z2231,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3582,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1004,Z4161,Z1004,Z1004⟩,(R u1 Z1644 1),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z500,(R Z3922 u45 45),Z500,Z500⟩,Z1170,Z1845,Z2707⟩,⟨⟨(R u6 Z648 6),(R Z3998 u45 45),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1407,Z2023,(R Z2853 u120 120)⟩,⟨⟨Z845,Z4072,Z845,Z845⟩,Z1539,Z2258,(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z4096,Z916,Z916⟩,Z1567,(R u42 Z2346 42)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3690,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1065 6),(R u50 (R u42 Z1710 42) 50),Z2613⟩,⟨⟨(R Z551 u140 140),Z3946,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u57 Z1234 57),(R Z1902 u69 69),Z2757⟩,⟨⟨(R u7 Z697 7),Z4020,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1451 u61 61) u157 157),(R u42 Z2128 42),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩⟩,⟨⟨⟨Z88,Z3443,Z88,Z88⟩,⟨Z950,Z4124,Z950,Z950⟩,Z1590,Z2389⟩,⟨⟨(R u1 Z383 1),Z3854,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1100 70),Z1773,(R u50 Z2648 50)⟩,⟨⟨Z575,Z3964,Z575,Z575⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1946 70),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z752,(R Z4039 u45 45),Z752,Z752⟩,Z1496,(R (R (R Z2217 u105 105) u111 111) u123 123),(R u122 Z3197 122)⟩⟩,⟨⟨⟨Z189,Z3506,Z189,Z189⟩,⟨Z986,(R Z4143 u120 120),Z986,Z986⟩,Z1626,Z2473⟩,⟨⟨(R Z472 u106 106),(R Z3908 u26 26),(R Z472 u106 106),(R Z472 u106 106)⟩,(R u71 Z1142 71),(R Z1820 u164 164),Z2664⟩,⟨⟨Z618,(R Z3984 u26 26),Z618,Z618⟩,Z1384,(R u7 Z1978 7),Z2821⟩,⟨⟨(R u1 Z798 1),(R Z4058 u26 26),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1519,(R u42 Z2236 42),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3603,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),Z4165,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1653 1),(R u57 Z2505 57)⟩,⟨⟨Z506,Z3928,Z506,Z506⟩,Z1178,Z1849,(R Z2723 u181 181)⟩,⟨⟨(R Z656 u142 142),Z4004,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1413,Z2034,(R Z2857 u120 120)⟩,⟨⟨(R Z866 u26 26),Z4076,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1544,Z2269,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z4100,Z925,Z925⟩,Z1572,Z2358⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3743,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1073 6),(R (R Z1744 u106 106) u114 114),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z555,Z3950,Z555,Z555⟩,(R u122 Z1313 122),(R u6 Z1915 6),Z2761⟩,⟨⟨(R u7 Z706 7),Z4026,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,(R (R (R u42 Z2141 42) u58 58) u170 170),(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3470,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z4129,Z958,Z958⟩,Z1601,Z2401⟩,⟨⟨(R u65 Z405 65),Z3896,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1110,Z1778,Z2652⟩,⟨⟨Z579,Z3970,Z579,Z579⟩,Z1354,(R u70 Z1951 70),Z2807⟩,⟨⟨Z761,(R Z4044 u120 120),Z761,Z761⟩,(R Z1506 u26 26),(R (R (R Z2222 u105 105) u111 111) u123 123),(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3522,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z992,Z4153,Z992,Z992⟩,Z1631,(R Z2483 u111 111)⟩,⟨⟨Z480,Z3912,Z480,Z480⟩,(R u71 Z1150 71),(R Z1825 u164 164),Z2681⟩,⟨⟨(R Z627 u69 69),Z3988,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1394,(R u71 Z1997 71),Z2832⟩,⟨⟨(R u1 Z806 1),(R Z4062 u26 26),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1528,Z2240,Z3293⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3613,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1035,(R Z1661 u161 161),(R u50 Z2547 50)⟩,⟨⟨Z513,(R Z3932 u120 120),Z513,Z513⟩,Z1187,(R (R Z1874 u5 5) u45 45),Z2729⟩,⟨⟨(R u70 Z668 70),(R Z4008 u120 120),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1420,Z2042,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z882,(R Z4081 u45 45),Z882,Z882⟩,Z1549,Z2311,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z900,Z4087,Z900,Z900⟩,Z1560,(R (R (R Z2328 u105 105) u111 111) u125 125)⟩,⟨⟨(R u71 Z303 71),Z3651,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1045,Z1693,(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨Z526,Z3937,Z526,Z526⟩,Z1200,Z1884,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4013,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,(R u57 (R u42 Z2067 42) 57),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3412,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,Z4107,Z933,Z933⟩,Z1579,Z2371⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3756,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1086 70),Z1751,Z2639⟩,⟨⟨Z562,Z3955,Z562,Z562⟩,Z1327,(R u6 Z1924 6),Z2767⟩,⟨⟨(R u71 Z726 71),Z4031,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1480 u89 89) u125 125),Z2185,Z3178⟩⟩,⟨⟨⟨Z141,Z3489,Z141,Z141⟩,⟨(R Z975 u148 148),(R Z4135 u45 45),(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2439⟩,⟨⟨(R u42 Z434 42),Z3901,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u7 Z1122 7),Z1789,Z2657⟩,⟨⟨Z592,Z3975,Z592,Z592⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1967 7),Z2812⟩,⟨⟨Z778,(R Z4049 u26 26),Z778,Z778⟩,Z1511,(R u42 Z2227 42),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3550,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,(R Z4158 u120 120),Z1001,Z1001⟩,Z1637,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z493,Z3919,Z493,Z493⟩,Z1158,Z1837,(R (R Z2695 u114 114) u120 120)⟩,⟨⟨(R u6 Z642 6),Z3995,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1404,Z2017,Z2847⟩,⟨⟨(R u65 Z824 65),(R Z4068 u45 45),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1536,Z2255,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z4092,Z907,Z907⟩,Z1564,(R u42 Z2342 42)⟩,⟨⟨(R u71 Z311 71),Z3668,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1057,(R u42 Z1704 42),(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨Z530,Z3943,Z530,Z530⟩,(R u57 Z1229 57),Z1892,Z2753⟩,⟨⟨(R u7 Z691 7),Z4017,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1439,(R u57 Z2080 57),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3425,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z942,Z4111,Z942,Z942⟩,Z1586,(R Z2381 u106 106)⟩,⟨⟨(R u1 Z376 1),Z3823,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1095 70),Z1768,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z568,(R Z3961 u45 45),Z568,Z568⟩,Z1336,(R u70 Z1940 70),Z2787⟩,⟨⟨Z746,Z4035,Z746,Z746⟩,Z1485,(R (R Z2194 u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z164,Z3500,Z164,Z164⟩,⟨Z981,(R Z4139 u45 45),Z981,Z981⟩,Z1621,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z453,Z3905,Z453,Z453⟩,(R u7 Z1129 7),Z1799,(R u50 Z2661 50)⟩,⟨⟨Z612,Z3980,Z612,Z612⟩,Z1380,(R u7 Z1974 7),Z2817⟩,⟨⟨Z787,(R (R Z4054 u26 26) u45 45),Z787,Z787⟩,Z1516,Z2233,Z3246⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3586,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,(R Z4162 u120 120),Z1013,Z1013⟩,(R u1 Z1647 1),(R u57 Z2499 57)⟩,⟨⟨Z501,Z3923,Z501,Z501⟩,Z1172,Z1846,Z2713⟩,⟨⟨(R u6 Z650 6),Z3999,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1408,Z2025,(R Z2854 u120 120)⟩,⟨⟨(R u50 Z849 50),(R Z4073 u120 120),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1540,Z2266,(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,Z4097,Z919,Z919⟩,Z1569,(R u42 Z2348 42)⟩,⟨⟨Z315,Z3691,Z315,Z315⟩,(R u6 Z1067 6),Z1720,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z552 u140 140),(R Z3947 u26 26),(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1235 57),Z1905,(R u50 Z2758 50)⟩,⟨⟨(R u7 Z701 7),Z4022,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1452 u61 61) u157 157),(R u42 Z2135 42),Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3445,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z4126,Z951,Z951⟩,Z1592,Z2390⟩,⟨⟨(R Z391 u137 137),Z3866,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1102 70),Z1774,(R u50 Z2649 50)⟩,⟨⟨Z576,Z3967,Z576,Z576⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1947 70),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z755,Z4040,Z755,Z755⟩,Z1497,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3198⟩⟩,⟨⟨⟨Z190,Z3517,Z190,Z190⟩,⟨Z987,Z4144,Z987,Z987⟩,Z1627,Z2475⟩,⟨⟨Z474,Z3909,Z474,Z474⟩,(R u71 Z1144 71),(R Z1821 u164 164),Z2665⟩,⟨⟨Z619,Z3985,Z619,Z619⟩,Z1385,(R u71 Z1988 71),Z2823⟩,⟨⟨(R u1 Z800 1),(R (R Z4059 u26 26) u120 120),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1520,(R u42 Z2237 42),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3606,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1027 u5 5),Z4166,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1655 1),(R u57 Z2506 57)⟩,⟨⟨Z507,Z3929,Z507,Z507⟩,Z1181,Z1850,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u70 Z661 70),Z4005,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,Z2035,Z2862⟩,⟨⟨Z872,Z4077,Z872,Z872⟩,Z1545,(R Z2272 u106 106),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z4101,Z926,Z926⟩,Z1573,Z2359⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3746,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1074 6),(R (R Z1745 u106 106) u114 114),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z557,Z3951,Z557,Z557⟩,(R u122 Z1315 122),(R u6 Z1918 6),Z2762⟩,⟨⟨(R u71 Z714 71),Z4027,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R u42 Z2143 42) u58 58) u170 170),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3471,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z962,Z4130,Z962,Z962⟩,(R (R Z1609 u64 64) u160 160),(R Z2404 u45 45)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3897,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1113 7),Z1780,Z2653⟩,⟨⟨Z580,(R Z3971 u120 120),Z580,Z580⟩,Z1356,Z1952,Z2808⟩,⟨⟨Z763,Z4045,Z763,Z763⟩,(R Z1507 u26 26),Z2223,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3524,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z996,(R Z4154 u120 120),Z996,Z996⟩,Z1633,(R Z2484 u111 111)⟩,⟨⟨Z481,Z3913,Z481,Z481⟩,(R u71 Z1152 71),Z1828,Z2682⟩,⟨⟨(R Z628 u69 69),Z3989,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,(R u71 Z2000 71),Z2843⟩,⟨⟨(R u1 Z808 1),Z4063,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1532,Z2241,Z3294⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3642,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1037,(R u65 Z1670 65),(R u50 Z2551 50)⟩,⟨⟨Z516,Z3933,Z516,Z516⟩,Z1189,(R (R Z1876 u5 5) u45 45),Z2730⟩,⟨⟨(R u70 Z670 70),Z4009,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1423,Z2048,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z894 u114 114),Z4082,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1550,(R (R (R Z2323 u105 105) u111 111) u125 125),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z902,Z4088,Z902,Z902⟩,Z1561,Z2329⟩,⟨⟨(R u71 Z308 71),Z3661,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1048,(R u42 Z1695 42),(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨Z527,Z3938,Z527,Z527⟩,(R Z1212 u120 120),Z1886,(R Z2750 u125 125)⟩,⟨⟨Z682,Z4014,Z682,Z682⟩,Z1429,(R u57 (R u42 Z2072 42) 57),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3415,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z4108,Z935,Z935⟩,Z1581,(R Z2376 u106 106)⟩,⟨⟨Z368,Z3757,Z368,Z368⟩,(R u70 Z1089 70),Z1754,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z563,Z3956,Z563,Z563⟩,Z1328,(R u6 Z1925 6),Z2768⟩,⟨⟨(R u71 Z729 71),(R Z4032 u26 26),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,Z2188,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z161,Z3491,Z161,Z161⟩,⟨(R Z976 u148 148),(R (R Z4136 u45 45) u120 120),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1616,Z2444⟩,⟨⟨(R Z442 u26 26),Z3902,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u7 Z1124 7),Z1794,(R u50 Z2658 50)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3976,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1373 u123 123),(R u7 Z1968 7),Z2813⟩,⟨⟨Z781,(R Z4050 u26 26),Z781,Z781⟩,Z1512,Z2228,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3560,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,Z4159,Z1002,Z1002⟩,Z1638,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z495,Z3920,Z495,Z495⟩,Z1163,Z1839,(R (R Z2699 u114 114) u120 120)⟩,⟨⟨(R u6 Z644 6),Z3996,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1405,Z2019,Z2849⟩,⟨⟨(R u65 Z830 65),Z4069,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1537,Z2256,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,(R Z4093 u45 45),Z911,Z911⟩,Z1565,Z2343⟩,⟨⟨(R u71 Z312 71),Z3670,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1060 6),(R u50 Z1705 50),Z2594⟩,⟨⟨Z538,Z3944,Z538,Z538⟩,(R u57 Z1231 57),Z1895,(R u50 Z2754 50)⟩,⟨⟨(R u7 Z694 7),Z4018,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1449 u157 157),(R u42 Z2122 42),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3427,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z945,Z4112,Z945,Z945⟩,Z1587,Z2387⟩,⟨⟨(R u1 Z379 1),Z3824,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1097 70),Z1769,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z569,(R Z3962 u45 45),Z569,Z569⟩,Z1339,(R u70 Z1941 70),Z2788⟩,⟨⟨Z749,Z4036,Z749,Z749⟩,Z1490,(R (R Z2195 u59 59) u171 171),(R u122 Z3195 122)⟩⟩,⟨⟨⟨Z187,Z3501,Z187,Z187⟩,⟨Z983,Z4141,Z983,Z983⟩,Z1622,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z459,Z3906,Z459,Z459⟩,(R u7 Z1130 7),Z1800,(R u50 Z2662 50)⟩,⟨⟨Z613,Z3982,Z613,Z613⟩,Z1381,(R u7 Z1976 7),Z2819⟩,⟨⟨Z792,(R Z4055 u26 26),Z792,Z792⟩,Z1517,(R u42 Z2234 42),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3598,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,(R Z4163 u120 120),Z1019,Z1019⟩,(R u1 Z1649 1),(R u57 Z2502 57)⟩,⟨⟨Z503,Z3924,Z503,Z503⟩,Z1174,Z1847,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u6 Z651 6),Z4000,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1409,Z2028,(R Z2855 u120 120)⟩,⟨⟨(R u50 Z852 50),Z4074,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1541,Z2267,(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,(R Z4098 u120 120),Z921,Z921⟩,Z1570,(R Z2353 u45 45)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3696,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1069 6),(R Z1742 u114 114),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z553 u140 140),(R Z3948 u26 26),(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1237 u26 26),(R u6 Z1912 6),(R u50 Z2759 50)⟩,⟨⟨(R u7 Z703 7),(R Z4023 u45 45),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R u42 Z2138 42) u58 58) u170 170),(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3446,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z4127,Z952,Z952⟩,Z1595,Z2392⟩,⟨⟨(R u65 Z396 65),Z3868,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1103 70),Z1775,(R u50 Z2650 50)⟩,⟨⟨Z577,Z3968,Z577,Z577⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1949 70),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z758,Z4042,Z758,Z758⟩,(R Z1502 u26 26),(R (R Z2220 u105 105) u123 123),Z3199⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3519,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z989,Z4145,Z989,Z989⟩,Z1628,Z2481⟩,⟨⟨Z477,Z3910,Z477,Z477⟩,(R u71 Z1146 71),(R Z1823 u164 164),Z2666⟩,⟨⟨Z622,Z3986,Z622,Z622⟩,Z1392,(R u71 Z1991 71),Z2824⟩,⟨⟨(R u1 Z802 1),(R Z4060 u26 26),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1522,(R u42 Z2238 42),(R (R Z3262 u111 111) u123 123)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3610,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1032,Z4167,Z1032,Z1032⟩,(R u1 Z1656 1),(R u50 Z2542 50)⟩,⟨⟨Z510,Z3930,Z510,Z510⟩,Z1184,Z1851,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u70 Z664 70),Z4006,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1417,Z2037,Z2863⟩,⟨⟨Z873,Z4078,Z873,Z873⟩,Z1546,(R Z2273 u106 106),Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z4103,Z928,Z928⟩,Z1575,Z2363⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3750,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1076 6),Z1746,Z2626⟩,⟨⟨Z558,Z3952,Z558,Z558⟩,(R Z1316 u89 89),(R u6 Z1920 6),(R u50 Z2764 50)⟩,⟨⟨(R u71 Z717 71),(R Z4028 u120 120),(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1477 u89 89) u125 125),Z2170,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z963,Z4131,Z963,Z963⟩,(R (R Z1610 u64 64) u160 160),(R Z2406 u45 45)⟩,⟨⟨Z421,Z3898,Z421,Z421⟩,(R u7 Z1116 7),Z1783,Z2654⟩,⟨⟨Z581,(R Z3972 u120 120),Z581,Z581⟩,Z1365,Z1958,Z2809⟩,⟨⟨Z771,Z4046,Z771,Z771⟩,Z1508,(R u42 Z2224 42),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3545,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z4155,Z998,Z998⟩,Z1634,(R Z2485 u111 111)⟩,⟨⟨Z484,Z3914,Z484,Z484⟩,(R u71 Z1153 71),Z1830,Z2683⟩,⟨⟨(R Z630 u69 69),Z3990,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1396 u26 26),(R u71 Z2003 71),Z2844⟩,⟨⟨(R u1 Z811 1),Z4064,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1533,Z2242,Z3296⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3644,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1039,(R u65 Z1673 65),(R u50 Z2553 50)⟩,⟨⟨Z519,Z3934,Z519,Z519⟩,Z1190,Z1880,Z2736⟩,⟨⟨(R u70 Z673 70),Z4010,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1425,(R Z2060 u120 120),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R Z896 u114 114),Z4084,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1552,(R (R Z2324 u105 105) u111 111),Z3324⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
