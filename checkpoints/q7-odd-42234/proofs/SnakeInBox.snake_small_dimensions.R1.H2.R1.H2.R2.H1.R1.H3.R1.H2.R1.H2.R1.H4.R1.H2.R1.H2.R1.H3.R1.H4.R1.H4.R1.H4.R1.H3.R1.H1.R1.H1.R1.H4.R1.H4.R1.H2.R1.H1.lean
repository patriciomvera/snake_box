import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17248936145) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 14362001425) (lf 11476983971) (lf 11476983971)) (lf 69823350956091) (lf 136903762043033)) (node (node (lf 385031) (lf 70926889590881) (lf 385031) (lf 385031)) (node (lf 101716705222793) (lf 128655343566906) (lf 101716705222793) (lf 101716705222793)) (lf 8412634141899923931268) (lf 53332690034719)) (node (node (lf 118207768879251) (lf 3178801) (lf 118207768879251) (lf 118207768879251)) (lf 12819226791) (lf 129206509478091) (lf 9445746397716005126304)) (node (node (lf 6241624093) (lf 13422862408) (lf 6241624093) (lf 6241624093)) (lf 4362543129) (lf 745555) (lf 128108608430249))) (node (node (node (lf 1597603) (lf 2040037) (lf 1597603) (lf 1597603)) (node (lf 1026913085091496068) (lf 17046683665) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 140200551866551) (lf 423388948615282762)) (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (node (lf 10994736881380318609451) (lf 123158724870216) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 113812943986883) (lf 123710025195735)) (node (node (lf 3246879176145877778452) (lf 3342663) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 417811) (lf 663629) (lf 55531981545509)) (node (node (lf 6375612447) (lf 16912523388) (lf 6375612447) (lf 6375612447)) (lf 136351858475160) (lf 48384015106068) (lf 61030076801067))) (node (node (node (lf 1122439) (lf 17249050845) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 100066832859176) (lf 100616656707747) (lf 100616656707747)) (lf 4722659250934311747632) (lf 53332555817037)) (node (node (lf 5570256915) (lf 3260685) (lf 5570256915) (lf 5570256915)) (node (lf 3020251173) (lf 125358956118106) (lf 3020251173) (lf 3020251173)) (lf 44535120453701) (lf 8265145767599913156766)) (node (node (lf 7969822190145161576584) (lf 3309923) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 32988704571412) (lf 5302214727) (lf 468430992672604198)) (node (node (lf 14966841503) (lf 13422362631) (lf 14966841503) (lf 14966841503)) (lf 104466222637210) (lf 122609976533143) (lf 1639378441197944876))) (node (node (node (lf 368669) (lf 141304358887615) (lf 368669) (lf 368669)) (node (lf 57727649128487) (lf 117659958689846) (lf 57727649128487) (lf 57727649128487)) (lf 13624729795) (lf 123709890977997)) (node (node (lf 85771907383428) (lf 3277083) (lf 85771907383428) (lf 85771907383428)) (node (lf 3288719399) (lf 139653278580836) (lf 3288719399) (lf 3288719399)) (lf 128106595131529) (lf 123710025212113)) (node (node (lf 102815008776339) (lf 1106053) (lf 102815008776339) (lf 102815008776339)) (lf 104465954168998) (lf 8781650092566125297862) (lf 57731273498665)) (node (node (lf 725166411895472272) (lf 16912449543) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389140541) (lf 66526426882073) (lf 17114718439)))) (node (node (node (node (lf 286739) (lf 17248690353) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 15033171985) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956079) (lf 136903761928345)) (node (node (lf 9961593105864873607174) (lf 141304359002361) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 13422362688) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630279) (lf 69825498701903)) (node (node (lf 118208171532435) (lf 3227961) (lf 118208171532435) (lf 118208171532435)) (lf 1450033) (lf 120410416439491) (lf 7181475939)) (node (node (lf 14832345243) (lf 14630821978) (lf 14832345243) (lf 14832345243)) (lf 8120639513) (lf 5839151171) (lf 128108474212521))) (node (node (node (lf 172037) (lf 17249018089) (lf 172037) (lf 172037)) (node (lf 30239321546787) (lf 102264782405656) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833759) (lf 423388398255423514)) (node (node (lf 1187977) (lf 3252619) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 136352864600136) (lf 129204227498147) (lf 129204227498147)) (lf 127007486189767) (lf 123710025162959)) (node (node (lf 101715631349911) (lf 3342667) (lf 101715631349911) (lf 101715631349911)) (lf 3959840803) (lf 14027432139) (lf 15638241445)) (node (node (lf 4228112407) (lf 1105937) (lf 4228112407) (lf 4228112407)) (lf 34638576115755) (lf 52232641470535) (lf 15973834922))) (node (node (node (lf 1122313) (lf 140754468700348) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 117659019165736) (lf 127005875314855) (lf 127005875314855)) (lf 4722659249834531618848) (lf 8389369947)) (node (node (lf 10403111059) (lf 3211535) (lf 10403111059) (lf 10403111059)) (node (lf 401453) (lf 138553095848026) (lf 401453) (lf 401453)) (lf 3837319124235667931144) (lf 1843297)) (node (node (lf 50031738724379) (lf 3342701) (lf 50031738724379) (lf 50031738724379)) (lf 34638307680279) (lf 7449731143) (lf 131407277777063)) (node (node (lf 53328528793625) (lf 14630469639) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 999917878962077846) (lf 61030076833839))) (node (node (node (lf 1417361) (lf 140754603065534) (lf 1417361) (lf 1417361)) (node (lf 3837174995301750325284) (lf 126456051843126) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 55530236715075) (lf 139103053766813)) (node (node (lf 47830433718291) (lf 3277089) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243499) (lf 139653412798566) (lf 4228243499) (lf 4228243499)) (lf 8560226109437932765320) (lf 123710025179297)) (node (node (lf 837756402579759250) (lf 1187973) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465886920854) (lf 53331750395977) (lf 66527500738633)) (node (node (lf 1335331) (lf 10200743953) (lf 1335331) (lf 1335331)) (lf 8389107741) (lf 8120901705) (lf 17114718383)))) (node (node (node (node (lf 1204357) (lf 140753461969072) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 15435874321) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705591) (lf 9150593986187843141784)) (node (node (lf 1302663) (lf 141304358969569) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 15301640256) (lf 1400875) (lf 1400875)) (lf 56630151028807) (lf 52232909938719)) (node (node (lf 7895918115861830975622) (lf 3309887) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11215908654132681342992) (lf 981897982156300482) (lf 6913024067)) (node (node (lf 12684861589) (lf 15301910628) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 5973368853) (lf 136904835670185))) (node (node (node (lf 1220741) (lf 16712016057) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 119856968712216) (lf 56628540153895) (lf 56628540153895)) (lf 1144019321196232862) (lf 122610245001371)) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 123159664394326) (lf 129205167055019) (lf 129205167055019)) (lf 127008023044291) (lf 140202833862815)) (node (node (lf 101715094446217) (lf 3277149) (lf 101715094446217) (lf 101715094446217)) (lf 4094058533) (lf 14832771277) (lf 1892455)) (node (node (lf 10805829783) (lf 11274616839) (lf 10805829783) (lf 10805829783)) (lf 279256166205571098) (lf 423386749323591750) (lf 8389484645))) (node (node (node (lf 79791760605864921497911300) (lf 70927023595583) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 126455112319016) (lf 127005875364007) (lf 127005875364007)) (lf 6644342851) (lf 6510321741)) (node (node (lf 1677893651) (lf 3326223) (lf 1677893651) (lf 1677893651)) (node (lf 11879686315) (lf 128657893703776) (lf 11879686315) (lf 11879686315)) (lf 119310502125765) (lf 53332689952801)) (node (node (lf 10404368998033204142098) (lf 3309935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279253966913945622) (lf 14966989007) (lf 130857454854310)) (node (node (lf 53330676293661) (lf 15301640199) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311931) (lf 5973401673) (lf 69826438291503))) (node (node (node (lf 1679493) (lf 140203706269886) (lf 1679493) (lf 1679493)) (node (lf 97318121824421) (lf 139650191573046) (lf 97318121824421) (lf 97318121824421)) (lf 55530505183301) (lf 1008927827197264028)) (node (node (lf 47832446984211) (lf 3211559) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449600047) (lf 138555109113976) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 123709890961617)) (node (node (lf 2214830107) (lf 11275378728) (lf 2214830107) (lf 2214830107)) (lf 3825655833) (lf 14027448521) (lf 15638257893)) (node (node (lf 6644080675) (lf 12214255633) (lf 6644080675) (lf 6644080675)) (lf 103916332482716) (lf 53332287234073) (lf 140203773485263)))) (node (node (node (node (lf 1335431) (lf 811059) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 16643981329) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672799) (lf 52233044189259)) (node (node (lf 1695903) (lf 17249050849) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 16912449600) (lf 58827831894059) (lf 58827831894059)) (lf 56630687948871) (lf 69825364418591)) (node (node (lf 18143619768329) (lf 3162439) (lf 18143619768329) (lf 18143619768329)) (lf 797232803100295312) (lf 5167996997) (lf 106993846205060452603936802)) (node (node (lf 1302559) (lf 15704563818) (lf 1302559) (lf 1302559)) (lf 136901614297241) (lf 5973254165) (lf 7449960491))) (node (node (node (lf 73735) (lf 2072701) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 128653061865496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356162593) (lf 120960977551514)) (node (node (lf 5570207763) (lf 3260681) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 136353804124246) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8486466154191170060422) (lf 140202699612367)) (node (node (lf 6789122479188201341064) (lf 3244383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4093943829) (lf 5436465227) (lf 56631493189671)) (node (node (lf 12819095707) (lf 12482723847) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 423386749323493398) (lf 8389484589))) (node (node (node (lf 7379454313395251101828) (lf 70377267773502) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 139649252048936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6644392003) (lf 68725987057693)) (node (node (lf 1946361877) (lf 3326231) (lf 1946361877) (lf 1946361877)) (node (lf 12685025453) (lf 126459138850916) (lf 12685025453) (lf 12685025453)) (lf 128107668906183) (lf 4722803383716721328160)) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (lf 105015777091751) (lf 16040714443) (lf 130857387475110)) (node (node (lf 87046201075363972919820304) (lf 15704342535) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860077) (lf 66526963769431) (lf 16040943847))) (node (node (node (lf 918828892453732484) (lf 70927023841345) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289447) (lf 119859250413626) (lf 128104984289447) (lf 128104984289447)) (lf 112713432342723) (lf 1826911)) (node (node (lf 84023517546408279848181766) (lf 3195179) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 16040468655) (lf 12175256455500821782594) (lf 141302345441441)) (node (node (lf 4093911069) (lf 12483338298) (lf 4093911069) (lf 4093911069)) (lf 66524816023607) (lf 15101206733) (lf 15638257865)) (node (node (lf 6644129827) (lf 524305) (lf 6644129827) (lf 6644129827)) (lf 1564735) (lf 136904298930391) (lf 9372022478413690945710))))) (node (node (node (node (node (lf 548869) (lf 17248936113) (lf 548869) (lf 548869)) (node (lf 93469629776035) (lf 14362484822) (lf 93469629776035) (lf 93469629776035)) (lf 35738356211759) (lf 136904298930377)) (node (node (lf 647175) (lf 70926889590849) (lf 647175) (lf 647175)) (node (lf 128105521225897) (lf 136351925076026) (lf 128105521225897) (lf 128105521225897)) (lf 1026930679425286276) (lf 53332690001999)) (node (node (lf 100615985504407) (lf 3211569) (lf 100615985504407) (lf 100615985504407)) (lf 16040452263) (lf 120410282221763) (lf 9445746397715736690848)) (node (node (lf 10805813403) (lf 14362001413) (lf 10805813403) (lf 10805813403)) (lf 8120705081) (lf 680003) (lf 16712016101))) (node (node (node (lf 873787397950718084) (lf 2072805) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026915284114751620) (lf 17046839422) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200551866543) (lf 423388948615282714)) (node (node (lf 270353) (lf 3195139) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 125357748158536) (lf 102816082665643) (lf 102816082665643)) (lf 118210990497987) (lf 123710025195727)) (node (node (lf 3246879172297385738248) (lf 3162443) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3959873587) (lf 6241755205) (lf 6778560549)) (node (node (lf 2080595991) (lf 17046683653) (lf 2080595991) (lf 2080595991)) (lf 136351858360472) (lf 50583038361620) (lf 495454789460115498))) (node (node (node (lf 1237127) (lf 17249050813) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 102265856147496) (lf 127004935774371) (lf 127004935774371)) (lf 4722659250934311747616) (lf 68725987057755)) (node (node (lf 3025491222364862709779) (lf 3293453) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4094009387) (lf 126458467762266) (lf 4094009387) (lf 4094009387)) (lf 48933703852103) (lf 9371954918371161129118)) (node (node (lf 7969822190145161560200) (lf 3178861) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 32989107224596) (lf 6375989323) (lf 495453140528185382)) (node (node (lf 8191210140627843104918) (lf 13422878792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 122060287959238) (lf 1957999))) (node (node (node (lf 630829) (lf 141304358756543) (lf 630829) (lf 630829)) (node (lf 26940786647049) (lf 119858981978166) (lf 26940786647049) (lf 26940786647049)) (lf 111063963566275) (lf 139103322218715)) (node (node (lf 85772108734596) (lf 3178785) (lf 85772108734596) (lf 85772108734596)) (node (lf 4228259887) (lf 128658296356966) (lf 4228259887) (lf 4228259887)) (lf 128107668971721) (lf 141302345490653)) (node (node (lf 120407194820755) (lf 139269) (lf 120407194820755) (lf 120407194820755)) (lf 104465954168982) (lf 1712209) (lf 66527500755017)) (node (node (lf 1008894837821505680) (lf 16912539772) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723839311917) (lf 6510288969) (lf 16040911055)))) (node (node (node (node (lf 548883) (lf 140753462165712) (lf 548883) (lf 548883)) (node (lf 3020202019) (lf 15033573472) (lf 3020202019) (lf 3020202019)) (lf 69823350956063) (lf 1117015867454570696)) (node (node (lf 1302673) (lf 17249067261) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 14362001472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47833655337027) (lf 69825498701855)) (node (node (lf 118209782145171) (lf 3277117) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622121) (lf 129206509461699) (lf 6778806339)) (node (node (lf 10805813397) (lf 15033171973) (lf 10805813397) (lf 10805813397)) (lf 35737953443865) (lf 5839151123) (lf 16712016073))) (node (node (node (lf 303109) (lf 17249018073) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 10201071640) (lf 56627600613411) (lf 56627600613411)) (lf 860289795624386718) (lf 122610379350219)) (node (node (lf 1319057) (lf 3260675) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 138551887888456) (lf 129205167038635) (lf 129205167038635)) (lf 127008023060679) (lf 140202833862871)) (node (node (lf 119307817394327) (lf 3178833) (lf 119307817394327) (lf 119307817394327)) (lf 3959840787) (lf 13758980293) (lf 128108474179749)) (node (node (lf 6375596055) (lf 1187975) (lf 6375596055) (lf 6375596055)) (lf 2287666513556575436826) (lf 52232641470487) (lf 130857655943338))) (node (node (node (lf 40134926082057) (lf 2089087) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360931) (lf 119858042454056) (lf 100617059360931) (lf 100617059360931)) (lf 1597507) (lf 6241869853)) (node (node (lf 84672462880915) (lf 3244303) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009381) (lf 139652607492186) (lf 4094009381) (lf 4094009381)) (lf 3837319128084159971336) (lf 53332690051161)) (node (node (lf 50031738740763) (lf 3162479) (lf 50031738740763) (lf 50031738740763)) (lf 30239992635415) (lf 7449862223) (lf 128108608413863)) (node (node (lf 53330676293663) (lf 14630838362) (lf 53330676293663) (lf 53330676293663)) (lf 4362575931) (lf 122060220711062) (lf 69826438324303))) (node (node (node (lf 1679505) (lf 140754602934462) (lf 1679505) (lf 1679505)) (node (lf 3837174991453258285064) (lf 128655075131446) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 5167947843) (lf 139103322218701)) (node (node (lf 30238650343447) (lf 3195173) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468971) (lf 136355146301546) (lf 7449468971) (lf 7449468971)) (lf 8560262138234951729288) (lf 141302345490641)) (node (node (lf 981871590655615122) (lf 10200743941) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 12396576851988690042896) (lf 66527500738601)) (node (node (lf 2617548835) (lf 10201735192) (lf 2617548835) (lf 2617548835)) (lf 95509714830349899919622172) (lf 5973286937) (lf 140203773485287)))) (node (node (node (node (lf 1335429) (lf 1153052362061512880) (lf 1335429) (lf 1335429)) (node (lf 6778331173) (lf 15436226662) (lf 6778331173) (lf 6778331173)) (lf 69823216705583) (lf 1117015867454455960)) (node (node (lf 1433735) (lf 17249067233) (lf 1433735) (lf 1433735)) (node (lf 25841543503907) (lf 15435874368) (lf 25841543503907) (lf 25841543503907)) (lf 56630687899719) (lf 69825364451407)) (node (node (lf 7896026205551422750854) (lf 3350935) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11879702701) (lf 1053955576194228418) (lf 6913024035)) (node (node (lf 14832345237) (lf 15435874309) (lf 14832345237) (lf 14832345237)) (lf 94300641436780481776779288) (lf 6241804357) (lf 9150634525732254580904))) (node (node (node (lf 1351813) (lf 16711884985) (lf 1351813) (lf 1351813)) (node (lf 30239724199971) (lf 123155503644696) (lf 30239724199971) (lf 30239724199971)) (lf 1144019320927797406) (lf 122060556427466)) (node (node (lf 1543675923) (lf 3178761) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 125358687682646) (lf 129205167022243) (lf 129205167022243)) (lf 127008023109831) (lf 122610245099727)) (node (node (lf 119309428007061) (lf 3342685) (lf 119309428007061) (lf 119309428007061)) (lf 4094058517) (lf 14832738501) (lf 61029942616103)) (node (node (lf 12819112095) (lf 11275395112) (lf 12819112095) (lf 12819112095)) (lf 270248416591036442) (lf 3468384250458863616022) (lf 7181475917))) (node (node (node (lf 110512261243017) (lf 69826438225983) (lf 110512261243017) (lf 110512261243017)) (node (lf 6715398561535624495238) (lf 128654135607336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5033746499) (lf 8389402717)) (node (node (lf 1946329107) (lf 3211543) (lf 1946329107) (lf 1946329107)) (node (lf 11611234469) (lf 136354475212896) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 4722803383716721393744)) (node (node (lf 10404369013426501156891) (lf 3342703) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 252231819058266134) (lf 16040730831) (lf 1071984270166769830)) (node (node (lf 53330676293657) (lf 15301927012) (lf 53330676293657) (lf 53330676293657)) (lf 4094124077) (lf 8120901719) (lf 13503516619794991923246))) (node (node (node (lf 1417373) (lf 2105473) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 12482773050) (lf 101716168335525) (lf 101716168335525)) (lf 6778593349) (lf 1135030266232520860)) (node (node (lf 47832447049751) (lf 3227943) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702699) (lf 139654620758136) (lf 11879702699) (lf 11879702699)) (lf 58829979623499) (lf 141302345474265)) (node (node (lf 1946378261) (lf 12214255621) (lf 1946378261) (lf 1946378261)) (lf 8120639543) (lf 15101206735) (lf 128108608659657)) (node (node (lf 2886000675) (lf 12215001142) (lf 2886000675) (lf 2886000675)) (lf 138551150198956) (lf 66526963769369) (lf 140203773485231)))) (node (node (node (node (lf 1597575) (lf 679987) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 16644186232) (lf 125905424130211) (lf 125905424130211)) (lf 96111964126363120197550110) (lf 52233044189211)) (node (node (lf 1695919) (lf 17249018081) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 17046683712) (lf 58827831861283) (lf 58827831861283)) (lf 98530627489893313900199942) (lf 105784551419033653416149022)) (node (node (lf 48930482233367) (lf 3211591) (lf 48930482233367) (lf 48930482233367)) (lf 450611) (lf 630859) (lf 1876069)) (node (node (lf 2214846491) (lf 16643981317) (lf 2214846491) (lf 2214846491)) (lf 136901614182553) (lf 6241689621) (lf 7181459531))) (node (node (node (lf 188423) (lf 8658067549) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 136349643374616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 70922862583841) (lf 122060489179290)) (node (node (lf 1812127763) (lf 3178765) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 138552827412566) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8486466157489772093574) (lf 140202699612319)) (node (node (lf 7969714099905612644488) (lf 3277151) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 32989107339300) (lf 5436465223) (lf 61029808136231)) (node (node (lf 14966579355) (lf 12483354682) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 423386199232135190) (lf 8389435469))) (node (node (node (lf 237585) (lf 576530578674532414) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 102266795671606) (lf 1384489) (lf 1384489)) (lf 3615931174303144902723) (lf 8389369933)) (node (node (lf 204821) (lf 3162395) (lf 204821) (lf 204821)) (node (lf 12684992677) (lf 128658162139236) (lf 12684992677) (lf 12684992677)) (lf 119310502125705) (lf 4722803383716452892704)) (node (node (lf 102814874558611) (lf 57349) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091735) (lf 14966972615) (lf 1908841)) (node (node (lf 123705863954589) (lf 15704580202) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860061) (lf 53332287348761) (lf 17114718443))) (node (node (node (lf 253969) (lf 70927023808609) (lf 253969) (lf 253969)) (node (lf 128105521160359) (lf 123157785346106) (lf 128105521160359) (lf 128105521160359)) (lf 125907571876035) (lf 53332690034775)) (node (node (lf 84023517546408279781031942) (lf 3244331) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11745452199) (lf 12175328513094859710530) (lf 9445746397716005191888)) (node (node (lf 6241394717) (lf 524293) (lf 6241394717) (lf 6241394717)) (lf 66524279136297) (lf 15101206729) (lf 15638257833)) (node (node (lf 3615787041520735256611) (lf 1187904) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738356244535) (lf 123709622509721) (lf 17248936169))))) (node (node (node (node (node (lf 155655) (lf 17248886993) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 14630469649) (lf 1351717) (lf 1351717)) (lf 35738356211743) (lf 123709622395033)) (node (node (lf 385055) (lf 70926889394241) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 138550948364346) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026932878448541828) (lf 69825498701911)) (node (node (lf 118208171548823) (lf 3260721) (lf 118208171548823) (lf 118208171548823)) (lf 16040583343) (lf 129206375243971) (lf 9445746396616225063072)) (node (node (lf 10537361557) (lf 14362386518) (lf 10537361557) (lf 10537361557)) (lf 3825541145) (lf 679955) (lf 15638241481))) (node (node (node (lf 1089541) (lf 16913465572) (lf 1089541) (lf 1089541)) (node (lf 1026915284316102788) (lf 92369177608216) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200551866527) (lf 423388948615217178)) (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 126457259802696) (lf 129204361732267) (lf 129204361732267)) (lf 127007083520195) (lf 140202833862875)) (node (node (lf 3246879176145877778440) (lf 3195211) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3691405347) (lf 630853) (lf 468429893160960036)) (node (node (lf 4228112411) (lf 17046741118) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 50583441014804) (lf 131407411765419))) (node (node (node (lf 1368199) (lf 141304224522429) (lf 1368199) (lf 1368199)) (node (lf 100617059377319) (lf 11274813480) (lf 100617059377319) (lf 100617059377319)) (lf 4722659250934311682080) (lf 53332555816989)) (node (node (lf 10134659219) (lf 3326221) (lf 10134659219) (lf 10134659219)) (node (lf 368683) (lf 128657491050586) (lf 368683) (lf 368683)) (lf 3837319128084159971396) (lf 9371954918370892693662)) (node (node (lf 1269787) (lf 3195245) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 7449731147) (lf 495452590436827174)) (node (node (lf 1318945) (lf 14362001415) (lf 1318945) (lf 1318945)) (lf 103366643761306) (lf 122060287959190) (lf 69826438324327))) (node (node (node (lf 9887797121271134814212) (lf 140203773386943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128485) (lf 123157516910646) (lf 57727649128485) (lf 57727649128485)) (lf 1613893) (lf 123709890977949)) (node (node (lf 1237015) (lf 3211553) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 136354877866086) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443769540) (lf 123710025179345)) (node (node (lf 120409073901723) (lf 1187845) (lf 120409073901723) (lf 120409073901723)) (lf 101167352037526) (lf 44535523156041) (lf 66527500754985)) (node (node (lf 1008894837821472912) (lf 17046683655) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 68723839311901) (lf 8120967257) (lf 16040911023)))) (node (node (node (node (lf 548899) (lf 140753462165680) (lf 548899) (lf 548899)) (node (lf 6778298403) (lf 15301640209) (lf 6778298403) (lf 6778298403)) (lf 34638576148527) (lf 1117015867454570648)) (node (node (lf 1433745) (lf 141304359002337) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 14630469696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56629748359235) (lf 52232909938767)) (node (node (lf 118209782210711) (lf 3162431) (lf 118209782210711) (lf 118209782210711)) (lf 35737416605737) (lf 129207314800843) (lf 6778806307)) (node (node (lf 12684894365) (lf 15033475168) (lf 12684894365) (lf 12684894365)) (lf 66524816023593) (lf 6107586627) (lf 16712016041))) (node (node (node (lf 565253) (lf 17249018041) (lf 565253) (lf 565253)) (node (lf 30239724216359) (lf 109961363914776) (lf 30239724216359) (lf 30239724216359)) (lf 1144019321196298414) (lf 122610379350171)) (node (node (lf 1450129) (lf 3293443) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 139651399532616) (lf 102816082649251) (lf 102816082649251)) (lf 118211393151171) (lf 123710025162911)) (node (node (lf 101715094462601) (lf 3211601) (lf 101715094462601) (lf 101715094462601)) (lf 3825623077) (lf 14832738507) (lf 15369543845)) (node (node (lf 6375858207) (lf 10200743943) (lf 6375858207) (lf 6375858207)) (lf 279256166205636650) (lf 47834326425623) (lf 15772237994))) (node (node (node (lf 79790579942186610048679940) (lf 70927023726687) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338427555) (lf 123156577386536) (lf 127005338427555) (lf 127005338427555)) (lf 4765294659) (lf 68725718605901)) (node (node (lf 1220629) (lf 3260687) (lf 1220629) (lf 1220629)) (node (lf 368677) (lf 125359358771296) (lf 368677) (lf 368677)) (lf 3837319128084159954952) (lf 53332690051153)) (node (node (lf 50031738707987) (lf 3211631) (lf 50031738707987) (lf 50031738707987)) (lf 34638307581975) (lf 14027448523) (lf 131407143297191)) (node (node (lf 35736342732825) (lf 15033171975) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026797) (lf 1777753) (lf 69826438324271))) (node (node (node (lf 1286277) (lf 1153061708313116862) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750325256) (lf 136351656640566) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 6778560579) (lf 139103322218653)) (node (node (lf 47830836387863) (lf 3227941) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 138554169589866) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443769480) (lf 123710025113761)) (node (node (lf 981886983952621714) (lf 10201636888) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362543159) (lf 12396644407632502292496) (lf 57731139051561)) (node (node (lf 2885984291) (lf 11274616849) (lf 2885984291) (lf 2885984291)) (lf 139100906021037) (lf 8120901657) (lf 131407411994831)))) (node (node (node (node (lf 1597573) (lf 140753059315888) (lf 1597573) (lf 1597573)) (node (lf 6778363941) (lf 15704342545) (lf 6778363941) (lf 6778363941)) (lf 69823216705567) (lf 1794139)) (node (node (lf 1695879) (lf 17249050873) (lf 1695879) (lf 1695879)) (node (lf 58826892337187) (lf 15704342592) (lf 58826892337187) (lf 58826892337187)) (lf 47834057990211) (lf 69825364451359)) (node (node (lf 1253401) (lf 3178821) (lf 1253401) (lf 1253401)) (lf 11879702697) (lf 1053962173398221003) (lf 7181459523)) (node (node (lf 14832607389) (lf 15436128358) (lf 14832607389) (lf 14832607389)) (lf 101717107875993) (lf 6241804309) (lf 1925227))) (node (node (node (lf 1613957) (lf 141303956185305) (lf 1613957) (lf 1613957)) (node (lf 56628540137507) (lf 125354526933016) (lf 56628540137507) (lf 56628540137507)) (lf 35738356260913) (lf 999920078253801626)) (node (node (lf 1812111379) (lf 3211529) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 126458199326806) (lf 837765199746654370) (lf 837765199746654370)) (lf 7896134315035445444742) (lf 140202699612375)) (node (node (lf 101715631349897) (lf 3162463) (lf 101715631349897) (lf 101715631349897)) (lf 3422855189) (lf 990906280989769924) (lf 61029808365639)) (node (node (lf 14966595743) (lf 12214255623) (lf 14966595743) (lf 14966595743)) (lf 279255615845777434) (lf 423386749323591702) (lf 7181475885))) (node (node (node (lf 6198790635083801870468) (lf 70377267904606) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 136350717116456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5570617411) (lf 6510321693)) (node (node (lf 172051) (lf 3227927) (lf 172051) (lf 172051)) (node (lf 12684992683) (lf 138553498501216) (lf 12684992683) (lf 12684992683)) (lf 110514274869385) (lf 3579091739248066953248)) (node (node (lf 87421711769747) (lf 3252619) (lf 87421711769747) (lf 87421711769747)) (lf 279253966913847318) (lf 13893198023) (lf 127558852591782)) (node (node (lf 87045020344130017658339344) (lf 15435874311) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4094124061) (lf 5973401625) (lf 13503584176538449985582))) (node (node (node (lf 1679517) (lf 70927023841401) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 109963645616186) (lf 101716705222823) (lf 101716705222823)) (lf 6778626117) (lf 1135028616763637916)) (node (node (lf 84022336846697872777953286) (lf 3309863) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702695) (lf 139654889193596) (lf 11879702695) (lf 11879702695)) (lf 58829979639883) (lf 141302345474257)) (node (node (lf 6241361947) (lf 12214902838) (lf 6241361947) (lf 6241361947)) (lf 35737953558569) (lf 123709085556937) (lf 128108608659625)) (node (node (lf 3422871587) (lf 12482723857) (lf 3422871587) (lf 3422871587)) (lf 138551150198940) (lf 66526426767385) (lf 140203773452495)))) (node (node (node (node (lf 1335443) (lf 6577340466) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 16912449553) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309487) (lf 51133398278171)) (node (node (lf 927837191354318982) (lf 1157564759124410592) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 117661166649416) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98531217785703672605851654) (lf 105785658228184424664121374)) (node (node (lf 48932092846103) (lf 3227975) (lf 48932092846103) (lf 48932092846103)) (lf 483379) (lf 5436448837) (lf 6778806341)) (node (node (lf 2214846487) (lf 16644087928) (lf 2214846487) (lf 2214846487)) (lf 101717040758936) (lf 50583441129540) (lf 7181459499))) (node (node (node (lf 319495) (lf 8389369917) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 138548666662936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738221944865) (lf 1810525)) (node (node (lf 3422740499) (lf 3195149) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (lf 8486466157489704943750) (lf 140202699579599)) (node (node (lf 7969822190145161576596) (lf 3318163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 32989107339284) (lf 6376005711) (lf 495453140528414790)) (node (node (lf 12819095703) (lf 524295) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 122610110881991) (lf 8389435437))) (node (node (node (lf 368657) (lf 69826371108926) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 12214337590) (lf 26940786663461) (lf 26940786663461)) (lf 13356277955) (lf 8389369885)) (node (node (lf 237589) (lf 3195163) (lf 237589) (lf 237589)) (node (lf 846773498580123812) (lf 136354743648356) (lf 846773498580123812) (lf 846773498580123812)) (lf 128107132035269) (lf 4722803382616941264928)) (node (node (lf 120407060603027) (lf 1105925) (lf 120407060603027) (lf 120407060603027)) (lf 101717107859607) (lf 16040714439) (lf 66527500755045)) (node (node (lf 123705863954585) (lf 16643981319) (lf 123705863954585) (lf 123705863954585)) (lf 4362575917) (lf 66526426882121) (lf 16040943823))) (node (node (node (lf 385041) (lf 70927023808577) (lf 385041) (lf 385041)) (node (lf 101716705222821) (lf 125356808634426) (lf 101716705222821) (lf 101716705222821)) (lf 125907840344261) (lf 53332690034767)) (node (node (lf 87421443301523) (lf 3260715) (lf 87421443301523) (lf 87421443301523)) (lf 12819226795) (lf 12175328519692063703115) (lf 8302034753247350751392)) (node (node (lf 4093878293) (lf 1089600) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 8265082710607389065360) (lf 136904835915977)) (node (node (lf 11208532131) (lf 13422362641) (lf 11208532131) (lf 11208532131)) (lf 35738356244527) (lf 136903762043081) (lf 16040927441))))) (node (node (node (node (node (lf 286727) (lf 17248886961) (lf 286727) (lf 286727)) (node (lf 2751766563) (lf 14630920282) (lf 2751766563) (lf 2751766563)) (lf 69823350956087) (lf 136904298930329)) (node (node (lf 647215) (lf 70926620958785) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 139650460008506) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1026932878649892996) (lf 53332690001951)) (node (node (lf 118209782161559) (lf 3309873) (lf 118209782161559) (lf 118209782161559)) (lf 8781505959783715651750) (lf 129207314784459) (lf 6913040483)) (node (node (lf 12684861595) (lf 14630469637) (lf 12684861595) (lf 12684861595)) (lf 8120639529) (lf 6107619411) (lf 15638241449))) (node (node (node (lf 73733) (lf 2039929) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 100065759117336) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 414381199000682522)) (node (node (lf 663569) (lf 3227907) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 128656283091016) (lf 102815948431523) (lf 102815948431523)) (lf 118211393167559) (lf 123710025195679)) (node (node (lf 3246879176145877762056) (lf 3244363) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3691405331) (lf 761933) (lf 15638241477)) (node (node (lf 6375596059) (lf 1187847) (lf 6375596059) (lf 6375596059)) (lf 33539064487963) (lf 1761367) (lf 15973834954))) (node (node (node (lf 1630343) (lf 16980353213) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 109962437656616) (lf 127005338443943) (lf 127005338443943)) (lf 4722659250934043246624) (lf 6241869901)) (node (node (lf 10403094675) (lf 3162383) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 136354072559706) (lf 3288703013) (lf 3288703013)) (lf 3246987285079943315464) (lf 9371950412022486253726)) (node (node (lf 32437539397651) (lf 3309933) (lf 32437539397651) (lf 32437539397651)) (lf 34638307680295) (lf 6375989319) (lf 131407277777095)) (node (node (lf 35736342749209) (lf 14362402902) (lf 35736342749209) (lf 35736342749209)) (lf 104466155389082) (lf 118761685827734) (lf 61030076833871))) (node (node (node (lf 1286289) (lf 140754603065566) (lf 1286289) (lf 1286289)) (node (lf 2066251531580122365960) (lf 125356540198966) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 4899512387) (lf 139103053766861)) (node (node (lf 30238247673875) (lf 3244321) (lf 30238247673875) (lf 30238247673875)) (node (lf 3154468903) (lf 138553901154406) (lf 3154468903) (lf 3154468903)) (lf 7969930299079227113608) (lf 141302345490649)) (node (node (lf 120409073868947) (lf 1089553) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552431766) (lf 53331750412361) (lf 57731273269289)) (node (node (lf 1008894837687255184) (lf 17046757502) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8389107757) (lf 6510288921) (lf 17114718415)))) (node (node (node (node (lf 9518817198302440767492) (lf 130857454665904) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3020234789) (lf 15302008932) (lf 3020234789) (lf 3020234789)) (lf 34638576148511) (lf 1117012018962432152)) (node (node (lf 1695889) (lf 17249067257) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 15033172032) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47834058006599) (lf 69825364451415)) (node (node (lf 6715326495144419672198) (lf 3277119) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11215841098488869093392) (lf 129207314768067) (lf 7181492323)) (node (node (lf 14832378013) (lf 15301640197) (lf 14832378013) (lf 14832378013)) (lf 66524816023577) (lf 6107586579) (lf 15638012073))) (node (node (node (lf 1122437) (lf 16712016089) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 117657945423896) (lf 56628003282983) (lf 56628003282983)) (lf 1144019321196298398) (lf 121510733373595)) (node (node (lf 1712273) (lf 3326211) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 119861129461846) (lf 129204361715875) (lf 129204361715875)) (lf 127007486173379) (lf 140202833862863)) (node (node (lf 119309428007063) (lf 3342673) (lf 119309428007063) (lf 119309428007063)) (lf 3825623061) (lf 14027432133) (lf 127558718357668)) (node (node (lf 10805829787) (lf 10201653272) (lf 10805829787) (lf 10805829787)) (lf 279256166205636634) (lf 52232641372183) (lf 130857655943338))) (node (node (node (lf 79791760533807327459983364) (lf 70927023726655) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 125355600674856) (lf 127005875298467) (lf 127005875298467)) (lf 5033730115) (lf 68725718605853)) (node (node (lf 1677893651) (lf 3293455) (lf 1677893651) (lf 1677893651)) (node (lf 499757) (lf 126458870415456) (lf 499757) (lf 499757)) (lf 114912455614661) (lf 53332690051105)) (node (node (lf 10404224882845128286226) (lf 3285391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 279253966913945638) (lf 14027448519) (lf 130857454854342)) (node (node (lf 53328528777241) (lf 15033491552) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026781) (lf 6510288983) (lf 69826438291535))) (node (node (node (lf 1417349) (lf 1153061708313116862) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750308872) (lf 138550679928886) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 5167980613) (lf 1135030266232520908)) (node (node (lf 47832447000599) (lf 3162407) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 139653681234026) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443753096) (lf 141302345490593)) (node (node (lf 1286173) (lf 11274616837) (lf 1286173) (lf 1286173)) (lf 3825655849) (lf 123709085573321) (lf 66527500509225)) (node (node (lf 3422855203) (lf 11275477032) (lf 3422855203) (lf 3422855203)) (lf 139100906021021) (lf 66526963769417) (lf 131407411994799)))) (node (node (node (node (lf 1204359) (lf 811091) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 15704662122) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216672815) (lf 52233044189267)) (node (node (lf 1433759) (lf 141304224751841) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 16643981376) (lf 58827831877675) (lf 58827831877675)) (lf 56630687883331) (lf 69825364418639)) (node (node (lf 18143619768341) (lf 3342661) (lf 18143619768341) (lf 18143619768341)) (lf 11879686313) (lf 1679437) (lf 7181459491)) (node (node (lf 8117414157133615939732) (lf 15704342533) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297257) (lf 5570600981) (lf 7449960547))) (node (node (node (lf 1105927) (lf 1153058409375531192) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 126454038577176) (lf 56628540203047) (lf 56628540203047)) (lf 35738356260897) (lf 122060556427418)) (node (node (lf 3422724115) (lf 3227913) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 128657222615126) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8486430125394151096454) (lf 122610245099679)) (node (node (lf 119309428072601) (lf 3211615) (lf 119309428072601) (lf 119309428072601)) (lf 4094107669) (lf 1695823) (lf 61029808365607)) (node (node (lf 10671579287) (lf 12214919222) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 396364601467912214) (lf 8389484621))) (node (node (node (lf 7379382255801213173892) (lf 70377267904574) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707362447494) (lf 138549740404776) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6644359235) (lf 68725987057741)) (node (node (lf 1946361877) (lf 3277079) (lf 1946361877) (lf 1946361877)) (node (lf 11879686309) (lf 139653010145376) (lf 11879686309) (lf 11879686309)) (lf 114912455614601) (lf 4722803383716721393696)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (lf 279253416822489110) (lf 14966972619) (lf 1071984270166769830)) (node (node (lf 87046200935750735069642768) (lf 15436144742) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8389107771) (lf 53332287348809) (lf 13503584176538181550126))) (node (node (node (lf 1679533) (lf 70927023841377) (lf 1679533) (lf 1679533)) (node (lf 97318121824393) (lf 117660227125306) (lf 97318121824393) (lf 97318121824393)) (lf 97926681079912863791333380) (lf 1135030266232406172)) (node (node (lf 84023517438318590189256710) (lf 3162411) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819243183) (lf 58829979607107) (lf 141302345474209)) (node (node (lf 2214830101) (lf 12482723845) (lf 2214830101) (lf 2214830101)) (lf 35737953558553) (lf 14027432137) (lf 16712016103)) (node (node (lf 6644097059) (lf 12483436602) (lf 6644097059) (lf 6644097059)) (lf 138551150084252) (lf 123709622509769) (lf 140203773452463)))) (node (node (node (node (lf 1597587) (lf 2072825) (lf 1597587) (lf 1597587)) (node (lf 774711505958748292) (lf 16912621692) (lf 774711505958748292) (lf 774711505958748292)) (lf 105015911309471) (lf 52232909905947)) (node (node (lf 1187857) (lf 3162371) (lf 1187857) (lf 1187857)) (node (lf 10994736874783114616866) (lf 119860189937736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98531217821735768159698950) (lf 105785658223678075989245982)) (node (node (lf 18143619751945) (lf 3260743) (lf 18143619751945) (lf 18143619751945)) (lf 417827) (lf 6241787981) (lf 6778806309)) (node (node (lf 4228128799) (lf 16912449541) (lf 4228128799) (lf 4228128799)) (lf 136351858475176) (lf 50583441129492) (lf 61030076801099))) (node (node (node (lf 581639) (lf 70377133539388) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 139648178307096) (lf 96218610196643) (lf 96218610196643)) (lf 2398355985748246003744) (lf 6510321755)) (node (node (lf 5570224147) (lf 3244301) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 123159932829786) (lf 3288703019) (lf 3288703019)) (lf 1646665) (lf 140202699579551)) (node (node (lf 7969822186296669536392) (lf 3342687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 30789681315860) (lf 7449747535) (lf 495453140528414758)) (node (node (lf 14966579351) (lf 1105984) (lf 14966579351) (lf 14966579351)) (lf 104466222637226) (lf 122610110881943) (lf 1639368545190641708))) (node (node (node (lf 630801) (lf 141304358887647) (lf 630801) (lf 630801)) (node (lf 26940786663433) (lf 109963377180726) (lf 26940786663433) (lf 26940786663433)) (lf 13624713411) (lf 105181121531399715726917660)) (node (node (lf 83572884127876) (lf 3244315) (lf 83572884127876) (lf 83572884127876)) (node (lf 1433647) (lf 138553766936676) (lf 1433647) (lf 1433647)) (lf 128107668906181) (lf 123710025212121)) (node (node (lf 120409073885339) (lf 1089543) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 16040845519) (lf 57731273498697)) (node (node (lf 123705863938201) (lf 16644104312) (lf 123705863938201) (lf 123705863938201)) (lf 4362575901) (lf 48934106505241) (lf 16040943791))) (node (node (node (lf 647185) (lf 70927023611969) (lf 647185) (lf 647185)) (node (lf 128105521160357) (lf 126456320278586) (lf 128105521160357) (lf 128105521160357)) (lf 918844288368394372) (lf 69825498701915)) (node (node (lf 100615582834835) (lf 3309867) (lf 100615582834835) (lf 100615582834835)) (lf 16040452267) (lf 120410416455883) (lf 9445746397716005191840)) (node (node (lf 6241361941) (lf 13422362629) (lf 6241361941) (lf 6241361941)) (lf 4362543145) (lf 712787) (lf 136904835915945)) (node (node (lf 11476967587) (lf 13422960712) (lf 11476967587) (lf 11476967587)) (lf 35738356244511) (lf 119311441666201) (lf 16040927409))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xb40158029004e31141cf857b1716168c13589770c7a089c5c786a90df52e9e5c88bb112de0e345d38ba2976f1de43a84ba7823a25ac2ff8bb112de2e44072896512ba1d6c3b289930bca12ac4c5874f0b921f943f18ba6976331645c88c51176217345d14bb181ca2edc5fd8987176225fc5c885e916e92ede5c8898b01ca171c6288b91176225fc2f78bb709122e445d8897f01ca2ee46268bbc97632ec462cc98318a62e425d8cbb112f52f561b98bb8976325944ae80e5023a25ac2ff8053176e050409f818b0b8e129c2e281b5013a12ac4c981c51722310c1c181e30dda1aac4d18c5917aa2ec262cc75b062a204c181828c976f04744b5802b00520dac5db4c57902a0be44054c559306314e2e98bd298872e446218c51870625ea627c24106c931363b18c4c977b2ef44b94c4d805a009c2644c4b8d52129c2e44c4398862e8a624c7e30e9d310e5c88c43188f174c4c14c438b9a2e442f28c4313153116072802b0052009c19f826b0636089c1b28972988703945fd89870b0200b401485a30c9222644cf4c418f8621525dbc395176d30fe3bd880e986712243ac4c2d844e0d3a60dcc1b132d302620388569723266c5c88c09186630b261ec22706c930b61b58837103e267c08e896b0b9a181c6164c099722266c4bd836b06da25cc6048983187a226c4c54c3d8b9e2f4a604c11d12d603944b2895d0c023022613c7db16bd2e465c8899a97ab0fe46134b9192f62f545c84c3b8d0a30d261cc02b00520d0a61bc3e1173130d6203885898671d6c3bb8783174130c6044841b119a253c4874c2f89261cf25e1c6631091047608e8bc313360e245d1c02b00520cfc40d8ba2980714f4601493592ae24d2616c98b178300b40148bc091a324fc458c08911622342615c3d7075d2f0e5e1811d17a5302e1fc836297eb059c31d4bc3930604740728bf517860dac605837112e52fd64c1811d17ea2f0e2fc8bc313152fd65fa897a976f2edc4b94c2988ba12da613c40706c625ca5fec82d06c52e7e33c8b9e97eb260c08e80e517ea2ff44c54bf58052009c0e98126823b175408e4bf182ce0f1a08ec11d17e92f9e3ad8814976315ec5d84be58f9e21525d8c87d10ae2e7422387c3131e0c243c2880e823b25ec4c180e5023a25cc5f28bb113252f962e685c709562f925d8c5cd18160e5c4b78821131e1d845ce411d930604745d883f9080e268c43586ab17e12ec60728bb117ce268a5d8c5cd01ca2ec244bc87910b1047608e8896984b0f8422148978bce262c44b8bd5133d308e25585c698431c1c40e4c1f8e0e1cf260ec7070e81306e3d8898e983309243a84c1788420f0260ac68510b1304e3fa8866982312ac3a74c0f8fa2215a606c36b06c5302e4b2895d181317142e3836506c607042ad8c0786020272602c87b0d121b6c601c53f10a9300633c885497ff17dc2e24bfd96ea261c5fdc6a10b892fe62bd8bf78f1e20525fac5ed13352fce17f83c697e3179c4c54bb1976221e45c84bef895617225f6c3c907812fae3e2874497d30c8c1a74be78b9a179c5d7898a91b7255c46d4be58bd625fa5d8cbb110b12f8e0e0843297c317e42e24bdf90b2152c42b4bdd8d5621aa5edc08902a2232446ec95911b92f662d8854910a92f5e347885897ab00ac0148bcc97a700b40148bca97a315cc4084bcf8e1e1cfa5e6c3e106852f2e2bf85a097930f4441f4bc78d662f16286863a978700b4014881f133e2f0632985a4977f1f844344bbd93262eee1248364977300ac0148bb786360cfa5dac87b176719fc42c4bb18cf217125d7c6ab0b892eb635b85ca97570f2c1d64ba9872e0d925d3c6ad01392e963f08866974700b401485a09743263c5ce8992973f12242e54b9d8e0e00b4015872497371ad42e54b998c8620fa5cbc4910e792e563878b6692c70fe41b4400192c600044ad8089047a232c5c9c95511e52e4640f899e971f0da44b2895d083e107404e4b8d8ef21f843ab4b8b863a2e260158029067d2e1e40d85a0970b12642d88b838a961cf25c0c4890b612dfe255875496fb00ac013826e96f7255448e4b798e1e20725bbc5870d1a12642d84b75805a00a45b9c5810b412dc63f0881296df00b401384c90a76133247ec94f11f92db618e83d706752dae18d836f067d2da6239872496cf160440e4b618aba2d825b2c7d90f5d2d8e43a885696c30c1404e4b5f911e219a5aec7090f452d6e118873e96b315643194b5785460f0a5aac7e716a7222c4334b5181e603c45874b4f81b628ca5a6c3bd0c752d2e4118acc9693109435f8870968f0f040e08636968b059c31b4b4381de0d425a0c473167f17442ce4b3d84620d3a59dc42507812ce64458b378fb621a259ac8a3001d2c7e0078215163d2cce3338078966308141014b2f80ca075c45e895911c92cb64648b2b80ca229445e4b2991420354593c89f001d2c9628787ac96470374590c00f163f019444f895711752c76463895712552c6e35c86329633104442b4b178956170a58ac50908c52c4e420886a96230ef431b4b0f846a08dc586c00f0112228c4ac88c8961723240444b0988be1e9a583c1070b8d2c162558b0384921d52580cb01156217bc54e4b018bb217745504aff94be17745304afd86e60e0c52e4afb956617645664af795ee2be62f285d315612bde55c85cf15a5) (ReplayFast.packedGroup 6 0x32ce191881c99630c6c1a94caf839a035c0904cad801e23c459ac95911452296452846d16692cb65968088995712242db4ca985960b1c2244ca786360d42652c7a30a3613e2651c7c5181132860e58405088d326e1c189fa9927035c19e4bcb81b62f2a62ec1d30db52dc61e584429153173450b8c5d103e208c50d8a0f13f6324c5b88a131152288c6508c9b13dd32863ae8709015e02b404580670426222c40888490f861cfc113823113e632744fb8421078221ac1b480c90c5a05aa64ec383063a0f2c19d4c9b9152288c62e80af015a326c3e1888b1021326e64d88a91446173462e881f143627ec4118a0f19262dc4509875d142e1c2405680a90e7e1cf411384891942081414482851946329c64e8ca4994f02b411380a9142e31744118a0f0b9a27ec6498b711426207c50d875d0912328410282890b96280c2498ca58f1e27fa651c12f06b60e82650c709015e02a43928b6908ca27fc3c784e8993722a451185cd18ba207c50d89fb1046283c6498b7114261d7450b8709015e02b464d873d111620543c7888b13fe32744354c9b8f8623ce44588689153173462e881f143627ec4118a0f19262dc4509875d142e1c244d3809f011a01a443e87c50e7e1cf442a8857044e0bb42a381ad07f2101c200808913e627dc465836906c20efc454812f056e23cc1d181e904b608e25b8c81f1436208c5078c9b0eb61da43b589ff13de207c50d8b71144621f405780ad190e22644078a0b0f86215442b8685080e280c58289f296e302bc056888b16e1326e4118a0f103e286c1c18a17015a02a465082050426326c4f78ca30ef60a22651c08d00d2089c1218249056e27cc1a783f907f60efc4fb4ca18e1202bc05680a916d21c944ff846519162054274888b113212242558a231416280c64fc57f0d0a16c2649cc5d142e208c5078709015e02b44218c931916205264dc31b13e6206c05680a9040a084c19a89ef0b42092414484730f0227fa649cc5d1086324c05780ad011e02346474c9398ba207c50d8823141e27ec1c183c900d2019c1f88a17134e259404f8c9b084227cc18d8c929937326c5098c5d103e286c4118a0f13f60e0c1e485cd10862f9c50b8709015e02b443588690f861cfc39e8815044e32744ff878f13de084c118834313e6036c1b08369025e27aa64ec4730926280c35a86ab140e282c2c0863f0b39326e62e884300d2019c1f88c9b063627cc2108bbe9937317440f8a1b1046283c4fd8383079201a403383f11086211c50b8709011e01ac19d8b670426281c4f78bbf077218dc31c88650d4a1ad4289860b08c21e043a74c9984920da264bca13192b1f844084c938e12207419e833b0b0a160c06e820d042a003c44f87b31142324645d806497cf02bc0568be6991f1fe44084c8d8cf21c02645c75b0ef21dec4ff89ef1913084c5b44c87815e02b440a4c5f8e1202bc05688150fc21d6c39e8a1298bb31745058a1f0ca6317c4108a1b110232164fd8c8387c220fa640c3c9107d31fe1eb883e98e302bc05687e1101d317650f85cd18ba20ac50d8c71140617dc2fd89ff13d60e2406d8a170f7227ec1f08c69067a197440d8c7f0b41317e62f8a1698e3317441585cd18e227fc30289eb0afe286c50f838901b620942cf85a1107a11941a182050f0a1cba638cc5d1056286c43985a70dce1b246388a17143e259404f808f011a022c035806900ce12fc30781150f72224c51189fb07ee0f841c18c690c92197450386370c66144c00f80210f6e01940b482b7117a0efc45283f911ca2164221869903ad31fe4d38965013e11bc233859b00ca0d0c19e88bb03de31d61908b2698bb287c50b8c751436208462e4c7d88ca13a2593c8a1164d31d663880af01561c0433c8a17143e02b463a8649140e1a94511887518f7215463cc7c3102131d633c85cd18ea280c35085fb140e27ac63bc58118d531d62e680af015a15fc63689eb0c0a27fc3d88a0f102a1dc45098c73892616c2638ca1f0b9a01ac033863d0cee1b7c3798c6513fe17dc3028a0318df27ac636c57f18d7036c2cf4c65815e02b45f380af015a319440a4c6987c2319e441883e98cb285c05780ad011e02344178a1b0f62283c3b88787142620444f7870f0f861fe41c3886b0e7e1cf4118849313e6280c21085fb13f627dc4f583d118c70c74630c0db0679317e50f8c5d8f62283a62dc0890fa6233c49e8950852f0a5c14d86230c4205240a684f709e62c82491c95712450fd622f852b09090fce1fa807307e53166124828c98ab09343aa4c518fca09343a84c4989663122626c53308fd311e2588c450e9e172c3f287e3021a0272622c02109621d3c3aa87e504a5310e56685f915652ef6299848497731f944094bb1870a2ebe025812697472e8c552876d14a12e8e3af8761148d2cce3348b32972315642a6881290df1fa44374b8f8c0a1c0a5b7c4a90e9d00064bd8b9118aa2e4408e896b01ca0004443887d1316268c2fd8bae80032e8c5c88bb112de2e3c4bf876f071a0394016802b004e09ac1378b6f09920b842448b75130e172c33c86b51346216442a8c3503521cec0004ba3971e25fc2f48b90971f2e3c4c18ba317a52e9e3f0880a97472e446238b8f97222ec44b7838d1746039408e896b0bfe2e442f2898b17f6261c2c08ba7176225bc1c68c43104e)) (q (ReplayFast.packedGroup 6 0x1cf45c287410b6e16c41778b5101661a1c6b9c08901ea23344a788d685271d1c244867118de169c331863d0dbe286c5058af71ad6182c507857f015e02a44fd859d08ca11d4274859f0526288c44fc88b1ae50a4e50d8a0f110e125c24c86850b6a1b4c36b80b30396074425f8707134e027c4b2878f0ad627bc495892d12ae256444f88c7117a003c04480650456083418f829303f535ce67288a89adf0c7419d4d6b941e35ac6b78a229ae303942db4d6f8e0e1d74398857f0b4e269c05780a9013e022c03389ab12ca023c2ce846508e611b469589ff09ce2e143a085b7097a089c0728b51003e11844f9863b02d235b621083689ad715fc342859d08ca34ac2d84d69844e1d02695c0af015212242498d2a98df1d1c36f806700d618f440f8677113602bc05587030b9a181c6374d6785661eb26b2c0af015a358e3ec880e990b143c3d347478e8e286c40f8c8496d7084c5b54c858dbe02bc055806700d6358c64288730e0619da6b1c7471436280c033806b0bf219da642cc85143d319638387611a411d1e501874718ca288c50f8875190b18f46424d598e1e1f145ad4c7d90ea320a3a3ca0318fa319451189f30dbe1d1c2e580e51ab2351618d837306a131f650186df18fa172c2e28d45108202bc05688a90fb220426a2c4891a8931f663e874789121d1c6a2ca131082208c6a28a0f17ce307a3a3c0af015a21044088747102931f650181070ce2198c41386df0b86184c63e87791a3e34363ec88a898fb31f43ad8841190d31f65018d0d020e209c33886630dbe170c3098a0b0bca18f463e8d629a1b21046a24c7d815e02a440b8d0d18fa16726b1c671140631945118663141621ec6b08a130e7e089c08388270ce2198c36f85c30c260d844208c870f1e0e8a6b0c3f910ad319636f8c65111633945f38d4910ce284c3e18d230e7a122445485c29abf03942e54c65943e357c36f80af0156224c38188670bee1f6c63289fe9abf019c03586769abb007c0648cd29ab727ac08389f29ab327cc20389fa9aaf11cc2624d55803e12c408785ca9aa71fac4334d5188e616926a7c0c9078135360e98d109a97074c1c78d1181b60482338c6df015e02ac033806b1a2219c469886749a93222c5d24d4790f621526a2c0af015a31e26a1c0af015a1ec440787d9142d350612187509a7f012c1354d3b8f86215a684c3f908023422699c4f10f4d34c644c87029a23281c033806b0c7a34c46998a030bee19d44ff85811a76344269ec40110ad34ee2e68ce09a730d445a8834e9197232c0444d37892616da699cd31140e161c2e6863d1a6633642ce8d030c0a27fc2398d109a6b1c5c40e4d3380ce01ac33a4d3180ce01ac3384d2f8f0e27ba696c01f02ce334a695c4e713fd34a607283509a4f1e942894d2581ca16e2671cce3142d348e3f087db14261c3c50b4d0d8ef21e145098707141d32e63838cb899ff0fe442c4cfd8e1e1cf2647c31b0675228621b86d6912b17cc67e46df80d6019c36f88950d561ad4338489599fe19e403580671446343450586710c562254450887b19e522864508c8e9a43084c3924c8f815a02bc63d48a1914222ee3fd87a6914302bc0568d1f0f8620544398854912b285c44a8a23015e02b4439887b1436205405780ad011e02346474895944618f44d38965013e215442c87c305e21f2c3e28a13112a286c2f286d7033e022446388a11176347c3ad87710ef2283c4ff87090f6611cc5b485a5059a05dc0324d1f815e02b44074895815e02b444a87771025347662087a69a3702bc05484ab0efa17f42764d198bce33f268bc0db067d343667f8d0d19e53456109833a9a1b288c68689fa9a271f643d34d119046283a687c5ed18d534363718679015e02b443e8c7a9a17041c0a04cff8dbe01ac03386770d4219d236fc08f011633fc36f86c49a130f044fb4cff80d6019c67f86770d4a19d267fccff115221046724cf187960eba677c57f18e51b7e501863d015602a436f8cef19e2286c2e98d0799b23416066813b1a07036c4f54d01815602a41b5838f028227aa67fca0319e2286c2e98cef0c7a31bc2e980ab015204ec0668cd899fb074c36b4cf1940602a467780ab19e2050467dc9eb0baa33e631e8c6c99e333bc501863d015602a41b58cf513d604ec1cd80cd13de33c44fd4cf784260cfa67ac5d518d933c640f8821143e283c1f08213068533be33c8cef19e2282a679c81f143533c650185cf01ca33aa677c0e5140615fc33c8cf119de286a678c6790dc60394501857f19e227ac2ea85b499e302ac054806712d233c407f839901c2050a678c0e5015602a404589ab13e6044c18d801d018a03240a1836b073627bc4fd808d00d20d4c1a8823107f2101c1fd8a13144627dc43483c70fd60ada677c5d30b6933b62e98ceb8afe16d2674c0e50b69339e07785b499cb02bc0568ce38fb62042670c4730b39337e2bf859c99bb02b4054839718b130ee43f8c3a991f1ddc6474cdb8f86219a66cc57f0b3d07260e486da99af093c3ac4cd5849e1d52669c5130c7533462898638999f1f1439e4ccd8d0a2152665c32306a1332605680a9072e0a3a663c4930e8133163e2873e998711a424584c8998316245934cbf87f60d4265ec58b0656207265dc74906d132e61188740996f195465ac5830b0a2c82638c77718e1) (ReplayFast.packedGroup 6 0x26344d749a9933a26aa4c4c9a5135125764cc895c92b326044ac495792da255a4aac99512a9253e4c8894e928b25c44a2494192f2250249ec989127902764b4809c924b25a4492491f92ce247a020c02f008100de4af80369227009448949618066373202cc02f00b10156017805480af00bc02b404f8142013a026c0a1009901460508050809f00e4027404d80720132028c03900a102764b0809c8037006c04e40198032027200bc0170139008e4e38022937726fc01149b7936e008a4d9c9e3004526be4e780229357277c01149a993ce008a4aec9db004525664e1802292af26bc011495593ae008a4a7c9d3004525164d98022928326ec011493d9396008a492c9ab0045247e4d480228127024c01140918122008a023c047004501160228022808301040114037806e008a489c95d0045025604a80228087010c011406592260192007c913001d236648988d8811324f404448ad927a22b2460c94f118122be4a788ae9157253c455490d929e247a482c94f120922e64a788b8914f2554453490992aa2422476c95511d923564aa88d4916f255445b48f992b2251247bc959124923be4ac88f891d7256447548cf92ae2432466c95711ed23164ab88ee8e33250438c4089919e0222460c8cd011101964628064917f22fc03248af91820192007c8af001d22b6456800e915722ac00748a7914e003a655c37d1955317e3e18c5e9b4f17746d34c478036311a622c01b18892d4601d8b50961f00f45874d9d808e36726aac01b1aa9225644388949b271c1c6c94caf870232ba714c87d19452fae3878bea9ba30e6c6e84d9b808e366a6e3c39b1b8d03de01d80f686230294188430f814a0c3a0eac0a303a9076605181d883af028c0eb42178056085a07dc03b01f503d601d80f481f300ec07c423b807a08ea11cc03d047108f601e823c893700fc24d449f807e127a24ec03f093911de0168476809f009c027404d804e01322b6c0a70ad915ae053856a80a3009c0284dcd85a637326b2c7711ac930a60238c2899cb222c6724c4d806a313266ec77f19b92ef601a8bbc897b011c25e44b5808e12d225cc047097112ee02384ba896f011c25b4483806a120a02cc04100b115f6057857c81bf00c406f40e18062038218cc0ad0631078605581e083cb02ac0f24055808201520f3c0ab03cd015e020805696c3011c5b0410f8086043a088c0430221095e022825684a7011412941138086044a23fc03508fd038e01880e2844b00cc11241e38156078a12cc04504b109560228254890b00d42424481806a1202243c035090d088e0198222844300cc110421f8066087a6e7c0311b9d35ae2958d6a87eb00d41fa4e278bf2170a655c5e101de0d541a88227103632ac3ab4e258bc2339a711c1d30702110a710c1950cee387e03b83f69c3b14343194e1b89661d6270cc4931bbd385e28687a69c2b157c2a888129c2720342a988149c231f0c4064e0f8f8630b43a84e0d8a1a382e3f687a69c13014c2764e0786e22d0a702c4ab0bee1392701c2ff077d38060298142919337bc3e588bd811223244ac88bd0f721edc0324dff83760f026fec2ab077d231e46380889bf714043d34df98d4a21aa6fbc67910d536ce2498db29beb1ac44354df3892633f26f8c2cd067537be32c8ded87d220fa6f5c2f105de0d3a6f4c4191bcf1a2c42c4de581ae0fa419e4de382fe0cf26f0c5550f4d230e032893d1185377e3478ddd8b0e16c26edc1930df92cd659a800e9bb30b8c170834e9baf0ac41df4dd5840a1cba6e9c3c9077d37463c88609106d373e063818501c137360ff82229b9708041df4dc989121d3a6e3c0530c1205026e2c7c310e1370e3e1874e9b8308d4389873e9b7f15dc40a4dbd8f2217f441b4dbb8f8a21526dcc56b163b2c740444d478cfe351a6dbc2b3077d36d635a88709b671cf440b85b69b630bec3d4491992ae24626d7c24906c136b61918411075d36ae58c88571b53100452e442f849e0da2216c42f012e10b26d3c4930b71369632c883f02f21b5a6d1c4191b431a6442c4d9f81de177c2db4d9d896a153c2ae880e9b37107c5b0466d85fe0ada335c66b0cda01e26ccc6830db614ec2d84d9780ea01dc1f84d958b9e337a6c9c75d0e81364654083d11529363e4428c829b1b0c8c6c5c3fb069d36262398a9e980f01146034d878fd2108c4344d85862a1fa44094d838bc616046704d81885221aa6bfc2f7101935f617b88109af70c7418d8a5a9af310a435f886a9aef277c04e4d75837a172a6b8c7070e122b8a463c957118d35ae22f85129a8719ec2d8494b94260a4c50f8c6f1436283c3a3863d0afe174c2ce847313fe1de46a148a392ae252a149ca0f05261b7c6378a1b0ce2198c5058a131ad61d1c2bf85a715ee02bc054863d0b3a228c23284730c1a27fc3bc84ee9ad721ec6a48a229147284c3a386710afe169c637866315ee282c31e859d08ca11d4239846d0b3e228c3428d6b144524762448d70914703344ff81151426269c05780ab0152027c4b285b10b6a1b4c36b848901ca02cc29d819d02ee13a409c849d0f020dac48d891d13de25644aa88bd1146239c032800f03aa083c1ee831f067535ae36f8d4885271d1c338857f0b4e31bc3318af71416286c50786df134e027c4b2863d0eba1c1c6b5860d022a0a4c2ce846d0b3e))) (q (q (ReplayFast.packedGroup 6 0xc741eb8c7f1dc235bc77e833d0a4e081c06a8595192222fc453881d11b6233438a8151053e0eca7b5c65318fd3c2e3448f0a9ebb231c7ae8b0a9ed303640934f678bca231c5858ee31ea2167c2ce847508da32440698b349ecb11cc2644f638ef230427b0c4731ea216727afc5e5118e2c2c7718f5f1ea2167a7afc0d901a23d76648846b166922967ad881d0e4a0ca44524f5b8e1a1c2c59a4f598c7a21225a5cb4b15a93d5e3e28ad09697293454783cb06fe3bd45a54f5588023d0a7a9cee31d923d462c1858516693d3e4638b0b1196229c6488ee308d53d3610082b49e97229c0d188df02a13d261bf8a9899d330542bf85cf0d0a0fe467483629db32a647338ed89e8f3c9464e4f1b9d523bf41038f251e36105420988531e193d1606e80d5192222fc59388b70456013c1354f438796388a7a0c57f15793cfe54d83fb14e13cf60838c229e771a146754f39870e0dfc54b4f379e6a093c2e586b31df1308e2ff8c229e6b093c2598ef89e6711cc2d04f0d8bca3c340ea8e6c9e630c742f2833f01b603547548efd1712215c42c868b0d123cc478c88c7161622cc47189011922237477181d502a21b741da856903e6013c18882669e630b9417582ef04ce0ed413481510ede237c45b804e9e5f0284052826e9e5b051431b4f2b88e61db42ce881716d13ca617282ef04d13c9e1e488488e3320742d084510e313c662f28f189e4b179442c86890d16215c77e820700560c74792820f040e084c015831d0ca23b8c76b88c3161620743e687d105d61c6422883ad06721682792cf151e4a160c2ce845110393c9645588a711c2232c0a882eb07693c3e1068efd063a3c5479183391e1d3c8e2cf85a51d9e11d46484f21909218dc78fc3c9028a0eba78ec8c71616324477184750b493c6e2f28efd10aa215c345868908263c6646388cb16163244771846b1e2a229a73dc5e5063a084c3b58edd1cf53c5e2f28ea91dfa25ec4de89f9063a215c6d58413118e232c58588e319223b8c2358f15114e081c19f80db1456075408386dd0b8a15a42ff8a889e2b161406a859e88d7160c235859c9e270c7419e80d513ba2864741c3511bd63a0c07b4f1193d226b4787c3af17b60eb2786c8e311ca231c7718f0b98061b4a784c82315213c1e3c1880c9e0b1c2455b4f0385521ea2780c3cb1dff072c2214efd863a0f5477dc0dd06793be600d801700893bde28d87a29d87084c38387d11d853a663e68e989deb084c6b74bdb85d62f6a779c5571ad53bc63e18c009ddf2a84776c4ab0ef23bae3ec874e9dd311942d04ee790462b82772c82315813b8e32a865116553b861c38ea9863a3aa276fc82315913b7619f8597902e165c3924edb88022a6276cc82115bd3b5e103820f19693b5640f8ac69da718fc768c5811d913b3e2c18585164d3b363288eac9d97208c5274ec98bce31aa763c58f114d3b1620088589d871c945858ec18a4a2caa75fc7c100ca252275eca1113aa2cb275dc76f15453ae60258eb783a6049275ac1070b893ace38a8eb18b1a2072757c22f04562c32320c6411d5b15a43694eab820e0d8a754c3d31d4f083c19d4e738b3e036c7394ea58ac61b4a14bc29707593a8e2e785d115413a8620883509d3f157425a4e9d8ac63a6e3e1880a9d332c2c3d98b2a9d2f10542098b2c9d2b1c2440e4e9381ca0d8a748c14d16413a3e05380a30db53a163118e850c413a36383870914fe1fac5404e8b959a2acc33d8ac0940f281c00d8017003224f248ac477001e245a22bc4570a76167c2ce80d50982147448a4e89863a2072738ce71029d3a162d885b51d0a068c40e814f063e229c46f4171833a02ec0b8814e9d0f11b424e4e858e0e1c342a0491588ee245448c8b270e261272741c8d511953a0640f8a569cff075445788e88a8300fc2a0849d001e248273ec81f157539ee18e881d067e35bc385870d01ba03541e98b27192239e63288e7788ea167273ac67b14ed39ce2c0863f0da61b5c60188c111d207540b886229ce323745854e6f8b0216d2736c6d7180a19445964e6b87060e1c5224e69870e0dcc5204e678796272a732ce651cce2afc3478ab09ccf19fc3428aae9ccb2b5c55e867b1595398e5698643158d398635e86bf0035397e2a8855b09d939761fd83d10881396e4a787b112b9396653587b114cd395e0dd816a9cab0e44025826e9ca72b843b58a589ca30bfc1818202849b09343ac4e4f94da2a0c71c8af29c9b1ec45754e4b85661ea2724c5570f4d391e3bc874e9c8b011c02185c69c87156c25e4cc58e1e331271dcda91c753906200841114b936a642c8e391b5138fe0dd81689c7b2bbc3d88ae09c7729cc61a8a5a9c73104442c4e3794fe29a41918411075932e65708a5915d232e45384e35812e1b12719c09501221b12718c1bf022138be7178e310bde17d45194e31954217cc5164e2f95a628ec2f88aa89c5b06fc089405981520162715ce2b14820ddc5124e2b87160dd45134dcd959a190c56049e7946203bc53149e382160d8a4efc2d10f51276e03a816893af011c02287588b5b20743a085ad06a5271e0ff89c693a7084c5b649cf94ce0e6451a49cb863a0dfc68a49c785a6087a4e1c32307f60dd459e49bf8ba233ba4ddc877199926de3ae8b9c8047261401149b392fa26ea4d7c975136d26864d089b29357) (ReplayFast.packedGroup 6 0x2c2c49d869b0b022cac800c46f1fff191c2ce4ffd8bf63ad27e7c8ff01763f3a7fdce6715813fe606d8cf69fef036c2d04ff58bee2c5a7f9c65317913fc62eb84931fdf1cf440b85b087b719641ed883e9fdb36947568c909fd70e2c0e984469fd317fc75a4fe78e2608ac39f4fe588be14ac2404e7b800a3e2c73d4fe38e2a1efa73dc00515ea207c73d4fe1892613127efc8b7117d39ee0028a59144227944d18ad715e60e1c7ef8e7b15c13f7e002882315e93f762c0859c9fb7122c7e64fd983a205fc36b4fd7816603da740c2e304d900160028e81149a2a3c7338f789fab0f5c7e9c31d1fa13e660fc8f989d033dac7404fd1870a31827e6c5890b613b6609f81410316078a740c0051db23a027e4c58710393b66002881f1db13f162bf85b09f673d4448d849a9f2f3bf40034f8d8bfa2c5a7c1c38519263e32792c5550a253c367868632800b00147928f5f9ed62b4a798c2d50f513c960028f25139a262c5048a4d1f6618547c1841508263db2792cf6b00093c6e575870915b93c4e02584c89e231f2c74c4f0d837618e20eac1d51d9723044744ec18db6147c36b4e7384a21d626f1c24b06c12f6e2a484c4971708c45f44b4b863a378a002c00516950d5e3b98c1081071c3438585271641001e18e833d075e0eb406a81a717b50016002800710b210542098401010627b44d88a4b14aa160431f85e51ce5020e7cb8ed31d962b1c32a86510105001e33f89c9140a292c5638f251d8210045464005800e001442c8401148a0d5c42c84010caa19440418a968e331f0c78b408381b6179c1c288590826105442a831d1dc22e2c19f8e8f0426081c7af88c301062f943e58ed70e31378e1ea8de286af21642008655152e21642008413082a0e1c2f28ee117163a3c78640058c7a0c7433c80050c6e05144d8896f13da1a243458fc510ae0ed41d782c305d63b8c585400586ae0012365c52716550d5e1c286cb0d9e036c1ab80a1024d0d5e30a8f251f9a3c944ee899b070a1a247e08ea91dc500163678615000a0d5c0528a1913e20e1c208844713f10d5e34286890d163c4c344831d070e3b845c58ee306ae10444da8fc0800b1b2c36686850cf218f47888005014227a450081070b8a172c2ff848913fa1dbc2654f11863a18dc0a28e4f19e22a5a727c401152d001632886550d121a2c30a831d070e3b845c58ee31922236c7278ec1000a05441d783cb1e61393e20089bd1f81001e1d280071e3638e47278a4113e23b2c7884f1b863a1a2c34486851e3627b44b789b114aa29042f28e6908222c6478a8e8317d237ac06d8ec916160cfc0f58f509e373f2478d4fcf853e0ed27e4c6150bce1b447928a6d08223f32792c6890d163d7c2098f249e373c6c05380a31432179436e4f1b8d0a1a2434586151e363c4e536841106de2c647898f4787962a5a78dc31d1c820d5e760803b007a0d5c4da4ec1870e2e2c7a38f1a800f001c760885908022914765c8590802104c20a8ecb152d3c3e103833e9d97179c3688f0b1ebd3b0630a831d0d161a247e48a5713da25bc4d88a550712179406d85a51dfa0cf419f83d31d82215c7878eca9d831a247608fc099270c741ea8c929f9318542f386d11f923c947e6cf43152d3f2e78b83ac9e4b036c1c286890d160c747af80811e4a0cfa7e4c40108261a243458a971ebf036c2f38385063a3b845c5833f040e3d7c01d80390245001e0038a551f923f1442c4fc98bca26c44b789ed063a1a2c3448fc510ae291473583cb1e2a327477e83ad03da0b041758f5c9f8f22cc02684ca9f8b10045224007800e3e5e42c84011f923a3c42c84011e222a5a78bc2910f513c4642c8401082610541c38ee11f8e2e2c786c9bd1e19001e33c82651e2e215c00386d1814e028c36e42658b9a17947e28af6800f1f0c3428679063a001c1ea8fc7075a0ebc5788a3b15720a440a281070c6e18ec2e5866708c215543d48512800f1a243458615063a001c51d896b135a3c5478d83cb1e21001e34286890d160c747e583cb06fe110422183ad075e0c2c18686d10c2a3c540a888e111fa23046b7803f000e00e401e89c504ca0a7c2658cc51f2d3f2e30a8a971e630e1c5c589bd1e370e1c78d8f309f93179454b4fc7870e3bf278bc4010d0a3c5c5454fc58b8a041c51d4f179f8a0dac42984010d121a2c33c8f17152d3f1620083f91d5628aa7e1c3d9058a0eb27e0c41508262c2a7dfc7bd16553a861918ea09f7b14a42be4fbb87a2074c2214fb988de13327dbcf2b08e61eec1048cb50b393ed61d7861b10b13ece55f8fb18c9231fa7d7c82113a13eb60d180bb02a13eae0d4819f02493ea60d6868316153e9e38387610e493e9646e81509f4700644a24fa1803226a25eacbd512e53ab632b8eac9f3f16e42d880bf01e93e76059858b0b6939fe5958e7f16153e6e3e28ae49cff1a247858c030cae39fc36d4f998f3a0a7a013c029004e04740914f9793823cf44ea4f95820e04fa7c9cd6f1d523e461038b209f1f162c05d85b49f1b3aa45954f8b9ed62b5a7c4c19f0dad3e1e4108ae09f0b236c6484f83863a0f5c1d688570f320a443e187a915a13e063d0829e9eff03741a04f7d8c023ad27bdc6090efa20da7bcc82115993dde3c5883697b31a5c5ec4f758a9216c27b9c69717c93dc64108a4e9edf20845484f6d870e)) (q (ReplayFast.packedGroup 6 0xf041df816b0d4a21c443582ff0dee0adc70e809ca227349c4b685a721920e7c00a8013002226a489385d312ea0c6c4be836d22260cec19f83dd07be035404190b108e62602041c96712be009466f80830e49449e00a801300221da4892d0b112b1444e4ba831b0afe1c7c40e50b1806a00bc3c790b0a19300c40178011027e050c0d881129a4f25d418d897d06da005400980111a4e44544d05085a09a2cd2693c97d12ea0db400a80130022444c4d48d27131a449c06d85ed210a0fe42038437134a048444680ef17ba008a842c823132225d418d80db12fa0db400a80130022444c4d48d27131a432431e9125067e084c4b8820d0bda449c1ef83dd022a0e844b3895f005e00940198351069e039407780e7044e008c14582850eb60c242238119225624f42c08647210a1682895c6a117f6172c2fb84891eca2602894c85917be2342893c31b18c144964be806f00da0054009801110e621f444189a5134221241f89123a15e361c04e84251be9432600a80130022444c4d49123219224f2891cd27131a0044009801512fa25d41b6831b222626a488a89a10cc617b406d81150b3e15fc01186a10c6e414c89189590bee2fea891d11121e944861fb83c0a23f2234434511d8aa60272693c0150026004488989a912ea04541d0831b12fa0db401780330be6221c0e98d27069e111c1138309050a251412f911981b6049a693c97d12ea100c4b3895f080a00540098011222626a46938895110e17cc0e986dd0a7a230449d840722323b242c0869e9a4f0044009801512ea25f41fd8941080e2694202840307f20c6c1b6896712be0094038863d2232318431f86510caa008c1e483dd127a2cac35a83bf161618cc43885371a4d446e72b8bf3013944664ba80ef0bb625f40e9836d1a21445e1ee9058a22b0f84630511392fa00440098015103e26841f0897506360db463051118bd635425b5c0db16d5443e7a88b0aa21b083c595510b8ee21cba884c3c90c7a20fa883c7cb118d441645980db009d440e20c835103562162880c0b5029d43fe0b28636a1fb413c58550fb877e0bec15b447188e2147c26250f9806a00bc2bd85f709dd43de01a80330f0e1cba485c14507810fae1f588af12151c862c08720a1eb208c4c850f3903e2682878c015002600442fc86070c0626144ab898121df11cc83850ed9696001a875c8811ed543a6158809ca1cf1a1c7c450e581e616d2870c16521c218ea871c6bb0c6543863d283c6a1bf014409150dd81b6415286dc82313413c061ff8f00a143039408390a0a1b310546f350d78b02167a86ac5d319b1434e4468866a1a3147428f8cde8acb25b44c6896712be00c40178025038a075c09d88e311ca18144638b2b0aca2602867d0cd088605ec0bb8cd8a19b06040be8cd8a19717fc2e250c98b02343a863c20d1ea143163d4895ca1871fdc04e50c187f625e285fc21507ba0cea85ec2cd165942ee20b8deb10ad42e615887a8823707140728031005e173408d813b12d942de203834ea16b1ec44cc4721903a1c842d050b38b360cfa38ec81d0e3a16720e7c56b039e1b72858c57b09dd42be3578b54a15b1fa43f390ab8d62027283fd07d20fe078a854cf950045429e07290a5838a04e2851c1c5088542866768984a13f1fa43f3809ca13b1d3c3aa87e504a5426e385870d164d426600a801300221ddc3c6909792aa31944a24f95806200bc7ca508d8f0642344c850958afe175467350938b9e31b2848c2f11659423e3a080ed1d5d423600a801300221e3468a8944a1173c5410a820d21130374843c475210b11b45905083820604e2840c1b90855079e0f381e10dd241fe0d9886aa0fb06d40f1507b84621c441a980f1114d41e63b38740a0ef124c6cf50758f1613ba839c49709322c32838c57f0baa3fda837c57b09d941b622e84bca0d715ec382506981de28fa833c3c105aa0f1a173c2e703e60a72832c8190675418e0da81e0a0c310841df505f9416006400b89aaa0bb18dc31d81950a5a01e258fc20d163d416e386831f1039416601f8b2b20a1415e0758b0ea0ab0f5c19e5053836e043a828c547035a2c2a827c35105da0d4a826c589091616da825c249072e0a2a824c0cf06420cf2823c78900a613aa822c0190036010a81ec69317c93ec62008a971edb40f42008413082a3ec44bd89bd13f23db277ac3871de9410e3ec8750a083162459a503f8bea177c55c503d8802229440f8a98a077084c2398fa6a073029c05084cd13f940de34988549e131a3c55948a588022a5c1c38401114a3bd47848a98914b10044528a98a067117423f48a58822104c20083d31e120e1c18e871b04261dac5c4833f202603542cb88a5103a23c4481870d0e0e40ca81ac5810c4540ce11e831104d140c644c8bc2a05f0eb4160c1ed05820a7a816c1f1042d40ae06d8122a0530354453502790422832812c3ad0f32215a811c63d18fd40862e98fc4a03f0e04630501d89a611742405007a00e2c2a80dc0db1e652346468869aa03311842aa84b4a02f03547ad50158d5a1aa477c5013807200f44e8821304d5404605580af0e8e1c02807cf2f04262832806c6630e01402e0ce81d8a01311bc26250079eb6207236fd007015602bc36f8704a00f02ac0578702a00b00fc01d85b69eff0c741ea8f7e96532ca464850039182) (ReplayFast.packedGroup 6 0x349c4b68083117204140368031005e41f284fc97d12ea0db400a80130022110c5b883c9222541f609d907d0b8922e64be897511722694203808300da078c693896d06360db4018802f06a2039409d890d92fa25d42038083131a21fc2d38d2706da37a442b8bdf213e243263ec65318f944763bd8750a13f25f44ba836d063637ac2038083131a349c4b3895f004a3a0c58580d51dc60f7419e4fdf87ba3b8a486c5a70636259c4af85cd1e2a37a442b8bdf1d0522e64be8083131a004400a801311721ad449e863f121a363c4d04ecb8782222644483f6997f0c6c1b68cbe9a530ac41e3490d92fa020c4c6890d11721af404e806d03c6222c84f8d8710d225e41fc83cb11d52436443911a917334a488e808300da078c89d83c92256446c4be83df07ba349c4b68083131a25d418d836d12ce00c40178025104e179445c8351069e0394765813b027217fc1cf898104b6172c2448823132211cc26284c90ad23f7c02648b9904e169c041898d1a4e25b44ba831b12fa0db44b38031005e00942f28351069e111c07281cb027604e42ff839f1302096c26380090b0a035478a85a1067e194423988bf11da085a263c96712be009407b88d311ae3b8c59588b9121a15a4766846f08d6013459a84c7046a151c24f513ba23a020c03681e311d60fe489cc88b10d53d862a3873c91d7169c041898d1a4e25d418d897d06da259c012835106760cf4221844102360b1c05981cb1dc6234c07b411b810626344be897506da110c0e584410b4e349c4b6831b12be00c4017802501ca046c09d81390c0217fc1cf898104b63c5407b88d306760d3c47582c703d63d8410b511d810626344be8015002600444d090a38ca6363a4b4c31b06da0d42041cd2712da005400980110106008c88e89a50d56428c4b48d2990e6427c433496980de01b44b483f7223a269400880150026020c01186ab1a4e25b4851912b1a51430e3fa90c2a25725f44ba806f002a004c00883f907f625041df912b10e1428e2fd8031005e0774082813a9a5325d418d897d06da0044009801512d22684693896d0106008c69483e10bf600c401790a2a23b25f40088013002a25a44d083e11a4e25b404180230bf625d418d836d006200bc203887906a20394851496992d226944be911d12d2269489c867912fa30d44ba513992fa25d44b489a5080e0c6c1b68d291a4e25b400880150026020c01185fb0b8944de3c3880aa26b0ac43d751338aba170a88ec87d2237207c4ce50c9860a10ca4b4cd2712da004400a80130106008c2fd86ab111a219c435911b060a43244b48129020a447438149698bf625a4018802f027617240ee8b60a19325d4693896d002200540098083004617ec18d897d06da00c40178d29027d020e041881f2191446e4be897500da0054009801107f20fec435886912821abc35886a5223544c61588423078d432600a8013002226844be83e10106005400980111a4e25b42d3860721920e6c4a2897506360db44108d15132144be89390a3a14604ea891c8792183192464148e78806123e116834e84670f8443c8440810725d42d386c91a4e25b418d897d06da0054009801113524304302898104662694897851f1df6123c2018dd92246075c47288e7116e020a891c01500260044223843f10e6220c1e589a12246250277dc31b06da10140798350891f25f44ba836d0636005400980111352174c2d38d2712da43043028233134a44bc28f89810afe259c4af8efb116a2c2c24785b10b6e14f407884c5099611cc2378467009a264487a833b07c2436a87ac96712be00947c8c20f1f213bee4be897506da0c6c00a8013002226a42e985a71a4e25b4860860504662694897851f130215fc4b3895f004a020c45988b7118e123c2d885b70a7a03c4262846f08ce22fc59a83dd04160cea28fc3df1df5020e2e9857f12ce005400980250022147c1f083dd13422cac23785a101aa0ce404190f4a25f260400a875b0ec626543f0874f096a44363578fb99126219a28fc5d3067a0cec06a896712be009428f8b35040e082c0268fb88a3f259c01284670916337c26284c90a3e4434026508592be00941a681eb21093b2e1848227005e00cc3ad8261051225c2119cd2712da43043028981002a004c00889a90ba615fc4ba86c9063625f41b6896712be21f42038351219e03cc2388233088611040eb8dd91d9508ce4ba857f0ba625f41b6887d08e200440098015080e433c18d835101e644bc4d080f112ce257c01283dd04662c2c595846f0b420ce441189910ed23d6c5b444718d2e123c2d8423392fa0f740088013002a25d41b685d310fa101c867831b06a203cc89789a101e20d3c693896712be00946ec8deb0466111c42d81d70b5e238c4728823164e2cac4c8846b0ed211c2897c97d12ea101c43e831b06da259c4af802507c22d8c641833b17be37ac32d90bc9f732cac8688fb8a25b071409d4b7186da0fec5b8512b85fe02743f882b6a24f25d42d3831b12fa0db400a80130022039408981b706a206f41fd911387822502860c015002600444d489750b4e349c4b6831b12fa0db4037806d006200bc8898991104626841fb83e11106449c09d80e5022606dc1a881bd07824302893cd2712da25f44ba836d00de01b400a8013002207140ee844307f20fec2038941134a)))) (q (q (q (ReplayFast.packedGroup 6 0x2644041897d070225b440f81031342027464187b10c92257449e90e98a1a1f743d3504b8efe412a862d0c521d144fe2bf881ca27b194c41f50a5820e17ec2e34445810600c401783f906be4294222513b8afe16da893c38312f9445e31990f78abe1e9a862c7f10d7221c2861c19f0342216284fc35f0b95159600a8013002220844d488231342020c4b38035004a00cc8618955222e427c4c2857f0ba6449c4be83e10e5e43dc3ad8785128a26042498c730b6e06ac072913b218a0da41b283f90746110422190cf022a0c34185856503ae1314472846f1655431600a801100262554113825506061d0417d870f218944ee84f8985002a004c00888211352174c8618955224e15fc019803512fa1cbc3c2898118e619e441189a1010631f47b589a5128244b6210912b90e21fec4355127802a004c00888211352208c89389a0a13f445c84f5127910626ca88bc0150026004441089a9070626ca84fc0150026004484f89b2a1eb036c08d509fa13e00540088013104226a441189a1010600d401983e10e5e43dc3c28945130231a4293865d0ca619244c6893d2226255c06d8fd120920d0c40d90f508ce1682889c1070bf62fea885c42110e1427e00a80130022208484f89a8a18700d4019910aa157109c214809ca14f0c0412a509f8bd217944ac898d0f0a43e2842c321103941fe12a8368a0fb020c7efc36106d23ea608383a285c30bb41704ecb83ea07ac19d42e185c211026e2c3270b0a20726ccc1d3112a349e36e853d0ad532b6249856a991b18c43d34975838a3232486c46d0b39239e31e86fa91131abc855434d8c9220fa08dc5810c92167a041c11b130a020c4c6834d134a25f461d8974898f0c6c1b68c2c869b020c00880150026131c4a0834d11ce349c4b68031005e222409d8833027122261a6801102362614037806d022638b40de9127111221aa473c06f00da078c0d981af1d9641fa1a6c011002a004c263897d010626344d4888712ea046c4c285d906da239c4868cad0636259c4af80250afe147c1a6835319d616dc8898fa91fbe427c06a8cdf210a11bc88b833a869b046c4c2857f0022005400984c7128225f4041898d1352221c4ba85d906da239c48683f9195a3bec693896d0636259c4af806d006200bc01280e501e20d3409d8dc5038a078c0d78d990dae0f0458583c920fa3b8a486c9750106349c4b6831b12fa0db40368031005e0d44072890d027532b64ba8d2712da0c6c4be836d006200bc2018dd9209e111c072912c91cf25d408d89850106263400a8013002226a44be888706da349c4b6831b195a096c1cf90a711ce25f44ba836d0636046c4c28083131a17644438ea70a3e3bec00880150026131c4a0896712be00945858f191dc62cac004822921a20d3c1a98dc50da5429e2bf85d9006200bc3418d99214e33b2753c3dd1d4d32b608d80830c1625d44c2898d002a004c00889a90bb225f4443836d063625c465684031bb20d3c2208237218532b64b8897d12ea0db418d811b130a020c4c68015002600444d485d9110e147c3058efb22560d441a780f1225e32b40f582350676430e4ca83e11342430c33c8d48a18715fc2d88489218532b62bf85d912ce257c0128f190d0616c48398495195a08ea897c3dd06760b1e1638440a257046c041860b097e25f44ba836d063626144c68015002600444d485d9110e15fc77d84c71282259c4af8025222603c41a68dc50b621224861895520e615fc389881ca187263401a802f002a004c008878109d2158c36986530c7e268449e8d490d761ae4861809d2237091c3ab4dc587f21764443896712be01bc00a8013002219e433d85af1f5224f484f8cdf1b8a265443890c30fee1fac0b282b7078d37164af80251b8a1c4c2288b349b8b37143a2511392fa25d41b6831b02362614041898d0bb2221c28f857f1df6259c4af802506a633ac2db867b1f521a0c46e88cb02a62dec061909f19be1134587849ca13f259c01286cf1dc60f7483ecca906753f7e2ec8967004a0cf47ef8cd881870354061490d838a078c0d981af213d23ae1ef81d10885131e4be8083131a0054009801111d6131c88d806f00da0e941f8897d079625d41fd811b130a020c4c68d2712da0db4018802f110e44ba263c97d0106263400a80130022131c40f88eb934222e64428f6a898f25f44ba836d079635bc08d898507f62fa40f582271df60c6c28f8083131a173c2bf896712be00bc00a8013004a004401989a90c16221c2208309058e376412e8f1912e21a0c14485b10f0212644aa411b81062634693896d12fa25d400a8013002241f430089a9110e046c4bc83fb07962dc40e288ea823725d400a8013002225f4041898d1172025c037806d098e06e40dd81af02ca24f431f811b080e26944358871121a210c1fb490d80de004c1df87db056d046e00a80130022349c4b6907d0c0226a404188b9020a17344ba897d06da26344438f15006200bc09c839f04b60c6c28f85ff130206642d3835102360d3a263c8b920fa444c212890d1349046e08d83dd098d444e45c897d12ea01bc03683c107920fdc8898407134a1afc89c51139a4e25b404188b912fa25d41b6831b002a004c008907d0c0226a44c68887067a035419d81990b4e259c012909f06a211040e280f7058e046c77188d2a0fb) (ReplayFast.packedGroup 6 0x89c1e481c503ba460c1348343131a0c2c06e86851cd901b60088015002615944c88083006618344b68395128a084c4be8399135232744a08721132a01b40388e57078205ac04c85111a25395e0088015002624f404180330c1a25b41cc89a900de26948a0856513220e544a2876b042625f41e483430676206439290a10d1e008c83e80dd1cae45f2850c565132200540098011010600cc306896d073226a403789a5072a25148a082130676206c1a180b7127a25f464e896712be01c442c8855081610243e187a709e2144431086290a6e05fc7384e0b802a01bc4d280710cf2382c42a87c30f4e155c2884e0b8cf200540098011010600cc306896d073226a42b28991072a2514109897d22821dac64e89410e42265470583c906860cec40c8725214203748be83691caf089c8c14e0b877e0f0415881bb0c62382c04e406f8022005400985651322020c019860d12da0e544a2821312fa0e644d48c9d12821c844ca806f00da10843f08bbf10e2222c4d083f720c2305c72b81bb216a020c21090c4a2f71fac43451598ca61b7286fc1b702213d163bd8c188c1b005400980111366036c2b289912282463c3064cf78eda33da306c0db0aca26448a0860d04263c8e2b2899112ce009419f834310360f7c8bd85a08c1b1c844ca914112e2036c2b2899112ce00d4017801500260094008860d067e147c106915908ea11cc2368b2b12b2437c45a878100460144255812709d6074c2fb898c8e4300cc8a085651322020c00a8013002225f47a2825b072a255c06d918f0c1a0cfc00880150026020c0198f4512fa0e544ab85651322450412d80db231e183428f911512ce257c012820d1e4645642b2899112ce009423a8473165622bc45a893100a2049c0e987210cbd183606d85651322259c012881b0b4211d4239846d0c1a22cc6488051039a049a86fc96712be00946488b2b164e22d407490dea31f0f7410a8342a31b124c6a1c5871a85462e35b85c4a31312dc2e5518781ca0da28c2c0ed0d2233aa7dcc6a51f71460e186821104d13c4e3b0849308e63c4a5e6c5651322084c00a80130022207c5e689a0a2af15ec83a4f458aca264400a801300222514109876112fa45047d38b29230214942368f450c1a455a8c0c5651322084c7d38343067e0b3c1ef917ca2ff0f94327883ea2fb15944c88967004a45ee292846d0c1a32428bcc2fb078d45de0868368a2eb036c1a140d787d2035c1a151738af620428b5d16b04a945c63298cf4a2df05a431b516d81b644428b5c3031b61459e324859ca2c7161c8b34cf7842633dc40c8b68a28f1f1442b51058ac64266184880e987b11a438587248c1b257c012832108d70c7c59344458ac613a2019c60d12f225f40098011002a0f2c18e856513224504041844512b230f4019836306c2399c19e897101b60914882896c806725e44be8013002200541e5846b213226a42b28991228200bc01983f91dea25c414790f986121102855d0ab010530f623580150026004484c89a9006a00bc2b884e90912129c254898512aa15fc61e460d88d600d40178015002600443068023088a256487c898d228e450c2b884a709d1451e4be91410106458c1b151438106107c20e809c888b11ac00a8013002242644d4897d228215944c88083005e00cc3b48473165225c41458249051e2554184870716d2083410a915901b60ce44b68445228518360098011002a00cc2359099135215944c8897d2282020c017857f0c1a26043b48b2912e20a2c1248955092630f2306c0150026004484c89a90afe11ac041860d091216dc61e80e5132a0d8c1b282510952107c04e460d802a004c00889a90b4e020c01a8031005e13a4275857b0ae218348a3898d0272039408190a11e76027433c89a50fd210744384c3d8aca264404185b71b26039461e516990120a3a8b3c68f0b6945962b9880aa2c7020c00a8013002203940838d4d12ad45860e98120a2bb300c2b6510582060272235d141002a004c008875b0aca26444be895f004a44144b8878f0ef626044aa84730e0e2da4166820d22b2035406d80dd22ba1484293846b099a2c9c8afc8b3009945764b3895f004a2cac64888b522b72c9c026848d099145664b3895f004a16842d2881b1d9e149c28f8c90a20b1d6c2b2899112ce257c00a8013004a00441098b2912b21de44aa8fa708ea11b48ab8321063e2c9c4538f4506860f741ef88be9e8b15944c8846d08ea084c4b3895f004a036c8828f45059209ba8abc5651322084c4b3895f004a0cfc75380db1e892ca62b289910426259c4af802508e62da4795881710321c3438585270b42147c7538b28a2a718142735099a2a6263444d9153131a00540098011213225643018f76a133454c4c68565132243c42b2899108e6426441b488981061084434836110d60c0c44451558ca636528a7c653229d454e0098011002a43cc4be91518ca6320a8a7d11510363b22605c0e5181545362108868a297102c59651498b0e19ec2da5147810601b409581e303660d8a8a2c0830c023e528a1c08306c6039408389850afe34da8a0c36b224e2674041806d006200bc019914112fa0dfc1c0897112da1e34145835f027204fc0d9860703c545060098011002a45044a2837f136545060419127133a0dac1b08363048a004c00880150aca)) (q (ReplayFast.packedGroup 6 0x252c2bf806b13fe42b404f808d0116259404788550d1e1a1469785b7140e282c31e86630b3a287c237883f16c60b3c8669059081227ea4a5c94b191a34aa862c143028203140894d2b8f8615fc5098dc90b6d252e6468a130ee232344a58d2f19d901ae6468a130ef234ac05780a900d613b4277845d090934be05780ab0cf21a1437e8a0a9a57323450980af01521dcc27684ef091211942bf80af015616c433c868514161bf431e859c991b42b42d380af0152449469585d3191a34bc4ff857f0b6212243c284ec9a5f269c05780ad013e25942498c730b723fbc40b858b0b121f0c3e788590e8206a47578d2f101d32362e990ad141e439c646863d0526282c8628a1e9a57169c69591258e6202bc054808f0eb61d8c85a89fe9a571a14505808b011a023c3478a07015619e405786fd0afe174c3318a1f0c7a1a5c34c90ad134e027c4b2859d08ca34ac2cf883f02fa14941678b2b16161f443a182ed16c5439e5078c8d14161a145078c8d141617642d3884b011e022c8734c8d991a1b7a873c6c521cd43c62b586daa1cf0234045808f0afe16c4695846507ea167431f8633140d431634289a7013e25946d289bb1ee630543de87bb0fa2439c5964c8da15a323285ac4ed20da13ba646c5a7191a226450f4c8d93f6212c05780ab011601a4033808f1072320c3d883f70c7a285c37e86790d8e215442c87c3191a3422858c08911ea08e2856c87310f61b7c50550ab87a2296a854ca5b150e356454050a786ca429c1b150a188461fcc438508f9fde16c42dc87cf102e16242c5908ea117119c2cd8343067a0b340f78321164141f62ef8c729d8f1adc0b186369c0b163476347578af61de425585f71c0a422c83e83f50eae42347ca86ad0dfa06c42e4508d8fc61aa42b047578fca1d5c17a880ea0fb422c4f98779095617dc2bd8e0520fa2ef2845c9f30ef212ac2fb857b20fa13b41ab8c490eaa1f947ca86ad0b92041408480550486010283ec0210e9e170c3aa87e513494176194881c9b7319fc2f28d470b3a11d4239903510b23c2c36981a505e236e2738c6290c4206940ba8e70a08b1dec80ac2470ea1233e1eb83e70836233c6484fcd9d5a1b4c36b856702f22cb27cac9f30032005c00d89ae9ea7215c5ef90c305ca2c2a79bcf35153221f457a4f3590ea220c54d4f2395322a146c58a6e9df31d443a784a5049e011a72bcdc5064a229a722c06512921efa719c71f20c9382e2e78b289bc327ac00c801b002e255a5e6c31b18412cce18d836d069d2ca60e886550dad2c7e2268fcc93af0f242244011802241724d2c0112029267600890449333004479a499580223be24c8c0111e6d024e0088092931b0044719409180220242021c011008502560088094808b0044022498580223912023c011008d260600889d68cd70044335497d80222cca03cc01100f125e62bf8971863620724b6c0db03a600548c781271ea622d40284967a11633624afc68f10a9222629585108e43061c0b446ed85a60ad2306c373191d020e23a846d163d00ce383803300e2020a2b2c57b0ef213a204ec5b70a8e16d2041ceaf161609a41648b2a80e308bc794873e806708441048b20805f15fc2d08213002a11b419f83430642433445382cf117d0096008804500860c6c18e89af1ada250200ac20d063e0cfa009c87d13650046012802f002a004c0088033135221cc038898d12fa21f44d290af215644e4856886880e3009400a80130022221c4d94033903e00be0128015002600444d0897d110622144ce898d005e180c019402f805e00ce4c08015002600440418025134225f4441899d00660e5c4a2839912ae0dac2b28991006b036c67b402f804a00440098015134225f4442898d1106267401a802f22ad00ce0128011002600544d0897d110a2634441899d00e20e041bf896d12e2181c01940718026004400a8025134225f4441899d10e622144c68879134a22244bc831d07c215944c8908d21e220da036c10d06c500ce012887301060e5c018c78d106d009601285cd002a004c008803106d6449c4ce806d00e225644c6897d06fe42c44b84031804a17340418035006200bc00a8013002200cc4d485e90bda17942e9895912da26340118107027602744ca84ab0b921bb4273409d8aca264400a8013002200cc4d480250bda25b404185cd0ba6008c7ca8395128a084c4be91810b323e9a019c0250b9a020c00a8013002201c44c6803312e20e5c036912480e3020c00a80130022179c2e7896d00460e648a24033804a173400a8013002200cc44d883700da1e2c4ac406d8b9a020c00a8013002217ac2e890a912d900ce0418015002600441cc895712fa036c5e640258aca26440418015002600448a080330c1a25b41cc8395135225144be82130ed600944cc87090f6a15944c887251e46165c06e917d103900960088015002615944c88083006618344b68395128a084c4be8399135232744a08721132a00941ac91430fda37843ac40258022005400985651322020c019860d12da0e544a2821312fa0e644d48c9d12821c844ca8e0b00da38340378025013901be3f790b8804b1c844ca80830c1a25b400a801100264504019897d073226a42b28991072a25143b58b2912b23cf44c2806f134a084c64e894112ce257c0128199020605941b483c10386) (ReplayFast.packedGroup 6 0x1ac4f78a131a1a3062034c75b0e3601a45828a1b19ba284c3b089ef072e33248cf822299bb2c1450d8cdd1a3627bc3b689fe960b1d6c3b5875d0ed227bc5098b0513fd1d1e3388a0b10fe33343388a0b10fe1d1c42a4d4b8ce2282c07281071a9a27aa3a3c6711416019c77c840113ee3c4c50d83f914061d1c046808b011e19e433f8a070c6e18cc0b3914f01ca041c4f585f31a954696383873ea29f172c1b4848908c2089c3a18925085e284a848c22504053cee1c0914e9e2719c4505881f1917428c50f4b5b8b9e3cea033c0671e2520d6383876116b5019e3e1871b106a0a4c4f9808d011619c4505887f011e45f45038c8b0e1230d450b86790c6618dc28780670f51322e8488a130f8602bc0568c8b101d468e2038b32a12327cc84889ef2343101c637c231166520d64f984070ce2282c43f884b015e02b4046808b011e34ec4078811113a20d463787770f1645f461d8c35140e280c33c8633215a170a8cfc0ad01520a3c0fe828ca12327cc3388a0b18763c4c3e187472122284c3e28a17011602340478671141627cc8be8a0710fe1e9c3d4850f00ce18dc8cdc6791869019e0458067232200741598168a3230234034892502ce0ad28bec87f0cfe30d2856c461096d424605780ad187d3c4e4f984071df319c4505887f10ad359640f8a1e9a1305ec2214cf987c20c6c19e4c6d90b206a42da46df87f22d8a338c9fb0ce2287c67c8a2318da21e468485cd0bf6181450189ff0afe34bc6ad86de9a5f0f94646c65d107d1b7e6368d090bf6280c2e6857f19f2288c3388a1f10f234bc50d8bd90dbe045436489a7013e259477c8d65115e2cac46388e9232a46440eb8b6314260b94223838d06f227bc64689f29acb21e44d3809f17b2231c3de87b90812283c50b8b631aca1f445094ef998da342430289ff0bf6280c2e68cf9144634bc50d86df0ce2287c43c81150d92027c4b288b311c624ac64881d71df20e341bc89ef009a27cc7898a13191b1dec6464f138ec6124c8ae84ca9df30f8c16484489ab7196c237859c9a1333e45118d2f143619c450f887918da02bc05580a900d2019c0358a030e8e1bf433c8c3510b227cc083813b07ee373c6844d2f99f2288c6368671143e02bc0558c6f0c0e1bf433c8d5a8dbf33e4511840b0ce2287c43c86df143634bc42c46df98da181c44d86de9ab721e46e483991ab5372605580a900ce050c0a080c501c134be67c8a2318da0234045808f0d321a545018747140e17ec8be4cf9912633e2691c37906a9131e263875099f719e44334cf9815e02b464b80af015a204463686df0c0a27fc6978493190e1d6c3e18d230e7931b66368671143e33e450d8875144621cc6e486df0b4e183c67d878519c6283a67dcc6d10e6321a67ccc6d10e61b7c05780ad1e26205223bc71d08ed31b677c8dc913d6175405780ab18da33e43804c6d99f6288c4f58dc90baa19c450f90ad18d933ee77c80af015a02ac67d90909e2737244f585d50c061e0c3c6877713fe283c4f78f13142533ee67d8dc8a32f08041e34c7b86ee0c6c63d4ef99df2226c50d4ef993d63be4845c38f13f53be63388a1f2116196c324865d1b9215fc4f585d51df227cc41e80ef013a339c36489fb013e25948cb82c900ca2cac49f919b0d3a071c8cec4050885466e4d3809f080e3d4c2215197934e027c2208403080e1014458893f0d393be66e489eb0baa15fc77c8bd91126288a77cc8931b9219c450f89eb0baa27ec413808b011a023c8458649140e18f42bf85a7134e027c511806b232e1b9c307919b232a46445858b6314260b943e1877908823be41e88b4513ed466e4f58671143e27ec845865b0cba027c4b28b2b07c646661669174a32f03b434c85b49eeb152c7ba5195934e027c204840b1615464e1c79114a323269c04f8f73161610243e88b62a117372467a89ea9b93280c8458a1b11363722848c7011de22042845c9eb232621cc2f68747140619c450f89a7015e02ac04f808d01162594047908b0bee1bf433c86ab0d42288c50386490b02167c06c859d069a40d4310885510b21464848508b93fe27ac8c88671143e27ec2f689a7013e25941f0914518d211bc32e908aa32717b43a38a030ce2287c4d380af0156027c046808b12ca023c36f87011a5e17dc33c86a1144627fc50388750c9216042cf80d90b3a0d3481a862110aa21642379091859e06942a29090a3230e244f54cf387c61102338c8990ce131ee2038b429607143c319489f8eea2c0a338ccf3113e19c4511887d13f5227e44f86de8ce3288c33880af01561c0433c80ad18f545f605780ab22fa1bf2338c6630ce1460660c89eea2fb1a840358a029ab730d44f94d0186f234041c78d5aa2af1da45b451458712450e63080db170d45061648440a24f060419e427b86d209ec1b1512582ce0f12873c92d0ad542b6046808b011e194c3248a0b0d4a281a808c5dd18e53c3e0b3863899c702bc05687b119c537262fc86de992b02bc0568c949a5f280c35590109a5719246874d078ba644ea682c4891dd501ae2e9806a991b02b40548249072a0a32035cd07191a284c3b8806a92970c7c787406b929601ac4ff8a0f01ca11cc6824d07a15a32345098d071a5e21543e18d2f0afe37242d84d079296039431e80ab0152341a682c0ab015215fc68285a09297))) (q (q (ReplayFast.packedGroup 6 0x19ce1c48c608cdf19bc03a86729a97161c7424d1f9032395a467c3e9119d346e2f69144810700ac0414d11807e41ca686c31d20a9340e0158ed6800b212c00242658bce0992680c03d1d5d339618e90dc99c722147dd41d58146075266ec9931d79333e1c0911499970dfc7534cc990fe3d52656c5e31d99150622985409937157c7244c978ede395264ac70f199d323e3f29044991700fc8284c8790f2320a63cc7eb0eb131c61628f9898bf0bec7a64c3f8aaa42b2376c1ff0dd9301e064905297cf019c00c8017003625525edc0670032005c00d89b296df2dbc5114bb78192437a511c067002e006c00c8980943f06fc1b44a0f94de207c5364a0b94aa092457249fb80ce301a4cac019132919c657a8b5b1575019e3388a0b00ce283c4fd88231915286e3298ec8942f0814509c4650e5d280e1918b7893ff0f844f9c36d191d27be47c8b0a93d720fc36b82cf21863f324d3c45f08fd259621083609153007c0b444e781b60dc419e42638d122f92057c4c50d9a31ca047c2630999019e047806714063592033c08f00ce223c511408f80ce288c047888b015d0a4e2ec9148815f287c4fd83e1011e21cc338913d1415023e5f3808f142502b6767881c81530fec665408f811e286a04fcee30b39023e0338a23015e02b464b808f13fe019c5118ce5142e1c2405780ad1152027c2448c790e79027e05780a909da139c3c784651a4227ba047c0671446339450b87090e360a4c04789eb0ce2282c4d380af015a027c4b288a91b922da41098c9b042a08344f7884910220e541e487c318be27ec4f9873f0922221c1708f6703964672509ca1f1407019c6718a2293ef18c41e040eb88861124171830e811f1c6c0478293011e207c50d838901d627fc0338a231116321c424878f079227bc109917481d719c450585e700ce288c047888b103e286c1c4847310920f248a1408f80ce288c50f808f111e338a047c6711416194c2f380eb022a019c511809f12ca023c50d88810f62285c3ed87bd0f761e9c4fd88950cf234bc595892d1b3212fc23990ad0c26337c2e18a028acf1e4427740eb81d627fc0338a23015e02b43f08779101d03ae0338a23015e02b43f080eb187e27ba075c56713ee019c5118c71143627ec1c786711416074c4458a1f0be203ac0259183024e19c450585f1134e027c4b280d90ca63eda4fbc067192a288a2b3c06714461da46388a1a81d7019c511822701d61d6c3f0875081d727dc4f983710ce2282c50989ff0be2089c5db87590ea212243bd89ef045208b402584cb0992159c23480eb024a074c4fd40eb934e027c4b280eb01ce2c325dbc0670fc2288a582c021096927de0338a230fc227dc50d82270eee1d424fbc9fb00ce288c8458a1313fe19c450585f1044e074c44389f706d2039468849f78ce2282c1fc84211e8627da509c0671446089c492c7e1176d18465938655192102ae3e88b6305da4692034c31b1c0d019e4fd806700d21f0c05780ad102220a4407408d8eee1d3a045c111214d01ae83a906d09d9019e3388a0b143617943388a0b10fe286c0458a1300d21f0c68f87d10f9e019c1a289a7013e0234501868500d602ac49286db160a045430884bf0ad624ac5ed88c6960b19c4505808d14061a1443f8a1b0116284c033834500d21f3c3e887c31a3e02ac49286db160a2f6e2058c14960b269c04f88cb116223544978cad1f3d24963ae86711416269c04f896503a2074c0e588cb118e23546488f9f0e76124c4ff878f13de0e348c140ab8ce2282c2bf8e78811b19c4505887f1436022c509808d13d6074c1c780690fa21f3c3e287c31096269c05780ad013e10e4408889d10721d1c3e080ab1286231c3458b288e8f0b2416784488873149c29086dc8157027c4b28ebe811b01a40458a130f8a286c03381070156340404640ab80ce041c3388a0b10fe286c0458a130eba01a43e887cf0e0e027c4b285ff13fe455c77c82cd10a646545948ecd1655023605580a9013e259409d8141019a0e548c789ef04263e9c1a1852507be0f8475f408b943601a43e180670e8e2c1450184391a0202340458d1f0ef634344f7408d8ce21794505408b960a280c50d84390116019c03487c30e8e34046a585c7095627fc6a68ef91a05022e5828a03143610044fb840b00d2214c3388a0b10fe019c3e18747134e027c4b28b29011633244ff84731d9a42f42b38bda8117022c7b189fe811719c4505808d0116023c2398b69102e2064384871d0b42285c31f80cd140e1ea43d382b30a1e24948c8810b019510e65828a030ce2282c43f8a1b00ce01a43e18747134e027c4b285cd199227fc66e89eb020e346c77c83f910a6102c594836306d20dac1ca822713de460c1098e6d087209a277cc4730ce2282c43f89a7013e259477c85a50b42195440b885917be2da434582cd1e393be62398671141621fc03389a7015602a404f8965019a04e41ca89ef042603543928c3d0e1a21645ef88a70d16232a6a6c4730ce2282c43f89a7013e25942d285a10caa205c42c8bdf16d21a2c3678ca91e39346e50d806700d21f0c3a38d1f0ef627bc1c68d0d84263ca266ecb051406332433881150c25332603487c31ec52c1650d806b0ce2169c03487c31a3e1de430547478eb61dac8c0406980ce1d1c3ad806914063c4c50d876b0eba) (ReplayFast.packedGroup 6 0x495e43c84070e6e215a365c3e110f208cc2218c8305923d4c0bd86caa4ab0e641cb80549bfb0fb46fe5253911a2f72928d25114560de45135251871e0df452e50638e0a418c37d51818c7e4602927c42723d93a7e3a88e9f0ea93ed61eb831d1f6a31fa926c7b115650abe1578018a4971d643a88773096949263fb8868a48f1c3c7445245900a1bfa921c77316dd49061f783ed00f148fe3d88ab6a283124c3478a9e98b7215c5ef8c5a85970b3c8a042c785960b1a114c375064a08a485b523d8fba1f7c00b523b8f4e1eb417f87dd1f4548e691c8a4f0eca2b6291cc75d0ed6294291bcadf0ed6295a033cad30c7e2b1a008c0670021269603389a49333019c4cc499180ce264200cc0670031005e03380168037019c00d4e6180ce39826cdc0671b3519ae033866a988f019c623497d80ce25f202ac06700a9015e033805696c3019c5b0407980ce01e291ad23315be207c56e52339046208457852318b061614587522f80ce0efc1e082ab02be01e2916c215059e0cea915c7790fc612a43a9522980ce265400b801b0032011c3a952278fc224943a784a913f5342e1ca8d0aa44b177469b5223872a3aaa910c3812091487e4498bdc9f43019c00d8fa09aef019c35c86bb1aed487659a8b2b063e332a90dc8691cae0da290cca6504622b3a90bc87b0d0a15fc2ec8653137637bc36b8d0f1e16216486182f103a94856033807912fa140c3194fa380ce006c7d14e8580ce0d943aa8e850ea1484e2ac92118c762e6c319920f831244ca906c0c5021d482e21183bf05fe21c26ffc1c11bfd48262eb8c72a40f1eb43d382ff056948160338019002e006c4a0520387f634e61bc8d38a4030bf415a51ff952a21f45754f379e6e2bc28feca7310fa2a0a83cc23120f147ee2aa84610a2147e63328636a3ef008428582b6a3eb019c28380790cca056431b51f38efe1d425bfc78116fd47c60858368a3df086c72851ed8fee21c26dcc63f0b0236e2899c1b7226542362598573211947ae0e091dca3d31dc43a84d578bd21da46ab51e79132202a8f2c15f0789478e15587a8a3c30bdc40751df8d523d52736c78f1cd947760dc8636a3b70f441a651d9919a3242880c6270c42069c88051d785220b728eac3131021474e2bf8cb2a3a3042404851cf837a032a035c06b239b019c1408054a397104c60751c99016471e2a68fbc81fb03f4048482f905e20a437d51c590f221528e1c2d106314706419828ca37f17f461f51bd84860a2a8ddc2510ea146e60e087510e9e46de2ad89faa36b0b6c1df51b38d3221640d485baa36336c41b051af8f8a20d28d6c5d118e546ae42c88550c420bc42a28c5aa35314348d3c50f0969467e23985d10afe20ee41d859c9f331c1c7cc519da0ea13b422e8bbca32b1e2c30184e4a32314b428951818b9e19ec369516194fa084c521514f86da0dfc52051458c7618cc0c48168a28701cc33b5133819205a288ac06710d63a1443350df86ee0fec671499d80ce005c4ce4f3b959e2a4c79d8a36a1bb194c3248abe9c63223c71850bd8b06083459150ad87ea18ec31981890a6619da829c24506c13be606d838122c139fe0f181e50316014c09f4e4983220fda718c81f1df22b54573882115be1c1c50e89e11c9221a4435855f0fd219e473f8ed7157606fc0da86bb037615fc2e78ac90c7e26fc55590531c623b2466c8d951e2a28f406680dd0106182419d836b027938c640f8ed7037606fc18d831d14de2a14718836320e70e5c1e3820104a9414e2bf83c907823af67448a849c93207c56a882115be209c75e8a0f1c922a64829831b0e0e0f2c54284231dae1f9c43386bd227e2aea724c81f104e208456f8ad51d7a283c18d8e4915da41cc43383050fce3b5c0de8a9906da41f455d85c50c02318451e508b8e0e44fa839c707038241cc76b86bd157641f62bf8bcca0e719e418d83f9143a27844cf8d87150a44fc55d86b5159218fc2c082969c93207c56a8ebd184e1f6c0e08e491dae361c61381c10fb610ac836c2fd0f513af61fc881f143a27844cf8429084e108476b8a99150a1f9c1e58ebd063a219c55d86790d72155c2bf8ac90c7e0a5c1d68aed05221eba82ac22723493fe62138ff8a0a7109454c83cb1509414635e90458fe2219a73fc81f10d639fc35f8ed69ff31fcc4344fbb8b9e33ba7dbc6bd1eab129c2e14f1d86362d0a77cc81f15ce224477c8f1d10ce0c147aa87e71dad3d564488f1d10ce1f0c1fc881f1d4e2aec4108adf104e10a40de81b3084a2a645078a851af60db47aa8b4314793d563838f5515563e66249875f0e793d566e38f4d9cce295a78ec81f1d4e2aec2bf882115be1c1c35781c11dae109c2118f139af6207277cc81f112221a443586af0d621fa476bc0670032006c00b89a09c63019c33c881f157615fc573882106c20da41cb883310620e6402a8a3d1c6241f400f8aab097a3b3627584ed0a5e1212753c8911d4e2f7275ec6bd103e3af42e18eb50aba28f443388731e853af635e882b1d5f1f9c4334ea780ce17e435585c510ce170c742c1bd16c139fe35e886b10e220ac8994e6d80a60a3272bc3031329395608685c49c0f2acc6e48aba932b019c4ca4dc98f621f6c55b4d9980ce1afc7308019002e3e54022804306d1359643b8e7e88af205c22b48cf87c2233a6a6c3851ff1)) (q (ReplayFast.packedGroup 6 0x4c4481c885926fb00ec5708aef15ae2a6c39287b5165208346488ecf164e02cc2d0537b95fa29b41b68a96994f21646538a70a6f34d9c33c881110e64d620c2c3f526aa061421883f526aa2c6c4edc9db0c714dde3c59340a6eb006c00b8e5b1dad276e00d801713b612129b9c87726db2a8456789bf1561061604b83f50c720614319936d26d20bdc182936708ca1d6c40887790f1e21cc44c93111cf629f48b08724a6db025c43188a99092365c0c388a9090906161fa936d0c65031e0638184a6e30c8c9b7c57f16f14db617b830526ce4db44085351a6a24c929b6c3f910c621cc33c9358a6d717a45534f4d9e9a2a629b4c483090e007c4ed536789ba14bc24353438a5e2042848c4d308ba120a598c5bd09691cae848802126862cc43959367003205940e086351ad6141c3c2847ea6cf0c049b2c2ad04054a56211842500312cc69a190910042119424283f5090614bc269863303824a5400c824d0382006417b8423055a27ec5985357877218e2598c3f91ace4a545989356a6c72b648a38adaa6c33cdc999d31126654d0e3939342a6bf2a0c3398a28a6bb0c14836535b94b22bcc1c38a5915d22cf45385343804212141fa807526854d6642c9324a6af4c443ad881110e64cce392933315c14d0e9a19355838206e431a5343803a4d0a9a9c429084e00629a8c005269f2a149a6ca7d0f622a020c2c18502d14d165808aa91572175c569531fa63e2bcc9a28af4a69739ec5424cc7957a2ba46638aac98570c7461550918e4e42429a4c13f0282062c0705219a43229329a3c57f14ed4d164408ad6a123424404c83f5003a00842428075268705a431c53418cf21a8c99fd325263e216299ed311266d4cee56d8ab315b22a8c99cc49319294cde39287b10426294a98fd337263e2bc299bc87510f62b52995d32b1e6f4b5479b532ba66a39ac9958aed228e2b9a995d32b26664cc401587b1142a27643658a94a66b2bac56e87b115e14cce98888570e4a4cc27cdcf9b15d54cc656d87c515b14cbe44986faa65b1e2c3c18482a1231c9c848530b95ea4c2c56b4f3595e62bd454d8f351cd63092848c02108ca1d6c24283f5090601dc29787790f1e424298cd31915cd4cae96a8856a64b38f457a50919ace026c31c8633077a19e435c855f264a4242994c72515bd4c9e3928ae0a64b4c441fc822706322044439932126464c946628adaa64b216c3e28d2114a54c8e5288d2115b14c8652c8d2115c14c7e43b8ad2a63b1ec456e531b86322274408531993aa2b3c5728ab510f6228490b531795be2b9c6328a56a62b2bd455d868515a94c1e9838ab2a6272b3c3428ab4a62335c456d870f15b14c3e57a8aed198a2b9a986cabd22aa2b5a985c6530b394c2655c868515a52bee57d8adca60f1a1456653058ca62b32981c7090e494c0618d834ea5ff0e0c97ec31b16794bee3938484a5f30fbc03c52f78a5e11fa97ac15f03220f12979cb0f069d4bc603c92ef8a0e1e9a976c1bd036e0f1a975c30108654ba65738649158509ae109837f04d54b9e3ae91a4881f17942e98ad70d422af2206c40d081e2c2a972c1ab02494b8e11787c90e7d4b8635686a9252f006494b52df8a5e14cc38252dd820e172a96dc4730f6642f65b48f150b4a42f42ce52d98fba1f7c4ce52d79022202c17982d10f0e0c6296acf35152e21e457952d399be16742c08aaea5a30aa43d64b8f8af62e3a967c5870cf617642d852cd8fd621c2965c6bd0d7e3e52964c5c30b8a12cc082899c9d231dd43a8414982923a42937c4ab24dd4b1e1808252a5871afc96152c59cb229ba961c6bd13294b063558d48a557493455b529981fe0e8a934c4290d6221c2430c1bb078e37fc16a82b690bf218435e926910c6217c6cc928384a20da494c85c1049949a643086bd0d7e49a44348427144549a643086bd0fee21946cc4861a4d221845d25269803a4a4c934842708524a12934d29310e21d348f8486190c221c4934842f254a172a430c4270852218494192851446025495592bf86be1d6295ec16517cd4aee08385fb0b922f74433842916c14ae646d814e91e71fa447952b7920e03aa95ac24506d14ace213842900354ac61228366a55f1abc86952a3a5261afc95152ad84824a7a955c01b095a39825bfc24916fd4aa62e08368a54f040c1b3511d8fc24472952c4b1008d49a60869268a5474a4c35e8016a5334a7c1b491f124d24a6402152a18bda17a4516529f885245da94ec4b31b36107420f8a22a537395c3aa529989621d62373c6e70dca204294bc0170036262294ac55f03820c1400c4f69839a3da2949c10b0b954a464ce8364a51f1f8c3f2899ca51b0c24408528b8f622a42944c8ed117d4a1e3d88ad8a50b12c42598017008d4a0e12780190fea386a940c18d03c149fe00d80170032008a93ec88717b549ee5458887156149e64418ae6a4ef09444cc85caa4eb2f241d7863d1e5949ce3d88aa682470e4402581229a7f0e4469f52718ea209445b7526f8f021d4a936c54f096949ae18c8d9ca4d31fd43fb899ca4cf0164305813e9cc339842e5526580b204fc09c86f90c1547d635391f4a4c71f7c18a880ea20f1f348835009a1a24022930c87b0009497e6c388690fce2672450c5d90d0a194c41f88a1182949763248626a4b7201c16e52598c6e18cc0af850700f1) (ReplayFast.packedGroup 6 0x504e6bd913e9a434de473d887b159a34845264cb9a266171a206ca21134627945708a8715e62ba452c8a71064608c41bd881d0e4a160c65c91a5069e082459a8549081941fe5de83f50c72121403a8e3f003a06ec89985c70d8a026c83f44818c22504c24087791e6e4f3e992867926b2276ca0887b10e571cac42a44818c22504c9e78bbd0116120403a941d283d508651785dd1459507e33c93251e6e5052a0ec6a31ad61a9ca0e87930c7244cc95a940ca83b18e4899940d283709441b453cf8c22120c3c793cea47f2acc91f8abaa8332b4c2f38a3aa82b4d64a0a9417950a104453754159cb210449a65413977a4e1a9bcca7d26f22a02a08ca7d08022a42a05cfe5090214cc3194edb9db62a12a03c7c51a79276e5408401152918460458611177a44ac47983f50d761ae44ed46118906137c26e940b0c22134c9f9878f280d503e35c86bb2799503600b8168a8171a944499409977a1beaa03d3ff26524fe42329406a6532a145788a5714de2a641bd83fb17151846045912b0d761ae430888f321c726544ce83688c23022c9ff875b09061e3c26f84d327e64c442328bbd090a0fd487186330c7201d428b86a502d244cc9fc80b106d2089ca038adf133e278450e8ad515ce2bc452b8abb2652364c64d82110412125c3085407a80e1ec456e8ab3260a326aa03cd91280b44f4568540398564d329ffc77909054fc61099302a75b0fec5485361a7a620fc3d88d90830b4eb454c408b8e4e022c0c2853326ab1e2c243408b8e4e022a99fc2fd05ee0b72999c4230d72006a432c37314cd022e9f8845f10ca061499f897d01160d6e15587ac81174cfc432818512fa19a43318533090e1e3c3bc84e109be4d9c9f8845d08be11949aa83ed28061d6c99993ff0866008400f841f03c603841ad83a301154cce1fc82fd05ee35f416e8873040a4cca99fc1850a66121c3bc886527e2117c22e936728060fe4232875b267e42b431d866502ca0ef41dc8079164a50141029360a80b496c16e8d7d0ffe4d062b0801aa67f21949f8845f08ba4d9ca01818503824cfc9ae8b090fba006a99fc1c107f24d0499f801aa807108c212801b0d721f9c2b054018f0e1e3c240535583824d52782cf0515654d6e538831b26b54ffe9ff8433037a07042e453ff883e170c35993fd80324e429fdc6b527e62d8443353f9a7ee2b54578888715314fde9fa8a97110a2b4a9fac88111062a3a9f9c6b50b854fc60c293ef8e4e2ef29f6c1bd133921963938864993715fc64d53eb937629da9f4c37b16794f1e00f850f278d4f9e52c8fd1147d4f963328078a7c715fc55d53e1863a19ca9efc5d119bd4f7653b80ef14514f6e1828866a7b32bdc9ebce7b268e16729e4c5ed0ba628ba64dc5d30b3921964328185279218ac9e181c1177a326c00d53d5837a06e4065809097172a145378ae71716295a9e9ca7d17922a426bec3051af94f469e88ad510fe2a629e8c87910ee2a3a9e7d31f26a14f3676b801b00324f2e00b8e5aa78b1d64988537795aa176455d5355813206e46b5863a90cb06141fa9367177a007c9aa93770c7621940e08431060a0bdc4208810a6ef06142998487177a4d9c1fa83f9278a4f240e093cb26ee006a9e5c78b267f0bdc182809b03824cfc36286e310214cfe33c83f90d424cfa9e4c185177a0fd400f93c7a6aa18ea9e2c01f26aa18ec432c1c110c6219435c8d7d00354d560c481b902d106163939355030a0fd43d683bd0c714d563939354a783005c9e04e1d9c3a005a9aac18507ea4d549e1911707ea276a9e1c3050f4d06163938184a783262433c938910b14e6e5a2939b0c654efe00b85571e1d4ef68a38a7f063a0f5c81253bb95da29bc5738d5914ad4ee62e585c30c02301a9dbc87515762b9c55593b58afe4042854ca7f2152290a9c4d31f0d464a5c00d801727123b5a9d9c5d324fd269e29589a6a7632a0c18e83aea75f2ab42e88abca75b3d0c51e496b804e25aa9d5d34714ee38945144cf1863a33c21adc13b06b6050a9d4ce7b150d4e9e18e93a5879619ca9d1ca95228e2a4a9d0ca87153628fc579831d23254e7e04d842aa73b1f1442e539b9ad6117c04a539986e60cf29cbca6f272b2aec0348a3ca7231acc00d938f802e26129bcd16126054dce2568046a6af1f14549498da50e2b8a414c45d096904460648110900f2bb4395c7c515cd14be26e852f0af906161fa818526e64d5c414818507ea4dcc319935710c621cc33c937926aa1cac4038899131a112c00d86390d660ef41dc815f271e11e43c7807904420b729c7c3f908ca1d6c2438517271e21649c8539399de2ae29c8caf713462bcc55e8ae9155a4dfc6d3538f87f21d6c3bd885927154e365538a5315b600d451c538b95c22bbc3849320931b0fd424184df0c72059c4c2898ca6af4d5c42453758bc62ac29b9c72b26f24e2c9ba83f526aa0fe4232878b0f1a1ddc241801b0c661acc3518679262e4c949b98858a7174dd41fa935507f24e1c33c9341252e005c76b8fa110ea4d629c4c87513514e1e1fa8632a6eb0fd49aa8b1b26e94de60c283f526aa424439583f901360c14180842305ee107431c863302ce0ee4049844b26f2212440f875926f64e164398679212211943ad88990d8a329c07280010b8e173426f84870a2e4dfa9c1caf327032bac8a38ae4a6ff))))) (q (q (q (q (ReplayFast.packedGroup 6 0x531e009845f0e4e1e9433c84650eb6121ca07c78f281d531635293f8a9870f8468a54c1957615fc30854bf85ea0b72a5eca6d080e2a5aa5dca91186a299aa5cc7d311463fb2a5bc245060d52ce2f48aa0a95f1f1457383e1152551565538ae3156e4dac6775427a6861f94a00c81105ea1d629ffcc3514dd4d0e00d8319212d22a617988a8a65b1c9c412532b8cf24caa97dc7b12609445e15183bea12f15442af881093ef1f144abca95186a29aa454c2a305fe4d0c03c47a59e1a445ca19801a89bb4cec5704481911e361a009d32d0116120400984dd0f4a1c9c1fa90948f4b21cc6db88490f4a2d144d489a110ea120c4c447a59b6e27dc7878f0d13522684049888127121a944d544dd8902004c84b84dd280214ac84a44dda12e022c240801325f622a439393ff0f2613743d248a99ace18c4a4e47a588ca425429592410f4a3bcc4ab47a5a12a18c41e382ab05621e9403c819112ae22a49df5097802612040458db725f6004c240808b212e1f6c4fb87a6a12f19e484b852b245d425e78794af0f4d425631c83bb0f593bce35d816722624efa4abd097129d120e3ed8870802712043938013212a21cc97d8ef31e1a255c42483ed09064d9c3c782251ca2026c2af83191021255e84a89571e6d42563939427212927be988885920724cec39282cd10aa0bc4a2a87c513b22a543e0840b13dd51564ea8acf15260e0c20588c719ba24040e880eaa12b425433c93ff12ae1c9c232875b281f4c8c9c5540b9b762b92991d31110aa5254392932304261f14529539b840a394284ad3ff12ae12040098727011611943ad940b29661e3c15383bf07da0b6c992932b212a089ca54532ba622525499b94a50e49425698893252656214c39f932284ff09041b0827f0405255e240945502ca004c393808b12ae1ae484a88f300314256a2a815f281e0ab41df83f700ee12124abc08b2855004e9ff8481273619e47798f0f135225544ae895713121f14009885492af1204393808b27363bcc787863902be0254049804100863c3433c86b50d4a008ca07888b2436120c07089af212a078c26f8956a96b346c51c54b38c6618dc295815f00f152c6535840715294bee319852b25f552be6208988a95b19e494b8f95186a2f6a9ffc72727fd4106585858b208152ae2ad855f0eb152a61538202a94f253c4a293f112b952961098a56a94737cca4f54a19526101c534549f954a2a247148a5e92af04ec4ab549d85660f1a9b1ca671522101c9b1549b9cb2101ca4cca910f622a52a4bcaf515ce2aec5769339155552569988854a9271f144dd4e5180324d9472882f51021524600c824b26c9523e392948d95ee2b7c559930519bd522e0b286a70c694d969b28018a9132a942ee8ab4a90f29b454b84072705521654a8a6b080e110a997c6a5265d520e3ed92f09c6b026c71a548184a20d829bacad914a2399c5494481a65a12027a6cf4d15bd3a8e7519375153951fea1e8abaa86b50d45734df9912237e2240c727090151f641f83d7150e321c539547b993629daa3ccc9b151551de5508ab1159e37cc5685475907e0f5c53d94739b1e29caa28c3d728a151c664d8aba815f179455e8f411936124c05754218d4218ca689caef15d229645568a71157a1c3ca25493b9502294c6898a6a921f1f143878c95198a215401f82ed0a8e06b4460893b121e1a6c20d8c2f1f62291a81fd421207e178454e546f94ea10045445405a80a2bb2a35c85928d6276aa36c995133a0d9aa35c7c528c551a65408cc514fd519e06480429e7f3cfc5434cc795de2ba43878cc6a8cb2a143298a7aa6173d04985546394fe100454953eb837e4faaa30c40714e5517e9848af2a7d706dc31a4fe59fca34f454293eb14f5445e28691169a270c8c1bd8d12a1ef143487b545d94f61a1453b545b87062a6aa2ccbdb240a3b1494b54578a1a1a8c31954558c6e18e435c8d6aa8a72b3c6178aa09f271c447c953c9a7922ae42ea8a3a853f0ecc1d782e9053d51461f08a72a89f4874585544d873e04e2a25c49320f151261258368a88f220476b415d80e6057404982b4a88b3a3c504544395062954a20cae5152e50fe4e18a6ca87b194c558543b8b4205fc2ce4981864629b2126ca23049a2602a1cc0f11a2136a66d493ab957250e45364da9a75636a455e8a71147e15fc71253aba756296a062c0c5008550e684a8a3aa86f036c01754358ca62b3aa19c7a705fe1eb2a18cabb179628f2a17c2a50f5150b60b18090a1c7438c088c24506c20da41ca8110a85721c431994298ab235aaa13c78f09055096539840714b5508e98f8e7aa83f0f5c1d94d1388222cf265cc2af0f5112065de8481197250043c7807500ee14aca0586391c7e00749034cb98902022c689877919720fd478648a99e1a141c04b81590c6e06fc35380cb11524c6a0acc15902c622a403c4cb999721f0c3ef923d0fba395c96c80191f462f9c4a78369270f20d47ca529986d20d8494c80429fcb2a6c5458ccd151d344e7f28d130f2541fe00b8fa3240a3e844a78d2187ae3bd265cc3f50f4d22a678180908c232aec5738c731555134e55b8ad113b63052240c481177a4e1c1fa86390376134c44c88a889a72ef49c3848309be12141fa863900ea38fc3bc80b10c224c443c784d3011611943ad907f081a32e4690941d9572) (ReplayFast.packedGroup 6 0x11c25684de8de7198433280790f0e004c2e185cb0de61bc42fd886f037a35f4219899d02160d7c39494a9162a010a437c3a30c7a419c0b3862f180e0d8423180431902372a393d4af10ad137e00d81650c75004e39380130a66022c3bc84868223170c2fd8d54811721bc40f8013022221bc0458b1309bd26de64d8ab489bf1c9c0098533022221bc4db8663203a121c26f85c30c7a121c3c7846526fe4f624dbc72707ea004c2998485022221bc31d816512fa0d6c1f686630896121c26f84bf26ce407431e808b08ca1d6c3c790f70b860efc16882a31022006c3e1853726fe4e2c4db8ae514aa319456e49b795ee4c44991930726261c9497389b70e7a00f40f58c9b1f66167287bc7fb26160efa437c0130a6643dc39380130a66121400f848709be4d9c1fa8111215a18ec332947110de05a40d788930e0521be04580130a661c9c2428111215a4074a3883f50c7605949a0889310de006aa38c0130a661c9c2428111215a19941fa863b003e121c26f9367203a18f4232947902d2170c0d78703117621cca389334a91f337c5595479802614cc393948f07ea0444856866500f20d6c31e8465264a4fbca3c9334a97f0f8454b5479990e51e2a47c0130a661c9c088848709be40742e1440d881a0952a46ce411e7d513602c944ca8f7292455a8ab714c208c45e75471a7de51ec5e49478a8d7321c54b542795de321c54a541599062a2aa07cbcf0e86124c55353d78e0e30ba9aad40515994d063f3886d100a1582996d4c912ad4c2e1519340a3ab011c02185c882230444009853321ef1e0c9aa4da994ea291c5528a5f13862a22297cad509c329ec5e48a8e881b0beca5f411180264cb4331852f26fe1384297808b002618b4996897d022236a4a008b570cc6117433c85330c7a1d6c393848709be1de43c7840d08f22bca206d3110cf21194991867915ae103c54d859d112a161451f8b0708192d5e1f68b569b5314bc009932d0cc625f431685330c7a022c9bf8da88a5f004c996866312fa044435c86bb111614bc00d87e923a936a657b84650e4e121c3c7906727ad13860888021003e004c31586790a66022c2328b09164a43dca1987c3279e500400d86bb037e06d4985920700e619dc90380730fb2208c24380e126fe137c270878f027609541b48da8a6172bdc35d8679055625f498f885526154fbea388af082234fbc009c01308be0444319540ba60e50163d88ad0a8031acc35b801aa79f1a8c353801aa76f295c56f8d4d14794da69398aa29c7f194c53248a98ca62b42088c01308be22a4088878b0f06007c24380751c7e18e2995c7b114f922a6088881f0026044422f8f0d26d222a499593b5a7a22bd456b888515354cae08887770f06004c22f87a51e1a4da43c684650eb64cac99253698d72120400d48a98222207c00981111152117c353878b0f064da431c53ad95562b9c4df8abaa72721e45458a93137e2a229c2caa30bd628d29c0d13f15654d0e43c9498a48b21e454890299516467c54448a980261a9c351801b0222226c22f863902be22a404587830f16121c03b83f7077d27de4fb88548223004c22f81110c6531063d893068e43491437e41118026117c00f84650222310431c8f0d0f4a1c84424872726d221cc33c875b11161de4a074d91a76e4c9a620cc41298a3cda65eca8327023ec452a4c4198821a94009845f0d6a1e94088801f0c7238fc0b78075089611943ad8727090e1de43c79311291e52340158d91150a278450e8af114ae2b5455d9471042208243288c91197a2c9a6c8c7b11b225012717d3ad14f93106009811108be3c343d28639003e38fc393807308ba4f3c3bd9325188222749a1809b0fca14bca004c418cf21a8c00d87e51ce6505223cd46b10a90446009845d08be022c31c8f0d02be4cb43939367022221cc42483ed00f211e4620937f20521dec7175029a0524dfe9be8af3152e21fc569537da6fa21f443d8a8ea6fb2b5c4438a9aa05319e43509029264f2b9455490fb937e2ae2814d011194f21f45448a8b276a2a4a088c01308be4cb4786808b0222310635c88f3003527be62087588223004c4f7807708be4cb439393670f4a3c3422e8021011604443bd8ca720521f943ac82f510862042814c843268538be44c9426994f21243fd90fb0eb127be39384870ef20446009845f0c724cb439388390f4a3c3433c844b011611943ad94c70a2e11e43c9825b26fa0f244f7801b02221b14a058679194e4ad491180e51c5e4e1468d8a3e994f4c4433c937b194e28844d189e515de2b8454d8ad7264e103c5388b290f6a083418d88bf20520cf2653d37b2992265c54a936b14d6101c9bf8ca6822319e435081112726521c5795393a8aa5324808caad15d22af47a0901093df19e429b86b30d462bdc4f78ae527262aa24f7c9ef155a2ba40578ad6a6fb004ca6384790a2e01dc22f87a50c724cb439381451e1a19e4010808b10920efc15b809b26fa502e575940b15e54df644c86c50f2619e49be827b24460394717938515362b5c77c8a3ea70b4e1442a87c5159e2a4c77c8a36a70b2a545688ef914714df644c93110cf2112c232875b26f64e14a648a21134627945708a9b15ae4c9c2078a7126fa2ca43da820d063622fc64888a71d9e030aa64c85510b21f14a50538595de2a5453584072709)) (q (ReplayFast.packedGroup 6 0x12e43168eaf00354e261e0862d22554e0e03b88bd0d4a224c89588671b0e0fe421084250ffa1f9c7288d2d003612e29b3caab09262aea9adc83f15ce295c5558a6f0e1e41e2007c823001d4d0620f841d00314c8e9ae81c124314c6e8898a2aa63318dc319815f0a0601e2985c167168a419c1e0863b2006065497fc52d0ced42560b28fdfa0ce00441e044e38e02138c37f4f3b9e762b9a007c7870f0a003c8748cc71fbe4a5c5748aad212a19e435386b715ae2af47a09208a12b43a4663929702ca425487086370782419c0ca92f0a12b0fe420f935a9fbf3f7c00787850f0e19e466390e925fe0aac159825526161a9c35b8dff268a53041e4931f198e43a441f88550c7a1f0c84a85070afa4c6a985d0e9198e4bfc159801b133a4e249e083f906d252b297fc7a90f5a1f0c31892ff03820f1a97fc67900324e2442a4fdf801e3f7c5788f3721d2331c90c81650c6e18f492bcc83152d486600b8fa09fbf3cdc7ef50f78afe48927efc00f198e43a43c287870eb63f7c87b8b0123f2059431b90030556419c3d483f91a7547e600c801b002e49fc2ee8958a1ef43dc0cc81650c6e18ec31e85070a1e47e44cf8a1d15ce295c5558abb27de124c66c857f1a0e3c5423380cd0c2211c40728d0101964c543a189a123ea1f0c78151f98c7a059441f83c9245e0f141fc82ab10b2321ca0a90030d0a2a3a87bcbe7132a006400d899d002e49fc4a28959092615fc639868520be43dc3e191898f520aac8a1d00324b143de42b874307f208c480ec369135d404625b85c29baf4d746eb50038cc24f927efc7851b2243a466389eb02ca18ec61f85c30b9604143094fcda36a087a6c8d0e91b220fe49ae885713d61f0c0de87a71f6730fc2e54d91998e27ac0b290e123f2419c9784cc78fbe42e24f5c01b133a4622007c785001e19e44f58af3198e4c7c3509010998f27ac3c28aad0f0e2bbc0078af315d219e42078cc71a9f2af47a08c72998f2ba43ad8a590e1e2bcc20792e315ea27944d18a210cf21a8456b8653107e1b5c3dc8fcd03962a6a4f5c9eb001e19e43c28d91264e353c42a885928aa2b9c5529489156a0bc43e5857f19d6356c0d48fb30cba331a7d9ccd9107e03741f38cdc9a9f353c42a49eb8f0a003c33c86a1263e27aa7c4c3e7107d27ae4f58ae51b762baa4f5c0d310aa2164a2282f113d61f144ea899315ce2b3c46494351f1127ae42c885505e251144ec899715da2a9c568865313d53cd646389010621344e28480949947142400d48bd80ee450a069c5e52965003e3ad87870f0a034c007931f292e22f46518ad6917b4c7c45e94972632344c575945f1b75344e98c890f1a26214c6a7c7c528a9344e4dd9476921f51fca0a400f81a61e143c3875b001e18cc2788c3f263e0e942e585c30b9a184c083890f15ae2bd4651d1511535243e4878ae515d62a5c6518a6c921f2c4ca5093bb265a214c0d694b10e1e527c64a8cc50f4600fc248848d24320bb40f982c5053a2f0447f8089121e22b2007c0d30f0a1e1c009875b0c7a4c7c007818995ea320c54d400f8c7a227498f800f03120fe45898af1162b2a5c6c78ad2962739ac7d941899c420f041df81890cee01dc29892d705fe0adc6e58fde801f4c7c0078ae514aa2bac6ac8a6c801f388431e8e6b27763ecc9969427107e0fe4a508853035a1c3ca4f8b130f6e331401f84890922123490c82ed0b9617bc5e08d4f0c2a0f041df862f0522118c3d1804309f207a449488b1001e243e6e289f081a73cdc069412f921e451a069c0d30f0a1e1c58a812e998f1ee466e412f8eb622f41fc812e917b4e0c7358fb31442268c4f28ae915de4ebc52c8cc7155a2bd455e8f4115363cd4697870f170a08bc6ad8c730342231c1658c90825f04bc801899b13ba28645728af115d62a5c9c18ab9081610247b98d2f117904be3ad8d13198e089c09750038eb639ac7d99003025e089c80e8ae715c62a4ca448ab50f721edc697857f081610245ec8cdca03b331455b945510a6503a097c36106d20e8c09781290e41400e7358fb327764cb4a50885328f6503ca518aa714d62a5492b8c2e9f674e8c6e99147142227544c986cb15cd374e50a89d9132e1b2c5764b1581a618dc0b28785284230fc5a287870eb6172c2e180e50b9a17ec1d1810f0e522c541138361077a1074101899d0a12010a58acb1515ca2bcc6628aea962b374c52c8aad162a28fa6e9cdd3198a2a9c5298b151471374e5288aa5146e2c5606d81228e4f2b9c52b8af115324bfc53746f385b60fda069cf3701a512e64d7895513522514206c37b25f9034e330866500f20af431e86c90f0a1e1c3ad840d133e278450e8ae715da295c5788af515562a6438787c50e5617a4a4b85a7192a4b8c7f39147091a1244645840b166a3d4480180d30b3d10363ad80130f0e1e14330866500f218f43799415081a122425c84bb0042026c41f942704aa374c393836901ca2c546838af2962b341ca35440d8c7a505441f94270792374c2064727a84e20fc6899487295e1c9ca5194a0881b419c1df81670c5e05941698463077e0a9c151840d12ba255404a8959128a4a64387849320f23e52379c7850cc2199403c863d0de630fc41f9427162a374e1fc872715e635566348a9a962b21bc6e9883e96273254a50872690df18ec0b382a70546) (ReplayFast.packedGroup 6 0x3c988875b0c2a2c4c4288a1d15ce2b7c5768edb15321cac4038cc5192a52941d284090f6a151c49dcc8b0e4a1ecc47788f7089a0b9c27c8b5c90a31d6c0078e6b12764a1c66282270f8a21544288b1307f22e2c1b083690746041c6204b8b801e1d6c735893b250e214458983f90f2615ec0458cc5192a089c244836106d20e8c096915292774c4456d8a9514a6509c99b83e1042622962cd834290a32c4c9b194b10f624eea427c10b0946011a426c5e914e91c661c6838f144916e653f87c51501003e411800e8a7b47ac4fd44d98d4e18da188cf2d185503fe20086ca819f03fc02140b98b9613642e2400f801e02e457a8a870f0a2ab43c38a5915e62ba44f289a31442508c18e83d7070e033c2f4833d1dfa4f9c06a91131e8220746ad8f92819f29641c38a8715d229c41188f3f17d102e600780b90f0e033c5788f3706211326458892f12750c46541831d07ae29547d88127875a1c6442b40cf801e02e487487950f0a1e1c3ad88a5263e21ec43e8875133e278450e8ae7150a295c555831d070e17a47548b8b019e2aec24981270f86213c42687cf0f5218442dc8fdb0522205c2c583b50e82068c680412789263fbc7f38c2f1b661d0c42886990d2e1c4411780891f9e3402067c3871d522aac5738a1d13c2267c3509113147a324c06787c30f9e1f443d383110a1e30fc0cc85cb25264d6a067c04b0b4e0e1c50e89e1133e1854067885d024e076446884910a7a132a0ecc1ab1f41049e16f822f1dae1d0c08684891759033e1c38fe71926012c7548413082a0c4424884c909961cf428e87111f0622fc45388e5019e0764093431180960e1c4588089118e24bc48388e31a260c440ec848d04da2ec40678d00971729bca0b8b3c914b18544528b9f171639a450889d515ce29441eb8c7f1f620e1c42b885917be43b2734c3450c2a39a44d889ed14ae291c52483d718fe0c747b98e810f861ea41488e370766214c7e081751b4e23747d64e818926215c61787430826105438990b09cd3408c3e187cf0fa21ea41488fb110b20c741c38ea91c6e2e241d683b513c228745558abb07aa069c24985dd20122cb271bc3d7063a0eb25c5c6151e761f0c3d4829117162b9c1eb8e3697173cec73487cf171626c44f68a5714820f5c2088f971c712e2e7348d7b1f620eb41eb8b8a973f25dc4dc89f5150a29d453f8a4314ee0e1c24985dd173e0d1474093470b62214c3658a729d030e1c7b985dd092630bc6d98b6310aa1d0c40c8711035608bc68080890166244419e83e108352e7e7b98493070e27d44dc89771af6296c59e910320f2105c465871320f5229630a85a7173e278450e8ae7150a295c555934b114a0e1c3648b8b222628f42fa804b10ae21645ef87d111a2430c9724b9f973e3a0453f83d7063a508c88990a98ce628da740cb9f1d02508c35091132152408c3e187a70a1e30fc94985cb021a4d6e65c8042a15328941eb93e0a0473ec442b4e81868a25dc4fa8a751d021f0c3e887a90f4e143c61f85e9204619e4350885914f6519436b8ead107e067c4675023a526172c4a0810d055d3a06521838714ea215442b8e8128ca51f2740c1ad13ea26e42d386150d92444c51485f500963a044688c030922132a740c22f1d012e7e8118b9f14fd408ea1186a11e761f0c3d38c3f0b86172c2fd8c07204618da79dcf3b10ad2e7e6bd8e690b4e26e44fa8a4314b608c459e910306a6105c0728b9f0f861f3c3d388c10a1e30fc46b85c7175a172c65c86a11282184c058811501ed2e7e0728855173e1d0a7d0c1a10249344e025893b8992132c28e856c825f089c1b040b9801e1e1c3c2875b1e6e02e45748af3150e2bd45778a59063a0f5c1c3833d16f2165463f40b98c2a02e450e8ae7150a2bb49a593bb0f8a1b241a2812e817332f449d83450c2a02e4a118c7f0d92344c7d089ed14a61f14097cd3d025d3e861eb8fb1070e451c5b1885917be2d2c50a89d9000d02e64bb89f514ea29fc5218a8128d21f149de8c9510aa37cc2448547091a19e40d68a770b8634042e683210b962de407281070172048c514493ba15224ec689ca511a262b8a49dc93b0f8a4ef479dcb191f622902689cfb127792c46a5e8af28e534e0c55544b9884a108421180171f41095e2898f0e80471e143c3800f09721ca401183f908461084212825724ae103468986b91622080a011c0130eb644ac35c86bb00463cec00c9365055a372c1e3815f07ed3cee35c86b509764f641e486a50d6a4d1435c867907ee01d40af8191031a0f1c31c82b70a260bec00f8f3b06d2039467593f9121f243c55d4f3b8cf238b4a2693ab28aa3cec9fc934527124d6c7e2947ea7b30efc1e082b702ce18c4932c4630125008e35286b50d7212ec35d867900ee419c2be81671b9e18c42318023054e080ca488e51077e089c1cf8e2d24ca0f249d594551e761c3c3a09389a6ce4fe4487883f09264e0e3298aa08047008c4ae8955004a4dba92bd3bf1689344e689801b1f2a2f9c7d1899d12ba2564023870f1736512c0114fa187f2108c212840c9a27344c58d440d9f2a2f9c7d0840d1f4512e63c3800f0c7a1ca49c19003097221cc710938907f21084393937b24ae4bf66348a93148a4bf452e44b9a00638849e0938907f21084212929509714f0635c8eae8973361c15b9125078a))) (q (q (ReplayFast.packedGroup 6 0x15aa6b2ce7b14f531d638388390f2a3a62620d22f1bfa4be247cc75b0cc622642bd8f9310921a9c35188f90f861f7c91e8e5710b646949e780191f460fe41189299135d23e640887a905e60b6418c41cf823e003c3958793097e073c4c78a0d13a22b7c47c8acd260a17946d2883f10aa2f9436982cf0fa2148448848f9949e1b242bd8937152227445068795071a3b1442a8a7d0f9e1f44697885907f2102c58588c711f2238c91783c9107e196c3df820f0e8e0d0c20dc0db03ad073e08f841b14ae29144f689b112de21543e787d10f7a073c42c49b7925615aa4a6d4450bca282220dc00f0e561e4c08f89b7129a1d6c1178707266e2e745f288591532310420d8a8a98832f943ad8707266e12fc2d39084936f1d6c876494d8eb61c1c99b8b9d0f2a25343de8e98929b1d6c1178707266e2e743ca8be510b23a640e7c7bb1e59047e007872b0f2619e4858811f1f26073c1c88e7b14fd0e467cb82ab07da43a46eb92bd07890b8e1fc82e328c5073e33c8f93039e0e4473d8a4287233e5c15583ed224a43a46eb83c502ca3e8a0e7c387039d0b8e6fe8f968413074c2f98438839f1d6c876875b045e1c1c99b8b9d0cf23e4c25f81cf00c2018c15e821105923e9c137846d04121a2434585e50066231c2c288b3009e03442cf86cf103a02f409042099cf63e5c53d41cf8eb61c1c99b8b9d0cf23e4c25f8ec31cf629ec6208f970f86478a08fd0b10cf2003c3958793097e1d6c0e78a1113aa264c5288ae7023e2b3ca1a93130d121a2c2f2883f0f761ef44a6820905c60dec1c88a691fd228da171cf2916c60b8c17682688413082439185a50b3a05f465a494d93aa2844463915919b9047e549838d023d24de009935a823f1b244c98a110cf21e5425f875b0c2a34bc3de811f0b4e3ceca508b6317be2534042869b136e24da4a6c7d3129a26de3dd8b2a823f1ef4697899313aa284455a86970d32174c2bf89b7165631d4472891b061610242238b6303ae0bbc136811f023216847438d06936f11d432d89b6839f42c4007872b0f2612fc3ad8ea912de26c44f68a57219a2934344868b0bca194c3dd80ab0f7a2c2c46393bd1aca2cac49581cea19b4b94522875b01561eec36489ed136225bc33c861506f21ef452090cd1e762f7c63a8a48a5cb1b244f689b112de1d6c30a8a4501561eec69787bd219a230c5958bdf120e2c2c18781a1088d3cee2fb8bfb021a4b6479d4ea9a5ca42c4007872b1d521e4a6b2c6890d16179432988c71aca20fc8acc92b02f2454e2b586dc9d531d6c1178707266e2e743ca84bf22a6287456a86890d163b0c03182110e4a11b47545153a2b21ef43dd875b045e1c1c99b8b9d097e185476190cd17be454a79dc5c30b8a129c251810b19724752761c22f0e0e4cdc5ce86850d121a2c7618f3b1195456605380a3141217948ac53bd8d121a2c5858b2b277719649d5c3e5107d4b96007879321624b94395422f845e1f448d2538988ea149c9f7531ba63629729b2c2ab00f14d6e28386610a6934261f28d09107d4b963ad8707266e2e743ca90ed25ca3a6454c52e58eb61c1c9729337807e00f43a052e58c2a1b243de90cd17be1eec0558b9d097e454e63a90858e0e1eec3de8b9d042632343928b2b192222fc236891b10a23b3c84288a6a19b1c1c3dd80ab173a214c0d691a50e7a00f42a390cca1db0e1c80750cd98ea2342858c679001e1cac3c988251f263f3c811ce7b14f93f3e7cb82ab07da2c94892894f1f4336dc8748cc7078a06e400c4f9792fa49627c9c663113215ec42484e30df606343028637035e07827c1c5070a6933ce1868cf2991b0fa46464f3b96f62142488c065165624bc585856b21861b6a20dcced0ba644fc2bf81a9017a16c41a480891a222444194841a9e5b34bc8a54c758d32174c5858b2b0cba31d2761c68b1ecd31d6866883e90a30034115849b0e8116a63e292e7192a451c7148547081206b404488cb11ea2dec11c845503ea207222ac5470b52115424d472b801e4c443ad872b1072214450a89d9132e2b6c5718a531d322a524a1c3870f82250c4a388c301ba252c63a833e9d33084c1c3872508da14940388c410f9e3aa42058e989d530e1c46389430f820184916832100653a6616587c11286251c46388c32186344e1ef84429883084c1c3872508da01c47f3873d0e7e215442b8547035a322c6808f5121092146007872b0f26214456c87b50f6629441c38ad904264dd453f8a93132627545088d130f96310442c840b1d323a0606e83df068531063e587cd13262754508861510a63a0474c8c410ba6433a740d0c30d16110c56783c92061344e549885510ae19e41fc81ad0812344c9898663113215ec37d87011fbe39a63028db3835e060c0f04d138cf218542d38c410d122b3c3318899192715ec2fb86fa9883264c4ea8a1111a233747b3831f0a3d24ee33c8eb490a3003c3c9875b198a451c3e28855192a39ac988861510a22e7449d4b9f8f6a0b9a49dc2ed035a151c01e87b5127627b452288c70112101c3d98c9111ea037400a823892771ed41768547201e3ec4109893a97170b9c3d14851a28e0fe464a8489198a089c3e288550cf24c449b188510b860d842ff83a296271f3c76148518f8a263c5068a4f156644fc2bf85d310aa0c845ec8699198a325424b8d008e57) (ReplayFast.packedGroup 6 0x4216a5e8fc0a023511453d8a73195a2ca48a5409f9d8619e404f90112612198c44c8b0310920f2454b908515060c742008126a023003c04f8add15ca3b0c33c811f0f1e404458186370c66141c61f91d70ff60564a0b89a90192172a8ebc637160621240c385cb210a44ca808c67912fa08645419011218f393c42b50118cf225f43318ad30d161a243838a1913ba1f44585821915061e3c554847313ba266c3ad831d07232074863872484330c5c95e83ed0431027e0078ec30cf2047c3c7809f07224c1c3318937199640426c8c14519e10e4656c86791b220e4433c8fcf202329f4a088637028a33c454843918cf23f3c53e83910e43504442b439192fa0af4566868b0d122744506825b10a61f440448907061e2a440d3c3cb0706110204fc6790f1e1d6c04f87210eb61e3c04f8679034e4c4c33188991236212440c83c907220b8c0938a7e834f19e4383891b0eb61e3c0d39010a21f0c7453b5017863a29ea808cb9d0e0e443ca5988570e7a4694a5693d705da2ac48ab94c91915069e33c870712361e3c3ad863d034e52cc2398c9a92371e3c3318899126e21248748b4d0c6e061c03c82d50f521ff43ef8701035e5032390c5cd207e4d143318899126e1c8437d81df03ba1ff42b98079285e47e204fc6792022169c04f89d513262a942398d91159e1a248eb88170e1616842ce86cd1aae127c80b891aa3af1a2c34484730cf20e4453f899313aa28448ab82cd298a215c7e08ee323ad53164ea8a110cf21e543e1885318b60b7c17594c5160618dc31985070a1a05645f354c58c7a16742d2881b06720eb204fc6790e0e404499b8b9d0b4e18546c894b3034e443c42b873d234a06b41768547298a11cc8ab903903d60b345858f51013d443e33c8637028a52cc3838b4d266e2e74429854b0fa2443c345847322ae40e416694c71615532e5ce870722ae532616694c79dc652f2887ca7b19e22a3a0d3d4b30cf21c1c5a69337173a18f40d388570e7a46940d682ed0a8e11cc8ab90390b3a07ac88754c5941223420d3c97d062e18f438393370c2a214c2a587d1034e1a2c368863d0e0e4cdc58594bd8e0e4cdc5ce847322ae475e863859c834f29ec50488d108e6455c0d3859d040a206c1d783b50792475aa59c6790e0e2d3499b879513fa2a8453a86890d1652cc18e881d297a214c209873d1162248422a54bd8c6e05146788a88a96729d44be94b328de215aa59c2bd0d161a244fe8707266e2e7441c87d111622c2c4908949063a207422a8f51183a07ac39285250f812d3695e8f9707da0c5c1558b4c9b23198c44c945710922c0c31b84b7030e172c6c89132a0231734069866328ae2c0c80854af9d8a2a5aa56c0a70142280424984caa9531e3ca378858a947123422d54978a9214fc6ab52b7811205ec95b547b991a08346488ecf103a51e619a85a0926f15e449b547785da215a85ec473217951c62d2859d01ba32d210cc2ab224a08644d4546b998a32548a382ed0a8e322c24681ad119623bc47b8b93194a07cc11c8411173d51a604a8512a847060c31b5417a1d24fbe9f78018a82b184c2e1540f83be183a9f7c7df19714f9632d8e448433086415482dca7c3013426653d998fe25029e7ca7f26b72f2454952f994ea2f245444d678a0e359a972c19300f126ae32989aaa39f4c2c8e78016a57b143c8748cc709bd456603a92f0997b331c00c4b4d85ba4494102821922ae2562132c15f0c6d047e08f8b4d197a047c5728b4d15d61f141328854a19b2ca43698b2b0a7642c6496857684cb19e4007811f15ca2d3457587c51d862b7452a8793152e20d45368c6f15a6517c13280b901ca041c77c8a3a98df198c44c857b0e02212437d818d0c0a18dc0b281e0969b047c0078a5515ba2a5c5a68e6715052d360078793023e3b0c0098e99169a31bc62081c1083a43a490c4b4d823e3b0c007879300263a646378b4d188131be52a8a9715ca29b45888c6ea10b3e5c1f682ab224a26a46db8f03169a0f140b290c89e5b392c64289a8969b107c20e92190a1a1f745a687aa978f059c9858bc7078e1adc15880169d87003c412491186422c8a47cc6cb114b102479641c980ca2cac49781c88e571f3c24c873c83932c2c2b581c88db3107c20e92188aef2c2c2b581cb0db10d1e5e48a8284230d1c40e41cf81460294223411f8e56003c3c9811f039e294456c821100263a642bb885907f239ec6208a7e8aef198c44c8f9310921a9c35183c91dea2f9c6638a7e8423264c4ea8a11097e2b9c10885170a0e15dc0098535126e18f456785e51b4a215442c8f0b11490846573875b04222a4a452c7bd05e22442108c38d1d8a29fc42c83f9245e0f2441f8e330426229439241cf823e003c3958793039e004c74c821111f1332e92088490ff648bc87488bb1bae3f3c8f58cb90a1e4efc4a748f990b20fe462094108423004c74c84bf11f2084452685e519953aa600b8fa29d0f48b475f4ccb949a27b44d8896f10aa2f9442c87d107f23a1c3288655122239ec15e8a4300f20fbc917421191f21d6c1084c75871a0cec6658fa707be149475f4211897e31d44a6870710aa1f4499b821098eb1c1c5ce9337129a31d274cc5070aee199c29a421197ca2e7454785e51d0e194432a891104220b3c7d3859b1cd60d0a743c6d70da6430c463892b0a42)) (q (ReplayFast.packedGroup 6 0x14d431883c705fe0bcc40849a996ae086408f809f10e6003c9bf8a9713522a0c2008a83063a198c7904937996e24da4d4cadd0cc62b94383875b07da49041f78b45242a00443198c6f13520eec0b284ff0f262aa400c823f173a080a5abc219013e21cc5e1937e922347940af88b585fa0f02390ca83196629b208fc09f023e4dfa1f8c213070e0cea08fc3f10d42086433c811f001e027c43e8a91152626f44fc897b15161c1c2e9857f116a47fc653878f0b6239ac5228497103a416c3d98720916b1c1c9898e8923f91c863da8911005d0fc604f937f0432047c007809f10fa21cc5488a931c9e24dc8ff87210f2622d442483f1030e004245ac7070eb62d1413288b5242a15e431b8633109226cc0b283bb077213fc13f8e5114ba4dec102831b0ad11c864bd89f9137a1e3c2bd8e6b148a1bec2e685f70c0a2a2c3908a2a926f24dc03c8b571091393e54988730eb601cc42483ed0c6e18cc8998cb723fe1f146658a89187e172c6f98a8a999715ec27186fb035e18140f04cb790920fb4039863722660b545818f9321d21ea425b87fd0fbe172c38086fb281a07743074b9d840a2da25abc1870c6d2d3691e87a8916b099403c47218f6650da366c01b20bd15a676e881c823f027c08f82199e6e027a08fc66326fd027e04f821915d62b9408f86791b75047e04f821915d62b9408f8a830f8a431a08fc11f0f1e3b0c04f82190ad22bac57286cd0e4236ea3e0c8cd05cd1c862b48aeb15ca517c3198c3f228e0fe4588922328291b367618b450432027c08f88990c6e21241dd83b907da4c644d4827f290d15a65758aa915ca25f4331914707f21b347278a830ad218b435986b716ae4862366d30921f515a6333924112fa198c1fc8b112446419c1df86130c5e21bc2e14219801e027c761811f043219e42b494948b5336ec56d45698f1e1d6c2b48679262216a442c88550b720bc420a831d0d9a28444ea899315c61f2c239839116151b3618e88591b762e7499b8be5142a452c7e045698f1e1d6c988825b0ad219e42d486cd142227544c98ae30bd21ecc42c88550f6a1f0c3e687cb217a1c8445a8ace8e43226435186a710922f9c92083150af22042366c6790b5220e46dd8b9d266e28549b5945522ae1a8416687c08b53332c55245698c2a18f44be8663057a2d3210cc09f023e1e3c00782190e421d6c1d28adb15464cc456c8a0d262218546628c951b76451c1768547091a322c47788f7194a0b1417342198eb6003c08f878f1d86027c2b485a9043229fc5718aa51326275450893110bd2455c3d987b50d9a2b3c4aac31d041a42f465b881c8d9b29fc44c884907920c74a3190248433027c3ad800f023e1e3c988825b0d9a086430a87c5266e36eca3585e91f050866366809f0b521d6c007811f0f1e3b0c2b4931104b611cc8ab82cd08f22a044cb8a15107218544aa821915a125564cb89d9142a226418e8f210722214c2098c8b0e791b3604f85a9023e1e3c553946f228d16a63ad800f023e1e3c761809f0ad24c4412d85a9154a2b8c366899313aa28442f49157040a1ecc42a88590f6a1f343e58955159e42f445ac65519ba102c54946cd954a1d6c4c989d5142217a42399157040a1ecc3da820d217a255456786550d9a3b8c64884cd116a3b3c7fb804c92ab2d1444c884907da00449208633263205942bc84ff1ca225522d4cec30eb6003c08f878f013e15a42d48ccb1b764c4441c8a1513b2265c9b5847322ae51541668633187e3cb43e0cad1195a1f0485e89470caa230a796c8991092170c1e485fb2969332e6dd8aa68b533b0c3ad800f023e1e3c04f856926221e3c12d875b0c2a16a466580d3266e3cb43e2946b1f0711cc81c4f2d973a20e450a8ad122ae0b3410cc2190caa194475f4ccb8eb6096c3c785a90c2a22641328637109205941e49241077215e438086fb038a078409585cd0bf609ec9bd94850f8a52b499b946a8b532a9c4fe89c10b522a222b4d31104b6185431e897d0cc60af45a685690e434cc4390456981a6096c30a8569266e0864a228dbb10b22f94553908515012d3698883a5169a283456c933115462b6c5668857179e1cf46dd868905da123464588ef11ee0b9c6524b4d81a615a45ce9337043251146dd8aa715a232b485e4569942227544c98aa525b62b8a10ccb9d266e08640699337173a11cc81c859d103615a43e2946a8ad311cc2d28ad1217a036c1c882e38ad222d49f0421981a627f45538aa1228e325466286850d121a2c3d982ed1162231c648892109361154236943a813f3b0c04f82e304322d3400991591996141c7c18f0f0ffa3cb2665d241245e43a49914219823e0b8c04f8ec304322d36a578a82843308647cb42e3813e3b0c08f800f05c640445a6801322b2332c03a80771f061ff4978515992fa18ac1ad5011a02245648eb50118f1e45643ad901122b21a8435186a710b2516471d942f07f209148c3542fa952369c53b8ec51515456642a88590f860fe46208dfd22b14c4e44c89371f9f490442442e3813e3b0c08f800f05c63f3c5a6ca7d1d8a2a42171cb4d05c5475e53f8ec515252d363ad878f0e0e246c5a6901181a6216442a87d117ca51143839337173a40447628fc123ae532c54451d79542405c8a5c473072140460698a7522ae0b348084b4d8e0e2d32171c2e310b1) (ReplayFast.packedGroup 6 0x278450e8adf15322a1456a8aed1cce1ed452b878f178617bc96d422187f244aa08fce4b0125004e25c80130f1e003c3ed862b023e08849e0886710d21aeca0b893710921ea416a9200926f25f433383170afa2042110c00f0d4a198c49b411f801e1f6c3158ca70972004c3c7822101a631bc3948ccb0cf21ae435d8989282e51d431e87a517ea005c18a8811023e15f41528bc499971f6c4334221801e1f6c3158220931333bc57347a58a1e1e92315c00f1116209225cc0130f1e003c4128b3911161f6c21184250972505c0698cb689731f6c110c6a510cd004e00787db0442004c412897d16721ea48f594172401004e11087930026003c25c888b1d3225f47e744b98442003c3ed89892906057c31586b90972003c6a7862b1de61aec35c8e6b0fb6332c1e487a90562006c7d1894f004a34526a7d417084a5272665c00f112618ac35c86bb1de6218c1df82b100363b5c5ed89ab18d1262600787db200638844c493c1097312e44344989801e26245e2c07529052626007807902be18ac431922e8c57003c8958bc50971088600787db1e06332c110888b2782219c43486bb131218ac798884893134f0c00d8bdb002e481491d8e67129d0886007898919961f6c781822107e6353c9e0886710d21aec99f801b1acf005c5fa4d4f801e262445e8ccb07e61f6c781822124b60a946a786b90d763b5c00d907e9a9f2c0c8958bf523ba3872665c00f0fb6478a394caab0e524be265bc425194e219c9e086792666005c93f8be719de2562653c6b510cd31be55d8c41a8fe2a2c5e48a7697eb26844a089b313562f225e1d2f915552e76080804293131f6c7dc4955863a2a1a499c0d50105246e0ce81d69233206c28f4851957215de2bf8e88881f0e2451443bb9d1229ea171c16701290abe42c8bdf000d09fe6d58a731812296a10cc3831525049e20083cb063a049a0aec3350e49027e03289330cbd022e5148a2b179228f2008cb69042a2552007c09f1536022c3c78aad04b6004433c800f15c22ba43838af313ca268c510875b081e11cc0ae8ad726fe455c5948cad059a324445f88b7041a3b3c2d080d501b6456a0aec40f0cf21a846a7408b801e027c0088ec302ba4dfc9d4809f1536003c57980111d861e4c0ae8ad714b20e343ad937f0cf2103c5948ae115d21c1c045883913ca268c510932104261494236827f0f2a08644a183f9059509fe5798ae114b21c1c3ad93210a4a0e344d18a2115de15dc3da8919117d086674c8c4082bb29645708a9b0d461a9c94b88990cc6399c5438b9d1091047e4088fbd0f5502be6638e3c8023003c04f8ae115d21c1c08f80af00222a1c0ae821910e64dfc18e86370c66061c8998ccb187e172c7a0881c8433027c0078ae115d21c1c08f80af00222a1c1e48af328b60c7477a833d14b248b45438a9b0eb632743c78aad13ca268c51085e90432246c56b82e30ca2255210cca87063a27944d18a2115de20742ca92da82bb2bcc31e897d0cc60af49bf82e2802302bc1e4811f013e2a6c0078ae907da49041f7897d242a2d14009898902ba21cc9bf857918de004429a879307760ee40b284ff04fe3944538820513e5057692083ef07da48544be8b451312359c0098af328b62a6c570870717862b5c1f783ed242a25f45a28989248222642bc8c6f002214d4556816509fe4e6c8ab40af823e027c54d800f15c22bcc574875b20622b5c9bf821910a218dc319945b27522f0c3c78b0321d2141c5568c3f109211cc05787fb0b961ea40ac9133055e0572428c09f26fe003c5708ae90e0e2bcc31e897d057a0b8a1c8cc911656231c49681cb22a50b8e56b875b0bca2a1c54d89e513462884a2d93a907960c7478a8e67193a3bf43c7867301060834556839105c651c210cc11f20624dfc04f8ad715362bcc574800f04322144a2d8bc38eb62b845778af30f6a1c1c4f289a314421ecc2f285770caa324445f89190f1e2ab42399157041a3b3c2d080d50c662c9c27894a292332b844f289a314b24e2c109846d0b36252c19f8321114d15de57985e515de1d6c57087b30f6a1c1c4f289a3144215da428c09f15de2a6c0078ae115d21c1c57989e5134628843ad863d12fa198c15e8ad726fe17943d9945b0aef3c5496d8aad0f1e29649c5821325c611b44d48e810e0e3244595803312322c9c49685770d0e21424d4c7c70e7a151c866421984324af44be8bf516ad047e04f800f15c2047c5e189a897eb18bc0b392d113112f0e79b8bc315ea1ec45778b03168a262487f94169787442457a411f823e26a6007809f15c22bd454d8f37150e1ef43dd8e3d0f622f24574870715e627944d18a211a5e194c6488ad713522ab42f4847328f6455a4d4c92315361c1c4f289a30eb618543c78a59138629c479d8abd1e82174c89f8b8506560ca427e8b2708da125c22d411f801e027c08f8af51c7a08665a28b0313120acc7d0411f95ea3cdc54d863d264a2f24543811f257a26a4a0b8219131214345fa4b5785560f124d4c16507820f140de82b31312032c31d819325fd0866a0b929713120ac4892411fa006047c15587dd0fbe4a5c0b283c4823f0aac95e8f03224a262204fc09f023e2b9410c8b57135219e41e4887326fe2a5c35186a724322e745418401063a2f0c9ce91fe97871f7c7e54b9d8cc649042bc80131afa)))) (q (q (q (ReplayFast.packedGroup 6 0x242580cb4913d50c460088823001e0c4435280110f0a1ad458086791c3a530276ed435279d38763948c6f160251d4677943486230044411800f062244aa206c65328e90c460088787001e1d6c18881e7199638745738a8515da295c55d84e30e1e10345374e1d801e00441888edd1c393bce387840c9dbb1d6c3c381e70f0a0fe473588670fb6394497e863d0ffa1fa438081b30855394621484271ca1387600783111c393a06296863a9ca34f04433927f002e2f9c00c801b0f8625746f989589c3b3b7431b863d28e918ae1eb9204862300443c3800f0eb6224c3fd8e1d0622267c4f08a1d15ce2a645428aed14ae2b54994870f25c610a42138ed70a6e0e3464e8ee11e023bf41038f188623003c44983f90c5618f418894649c3b0fe4874935d0f520a447288e1d265139467268e3728c9393663f8cb7990629ca315c00f112651d2008c00f002232dc726862b1aee393e21188f28c5b18b4833462b911621ac21184250c553936008800f196e39346bb8cc726693936007912b001e004465b8423084a48645788add21d2393265bc011001e32dc727912b11e635da727c011196e2b744d4c00f111626a453681e715ca1c1c55c857f19662a0a6a7c88b1995334e3f48868996f003c65b88930d4a00445788add1996393265bc01115a62a0c63acaf11fe62a5a4d4c429084e18ae9e092188b5b0f447e54597956e2a048e98a6a881b0dec11883230b590e461fc886c805f174c55d40138842497c90d4011801e18ac0f3801100264c443ad840d0cf21ae435d86a51ca225342cb84bf0f1e00bc1c88ad9149e2a445668ab325c615fc6758b850b62125c4d4863d1b0e4efc591c0190036253a4d4cb2913a2263ca478f150dae1b4c0ce851d289d0e4698886a51ca219e40178e6b0d761ae41c8863d1b0e4efc00c801b1f46084c01290b3294d0e464a6839118a626a44ea8a93159e2f9c3da87b30afe0b7c86685b09353314c4a693370f6615fc86a8c9b1f3a11b482d87b516450e4655a8ab1130627145458a490f662ca497187b513520e42017ce6b129a4c4456d8ae313b2265c54a8ad114a62adc6a78213165215fc41c8c751f4e01c45c28e79064211b4017921d0b3642c22cbc75b001e18ac20686a51ca21aec35c81e70022334c6c38869003232da206c0110c56165c3c7800f22560fe42118421084a4f0400b840c8b2f003c31581e700221d6c89584252782334c43341e78d6a165c0f3496792ce2a8a6a7caed152a05a464143f1803e144a110c741069620720b4c8a915d90046009800f044205a400886a50577198c4c44011801e08840098e51002212fc3c782bb0cf21ad43ad931107e239ac4a6931114fa25dc4dc8a7f150229cc53d8a77268e290c9bc8b290f662e143da92e3005e166c1c843f1863a4e0418e913f063a2a2c52483cb07e1336e5298ca78426327215dc00f044205a45aa80110b2e004c4c4897d057a1e3c3ad8e512622219c89587c30fd21ffc1fc82bb1cd625dc4dc8a7f13ea2a045398a7b14ee48149a38a43219e06645c292e31fce3c622cbcca701724f0489587e927d90046007822102d21d6c7288013262218543c981e70b2e19e435c86bb28aa334c49b8cdb1a9e259c008886892cf2b646778ab28023336c6a7801112cd353e2bb8a9c802300447ed8ced000200ec1fc884907920c741d683af103a0a6c06081751e95259e66d894d1a9e25fc4e08a89153a326c4b38c9c9a9f336c4a6801119da00ec00087b525b500464a68ab113062714656801099b729fc53b8a75268e31ca669c7c30fd22f9c00c8017003649fc4ac93d7129d165e00782210f2605a43ad8e5100264c444c4863d12fa0af418b82bb19b50b7604c809b0fce10ac43642bb93121d6c9e0886722561fa4334866712fa334c0dc84290c764dec6bd8513103a008415d884705ba081464e833f0b2e2a42669d40d0036334a66dca7d12ee26e44fa8a8125b629d24c4d3c110ce44ac3f488491b2e18cc8f58ca30a25079e35a8ca7278244ac3f4898913d505a61108013001e353c35281690f1e079c31e93612652138e9e08e4e83cf15ec35284e3265e1814a1181e682d3003c1108d4f1d021a943ad816915ce2b7c5558abb19b64f5a0b4c00f1a9e1a9400993610c7a18dc00780130442353c74093610c7a1a949e0886722561ff43f481b9265e1c0400b940f02d13b760a293c110ce44ac3f483f9037230ac9024e818d4a2f74653898927f64f043f485f713d5353e00982212622003c3ad8e51178a267c4f08a1d15ce2b7c5428ad515da3a046378d4f0afe1e3c40e8b852652295c19492e30f6a4f047b381991dae3b0e3f48e99884e21a2740c6b5194e44ac9e087e913123b5a728c5cd15ee4fcc35a91150b89393e433912b0fd238762148ed69b570c741c183cb1e022074765904093131ad40de81b9131218ea110c0132622003c4458893044219e435a8af7178a31bc4a6899f13c22b9c56f8a99150a2b54576857f27122ca440e85b106520cac24b88a70f6a22fa6a7cae70bca15fc5c28adf0f6628744f0899f155618442498c2f08e61ed4343874105de50ec5964bc5a6c24c145e1c7b1115112e60ec804b061d0886007888b1126004c98884b90c6e05145e18a99150a08846784bc38c6e051489583f92805262605c8fb289731d6c31e9361133e) (ReplayFast.packedGroup 6 0x2aec8498a3c8b2f3fcc9da859715764c544df8aaa9a9b173431e8fd10bfa18048638a87150a29f46a68a7aa18f173418e93b707ae456c56690c71499456e18e93b71cf647e443b8a59070a28fa7e8c63d1fa229dc54390a10c1233d45144fd1863a39ec8ad8ad5159a2ac452683d7233e2a843048fd11465456e73d831d0b9a486c57a8ae107ae456c30493e6a43721dc55d9315137e2aac3048022a42b4ed4720947d0309484e7a18a98a17b424c5144ff3a2b62b822cbd0bd1fe6165a907d3b514fe4d6c5735203959a2b5c5268ad1235e29928fcd3b723f22a1c53e8d4d90ee35328fcce7b10ee0f5c5708d1514b147965588cf5146547763b38a4ea3af042c8534d4d9cf6290c53a8a2908e6353440d859ca2b72ab47a08ce085772adc5ad8ad083cf0aec40f81e6a2b3267400b9348a2a7005c4a74f4d9e9a2a125b6c21306fe2db28a5d30527a544b65428af515aa442651e8a9921ff3b6c7a14023804628f287dcabd19ea28fa866c47315592c8e00b8b2283cf079c15d87830f1a13769ba8a7e83cf0aec3c181e7184e13745708707150e1e2c8668da91e823a22866c2bb0f06079c61384dd15c21e2c556847315ea2a1c3c68a5915ae194c18e83d71a9a34546ca8a3f06de2af47be8a7089bb0aec3c184dd15be1c1c15d87830f162a143c68e89063a15fc9db8abb0c0226a226ec2bb0f061e2c26e8da9248a0aec3c1878d219a263c4e88a0d149e2a44a08837f0d95433615d878b09ba36a43c690cd12ee27d453b8a43268e26e453a8a730ba211cc3de837f0b3a3dcc32d88f8a19b1e341eb8f4b139729244e58a8aa10b07f402244dd85761e343c584dd210a21dc5268aa114f6467c55889a9202e18041eb90c79a2a0e145195085a10a137285eca8927062f222cbc5971515428653b8a750b2e29ea4d4c9a90b89421615d81e7184e1e343c5875b1cf625dc4fa89b914f6519453a87bd0e0e1eec2f190bc89bb0aec3c181e7184e1e3484241e7857613740f3878d276a4d2c15d878303ce4ed45e2508594fa2b3482fc8771cf5165e34289be89bb0aec3c1859705761e0c0f3878d0f161d6c6d4931109ba2aec57a8aab09263bce403873c89bb4da426e87b115de265c4ec8a1514a62adc54a919f0f7a3dcc3dd837f11f1396e43c8a909c0f11cc99e4da98bf22fec4d4c5c3187e41ea4a2cabd0f8a2ada271caa70f8a2ab21bdd33115c1079e15d888f10ce1fa49e081e710d61e0c1bd84e308524d4c95993ca86f71e0c3e193110f1a1e2c3ad8e0706f6165e571928715cd0dee6178da885bb005c00d8e5a85770aec00888731996003a15dc597001e0b743c28945002221cc2cb82dd0f0a4c4400782bb03ce0deca09927a931329ec4438a7285bb165c16e88230f250b763c78597001e1e1c16e894595ba26a4895493796aa486216ec00f002221cc2cb82bb06f60b74567888715250dee439837b21422d5489c888708524acc82f42dd801e004443985970576079c93d800f002221cc2cb82bb0f0e4c443ad898905ba24dc3e19453185e221c544483ba80a2b522cbc00f00222514842883b10e6079c3ad90c70f0a3bcc44193110b2e4934539931123a63962863c94500221d6c007887303ce421441d90c71de72a1455d8ae715da29bc7798a56a18f00444a28883152625140088883152a003c0088945210a20ec43981e70e1e431c53b8a4314ea512c52d50c7928a0044441800f210a21cc0f38a8b21674dc452e508590e6138c44190a0907725143c3800f002220ec842934e90771e1c3c7887303ce2bb455b936b154e2b6c2bf8473107542163c39311001e004443981e7210a138c1885085928a1e1c007801110e6220c8509085250d42c63d88acca1430dec89593c108522f6a842c7871cb20044439800f03ce1e1c191936f249941fe9b88a6e928b2bac83f8a5515ca1c3c578931d001e004443981e715722b943c28aa909264f044a2907914d941fe5788787263941ee319920f0c754106581942d0c6d40e61fd8f4292670374499503181e20d42808ca5114a61c3c2bb8a489fcf345c5154fcb94f629cc77c8a289f7b15642894fbb952a0de45354fb9a27e2a2a7d1c099273d3e8621388709f272f6c64e92049ecf1c1c5494f5f97b60fec7ca4f4b8e0e15da79dc55d0ab2118c04a4f3191ca075a796d00323ea18ca790c57f248d35762ae9212819303246ae863b0a5a18da781c63d23b9385e3f88e1699df0c8c9014cbd836606f40a041598a0e0562188ca851576474c537402399ea2aea008c00f00220c4465e882319de35dc663802299df003c0088cbd10460c44677802310461f6c7814cef80220c440078cbd2782003c41187fb19de008c781d0a1257a1ea490c82b31c3933be41190e9004532f6008831115ca003c65e87850d6a1a949a28ab90cf233bc5544cbd8022208c1888a8300221e1c52a800f197a4f044a29440997b0c445788a83001e224c7af4b01a87e2b924a2c37b225610a490c437b884e44aa188c011001e0c44411837b0cf21ae435d86b50d4a008c3c28cc7197a006c93f905f002e2f9c7dd895886f71d6c00780110f0e1e14188912d00461f6c85092bd0f5243a41598b011c3a47e493f801717ce3e5448f803712b22514489849304620dec2bf8d0718e606ac83c874310321c4c83d8deb0a96232a70ec4252616)) (q (ReplayFast.packedGroup 6 0x2a5c07f8ae50e1e2bac07f8a8326b64dd40938af29c1318142bd8e08a6f3324445f8b2711da035419e834106fe085a9bac89319954d6e07f8a8315ca4cfc3838add10462b4c57893f91ed54d163838ad3152e48d4442840ca67f03fc428c8511505195606e86550b3d4cf606e859e96271d8458948a590f22292464c7cd1191082644382089fcb4f447f24db990f636e2999c8831a5d475e00e91d6a65f1adc9c85283884e4a0a091c5f5024534fe3b78d3ea4c31b2493048618382218292ec58124b9030e19080c2a6471fac448932190ce1abc43481c126ba288a979c35101e603c497940338ec200ca6d5c03d1b5525b61c0896c800f152c00341c99d1e072247cc87911f14c7643f93bc919321dc4645313880e3f8277fc8871dfd473e0b391ce9fcb212c7f24f53814a3d4a22bc03f08ad40262e89008a57b173c95e4f35814a3cd2088c4b102214c2643c8bc8a5071fdc9414861812e21826ccc6bd1b3102ae3ae80aa845f1d8411742658cd20992450c87511414b8e38792e29df3179c77c52118d6a4842913c779244d030e2c280c2932309444c8411f8fe6047a97fc31d283d4bf69e38b02a5771aac95d518d8bae46328cac57b2329252e1c3894a933309444cc52e1874a5232869c6a521a540fe413903e9663156c59851f78d564b82444c09b23ed117e22f88889dff0ffc77f52f981ba195486a52db8146029422452d18e0e48d295ec0dd0caa3362943c68724b7072c36b524d88121f4442d523d98422a4291dc70f0eba39e49168b851922231c3e48237179d48be3428dbaa43710a49025215a42a208c56d5217937a485c54552159cf23a1a907cc6914e5480e80b936ea3f343ac54c40ff903e03fa664caa11512332451651bfa62220728cec5c5237e172a222c4890889456e0778b5a909f17f42e2884f0b8544269018acea1432054709857c81ff208407f508b90ce21ac9e087e9221141de53289c314993f4e14d8ca49ca32a6c57a90a1150d33062c58cc09b93181c6d4c39b106d353618e901e939f3e8c4384185831e070a07fc18501fe17e42e281e71b52137644d857b09ba20da07fc0ff030a079c55d8adf15ce226c0358aab06ef17446a6406b9136180c41b908b00d503fe1bb81851136079c07f85f90b8a36a42bd84dda1161c0c37d818f0362078207fc18506ee079c26e8397073203fc53e8a43145200d46e440ff86ee13741eb8397068a03fc4e78fd3149d03fe1bb84dd073206141b581e71ca2456c03580fe9ca30ddc26e8397030a180c1cc836b01fe2e8c44d8df9184e394226ec18506ee0dac26e8a7d268e29cc52d9077073635eca618a42a0ef29dc53f81e7145241dc6e4ca750c0601aa26ec37706d637245498a69156a0fec1918b43146e0e6c26e4dc986ee37245488a6707f60c8c8ce839b1386293a8cec36b15662d0c51a5029a0ee28d26e4c37720522a2c1e88dc90736272a6e4ca6115160fec4e28a01130628bc6e48fd11579422e44d857b171e1bec09a919c80d7226c2bd87030df6063c0f0809900d620526e4cdc916bd40a66bd908a86ef06140f3837714fa226c41b860314ea11cc2fc8a770c0e28a42e68bca9c8321e47b988f89c5f28dc5528a51006b0e1401a4377830a079c44d88370c0e17e4301920f1c820ddc56c8a37156a43bc5524377913620dc30386c920522a446218a67146a03bc1918e2f06ee0d42814c89b106e181c2fc860323f2485443c9028a42b3d045568abd147e41dc53851f9913620dc30385f90c0617346fc8b5f0fd210ac0dc91f90c6e18f467a8dc8a41f079c44d88370c0e17e430185cd22b64854907899313aa28445498a3715d2518c7e85215931e27445068a91146a45b4570520f81fe47e41c08a8b1a9a2a228fcca2d1a9a28ba07fc31d07ae2e2407f8c61951628ac8778a8881ff0c746308a3f135a27a407f516d870203fa8adc89b1bf2309c5af93c1084e10a474e4e41830a079c7204f0387f6456a720c89b106e181c6bd8f0322da45bc5388a2714ba25cc4f889b51c823f428b7c36d06e228aa8b6c3d71712318451f8a2b135a27a472086ca9e0737e45af87e908563c0c63f515b86460ddc5a151098bfa27ac0dc81bd1f6618ea863c42924fd06160c28c271c622f14a4c888526a93a7600b801b228a3ef403a852d22dd06160c28ad5131627345048a7b15ae2a3c2008e9d1fa228cc7be8a651fc30db43654fd187021b2a74ec1851d393b7676e8ae6830b06147a58a8515ea2a6476d8d910c6d3d2e9da840c9d3b2b3453d8acf1e962ac26a6c4730ebe4f5c74e8fe08a5f153440544eb87f230520c4c87718fd06160c488730c7a13ac0c2852e89d718f49074185831221cc31e84eb105620b44d485c30b8a3d54251907b0a5a144c33b8193031e42f473d831d1c02061457a85979a9a2a6a0c2c5971c8251d40c245978b8a042c086941723a913ae0c48873117a18f40f3882b105a42b485e8fd110e639ec2758ea30b2d13ae029907509d615c440484bd051e008411150a1947e0c746674d4d999e28fa0c4cd4d03ce20dc9da863d0a5e4ed485e93b51cf60e6c1cb92150311353631e920f276a18f46a686010a5e4ed485090bda8ea2a12850d3b528ea442457a5093951245b45154d4d8b9a4ed431e8d4d0a5e424c53b8a872142374485e5093a76a165c6e88fd1a8ea) (ReplayFast.packedGroup 6 0x6400b883327ad165e40a880b05f20c6211fca3d15be295c01a8aaa83932a3c61a8a6482872b7c5558473262d0386275883b0286072440f8e2315ea29c411f85970d661adc07041c9828613ac41d881f1c4646749dc8af482872084275883b0392207c71193b5047e19e435986b701c23f449e589f715cd03862fe839b00a6456418a939f1cda371c0a182fb02024bd4070423f903e17f4a018f550b8617141cd938b094604044ce8985062a08fc73653cba14652620e4c4eb107617f425f881f276a388c8ce8fd123aa1acc35b9373282e07228eaccc71eaa17149c5899ca33b207c2fe839b00a646746638f55271645628cec0530d661adc66391589c4717f41cb9437233a414c7aa885b821a26720e4cae7133e28f454c8a6f13c2179c2038e2307920f741ef91d50cf2493442d87cf039147562e2941f23aa04245e393cb05fa449241dc81f1076208499284eb2126331c87486b7252d4ee62cb8a70a5f720fc97d8168a65f4ee431d483b9076208440f93b5265e396698894851cb2526418d83e106da20749c0883ea47f509c3d8923ea90b2a64537880718114cbe40f84eb21261acc35b932f26e6331c36653738ca6321c6638bdaa65f331c76b5093998e5212627d093152120ee275919d01ca0e5c829881f286e52146278821265e20ea8ced437072e2ea42e5919d06c6090431d841f13f6059c9b95437872e414ca1b93fca90b43a49c589eaa90724bc2b5547b95be2aac3af8b68a86f0e5c8299436a65f4cbca35d49915314cbe851932ea8c328e43d88a34a65f3be451e4c4f872e313c9975459844e081414454538bc6179c516544f8b86171461f94149fa3262c4e68a09151e2b545328a33080e3f42a25cd8f14dd51061a88ea128c14e6e53d8a8f273628ca2c8c591067950fe73d8a72a32318ec8c886368b2f0c6c2cb54038b8a3d540649402a8730e5c6de54378d661adc2df8995175125b62f3896ca7fb1acc35b93fca0a71074829542f843a1cbaa11c1671e1e042c20e80cb07820644071541f8b8617142309415980e18eaa07c2db044950362e18c3f0c65500e2e28f552716043a9f3c41d083e26541b24c4f820e313a997c6011efa3aac20e932e9e1f3df408383991d561acc9a090a6908b211492085071e1d4f864fd8364a7af010c0228364a7a7143431c483595ea201c41a483b90762b3241acae715be295c41a8a6ea79743a400b53c7a7823b5a6b6c995133a35b47ca426fa0ce0ada027c8b31922013c107826ea7871aec9dfc42510d513ae41084eaa77b072c36d41c983a63b040e451318636101c1b692f29c3b109470e411f823e059c8984e1d82ca527470e515388464a54212801b22a5387604b86bb256238729c4c423084a2f6a958c50f09bd047e3f982b1023e143c3d7523f990e2a42839cdff20ce39240654e3586c641cc1b44bc390aa1f0c72545a992660cea275c4eb103e43a491f881f256213ac8749325276a4f2c4c685a927862a3a2d4c81f276a16a45e18c8689d74ac440f8827024e13ac3628e351bfe06ec0df81c11c420f1c833863907ee01d40c880cb271113ae40f92b1276a209c093938b277a4efc2758cc7278e4f2e403931510a94f1e955898d276a4f1c2d4d3070b514f1ea0290a32787524c54a44eb932a2674366927f09d60da29dfd38b276d4ef64138127103e4e2c9de93bf198e4c449e18abb12f229ba9e1d3c328fe2ac46c78a8aa78715fc8df831b14d22994a498a6aa77f2f6c366927f18763e529dec81f2562209c09393b7a52e331c992539f83c60634488538b812e059431b863b0a5a388445e8677078a064c8e79389a68a144c01082b6a68b143c1598090a563207c41381270902223c71893c1256219e435d801717ce006c00c927f008200949c58e43137e25643c586091d994ac6447848110d6309c94a842505b90a3e079943884b30a3c14582f504b1339e51a8ce714cd21462138cd2824f062409388510d4a2a0c55c857f15ca19e4744870715ba208c5798a971e6e3b12428c18915ca4d144284f879df62ccc2d882351a2131061ca92b090a306244284897a6ba23ca0c4c1270312310440f86a50cf23e1c5748a9315ce518c44b4f878cf21a943838f8710422b7ca088897152131066209388a73b1e346d44c41824e062435186a70cf2310453b920518ae26fc53a4c41903e3102835c60320d5310609381890d4a19e42bb8abd1516310455d52d190424b429cdc3cb203d4dd654d901f147d315e44d878b0af6315a968ca91203e28d2783c31526e9310643c8ec48313049c620881f03122b9ca1a8acf1b1e2a4a0c4c707103e4b44783870710422b7c570930503122b32783c6bb0d72223c38393910fd2334c17b8f0726ba4c429c8c01700360064410894ea7172f6c6f08ccf1dad4e2655a857714fd334e4478cd2a703165419e4959802e006c00c8958988331049c09383903e2a129c0d3832702207c9da5383824e310433c9381103e2a647628af4a703310471849cb8796272a85ec2d91021310641c8c4114f629cca32888521794b464108a7c98830c749688c40a6eb1e344064c4190723a242bf8c40a67f28cc4428a2aa5a344fc558888515151ce665887390b6d049e07f8ae5024e20e4968933ea6b718140ee86fe824f4d6c07f8ae5267e1c3c575812726ea3cda093c0ff267e))) (q (q (ReplayFast.packedGroup 6 0x1d52275c6330c6e05940c48461008d138e40f88bd00d61ddc3aa874f0fca395c15b81651c420f0a26ec01b003226ca25ec31b14cd121e98584eb00de006c00c804705bb4a6c1264281952a38ac9c6423f95662b849838fc483131d5472b874e828715642aa874e81ff1d442ae875480d702bc03588910d4a37e407f8423084a208471893c1184e4a5416e406b815e209c03581890d4203fa035c0af00d61a842fc85c51042050c3c584dc828701ac05786a11c4e17e42e28821103e503461f863d200618ec4378165047e513c9a092d91746050c71e828107c248fa140ce5b1c7908fe057806b0d42389c61f863b02ca17e4a06900310de199431e84890b8a208440f8f7d03c2226c96c8703262215cc4f5823f083a2e8c1df83c90502396c1cecaad15c2296401a8a3e85032b9c7798af480d702bc44d806b0d461a9c24384bd0c061e2c2bd8837216a3f44140839d026a41ac3169002897b121c057806b0d4e1a8c33c8821103e12f48ce8143276e4e4c663932c897b121c057806b0d4e1a8c44d934100ae3964783878d103e138a243c0af00d61a8c44d84870c061e2c2bd883724aa42d2243c0af00d61a8c353823f0cf2208440f919d198e10749d68e3d103e20849d69393090e49cc42a84bd06d60e64717938c897b0d8c0728d36890f2acc55189bf15b108fe98c8b2480d7208440f80af097a01ac11f84871746050c71e91d5247e4a448a792b10f62214c6e94487847e02bc410806b103e226c413878d2682015c243862f07f24c5c4179003062e384489a482fa6821e3444d863702ca36cc21992eb0dfe0c548e0462fa6821e3444d881f1fbe05942718e590ae63c3a271c31520ee2032243d23515562aec1bb8ae6847f02bc410806b097a226c5c884870ae618bc1fc823f105e18f42718ff2905f15cc44d8633105e156440544e3a26a321c9ab942689b3138c552423f9042207c413823f09b2181c473462f815e208403584871722026c896883106c6209c40f84bd0ae6226c736863d0c5e1362418c89b1062384a317c0e51c0d136691a8aab157611cc9ef406b8f1601aa243c81f104212f405784d9279a10749858fdf113612ec5d48dc71b662edc41987030dfe0da42bc862f0496121c231804497532e44410881f097a02bc26c93cd083a0e646f190a701ca208440f88271752381e9b48d379746381c5598ad90afe174469b4ba9a62248d457394a528f52e4605784d9113620843c69319268201ac59285731722059c6d98bb70e022ea433090030482121c18b8f3b10252e4631b863b20060c5c5c84dc79fbe2edc1b14b25933a371a25ec821103e02bc874925922b2450c155835b164a331c3d483f5097a1f0c8ca8f2d2682050c8da910909d60fe489a534191361e346e44f2da1d239642758f2d07f20aac8ee87a9262e1f0c89a5159904202bc66384d9003626744ca84bd090a371c1b291950732456298cc39720a5496603b866124b14b6696c87aa85031e2c14088149fa343247e88432a62f2af45388069147d477657a8a6f1532101c9ca4ba39746477455152f585220c1a717d3310f8a38ba958ce3d27264cb28eed1dd15b14a4691f88792936215a922c89b101948fe5498a45152a356452e4ff3a75e3fca72dd427107e1ec472d51d5952221e49b151b595362b845388a5907c20db418d8d149cdb39b430386faa33b19e435186a724fe25644df8be6a2b337847548b23006a256289ad24510ad44b618c82d105b20efa884cea916464e1c5f35093a22e01e2845d003263141de04b809b05fe395c1e383bf0512057c3794fd185ee204a783d0c91e0d3c3e6e48e6d20060c5c7094e6d8e0236cc31b4e5997b649fc94b8f9518f63782711c2f905e61ea26e3c397175227ec1b14d658afe2982273c31b09cd33fe861844289d713ac0b2930b293a0242275c09701324ac226cc165083e419c80184d8815f13ac05786b501fe207c67f888f21164fec4354cff81324e2a62ec99525212fd61098568978f036c1a04b4d932e276450a8b2c93ef263c4e88a0d165926ce02380430b95213e537831b14de28f42f3c3711a2d02be27580af01fe19e440f85e7276a208435b884f178a521457a484fa76a213c9da947d0c7a5194a0b87a525c238dc5fa82911699213e71d8af48bcf207c9da80af0bce4d2ca1f90a31ac920d6083839927c23aaa2f3c81f276a208427580af01fe1adc35983970bce09141b0883506ca041c41dcbc5225920d69ae85e7886251b2112c315048a0a32070ca7b20ee2a3a057c4eb01c2207c41093b5044a02bc33c86b30d6e4edc996867913ee2f1c0e48653190e20ec5e189b2815f089440f882109d602bc2fe80e123aa20d48848cff1c79089640f93b5104202bc3c584eb0bfa038478780551b8e089433c93fd083a508c42784a309da158c2f392fb07c252622f3cad5153228f42f38c5c909f3b344c285c128910896410881f0bfa213c7aa938b268252444b091b50449371e66393fd23a933fe329923e916b22d41e24bc795ce2a6452b91a114dd27de28794010fbe44d241dccff178d02be07084eb103e20849da883b015e396499240af82864ed484986790d661adc4fb80af252d27de0a19373039120ee40f93b5104203842758f0f047e20eca4c8821103e08fc1f092fa9077207c27590930d661adc66393fd2802) (ReplayFast.packedGroup 6 0x125c6288adf1c26095c53780f101e62d4410542578d72108c939825706d2024c17d847b1c0e0f1a709c49709320c8418f8d11164e4a1c0e5892b0ca243c2628c7b30f6a0194595892f161615ac9de49118afe2b3c5688ad5092e2de464687b90f6e0c8418f8b208f93467455286318ed22b62308c6b505022bdc16f86790c22049c4888fef0f9218c40b494350ca6480a488c28100221fa4445880d05ee23ca308c2810d6a19e49938e4f0d6a18c472786790d6a0a0457b861126d918c6545947f18d22aea308c4230d6a1ae425d86790afe18443299155107e119431883c912210a0635a8af70d761ae433c82810ee23144317818911e612247168e1304ae336a716c6b90d6a1aec140877103121fa431788f309122bdc33c908b19b73f1463742818d761ae435a8679050249e46288e13003e095c7168cdb04a2109c94c4cdb8fd235ec77d8cdb15ba2b348758adf244e23ca66dccdb152a499c5454cdba18a499c66d8aeaa4cf1c2489f50c59572329c5244efb939612247234e2d8fd20c54123911b1c5a0a2426bc4d7101d38b63f48961060e218c40649cb95ee4d1c2d88a7684af007c211816711e6095c45a42818d6a3bec9858281084e23cc7a6947f0afe2f149098ebc85034c6435a8d7b073e0fc414089cb15ba2a449d28a3493971c247dc913f13950fc602c86b50c161aec35c90c503c6060c0c58075031e499c31c83f11c594c665418a8114fa4c5e53a91610e12455a985c42311e6209277dc77b20290a5612391f28417082c6888b0b052a4342105c4991c163bec0788d11161607ec10590d19dc62cac86886d2a5eb0c2497a52eb8e123a2288dc78122354b6604b809b0c5e4b32783c3691e0d4ad6566888115bd4ac609289e8a52b15c44054f1d957228ec536937b1e3948fe91f863aa5271094438529180a60a2293cc779002149ce2139448a4cb0e540298224a01f403c4f65259862a52da92ac05321690a1e1d08286a48b109c95a523f8aaa11848c84e259c4a29ba28ec5230a3a1b4a909caed0e122b7a849c05509d124464889092a3ab387490c4159960618cc0ac8636a3830b4440751b5a4f22a4a6d5cad915462acc3b18c2e8f9351d4573899f143a2b5455d8aab15da2a64542870f0ec6124c6f987410f9236aa8cec75d0ec62a8a7f7cae7133e287456a8abb15562bb45428a9909261d8c3878fef0e8236ae3e38daaa31335dca2386cc8c6301dc5d486b90d76462421188b502ce0f041df863124ca0ada8c4c019055a4a541df4e5995aa484c54249eb8d6a026c25989cf252627aa6d8c163232122ee3f588bb0a1e12d46d88c789177396445d82fd22f545664389159084e092491485550ea5456680a842aa29f3c0c5374f4da6c23d3280ac7f72029450e5428cf1153144d635c86bb1445449625a8758a2130c5c407508b9a5a34dc1df8ba920e541de3b4876b148d41ce2be880e9fe712942724fdfa0f6144c8c8807522653df60e98a349e7721c40dc91910c7611843a749cf8fea273a796c7e116bd328e213924893d7451465189eb28d13c3e35c86bb00353c1e7af92049de71ae46094e278eee389a742ce11028618ea740c7ef202939b612483971cb73a146d74e598fde1eba715c2e31c561aec21290949c7b0594717c42517e138ae171806b0eee223c24093c11c4f1f849144e1f88464922709c7f7012612943a74dd3884647b26e3c7f5095e1d3a668c319101d3216128875284af2ea4710825697e3025c1374b9198a20062171c2e300d61ddc40f8e1117e2008462880190d4e05940e08dff293a3212298cb910a6132167108ba919a12fc603582e30eee384440f8bf10fb23bac8f192f102be371c6e98c850c5937e654c840714dd371e3178dc724512fc603582e317e2025c0b281c104dd2fc63bb8e110c5e37e431680171a5a2fc26fcc7771c22007c00d8df90fca34dc9224e118ab6157c3a74e078c62118a6fcc6c5254a06226e9c1bf038241ca137c26f078d371e3f782b10f5e2fc428780469a6f0be417a87509a5b0bec17f875089bf22f471082b722490b8e171806b09be1ddc44d87e322c901a65598a6700d228d2437c4b31c4d137e171806b0eee21bc26f802118a20064275c1652321137e171806b0eee21bc243862d211634b469b84df1ad611848ca84ea9a6f1ddc04b82a30c5e0efa275cd2d00d61ddc171886f090e13ac31e8831103e1d3c0c487550f861f940b2882107820fe420f82532682477498b885710f2313a696c06b0eee0b8c437848709d618f4316908b1062207c44d83c905b220343f2801b09be20840b284611fbe1d541fc841f04a64d048ee8e5b262d21be3ec918890634a94713448782ce21bc5a242e380d61ddc24382e318a220c404c80ff049e10ca5d4c0751c3d2e4656a85cf15752c965478b3314c90b8e035877710621f8c0a1874f0c7612bc1714831903e121c0358777106127ae2ac855519ad239e15383c490df3a046964831a71618ba417ca5d14ca29bc71f944a8c5f06244fd8b610ea1121e03587770c5e3124243462f903e4c2c0358777090e026404d87e301fe2dbc3a784af012a090c3bb912d1b3914c698a85b11575138e3f2880c890f01ac3bb848718a2425400c4487903e4c2c0358777090e18b427584e308c2137c31d87e502be1d4433b82f50a62203a316c045008e)) (q (ReplayFast.packedGroup 6 0x1da451e8aab00a612a42b890ad09d122ee57b8b1d1f4222ec0b48aed18d22a5245dc11f0fc221c41fc88bb153229743d88a9123d2089c9bd93009177047c3f0887107f222ec8f48227166620ba45dc11f0fc221c42128063117645445e9857f07f228749098a6f15be3b5c1bc86870a6e32d42ce87250b420b347718b0b0636376419c8440996b11cc9138aaa963b32d4031811f24062c7489c8b55218d480e89c8b5508524d4c959801712b93a0608f8b54963b32d408f8e8116aa2c74387811f00c615fc901913908523a249025203884244e258ec063023e480c58e5215864244fa169c2d3056d32d67408063023e32d4093893791164f0c49b4cb590722bdc65a8997142a2b4455b8a6b1f7615fc18d92f9242932d67408063023e48ec4c18a01138a29845458ab506f21c3c18d851f249629dc41183fb1b163a24559912f046a1ecc65a524b91164f0c5aa927ea4773a0491d8b1d0e1e504a58ec57f16394916567937114f548ee031811f2476222c9e18b551f2948ee08f80631d0247b4901c88b27862d545f3516b893245aa3cbc797227d47e65678a6523db1c3c4bc4e9184923a428d3c03f007644ec4e250e5a1ca2b4204ec8c7164e03c404e516b8d063f128a2c57f21e30c8c74a50d195162a5454890d114e543965588a7b159a43462bf92ea9f4300fc01d8f879a0e271275ed27f002e006c00c9205164615fc975895c9c2742546b64dd3848603fa6bbc70912f11f1e4208632868f2aa42398adc80c7018c03587f7023e2d7a031c063152e3af45698af10ca6047c6e98423068d136e7a18a3a881b179453d40639f0e3af4206806318de1fcc9ae8db4881b3e1c75e811f00c631bc3f48fa11b6a0fe46bb809b1eba3b740f382f706020b7c3e384db081a384c52e440d9f0e047c6bb81e70fd2018c75e8c6f1b6a0bdc04d8f5d1f420fe416f8edd0f8e0c0426d83231356103454749ab87a249d226dc1e7012e026c5378a9926520c8c1bc835101ca2e6c2e289ab096e136c2ff83a105191f1e53d8977137227d45429465150229cc52d8d2f0e1e0de46e287b70f72203c45788c31922158c46b88ff0dba1b4c0e581d3118e03dc3e3854317160d526bbc11f00c63e1c75e8c6f0fd236d418083f90136025c6bb9191028a47a4862cbc5228526ae00f89aaa11729ec53283fb151d3d762e680d327e617142518fde917742c456a4063823e169c45d80631eba049a031c5a711763af457b811f0c2a3e1c3f48fa11dba018c2068cdaa0232f2454a8a0314b93fbe8a88a7299b715fc53d8a65151e0c8c1fd8b790b5a2b42031c57f0b4e0b7c50e899f13c22b545428a6f15320c8c1bc83fb1b160d4434390cf046a03c46888cdb0d06231c460806311c232441d5cfad07553e1e08f8f5d8846374e3f488708d0f1a1c87248bb9d7a169c04b809b023e47b46e987f7084e0c046bb924b1e1e47b4180809b25b2249445d4f0f978a3bee90983109d7b047c74087e90022222c6bf87e9111621b2740c11f1a910eae1e68441057e0eaa031c0630ca23d740f58c9c9c0f0f345954d77803e1d644d5c4612289047e35d86b9023e26ac713806a93571aec35c811f00323c3c00b86cd0d6a49fc33c8e071aee3b5c4d58be70032005c023804100223a02752c7db10153a062e7857f137e16744ac84651d4a13a26bbc11f0d721aec7038be71aee00647878017123e244c01b86cd0d6a49fc33c8e81068a35b49028bdb063a173c705838307963bfc339833d19da3f1406a84991ae603d41fe88d3225e4342740c8390d721aec35a927f0b9e00647878017123e244c01b857f0cf23e541b9831b0caa33b40798823164639e491d8e869c0f047c3f0913499a71f84511420b90462c8a08fc20b023e25346694cef807635ca5a8c77f1d01253603587f30d761ae435a830105fa18bc63c87af0efa469a308c6530afe369466c8fc519da401436986d70a76381a147c57f103a1c4c7e2828f19d9047e35a8b510416047c63786790d6a082c08f8af70c22049c5a8894d19da03949398427248a45ac1b4494d98de3af416f8efb1dba336c01f8499092e2f4c4a68cee9df729ec4dc89f514fe2a14a328cdb0932124c8aa92870da622c428e94829d7b2a3c8fc8a7299df33bc716ca6f1c2738fc5e44b51912e082a308c6b515ee082c3088489112e047c35a867919b518463f986b90d6a3bac72388ba84171fa4105806b19a6223c140c7771afd082e35a828100221844105812716a231bc53b8a8b156a1fa44458e9914c235ec1e583fb0ce64fa4517901100a63274599831528b1381e0ce811703a92d465a88281041615fc1ddcedd07762b4454a8a8111722bb21ddc70f1d7a10341dd4b5185021ad4105812715ee1fa416f8679111615fc74c8b51132e285454a8ae3150229ac67683fb01e23e1a5a8c6790d6a2bdc140820b024e15fc30884bf129a2c7438783bb18a2208c5a84c519d1229ca5a8cfc5093215fc8028bd305be2ca43878e8918a229f258eca7f063a208c8df420b9c9e082c488cad304af2a5c8a88af08417393c35a890f0cf21ad457b82811c9e15fc30884bf05be2f4c7e28ced200a2534488820b0ca6455436986d70a3a14ec2b5819d1639082e14086b51c9e19e457b8bd31f8a15fc802894d122233b407284890c2212fc16f8aed15322b9c3878e0b0932) (ReplayFast.packedGroup 6 0x492418083f90cf21d64913911d09120e7c4e583f11e3a221c0b142579c56018c43984df27864f0412b886a89bf018c71586b90d76393c26dd21924fa1b3212bc4232712486444386cc823f094c10087a880c7018c035811f04ae2e92256d14f1479120e23084b484af223c031416996862a2a0b1cab114ca2a3c7818a3280c7058c12b8a8315a631d408f8d4f02c6095c5418ad302d2047c0318d5d1b6a0fe454b884f09062e6c08384da89073574241406382c6047c0b48063243216b489c425782c62b4c12b816300c6047c49b416382d2018c08f81630f8e137c6ae8db5105e385c4d481e7117612b45cd92112546041c1af84ff0a9a1424a3487290e5a080c8e082b88e5b1cb410d9092895b047c6ae8e171352079c03184a70aaa12b42a7863320f622f4626880f0e5e0c6413e827106c926a604c84b313d613fc908482f89be047c0b4884f02c5137e0b1811f09be1f9c88544df82c643a40b488bb09be2e6c07287c702c620bc3f38db4905f0fe46a2882e921f1dc43a744df8f8e058c0b48063023e129c2ae8555096612b42a78633002222f462684df0e5e203c10d831891771f1c41244df80c6047c04a84df1689213e6ae8fa31b691f1e740816289bb03946a244838aaa1f1c43343bb88ca16920b1c16309ba047c0318169090e0eec70e848307f24bf40de81b9173618dc25b863d0756200604594751cb11fc62f685e514651ca630989a889bb058c08f806302d2121c1dd8e1d259a1fac55383f9037a06cc0dc8f630b8a18ec31b86130a0e19dc0c98afd289a089c88e43bb823e353c0b143ab820a432a070c0e1159d058e08f806302d2121c1d585ad09ba1fc40f383bb021a2e6c2e28729100222f442784a309a246443978163210a0da2427cc29096e184c39780212446087a400c10d173616b4763942b1e1a1cbc2309085253d1ca60b4811f00c6121c1dd810d173612242d68db50fe213743e183ab26221ca4251919102c6011c95692390e7a3b72394d311269e1ca456790eb15cd1ca68ce873c877705a408f8063090e16b46da886b0fe220041d581e709ba3d741dd9211175a170ca1480e5020a06dc30992510c6e13a431e804901160494394872f040a51d44274729a8d64d840e98ad48777047c0b48063090e16b426e8db50fe20eac0f387c3091222ec1dd84a31fbe46442e2816309a217fc023872f043635ec99494750ca64e6a1ddc4891dba0eec40b87290ec61cf245dcedd26221cf43ae914b15bd217e1a2885e8fe305a408f8063090e22ec2d6c1bd037248fc5cd44dd823e44e2243c01709b90eae0b48063023e121c48784dc82d305a43f883ab024e38340b487f1023e0eac09392cd07f21fac5418ad315ee018c5538a6d152e0c8c59285ad15e12c9655392cd243206e41fc87eb150618ec2788b3b14da0c8c54b8ab90afe4dec95e903116492cee41c9234964b0f2c19d833d143227744cd8e791cce29542d48215041a24cc31e8c9120822c9c84d82431866116a2d4c5a90b390eae0b48e1707552c760a881ed07650eae08f806302d22cec0b48b1d0fe22bdc30a8c6f164a3b741d58ca121d63fba1d5cad515322a145378379075532863ed8cda96772c743f8848325fa4d4c2148d66875715fc5e98e2d234e45ac343832307f6362c0e790cf06a208dc11a8b0b01e223741d58f4e964b2c743f8816900c6047c96687eb07f24bf459d8751044e2bf66bd8afd1e462c941a7865314ba2f2452d4b3b8fd61de43bd84b50f5231e458dc20104a52a9e96687eb0852288a3f8c16900c6047c59d8aa70fe24752553caa72432109487092928fe31fc42868b1b0c7622f40af92f0967705a48748b3b084a2c7403186cd084a3b5c4e793889677047c2418168954f1fc45534b1d82d2047c6a74aa78a1a3e5c15587aa813b22fc64888a7013a03c4827491182a20eca0b4cb1d02d2244245dc7e110e105a658e88bb02d231ba49fca950d3f1c3c62841698afe22ec0b48b1d077505a645d8b1d18de2c7445d869f00c6047c49f8b3b0fc221c41fc84292452371ca3a863d02d2194ca328aa7151e29341e8838d0f622b342209243061236743a74b3b8ee22f1249fcb1d11761a7c031811f0fc224fc43883f908523b5c742814522852a9e438842922b22c6a49fca850afe1dc49098e8891771a7c1a28063023e442c21087e71c251a7e58e88bb0d3e31bc76e893f0afe2a9c0b4901115012a9e6378edd127e1c3c5538a5d14e60c8c7dc4aa7a15a4544922493f950a41fc576469f91762bdc58e801100c6212c30a8aa7130628044e28ab128fe2aec5308a8b156e2ad41bc870f1b8a20fc69783c907c61edc45f80651922235449f8b3b24fe14dc3f38ca1118e1a7c2018237112a03dc1aa4ca18396328488286dc9677059459d4aa7963a2a9c53790ad14b92a9e58e88bb154e2a4c54a870f06363ee2553caa7139e47e45684aa795da47b457349cf8ca631a2487ce3d02ca00848c848bb963a018c08f88bb139e1f84438842b1e1e1dc479d48bb963a243c08f87e110e22c7445d8aa723d2089c57e83f9260220ba553c0630fc2047c43884250eb648a41fc8cb51bb22b445358adb19561dac3b48a3914a62a9c02990b09bb3376494550b1895215c4274846522a942b671f8c829bb345448584cb58eb6047c3f0887107f229bc56f92371956)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x37840238f0f0eee0b72787c0190036005c0358a071e1e19248794f0f81b6261466c4edd8c063b72779cbdb1d9a37841c0801b0032005c713888f002625046728e309d9b006c00c801707324f5a4c2c019002e006c02080470b9a2614766927f0b9e1b342e889591dbb1e2c8374ecd8b9a006c00c938e930b006400b801b0b9a26149d992189d8f20847664ebd8b121c5440e49b38036006400b8859182a19e44d9927e9b6b36d456a4bef8bee2fba0cac1950ce93a763298af48afb32d47ee8ac8820320342be880a808704140808b910085138e69b84e29d0317040df81889cdb17f4255877d0b8638440c481bf0b8d036606c859e9cb3308c7b18105251d393e40d83890679216e1ac83f9193a0f2c18e8205075a0cf414880cd04064f52316c89f096209243ba80ff1d2247c4316842f23de216a724d0b50132397c4a4c6fb0e06063c0f049178aba13b22c6c31b103a35141a7858f0b1a415a23bca0500222882032c581069a1674167817d0a4a324403289171292393c23b83331c9226a440e4477801602dc23b4e4f8b0216742338e498b3a149478a895d164d38f6342867b14e20044531457d8afa01dc18c4e2da64a00446654e07879e381a70ecaf50cfe2b2270bceeb0fb247ec3d34e13a82211cca374dd995622aec3218aae9b8f117484e4db5953229bc57a917d1591047e3ec806f023e1d426cecc3514c1362e2bf8ab09b033d0400888969aff34dc4064d738c92332a6b3ca5d215629ba6aec3c5077e06e48644c75896a49b463a4d4f9e7e4b84a124d3994e621e45424cdb97d24f741aa4ccb95822b243d88ac493cf279c5574cb5955611cc56f4cab8af2165a650ca63080e2a3263ac7e3101531be3248a9898672aec43c8a8a97c34b845f44bb99a6e2ee25cdc6ad17c12d868338e4907812d6654d8a7119f22bd259dca8f14ca101c4b44b2581de176c8a44afd81b617ac2d04aa7891a124458649eb889a126a4efd0dd159218fc56a49cb86362d9a4d5c81d20b60d0c1908b2707be32424d4d09b1fc5257682d831f1a6a1efa4a6c77f1cd924de0a1851291e306fc36048bd916224842bf8ceb0b6235cc005849c8d8b129423d84e88d831b0400886c49177004400748978b0215fc55744458cf6174c6ca92cf0da6119422245538aa6157c381484f816e05f4590482f86320bcc17b83be8fef160456547c78b8a0414243472d8e5220dc44d872905c62a1c40f883715ea21cc7c54729872e29c418d839b147e2a6c40f8ccf15e91a9604185a0892b08ec47888f5166a02242c48683092a16c2343c64919e916b6384897089bf067c0ce83508623174c5454169a19a2b82031ca5d14560c8c0b4401180c600443528f2d00d5049e4ef880c8023018c3528011024e332a0f3d18719d9058e3d482911c6d004609393c10022079c03186a52432049c0b185ad17b9058e00881e72432049c9e18a8302c629b41918ab90afe2bac26f8b7915c9004609393c1024e079c03186a500222f742d6848680230c44008812703ce1a1c35a8a8102c629ac1918a9511061ca2343c6871516004426f81e7024e1a1c3968a7321662a4a396c16317b51a1e1888011024e079c03186a509be1a1c0b18e9d10cd1a1e441868714ee2984191872987f6018c35289aa8d0f018c352886b07f242043438a5b14d215fc44180630d4a18dc31e90108d0f174c2bf888306f2314c80281cf0e52018c35291910c6e112c31e8d1f16f24f3a26fc12709bd004609381e700c61a949e186b900222f74433848716c24fec2ac8b9b0bf65052008c687152a1a1c09381e727861ad4779831111060042343c1e7024e1a1c9e093c317b51a1e0f38311024e137c9e188830e5a004603180110d0d1cb65f3927f23da35b2394c8831a5e1aee3db87b9117d1ae6210886a89bb13742e246b58036005c00c895c8933075c223431183ce018c352812706222f7443385ad090e2d842ac93fb1aba2e6c31d85fb0842301a188c1272782049c24c86b503ce137c5768ae70e1e3b5c0b183108d6b049c24c81e727864f1a343c5730fce202a26fc0630d4a2e9224cc1e700c61a94869866310d61a1c5b08499173650842ac899c89331a1c0f38063093242bc4118ebc8933137c34380630d4a21ac1fc90d30f86198c0f3882324ae4c4435a8be724fe006c00c93891ada2c8c48f8913006e1d7439e831b0932125c69c46b580c61a943318b5921a51a1e03186a510d6198c8f544df80c61a946a44257a7b62f720f3c0630d4a049c12b828103ce1fa46bf886c85031fdc4334257824e018c352842310d5049e449806380c621cc093825700d645ec3f58867129a44d212bc281024e018c43984df04ae332a26fc12700c6353c35c86bb09b50a06031828127f10fc62bf8373245a4be473c916b0d0e2cb2140c897024f018c43981270d6a219c43583050b5a4f04243412780c621cc093806b1de60a0471386bb1e590a0643992490fee0a02093c12727f2018a12bc0630d721aec8c4412780c621cc093816304ae01ac7798ca31c4d095e093806310e6058c9e08ec309b5058e35d8d80824f207c031825702c63524093882324f64c44872888709bd058e031825702c60fc226fc57f18a10fc6093882324f635ec988913e82c7018c35c86bb09b61fa44399249060247a486880630d721aec26d87e910e6) (ReplayFast.packedGroup 6 0x15ec85a8605227e341c6f087130e2203a459a458d804a4a5c592921903ee3aa45ed8765130a21f442b87d117be006c00c8017006e247c42c89b31e1e49fc34c88c111d2231c4898519071a433c80481d719220c34223448d964a4864012929717b621f442c86791e7e006400d8017164a48640fb8ea917b61d944c28025252e21f442b848d0e76206c40c845113661b343e887c317be21648a38731008e247c0208913006e2f5c34c8d07127a2c2c46080bd001e23dc46b8d0101ea14644ac857b09d2202c23288991936116c76b865b09f9146602584c8891b2c9490c881903ee3aa43b28bdb004a4a5c43e87410036005c00c8bdf10b2247c4898037091a49fc24b869905091236592921917b6009494b887d1e451146592921903ee3aa45ed838d0eca2614012929710fa006400d8017008e247c4898037133a08c4203822906aa42dc40c881b064e30d422888570e8219e42d781ab0fa249fc58588c10b922cd446b848d089a03dc4ac85f70d9a16747f5830d1dc5136e18d901c855f2c9490c8875191a07dc75483870036006400b891f006e25043158fb11f6a0abc7ae445197ca1f3c2a38742850b206418f8321114e340446587d10e7d009600d8019002e0a144a78707164a48640fb8ea90eca0e1c0128bf4850b006c00c801721b60a140088a070c92114414280190036005c0088a07130a0d3408d817d0c920b3c489891f0b02167429288c3128e324446d88bf0e3600dc1d28d6d2202113c68f8b790f7d114600d801700324f62142cbdb164a486400d8019002e2fa20fbc58d252e0044503801b0032005c0fb86491342208c4a7858d252e006c00c80170022281c0128581132a44746108be683ef163494b8011140e160459292190e722f6c4c2801b0032005c48f8913006e1e6c0fb8d6d12820e0c01283cb050a167c06e881d0b5216747c9912f0c4211440f8851926f10a1600d8017003216340fb89af164a26744c2804110e6136c14291f724fe336467a80cd1bc20e549a486e902712fa644190da83ef006c00b80191e0e2504191858d252e00445038bdb164a48641bc879b0b021ce44c2891f122600dc40e859d0c46188462e845117d213c428c8be703ee1c3c0a486b5057a481a783c58d252e006c00c8017004a2c9490c8bdb1e0e31a476b4f078b1a4a5c0088a070b023e2c2c692970022281c00d8b950d6a004444587db10d21ea43d383b70a2214b4424479b8b1a4a5c0088a070b02006c00c80170cf21e6c4d08d4917ce00944118c21129d0a162c692970036006400b802517b62c9490c8383008226544d78d6d1282219c1e5901f06763784102839505161ffc142479b8b1a4a5c0088a070b022c9490c8bdb130a006c00c8017123e244c01b88830236167469793d9179220fc6b682cf0a4a324445f88db1246440422785431a3e13ec3cd881c8e73163494b8011140e2f6c5929219130a006c00c8017123e244c01b83f90e723b5c44185810c920d3469793d90b3a0f241f18d6d0a4a0f046488403080a051446390350a86497239ccbdb164a163494b873924fe0fe492984db130a00443668a070c7e3c1c21b86d70cf244e2783c58d252e0044503858117b62c9490c8f071ada0de439c927f07f2494c4c286cd0c7e167c00d8019002e009448f80370b52082a783c3f9133a265478347398b1a4a5c00c801b002e2f6c7af89411ada100c202858d252e006c00c8017004a004450385870e723e2e5f38c5d10391ce62c692971ada006c00c8017004a2f6c5929219070600445038587130a247c4898037103a1c443898b7716162cd407887389ebf0fe44ce899506d23d7a2c6cbdb0036006400b899d132a3e2c2c64f958a4e46646484f418b0e1a3c73885b108a613ea2c6c01b0032005c01b8913123e2c9490c8bdb0b1a3b5c79dc3830d9516362c68b2524322f6c43e899d003600644ca80171f2a34ec7a086cd164a48645ed887d10963ee41c19011140e2f5c79d458d9e821b34592921917b621f4425801b0032005c48f8913006e0de42038fe317ce0c6c5998d451fde1f0c3e787330e6e1cec8088a070b1a2f5c88182210b1e3a0a808c8990cc6003c424880d079243e27f7cb2524322f6c43e88569fc7288c5ed8407164a486443e8d3a9f732c9490c8bdb10fa006400d8017008e26543bd8d3b0ea53d06592921917b621f47a0801b0032005c4ce8995186a21647cac963135d3e2e1fc840720393d765928b6324313d0633c86851e7f121c93f4f3ba4fe3c8e42c8f0f8cf2121a0eacdef1e16075436b4ec78af61e3c2764c5d8032006c00b8047132a31e43aa86b50eea1c244a74b259e1e31747ca927f0032006c00b804700823c8c4ac8edd0d9a3b1c3048b251bc13b1e00c801b002e011c0208f2312b21e2c7634f0f9e4625643c580190036005c02380411e1d2c968ad929700222c945034f238032006c00b8f230eee01ac5038821129e43cc2c08473130a459a791c0190036005c410894f08e626147918a070b02207c8b38ed69e47006400d8017008e26543aa806a9e3b01dc2cb4f0f8bfa3b1a779c64919c13b363bb8eea98bb006400d80171de631741cb8ecd1bc2036c5ed8381008e0104787927f1e3a01ac7918edd0bfa1b0c2e14f239d52256467b93909e3b006400d8017008e26543bb87549e1f006400d80171d9a)) (q (ReplayFast.packedGroup 6 0x16740208a34a0af1af47575051947a3b2456a50459d9228aa81cca99147a29bc56a9039150941060ab83c6a07f19fc6dd503194f23b4c5144f4b95323d2c547501da15e12347bb4a25944a11cc57e436782560d9a808c6b9073210841b181bf24bd3fee2c08ac09fdf29842c38a629fd72b845438a9b1fc7399c52c4fb99482289c01a8a5e9f6b026404b87f89f2f42bc7bb8ec309193e4e01a8a2a9f172a342008a789f0b2b345598a9110fe3052065c0cb008d3dde4798e1722713d7e43481c110cd3d766fd8a7c9e7f28ac522803515113c267848ac09e4717f43be84ab1f1a3c3e2af88089e0f27d44dc80889daf03948a44ec794a61ec45274eb18c0a1c12754c713103a07d43a04e9fa0a23fe46bccd79001d0eee1dd84e89d0307043604e7f85ae0c62267c4cf25ed385e3578e169cb7157c3604e1b87f221a270bc6b1001d37862ad81bf001d216e3bd89b30492385c1cb8395147e216c1b480e515e61d543a88489134204340db81bf157a17842db85871c35216e6f08e1715360e5c57982490ef61d543a880ff0c5e366c42d8a869c3748fc565485b86d6216a70bc2490ef6396a6f0c77b04921d5425887511342323c01089b31bc22b82706c395254d378657787091bc22a1c6fdcd811d1137866cd8369036e09ba6e7c0211d3d1ff648080ea8ff71ff43fd8705036a1bea6bac7dd0fbe003a6b6d1f51e1934a68c7833f002a0d0c19083df210d26ae1bf82130ec21c1c392918f067e1494236881b1355342e0d981b106d107de04c81f69a0b1e3c1434ce78fda386a669c86710d2361c0e0800e98bb0f848ba4bf5883a34a25f3c099013610c25edc3350b4510ce1e283bf037210ca0b8cf8502e12d862128423001d2d1635f800e8bcf0c6c2f34b0396062d140234b479b9e2d82591c8731eed28b615983c4832743a466391e30f4e1ea400792f1268a2d147cb8193239d26963888eb0908b12c4421c5c30d5220262e38e810b85177e81f8ab91476177c55447f183621bf237cc7f128311bbe3b982659c2206220aad2a1147617ac55440958c922aba049c5cb0b8a12ac3094091838235d2023c091012a024c0074045808e2bd45798a9b008a273c56b40478fb21dec023880d062a0c5c40587a90f4e14a42a68079001e410c3a78c5f23f649046ff8264808f26cc538877b0fb22bcc3778a9b0f521e9c64790430e9e050c113824308c2011c007815500ee317c0b0884306360de41e083f9069d05563bd86ef0fb21ea43d390430e9e090c6478143001e055411389b314e22bcc54d837900f2478c6c68a8682ab1184023807500e605548fd8c5f0cd221145a346ef808a2272295c169261904263ec880f0a521e9a022c77b0fb228b45798bdb008a04242bc880e82132bcc5168bdb008a1dec64787d9101e1bd43758573001e056470b4045936629c444c877b10120c5c18a80450dde1be4084807903b6077c0078a3f1892383455e8acb0b0e17840778d050b6d042618a877b0fb2410c3a782770f4e14ac282814309de003c25a81b10b89011618a83170fb22c8c03c80451bf6003a022c7d90ef61d4404c83170fb22c8c9788acb00f20c5418489b314e22a6c1bc8af50ef6090c13b8e5d0f4e2a1c296852b0a0a01140b0874f0212173437e84ef134a12d2084c04501322f9c08480cb019a046a5f3c489157a12d42c384ef0c0a41a42db4b23862e1dec3ec807517ce2c8c3d34be7862a003c70680750ef6385a5edc77b0fb22f6c18a8be722ca003a5f4c57910152f9e5ed83170ef61f643d3880b0a522c8e5918eea97b71dec5d3c7d9101928b65168f36964747d48fd4a2d90e62bcc3ec877b0f521e9c40581270a524df433588492482317c82149b384921dec82149af8c922b1a4d0c7e50fc6003a307c7010dfe15ec307451b8d1e2b2222cc4a91c8d07e61d783ad0c4207e422c851b058a05224ceca2f14922a7401a8ab2930b1dec129495990aa2bca143d291050d253e53b832314c125063f08f62927b224c355886c923f18140298ec69227365c424479b83fa094a39cc779174d1ba654d801115191b3659a8f51089a168235ac0531d6a041c68581b51cfd114696586bf0d7a1142315c03b007a32c44da42f190aa0bc442c45c98bb21b5a2d7c00f0d5e41122c6c5810d1e46b22b3c68f0b611476538895f14c1136e80f84e714b91236214800e85bb360440e4257951a3fec525424d99ce2aca105cfa310d2157c43541f7813610ca020c4731459006e0298566803319fc76240178d56095a007c017252e003c6698be6802f003c5f381f71d522c9490c80190036005c0238041041621ec366824d0d6a0b744a7876b04261c2439284650aca2da44ac420b84163b5c12686b50f622c8c16ec00f17ce006400d8017008e1dc416e420b84161ad4126c00f17ce006400d8017008e1f6412643eb867e0cec0be82cf07d5082e246885707f2082c0fb8ea9164a486400b801b00320e1c4ce89950ed61c2410984db0ad1123600c801b002e003c5f380470f860932007c01b0032005c4ce899508a226bc4b1800e806f14742ce400f964a48645ed8025252e21f442c8857091a3c3c93f800f0e6a44fa007c731004a2c9400b8019003648645ed929710fa216442b8bdf13661234787927f17ae24f400787d1123e00dc34c8b0b0d9a0104489858d12b2) (ReplayFast.packedGroup 6 0x2a0c5398d39150e47f41c180830d923c1c865876514fa1c1c3958da121a5432e41190caa1a71d9412d897713ea26e453e91610e0e08bc3928b0b0a4a26ac857846d01ba48723fed2b7165905ee0bd87fc9e0f2d7c5418a731a722a1c8fe838301061b242bf85d32196208c53e87070eba2e143838da120b620741908f07219b1f448634f0792ee27d47838d1111ea08e46c950cb950e25dc4fa89b9150a320c79d8d2f1ee643266d0840918952cb63dd80ab165936862058da0a18f102442b4e4d9c9a2a1269cc08314b63b0c70b886b218e219a5afc08314b634e444888511c2e21ac5af90c788521f9c9024d399a72296c40f8a850c9229e4035894d0c7a020c44d8777218e0e643038836a18f1ddc44d882100aa41bc76e86030af641ac25486fb177206d49024d39903e2a145438a731a72320a361c39909a618040838eab00d6171c75a855b03821b0a4f7c6790b8227ba862c6b7240933a634590c30dad020e6748082a167019408d4ce994f6194ca39408394f6296c5428823103e29f454185e50106290c8b0876b070e42b473c865512970e1c3b590af12ee27d44dc8be71296036c2368473215e42b44bb89f5137233a482d908699d30b3c164833b08d6013a4a5c38712960d0c167908697cf0e1c3b5872526063afc1678e3281072a1453d881f150617944118a7d01062a1c0088a790b0218fc4c4859f01b628a46c18a7521661e3c029844514ed020e542881f1506020c29ec38314e5020e542881f14f6096c4118a7d12ee27d44dc8a73010614f453b8be7072a28a4877896c97cf2a1440f8a8310f633a229ec81f150629ec42585e5104629f485984730b3a3bec31e863f145229e41ca810724460d945f3853ca16729cc12d8a7b12ee27d44dc8a7512da28a419cc3950bfe1ad2041ca83102e206c9a3851f010642b48ab8d170eba29d45148e5914fd020e9a3858510362a0c43d825b0bca25dc4fa89b9042a08340418f511d9e240c64886510b4a0ce49af80eb24460fe47a98440a1630cd440e50af8642035419f50ad902e206c2b450ab911a3fe62d78ff920f7385c435504b94e64004543801114f2207c542888514f63a9c53b8587104229f44b887070e1229fc9918a80a00334e440f91fc908745ec7d182e31aa5130e2fb884289831304261859c8def00a437b43f18ba60fc2003cefd000d26a643e8c089007134c4014531909614c2001c0031351213e014884e97c30d145f04dc78042371a7fbd01727353a162f48e8498bb0e0462e472d80221cb200cc87f00313fce2e7916a97e31fac5b7416782c22fc20adc7eb0f4d011e0ad804682c30584023410b8216011a06fc167008d02c60588046803f007c06f416b803e05aa0b6c01f02d9007600e816a821f00740874113803a044a69fca571a7e2aaa7c2ca31069a28f27abcc6f15193bee2f68ff69d3b18fc92d4e858b024002728c6911c7b03cc6764df995922b5433d8aba9be337e457a4dd58b022a32592c451277e2c926e9cad51532074c51e4dcf82ae52722d7cff9085216ba3f9c89110d621a43f98e169b63101c5454d6d9d3a2b5a667d0031ad912de2e285cb0bee12da62cc57f0ba62f62625c65b07c223e4463874711c63e540eb4b238712375462e49e388f63fca437c00f0fda2dba41dc5f7189520ce40d88318bca167a308c5d905e218420bcc17903021722404c3e71be1200e083839900b2475c9a446b18e0e2d9a1bac3750d951abe4b28421112221ac43486b10d5e395a37bc6230c4205cc2278b2089a70e643008eb5160e1bdc4f184d28def180458384b31d6a070441a435f8c5e03fc708835f24ed134e95285c1085d0b8e0e0862e85731cc40354295959e3d5c56b428d83a21b6a145c9a10ea509f68b78a2707022972123ca65044738f453040c780d61dfc111829518320044171806b0efe018c13e800f018e207c0088e85028a091a063c77f0736181c6e486a302863a14319907b018e1bdc09e427d80c64d04008806304e20b8c40f8011276a4c946a784d31f0a38ec3d89314848f4ed46a790c48447018c035801105c6207c3e193411342088c12342718c0204148c54247a76a09fc99242238736080e0818bba81933c8c608406380d6018c12380c91f1a49bc35b89a0819301ac031894d0efe032418a88030192015c138827d062a004417183170572091c10140c980ae091c03580630efe0a3406480211ba62e4435b801105c620cc7ef85c4819301ac11185f90d422fec418886f0191088e00882e3103e088a123c06b00c625343bf8243048e200a138c06b00c625343bf831504e20a2c121880380d60044171881f1b623124952883b101109c600882e300d6018c3bf881f04e247cc4018837107717e4111d3b51075018e035877f00220b8c40f8b2300ae018c1cb8249209631646e782d70445018e6a78efb1af6018c667946080c729748b78062964701ac00882e3103e394485593b50c0625345918d4f1df60dac43c8062a157207c728806b0efe0044171883b0c06226c2bd8837129a42ac3e1827ea1571d4413a88129ca300441718e509b6300746d8800f250a38448554db18d6e36c2855c143265d36c600f80991b61018e0318a72a12712c43a7428190d6304c1409085884a003a840c6ab10cd41fe86e8c82a0df28a453a8a43006a29f2834d4531d92))) (q (q (ReplayFast.packedGroup 6 0x290c4d98a5a80cb0194038877914fd01c603280710f1e290a038cb5f00ca1cc445d8a7903362a0c1c38269068a020c3c2824b150e40f403890d3050b1a54205885880e301943ad819b16be2a0c1c3878514fa1c1c12d91610e4a149439888bb14f209a41a2808304962a1c81e807112ee27d44dc828f07d6206c18f832108da229c14289270d2a36ec42c84fb1ce10a3e5af80650f0a20e4412426980ca2d7c54183870eb6296c6bd8b3d046232c40d4825b13721e1453e91610e0e48b49738d93067601c41348549086a3cd20cdc28f033629fa147c77900c9066e0cd8b5f051e47f4543428f96be019439888bb14f21604147419b96be0f8c541406596be2a0c0cd806507c72a141bec88314e50a3e41190eb179a29f2143c7d128ee4b9a0cdc19b150a01960328a7706fa29fc4118a7d0e0e4d1c4b8872a83372d7c41c882503360df453f80650d920a1c53b8a7316be2a0c1c190ca850f019453b801114f2210c0328a77002229e42c3819b06fa29fc38389710497224c69c419b80ca29dc1be8a7f16be2a0c53d85d904962a1c0088a790cf626240cd424b96be2a0c53d8083068a1a14178828e80cb2d7c541837d14fe0194543824b14f621ec539828710462a14a328c82850f0df453f80650496020c1a28d4f14e629ec25f8a7d050e17fc5148b5f15060d144bb89f5137235ec9f4896c850f2d7c541837d14fe0194543824b010629cc53d8e29150245f453c83451a9e26a43e18d7b0f5243a45998d4527d2258411380e514860a1c2e282f32189092e1be8a7f00ca2a1c5af8a830bee092c1a291fd1a9e38ec33c84dc8497296c2bd837d14fe01945438b5f23fa29cc12586790d421ab423c8a791aea0f8c5af84d5a3ce20921f1c82321822a12125c5f706fa29fc0328a8716be2a0c7aa85c30b8a3ad424484a3021a28a4085920504960f8c3ae876514fa290c411821b062a2a1414484d516450f8e64a93ef150101961f180650d56170c2e29115111a2a14439801114f21266a28834c80cb004453c849913122d7c541840d14f61604542864312ee27d44dc80650b3d2626041834514f62d7c541897713ea20e44118d7b14fa10341b985810c7e16742cf8b7908ea0374743449996be262454143e3802229e42e685f70bfe29ec514863f18ed0df61f1849914f6130c2ff837d150e004481844c3982212ac7878b1686fb0f8c24c84c3182212ac3aa82270f8617fc0418b5f150628a41be88550cf2024c0728cb0898729ec5af8a8310f6250454344998956130a1f1c49907c5228686a859d1e2a4222421cb5f150625dc4fa89b914fa208c54285d322a912661a28b5f150629cc24c8a7d104635ec54288831906192453c80111141126653b8b5f15061264542884310e626248fe8a8716724412421cb5f15060d146bd89790e122a0445080111d1a210c53c874f111a12249678a7a91432d7c5418a7306f20d145438d4f1c1e09fa24ccb5f150629dc5398379068a25dc4fa89b91072220c697915900222a1c6a78f07114243246d1827f1c76384c08a88af192223a486d8498a2b32d7c541888314ee174c4bb89f5137229e48aac64921650f8e53b83e3150a1cae04188990e5543ae0418a5b215644121f1ca770106296c8758a7307c62a1c00890c114f10f8e5398a5b010643ac5af8a830706384c62c8da122aa34bc364897713ea26e420488a507c6312c41f515592ee27d44dc86caa2a306a442c50eb96be2a0c439887521d62a1a8a7c3f90c59412e2ab8e8096bf29cc40f8a8516be453c44d904b1a72321c543504b94e6207c5428b5f2096320a8a7ca7b103e2a145af914f28e907f60fe821e9fc3042c0868b9096bf29cc40f8a851fc20d145af4fe18c9229e40088a8712ee27d44dc8a5b1a9e3f82590c601100516be2d787f281af1d843dd8c3d0f7a035c8248b20a29f22149c1514b8f7a1a147f68da1118d450e3838f128337066c5425135841a42b482d51059502208c53e8709111a44141a28d38a20b004453c90fd8b023c4a147c5d312ee27d452d8d7b051d43e63c78d84a1e71e1440550eb9946385c609921b10d543968898a2896733e5c3ed8b3926ba3d7c21550e18a4e39da86dc54b05ca231a0cdc9770b0218fc2cf883f02fa167429289f5059e324446d8623016a053c0cd86d69f7f160474a4f07950a2a0c514837d0b4e4f744fa89b910ea33b434c86971e0e2c2c20b8cdb05de215a783ca83145225dc4fa8fbf1e0e29f2864c875080e0b2a7dfc57f0ba640347098fbea01b197406c4f07950628a41be85a727ba0d144bb89f51372208c5428d7b1c264d7c67683e707d21a6434b8b2b21f9384e32d852519350abe15e87b9150243a466782ae8e572d7c54180830d9225dc4fa89b914e634e454391fd07061cac4118a851906197462c90c91e75252e69787b71922229488388568e5729f43958a7f14b62d7c5418a731a722a1c8fe83830b4e020c4a5824913661dec6478f450eaa2a0407f92050f8612243848d0b1e0e4d1c41285d3204244fc33c868f066a29e42d088570cc6384c9ad860e9e0f2a1c53e8a810e1229f4541902122ae209433c868f14ea29e42bd900c929729f453985a712ee27d44dc8a4322c23c1ca2883dd07be4d1c2e990af20b6252c84385270b393c1e3b5834320ca1c9429280dd0b3631a44a5472b96be) (ReplayFast.packedGroup 6 0xe641289499266a003c44186df0af618140ee84ed026220e47a6863d0dfa06ec06546dfa932220c5e244d7844a1de441c8c6b29324d5444284d708524d4226bc9a113f61d4a145c28b27ce0d8a145c77919aa0a2c1b4825102ce003a145c359083e0a2a1e1d369019e20e4112846b1d8e1de424484d70dbe15ec608933518d610bc1b482510e9a003c405880f11260c6499282d105b231b40b083c298db52641f08c6d0f623bd45404c6da93227444c78a0d28221b2a635c83918224cd4302857b0ef231b420f8c6a98db26848f0800e98d7526444181dd038210a437e863d28f9304644d83991ef51b7e06783bb25561de49aa86df07320d8c5cb862f083e2d7a36fd3551072304226bd36928c2135c36f4c11a66a4b3c6658011264a1e9481046df87764aac8b8935489af089402a9461107215ec26b86df266a315c301889b001e41d40da92df09091b7e33c857b0912033c1dd92ab10721de42f086df101621cc449932510b216c41fc858706d2332c12886a7001d135e2bd822500aa518424483bb255620e4235877909ae4cd436f880b101e21cc449830929324c942f0857f0b6e408480680ed0d2e384c3fe8409088e110408b883d0b3d1b7e06788390f861f843a693250bb71b7c1b444d78af6180c44d8c6a819f0eec9558839044a1de426b848909521294067946100aa2edc60893350bb6315c301857b11363784635d40920e9176e07292ab10724d5447885db2322332c33d85870b65304607285e12275033e0818b91019d135e1dd82250ef2135c08180550e9e1f0c3f08839264a03949558c111dba159499a93c907ea119464d91630c7a4fac6654c1190724c94493d49910f21e9442a44d79342391a1ddc779095633541dd810d124d0eee41c82250ef212ac79e805528c2172c2e386790b9a17dc2fe9355266a220432986d30ac6036c1dd4225844a2dfc95542259e8a1f8441c93250f86135c0cc822529320e5c99a8883072a51842f08c830a4e215c42a83f908121a5c64c87fd01ca32ba26bc225072e09249158779001e268418a880f101a49bc2bd889d0d82493a112c24924561de46d78bbb037a003c4d082f7044a135c88d4bfb90ea215c42a83f90cf23c24983941117ef059483390030c6d18c68ce863097cb1adc359800e972f3dac4429498967f1ddc4478ca30fc23cb45df880b085215447134b23a6aa417c99249898aba202a4b3d38518d5122e4138967091601ac4c48a9110724c941bd887910aa19e475a8f08962f4d049ce888f0d85122e2e686070c021824035848a9313223c0358ffb15b22b6c808924716bd259e41c933500d63fec56c8adb097a2de24b0c0111c56031c73d8b5e92bb3f5476349279342424c085486d896212cc7f04843864a34d2404c395101109962e385c3020a0992021c4b10966010a404c107177506a62ee88750f4a4d54a228da51d5a202478581a8901320e443a883d25f506a643a85dd10aa0bc442c87fd1b4206a46d38a910f621ef44cb94b88ffb1fbc56d87bd16991fbe3dc87b113ed1e962d3868528151cae95a88812809164e3d887bd142a2cb4571453d8d3231b226ec7b108e62cfc55b448b9d16259a235c46b1e92295a235cec708d60dfc548446b9d8e1ec41bf8a94881f385c436437d8ef24a520b5c16b036e00720b5d467036e05aa0c0d1e926c102ae18b8bf681072f943e78f6080e302ac3fe406596be2a0c4bb89f51372019453a85e9010606044118a7d0ed211cc157859d0b420354293837d137227d44bb806514ea2d7c54185e9010606044118a7d08e60abc2ce8527107208543da915715021c1c1678a7f17ce1834038437d9922426c8588724855f11cc3b485e9102e1c941098215041a3b3c4598c910a4e14842d284cd01b601320c0cb5f15062a141be8a85196e11ac1a28b5f0c7a5194542864914f2060406d8a29081e29dc2ca80d500222a1c32d80831506019453a85e912ee27d44dc82af117e230c46a894709162574453448b891641348d980f4855f004454382bd0f722a0415794570f4a1f7c667935d0f5232e417d80cf06d111ae5af863d28ca2a143248a790302036c514840f14ee0044543865b01062a0c4bb89f51372296c6bd837318b2440c85d8b0b10122caa207c06528421a8488985fb0c6e2feca0685c3036e04442aa92051fbe519c3f78cb883032a143248a7916be2094541806514ea17a441e81810b0a0c842d08341067a119410283870e5e290c147c77511750606542883d16be020c541806514ea17a44bb89f51372060454086bb051e0cf440d831f0b42119c453428f96be14f45414181950a192453c863d0f4a20f432d94650106019453a897713ea26e414784670b260604207846b117e229c18f881d03e20d02235c2bd059a333c1a18d75282e0dac3d480cf24020d8a207c08316be2a0c4bb89f5137228a4207935f08d63e520c0cb5f03022a0a147cb5f1506019453a85e91a361684514881b268e444c19e837314b5020e0418a7d10462a1432e828e8303296c6bd939881072d7c541806514ea17a423984dd0302020a26ec0dd06e60c6c89385a483032d7c0328a7508e6037454185e914b616842d28581268e060453c8e4f21c910d64b087a887d70dcc18d910287c71f3c5cb428f96be483c54142698fb2092e821812718bd066e2038f3a80e3)) (q (ReplayFast.packedGroup 6 0x3b1c1168d23000242ca119c0cf10720044a4c88830bca332c321808d258a20fc1f283c9030226841bc828b0da61b5c2b181cb086e08cc007835f0a6e12cc2b087fd0e9e13c43bd86211d8e206c247423385160b7c45a87fd028a14e431240cf9072023496294990d92220c1bc9361019e190c71641819072023496285e504664aac1ed9461020a0264a4c888307764c940c08c35199619e45d684b109d50f6e41c808d258a179411992ab0332526444183790516437c0e9934d07764c94a4d8c051a12111c5b182e50ff90eee3f08b4884675264441883918764c940088ccb0c8619ec2c39361107e188c21283c91215060633f86431102369478581808353323c00740cf90720234962934d0646104439593550e6242ec0674181851637a41dd4131863642ea067c87517be2164145868b0ffa016c1ed932b13b2316a058cc8d0ff9023604692ab107202c499280cf0516526443c81311d8e11ac0c093350ede06a43648da1046601f41858409088e34245b18cf305de1f34136899700962cba119c87918b23684145823327561ff2145c7bb0f6e2b6a119c8791b42149c62c81d99a5e1ff20dcc55b0aaa18ca0c0c839026211ac058932529320a2c3bb818116be1004591889b101a0c24119418183021ddc14580cf097e023409881b92376003c01081d889af192466c44b58bae37720ecc41f0eee46ec896826f101a06dc5fe41b98eee12d43a741818eee0a2c3a7877702620234955883901624c9406784bf091212bc63a889b26aa1e9459185d71bba2d7c7158cca82630a2c7a240b1811a4aac14580cf1072004466580b107f210a42138421001e14dc59f933502621394244855b10ce224c96793548263526444185dd0b0e20e4763846b02621a442da9361033a20f422140b1907200446658bbf293221cc4498c3726a902361458839030202349928871068a4a0c6cc408d9072076408684d7011a12c40c081d9021a0da41248ec70e9610bc1b18097016212cc14580cf097e06e441c8fb102ce4d3a0ecc0b1030202342598489019e20e44cc800f06d20d8416f80e510da041c1b5875b0eee1deca3093351d8e17d402588750246132c0928fab0a42300c2b240b1830202342598489019e20e40588999001e0da41b082df01ca21b4083836b0eb61ddc3bd9461266a3b1c2fa804b10ea048c2658bdf10b2049429081d90acb05dc3fe40b19072043405884d790ee21d49aa8b9b266906e65cd882d020102c604684b1030204341b482491d8e10bc05884b3019e20e442c8679037213ac0b08ccb019619fc06686df26a906e60c0810d06d20924763836306d62f7c0cc8131a9324d84684883d0a4e04c20c0c08d09660a2c41c83f9293215940078429083e4c9443c81b90ef61d2c763846b09ae0c2c0c0883d088106e60469499107212cc2b2800f08524c9443c81b9083e070408683f909620a2c06784bf0bb609241278ec70162032c06686df26aa04041e1889c8dbf04342e285cd0332169c1a288390d923ff45cd9461266a048c07d88d502362f7c42c89390d35176e14587508acb0fe4145883905be0944213841d264a1d4426bc77b107211aca4c8879051634240c08bdf107a149c67f87fc87872e5c5af435f8cf220e400786bd26b10236145808d257e0f0c9aa85cb01220fe441c835f0eb239cc3bb899125864cd46658bb526490f0e04885cb0b8e1aa437382f7001d023614583c326aa02342e58e73087b1aa4356800e811b0a2c2728ec7019e20e41e19355127a4c94235808d266a335c85294610bea1dbca4c887900960394086810b024a1d647398227001e09b4846843d0a120d3466543c3851620e41e1808d26690f0ea4c8839051613942358ec7019e0d142f784d7264a0f0c2e58e731b3113963bd82490ea5135e06785ef2932221414588391d8e11ac1e185cb1ce619e45f28da505e23ab442c8ccb0816190c78587fc878703940838eb928c10eee17887fc8517268414592ab021a0f0c9aa86ad0b9620e43f0932507764cd44d0828b255604343e1874d0bb50f0e41c87e1264a0eec99a887513420a2c955810d0f86351c6658bad0e9a258c42b43bb93420a2c955810d17364f2c9aa428b90721f8499283bb26860a2a1ddc8390fc24c943e1892685170eec41c87e1264a169c4d087c3019e253425f80590516040c303839903ba05021ddc8390fc24c942d389a10f864cd443a8bfb0f6226ec42b895f10aa4d541fc8ccb0cf22fdc4ed428b9d8e12fca30803512ba41bc7158f0910a9033e9b480cf044b1f8c22c40cfa6d20eec95582250ef220e406784a50e9e1f0c3f093250516249c76e8c1100a90a2e41c84a50ef21d3c3f093250f8606241dd92ab266a0f0ca3084d726aa15ec302828b09ca11946b58c9b0c7a1924a458cca89af21d4666428b907212943bc874f0fc24c9443a828a878720e425287790e9e1f8499283bb25561f0c112811500aa26ec9aa856508ca41c2067d3690ef20f0c06789a1190a003a067c225019e0154a3083bb255620e426b86df266a17845e2856508ca2f2a5e2c8390e560a2a36fcedd16be2e5c9aa44d78ef2335420f8166851706641dd92ab107208942358ec705164c943f08e4685174d84293883d293220e49a78ec508021a5c684813188820c2c3fe40cf819e0a2c3bc8cd51072089426b836306d2) (ReplayFast.packedGroup 6 0x13641c808d266a17a40e380b110724c940268081011a4cd4a4c88830236076420590c316c6451c42c837b0d2a1a2c665935501ae51848898fbb088611cc41e859c81af02c40408839264a023499a949903b2102c5b1837b0f7a046c4419147071e342406b41d98236526441c808d266a220c0589325219a12fc040863126220f8c14581d8838f02c441c9325009a12fc040808d266a18c4a4c888302364c4460d828b255617742499005103a3dcca568ea9039a4cec64a8da1244a377c58580bd11ee2cd427e846908b502c625f8839011a4cd4a4c88830161013641c804d038d07363a082ef0e7901360409311023620e40469335097e18c4a4c8883009a4cdc60d828b07c60eec86681cd107e0b3c1f287fd00f6102c21b885901ae19e498e94611ffa4d520e6d4991072023499a8883107a073436492fa839b20e40469335023612fc040863126225264441804d07c60a1c665883d219a0eec99b85a726aa444ca30838f039a4b6c4688071881633fa026c4bf010220e404693350c625264441811b2622306c95585dd0926161c2c4858b19960044a569337185e1d0499282ef06f60f8c6d087bd2296340459688cb09920f9445b883f009a0e3c03841c7a64a00440e344b5a22a170a1ddd4991072023499a8883097e020431892c506f2206c08d93110516526c1f18e29220642ec68482cb16990a1ea4c88830516193c30b82f110b2102c3fe41cd9072023499a85f5293220f444184bf010218c496d931102364cdc60d83e310aa1f1499888590f7a102c06b8071039a05fc5d741c78b02332a06bc11b097e020441c808d266a18c4988949911060e3c1f193370bea306c1458a1515b62cac59682871206102c0e388590972111a046c3bb01ae20e4962949907c20232115c88f0902415c59240d78102122c239949902360204245875f01ae4aac300883907764b141158ccb26221c941098ec726824e749aa888f22fa4c921ddc4b50775131e03a85790a66418a25ac22b01ae4aaca4c85f926aa221483f43bb81ae4aac25f83bb162e200a1ddc83904560eec66540d79072035c665822b810201aa06bc83901ae4b1408d849301024c4411590791d8d08ae11593550b0e20e406b92c50236124c9a08d9f28c108ae41c811b092612d4342867b1c59035e2e8811b010220e406b822b0ebe122ca3080c71996036c26b422b81ae046c2498839098e08ac9aa84cd264a1e9406384b5199513365cb8b5f0236124c41c8011111e10846658df7096908ae3d88a1513b21ef406b83970236526460d828b10724d04a3083811c82339411544c781ae0e5c2e8811b0926169ca4c80811072122ca30838109ba4d54035889701b6332c686856704572d7c357932481af046c25f8081262220e4763846b1746131c01e822b099a518406b8adb0a7213749aa9339264a00446658587103a0c745af85658902385c35c44dd823602049888839231a332c00884dc8a73046c0409311111e13761bd8c2e81af52641f0811b18361ec41098a1501ad133604085a70916020441c806b112e35cc26e44c7810212fc5d1811b09264c443a0448f98fe2d7a1d3c971258905f60be8d508163004405841798cf6190c41f82cf02f1067635e8b4482f317642c385b502f21724368881d0c46067405e8c91074e4ae221bc7b91b76451c82c8c9487b70204988811b266e306c14587fd0b264b8c56d425f8c9e37b208dc081131902c69b485e9107202049888ccb069a160408d83331039020641c825f0fc24c949a18080811b139ca304081816220e404692c504be1f8499287c301024cd458c83c39c562d7a058c839011a4b1412f87e1264a26840cc87c30516332c42a88570d26105c05843bba8c217ac87a425f9072020499a808d258a097c99287772932526c263435f86e2339212fc83901024cd43bb888f1016097c9aa83c3111e0a042a88cd284bf20e4040933504771ddc44780cf901a34dc0c04081819e20e404093250fc252649aa88390022332c11988830c924d82119c893045b361c0c0ce1710cd0206a4c8883107202349628379293634240404171861e111a040c08d29365264441828b17be020403d807d0ff90206046949b2932220c41c92c506f205c4165808082e30234a4d8b630f8652644418bdf051605c43fe8da125563d8c2f4936882e30234a4d8b630f861f340b893691ec6174c9554171897e4daa040c28b2932220c0678c1b165624b48ae88e5192224d446d8839011a4b1461a867929362f7c5b1935506f205c4042808121761f3417782e510360c8c193832515b6348c2208447164e053c072883d03ae046407792ab0d362fbc3139369089e1da42664171907202349629499110630d433c949b17be033c9aa83790e62306c14587fd1b42430c0d591032556111c6918327064a05c47fa936882e300f46488b2b118a2c9c496823b22ba1dbc12f84cb089a1332067d499110620e404692c506f20a2c067818102e24c94a4d8c3b1bd230d46848b6317be4aac33c87fd05be0bbc0078d230966357a0b8c0cf074a20e4a4c85e511060a2c0088ccb0c8620fc36882cf07ca08b4955867b0b0e452436b8623000205c2116c28b1072004466582330d025264441808d258a1794321883f07ca19f43fe8081019e06044d083c90cf2482c51184b310e20fe4368874f0ef6)))) (q (q (q (ReplayFast.packedGroup 6 0x1a444108ae10eee20dc1b580ed103e2bd41ce839914e22a6c18d94c28d232ba40768a5910422b840b48c648c4f03b430388210739154e0828b9a898f1ea43d685590a2104d61df8d5d08660c043a8412d877e107c20e800e81db1e2c44d857b1e3a03b4301878b113620dc2bd812d20d61bec09a81dd1cbe315c007412d8c4e180c3c5889b106e03b41cc857b103e02344108bbd1b8e11740358edd032a04b409a85c70e06131c2a9880a8c4f03b4301878b113620dc2bd881f232a41d409a87050e06156c78e86911772003c35386268d231e2c44d857b0c0620dc0769075026a1c1478e881f00d6189e33a80730b2d131e33c86c71bfe202c7f587c31a9e2172242c09b012e1b1a076c57b11361e2c30180551dba13bc22e84c710421212074c0ed01d22c3230bc8692372219a2abca8d0c862a6224fca9313aa28444c98a6929420dd216ec5570f5d02be5bd849e80c717e486e860100c638ac5af80af05ba28cc526901710420e141eb8d15260902be86e80631c562d7c41c8d6d1c7e39ec43b8a33149a2dac410930480c74374057863d00c5176e3bf8b510fb231245f28159001d018e3bf8821191e31240318be5001e1f640ac42dd8bf24374057894d107235b443b82dd21b9175e3ec87a88b9311b439245b58e36209c729875d008a2ba22d7c3e7059a41922c9c285118e441c81b45898cf61a14374456780222a6a2b2c493151114e669691c3101d13f69fa883e89bb17cc33d9149022e1722266c5811d11043e25583570ee63c8c3aa909d0402133426e8ff50b96301c08781bd12824dfc73d83c700c9137626687730eaa42741008c5506ae3c8c0ce8e110dde2f9417186ad03764dfc73d83c7206229ea266cc230bfe133226bcc230bfe12ac266c3570ee604142e1855f253512e6433886908460672240c63f11290206446808088d7385c03042dd9cf60f0a144c21d05110236410808c8477193c45f422d984e01320fcc7e91c2d023604687e103f2013471841f98fb602320e3c30527d90236448822d16be0234008884b0476071c40f8ea71c6221a44338d8107ae0fe433c82dd0e0e27544c98a1115864ba40fc42dd90960b720e3c891045a35ec0e3831d16bd0f6e4338e991c2d0a1e9578f5f1d32003a046c891011a0a1c2138e1710ce023414383a7884e10a41b8c7e7001d0a1e4488bdd050e224404685af2622071c4258f5c838f22442b2408d811a0e9c11987e722a5023640f8adf00222b0404688911d4e082c5598687146a4e740e38777177e0b8c79641c7949e2d7c5488a6706da0f6c56c408d8902023444881c7084e10a470b8c13001d071e235808d0c0617e42e68821103e135c0e384cd06e212e20e3c481264617e40e38aba89af212c6c08011104e297c5318a671de6283a266c84b0bf2360430186070b9a00445188a3500821674324881f147912e66bd83f91685120642585f91b02180c30385cd0d92120454e8a2f01b63ccc4108c428903120444885af051638c2240c8210bf2212c6c086030c0e12045518ad92052299a245ccb314bd1206301860709022a948778a36890317e44258d81228611ae04684250846003c4488e171d5d02361d3808c88d346ec207408d8fe6207c0468aed05172084026408d850e0234303801105162b0c40f8ae70d0e28da1f1c0db14610a2e3878b5f109617e46fd408d8fe617e43018a9d011a0a2a1edc2311b190e9e448848120f50a2e2fc8e7c850f2244140d24920f5071e2fc8603153a0236410808c81030a0470f8e1680c34214435404d9072005c99a808100d6332c324804d00c2518424587b1284d013641c8017266a01349b4806128c21824040878b262200444478ccb106e16041cc83a680c3045402693691072005c99a878b010201840e385fd050e226c2bd8c57106e205440591cd122e1fe2143c839002e4cd4a4c8061264a21e4040806b20fd071ea4c883900c24c9443c8017266a020403581c7113641fa0e3d499107201849928879002e4cd4040806b022a01349b4907f02f71e2c2bd860302f5018608a804d26d220e400b93350f165264040888f00c222149aa857b0c063a9c0bdc815106e473472440619072005c99a808100d6332c3248c832931005e0bd81c701024c4408d8287247220e4a4c8883266e018499280111996306c00b9154838f0a2c03d807d00fe1ff200bc83900c24c942f285d326aa4aac44986ab002e415c0e3800e87570eac0074287a93220e403093250022332c14393550777190c63442ef828a40d2143c04d26d21e3c41c8061264a00446659499110615ec4498d851016385c3f3800f0c924efc9b041c7907201849928893009a4da42bd85cd0bda1c0c0ee946080c352644418827009a4da408d8081262220e4030875b11761e3c0418ccb1d8e0a148bf83da80c301349b4828726aa15eca4c888302360204988883900c23b1c235923902f6020c1ed840b21862d8c22387c3213101860e38060850f046ca4c8883219a0a2c13181d927761ff20ecc40b1bcd018608d949911064334040931118360a2c030875d15b6283499887b9228e36ec69e840b02f632443fe9059119a150c5c58bea82f74ccca4c406184b6526444180812622046c0419337219a306c14583e119064b6c79d840b0ffa231c030817a838f0e0ca4c40d7872a1ad2058c6ad1ca9) (ReplayFast.packedGroup 6 0xf5c41f8527059a0a3c648831d0159021616282cd07ae20fc293828f0056230c47f88bf11da22bc470831d042e1ec414f80c102a202140d28468872705646728a3a87232d2c1a0c31d051e0b1401583d7107e149c0b193811039095e1628875059a0f5c41f852700560a3c18e8d211eda0e1c5a590251c8908ee16282cd07ae20fc293802b051e095c11d42c58372056496a82c4827b04e409e860500b10b1618e83d7068200a4147883f0a4e05fc1c8871b0fee0b144578e4511c220743ce83ad0766069405a8716858b0c741eb8341107e05fc6b781b902b20b147e183b3034a02d43248bc702a2237c484883315e61044200839290670c741eb8341107e05fc16283b3016a3f0c0d2864902a223745e387b91ade06e41478c9d06e639ac4198a2b10720e944328a9b1eae276c4de931b13663f045458f7328c5219632983f910722b5c56889cd13663f04a1a92231ee650f2419c37314b90e4e7d883928fef0c741eb83410b2a20fa1c8c31d07ae0d0441f85950721104e6ba87a887230c7440e804d0f2a0f5c1a0883f02fe149c0148d6f03720564147839115ba27445708e4510ca0b147e18e6b13660ecc56c80b50e261c4445588ad11c223fc1a6841287230f5c41f817f0a4e00a4147831d0f7a416c45788c311c223fc14f8649191a0f5c41f831d0b2a035440e8151034a0e42209c413082a31c448843919c6e30ac4198c7084af0f5c41f864f0a4e0a3c18e825707211c5e1a6815088d30b0471b439182c620720dcc3d70fee20fc0088159135e06e448183d70fee20fc293852b11260a3c18e8383193a20745c4833d169616bc71981f1117e39143ca8b790e2a1e7402683ad07660fe41fd80b5114e27544da87e10ee211a20dcc90307ae1fdc41f85270a56224c008828f063a25ec4de8a8d103a242c0dc8a950f520a4438b839107591c5e18e852b1126240c485881d1c2e245c43441b98e2e1ee40dc491787f238dc9ae879d1529242e3ed87e1152a2de4549490387ae1fdc41f801110723d5c1eb87f7107e00440ac831d135e0e0c9c048919122277247dc6491581200e3838ab28fef056418e87f710061f8447d8ae516f200442c08ac691f7200c3f087f700220c744418a931baa2de245cc9dd13362c3244acac711062a32448c88313792206405880d0ea21d3c2b9857b1a6e2c1412948038fee14ac4498159063a0e9484083db002222044418a8d1516161c5bc881d15261c245df8803152122060088ac71572161c5bc881d15ca1c245df8add1007219c10581c113f647a23fbc52b02b20f5c18e872d11261f6c3d482911c360eb2396caeb11062a52394c7db0f5114ae0ac883927f200441eb84db9072277c41f41b99d661e740dc42578c3a38140f692fe837305241d94163859a4a24401415982b2095c1eb81b902c60e74565834d10e60b763c68729106d058e0ac8821107202344ef8c7f009a21cc3ed886907f2058a0dcc257104205640dc83d7107202344ef804d18fe21cc18e82dd0c023a7c26d933e85bb095c4108159037220e404689df18fe01344398c270fb621a41fc81c11c6e1b0414882dc8373173456587f71102192456b8ec90b3a28fc304816882b3208412b83d700220e74035877f0e5a00441ce80c716a21dfc295885b0fb23bac53881b909ce4a5c51f8f0d02b218242878b3085c7384417148818bf2181c32490fa906702140a8424b84961ea212bc83300d6095c42583d710720c741d28f4b1ede1ddc44d8881106e0dac19e89d301b629149a08a2a9103180c2fc860718c120ce12b8dd5151a3dbc12b897b137a1ec43dd87bd051e0f5c18e8e8920b61c2c38f8149053e3dfc8ec425790f2100471b829110661c6c02683d7063a22e480f834d04ae175c035425787ae20e412b8abf26823e12419cc87080230ac0ba8527063a3f0c14788331712230c4a387bf10db1e54145483387ae0c7445c883325a24d047bc483386fe3dc2416ca21011a28221afc88117310a3e147835f143231a44fc435f851e31fc1af8a09110a27e21afc28f011a288464389f8851f194c3248a09140a0a3c50c835f01b627a4813934113da399c4fc435f80d601fc03e807b00be028c02d805d07ae0c7419e834106be27a441089f7042627b43bf894d1b9227c44398b7113f10d7e035838506be27b43fec94d13e10a3e3248a050ca628241eb831d0ce627a4147857f0b2a280419e911306e627c2147c7fd13da0c741eb86490ce627a44138a050ca6282440e882d01aa0cf41a08373040a1c7c4f88a0d22260a3c500872f0ba63ba2416c31d103a01f403d805b105a237c47d815118e24bfa416c31d103a01744768803193a27e2401c71f20591ff6324847710ea209c03e807b00b60f5c18e83871f620cf471b8c2b01aa16540a8881d11c223f463847f380222722395c07700e619d2295c011073a1cac31e881f0f1a2bd439687f30c0e1824300852a8fe7004440f8af51c560e743c6872d091e43ec2fc93b48f4b25340354753872a2eda395c0110c7a208457988231aaa2bd2377c39d14b20e1c57946e9866620ca373cb9d01951b7e4e78a9a8da31a0474e46b58e1a4172357c10706d20944007869b8bf602c221bc7b7086d15d62ba847d09dd0e761ce86919536207c57a93b51ada320a313c5390f5104960e9838b02490e7652c889b0c4e)) (q (ReplayFast.packedGroup 6 0xf45f5887312b6307499b89d1104627844de82b9806232341c18c870b5e4f92159c81f113627844de90a31399099e3838fae83db099c4e48587007600fc0f689dd0b7609c6347867b005602344e642678572095e4ee81ed807600fc68341859b2627420abc5a70ba2469a09fc5d314c104260188ced01e2316442c82f10692401a07fc5d30bd22a7207ec2b3055605840ab850500f1032604b8099025a10ca050c51b157501f60ac8b5e80371dfc775881f00fa2534015877f003602848218227019238ac8ee80fd234628ac5458f5719e903f65308a270d0e298a064cb5f1a9e05649cb40a1896212cc5a8800f129a207c03e877f0fb2410c12191d11736028471586b70bb650b421692ef030a19da050c81f23a22e6c9da87d90192277c6da80a10b8a20ac053d1c90f4d028640f91b90376032c5a3848e8037122403e8b510efe0e6c00d87d90ea2090c9a080a1250a180413881050b8a06d40a082770f4e04248fd40a1903e00ac75180a101462a2c64f8a8e814705646438b5f1c564372050d3e30a61006e25287d900a60e6c304877f16a221bc65e8dd1103e20843a8824301fa04fc5a387a707ea1ea400d86ed22d101fe7518abb1bf23f1203ec77f0fd6223c30b407b8c4213c40ad405f93be320a02ec19d2591016e32d8e768063028450c80a3006201ac502403184ce2874324805b006233d4500405b8142286407f89ed13d2016c9a08a0880b700c450080a11432028c0358a0504ae029c8c04031814228641c8803106d627e412b81ec8063028450c80a300d628140188a090c7e27e440f8d8f143900c601880a111362862018c0a1143201ec03e805d00fe016c02f80a301fe27b46de882113fa27dc0358a05053e28242fc8030853f18fc6c142578142095c50c40a381422864051825784ce28741a089f8814703fc4f680a114321ff44fc825704ce2874051840706da3092133c0a105b9095e51080a1143203fc4f6877f0477223c0e7c7e10c2d02960ee8704814302940e78a090476288405089f104ce0a3c4fa89f90796095a0e7c88713f102964fc80a51412073c23b80a3014e179414f41cf8142073c4f840a593f202844f880a51442073e20381ce814b27e40528a1d04ce10547bb428f912608cc6c387e708d5029605089f104ce029405184471cba0fe420389f51442224c6c3907a847721f44fc41cf84ce073a023c04700f1028613380a5014627e41d9823b088e0fe414780ff13da0284051836106d20e5421f428f80f601f402e807f00b6017c07f89ed0492337411389f904ce0ecc11d81ed143a0f5c413882313ee4b9c3e1828f09531e3c2bd84d488d30d843a9836887670f5c4fc887310fa220c5108f97143908ee11d83b307ae27e413380ff13da041c34d8ffd0d561aa4510800f10fa310420ac3f9039d0f5e07f89ed14120f5c2e685f30bde17644f489fd01ae28021ebc9f9110e099c07f89ed014a02840518e8f07ae280422383f92446105221fc0e52561105688c89e887af19ec3428476876717b44f4439d84924472147c9fd0ed23e0a133c38313f103fe03d807d00ba01fc02d805f01fe33741338a190eca096c1478a1d13f20e34411900e851f099c50c83b304ce28641c3828e853f18fc36e426784ce0e42147c1ed13f1099e4fc834106fe07b61f092da81ff017403f805f00fa016c03d8267169a0a7c50c8387073a28743d88a0d0ee20a3c4fa80ff0ede27f40f68e470f8626843f08a2110ea2d8c42a83f90cf20f5c84a8a0487af19e4347867f14023fd450441ed851e27d424484a9094a12ac50085d31f8a19e41eb8a05076607b21ebc4eb247e2e4406f41ed869a0f844fc40ff84ce1dc405280a104da089c3aa91e901fe12243e189a10fc2288443a88550cf207b44fe84a5095613ac500868f14090ece44189f8873b0a7c50c838700ba01fc02f807d00b601ec41189f704261dac797429f853e0e4640f8a1c853f017403f805f00fa016c03d8267053e2d321a0c88510f220b214fc07f00fa01ec02f805b10421fba133c5d706820a7c12d807f00fa01ec02f805b00ba0e4413389f687231f643978eeb1612133c29c4267853e410c1138213014a0284133837f13f10d0612d89c70bad0b7640f8a18858b1f643d4880d024e0bcc18c429f8eb61dc43bb90ed1431095e05280a307f610fa11dc5d3140107b62f480a1014e132a0dcc085150d05d669386d68183179456b40ad815a193c32688c2815b20fc1f287bb118500ae01586910c0602b2015c8210d2200ac55e85f9015b1a441ce889b05b900ae0b48691073a4d048388a3e800700ac46189471922081c76780d5103a000c7c8408582b206e40428af3015a0f5c18e86ef067a0b1452c82071dc234844f2802b051e4b5454d883f0a4e05fc72280c10e2a4de2056c1b902b20214579825b015a4b54a2d8340815b06e40ac92d5037202140ac8af307ae20fca2d8b4a810b06e40ac92d5015a096c6468084815b02b41eb815903724b5441f8e6b04ae0e42042c15903724b541eb883f0a4e0b14166802b051e0c74457816311c220740ba8415080226f411d808500122c720bac3d7107e0b1471b8c2b03da187404240ad82b206e496a83d7107e149c16282cd00560a3c18e89dd152e100471b8c2b03da05d44618c91128e02b4166871f0f3a1efa060c2c50056) (ReplayFast.packedGroup 6 0xaba0cdc0390062066a47cc03900624552074c039006203a221bc031086d234601c80312251164e01c80310b25228601880391141233e01880391895232e0188be6919300c401c90da918f00e40188c308def00e401886f686eb00c401c8374918700e401890b2918300e4018894a8d9b00e436648bf8062381a45ec03100723e42458c039006226aa457c03900622a9a456c031007234a2427c0390062213a455c03100723cea453c03100723d02452c039006222f2448c0390062421a24ac03900621252352c03100721a92437c0311f29146601c80310a31027601c80310139219601c80311e9d16a601880390b510fc601c803107e11aee01886ba906700c49794831806233ba416c039198120ae01c89148ffb00c475f404f8062013a3fbc03122611fce018803926251fbe01c803122d91efe01880391265027e018809e8f6300e4018896c8f3b00e401888f88f0300e401889428eff00c401c88d08edf00e401888a4899300c401c84c88ea700c401c94708e8b00c401c8c5a829300e401881488d9700c401c86ca8e3f00e401891068e2f00c49184715807200c48d546ef806200e46dc469b807200c4738469180723812343c031119d18ae0188039211d185e01c8f52806700c401c80328c2300c464545f380623fb22edc0311a21176601890588bab00e47a845bb80723b3a2d9c0311dc5162601c8f5a800f00c401c80068a9700c401c8b128a6300e40188f188a3700e40188fc08a0b00e40188d0289d700c401c8e9689ab00e40188e82899700c401c8f10893f00e4455448f80722cd214bc03100720a5a23bc039114d11ae01c8b26887f00e40188b0a885b00e401888ca882b00c401c88c6882300e401888b087eb00e401888c0811300e4018808887af00c445743b38062230a1c8c031117d0e1e0188b2a870b00c4648436d8072352a1aac0311a010d06018803911910b0e0188b0e85732a3c2c48a8a85674d0407642719522321c56f426d94a2127c573426ba0ee3aec52742578f62075656f8157a42632d4392411b902235f418c40d794ca2974442881f14dd02ee4c08a8280bb00c401c8323163238e42088ea12176440c2a58e83011202fc05d88ff103a36b41da82c31f0100fe01c82f103a900f62c0863f106100ee43d86108073046c4ee82b9007226c402e89e50236277406b89d5007a00ec1358809137a26d42038d22807300fc4d68257007100fe0ab811b13ba1dbc4e080d713aa00ec01f8e591f0d09ae08d8fa113b9099e4d0927084af046c1c389dc82af046c4ee8fa1023627741c3805d13ca046c4ee826d136a404c01c89ad137a21f441189e118fa43044e69113139100e608d89dd007200ec2f6902a80bb01744d88157138a046c4ee80d713aa0e1c42f862a80bb01744e68011139218fc08d89dd02ae27142c080d713aa343c4d68809136a0dcc315405d82ae271408d89dd01ae275401c803f0d563fd44e085e900ba1d6c3ba8f6513a101760ab89c501ae27543558ff51382046c4ee805d135a0e2412b405d8bf6405402e4257823627742f482b283271e0425585ff04c9055e12b811b807600fc08d89c502ae27342bf85cf0325055e08d89c5011a279406b89d502ae270401e91a70baa26b44de91a3182226d20abc11b02ae27120c9c5b316b609c43f989e48237035c4ea88210326207c00d811b13c1064e4d880d713aa39b44e0882113a21db40c989ad070a404a0c9c0d713aa064c01e803b09a618044da831b03da26c41b7835283db1dfc6d44193903e20ac41089e101ae275444789e5137a064c4e481ed1362031c2ed863d190d07b641089d101ae27543bb81ed0eda130c4e041ed937a20844e8803d007209aa0c9c89b139a190c64340d781ae064c0f689c504ce0d044e8875f0ec227044d894391ba209f4315426781ae099c99b43419042035e4ee89bd07060d044d689dd03da271406b89e5032600f401f83551b26274413689b506da26c43b293370e1e3a7c4ec436d939a064c0f689c5007200fc3c3833913821d8c2f7933709961c3c2b18ea513b109b601e826c86ab26f41a089ad13ba07b44e280d713ca064c01e803b25760a3c4da89b907f6348a1a0c9dd071226f41aa834113990d5601c803b0be63ada1a0c1ed138a277406b89e5243e27744de80d713ca00444e481ed138a0fe41a089b50852108421389b9033a003c5aa89e11122476a1a0c9dd071200f401d835485bb219c434935d0339035e06b89b506e600f406b89b504db00ec65841858d523ff206bc0d704da26c206bc0d713821d8c0c28193007a00e401f84cb183a1d0c2b189d10f8644da06bc1ed138a0ae406b82dd13a226f443e8ffd0cf20db206bc2b903da27142ff826d01ae26c2136c18504da0e344de4185830a17944e64185857207b44e285cd030a0d041c8893b06d90e4643e89bc86db064c42a87c3069315ec87943418bd227020c2c03d007e061216ec03f007a364a136c765032600f401c803f04da30743a1830913a21f0c40688110f0a27042b184ca857326b42f68389056700e401d902a8327064c4f2801113920acc4ee8873007a00fc4de8d9313a2208c86089e08327212c15989dd10e607b44e2803d12b600fc5f589d905ba1d744e8882313c202144dc89bd113a0f8415c834d0e8a27243e186a103250b7615989dd007e))) (q (q (ReplayFast.packedGroup 6 0x35e1c083e10022223c672907f067a2d7c18d80d70d7210845df801281c3095c070888f154204944e48ace81c3223c4e68601159e4e74590822b01c1095e41c93b5151e092c83f422d8fde2d7a092cab1045a26fa03fca25148d0016092807f04ae001415980ed1cda25348ee40059532049412b8af527a20dbc1ba8005129a4ffa1bac25700fe049433c8f8d26290dbe12b807f1cda4f8a002c07f06de049457a93d115aa2a6412b873109a62aec0028a851c560e5c1ba44d386de28f40928af527a22a6412b84d327fd0e5e25f85cf12be0bc429e8c351eea22921b7c12515ea4f4456a89cf06ea277c768425784ae01fc44d86030f1620dc092806b06ea16044108adf15ce1c1c076839712e229ba12bc257157601ac0928ad51c3a277c1ba858115ea414454c93d1186a29bc3388c150732302a12bc06b024a2b5470e89df06ea160457a836f15323b2461a825714790dbe09293b484af1b0c53741ed8912370c42a41d59f4e16644584157975205841e040c788ea191c66f40a1850a0bc421f407f80fe055c1cc81ed00b2028430081071d562c1c75a8365197a46da050c1d5018e2aac0928af5157602842e889bf1f8a2b9c2448ecc83db01fc4a68ae702ae031c03f8aab024a4d0456a8e1d137e1b0c55d41d59556208456f81d514ae1db457694a504ad075603f894d00fe0e5c4108125018e0dd45558adf15ea2b9c403875f0b1a2aec0ab81071285055e5558821024a031c1ba8581196a2bf451e40ef95aa277c6c140c780fe2aac4108adf0f4a295ca52876d02ae04947158b5f063a01ac57a8a991db60f2c1d682910bad01fe03f8e2b16be01ac0f689d90c02181c4108adf1556031c52b876d024a529473d81d510e61f643bb82691dd646a43d7407f83da276430381250c024c5455d882115be2aac0638a570eda01fc4df848915ce1ddca528eeb03a9031e09280c71b6a27041b740c786de031c0f685cd104217e407789bd159103be51e8a6f157603bc092916315e90dbe0638a3d03da17344108cb513b5031e0f68aab024a181c3008abb262a031c4df8ae6818f07b430386010b9a208465a93e30036208406389df0b3907b60928af514de20844ec89dd06de295c0f6801b018e0dd444d8a9922fa2b521b7c9dd14de20845558adf0eda084c54c81d50eee410c113836f0636049485b8af493a327440eb49dd94de049403583750b02208456f8bcd15cd27664108cb5147a2aac2f589d913b7036c4ed49d994de28f44108adf16d6295c4de8821155628f406d81250bd632d44ec49db824a01ac4eccb7306e9275638f838493a7300c4dbc415136d27461fa88e8939f2a640928af51c5643fc5af41259c62223c092457d8ea21ea40e7c2fb163504960e7857d0efa38c2025c04b0249273644789c98eee073a2becaab011a2b542f1801113be20842be49c5803639ea436c8ef087d1e0e0c3816a845b092c116888f1cc90f0e06a80dd1215092e715807c845b19e44368783184e39941e1886d0f0619e4613802b10720e9411687c31fc908b633c886d0f06309c732822d00d60e9412549bb891a21aa3c1cad1156e1a1433d802b0022018a116c9bb0cf21e0c11649c1904226f600d80c6937739943bb806a919f2694419482f810a01920d7c1af036e0502360ce5f11e21b040da8140904f3684697857f0ba62f6464188ab0812233a1bfc873158e2a3444a887d15923e5c56540639042207c665806314962a344108ac10426207c5648375111e1f6c4348b6d16be10844ff8a6286eb0dd401580631496209c4c38ed515922a347c5837f0d950dd60bd8abf0056018c40f8ac9137620bc1ba889b137a107c20e8d75001e15cc85e811a937b207c564802b1376018c5258821158205ec55f889b105e0dd44e089bd158603b481d8a9e93830b6489683f7030e2fd2417c02b103e2b241ba817b157e226c03189bb105e107c20e8d75001e15cc8f1811a905f226c6db83bf07820aac158882f137a09541b481b71aea2f4400749bd8eee2e9a4ddc81f1042332a1baca8d00c6292c4c38a6319420dd24dac5e319c105ee01586c9103e2b244ef887719062a32031c8271daa018c56189bb13be02340158ac9129a298c4da8a8c80c726ec4ef808d00562b244c3878d113605ec5578063106e2a341cb89bc82f726ec4ef889b26821cc42d389c102f62a7a4e0c9bb13be2084560934121de28c24dec7f314c526ee40f8ac9151a321c015808d1b1e2afa4dcc9c71f9926d64c387f280271084434855f10a2004c0df81bb1c6926c6434904b0f4d14be3c3852f0f4d26be04d80970d8126b62168b93047126ae2bd880a9323042c8534981883a378a27dc98109f5263604d87e719a1260647b843e92db0224483830e86bb0d7406549638912243a246c4270919257662489a12376003a4a3c947001d183610783e70c19256e4d189930f8a265a4a5ca370bc22ad24a3c41f04dd250e82a83648677494419d493b8f721edc1c2493995a62ae4a2f867b00222b1a499ce63107d24b611085b6807f21dc01f492788ee10b248bcac318e62a7a48ac49f11c124460e580f69007200c55a490b88d60e12484c415070923ee47d82708213260c3f98aba807300e468f40ad80720422018c0310159000e01c8031000522e601888b882c700c40b1490380623912157c0390062) (ReplayFast.packedGroup 6 0x44e45aa848c845710843f38e5b11e206ec115428b80c62b1c3b5875d149626cc561412380c62b1c5468a31040a048c1f08a9f1a361e1450940f381e60d440d68cec84e321d45ec8e131211004e5138a5d274a296a002c013000909b64d091e884b3086c3ba91bc84af06fc3f8403f99d200fa125cf75011225443eb876309261d0440e81f50a3226b211dc7631be508c63838fc883e31c1c60e81cd1359067e84b8b5480cf4dfc9fc887300ce067c21084250846003c1168011158e2bac536858110e60c6c1188d490aa207c478d881c845b01841164231972a2b920cfc06710e64dfc03093f910d244e43ed87e71cb623c40dd819f045721848cb8368833f21cc536831b0455028e46e80e080cf4dfc9fb93f9152e21cc541819f079608c40518aeb00ce08ec3878ae484774dfc0cf8011158e1604390406795d62a0c54b8a6d07f602ec0088ac70b02019c4cd8d490cf20a5a118d41d045a48cc78d422d8fb626c4433422b977e2b9489c886911e611443ed8ab926de2baa0cfd37f10e63b0c0cf90571af1067e9fb819f246907c63f087711015067e9bf8011158e160403393f910e62b4c0cf8d49177e12342a88739136a2aa20f7cd490fc22efc272855b0919067e5418f4726fe00445638af700ce2ae42c38939152e2b4c57289bf0c4213c40cf8aeb036b1f6c3d3419f8c4206d403583ff09ea067a0dac99b052e01ac81a8621065213dc3da8148833f10ec1fe89b70da906562558b8c82e708dc201834e82c7101426f8442828711040cf8448824f197432d898702c62072091c0db00c62b1c1c485e90286167c2d084670cba286c6ad8987024e05cc40c81f123260cf41f383870722239447682171762402c09141738cba018c5638389130e20740f78331064211ac4374143930e018c56380db024e2b041c4881b0b0616146f2833f028611bc50b88bd0f0e292a0a1c063158e036c2f485a10b4a20f472741278bd211cc2d091110cba0aba03ec5f700f904962eb87d90a71047e1188d22811b0e1c798407d89561de466a88450216171a035c4f30c8e1882020c57b1132181438281c51022212418489d680370a1481e841480270a2c410801b00260234015804110f201f40358ba315122a445228a930e0e3222035c06b00360104439807d0026023401587d90eee410c3a788370912049c2e686070bf203b45b28c5f1c56018c6ef899c81db050c241406b8036004c046802b008221e403e8a891522291403583991f2501ae3bb87d90af9006e00d8013011a00ac020887900fa01ac03185810c92047c1cd8a89152203b4670411f80260234015804110f221cc03e88390f1a2a245488837233e17e461940ed945617ac544404d80ee32aa020c0130082181c076889b02e601343bb883707322204026882102490136009807d1042010407680591136181c046802b00d6018c08f8399028201340ca8d75013615cc0d2c7a9238620420cac141001e1f7c9ae91b082830774081814082e7004c076804110420234015817300d6018c0ca8107023d06560b9806b00c6004c020855301da181c410808d005617143548835023f19242c0883904da047c1384173802601042a9889b0eee31244d08d7f001d03b6020934100250106410807d01da05cc03185810c9201044b38a34808303b4020882102e6018c324858100fa43040ca8473151106560ca8a888083069441080ed02e6018c324858100fa01042d141a581b62084076817300c605ee8608a2a81db05ec12580ec832b17ac2ce417b802602346468821131e00ac54890c1190e018c32d804d1c561e545af9411063a3f0c48140ed80c6192403e8013011a00ac6438f3e80fb2084076807c82e726f403540ed802620e40768e2b0c060acc2bd889b02e61bec38189490e5636cc0c781b3224105ce30182b311361e2c41b81731c5602343638dff036a2ea40ca906a82e715ec04c89491c2a473472f40ed9c56018c0098e6d011a03b42c0802b224605ec54940ed913650e407640d7910a2f22030cd8720ae067403040a38fb60b72009c0a31042004c0b980d715260044031858102f72a445e68a5c82e705cc06b888f177d05ce06b888f01ae1ddc41082e31aa60132009c0d7167e004a0acc5cf1f8a2f4c22b91808027035c00980d70a562d7a051d0a30145004e44780130d71035e06b8345014600ac43b865302b22d7c71580630b0219fc851885910aa0bc43108623034a151446341258fb2013206bc82101ad038605a8173029d035e051802b10ee035c070817b1c562d7c03589c512c1038601588770ca619fca5d8d8314be45f454440d79042028c06b80e1005601ac031883904da23ec43b8581023f0d3438383e112e22972070c8210efa035c051802b10ee39ec5af811f0099035e41080d70036013206bc0a3005601f471580630cfe208443b932d178600ac43b867f265a21543e1879101ae0e6c029843504b1035e2c0865321464112051c0d7014617f43c5882109862b340358acf0e0e018c2c0812501ae028c070878b0bfa130c03590dd10722a3c9da8c8281c317f44478fb710a235e2051c0d70f16362c070806b159e43740518ad7111e2084566870723ca182441b8399024b25c453240e181ae1e2c051823b15ad028e0518a8e81af262c41c8a8f01c228cc5a780d700564ed483f8e2b0459)) (q (ReplayFast.packedGroup 6 0x23e0018a63011a208c56083f900c607e45638ffd011e04341b485cb06c6089c24483a31b260924561408f8006298c44c8f97159602347c58823158207e47fe83e3002a28c4546840b0812023c5038cc7158a02d454f81278af617dc4a440b59132208c5608063158e11cc1a68f271a35023e0318ac7146217b40fc89870a6e15cc21f89490baa17dc6c485a0811b000c53188991f2e2b2c031837f03f22a3436488570f86023455780b511a20664861808f1586451c56280f114f2331c3d391e3090e19ac2808fce811f000c531889900c60dfc5638a8d00fa2a7c2f4844708860c241e48811101a21242b1875b0ee21dec31e8ac114963cac239808e816b000c53187c311323e5c565806306fe07e454682df219a1f345618ac513661e9c0d285790ae647ec503810d0b950236031800314c60dfc44c8f971596215c3e18859151a02343e682e5158a11041e488490cd6478c05a40ab8f6a1ecc1c2408d811a2a340318ac70006298c1bf85d3219e22647cb8acb1b42215c3e18859130e208c56080ab15861d147a28a4b0732460c26540ab95822a340318ac70006298c1bf85d3219e1f0c4c382cb0a96364c52584a922810236031800314c60dfc56388991f2e2b2c5ef8a8d1b4210b45c985d3219e15fc42b898710462b0482d823d135a0b2c2a5400380c62b1c546837903f2261c0018873110621f45648acb1a922b0c1478a7916722b1438783fb07960c6c28f8cbf1b1a0cf476583af01aa068c0a8881d11be160c23b40038636018c5638a8d06f21b244c380f114f2000c564889910462b041478acb080e02ac54f85e908e6147c89782af011a3d642ce40ab951a03c453c828f1596101c4118ac111320c6c0318ac706f20d140fc89870af6049c4b4912f01ca2ffc557889713ce181437d863d0cd6228405582291495049e2bd889903f2018c56385cd0ba617b469886fb155e28c40ef81dd108e477c2e2848702d622d2001ca8d07c20c6c0318ac706f2320c32e865b19f227cc2ca82cd0006049a0b1c41522be1322046c96906360f249208443067a058c28b811702ee02320fcc42715962a340318ac710fa07e419883fd155e261c364882683f32a340318ac7070611441cd8a6315922a340318ac7084e2b2c1fe8aaf060207e433c898710462b0444b902119da1224072837506d2089c22b8a9f122e3f6c239843b1936292c10991830a4e4c0c3c0445780c62b1c5468427159621f433c882311320ff424281f90af6391c5618dbb158a12a40d2445180c62b1c1fe85d3155d0e6e2138acb151a018c1cd8ac6884f11445648063112a2b1c546845714c60de470b830103f2109c1478a78884f0fec21344579126385c0fc8e9888a30c040fc911e8877018c563902119da1224072874f0eb209ec11391a314c510d640686eb101d109e19183d11b1a39741d6822725e9108e3c183c687fb0ff45318a8d00c62b1c3558acb10fa10f418081f90cf203c453c90b9158a21543e28ac3080b506c12889ee87fb2a340318ac70d562b2c1cdc87d23350c061cd82f703f20ff4431830122e62a7a180c063158e07e41cd83fd10c61aac55783011582108c53c842714c60c8c546837905ee0fe433c8987097e1da42ee8d8d1e063f6c406840514961dec56189171f32124c4198235105a14fc7e34405951a399c53c43ff83ae110a180ca8d084e298c2118a7906020bdc8f48ac31386292c3c3880c87fb19e41cd8a8d00c62b1c565887d07fa30d453143fd951a018c563887d083a3b1453c439b87f219e45468063158e385c565887d10b10dd60318ac70ed61d7452584e5158507e61ba81f915950e665258063158e1dac772439781e229e21baca8d00c62b1c43e8ef086df4d94263434d80c62b1c3b489870c7a19ac15e85e908e644d43d9875281fb1d94971870f10ea020c6ac91471b7606b446340478f4e0ac415580fd001e140444480468663018c563838315190ace21e8ffc84bb101421f40f187960e940318ac7070603c45658f8b033f34f40038ec481e30e940cf867905662afc35580f1155d067e1e5831d074a018c5638383033e0d3453183fb01e2058c64e833d1b1a02a4897844105c20974059811706610d3614b80851591067e0428ac916e20a5c53140f194f2021456483cb00c62b1c1c1831d01e219e405a82971a92067c5318ac3157e0fec0b1817327d21a0c897896d08810cfe480830e816b018c563838314f20c741e5833d15963e2c34c8441088633c40bb8617016a3e920cfca79010a2b2444c867900c62b1c1c182971a922ce45318ac3158a02a438785ab1d1103c653c80851592018c5638383063a0f2c19e8c9d130e0acc7628abf1596226459c819f158a298c75e8d8d01522dc478181eb01e205dc48d849f11d10ace53c8063158e221c19f82b3010a2b24762819f15950cfe2d38063158e221c53c83cb07060c740428c9d067a2b247628f011596067c53183fb1b1a02a489784411e86097417080b3066303dc187890511ad0ace0318ac7110e1b241e58a6307f60c8c1bc8987155e2be477f8c9d067a36348978441040a3e7411381eb04ba0b841848a4b061e125468289010e6220b448b419f94f2222c7618297033a2abc0cf8bbf10d22b0c3ed8f211589067e24683f900c62b1c4458f97157e221c53c838307961104184819e852f) (ReplayFast.packedGroup 6 0x61c3369060866310841b487e71cad09060918421002209040aec3bf02ba0f1a120c12305fe0dc2091c4210022026404b8123036e040c0868947066209044b24487800a0e8a120c005004a0e8a091c42106d2048c88588610376465a091c00508420da41138af115da1f0c0918167048210bc52b8ae70eca2f3a091c7e1024509ce4dc872e82470084091842106c60da404b825522560e5413980250e5e11747304481800a2092077c0ef1555011e02387a88853001411993f8873b10444a9424b99da2aea11dc2b1083a4962012c00515e228f454c80110006009456a8df90901009600280110006212c5788345147a1b24449839d1ff22b9c576823b0f1e15ec214824b21f21f9c0124429912610a46fa418f80a61e3c008857b0c0a385c38186fb09de063c2998674849729bc125893d22ca1232125ca3d14de3fe457680110006212c4d5823b9576161c2f0870f15564d9c3b1823b039a46141254485800a4fe440044839cce294a002c81f000911be008800285a73df454841ff83fe0b4a22bc86d053911463e08bea86ff18fc54743318402108c6e542a191b60e12025c5f10095081e103848e851b026404b8946851740f405041fb863a052c1d740fb96be2a0a015c02b15e503c627b84f3121502fe6eb87ad0f5210cc2ac812c816b0e0c85f405f8da60a3402f4063870e439a00bc383110e320c32c86570f721b2c1c381d908120dfa001c0b500c62b1c546838301e2005c0018abf110e076407d8ac304c6433421f88ef1dca1c1c1458795017e0cc418f820d03f648b41504331802e018c5638a8d017e261c0018abf110e076407d8ac3219a3b943838d930eba098c21f833108a22074190848f089a0232228c9870ba9111e90a85da817f0a2c3ca8063158e03ec5618ee50eba000c55f8a8d110e005c0ec90cd04c610b446a83311072261c05f8859186a215439d8451088e26b4557862b1f3d11463ae87070706221c18f8015041a48b47ec87250a4a1ff205fc063158e03ec5618ee50eba2a341c1913500062afc00b8685109639940318ac701f62b0c772875d0e0e2a3444381d9219a098c2168b93087e10541c189870876111c4758857070a1cec2a5823904120c6c4b48221017e1352223c227151a018c5638003157e221c00b80fb1586433413181d907f2328420389ad06d20d8412d8fa888771d743838383245a0b2c10a832110a61c94247844d183d0a2e0318ac701f62b0c772875d00062afc5468887002e07648668263087e23bc078884b158a36ec3da8cc505ce0a2a1aec23903e60034652412f84b61d941d1812f198903ee77280171096000c07d8e65155e2a341ae84070812018c5638abf110e07641c1898719da225c62c905b082a10b40a888d501aa036c07a40fb802e0d7465080f114f20fe4198883900c62b1c5468003157e261c07d8a312446292c79e8a9f026619e44118ac10426221c5948cad08e6232a07dc5a7002e2a341ae840708120cc40318ac700062afc44381d9130e074c602843f085a235477c83fd1e2a03ea1efc3df195e488407d43fd9df216cc07d83dd24410d760318ac700062afc5468887002e03c453c8c1510b22abc33c83fd14c604cc5188a8d00062afc03184268267041c75a85cb09624a747558369085e04cc1ae81611331109e08a8ef901ca024a1fec063158e005c0018abf151a221c42c8679182a2abc4b480e50126005c0318ac7151a0e0c0018abf110e0c6c8978131182a215c5ef88eb03b2261c08a83e389aa002429840f180c62b1c0018abf151a221c078405d97be0c8c02e800909a9017e2938384802f2b2c02f8ac907c62b0c2138063158e2a340018abf110e03c453c801714c60c6c001822d07fa1c2456244279582017c76f43e380be2b2456583e30f2a1c3c5468063158e000c55f888701e229e444583fd00c20c6c53184210d7208ac43443fd9116018489f8aae87c72b1402f8ac9151a018c5638003157e221c0788a79045a2b2a1cdc5bb103908b6445822c87330c8423b405f9072018c5638003157e2a34443805e872f10bc0b3437f86ea1a2421f4375868221521a6d0bb0e890cc60018abf00c617945634301985a339a145cac50e1e2b2c0018abf0d122b143e288571dee1e8c64a8bcf05da114c27c88f70c2108f639f87430e22126a114c2ed118d02ce059848e83f3418488582b1033905de43d922e82bb061c00e4123837638ba00bc017016b2a34031800315922b1c4ef8c68802f2a3400b808f91162efa00bc063158e000c55f888708420e5a001c0630006298c1bf8017151a2b2c14783968083102c3bf401780820cc4031800314c60dfc54686c9158e261c00b8827155d005e00b8ac10082000c53181f9151a3ff4518812318b9005e031800314c607e456380170ba617b45578ffd1461005e546804107c21c6c19880630006298c1bf8ac7130e320c32e865b0f7a005c1c2828b1c6644d42dd881d06422244046c15d0b41010656483310006298c44c8f971596018c1bf8ac703f22a344c3808d0812102c4118ac1011e2abc44b85d318b2416c216841511aa02d408a815101aa03d423b85b708da413424b92d3153e2b0c31e804126b626820a8c5d321aa463c2d0852308da0e1423b83210a3d02d60318ac70ba62a344c38a3107c633d4838918f0a4611b41c280e9195d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fe454c897b00b60e943ed800300f6206c2c3858f15163bb454485ef09fa0f241f483e703f217cc36b8a5d26f6236c0ad84df029e13c4312407b802204642ab807b000505e63dd817882330254547405b800a007c04a8011151e2a4454c93f914e6155c6ea86b50bca167489e859f00b61c7423683d9109d02563ed889302320254434411991260a3c59c4095851e025444987db02322a4c0028011000602543ed8893210209547d18119156a161c53f8a6906462b948da801f15b22b9c4c983f906f24d7470b800f033206cc0c08d090f7a1eec40e809d8e161c3404e4181800a2b944a58b8f291104666a9906d1c2d025600287db1126420412a801f0022000c0c08b61049a1f6c00f825511260fe40c08b61167204642bd80950eb6202a04ac7db003e095444983f903022d8459c81190af642040088003012a25dc5428a7714b629cc53e88830b0e0de43838d09103a0c9419387bd0f760e14405846b0f1e125c5218221023d02563ed889303022d8459c908100220b8455d809504f90b863ed801f04aa224c1fc818116c22ce408c80110006161c170863d05fe0bcc32484ac85e715ec449860505e61bea17fc011112606045b08b391ead0bce6be8e1685c30b8419182f324790bf63c7925485e70c8c1168c2115bd0b865378a5d1ace319a156c78f00a6181485a4119a102046213ecabb151608b64418bc8823300140088003109609f41268119233a0ab46c0822c855b1cc440c88030e0e263c55185dd16ee233a116c2ad045a122c53a42ad929e2072116c5dd092624b208cc005023204545378a6714da29746b38fef15fe296c52f8a610e0e220c22184931f9208b49128d9303420cac34682e1106109f60028011000609f45378a6d12e6297457f888311f109f6008800304fa0de45398a9115160c8c118427d800a0044001824d81762ae41188adc823309f400282f30bbe0ab41268a6f14ce29b44b98a5d1ace296c5138a5f0e0e46744418443092608b47e49225034204646c986b50d1a0cac0f88cc306a90ab653082ad15650bce002881b0b0e2ae455d8a7715160f44441883f0c3a0eba126c0050bbe0ab44c7824d14fa2acc3468323119d0ab63838005103a1c8466d894f06460d2c9128a74845b20742458c73129d06063ed910c82db1cc418d88cf1006207200fc01f11261f6c0b6935d030105b600f8893166d007e3ed87a709e20044001884b05fe007c0b6822d1b02277c17982ad10e10bce002801113be212c6c093f915f2000c2108bd5118637e43104197832e0dba156c6790c4105b6156878502da0bfc00f87290fb60044411806510e2219c4ef935d10e61bb463f872f1576119464d42ad8fb61e9c00f91c705fe13c439492d710e6222c15642b1857213845e48e74855b2be400880031096277c6c082a51bf2167401688c282db1f6c3d384f10cf2208c152401f8fb61e9c278872905ba222c00f816d05fa21c433c82a58022000c4ef85810c4105b63ed87290f4e05b41798011033a1bb443882a508be003c39781bd0ee23eca152c7db10e21ca43d3816d0aaa4b747d1416d9692392c158800f033a0ab200fc7db05ba222c3d387290022007c438935d02da108421283bd076e003c0f2850b0aaa14042e5866f06de48340cb416d8fb6007c43883f905ba222c00889df0909007e3ed82dd111621cc3d3872900221afc0ce86bd10c607941588e23054a0bec1d18785101e19bc294851100f20fcc00f816d032d0e8e8e3880f0f0e00141d1806506c2277c63f903885ff00143ed82ff00ce2a5c16e800511162bc4008907e85ff1f6c3d384f110460ada179c785002217fc17985290a9a47ec22f9047138e1cba179c5ff101e0bcc168831900a613b427784a708bd0ade002801100062ae42c3893915e2398c31042ad8a1615545ce85ca84ab224c7fc4241800a004404280fb051e10a44994233800a2bc400880030cf2067457c8e6f157505ae0028123104905760029334824700141199061084205741b482fb03fe372c1b181230022212c147824121ba092413d83950e5e1be4232816b1b021672119c2330245090612a87e1121e1dc4885855b10c248a2119c005051e0f249fc801109b505ae0ce85c52216172c26887e718510576210801102ba108c1df415d800a057421080110482026c17f82fb05e6442c4b2816b078208cc4d7810b0b82041c5d483a30a2a1e1c231847b20e505ae00280110842057412082ff2216026c091800328ce05ac03a8515051e26bc2e0810708c6437437c84651fb9090613782b700e605aa0aec42100220574156824082bb4bb40ae424185220a3c12043718b9a170a120c1230482442c24a810d06e11256091824122161ae4439824b0022126c6ec849489371f0c0728011000639bc8a48ad1092a18643d1870f0fc22b3a24ac83f0792305c3f381b7001d092e0028af68483001400880e50cf206fc0ce8e5b229a21cc1208e6316290906008800315f239bc5458dd91905048e00284210022000c57881230482442c125815d055a080470b819d06d22b549bb8ed71575092e210824b06d212548bc826e892b09048858145051e19e4198c0110006277c81a424b800a0394120910b0cf22bc4125800515e2004400186ab020e2b5451e80db00790906091842104820cc424a8bf304dd1256008816b00e6) (ReplayFast.packedGroup 6 0x2a520a0c78f24ca014c1e78141151e0ce457c82dd15161b0415c83d90ac615c436d800f038a040c65e81af03850f66029878f05fa13b404c84891a4a3b620a0c78f24ca014c0a0857b1c1222644c4800e879f1e3c9328053203a0ce43608296879b43a400783bd883e0d8a1dbcffd087a0914097418f8f1e4994449818e874705c41c18a98825f041c1ca8364800b001409743a1800a109a1cfc0051f35019e002806686e3001449c436f800a1c8205dc0050175024e002809286bf001445c4355800a1cb21a5c0051e350d1e002860e808b00140224331800a25620aac00502a90c9e00286f8864b00141a34301800a1b6217fc00516010bee00288ba85e7001439342e1800a2c4216ec00526fd0ade0028afa856300149bd42a9800a4ec2152c00527910a8600293a084ab001494c4253800a4fda126c00527f109060028a0a8477001479b4233800a47fa116c0051e710826002860a8403001452a41f9800a2b4a0f2c005133506f60028a96836b00145754197800a0e820c0c005073d05e60028a6c82eb001444e4171800a2bc20adc005155104660028ab881df001430940d1800a28ea04ac00515c9022e0028adc80f700143c94063800a2b4c578801f263e012e012913c806307641788414804b0014a5f401f8fb6007c04a807b00b603bc01880630116001400889df27f2000c08c80d115aa2aec573804b004a1e3c0298444823300b464d898281a3001457b88f88117001457b801127f2000c5788005133623e2031c119000a2bdc9fc8011000648e45d0806315aa2b7c55d8df915ce0cc452b86d11a862ddc0638b291f1e0e3424b803280c7001491c8af727f22e8447c404ba6ce0602012c0110006161c6fc80251c4a28f2018c0050096018c04580ef00f6025402d93f9003e004400180d1000a4dec008800301ae00c461b8ace81af30dc53240318022000c425879507c220fc321864f0c9a37344c587bd1c660c6c018839112a21d7440e81730d2208d46e08d930a921f52068cadf15ce29bc05cc7071395012e002801f012a01ec02d80ef0096022c05c825b27f2004400180d1023e1d745d0815b01ae1ef453d908b14ca00c41e8832306f2241c2208173061d056e04a801f00f6016c077804b011602e4008800301a2047c3838a8514de0c8c5b34157859605c206bc005012a007c03d805b27f203bc04580110006034408f875d1742190c06b840d1185047e00293f9159e2b9c32193ce81a300149fc8adf14fa37345e440b98022000c4ef80d10171042e00286f90672034a068c00513be4fe412640b9800a4fe44cf8a8515aa2b7c57387070b021794670859d103a2aac236847506560ca419c846b1ba624ac0ba408b800a01ec3ed8af1297e0902031c04b0fb6442c11d819c80971f6c02590b9003e025403d805b00c600149fc9475000a2bc45428adf194e295a031c09500f600444ef404b800a03bc00f87db033a21c40258063001e06f404580b90f250316002944281171f6c0258011036a47ec03b852919a1018e00280ef003e1f6c25385550a9e1e4c3d5880f05a22632025c7db033a21c4062804b16c21f6c3d391e300c5012e3ed819d10e2042c3ed887101de01ec04a805b003e004424685370b96277c02540638a9a2632025c3f901ca041c0ad83710096055c27e8a84809700149fc808b00ca001491c93f9174208b41e683cf15aa295c6e982090096018c36e40c5800a1f6c0ce887107f2219c077807b012a016c00f8011000620143c980c503d2392c3d487a70552047c246850113be01e40b780b9020e1be4032815b045a055c4cf8adf147a0f342c0859d0b3e0344448415b800a295451d838b03f1055e00293f90e3208b46e98442823f0674438810b812210aa062c0050f26067443883f9002202e42e1809101ca17fc0f2800f13be19bc2b0850b0216519c062842b02b6055c5738a57023e29ba0abc50b0a02055c27e415b800a142c28093f915e220fc0abc3c9032d03be3ed80ef1c9601bc0ab8b49033a4a140bc910b130a31e20abc15b09e201ec04a82b7000a1f6c077815b02ae406463c806f1c9603b43bd82532216089c3ad83a509e201ec04a805b27f2007c008800315f208044cf8ad515be2aec6fc8aab14ae161c1c686210c52460c11986410c8a068c7c782a1029d055e077806f0fb6392c0ad807b002211643bc8e4717e212945b0815723f5080604a87db01de392c023806f02b601ec00880ed0ef6406463c8253182e0f244ef84fc81db03b43a740ef800a056c27887db0f5201ec04a93f90022000c0778c5f05f6080403b91fb1dd61dec129825513be0a941588df884fb0044001945106be14ac53d4255833a427c43840ef80f6025402d801f124a03bc00293f90022277c126cbc900c903be008800301de2b7a0fcc00515a62bc45418ce31475060656a92cf157505e60378c49001d016e002807b00b62a5a08ccd33056d01ee44580950fb62d4c16e89b080b7001404a801f0022000c3ca805b023225ec5488a9927f2155c03d8a930e0e06040fc8179151507e63ed8c8103f10606002875d0e0e25ec0088003109629749bd831b107e0fa41f387bb070a0e4440e88a30d2208d46e08c1d0a9237ac3ea407b800a025402d87db00f619e415c910b259a29749bd83f916c20c6c180407b800a004408c8557012a)) (q (ReplayFast.packedGroup 6 0x7e40f283b1093a1f2c3e683ab0232092c2bf865519d60e1c275843f03460ed21d5c47d07551276015847d10b90ec601583b108fb10040de43b18f32217401543ab83f2019c0de8f431cce0344404820086df3cf44da815a85ef00ac1d280671c75074605b802b074a019c23c41cb83a2072c48441e9856208b47a28200818b0eb41da88bf0189052e1e483b0818b052c21f40b78e36057444581f9016e092c19385e3031e018482b815b03d2219c4348f5f033a27ec17b8195101a1e3c06241e99116415c3f4819d075502de237871b0b0206d40ae888b0e1207a405b8119031e01841b741e9911633ec0fc846f0c7e160444587b50f661c240f281e9023212e4210c14901f507a60fc846f0c7e160444587b50f661c240f285a710d211f404a8bcd02f2052421080fa816f07e4237863f0b9e06d43da87b30e12169c1b887e90fce003c2378587036a079440e814919b2167481a80fb016e1bdc0a281e91c5d11f60fc846f0c7e222c6a4808f135e0704007837d19c2056a0a4c14909ee1882238c4971f89052640e903506520522140c88d050110c624f8a3c88472aec810817087b3192c24243b98fd62234990426d8a76161c24e892111b203d47c78622839b20742c0846e831f222c1ec829682c727ec13641418856003a02dc011056239ac1c48a2b0a1e00441588e6b00b62a4c1c48a2b0a220dac2d3816315121e3c029891f0c0a15ec85a855d0942390c0a09109031e2a6c0e685a706223f120e6ca2b123e15542ae857b0c0a014c3c784ef0d1e0ee403c81cd08fa1d7454843b983be134c37e41cd9456144464a87a71529058e00882b102c60f3c14784231531058e00882b1045a0e2402d8a931cd628ac28881630afe1d8c0e6432d899e212427f8363077210c20e6c23b10462a443838b69065a20720b1c5dd0ec61b2428a8a9b08e2205c04181cd02c61a648a88da688e317743b18c73244a11c40d581630fa251dc3a1451588de007c2c3828f127d144624490a5123e1594545450f876e2a2a04ec8170139056633d815887e30c6c1f841258ee2049201dc685007514361978b588a174ed49a545098fba14ba023ce4b008d07be44581ee8a0f185436345038c2a19d200ec6150039140630a8510800718e400144ff8c6e000a06fc0df000513f6284800289f319a4001415f82be000a0b2c165000513d6281800289e7199c00144e98d6e000a270c6a70005137e351800289b71a8400144d38cca000a267c6630005132e33080028993143400144c78d66000a261c4ff000512ee2878002895b141c001409d903202720acc63f02b112a661c886e809f2df402743738b520cf2098c37302610ade4418746805b00b4456423f856e08fa252c3271f95094e1299474893f34fc0b8449b9b56022a24ad49f02b50f0e1198956823b51540da410b8216092a035c58100d500a601483c281d3047407441d990fe0762245c87d21991216016889088f700b4415437d8fc60df2231c77313c5117e3b986c488b31e3c932444580fa1d5a215c5f723bd10a63f091e8884f2f540f2413f827e05e2206c4bf0c610a1e446828687d316d401543cf91163e5a022c01f00890c4618881bc879b103407d43a3a36a025210cc219012900be0178170866f213407d432fa8b600aa17dce530055080e22e84ce82ef06cc940413998a6079202dce6b0562016c1b582b11cd60e241018a2a80b726847a24011856239ac1c18011152609241c48a2b1e8a20244d08a8b1c1a05dc21383a280230e0c158813910e6093416e8ec30022000c02d8297033a2a54545870f0b0e05dc40e8e5b063a4534539413987060cbc09c83cd151504e617d8383151e04e45448763231a3fc419b80030f9e159a1e6c383071228ac5478e6b0562488c09783f907990cde17d8383151e04e4544876307120ac41a284931b4e46349048003102e162c00881cd28b64544418432f85f60e0c09c8731071228ac73582b106d630fc197855b09760cdc8299223079e04ba19bca73010a2a6419b8a9b11160f66761819c866f347423c432f85f60e0c158832f15320a5ca2d8dbb1a3a2a52197c2fb07062a3c09c8a890bde0e241588839010a29cc197945b007e36ec31e8557152a2f0c581432f80b605aa17dc383151e04e454485ef0ec61cc41c48a2b05620dac33c82b9020e172c2448c3f065e0bec1d184fd066e167c1b288171ad10bee09c87310cf20e0c15c82b1071228ac0838e6b0b9630fc547829728b619fc00182fb0c6625f4333831710824282197c63d06fe078e3198002830718d400141399cd61e3c73582b107060e24515833907b20fa473582b10ae20e0c1c48a2b06722a2c02982b915f20dac04c857f151e3f1424484e908ca36542d0863d06fe03341978003027220740f181830e1e4f4c54a43e987d239ac1588245132a39ac1588383071228ac19c8a8b02ee0e8c0428429083e29ca214cc0d0561109e20f8423810a29ca1f4c383071228ac1b582b11cd60d9419c83d995f2039415c8ceb15150f3e0e0855b13290f3673582b1048a041c2e592c317ca516c5da8002835f18ec00141779cd60ac41b58383071228ac081817717762a4a0bbc2b107060e24515810301320dac0bb848d06c505de1588383071228ac0818a8f012e0daca2d857f10462a4438386ef00063a245398177079a) (ReplayFast.packedGroup 6 0x9061b58201027b345491a40358e6209041248359027a208c0688035011506ce1b4836304a20924243800f00b204ec37281c282ff009405b8899017605fc408881513421d2468587010382287a0bfc0b7113200944248127017605fc18a800f036607040df8c9883671c040d881b3193105fe05b8899004a212409380bb079e06d4100859706321dc43bc87ff012e35f4128808b02b61ecc3da814902fe4aa4739417f90721b240f281190ba2141c0f48ce119ee05fc04f41498e021bec940813706cd049e04d85730fc6204440582d90ef60c62012c0bb016e18f4012857305de2264267866b0b02049c3f182d706fa2044045815b062e08040a48b41023105260c2803501a1049e05b80bb004a0bbc04a81b502920a8c01584cf037a19ac1cf82d10d1e046444c81270b0220e491a815b030a03440aa901a85a31c3c2c082bd107214dc40e82d1246a0c8418f885d0812102c1af845709ee2d72168c40110b905260da80950e1e02dc17784cf0cd60af444c80250c7a19e484b82d105b2208c04587b30b0207940a4903501f605141e242ef816e00942b980bb02ba0bbc16bc09b01321f8c3b89243121e3a4440784af06320b5c626872e85df06d404a82a3005605c43db87b90476009429b81bd03ca0a62093c0991076041c09342a3816e00942b9809b017611bc44983cf0fce0574207880b0f0e0c1c08d4025816e009437086e30cf218f40da81e50546136c355843d0d5a1604281866b057a0c4c40889a1012a1c3c41182ef0115140e01580bb036a057411d853907cb36ec04a42a3804a02ec05b83e505460f3c70b87e102ba09448f442a3836a02dc05d81bd004a19e415181190afe18f40f2802b064a19ac41182bd01160d2c177c7b305dd0c960da81bd064a05c2151c63d05450f9605b80250dc21b8c33c863d037a02ec1f282a388de133c27782a300550f960da80950e1e04642bf867903ca0cc40158507012e3ed4408880b0b1a056c3c2878f01160c643d987b505dd0cc60da870f0afe19e405d80b703ca0f3c0b5817101f61ee43db8148804b02ec05b80250a7600aa183c07700e6140a012c025104605c431e8514854705c443c884b261203ec180906702ca003c151831306621f0c1cf8251060d0c9643c81e50d1e0c941f2842192760bc42c9432590f220fa012c025023215fc31e80bb016e06d40f2815d01160d2c1e784cf0cd61ecc3da802b0d1e0bbe21080bb06020bbc8334025817602dc012815d079e0c9433588990a7e02c47da86f10bee202c408831700f514fe7fe84cf0b022264045863d024e056c0aa8ce0864b133c2c0863d00fa0c947fe81550b39009641180b7017618f4012853b912626ea012c1710476009229cc77112b914ce34791c489df132c269807880db01b400744eb82ca138427f439b8ae6137c38040bb836a02ec0bc80b7037a0ac418d84eb02ba022c1a584cf0f661ed444c88490792147c18d81e5070a13bc1cd44eb856202ec23782e1005648cc0de81e50d9510ce1688313086502ee05d84eb02e114be20b8414817702ec295c02b0a53192428acc87037902ee05d828f016d14460b8850f810a03ea230c4611e490fee26d81e309fe061c8998bff0b96118461f84b30a2502ee07d80bb010a05c205dc0fb037a0f2c1588179017606d441c84eb246a1ecc3da83fb067913be10689f287f703ec1e583fb03ca03741c288db01523eb415444eb904616040bc834b12e1131e78f84fe897343040de43c7835e13fc29689368757003c5c88d2d078d06ee62283ab188d059e0b3826f096206dc0dd85ca88af0ba422b444b8a2e112c77b4025804a20fa14cc76f228d02de05b829924690f1e06f83c688970a4492083be853306f485181f88457222c14b822b229900c65ec8030828f15ac36940b7828e06d405b802b0f6a1ecc0fc80670532451c2258094893f215c3e683d583b22f7c21f436f812e07fc0644299805606d417083d5037a102c20483f900ce206c0fc81e5063e0c8424f824b2446080414c821303ca0d7c21f846d0b660dbc7d38094893f102c2048299082a19541c243d5837a102c2048067103607e40f280d11d9216cc21f82998f961a2442a4147836a02dc01587b50f6607940a38095073e0a642bf8119093e0fe40de82e10972034419383d48973041c91183690402089c3b091a4893f06d405b802b028e0254033914685333a540da400d887e23dc3848b5d194a00342298c9517d61d844d64147836a3efc0da8709028e44fc08c4147828e03ec05b849f07f20a6417084a18266041ca0d82f6853306f414c82e0893f02dc01581b50f6a1ecc0fc806708950a6624e82f705311276647841d04a211f62438360889706f40f2885717be112c3e187cd03960e140f48d128897076438f885687ab036c1c0851f1a2e00541c287230b7616821d5c2f70fca46ea14cc1f901a2074604981a381ca3be20a3c71b036a02dc015815d0f6a1ecc38481f9063a068c33c867f0d161a240e8847d036a07940a383ad07560f544ea4147874a06d40f28299053610fc1c380dd07aa0aa40a2814709fe06bc1af84f308963ef40f4833c83a300ac1cf81d0876b10fc1d8c5d510390eae1da87a3028a13c40d740ef81de170a0e8c0671a7a06f20d1c1b5016e0c740d181d085ef13a4263800e83470bdc01587b50f66))) (q (q (ReplayFast.packedGroup 6 0xe9e8d18a60873f11b43e68926873b11b41964399a8f22da2059c5e90afe3f6c6758f330d6a02ca056c57f01590e3e216832d227d0e2e007816509fd0e0e6c884fe86fb160423a8ffe86ef0df41bc837686fb3684530437786ee253c88143778d3238f21b5c4cf00ee12b425d924100f204b40af8a2c86c30d8469e436786b60d8617281a681e703cc6f5835b873a1f4a1acc4db00ed0d2e233832c86930cd4799406780ce2a444438acc8663023c105848d0ae21ce2196c31f0731067600f8024826f222c6a487e104161dec09b819c864b3a54568420b91162efc6a4820b1d010c2682d83090d35002e00584530d350c666ce8a8a861313dc24741c183822a3a001c4ad008e000a182c4790d1e2a2c53b8ab5128a34f213cc68f151629dc78283cb08023a2430f8278854f107c0e141f78706016a00ec07924820a9c00e83bf09b607dc28981e283832b5c2008a7a837f1ed41c240c9819211042218309038a205440887010abe141c7da81c1037e32ea064ca9b17ae2a2a00ec2a711ce032400e42f995ae2a3c14a89a914c90bd633d867f157906ce27e81b285df12d42e242db85b60e3c5478bb315350b6e5198bb3147d0b4654d838d14b10a8e1b882b906f2091a141c681087d0976201825c84f3443c1d78a7684ef13240f1426589761e9a130c417181d095e6e082570e2211da12bcdc10e7e1cf411b88ae848317ec0ed421ba866003c0ffc4e103c506d6264835b0369061e3f6818683fb1e9c8f184ad00f1076e21e87c6808f05946ba8046838f010c13241b780a61e242b786051c02397c6ed41b589de13240d9c4df03c500fe33f8643007d063625681e2830f13243d3418382be000a0a4ca6f02d62a12095c49708d502ee749916280ef133c0f1406d8c7a435c2674035a90201b2012c0bb016e00d403b80250292060c449812a830700d4015839f00ee208c11d81b502e202540c181bc810f021c38785470a8632545f587a305ce07cc1e8840104720e2c130844083071edc3dc870f03ca0a646978d3d10ae2154043854302ff24ec2ec815d88a21e8a0a4c823012a06d433c86ab005608ec6dd4137862a2032012c07710460094015823b026d00960128035023201dc4118171012a11bc3248330826f00d4012867907ca06d2012c035036a02dc03b8823037a0094439889303ca02540b887b90f6e046401582991ee600aa012c035016e02ec0128077104605c409b80fb029204ac0154149837a0e7c43c8d3c826f04644118171012a05ac015823b073e04dc4af81b509fe057c0f1815b0926269c67e875b0ece1cbc100821d043601e427a812c826f00ac1cf81bd0af61e141a487010df620547da860505f236cc00785590a66060a096c0df09fd04ae43583a707b5026e7fe80b125021bfa03bc035012a009405d80b702ba0f3c44c8849005601dc04d812b09be157c354812f025904ae2b9809b01320f3c01588990e021bec940812b026e0614302832d025b04642c6815a80ef00d405b815d11320094424807701760f3c3fc812d025f15ec408880b05b21e3c18c412d806a02ec05b815d079e01dc3fc800f00560e7c0128899036a022c4248095037a056c3af812d029204bc2bc8d971016107c141827906c104be16c83c9248201e40c3812f03b60644068827504ee420a0a4c0b7006a057401288991092022c04a815b0ebe02ec1e780770ff200ac1cf81b507921c3c0de88110af249040c380d10566063203bc035017602dc0ae83cf00560e7c01288991092022c04a81b5025204b418a82450252056c44c8077012e21241e481bd02fe04bc92083ef060215e413d814906c219e41ca89bf20c616fc08c412f8e1e061c068812f031b30bc08c41879a9a03ea0bfc15b11320f2440a880d0af20c1492080fb063a0ddc08c922304a104b644c808b037a080403d804d2482399c07d4129913215ec6be812d17f220441818128825b22642bd8d7d062a0bd4094c57b11320da41b0848702523ac203bc7610ebe08040ad831517f100d603b80b7017600d40ae877102fe025c0ff818702e20264096850e82ff26847a291bb001e15cc73f880e80ef00d40ae877101761cbc0c68539036601dc0bf418d806a05740b887710e5e02ec05b80991ad606dc93491e90056093c0c641b7806a061c0b880bb038e1d3404280fb083e0f040db8368838f00d43f0802b02ba1dc439780991ad605c405d8cd5031b143c04b8035030e05c401280bb1bfe107c0b381e3031a04620c3c03502ba1dc40b88025017602dc0c3872f07e62ea40b5802b0366025c20f81c703fa33540b3826f023206340b241fd88ba080c3a6847f06d2134412b41c78ee23d14487912d0406203a0d9c7711342243c8dd8b6f2065061e01a815d01760b6c0c389a11e8a07f48f44187817600d416d809703fe061a0c6c6490649061e04c83f307ee0c04820417f8ee226847a2890f23762dbc41484af24d504f600789a11ce500d601280b71132212405d80350b0215fc08c84db09fe3ff46d987010af249041fd4035804a02dc44c8849006a0fb407d882306963a2201ac025016e2264424812701760f2441c81bd02fe15e403c9241030e06340c880fb063a00d40d98201045a04f20d9c1b31b5e071c7a241b3863a0a8a01ac31d037a15ec0ad8839036600d41b2824105470e54128d01f01a1) (ReplayFast.packedGroup 6 0x5e418d82b10f2a06f444c809d012a057c07d83cb05fe08040c38d8d0152139c0fd823705520eb405c8d6f029a03dc16088fd11ad061e07d817906360eb425a829109c2104a0afc08b0e0e0c6c5b3836a81731a3c2c6885d02b61f0c2bd878f101502760de87d9092a1ea407d8291175501de012800180ee02740af8823000229c457480b915c1000603b809d02be0004118416d8bee331c21581da800301dc04e815f00020ac43ca816d1a9e35ec0c38a670d6229a20c3c87d003a09fca20834f0e761cdc3998581044105b643e815f05622264663843d02da299c4b98a690b021d743838111103a0fe42058409010637f4216866b065a324c2368a5f0e4a17a41a4416d8562101c088c87d1132215c3e191e30cd6116a04ec00100ee22643ec84951dda1ea46a78291104609a43ad877b039e1d642448065056202745488a89148a084c856905b19ee30f47708d570a4200a204ec0651af62eaa00ec87d050a0d32000c077003a00040af809d14e22bbc5438ae90b02280a04ec823000200746a7809d14ba29ac534887d228d0276000931100ee057c00e809d01bf1334539409da62221f413f8581196616e2000c01d1a9e01dc04e800114e22bbc543858121e23b9a000c823013a35ec0008a671f7e29aa000c001046621f408840019af60ac4398827f220642ec3e187451ec60004062ca9114e61604975400186f221f4398827f17be0a1406f8819288242ec00087450e121e8453e8aa31d0a031206fc37910fa160440e8323150229d453e8977066e1f342398e8522ae10fca1d82c7070d027644c84cf09b60d6427f891308c2037c2e1401d80ee02745388aef063600740af8b9515d1007604e8aef10462b843848a7100ee272c00e409d904601dc04e931102be05b443e818682db4c440b68187939629720b6c16d14ce25cc5358a690b021f143ae885508a21a4c34a822f082a1ed43d988b101ba0e120b6d3111395057e44c84cf09b60d6427f8c93187e100c06fc5cb0bf6301a04ec82300ee007425780df013a2a54088c45715210276203809c81bf111452f8a6714d611cc38487690b0217a42d08725066a2d9a04ec7310562215c5ef82850f863d8c2c0831b103a42ec3a2912f0a3e1c244fb8e851545007644c84cf09b60c1427f811102be037c00e85790df61c042fd81e080ef208c03b82b10f2a20e41bb8d7b013a268c54d8ae11b022af454383cb0ba60dcc28f80b5018f149c3fe409d80ee0ddc6bd8d4f02da0ac443e900112f62a44545831114ba02747b383a6813b1f643d48291030e15fc40e80c71dfa0eb472883d30139061e3ec87a91132133c0c38265109209a416a877918be44921bbc16d00ee12541b583db10fa08c65488a5d01722a4a0b6c2b10d920ddc1188d4f1af605b454d8ae11b022af4538912f12d2174c87083e482db0ac46bd8b891a9e2f7c42c8679096a2f5c5308ab50b0205b225ac899099e2124263806484630ddc11883db95c22af41ed8a7086d7226426780031f9d08c603b8cc711320ddc1b583f9294237f433588492482000c118812f0f8614744af8db0846312d4203831b152208c454544b594be1634530436b80ee0ddc42c88570cf21f0c8f1836b17ae298440189ca86ef01dc3ca8731092a353c0798a9b008a2b847f18a8681e735ec158827f17be0ddc54580f314b90dde6bd82b106ee0d6c17290bb08820f2c52d44958fb2226403791e30cd62124920857917d20e0e3bd81a480ef208c1c184b5262201dc1d38d8114e232cc54343a790fa400454591d314b901de25a9311074e0e0c25a807710fa08cc5488a5d152646bc2578495148912d61c184b509a22b846c08a7115de43c454344d190fa08cc8008a911516451452e44b580ee1de41c1857b113208945dc800f060a09e4257c87d04662a4452e84578b0216b21c1c27908ae0e0c25784cf00ee15ec44c84930cf24cb2257c2b1265a1a3c349898314c22ad42c0840702d912563c7857b1132133c1828fd10926137c00783151b7e204c9208e0289271bec3808e6909fd0e0e1c180770ef215ec44c8e9b04fd0e0e03b877908ae15ec44c82251772003c182880b0f860e0a22ec8990b9a0a940ee8d310e0a211c6ff438390ae101c28e4305899e13aa03bc38300ee4c4418283a7957a25e4538430585620e0c03b8457265a0e9c42b845d0b720c14003c3cb000d0e9e98894b12942101c4298495233a30bc530438384f221f41d3823280ef01dc13ccae1157a29c46bb8aee80ef115c03b8d4f1c7619e413c84cf0706019203bc45700ee09ac22e94b1080e297c5338a4108e64fc222ec2b108ae215c3e1845d17ae3c144e58a6088bb2264267845b90920f2492084410af24a3222bca95074f2a445458d7714b901de07f80772962101c52f8a6714c23594799876908e61c243928335227d01de3bd885710b21f0c33c875101da089c03b8bd7074d114e911841d0565114642a86930d2a2de418f8cc5091626b2207c1bd070208b406883b704010fce1f98a36845306b4114440389b6170a1fbc4db0b890fce1db8a5083ab084c0ea43e5950e00ac2e98a9b1346353c53890cf1e060e1c472891b16e10f6e83e8ae886bf079482d90af0b1217241af43d18afe215c29e897904510f3e292852719bd0efe2c0881d065a11b422d87250c322f6a1d7c1f50471)) (q (ReplayFast.packedGroup 6 0x1fe0168795113221f42008ec51a7a2f7c33c807d050a0d9a03ec4cf09fe21240a2814a80ef212492083ef0af2418c38286fb03ba10f46ba812f01fd00b6411802d15de2a6c0008ae10e1201dc2e685d30bd22af45568129150e0cbc4aa83cb0b22207203bc02d15de2b8403b8ae900fa2a1c3ae870913460cbc4aa881d226a1ecc3da8efd0b760e1203ec02d15c201dc574875d15de1c2419787b30f6a01f42c08b79015e44d41908485011901f61978ae11536268c00086c9107202e4556816916d208343a9809f0a3e03745c34077805a2b8454d800110b6296403b8e67150d01de000802d00fa216c52c82fb15c22bbc03f807680fb174c2f48abd00fa2ab203fc2130b021c2474a831f06421ed439280af090901b60838004805b208c03f9311015200b406f802d015201fc000806d24721f2406485d30bda04f43ae8ab301e228d209ecab5146e03c622c82b2819307dc2c093111d122dd45408a7d01e229fa036c5812622032403685cd0bda04f40a68e89150105363e2887d192a34f42448b07145104f67448a7e80db1604988881d174204f4036831d150101b643e914700da504209ecae3043204f2064c87d019104f65d08ad928c6046c53f40c988f21a3c55b8a77280e2ad2016c0a900fe4c4400083a5005a25ec54a8a911526016c06480f10b9a17a40948a8881e31f143ae8581103a44d43da80af018a0c8466280f1119a0b9c5ae40c98b0225ec54583111bbe125c40e87b50f6602bc1968390805b01fc000802d01921f2408ec5f702510326000802d03ee21f4054807f019217342f4811d025302c4215800f083a04a43358847222d04760aa84d918023ff2064c87d050a4c4436480c915b62b8c1be80af0106122c5a683f5231e1d1c474841a819321f45d08581068a03242fb842b0162003c20e806d06f62b6442a84510cf23ff400240c990fa0a145d085812622207418f832100da0dec56c8aa30e7a122c457406d90fa0a14062814d0e3e431a016c1f700fe02a403684bf074a00b406485d315661d7455a40c98b0221f4988881d16ea0c7c190813d0eba2b8c55a811d0d1e377c62c84090a821a6a016c0a900fe21f42c0806d0af60e949888001068a20745d0831f064204f406485d3156e2ad408e802d128a096c22840c9850a1604000889906fa00a442483c9019210240a68ab715c6057e2ed8dde829b164c062413d95660dec4af40c5815e0df40df40af8b02192c99e406d90fa4c4407f82850b022dd440e831f064201b408e8409018a02bc349868f09361f242168ab5153a22bc1df411d97ae451c55a406d956e1a3c08e40298c7a19ac036859d057a11b401440a98002226426780a909b613fc7fe8db30e0215e409e83fb109104f626788991f9d02a603f9311015204f45398577151504f6054807f10fa133c23c867909fe01940a2840119e102a6267807f000222641828849248202e403d80a9152a2a445498a8b15121f143ae8df281530f24054407b80f6013205cc4cf113221249208579060a124c26f8129001d02a62bc80b903ee15e405440b98f1e2fe4249880b062a137c3fc40a990fa4c4407f80a907f2102c20480b90cf20474062c8551b762ad44c980af227d02e627f81e30986438a057c7cb10a61f1426c842d156a3f6c19640a990b225d4221407f800201fc05480af018a01f443e8581017204f456d8a7d282234f41e5831d1d121e841d6413d8b02049c9758482824f4c5c54040b9901207dc0aa80b914fa28d41e58c6281731604093840110fa02e2093ca75203628a208dc58110fa0a141be86b510fa2f7c42b87090f9a1c7c40e842d087e0cac23b88bf08da1104a1d82c9070902be00080a900fe02bc062c0c5152902be054807f0e62049c73580af2822100408d4127849202bc1fc840114ee1a3c0f340af8b0221f45eb8f051d1229da054c07f1132133c48980a909b60d647fe84ff08c236cc2e5839b021a04f2054c07f21a2226403f84cf122602a473587310d9221f4032840107960c7469e8bdf034e110c17290c311a21e5c1ad40a9899e1dec1248f450eaa268423081fe80ff01dc2c0807f152a2a4438480a900fa2a2423985e90ed20e645b340a98e1225ec2c08a8b062202a4522876b04263a5418f83210f6a1c941ec88a081533d14057841f134101fe03b889900fe0fe409380a9029a121c24e8035225a15cc3f18810829b0614357412780ee01fc204840b07f221f40fb8581074a1cc4057811b131e2acc56d868f204233b40728c59085e506c005895f085a09bc1968145227e1e7c314411b8812102c43e8581005a2adc2e9868f17b20d6c42a402d8e12046c3b582130f6a1ecc89a872508da00a4016411b8e12102443e8581149225bc89f868f0642316418480a0815f22643bd8f450492323c4d0875506d238342348d0b1bc2419c335834680ff21f40fb85810e621b245eb811b00fa0a1442b8bdf10b21f0c33c8f451ffa09ac950896b00fe2b6c5518a4f146a1f3477d8519085a119c057407f80fe084c794835b085a3a541ce9302823721f45eb898315662adc78280b914921dac10991350e4a42bc142885717be0e7a05ccd3b1e8902a63bd824922ee257203bc899099e0c144d08f4510920fb49208127281e15e40269491027a046c3a5909104aa13d429a4001800200ac17080771046) (ReplayFast.packedGroup 6 0xd203bc8530bca1a2c34487c50f9a1c7c534843f06f200d200ac04f00621a2c34486850cf2000416e807712f62a5454887090022027c42b801514ba02a40498c510a36160c2ea88f71fa50056384841706360fd4208843f103a235c49485830baa3294106801503e6179c7eb8352813f00445488a950e1225ec34586890d0a19e442987cd07ea10fc46b809f14ba02a40498c5124c20c742ea8809041a3f9a04fcd451b8a039404f80f680ef013c018867900020b740518adb002201dc69e885714fa101c0548a6680ef1a2c34486850cf2214c3e683a1146a029403b8809204502962f2809b131e299c25e912f07c5028e02780310d161a2433c800105ba028c69e8093014a52c442b40a585ba215c20484150149024e054809310123cf409340938126039425240a98266024c24e810d1342003c7b184b301dd029600885e5084e026c05540a38e62013c018868b0d1219e400082dd10a60044051835b05ca04c41d081a714d628e40998a8081471794429868b0d1219e43e6871f093e028c05480a510123cf473d81268153179409980a592d600d2051c5e5084e00d202ecea100ba039404fc1150125013e0188685156e3c1434289831566000415c8af90d161a2416e80110136013c69e885728ba0fe42048415089606fa027c2b900221a144c18af90d161a243e688530e3e10fc01ac92b0f661ed42d98385009e072c2b5817d088500c600082dd151e2b44566809f0b4e00c4567875d228e102c204877f0a8e3252018c09f00022b345688a8f05ba00440188a7b0382001c69e40318022169c54786790146215c1fc840b0812101c3bf8a650a6e300c2a38133006a355c01884868147169c33c87cb0f9a1dfc0d081ab167604cc5198327169e048204fc00115a22b343848a8f05ba362c55886970d32027c56782950eba1cf440e89a9179e451c69e848b03ea184400688ef0f6a0a7204fc0010146070456682dd10ae0004558869915f22a3c16e87c30e3e0294867809e814b2a3c1c682a31e8a293204fc001013d028e0008ab10d321a5c6c58acd0e122a3c4c582dd1072028c008913f063e215c1fc840908960fd4216841512620cb40a8846d01ba197c64d40a380022ac434c86971b162be43848a8f13160b743e6871f10a610b44718011227e0c7c0a890cf01b60ccc1ff409f931602aa04ec4f30319026e48c8654811b1c1c2f2873d226a215c24586110baa10ec32a8e790bb101fe3e887cf0d16214c89a88eb059614c203dc97b21b2498418e8efd226a202429882151fcd01de09981d11469016e81a80a30141013e0e585b30db9013609c898280632dfc550402d8bca2a3a014c6850f6a00c41c24001800200a40de802b005a208c045804d009e03ec18e83cb00b6399c10083b704a1016e07d80950e0e15dc08c404f805200ac016804d1046000444c8cc700ee2124920857900f6046402785d108ba016c0ad407b913221249208579023a10f47fe807b0e024a040bb8d0b036209ec1b18275102901de03f802c809f0464663836b009a02540de889910920f249208579009e04bc3e18d75033201dc30280a480ef034480f81190d1e0794190831f10ba10240af404f9c32056a026c1bd092a03ec200831d013900b601280298002208c0148ae1153600b42e985ed00ee2af451f8a87076e3f8a016c02d0052208c570832f1536268c3ca800110720134543895507963bf47339375016a29641db8abd079e1ff2026c02d00520cbc4118ae107d22a6c4d18795113220e41d2849506d62ba42c0837d015e1c1c3fe82bd016a463c10a866b16d21c944248aad08ca11b42cd92410af60cb429a88df09e24402014c8230002226401485cd0bd2013c03b804d15222a4c53983110e0e133426784db01362122026c02d005217a4027804d00ef00b403b807f8cd6211c15580be80ef331c2e6889900ed016e6ba812e809f00b44118001113212544d982c50ef201945518a89194e291a014c001005a208c44c807f0052013c4bd8a91152629cc02d875d0e0e0c742b491351d1208541098efd0b0215fc2dd8385148a133c5458527076e136c6498c4e809f0004016807f005201363ca887d009a0a14027848b207a10fc4778065080201f618e83cb205e3272027c87d28c629fc1b08744809b226403284011d8a34f433c87c31e2e01f2014c8230f2a226441c836b198e1604026897b15222a4c02d875d0e0e416c40e837d015e00a41908849079249043fe82c9059a15e45b4872506862a2423680db025e11ac515804f0fba05b430282fd148901360fb836b10fa208c046848b050a40f42168b7b198e226408883f91bfa19ac42492410af2027c91c804d034a01ec3e18d750ff612fc4af823d0c0a089c23e409f8af2145c1e4887d09160a1481e843f11ee10545ba8581074a1e541a2825b015e0e14005809f1566377c4af88a70e6a0024223409f887a0edc3808a35038a036c6548342801710b421f887d20b61d7405a843b03e2002c196408d90460dac2c08cc711322b6410c905b06fa0444057802907f221241e492410af2027c51b808d009a069403d8d750c0a1fea04fc0db24421a941a1408d84b60fcc51b8ab5072a02ea03fc001005a208c3ca889910721cc43ec849513661ea41628e6b05221de4032807f12f62a445228a891dfa084c77080c71e55)))) (q (q (q (ReplayFast.packedGroup 6 0x22446b890702ae074c3678fd70b3d024e004805d00020b7400884270126076404f94a10812101c131842d087e299c04d875d0e0e44d42ea8531103a08542e4832c813f215c42c87c30cf20994725812d09f207f2049cacd14ca2b3c383840709160fac4bc88d080bb000416e801100121e5439887d90f520a440468d4f04fe38ec07980930cf2169c5478a5d14e61a2c02e40939af6004413f809303b21d146f582e5034e296a049cbab14f5023600487d90f4e12b4132804700de392c0fe924107822f8c27c812c8073296c53e897706f21c1c13088590d121a2c1ea82cb085a16cc01c881d0e2e42da01cc81b121a00e203fca6914fe0de41918e390d160d3203dcacd14ca29ec567837906461c1c130913f00db440c46840378ca200da035c5810c42003427b832d11bd016e31f867f05160a1446e800d8b020032027c43f085a23dc5c9807e80531f0c4b14015880e371442b87cd06362ccc475912f09aa21940f585e68013208c00080b70012000456b85e515c22bbc54d89a305ba0054594801100522ba43ae803181561ed43849135006100a6004800100222a6c56b85e505ba00545948ae1009e00a42f28b291346206c1578aad1cb228fc0e98d170f623b04282402995c22bbc384905b103a0c6c014404f8012000454d8ad70bca0b7400a8b2915de360455e8ae10e12416c40e897900530c84538885b05f600a452c401580122b8400a8ae90eba000456b85e515de1c2454d89a3002244d404d87b5015600c62dd881d064212142d083352605005633c800915de2a6c00082dd002a216c168803101524ea2018c85b14b20bec56b85e515c21c246c0881d0136416c19080298f6a084c2429302802b19e4004800115ae17945708aef0e122a6c4d18a7106f2005418d881d01360abc55684ab1cb2172c0d18a3e802b002413c400d8b3e038481a40098012003400082dd05e200545478a9515220dfc03585e5053e1b4c67489d2802b002400082dd001a21541428ec5002a2b3456d863f0bca16043e5805b0b3d00560048001001a00543778ad0802b000416e82f110aa36ec2c987cb125601ac0148015159d00a631f85e5053e051a00ac00105ba21543e582f10b261c2461a87c31316299400a803101890026006800105ba00240148a951b762a4a014c009001a000416e949500f6169c00082dd001a00249888029006a01b4571924d0eba265c2f28b291d8a0d140ec808307ea10b421f801111c2235c027913502a603e429880c3042a172423b407b80020b740068009262200a401a806d15c649342f28345156e0aec2bf8ff3137e39e403bc1d9103a274c05e86db03a620c2036c5e5165236ec42a81d9132601da01acad11b762b3a014c2dd26590026014834500122a4454a870900022a3c4bd800d05ba216442a82f10f861f2c01a8a8b0126004473d807b101209243b4926f199100d617885e50afe14f45ad8fc5103a39e421f88c706560ca405988310d9a274c08b86da80530024548800d14ba2a543848001151e25ec16e885505e237a43e580ad087e0c64008831b103a175489a820d0ed21dac7f38a8903262912004c00105ba003401a802915b652ec1a2898f1d8a216442a82f103b229f41fc87c30f960fd421f88d70012169c02784a11469002600883f511ae10fc16e85e516520d144c78ab300da08fc5ad8115091220c42728009215e293c10785308053003401a802900020b74762808d0127003400082dd10b20fe4049840505ed0236006800105ba1cc40468ab710aa0bc40ec8c5906b5023602685e500020b74594885503b201de38f80aa80db01341a2806d009e28ba036cb5b1f8a0394244836309ca121a014c3c30bca000416e8b290052169c3848c3510aa0bc40ec89730f960fd421f88d7009e289c72c8a5f055e455c8588f32809f0ff468c402980020b741e185e51652013461a83191aca39e40144035801a000416e885500020b7400681c9159a2b4438487c30f961f3400a885907f2070420080930942127417b401580022be46c58ab1068a000416e881d1b4221646758fc507f2039405e848906c620c42728115090d003600082dd001a19fc349868f0d2a2a3c5688acd1562160400a8acf052a1d7417c89a916f22f3c8a3848b044e07d41fc89ad00da0da200ac00d0cfe00043478ab1159a2b44547867905ba00546048a651a7a024a00ac67f159a1c243478ab10d2a19e4429871f002a272c5324015959a2a3c16e8031002a0e3416d8809149900c61938f3d01a500561be85811316046c3da8a7b070a04cc32580d91465003600082dd00621a243458015262200d44bd8a9515222a4c3e2875d0e7a2f3c9d182ed0c22013c463800d07520a6c1d8404f8e2e084201ac0152622013c018868b0d1219e400082dd0022179403b803515b60dec56c885709160fe40448411085a23d449488b700fe48e420687652446014451a82d3223101fe1a2873d179e12241ae806d0b9500d600082dd0062005400886890d1601dc988803500fe265c0468ae280ff34f41a288570812022447f807f013e4b9a03fc40907f21794a31809b08961ed466e403585ba0044345868912b6214c03f87cd0e3e00d424f407780ee2b6c56c8e2914cd01de213807710ae5284046c75d011901de213807700ff2b8c3ae807e813f2e7c00640358bca) (ReplayFast.packedGroup 6 0x42c42f80328013002c0018009008a00c45484045800211bc001800916ea16040058045159a019c56c863f0da2007c14b8adb262219e4744806b16f101160018009001600c6000846f015e2dd42c0801f031e0a5c6b8822b0cf2207418e90170642443c53f863f053e11c41b6400980160d14001800108de1cc4022803115222b3403386d10012217c55940318002002c001801108de222c00f818f0fc207bc8a6833104d62dd40578031152a09ac093803109050116425885f1b01002e000801f000211bc2c08003008a017418d800b237d0116000846f1096000c00580590b024c4440e80451af501666c09311103a004425e831b14ba29944b98a6b14d22984123805f0eba382c018400b80060004237800b00ba0c6c2c085e5064a2b32005c00108de002c2c080031116023c3f08d49008a04dc82b8f5f1af606044fd819500b220749e285bd0b823b647fb863f20d1002e0018001041600040018011001620640478d4907f22d8421282e3044a52ac3bd8209044e4b1c0c0805902263b64034834f1f71002e000884b1b021cc4237800b12e2017e52e888714c9002e40e831b14ba29940058a6080070004001805f2156009202fc00108de000c2c0808b02f20c6c02f83b91842025202fc0250007000402f90ab051e441418e80032622073202fc001003e017c000846f262243f4000804500be4c44000884b1b020a3c789405f80024b0402f80010ba611bc2c083b9027e3c144b8405f80024b04000846f0b020ee40408d7b05023e8c44687e11a923d7c33c89fb103a3c145c093c4808b222c030401d8cfa0a0a005c6d1001318fc2ce859f0cf64b3c149918109ba2c7c260826c80070a1c14087f50919000641c800105ba0024001801d001606f40fc802b0cfe160431f8ec901a2011412585e302b63bb419c8095040208b491a8761042608bc2c08285207a0d7c1454045907248d401581f903ca011400c80fa808b0e9431f867f050a3c54022400b803a0024000800b01a6092c7768823021600b4019d239174217945668a4d03aa2b3a005c001003a000c005882305ba2b5c7698a3f0b0218fc2ce803d01aa02bc54d86d113462b840b4837d0f7e11b464e8a87006601162c0859d08da416c48a800c80672b5c008803d01aa268c33c82f50cfa02a419c8ae90066296201cc63f0089002e004883900020b74001801d10461e54005803906fe011201cc795003200e2005c98b151e2b34142858120b602bc0058f150b3e167424287bf08da02d464e8477202e237c02f800c80172a3c005840119e2186c762400b80220df40578581151e0a144c5834514f6017c178885900da2b3c81e828b070e002c10a918f0b36232a036c85505e21e54398835b18b2525c7778ab080bf0df4057858120b62a3c142898b0cf21a4c3478ab101522b3c245801b087e10ec1c240458cfe16046748715006e167431082f1207a113c27d40398c7e19fc2c08ce900710076411801c8073016c38a401d800600240008839003a06f40fc802b22fa05e200ec2b10f2a0b7400e89a315362b5c5708a710182160401e863f063603741b9859d07ba11d43fe401d803a52ec37781c8803b0ac43ca867f151e2b3453285810636101c40e87070039000e4118002800f1a2434587170145000e004800105ba001c0de8039008a000c07d8ec500550116003800103f200ac0de80090072000c07d840105ba3d0c068867906e2041c75a85cb0bfe000c07d802b0802011461f8d91035d0116001805f01f500e6003802b00020b741708859000e05e418d82b105c200ac00081f9037a002416e867906e21a2c01c806d008a03ec17f83cb075a110469e82eb057e232419f4045808e49045ab804480db002400082dd0fb2023477687a90f4e03ec8e38e7b0ef6323c6a0880f062e0ad201cc6790139001e004800105ba00e4001800712f62a6c5478a9114e6017c54990d92396004418e80a4800f002401c80030f2a000416e8839000e268c56b8ae101822a1c00893a912aa02d428f83cb26ea1ff473c8d81055e0ce45564007801200e4003800308020192003c0090072000c3ca800105ba001c036801100fe472c03e83d480ff29f44bb82cb11d61d7489a8bdf03b2122c298406d801200e4001800105ba00440368a7f00f70f2c0cf406d8006017c03240078072000416e8009000629ec42c8d3d0022001a02fc9b31cf5000e023805f09e6000a02fcbf524820f041e2841f0556003c03c84c909f2060a022c09d09fe13e403c40398012000416e803901a6092c06085a71dda01740168379080e01141e683230bca2b3c130806c808b000401c805d0182101c022405d8bca2992022c009000200e406082dd013d00e6004800105ba00e454d8ad715c229c40228ae90e0e0de41f489a30f2a20e418d809b245a44d440e805d0baa16ec3fe852104ba017c2a38b8280bb0de418d834f046a2cf41a8817307e248b404d87071b8a20742ea82af0ffa10e446987b112210116004800105ba011404693a8807300243ca800105ba0044213805d0126353c6bd8039151e2a4452e8a7315261c1c1a78e8921b2098c38b403980f609fc0ec8bdf00fe1f4421f803900fb23bc03e409380ba000416e8011084e00240498a8f15222974549831b013e105c20c80a58e0e1d7413191350769028e344868b07ea)) (q (ReplayFast.packedGroup 6 0x11c26d84ff035e134c27784bb03fa0aac6ba92ed096d009e3b1870f0106056200bc017003306e405f4017815a005c00380f90032031c059811100f50066364808528a229cc53f897714ee384c0a48f730cba1e7416682c9056e31740a1848b13a1005e003882f01f2136c06380b3012a0c741e5825b0ce6018c7fe80c4800f001c00ac1f901920b74025400785ba00540608a8f218200540608a8f07c22b5c4c5800705ba019c01b8c690cba021404d86cb14f601c420480311562362c62c8271082a0adc47184a903ad00560038067002e00ec16e867f002a031c2f2803d0c7e33a406e80d5206a0064785814f11ba028200ac73105ba190c013801518d2013a013c64315f2321c01340178076001c01c80670ee2005c02282dd1cf602cc06f8771189200c4087814509c6215c3e18100802f001c01c806702da005c3298c69242d005e06f82dd0062043c213806f02be054c00b8a5c80631dc4018853909d2008201cc03900771b7c05f403980ce001c3b882dd0072011416e80070072096c04a8037018e076403387710b4e3124647800f05ee059405484ff028a036431e8bdf10ae0c6c78a83a109a900e603387710e3605b401c803702da019c02c805b084e00ec01f815e80b71dc460c889f0ca626846cd883f02ca2fb202ccdef1366109c3298f8900d900e601b8c49191e0bdc00780a902ca13fc0d7863d01e614b405b816f107e0b3c2138c69007229740a9815e804305941468021078d011602280b8809f009c4d188f8807f33a40a9822306e900ee71f8153115100de02c824a804f190c33f803f10aa0bc46748f0b004e0dd41ad401581a6135c1934007806a005416e80071cf6019c38d8037159e03044c58a7b151e29341f091a10eca20fc532865b0cba19242458071086e2b444818031041e16bc5588c5d010601f201bc2dd000e39ec2f2803b023a030c06380b504c6016c24581d90eca00dc031803101c2046c38791471b760fe433c804e8063011c0184063828a049a018cbf5014a00c201dc5e50ca600ec0a44007800e00d60318024800f001c00ac0bf0dbe2b5a003c25b05ba037c0b88007159e03044c58a8f07c20054634865b0cba026c455819b091601c403b829515a200d438787b9127623042ec88c50a862fac3d181f3047101de0608a8f18d2192432e865b0c7a262c033871b0f2a011c284890317ea00c42d782cd003a2ac46c5913f215e19e42d8831f0bb50056547898b0182042c3f98a64800f05c41d2825b05ba179401d80ef0186031c131805b0916076421f808908220fd447b88f51242235c01b85a7000e038408d870f228e00546dd835d07f205140518beb0ec627ac91184550b3a0ff4062400785ba031c2458037074a016c06f825b00ce011c2848006806f0b7413180b9024204e407b8c3b1f8a26fc42a80370e6a01da003c2dd018e122c1d2805b01de169c018814501b2216418d834f000e25a2018cbf50062003c079841f078100ee033871b0ca620fc1e482cf1e1633a45e083a518fa32343748a9300762a2c01c942727461c3c3e2903f02d100e63ca80391206011c2908525145a1b4c2d28679019a036c0d78a2b09761b9a0b8c1710182262c0e086cb151d05c612d82dd012a05b6329825282d716ec11a8bea82d32de40a98169118e160c49182e9194905a66f7893a82a737bc0a9415fa96222ac54a41538f721edc0a9838482b3451c6dd82291989029e21a85c480df1f6403787a7014e471c1c141539bd20d0442a88570d1214ba000c001060d05460008430829b000421140638002018a08fc001023d052e000816a82470004091414980023932084c0010211051e0009366828b00046f84141800231ba09ec0010a1904e600093e2826f00045d4413380024c3a097c0010745008e0008022805f0004017412980021bca093c00105e504860009314823b0004285411b8002201a08bc0012861044e000824c8223000476d40f9800208ea07bc0010ce103ce0008e2081df00044cf40e180022bb206fc00102e903660008a6e819300040b840c780022a62062c0011479030e0008ae68183000456a40bf80022bd205ec001155502e60008aba816f000433b40b58002295a059c001150902b6000851081570b0c12b8853069d029617b84c9035d028e0008ae7010610b45c9841112522bb4403903f06ba331204fc001103a3a2418d8148813b071c1fb409b951e299420386ca812b000454c8a851db60c741e58d3d1d8a069c03882e511922404897830e8127161c347895f17b214f4178835a811f1f642bd87790c4d023631e864909b63fa403f408b992a33148a382ed0bb502061c485e9191a356c6878efb103a119c18f8321065a11ac1c883e7095101fe26d85f70af61bf46d984fe80fb15fc40e8321063e25e422388311a0d01b60358a8b03362982035c57f1c26316429e83870f3a10fc0988a5c80d3109c47c40678002120202fc4db1fe90176275906709dd01661938e5901a50116342887b03da408201cc87b007100362fb800c80670e24815403185ee007613b838a801b02c40a0400b8b02491a004c42d087e11dc1c386471e290006411800080070c6c368863f1da62dd42c08eb310862074247847702b2234c46f80f7197e413c00e800c8003000c0048001003e02da004c0030002002c004824b005a) (ReplayFast.packedGroup 6 0x76063825b01f21b2408a8453028a03640ab831b003900be0178155007100be22980690bd225fc54487f314bd009e00385f700ce1e142bd80f9006200140178045004e121c02a84ed094e128c007804700c6001c01f8066808f26044c8404581862a4c020c64918d1009e013825b097e1c6c02080c7018a03842c085ed01b61c3c687881d0c8e0c7c190831b0b42122c81e828508f626b42268bea808319242c08d0f02f500be002802f0186448c549402f80ce001c002802f0062010405a80630eca041c41d800f083a0da41138303217204ca020c067000e00140178031007f19241d28c69148a03f40139426805f1e142bd80f1123e129c0079263005e264c0618a9329421b2a017c0f9005e05148a380e0805f4304017403b930623e201cc96b11f100c600c803b0072031c1e58111018603bc07c8031000900ee042803981f2005c002403387260322018c4430882160418e833d01aa3a244d28713091e185a013c7850af635d4407842b1c46003a011c0b902222f5a010c2a1017d005e24c80b2800b001c03380050ee2005c0158023004e00cc0188119037a03442708c7b02f200340104023815a005e03380050ee2001c00b802701f200cc01884e102ca00e427581af0c7a40644d38023107e1cbc1e4804680730594270809900ce15ec27584cb09de06bc01c8055011e117c28940398ee20c5c10e8d631ad61cba018c0330ee22684018803909de00fc022800e807300c44d08041004e1dc426f8038806326843b8857b006213bc4078313062e44b41128162806315ec01d805508be00c201dc1a92456137c0d98243025900ce0138771006613840b2803b09d606bc2699019134e1cbc09480479dd60dba01dc1dd02ca138404c87710af6181423186fd099613bc833841f0076358c28981ae80671dc44d08033007e003c02084ef008b0c4c40686f5101d01064d08771001e009c01c87711a6e10d201fc0270ee215cc26f803909de203c16b803b85b210ca01cc0ed03c500ce2bd860508c600c61128030804f1dc426d8c49004e06ec018816509d60f1c26987d903f900c63b881630755009e3b88c4909b6017c647800f02ca13ac0d784ef134e50ba00bc019000a1cc400380f9002e20bc07780c7017202cc088809507963b1469e8da1063a069c221830b1192185c3a288e3004e031475e8d6f2092081a013c6c9022a007628f81d6802f001c00280670ee2005c41780c5018e4e9c05940178bf60272002c007002e001406481e5005606f43f98179004a003602381b5198e0c0402e800e800b005c00386c900ce1c6c0028ae9017e268c07c8a9b001a2af46c08e130ba631a431e865d003a2bbc38787b90d7624ec5bc897911aa23b449a831f06420cb424b90210b6e06ac07a869d18ba2e143b28216803b1c6c3ca81b50436331c48184ad0976003c15e82cb09c201e41fc8dcf0259003600384db017e2a6c1f080f9134631a431e84ff008e2bbc387800d1ffa023451f8aad01b6393c040400d94e204f418d859516f1001600b83a5000e019c07c801d000a00344c980c315c62a4c55a8e130f7231643b788aa801b003407780c7017203847b9870f12f244fc18f83210916368404585db01121d945f588f5075d0036364871b001a0f840268c8d1906122c038819b0a4e009c3e287b91b7610dc35d893b05320ecc1eb87651726233448388e9010e075c0754027956e240c01d8c59056e04544e8400d92f62a2c1888a951c261c3c3e28f73227e0c7c1908c8d0f720f441c2812b17d5001600e80f9000e136c002899301862b8c54983e1001a2a94634819b0cba1aec5348ffd146e42a41a58d1a801b2a4c06189930336320c0468a68800b169c00e80f9000e1b2401380c7023603843878005017a1d8c42a873d0922122c0209146800b001c07c80670bee1e1406384db1c52451c06c83f91fd200141fb80c500fe003405a80e50bda00cc2778245062a01241444027800e007407c8017074a019c38d803909b6169c3648031068a3ff4646815512d6009c634848b115618f432d81e309e200ec38787c50f7205fc6dd403b9472240c1668c5c804f2a240138a948073001c00b801d0b4e03e41d286c900620d140469427190620fc00687b7228e36ec4bd82df035a1a1a018cc8d265a00bc1f0848b00e230e4468877f02be214c2a185470e1e1ee40ae893a805f4cb4646897b14ba2a549d1831b02621edc3dc8b790bb205ac1c2401d802e001c0da8cc7001e00740618a9318d218f4275401d800e019c00b81b5198e003c0cc8031008e03e4364801d01de031c05c8139005e3dcc24583f508221054498892f116600e405e81470ec643dc75490090ada131423387f701d2036401d80c4807300bc063800700ce06d4663800f008e1e1401c80630076107c08b949d08ca09ca01cc4bf005e1b2412d803700a2031401181171ed2148c32f401d8072323402680ff036a331c00784e1008e007427f803b09de0af403640398e3606d46638047007200fc00ec1b5001e138400e403f8f2a045401d804d191a00fc1f0819b1906122c0388a610a4e240c62c85af00f900fe646804d15160c445228a5d0c1a01aa01dcbf5001e13840ee8103054d00e63c2857b036a498c00784e1006e007601c801d190500e65458a2b19ea007631e801c806f15ec1564031836a))) (q (q (ReplayFast.packedGroup 5 0x9c0154009801212e406440098e62019c07f80090172257c0148dde801300241f0803b04be30e434784210125005e3b880170af61814092846304ce040c20f8396802f306444f83951b3636ba009c00f01f200640028065010a008a007c067000e000400280f9001e007400b8013090e1ab43b88c47008e3fd40aa809712d600cc01887c300421d42019c8f9017d00c607c885711f20512010c771039e1e6c397847f026e04d200bc067000e0004002800f003a1ab47fa801300ae00840cb8259012e005c3e187d9006212c40488166806303e48e8816101960334071818b027a35840e14021883e18b200bc7711892424c6a0816123a2032c071819100ea140423f872f0f4e0dba009c067000e000400280f9001e00743b886ad1fea008401980170062311c243801323d21f0c13f810d06c9004e0188487044e2f8401b8d7b002500de086824f06c64f54071807500e611fc10f872e806700cc07d4031804203e401887c304fe453c42b40318ea230641138d4f1af60d3c009400f80ce1dc462489a1001e14e40c4862f17220d5c3a88c8f1a6e089c01880370ee2203c1018272806f35ec0338771101e080c3978065040a00cc0a89451067500c63b885fb0086029a00ec0970ee231241204001800a000429580c88003000400280f9003a02fc013c0411535007600e80ef0186031c05c868f17ae3dcc0a688550812102c24b8735071d0076020800880371e142bd8605006e247c02983950aba15d4884807903be06da004c97b062223e2000c0f9000a00bc00280450002009c0cc80f900620014003803901de031c05e85810bd23a14057903d0916006c21688e312020e141ee8009018a17ec00e80b100c5002677d834b203d00060028045000e019c3c2857b004e03e401880050092031c000803f0096018a000c58101de17dc0cc80010162031406c85ed1a1e0c6c3258673103a26941ee8713207a122c004404b890e011a024c007004e03e400290c10091011e08683bc807f1ab402340018bee1ab40ee810500a61bf4000803e80931ab40a085811a1e28ac023c10517fd00fe2ba92e50275009e07c8005004e00be05f90c11535009e07c8005004e030c8608a92804f00bc01380f9000a001c364803f01de031c05e80b509160a1400d88e30bd23a14057838507ba0c341078449192e075a01fc0f900731924634897b151217a447c402f800a011401385a701f200c40028007005e03bc06380bd0ec640f42458285003610b4471890111aa007406285f500720d141ef85811d0a3bec1c2846707ba0cb43394039818e03e4142903d01de051406c896910b20c6c07389a50155) (ReplayFast.packedGroup 4 0x3407d400380060052002c00105620014207800983ee0002003c0d1070206f2002c03500070044000c003033a0002001c003000a000444987e100ce1dc40674005800a000400f800f0002000c1478001003e11bc2c08499110604bc34f8354800b000400188930d562e940008005003e0384004846e800b0004001889300c211bc0028499110629cc6728a2a800b000400188930d5617ec17740038002007c2378067000a1f84214890f044e1224001800701724b3c060400795f211bc13e812300160c6c1a783f910e219e46ee8ab107762a2a001c067000a00044a08113003e11bc38d8007018e038406080bd0bde217c06c803d01aa000a003c0011282044c00f846f000e034c034400f88de02e407080c30b0e1c3c04f400b8226035c52e40058002007c237800b000a044c000846f2182044c0168068800b0014000400b81c20026061870f0b02027a003c14b04f9001600f814b08de09f408f80e1001602ca000c00501f200bc002800701f200040078005001203e405c814517ad00260348311027e174c08440078a520322000c00f0002001403380f90026001c1528009002e121c00c8bd707f202ea00bc5810ee23064124889f1b3624741b440098b02046405c8d2b145d001e00980f90002003c0338005000e005c0048019817e)) (q (ReplayFast.packedGroup 1 0x240f487d90049000e0008003003e07dc0124003800200240038005001204640018001056208b407c820100ce006c012815b0ba20794064808511f2) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h42 h54 h58 h59 h61 h96 h120 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u118 := (R u54 Z2753 54)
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
  have u154 := (R Z3564 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2893 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z830 65),Z3995,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1538,Z2259⟩,⟨⟨(R u7 Z293 7),Z3276,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z994,Z4085,Z994,Z994⟩,Z1742,Z2386⟩,⟨⟨Z504,Z3545,Z504,Z504⟩,(R u71 Z1153 71),Z1881,Z2485⟩,⟨⟨(R u6 Z653 6),Z3916,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u26 Z1387 26),(R u57 (R u42 Z2070 42) 57),Z2683⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u122 (R u121 Z2974 121) 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z895 u90 90),Z4013,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1573,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3318,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1028 u5 5),Z4105,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1773,Z2409⟩,⟨⟨(R Z550 u140 140),Z3651,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 (R u26 Z1226 26) 57),(R u54 (R u6 Z1921 6) 54),Z2551⟩,⟨⟨(R u7 Z695 7),Z3936,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1424 u90 90) u96 96),(R (R (R u42 Z2141 42) u58 58) u170 170),Z2713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u122 Z3196 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,Z4033,Z926,Z926⟩,(R Z1609 u160 160),Z2331⟩,⟨⟨(R u1 Z386 1),Z3376,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1063 6),Z4133,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1800,Z2430⟩,⟨⟨Z578,Z3773,Z578,Z578⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u7 Z1971 7),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z732 71),Z3955,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1477 u89 89) u125 125),Z2214,(R (R u54 Z2777 54) u56 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3246,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z958,Z4067,Z958,Z958⟩,(R u65 Z1679 65),Z2357⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3446,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u7 Z1116 7),Z4152,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1841,Z2463⟩,⟨⟨Z618,Z3898,Z618,Z618⟩,(R (R Z1370 u89 89) u123 123),Z2005,Z2651⟩,⟨⟨(R Z786 u96 96),Z3975,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u26 Z1494 26),Z2233,(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2905 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3999,Z849,Z849⟩,Z1543,Z2269⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3291,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,(R Z4090 u96 96),Z1000,Z1000⟩,Z1746,Z2390⟩,⟨⟨Z513,Z3583,Z513,Z513⟩,Z1163,Z1889,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z668 70),Z3922,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u26 Z1391 26),(R u57 Z2078 57),Z2689⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 Z3089 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z900,Z4018,Z900,Z900⟩,Z1579,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3322,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z4110,Z1037,Z1037⟩,Z1778,Z2413⟩,⟨⟨Z559,Z3670,Z559,Z559⟩,(R u57 Z1234 57),(R u70 Z1935 70),(R u122 Z2582 122)⟩,⟨⟨(R u7 Z703 7),Z3941,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1439,Z2181,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨Z141,(R (R Z3208 u118 118) u125 125),Z141,Z141⟩,⟨Z933,Z4038,Z933,Z933⟩,(R Z1613 u160 160),(R u42 Z2335 42)⟩,⟨⟨(R u65 Z405 65),Z3384,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4138,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R Z1823 u164 164),Z2435⟩,⟨⟨Z590,Z3817,Z590,Z590⟩,Z1334,(R u7 Z1977 7),Z2627⟩,⟨⟨Z746,Z3961,Z746,Z746⟩,Z1481,(R Z2221 u123 123),Z2819⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3259 u123 123) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z973 u148 148),Z4071,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1696,Z2365⟩,⟨⟨Z478,Z3472,Z478,Z478⟩,⟨(R u7 Z1124 7),Z4157,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1848,Z2468⟩,⟨⟨(R Z627 u69 69),Z3902,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1374 u89 89) u123 123),Z2022,Z2661⟩,⟨⟨Z792,Z3979,Z792,Z792⟩,(R u26 Z1500 26),(R u42 Z2237 42),(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 (R Z2909 u118 118) 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z4003,Z858,Z858⟩,Z1547,Z2274⟩,⟨⟨(R u71 Z308 71),Z3296,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,(R Z4095 u96 96),Z1004,Z1004⟩,Z1752,Z2395⟩,⟨⟨Z522,Z3611,Z522,Z522⟩,(R Z1187 u56 56),(R Z1900 u69 69),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z676 70),Z3926,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R u42 Z2121 42),Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 Z3093 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z4023,Z907,Z907⟩,(R Z1584 u96 96),Z2317⟩,⟨⟨Z368,Z3328,Z368,Z368⟩,⟨Z1045,Z4124,Z1045,Z1045⟩,Z1786,Z2418⟩,⟨⟨Z567,Z3746,Z567,Z567⟩,(R u26 Z1274 26),(R u70 Z1946 70),Z2594⟩,⟨⟨(R u71 Z717 71),Z3945,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1452 u61 61) u157 157),(R (R Z2191 u59 59) u171 171),(R u54 Z2758 54)⟩⟩,⟨⟨⟨Z164,Z3221,Z164,Z164⟩,⟨Z942,Z4042,Z942,Z942⟩,(R u1 Z1650 1),(R u42 Z2340 42)⟩,⟨⟨(R u42 Z425 42),Z3390,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1086 70),Z4142,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1827,Z2444⟩,⟨⟨(R Z602 u5 5),Z3824,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1993 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z755,Z3965,Z755,Z755⟩,Z1485,(R u42 Z2225 42),Z2824⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3263 u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z978,Z4076,Z978,Z978⟩,Z1705,(R Z2377 u106 106)⟩,⟨⟨Z490,Z3500,Z490,Z490⟩,⟨(R u7 Z1130 7),Z4165,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,Z2472⟩,⟨⟨(R u6 Z635 6),Z3906,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u26 Z1378 26),(R u120 Z2043 120),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z802 1),Z3985,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1528 u90 90) u96 96),Z2241,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2927 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z4009,Z872,Z872⟩,Z1553,Z2278⟩,⟨⟨(R u71 Z312 71),(R u120 Z3304 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,(R Z4100 u96 96),Z1019,Z1019⟩,Z1763,Z2401⟩,⟨⟨Z532,Z3642,Z532,Z532⟩,(R Z1210 u96 96),(R u6 Z1912 6),Z2511⟩,⟨⟨Z686,Z3930,Z686,Z686⟩,Z1411,(R u42 Z2132 42),(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3158,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z4027,Z919,Z919⟩,Z1595,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3355,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z4129,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1796,Z2422⟩,⟨⟨Z574,Z3753,Z574,Z574⟩,(R u26 Z1286 26),(R u7 Z1962 7),Z2610⟩,⟨⟨(R u71 Z726 71),Z3951,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,(R (R Z2195 u59 59) u171 171),(R u54 Z2762 54)⟩⟩,⟨⟨⟨Z190,(R (R (R Z3234 u59 59) u61 61) u191 191),Z190,Z190⟩,⟨Z950,Z4047,Z950,Z950⟩,(R u1 Z1659 1),Z2345⟩,⟨⟨(R u42 Z434 42),Z3430,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1097 70),Z4147,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1833,(R Z2459 u176 176)⟩,⟨⟨Z610,Z3868,Z610,Z610⟩,Z1353,(R u71 Z2000 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z763,Z3969,Z763,Z763⟩,Z1490,Z2229,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3268,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z984,Z4081,Z984,Z984⟩,Z1720,Z2382⟩,⟨⟨Z499,Z3519,Z499,Z499⟩,(R u71 Z1146 71),(R Z1874 u5 5),Z2480⟩,⟨⟨(R u6 Z647 6),Z3912,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1382,(R u120 Z2051 120),(R u120 Z2679 120)⟩,⟨⟨(R u1 Z811 1),(R Z3989 u96 96),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1534,Z2255,Z2858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2894 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3996,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1539,Z2266⟩,⟨⟨(R u7 Z294 7),Z3277,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z995,Z4087,Z995,Z995⟩,(R Z1743 u106 106),Z2387⟩,⟨⟨Z506,Z3546,Z506,Z506⟩,(R u71 Z1155 71),Z1883,Z2486⟩,⟨⟨(R u70 Z661 70),Z3919,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u26 Z1388 26),(R u57 (R u42 Z2072 42) 57),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 (R u121 Z2977 121) 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z896 u90 90),Z4014,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1575,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3319,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z4106,Z1032,Z1032⟩,Z1774,Z2410⟩,⟨⟨(R Z551 u140 140),Z3661,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u57 Z1229 57),(R u6 Z1923 6),(R u54 Z2560 54)⟩,⟨⟨(R u7 Z697 7),Z3937,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1427 u90 90) u96 96),(R (R (R u42 Z2142 42) u58 58) u170 170),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u122 Z3197 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,Z4034,Z928,Z928⟩,(R Z1610 u160 160),Z2332⟩,⟨⟨(R Z391 u137 137),Z3378,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1065 6),Z4134,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1804,Z2432⟩,⟨⟨Z579,Z3810,Z579,Z579⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u7 Z1973 7),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z735,Z3956,Z735,Z735⟩,(R Z1478 u125 125),(R (R Z2217 u105 105) u123 123),Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3247,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z963,Z4068,Z963,Z963⟩,(R (R Z1687 u105 105) u113 113),Z2358⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3469,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u7 Z1118 7),Z4153,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1842,Z2464⟩,⟨⟨Z619,Z3899,Z619,Z619⟩,(R (R Z1371 u89 89) u123 123),Z2011,Z2655⟩,⟨⟨(R Z789 u96 96),Z3976,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1496,(R u42 Z2234 42),(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 (R Z2906 u118 118) 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z850 26),Z4000,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1544,(R Z2270 u106 106)⟩,⟨⟨(R u71 Z301 71),(R u120 Z3292 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,(R Z4092 u96 96),Z1001,Z1001⟩,Z1748,Z2392⟩,⟨⟨Z516,Z3602,Z516,Z516⟩,Z1168,Z1890,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z670 70),Z3923,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1392,(R u57 Z2080 57),(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 Z3090 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,(R Z4019 u96 96),Z902,Z902⟩,(R Z1581 u96 96),Z2304⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3323,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,Z4111,Z1039,Z1039⟩,Z1780,Z2414⟩,⟨⟨Z560,Z3689,Z560,Z560⟩,(R u57 Z1235 57),(R u70 Z1938 70),Z2583⟩,⟨⟨(R u7 Z704 7),Z3942,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1449 u157 157),Z2183,(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨Z161,Z3211,Z161,Z161⟩,⟨Z935,Z4039,Z935,Z935⟩,Z1640,(R u42 Z2336 42)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3385,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1074 6),Z4139,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1824 u164 164),Z2436⟩,⟨⟨Z596,Z3818,Z596,Z596⟩,Z1336,(R u7 Z1978 7),Z2630⟩,⟨⟨Z749,Z3962,Z749,Z749⟩,(R u26 Z1482 26),(R (R Z2222 u105 105) u123 123),Z2820⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3260 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z975 u148 148),Z4072,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u42 Z1698 42),Z2369⟩,⟨⟨Z480,Z3489,Z480,Z480⟩,⟨(R u7 Z1126 7),Z4159,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1849,Z2469⟩,⟨⟨(R Z628 u69 69),Z3903,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R Z2034 u56 56),Z2662⟩,⟨⟨(R u1 Z795 1),Z3980,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1505,(R u42 Z2238 42),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2910 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z860 26),Z4004,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1549,(R Z2275 u106 106)⟩,⟨⟨(R u71 Z309 71),(R u120 Z3298 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1005,(R Z4096 u96 96),Z1005,Z1005⟩,Z1754,Z2396⟩,⟨⟨Z526,Z3613,Z526,Z526⟩,(R u120 Z1193 120),(R Z1901 u69 69),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z677 70),Z3927,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1400,(R u42 Z2122 42),Z2697⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3094 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z909,Z4024,Z909,Z909⟩,(R Z1585 u96 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3351,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z4125,Z1048,Z1048⟩,Z1789,Z2419⟩,⟨⟨Z569,Z3749,Z569,Z569⟩,(R u26 Z1275 26),(R u70 Z1949 70),Z2601⟩,⟨⟨(R u71 Z720 71),Z3946,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1453 u61 61) u157 157),(R Z2192 u171 171),(R u54 Z2759 54)⟩⟩,⟨⟨⟨Z187,Z3231,Z187,Z187⟩,⟨Z945,Z4043,Z945,Z945⟩,(R u1 Z1653 1),(R u42 Z2341 42)⟩,⟨⟨(R u42 Z428 42),Z3424,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1089 70),Z4144,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,(R Z2456 u176 176)⟩,⟨⟨(R Z604 u5 5),Z3825,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1994 71),(R Z2643 u113 113)⟩,⟨⟨Z758,Z3966,Z758,Z758⟩,(R u26 Z1486 26),(R u42 Z2226 42),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3264,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,(R Z4077 u96 96),Z979,Z979⟩,(R u42 Z1707 42),(R Z2378 u106 106)⟩,⟨⟨Z493,Z3501,Z493,Z493⟩,⟨(R u71 Z1139 71),Z4166,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1860,Z2473⟩,⟨⟨(R u6 Z638 6),Z3909,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u26 Z1379 26),(R u120 Z2045 120),Z2676⟩,⟨⟨(R u1 Z804 1),Z3986,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1529 u90 90) u96 96),Z2242,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2928 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z4010,Z875,Z875⟩,Z1555,Z2280⟩,⟨⟨(R u71 Z313 71),(R u120 Z3307 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,(R Z4101 u96 96),Z1022,Z1022⟩,Z1768,Z2404⟩,⟨⟨Z534,Z3644,Z534,Z534⟩,(R u57 (R u26 Z1220 26) 57),(R u54 (R u6 Z1915 6) 54),Z2541⟩,⟨⟨(R u7 Z688 7),Z3933,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1421,(R u42 Z2135 42),(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u54 Z3172 54),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z4029,Z921,Z921⟩,Z1597,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3372,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),Z4130,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1797,Z2424⟩,⟨⟨Z575,Z3754,Z575,Z575⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u7 Z1965 7),Z2613⟩,⟨⟨(R u71 Z727 71),Z3952,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,(R (R Z2196 u59 59) u171 171),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3236 u59 59) u191 191),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z4063,Z951,Z951⟩,(R Z1661 u161 161),(R u42 Z2346 42)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3441,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u70 Z1100 70),Z4148,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1834,(R Z2460 u176 176)⟩,⟨⟨Z612,Z3895,Z612,Z612⟩,Z1354,(R u71 Z2002 71),Z2647⟩,⟨⟨Z769,Z3970,Z769,Z769⟩,Z1491,Z2230,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3270,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z986,Z4082,Z986,Z986⟩,Z1722,Z2383⟩,⟨⟨Z500,Z3521,Z500,Z500⟩,(R u71 Z1148 71),(R Z1875 u5 5),Z2482⟩,⟨⟨(R u6 Z648 6),(R Z3913 u96 96),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1384,(R u120 Z2054 120),(R u120 Z2680 120)⟩,⟨⟨(R Z814 u145 145),(R Z3990 u96 96),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1535,Z2256,(R u120 Z2890 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2902 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z3997,Z845,Z845⟩,Z1540,Z2267⟩,⟨⟨(R u7 Z295 7),Z3280,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z4088,Z998,Z998⟩,(R Z1744 u106 106),Z2388⟩,⟨⟨Z507,Z3548,Z507,Z507⟩,(R u71 Z1156 71),Z1884,Z2487⟩,⟨⟨(R u70 Z664 70),Z3920,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1389 26),(R u57 (R u42 Z2074 42) 57),(R u120 Z2685 120)⟩⟩,⟨⟨⟨Z35,(R u122 (R (R Z2998 u90 90) u106 106) 122),Z35,Z35⟩,⟨(R Z897 u90 90),Z4015,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1576,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3320,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z4107,Z1034,Z1034⟩,Z1775,Z2411⟩,⟨⟨(R Z552 u140 140),Z3663,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1231 57),(R u54 (R u6 Z1924 6) 54),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z700 7),Z3938,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3200,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z929,(R Z4035 u96 96),Z929,Z929⟩,(R Z1611 u160 160),Z2333⟩,⟨⟨(R u65 Z396 65),Z3380,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4135,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R Z1820 u164 164),Z2433⟩,⟨⟨Z580,Z3811,Z580,Z580⟩,Z1322,(R u7 Z1974 7),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z739,Z3959,Z739,Z739⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2219 u105 105) u123 123),Z2817⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3257,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z964,Z4069,Z964,Z964⟩,Z1693,Z2359⟩,⟨⟨Z474,Z3470,Z474,Z474⟩,⟨(R u7 Z1120 7),Z4155,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1846,Z2466⟩,⟨⟨Z622,Z3900,Z622,Z622⟩,(R (R Z1372 u89 89) u123 123),Z2012,Z2656⟩,⟨⟨(R Z790 u96 96),Z3977,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1497,(R u42 Z2235 42),(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 (R Z2907 u118 118) 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z854 26),Z4001,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1545,(R Z2272 u106 106)⟩,⟨⟨(R u71 Z302 71),Z3293,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,(R Z4093 u96 96),Z1002,Z1002⟩,Z1749,Z2393⟩,⟨⟨Z519,Z3606,Z519,Z519⟩,Z1174,Z1892,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z673 70),Z3924,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1393,(R u57 Z2081 57),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u122 Z3091 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z903,Z4020,Z903,Z903⟩,(R Z1582 u96 96),Z2306⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3325,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z4112,Z1041,Z1041⟩,Z1783,Z2415⟩,⟨⟨Z561,Z3690,Z561,Z561⟩,(R u26 Z1271 26),(R u70 Z1940 70),(R u122 Z2587 122)⟩,⟨⟨(R u7 Z706 7),Z3943,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1450 u61 61) u157 157),Z2185,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨Z162,Z3219,Z162,Z162⟩,⟨Z937,Z4040,Z937,Z937⟩,(R u1 Z1644 1),Z2337⟩,⟨⟨Z421,Z3386,Z421,Z421⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4140,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1825 u164 164),Z2437⟩,⟨⟨Z599,Z3820,Z599,Z599⟩,Z1339,(R u71 Z1988 71),Z2639⟩,⟨⟨Z751,Z3963,Z751,Z751⟩,Z1483,Z2223,Z2821⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3261 u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z976 u148 148),Z4074,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u42 Z1701 42),Z2371⟩,⟨⟨Z481,Z3491,Z481,Z481⟩,⟨(R u7 Z1127 7),Z4160,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1850,Z2470⟩,⟨⟨(R Z632 u69 69),Z3904,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u26 Z1376 26),(R Z2035 u56 56),Z2663⟩,⟨⟨(R u1 Z798 1),Z3981,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1516,(R u42 Z2239 42),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 (R Z2911 u118 118) 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z863 26),Z4005,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1550,Z2276⟩,⟨⟨(R u71 Z310 71),(R u120 Z3301 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1011,(R Z4097 u96 96),Z1011,Z1011⟩,Z1757,Z2398⟩,⟨⟨Z527,Z3632,Z527,Z527⟩,(R u120 Z1196 120),(R Z1902 u69 69),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z679 70),Z3928,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1409,(R u42 Z2124 42),Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3095,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z913,Z4025,Z913,Z913⟩,Z1589,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z373 1),Z3352,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z4126,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1794,Z2420⟩,⟨⟨Z570,Z3750,Z570,Z570⟩,(R u26 Z1277 26),(R Z1952 u118 118),Z2606⟩,⟨⟨(R u71 Z721 71),Z3949,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2193 u59 59) u171 171),(R u54 Z2760 54)⟩⟩,⟨⟨⟨Z188,(R (R (R Z3232 u59 59) u61 61) u191 191),Z188,Z188⟩,⟨Z947,Z4045,Z947,Z947⟩,(R u1 Z1655 1),(R u42 Z2342 42)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3425,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1091 70),Z4145,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1829,(R Z2457 u176 176)⟩,⟨⟨Z607,Z3854,Z607,Z607⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1997 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z760,Z3967,Z760,Z760⟩,(R u26 Z1487 26),(R u42 Z2227 42),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3265,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,Z4078,Z982,Z982⟩,(R u42 Z1710 42),(R Z2380 u106 106)⟩,⟨⟨Z495,Z3505,Z495,Z495⟩,⟨(R u71 Z1142 71),Z4167,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1866,Z2475⟩,⟨⟨(R u6 Z642 6),Z3910,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1380,Z2048,Z2677⟩,⟨⟨(R u1 Z806 1),Z3987,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1530 u90 90) u96 96),Z2243,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z4011,Z884,Z884⟩,Z1571,Z2283⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3313 u96 96),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z4103,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1769,Z2406⟩,⟨⟨Z537,Z3645,Z537,Z537⟩,(R u57 (R u26 Z1223 26) 57),(R u6 Z1918 6),(R u54 Z2547 54)⟩,⟨⟨(R u7 Z691 7),Z3934,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1422 u90 90) u96 96),(R (R (R u42 Z2138 42) u58 58) u170 170),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u54 Z3178 54),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,Z4030,Z924,Z924⟩,Z1601,Z2329⟩,⟨⟨(R u1 Z382 1),Z3373,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,Z4131,Z1057,Z1057⟩,Z1798,Z2425⟩,⟨⟨Z576,Z3756,Z576,Z576⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u7 Z1967 7),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),(R Z3953 u96 96),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,Z2201,(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,(R Z4064 u96 96),Z952,Z952⟩,(R u65 Z1670 65),(R u42 Z2348 42)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3443,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨(R Z1105 u118 118),Z4150,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1837,(R Z2461 u176 176)⟩,⟨⟨Z613,Z3896,Z613,Z613⟩,Z1356,(R u71 Z2003 71),Z2649⟩,⟨⟨Z772,Z3973,Z772,Z772⟩,(R u26 Z1492 26),Z2231,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3271,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z988,Z4083,Z988,Z988⟩,Z1731,Z2384⟩,⟨⟨Z501,Z3522,Z501,Z501⟩,(R u71 Z1150 71),(R Z1876 u5 5),Z2483⟩,⟨⟨(R u6 Z650 6),(R Z3914 u96 96),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,Z2059,Z2681⟩,⟨⟨(R u65 Z821 65),Z3991,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1536,Z2257,(R u120 Z2891 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2903 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u26 Z847 26),Z3998,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1541,Z2268⟩,⟨⟨(R u7 Z297 7),Z3283,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z4089,Z999,Z999⟩,(R Z1745 u106 106),Z2389⟩,⟨⟨Z510,Z3550,Z510,Z510⟩,Z1158,Z1886,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z667 70),Z3921,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u26 Z1390 26),(R u57 Z2076 57),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3052,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z4017,Z898,Z898⟩,Z1578,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3321,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z4108,Z1035,Z1035⟩,Z1777,Z2412⟩,⟨⟨(R Z553 u140 140),Z3665,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1232 57),(R u54 (R u6 Z1925 6) 54),(R u122 Z2581 122)⟩,⟨⟨(R u7 Z701 7),Z3940,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1434,Z2170,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u122 Z3203 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z4036,Z931,Z931⟩,(R Z1612 u160 160),(R u42 Z2334 42)⟩,⟨⟨(R u65 Z399 65),Z3382,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4137,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1821 u164 164),Z2434⟩,⟨⟨Z586,Z3816,Z586,Z586⟩,Z1333,(R u7 Z1976 7),Z2626⟩,⟨⟨Z745,Z3960,Z745,Z745⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),Z2818⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3258 u123 123) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z972 u148 148),Z4070,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u42 Z1695 42),Z2363⟩,⟨⟨Z477,Z3471,Z477,Z477⟩,⟨(R u7 Z1122 7),Z4156,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1847,Z2467⟩,⟨⟨Z625,Z3901,Z625,Z625⟩,(R Z1373 u123 123),Z2016,Z2657⟩,⟨⟨(R Z791 u96 96),Z3978,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u26 Z1499 26),(R u42 Z2236 42),(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 (R Z2908 u118 118) 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u26 Z856 26),Z4002,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1546,(R Z2273 u106 106)⟩,⟨⟨(R u71 Z303 71),(R u120 Z3295 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,(R Z4094 u96 96),Z1003,Z1003⟩,Z1751,Z2394⟩,⟨⟨Z521,Z3610,Z521,Z521⟩,(R Z1186 u56 56),Z1895,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z674 70),Z3925,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1394,(R u57 Z2083 57),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 Z3092 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z4022,Z905,Z905⟩,(R Z1583 u96 96),Z2311⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3327,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,Z4123,Z1043,Z1043⟩,Z1784,Z2416⟩,⟨⟨Z563,Z3696,Z563,Z563⟩,(R u26 Z1272 26),(R u70 Z1944 70),(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u71 Z714 71),Z3944,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1451 u61 61) u157 157),Z2188,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z163,Z3220,Z163,Z163⟩,⟨Z939,Z4041,Z939,Z939⟩,(R u1 Z1647 1),Z2339⟩,⟨⟨(R u26 Z424 26),Z3388,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4141,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1826,Z2439⟩,⟨⟨(R Z601 u5 5),Z3823,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1991 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z752,Z3964,Z752,Z752⟩,Z1484,(R u42 Z2224 42),Z2823⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3262 u123 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z977 u148 148),Z4075,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u42 Z1704 42),(R Z2376 u106 106)⟩,⟨⟨Z484,Z3498,Z484,Z484⟩,⟨(R u7 Z1129 7),Z4161,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1851,Z2471⟩,⟨⟨Z633,Z3905,Z633,Z633⟩,(R u26 Z1377 26),Z2042,Z2667⟩,⟨⟨(R u1 Z800 1),Z3982,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1517,Z2240,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2926 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z4006,Z868,Z868⟩,Z1552,Z2277⟩,⟨⟨(R u71 Z311 71),Z3302,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,(R Z4099 u96 96),Z1013,Z1013⟩,Z1760,Z2399⟩,⟨⟨Z528,Z3641,Z528,Z528⟩,(R u120 Z1202 120),Z1905,(R u57 Z2506 57)⟩,⟨⟨Z682,Z3929,Z682,Z682⟩,Z1410,(R u42 Z2126 42),(R u54 Z2701 54)⟩⟩,⟨⟨⟨Z88,(R Z3103 u123 123),Z88,Z88⟩,⟨Z916,Z4026,Z916,Z916⟩,Z1590,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z376 1),Z3353,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z4127,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1795,Z2421⟩,⟨⟨Z572,Z3752,Z572,Z572⟩,(R u26 Z1281 26),Z1958,Z2607⟩,⟨⟨(R u71 Z723 71),Z3950,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,(R (R Z2194 u59 59) u171 171),(R u54 Z2761 54)⟩⟩,⟨⟨⟨Z189,(R (R (R Z3233 u59 59) u61 61) u191 191),Z189,Z189⟩,⟨Z949,Z4046,Z949,Z949⟩,(R u1 Z1656 1),Z2343⟩,⟨⟨(R u26 Z433 26),Z3427,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1095 70),Z4146,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1832,(R Z2458 u176 176)⟩,⟨⟨Z609,Z3866,Z609,Z609⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1999 71),(R Z2645 u123 123)⟩,⟨⟨Z761,Z3968,Z761,Z761⟩,(R u26 Z1488 26),Z2228,(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3267,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z983,Z4080,Z983,Z983⟩,Z1716,(R Z2381 u106 106)⟩,⟨⟨Z496,Z3517,Z496,Z496⟩,(R u71 Z1144 71),Z1869,Z2477⟩,⟨⟨(R u6 Z644 6),Z3911,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1381,(R u120 Z2049 120),(R u120 Z2678 120)⟩,⟨⟨(R u1 Z808 1),Z3988,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1533 u90 90) u96 96),Z2254,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 (R u121 Z2973 121) 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z892 u90 90),Z4012,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1572,Z2289⟩,⟨⟨Z315,Z3317,Z315,Z315⟩,⟨(R Z1027 u5 5),Z4104,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1772,Z2408⟩,⟨⟨Z538,Z3647,Z538,Z538⟩,(R u57 (R u26 Z1225 26) 57),(R u6 Z1920 6),(R u54 Z2548 54)⟩,⟨⟨(R u7 Z694 7),Z3935,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1423 u90 90) u96 96),(R (R (R u42 Z2140 42) u58 58) u170 170),Z2712⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3181 u58 58) u61 61) u190 190),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z4031,Z925,Z925⟩,(R Z1608 u160 160),(R u42 Z2330 42)⟩,⟨⟨(R u1 Z383 1),Z3375,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),Z4132,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1799,Z2427⟩,⟨⟨Z577,Z3757,Z577,Z577⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u7 Z1968 7),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z730 71),(R Z3954 u96 96),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1476 u89 89) u125 125),Z2203,(R (R u54 Z2776 54) u56 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3245,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z957,Z4065,Z957,Z957⟩,(R u65 Z1673 65),Z2353⟩,⟨⟨(R (R Z471 u90 90) u106 106),Z3445,(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,⟨Z1110,Z4151,Z1110,Z1110⟩,Z1839,Z2462⟩,⟨⟨Z616,Z3897,Z616,Z616⟩,Z1365,(R u71 Z2004 71),Z2650⟩,⟨⟨Z778,Z3974,Z778,Z778⟩,(R u26 Z1493 26),Z2232,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3274,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z992,Z4084,Z992,Z992⟩,(R Z1741 u106 106),Z2385⟩,⟨⟨Z503,Z3524,Z503,Z503⟩,(R u71 Z1152 71),Z1880,Z2484⟩,⟨⟨(R u6 Z651 6),Z3915,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u26 Z1386 26),(R u57 (R u42 Z2067 42) 57),Z2682⟩,⟨⟨(R u65 Z824 65),Z3992,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1537,Z2258,(R u120 Z2892 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
