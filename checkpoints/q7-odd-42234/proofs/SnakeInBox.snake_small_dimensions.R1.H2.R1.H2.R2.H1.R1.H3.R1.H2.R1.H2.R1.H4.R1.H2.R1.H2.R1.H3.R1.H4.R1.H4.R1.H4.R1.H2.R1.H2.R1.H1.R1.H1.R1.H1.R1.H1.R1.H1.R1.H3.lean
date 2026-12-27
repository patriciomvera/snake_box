import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2388823 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9298240007368015970476) (lf 286739) (lf 286739)) (node (lf 1035927981531652258) (lf 100066832859176) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 9371810785588751483038) (lf 52233044189211)) (node (node (lf 117110136283283) (lf 132507057856689) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218155) (lf 116561655005256) (lf 15906218155) (lf 15906218155)) (lf 1026937276696404162) (lf 69825498701903)) (node (node (lf 2214830107) (lf 3227907) (lf 2214830107) (lf 2214830107)) (lf 837769598329962642) (lf 129207314784459) (lf 486445941139456068)) (node (node (lf 1335331) (lf 3309887) (lf 1335331) (lf 1335331)) (lf 32989308600346) (lf 12396716473473078771788) (lf 1080992019110232232))) (node (node (node (lf 13423149193) (lf 69826438324303) (lf 13423149193) (lf 13423149193)) (node (lf 128105521160359) (lf 105565196386356) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744817) (lf 999920078253801626)) (node (node (lf 86871620378770) (lf 68726792364093) (lf 86871620378770) (lf 86871620378770)) (node (lf 4058562945784431853606) (lf 131955623329876) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 126457663258823) (lf 1144037465621381278)) (node (node (lf 990879889489084564) (lf 3211535) (lf 990879889489084564) (lf 990879889489084564)) (lf 34088619008022) (lf 6241755205) (lf 495453140528414790)) (node (node (lf 55528088969251) (lf 3178833) (lf 55528088969251) (lf 55528088969251)) (lf 35738221977629) (lf 6107603027) (lf 131407546245291))) (node (node (node (lf 13825851550) (lf 140203773485287) (lf 13825851550) (lf 13825851550)) (node (lf 1400875) (lf 1490998) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 68725987057741)) (node (node (lf 101715631349909) (lf 8523726910) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737416605737) (lf 139652607492186) (lf 35737416605737) (lf 35737416605737)) (lf 119311039013063) (lf 141302345490649)) (node (node (lf 10671579287) (lf 3277083) (lf 10671579287) (lf 10671579287)) (lf 3825655833) (lf 5436465227) (lf 7047274597)) (node (node (lf 125905692598437) (lf 3228003) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956079) (lf 414379549934518292) (lf 68726792478797))) (node (node (node (lf 46730922074131) (lf 62129722499121) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053937981860438178) (lf 126456320278586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11953868503918762827842) (lf 139103053766813)) (node (node (lf 10404368998033204142098) (lf 141304358904033) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132504104607917) (lf 131957099724906) (lf 132504104607917) (lf 132504104607917)) (lf 8560226109437932765320) (lf 9445746396616225063072)) (node (node (lf 10625756967207516225564) (lf 3260715) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115288703145) (lf 16040714443) (lf 7584161833)) (node (node (lf 10846928735012546469922) (lf 98966247473176) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 140200686117051) (lf 48933972287513) (lf 132507057873069)))) (node (node (node (node (lf 1335443) (lf 62129856929895) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 116559507521576) (lf 31338833158153) (lf 31338833158153)) (lf 35738356260913) (lf 52232909905947)) (node (node (lf 117110136348821) (lf 141303419314385) (lf 117110136348821) (lf 117110136348821)) (node (lf 1062946280693907620) (lf 125357748158536) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 56629748359235) (lf 12913153249393756454942)) (node (node (lf 2214830101) (lf 3350935) (lf 2214830101) (lf 2214830101)) (lf 32989107363876) (lf 129207314768067) (lf 130307766132933)) (node (node (lf 2886000675) (lf 3227973) (lf 2886000675) (lf 2886000675)) (lf 12550758555) (lf 123709085573321) (lf 61030211084331))) (node (node (node (lf 147339658756124) (lf 110620845065368920025317422) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104984289445) (lf 119858847760436) (lf 128104984289445) (lf 128104984289445)) (lf 869299194036617376) (lf 53332555817045)) (node (node (lf 18143619768341) (lf 68726725247036) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040468655) (lf 1835104) (lf 16040468655) (lf 16040468655)) (lf 40136939708425) (lf 53332690051105)) (node (node (lf 4228128799) (lf 3326223) (lf 4228128799) (lf 4228128799)) (lf 105015642742935) (lf 14027432139) (lf 495452590436827174)) (node (node (lf 55528357437477) (lf 3277139) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 6107586579) (lf 130857723322538))) (node (node (node (lf 5570207763) (lf 140203773485231) (lf 5570207763) (lf 5570207763)) (node (lf 10994520702001000833058) (lf 126456051843126) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624729795) (lf 105180088500219139439820828)) (node (node (lf 119309428072601) (lf 141304358887647) (lf 119309428072601) (lf 119309428072601)) (node (lf 11215908654132681343016) (lf 131956428636256) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 119310502125705) (lf 141302345490593)) (node (node (lf 14966579351) (lf 3326241) (lf 14966579351) (lf 14966579351)) (lf 31339638497305) (lf 5302214727) (lf 62129454243913)) (node (node (lf 1026915284316102818) (lf 3195245) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 69823216705591) (lf 121510330671253) (lf 62129722662957))) (node (node (node (lf 29139004497941) (lf 508967238012370992) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703019) (lf 139650460008506) (lf 3288703019) (lf 3288703019)) (lf 112713432342723) (lf 139103322218701)) (node (node (lf 102814874558611) (lf 141304224686273) (lf 102814874558611) (lf 102814874558611)) (node (lf 1080969475564880044) (lf 139654083887216) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1663051) (lf 6778806307)) (node (node (lf 106113677910169) (lf 3244337) (lf 106113677910169) (lf 106113677910169)) (lf 864792845495992488) (lf 8781650092566125297862) (lf 128108608659657)) (node (node (lf 100616656707747) (lf 109961363914776) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117039) (lf 6510288921) (lf 139104127639757)))) (node (node (node (node (lf 1122313) (lf 69826572574823) (lf 1122313) (lf 1122313)) (node (lf 3837174995301750325256) (lf 125355600674856) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064666533936) (lf 414381199000682522)) (node (node (lf 1237015) (lf 9445818464107210014896) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 138551887888456) (lf 4228259887) (lf 4228259887)) (lf 12027736546106405347394) (lf 123710025195679)) (node (node (lf 6241361941) (lf 3326217) (lf 6241361941) (lf 6241361941)) (lf 270246767524872212) (lf 1679437) (lf 129757943210148)) (node (node (lf 11208532131) (lf 3211591) (lf 11208532131) (lf 11208532131)) (lf 35738222026781) (lf 132505178579145) (lf 61030076801067))) (node (node (node (lf 13691617436) (lf 140203907735787) (lf 13691617436) (lf 13691617436)) (node (lf 128104984289417) (lf 128654940913716) (lf 128104984289417) (lf 128104984289417)) (lf 9445602264933327044768) (lf 51133398294605)) (node (node (lf 3246879176145877778452) (lf 17181941996) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 12819226791) (lf 1966192) (lf 12819226791) (lf 12819226791)) (lf 3837319128084159971396) (lf 436900847076180000)) (node (node (lf 6375596059) (lf 3277077) (lf 6375596059) (lf 6375596059)) (lf 31339772813353) (lf 14027432133) (lf 131407143297191)) (node (node (lf 10773348923201055662114) (lf 3293533) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1564735) (lf 51132995624981) (lf 1941613))) (node (node (node (lf 10134659219) (lf 9372026984762366017710) (lf 10134659219) (lf 10134659219)) (node (lf 102816082665643) (lf 139650191573046) (lf 102816082665643) (lf 102816082665643)) (lf 55530236715075) (lf 123709890978005)) (node (node (lf 7969822186296669536392) (lf 140754603065566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97318524526761) (lf 128658162139236) (lf 97318524526761) (lf 97318524526761)) (lf 114912455598217) (lf 141302345441489)) (node (node (lf 53328528793625) (lf 3309861) (lf 53328528793625) (lf 53328528793625)) (lf 4362543145) (lf 7449731143) (lf 57731273269289)) (node (node (lf 30239321546787) (lf 3162479) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672799) (lf 118761551593620) (lf 68726792429613))) (node (node (node (lf 10182836931263069331474) (lf 132507192107217) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288703013) (lf 119859653066816) (lf 3288703013) (lf 3288703013)) (lf 125907840311491) (lf 8265136760400524181660)) (node (node (lf 120407194820755) (lf 1157564759124345024) (lf 120407194820755) (lf 120407194820755)) (lf 1532085) (lf 12175256455500821782594) (lf 7181459523)) (node (node (lf 123705863938201) (lf 3178813) (lf 123705863938201) (lf 123705863938201)) (lf 864792845361676440) (lf 62127843434569) (lf 128108608430249)) (node (node (lf 127005875314855) (lf 123155503644696) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866551) (lf 119311307448473) (lf 132507057823917)))) (node (node (node (node (lf 145140367032329) (lf 69826572574767) (lf 145140367032329) (lf 145140367032329)) (node (lf 92919941079177) (lf 138549740404776) (lf 92919941079177) (lf 92919941079177)) (lf 106115691389105) (lf 121510733373595)) (node (node (lf 1252030385236402194) (lf 9445818463007429755056) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 7449468971) (lf 123159530176596) (lf 7449468971) (lf 7449468971)) (lf 127007486189767) (lf 140202699612319)) (node (node (lf 14832345243) (lf 3260685) (lf 14832345243) (lf 14832345243)) (lf 101167217803412) (lf 7315497035) (lf 1892455)) (node (node (lf 1368227) (lf 3195211) (lf 1368227) (lf 1368227)) (lf 68723570860085) (lf 1080978823360118984) (lf 495455339819909162))) (node (node (node (lf 148439304618014) (lf 132507192058063) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560081976655523119240) (lf 102266795671606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033730115) (lf 68725718605853)) (node (node (lf 88520954929301) (lf 140754468831452) (lf 88520954929301) (lf 88520954929301)) (node (lf 1450033) (lf 125358956118106) (lf 1450033) (lf 1450033)) (lf 114912455614661) (lf 123710025212113)) (node (node (lf 10805829787) (lf 3277079) (lf 10805829787) (lf 10805829787)) (lf 35737953558553) (lf 15906480325) (lf 127558852591782)) (node (node (lf 99517413499043) (lf 3277151) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956091) (lf 414379549934633028) (lf 62129722712109))) (node (node (node (lf 1237139) (lf 9372022478413690945710) (lf 1237139) (lf 1237139)) (node (lf 129204361715875) (lf 1523770) (lf 129204361715875) (lf 129204361715875)) (lf 46734412161093) (lf 121510733455565)) (node (node (lf 50031738724379) (lf 140203706269886) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030849705) (lf 128658296356966) (lf 132503030849705) (lf 132503030849705)) (lf 128107668971721) (lf 8302034753247350751392)) (node (node (lf 53330676293661) (lf 3309863) (lf 53330676293661) (lf 53330676293661)) (lf 106115288719541) (lf 14966989007) (lf 7047258185)) (node (node (lf 56628540153895) (lf 3252619) (lf 56628540153895) (lf 56628540153895)) (lf 96114251522628260181950494) (lf 53332287332425) (lf 110016824868412175078228012))) (node (node (node (lf 99516071190675) (lf 141303419363537) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234853) (lf 128655746220096) (lf 7315234853) (lf 7315234853)) (lf 125908377215173) (lf 1826911)) (node (node (lf 981871590655615122) (lf 3162371) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499299) (lf 120410416455883) (lf 59930162520133)) (node (node (lf 1008894837821505688) (lf 3309885) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 33539064422427) (lf 62128917192781) (lf 132506789159081)) (node (node (lf 127005875364007) (lf 131951596797976) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 119311240331416) (lf 139104127590573))))) (node (node (node (node (node (lf 548883) (lf 9298226494919463764140) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 9371810785588483047582) (lf 51133398278219)) (node (node (lf 99516339658901) (lf 141303419347153) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 1638472) (lf 11879686309) (lf 11879686309)) (lf 1026937276964839618) (lf 69825498701855)) (node (node (lf 1946378261) (lf 3260675) (lf 1946378261) (lf 1946378261)) (lf 1482805) (lf 120410416439491) (lf 486445941139456036)) (node (node (lf 2617548835) (lf 3350935) (lf 2617548835) (lf 2617548835)) (lf 34088820228122) (lf 12396716473473078771784) (lf 1080992018976014504))) (node (node (node (lf 368669) (lf 69826438324271) (lf 368669) (lf 368669)) (node (lf 128104447402121) (lf 109963242962996) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744801) (lf 120960977551514)) (node (node (lf 100065759912082) (lf 8389492828) (lf 100065759912082) (lf 100065759912082)) (node (lf 11879702699) (lf 138552693194836) (lf 11879702699) (lf 11879702699)) (lf 126457663250626) (lf 1144036915530023070)) (node (node (lf 1302559) (lf 3244303) (lf 1302559) (lf 1302559)) (lf 30790016876566) (lf 7315497029) (lf 495453140528414758)) (node (node (lf 29140078338083) (lf 3211601) (lf 29140078338083) (lf 29140078338083)) (lf 68723839311925) (lf 5704933443) (lf 130307900137643))) (node (node (node (lf 1204243) (lf 131407411994831) (lf 1204243) (lf 1204243)) (node (lf 58827831877675) (lf 119858981978166) (lf 58827831877675) (lf 58827831877675)) (lf 6644359235) (lf 68725987057693)) (node (node (lf 119307817394325) (lf 8523595838) (lf 119307817394325) (lf 119307817394325)) (node (lf 62125695672361) (lf 125359358771296) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035271) (lf 123710025179297)) (node (node (lf 12819095707) (lf 3178785) (lf 12819095707) (lf 12819095707)) (lf 35737953542185) (lf 5436465223) (lf 57731273498697)) (node (node (lf 125906229469349) (lf 3309923) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956063) (lf 121510599237829) (lf 68726792478765))) (node (node (node (lf 29139004465171) (lf 508967238281003088) (lf 29139004465171) (lf 29139004465171)) (node (lf 1053944578930204834) (lf 128655343566906) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11953940561512800755778) (lf 123709890928845)) (node (node (lf 87421711769747) (lf 141304358904001) (lf 87421711769747) (lf 87421711769747)) (node (lf 132504104607913) (lf 138554169589866) (lf 132504104607913) (lf 132504104607913)) (lf 8560262138234951729288) (lf 6913040483)) (node (node (lf 88521357631641) (lf 3309867) (lf 88521357631641) (lf 88521357631641)) (lf 106115288703129) (lf 14966972615) (lf 62129453998121)) (node (node (lf 10847144907794660253730) (lf 100065759117336) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115691372719) (lf 5973385241) (lf 139104127639781)))) (node (node (node (node (lf 1597587) (lf 69826572574827) (lf 1597587) (lf 1597587)) (node (lf 2066251531580122365960) (lf 1376296) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 35738356260897) (lf 423388948615282762)) (node (node (lf 810733705035423890) (lf 141303419314353) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 12913288357382577569822)) (node (node (lf 4093911069) (lf 3178761) (lf 4093911069) (lf 4093911069)) (lf 32989107363860) (lf 981897982156300482) (lf 130307766132901)) (node (node (lf 6644097059) (lf 3293509) (lf 6644097059) (lf 6644097059)) (lf 104466155389082) (lf 132505178595529) (lf 59930565173323))) (node (node (node (lf 1417373) (lf 110621361578709332567638062) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 123157382692916) (lf 128105521160357) (lf 128105521160357)) (lf 1153027620231119024) (lf 53332555817037)) (node (node (lf 18143619768329) (lf 68726725247036) (lf 18143619768329) (lf 18143619768329)) (node (lf 11745452199) (lf 1867876) (lf 11745452199) (lf 11745452199)) (lf 44535120453641) (lf 53332690018385)) (node (node (lf 6375612447) (lf 3178773) (lf 6375612447) (lf 6375612447)) (lf 855785096552431766) (lf 13758980293) (lf 131407277777095)) (node (node (lf 55528894308389) (lf 3178845) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 12470404363979179180050) (lf 1071986469458493610))) (node (node (node (lf 1812127763) (lf 140203773452495) (lf 1812127763) (lf 1812127763)) (node (lf 10994736874783114616866) (lf 128655075131446) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 111063963566275) (lf 105181121531399715726983196)) (node (node (lf 6789122479188201341064) (lf 141304358887615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11216124826914795126824) (lf 138553498501216) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 128106595147913) (lf 123709890961569)) (node (node (lf 14966841503) (lf 3178789) (lf 14966841503) (lf 14966841503)) (lf 3825639465) (lf 6375989323) (lf 62129454243881)) (node (node (lf 1026919682362613922) (lf 3244397) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 69823216705583) (lf 120960776315076) (lf 68727060930637))) (node (node (node (lf 46731190542357) (lf 508966138500743216) (lf 46731190542357) (lf 46731190542357)) (node (lf 3020251173) (lf 109964048269376) (lf 3020251173) (lf 3020251173)) (lf 117111478853827) (lf 139103322218653)) (node (node (lf 120407060603027) (lf 141304224555201) (lf 120407060603027) (lf 120407060603027)) (node (lf 1080969475564880040) (lf 139654889193596) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 58829979623499) (lf 7181492323)) (node (node (lf 123705863954585) (lf 3309873) (lf 123705863954585) (lf 123705863954585)) (lf 864792845495992472) (lf 1712209) (lf 128108608659625)) (node (node (lf 127004935774371) (lf 116558433779736) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117023) (lf 5973286937) (lf 139104127639725)))) (node (node (node (node (lf 40134926082057) (lf 62129856897103) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174995301750308872) (lf 126455112319016) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064666533920) (lf 423388398255423514)) (node (node (lf 30238247673875) (lf 8892402629997261095088) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449485359) (lf 139651399532616) (lf 7449485359) (lf 7449485359)) (lf 1468229558850871362) (lf 140202833862863)) (node (node (lf 6241624093) (lf 3178765) (lf 6241624093) (lf 6241624093)) (lf 12416622741) (lf 5436448843) (lf 127558718357668)) (node (node (lf 11476967587) (lf 3227975) (lf 11476967587) (lf 11476967587)) (lf 68723839311931) (lf 132506252353741) (lf 58830516477995))) (node (node (node (lf 385055) (lf 132507192090831) (lf 385055) (lf 385055)) (node (lf 128105521160329) (lf 131953475846196) (lf 128105521160329) (lf 128105521160329)) (lf 1153027619828400288) (lf 68725718605909)) (node (node (lf 3246879172297385738248) (lf 17181941980) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 16040452263) (lf 2064508) (lf 16040452263) (lf 16040452263)) (lf 3837319124235667931144) (lf 436900847076114464)) (node (node (lf 4228112407) (lf 3162391) (lf 4228112407) (lf 4228112407)) (lf 31339772813337) (lf 14832771277) (lf 130857454854342)) (node (node (lf 95119098552483) (lf 3342685) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244535) (lf 46734814781461) (lf 62129722712165))) (node (node (node (lf 10403094675) (lf 8855513644349823500462) (lf 10403094675) (lf 10403094675)) (node (lf 129204361732267) (lf 105565599039546) (lf 129204361732267) (lf 129204361732267)) (lf 46734412128323) (lf 123709890977997)) (node (node (lf 7969822190145161576584) (lf 140754603065534) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106114751783085) (lf 131956697071716) (lf 106114751783085) (lf 106114751783085)) (lf 128107668906181) (lf 123709622460577)) (node (node (lf 53330676293663) (lf 3162407) (lf 53330676293663) (lf 53330676293663)) (lf 4362543129) (lf 7449862223) (lf 7584161893)) (node (node (lf 56627600613411) (lf 3285391) (lf 56627600613411) (lf 56627600613411)) (lf 96111964126363120197550110) (lf 120960574849172) (lf 110016824881924623630630956))) (node (node (node (lf 10182981046451145187346) (lf 141303419363561) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4094042157) (lf 123158187999296) (lf 4094042157) (lf 4094042157)) (lf 125908377182403) (lf 9298167940976811278492)) (node (node (lf 120409073901723) (lf 1157564759124213952) (lf 120409073901723) (lf 120409073901723)) (lf 1482915) (lf 12175328513094859710530) (lf 7181459491)) (node (node (lf 123708011454621) (lf 3195197) (lf 123708011454621) (lf 123708011454621)) (lf 1531963) (lf 62128917192783) (lf 132506789388489)) (node (node (lf 100617059360931) (lf 125354526933016) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866543) (lf 123709622395033) (lf 139104396091597)))) (node (node (node (node (lf 110512261243017) (lf 69826438324327) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389089) (lf 122610245001371)) (node (node (lf 87421443301523) (lf 811091) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (lf 127007486173379) (lf 1144037465621479630)) (node (node (lf 10805813397) (lf 3293453) (lf 10805813397) (lf 10805813397)) (lf 1499191) (lf 5436448837) (lf 61029808365607)) (node (node (lf 1400995) (lf 3244363) (lf 1400995) (lf 1400995)) (lf 68723570860077) (lf 1080987069898670284) (lf 486447590205374506))) (node (node (node (lf 1433759) (lf 132507192058031) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 105565330604086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570601027) (lf 53332555767885)) (node (node (lf 119307280507029) (lf 2089087) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737416622121) (lf 128657491050586) (lf 35737416622121) (lf 35737416622121)) (lf 119310502125765) (lf 141302345490653)) (node (node (lf 10805829783) (lf 3162395) (lf 10805829783) (lf 10805829783)) (lf 4362543159) (lf 15906611405) (lf 130857387475110)) (node (node (lf 125905692565667) (lf 3318163) (lf 125905692565667) (lf 125905692565667)) (lf 35738356211759) (lf 414379549934632980) (lf 68726792478821))) (node (node (node (lf 1269907) (lf 1974385) (lf 1269907) (lf 1269907)) (node (lf 129205167055019) (lf 119859250413626) (lf 129205167055019) (lf 129205167055019)) (lf 55530505183301) (lf 139103053766869)) (node (node (lf 50031738740763) (lf 141304359002353) (lf 50031738740763) (lf 50031738740763)) (node (lf 132504104607919) (lf 131956831289446) (lf 132504104607919) (lf 132504104607919)) (lf 128107668906121) (lf 9445746397716005191840)) (node (node (lf 53330676293657) (lf 3162411) (lf 53330676293657) (lf 53330676293657)) (lf 106115288719529) (lf 16040730831) (lf 7047258153)) (node (node (lf 56628003266595) (lf 3187075) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405495) (lf 6510288981) (lf 132507057873125))) (node (node (node (lf 117108257235091) (lf 132507191877809) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315365933) (lf 131954281152576) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 53332690034767)) (node (node (lf 981886983818403986) (lf 3187075) (lf 981886983818403986) (lf 981886983818403986)) (lf 1499283) (lf 129206509478091) (lf 59930162520101)) (node (node (lf 1008911880453079196) (lf 3162431) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 279256166205571098) (lf 62128917192777) (lf 1080992019110461640)) (node (node (lf 819750800968704162) (lf 138548666662936) (lf 819750800968704162) (lf 819750800968704162)) (lf 7084410014100092207262) (lf 123159866572952) (lf 9298240007368016167116))))) (node (node (node (node (node (lf 548899) (lf 9298240007367613317292) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 105564391079976) (lf 26940786663461) (lf 26940786663461)) (lf 9371806279240076607646) (lf 51133398278171)) (node (node (lf 117108525703317) (lf 141303419347121) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906250925) (lf 119860189937736) (lf 15906250925) (lf 15906250925)) (lf 1026937276964864197) (lf 69825364451407)) (node (node (lf 4093878299) (lf 3293443) (lf 4093878299) (lf 4093878299)) (lf 33538930286629) (lf 129206509461699) (lf 468429893160960036)) (node (node (lf 2885984291) (lf 3178821) (lf 2885984291) (lf 2885984291)) (lf 12819325083) (lf 114912858317001) (lf 1925227))) (node (node (node (lf 630813) (lf 69826438291535) (lf 630813) (lf 630813)) (node (lf 101716705222821) (lf 116560312827956) (lf 101716705222821) (lf 101716705222821)) (lf 141300197695649) (lf 122060489179290)) (node (node (lf 100066162565266) (lf 8389492796) (lf 100066162565266) (lf 100066162565266)) (node (lf 11879702695) (lf 139652204838996) (lf 11879702695) (lf 11879702695)) (lf 1646665) (lf 1843297)) (node (node (lf 2214846491) (lf 3260687) (lf 2214846491) (lf 2214846491)) (lf 34088551759894) (lf 7315628109) (lf 468430992672604198)) (node (node (lf 55528894275619) (lf 3342673) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311917) (lf 5704933395) (lf 131407411765419))) (node (node (node (lf 1543675923) (lf 131407411994799) (lf 1543675923) (lf 1543675923)) (node (lf 58827831894059) (lf 123157516910646) (lf 58827831894059) (lf 58827831894059)) (lf 13356277955) (lf 68725718556749)) (node (node (lf 119307280490633) (lf 69826371108926) (lf 119307280490633) (lf 119307280490633)) (node (lf 62126769446957) (lf 126458870415456) (lf 62126769446957) (lf 62126769446957)) (lf 114912455614601) (lf 141302345490641)) (node (node (lf 14966579355) (lf 3211553) (lf 14966579355) (lf 14966579355)) (lf 35737953542169) (lf 6376005711) (lf 57731273498665)) (node (node (lf 125906229502117) (lf 3342691) (lf 125906229502117) (lf 125906229502117)) (lf 34638576148527) (lf 121510599237781) (lf 68727060930661))) (node (node (node (lf 46731190509587) (lf 508967238281003056) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944579064422562) (lf 131953878499386) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11953940565910847266882) (lf 139103322218709)) (node (node (lf 102815008792731) (lf 141304358772929) (lf 102815008792731) (lf 102815008792731)) (node (lf 864788446912544936) (lf 139653681234026) (lf 864788446912544936) (lf 864788446912544936)) (lf 8560262142083443769480) (lf 7181475939)) (node (node (lf 106113677910173) (lf 3178801) (lf 106113677910173) (lf 106113677910173)) (lf 101716973658265) (lf 16040714439) (lf 7047028777)) (node (node (lf 10847144912193109418018) (lf 102264782405656) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 106115691372703) (lf 6510288969) (lf 130307900350669)))) (node (node (node (node (lf 1597603) (lf 62129856929871) (lf 1597603) (lf 1597603)) (node (lf 3837174995301750325284) (lf 119858042454056) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738356162593) (lf 423388948615282714)) (node (node (lf 954848893111279762) (lf 132506789224625) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3288719403) (lf 128656283091016) (lf 3288719403) (lf 3288719403)) (lf 56630151012419) (lf 123710025195727)) (node (node (lf 6241394717) (lf 3211529) (lf 6241394717) (lf 6241394717)) (lf 30789882642452) (lf 1053955576194228418) (lf 128108474179749)) (node (node (lf 6644129827) (lf 3342661) (lf 6644129827) (lf 6644129827)) (lf 35738222026805) (lf 132506252353743) (lf 59930565173291))) (node (node (node (lf 1679517) (lf 110621361574202983892762670) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 125356405981236) (lf 128104447385737) (lf 128104447385737)) (lf 1153027620231119008) (lf 68725987057755)) (node (node (lf 18143619751945) (lf 141304224653533) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819226795) (lf 1884262) (lf 12819226795) (lf 12819226795)) (lf 44535120437257) (lf 53332689952801)) (node (node (lf 2080595991) (lf 3195157) (lf 2080595991) (lf 2080595991)) (lf 1515577) (lf 14832738507) (lf 131407277777063)) (node (node (lf 55528894341157) (lf 3195229) (lf 55528894341157) (lf 55528894341157)) (lf 95507501207548606221221916) (lf 1744981) (lf 129758144315562))) (node (node (node (lf 5570224147) (lf 140203773452463) (lf 5570224147) (lf 5570224147)) (node (lf 10994736881380318609451) (lf 131953610063926) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1613893) (lf 105181121531399715726917660)) (node (node (lf 7969714099905612644488) (lf 141304358756543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11216124835161333678124) (lf 139653010145376) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 119311039013061) (lf 141302345474257)) (node (node (lf 8191210140627843104918) (lf 3195173) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 3825639449) (lf 7449731147) (lf 7047274569)) (node (node (lf 1026919682631049378) (lf 3309933) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823216705567) (lf 990910679573102740) (lf 68727060930605))) (node (node (node (lf 46732801155093) (lf 132507192107241) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009387) (lf 116561118134336) (lf 4094009387) (lf 4094009387)) (lf 125907571876035) (lf 139103053717709)) (node (node (lf 120409073885339) (lf 141303419248833) (lf 120409073885339) (lf 120409073885339)) (lf 1080969475564863656) (lf 58829979639883) (lf 6913024067)) (node (node (lf 123708011454623) (lf 3178809) (lf 123708011454623) (lf 123708011454623)) (lf 833265998702641304) (lf 53331750412365) (lf 132506789404873)) (node (node (lf 100617059377319) (lf 1245208) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 123709622493385) (lf 139104396091621)))) (node (node (node (node (lf 145138219417609) (lf 62129856897071) (lf 145138219417609) (lf 145138219417609)) (node (lf 97318121824421) (lf 128654135607336) (lf 97318121824421) (lf 97318121824421)) (lf 292768064398032928) (lf 122610379350219)) (node (node (lf 30238650343447) (lf 9445818464107209818288) (lf 30238650343447) (lf 30238650343447)) (node (lf 3154468903) (lf 1736788) (lf 3154468903) (lf 3154468903)) (lf 113812943986883) (lf 140202833862815)) (node (node (lf 10805813403) (lf 3195149) (lf 10805813403) (lf 10805813403)) (lf 12148056213) (lf 5167996997) (lf 129757741613220)) (node (node (lf 1351843) (lf 3342663) (lf 1351843) (lf 1351843)) (lf 33539064504365) (lf 132506252353737) (lf 495455339820105802))) (node (node (node (lf 647199) (lf 132507192090799) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 138550545711156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 51133398294557)) (node (node (lf 3246879176145877778440) (lf 140754468831452) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 16040583343) (lf 2080894) (lf 16040583343) (lf 16040583343)) (lf 3837319128084159971336) (lf 436900846807679008)) (node (node (lf 6375596055) (lf 3211543) (lf 6375596055) (lf 6375596055)) (lf 3825655861) (lf 15906513101) (lf 130857454854310)) (node (node (lf 99517145063587) (lf 3162463) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244527) (lf 51133264076869) (lf 68727060930667))) (node (node (node (lf 1220755) (lf 9372026984762365821102) (lf 1220755) (lf 1220755)) (node (lf 129204227498147) (lf 109963645616186) (lf 129204227498147) (lf 129204227498147)) (lf 55530505150531) (lf 139103322218715)) (node (node (lf 7969822190145161560200) (lf 140754602934462) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132503030849709) (lf 138553766936676) (lf 132503030849709) (lf 132503030849709)) (lf 119310502109321) (lf 141302345441441)) (node (node (lf 35736342732825) (lf 3211559) (lf 35736342732825) (lf 35736342732825)) (lf 3825541145) (lf 14027448523) (lf 62129454227529)) (node (node (lf 30239724216359) (lf 3309935) (lf 30239724216359) (lf 30239724216359)) (lf 96114251527134608856825886) (lf 990910679573102740) (lf 110016382146554406048989228))) (node (node (node (lf 10182981059645553156114) (lf 132507192074449) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7315267629) (lf 125357211287616) (lf 7315267629) (lf 7315267629)) (lf 117111747322053) (lf 9298154428528259072156)) (node (node (lf 120409073868947) (lf 1157564758318907584) (lf 120409073868947) (lf 120409073868947)) (lf 1482899) (lf 12175328519692063694914) (lf 106993846205060452603936802)) (node (node (lf 123708011454617) (lf 3244349) (lf 123708011454617) (lf 123708011454617)) (lf 34638710399019) (lf 53331750395977) (lf 132506789388457)) (node (node (lf 127005338427555) (lf 126454038577176) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866527) (lf 123159866671304) (lf 139104396091565)))) (node (node (node (node (lf 11275534473) (lf 61030076833871) (lf 11275534473) (lf 11275534473)) (node (lf 128104984289447) (lf 100067638165556) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744825) (lf 122060556427466)) (node (node (lf 100615582834835) (lf 802898) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449468967) (lf 126458065109076) (lf 7449468967) (lf 7449468967)) (lf 113263121064130) (lf 1008928926708908190)) (node (node (lf 14832378013) (lf 3326221) (lf 14832378013) (lf 14832378013)) (lf 34638307581975) (lf 6241787981) (lf 56631493189671)) (node (node (lf 1351717) (lf 3293515) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 1080987069898670280) (lf 495454789460115498))) (node (node (node (lf 1695903) (lf 140203907735759) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 109963377180726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644342851) (lf 68725987057749)) (node (node (lf 119307817394327) (lf 69826438225983) (lf 119307817394327) (lf 119307817394327)) (node (lf 62125695688745) (lf 131956025983066) (lf 62125695688745) (lf 62125695688745)) (lf 128106595147973) (lf 123710025212065)) (node (node (lf 12819112095) (lf 3195163) (lf 12819112095) (lf 12819112095)) (lf 31339772715033) (lf 8707854109071898132676) (lf 1908841)) (node (node (lf 125906229436579) (lf 3342687) (lf 125906229436579) (lf 125906229436579)) (lf 35738356211743) (lf 396363501956268052) (lf 59930565189709))) (node (node (node (lf 1220629) (lf 62129856946257) (lf 1220629) (lf 1220629)) (node (lf 129205167022243) (lf 123157785346106) (lf 129205167022243) (lf 129205167022243)) (lf 55531042054213) (lf 121510733455517)) (node (node (lf 50031738707987) (lf 141304359002337) (lf 50031738707987) (lf 50031738707987)) (node (lf 106114751766697) (lf 138553901154406) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443769540) (lf 9445746397716005126304)) (node (node (lf 10625612834976808796184) (lf 3195179) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115288719513) (lf 13893198023) (lf 57731139051561)) (node (node (lf 56628540137507) (lf 3219847) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405487) (lf 53332287332377) (lf 139104396091627))) (node (node (node (lf 99516339626131) (lf 141303419347177) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 138551351017536) (lf 11879686315) (lf 11879686315)) (lf 954875284611965122) (lf 69825498701915)) (node (node (lf 981886983952621714) (lf 3195139) (lf 981886983952621714) (lf 981886983952621714)) (lf 1532067) (lf 120410282221763) (lf 55531981545509)) (node (node (lf 1008911880453079192) (lf 3211583) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 34088887476266) (lf 12396644407632502292552) (lf 1080992019110461608)) (node (node (lf 1035923583082487970) (lf 139648178307096) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 9371810785588751548590) (lf 1794139) (lf 9298240007368016167084))))) (node (node (node (node (node (lf 141841429446674) (lf 1957999) (lf 141841429446674) (lf 141841429446674)) (node (lf 57727649128487) (lf 109962437656616) (lf 57727649128487) (lf 57727649128487)) (lf 1581121) (lf 52232909905995)) (node (node (lf 117110136316053) (lf 132507057660081) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218149) (lf 123158724870216) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 69825364451359)) (node (node (lf 6241361947) (lf 3326211) (lf 6241361947) (lf 6241361947)) (lf 33538661720085) (lf 129207314800843) (lf 486445941139210276)) (node (node (lf 6644080675) (lf 3195205) (lf 6644080675) (lf 6644080675)) (lf 105015911211163) (lf 132505178595533) (lf 61030211084387))) (node (node (node (lf 630829) (lf 69826438291503) (lf 630829) (lf 630829)) (node (lf 97318121808009) (lf 1474612) (lf 97318121808009) (lf 97318121808009)) (lf 141300197630113) (lf 1810525)) (node (node (lf 1253401) (lf 8389361724) (lf 1253401) (lf 1253401)) (node (lf 12819243183) (lf 1785946) (lf 12819243183) (lf 12819243183)) (lf 44535120453701) (lf 53332690051153)) (node (node (lf 2214846487) (lf 3293455) (lf 2214846487) (lf 2214846487)) (lf 12819292327) (lf 3984911095072614334532) (lf 495453140528185382)) (node (node (lf 29140078370853) (lf 3162451) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311901) (lf 6107586627) (lf 130857723322570))) (node (node (node (lf 1812111379) (lf 140203773485263) (lf 1812111379) (lf 1812111379)) (node (lf 58827831861283) (lf 125356540198966) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 68725718556701)) (node (node (lf 119309428007061) (lf 69826371108926) (lf 119309428007061) (lf 119309428007061)) (node (lf 62126769446953) (lf 128657893703776) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906183) (lf 123710025113761)) (node (node (lf 12819095703) (lf 3277089) (lf 12819095703) (lf 12819095703)) (lf 4362543157) (lf 7449747535) (lf 7584161895)) (node (node (lf 810742502202319010) (lf 3178861) (lf 810742502202319010) (lf 810742502202319010)) (lf 34638576148511) (lf 119311307415701) (lf 62129722662989))) (node (node (node (lf 46732801122323) (lf 508967238280806448) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417261) (lf 138550948364346) (lf 1417261) (lf 1417261)) (lf 11953940565911115702338) (lf 123709890928797)) (node (node (lf 120407194837147) (lf 141304224686305) (lf 120407194837147) (lf 120407194837147)) (node (lf 1080961229026328744) (lf 138554572243056) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 8560262142083443753096) (lf 6778806339)) (node (node (lf 123705863954589) (lf 3211569) (lf 123705863954589) (lf 123705863954589)) (lf 106115288604825) (lf 16040845519) (lf 132506789404901)) (node (node (lf 96218610196643) (lf 105563317338136) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117047) (lf 53332287234073) (lf 130307900350637)))) (node (node (node (node (lf 13020446866) (lf 62129856929839) (lf 13020446866) (lf 13020446866)) (node (lf 3837174991453258285064) (lf 123156577386536) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738221944865) (lf 423388948615217178)) (node (node (lf 954862087519248530) (lf 9445818464107210014928) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3288719399) (lf 131954818023496) (lf 3288719399) (lf 3288719399)) (lf 1468216364308684866) (lf 140202833862875)) (node (node (lf 4093878293) (lf 3227913) (lf 4093878293) (lf 4093878293)) (lf 32988905898004) (lf 1053962173398221003) (lf 129757943210180)) (node (node (lf 441375855776923683) (lf 3162439) (lf 441375855776923683) (lf 441375855776923683)) (lf 35738222026797) (lf 123709085556937) (lf 61030076801099))) (node (node (node (lf 1679533) (lf 132507192090855) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 126455917625396) (lf 128105521225897) (lf 128105521225897)) (lf 1153027620231053472) (lf 53332555816989)) (node (node (lf 48930482233365) (lf 140754468831452) (lf 48930482233365) (lf 48930482233365)) (node (lf 16040452267) (lf 1917034) (lf 16040452267) (lf 16040452267)) (lf 48933166948361) (lf 436900847076180048)) (node (node (lf 4228112411) (lf 3227925) (lf 4228112411) (lf 4228112411)) (lf 35737953558581) (lf 15906480331) (lf 128108608413863)) (node (node (lf 10773132750418941878306) (lf 3277149) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 95509714830349899919622172) (lf 51132995625029) (lf 130857655943338))) (node (node (node (lf 5570256915) (lf 9372026984762366017742) (lf 5570256915) (lf 5570256915)) (node (lf 96218878664867) (lf 138550679928886) (lf 96218878664867) (lf 96218878664867)) (lf 46734143692867) (lf 105181121517887267174711324)) (node (node (lf 7969822190145161576596) (lf 140203773386943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11216124835161333661736) (lf 126459138850916) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 128107132035269) (lf 123709890896033)) (node (node (lf 1318945) (lf 3227941) (lf 1318945) (lf 1318945)) (lf 35737953443865) (lf 6375989319) (lf 7047274537)) (node (node (lf 1368103) (lf 3342701) (lf 1368103) (lf 1368103)) (lf 69823216672815) (lf 120960776315028) (lf 68726792429645))) (node (node (node (lf 46732801187861) (lf 141303419363565) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234859) (lf 1572928) (lf 7315234859) (lf 7315234859)) (lf 117111747289283) (lf 139103053717661)) (node (node (lf 102815008776339) (lf 1157564759124345056) (lf 102815008776339) (lf 102815008776339)) (lf 1499317) (lf 58829979607107) (lf 6913024035)) (node (node (lf 106113677893785) (lf 3309881) (lf 106113677893785) (lf 106113677893785)) (lf 864792845495894168) (lf 53331750412361) (lf 132506789404841)) (node (node (lf 127005338443943) (lf 119856968712216) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309471) (lf 123709622493337) (lf 132507057823949)))) (node (node (node (node (lf 145140366901257) (lf 69826572574799) (lf 145140366901257) (lf 145140366901257)) (node (lf 101716168335525) (lf 131952670539816) (lf 101716168335525) (lf 101716168335525)) (lf 292766964886405152) (lf 122610379350171)) (node (node (lf 1252017190694215698) (lf 9445818464106941382832) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 4228243499) (lf 119860995244116) (lf 4228243499) (lf 4228243499)) (lf 127007083520195) (lf 140202699612367)) (node (node (lf 10537361557) (lf 3244301) (lf 10537361557) (lf 10537361557)) (lf 101716973625493) (lf 6241755211) (lf 1062977070777794724)) (node (node (lf 11476983971) (lf 3162443) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 1008921229322191048) (lf 495455339820105770))) (node (node (node (lf 647215) (lf 140203907735783) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 139650057355316) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 68725718605901)) (node (node (lf 3246879176145877762056) (lf 16980476124) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 8781505959783715651750) (lf 123159932829786) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 3837319128084159954952) (lf 436899747296051232)) (node (node (lf 6375858207) (lf 3227927) (lf 6375858207) (lf 6375858207)) (lf 35737953558569) (lf 14832738501) (lf 1071984270166769830)) (node (node (lf 125905424130211) (lf 3211615) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244511) (lf 51132995510293) (lf 62129722712141))) (node (node (node (lf 10403111059) (lf 9372026984762097385646) (lf 10403111059) (lf 10403111059)) (node (lf 129205167038635) (lf 116560715481146) (lf 129205167038635) (lf 129205167038635)) (lf 55531042021443) (lf 123709890977949)) (node (node (lf 1269787) (lf 1153061708313116862) (lf 1269787) (lf 1269787)) (node (lf 106114751783081) (lf 139653278580836) (lf 106114751783081) (lf 106114751783081)) (lf 128106595131529) (lf 9445746397716005191888)) (node (node (lf 53328528777241) (lf 3227943) (lf 53328528777241) (lf 53328528777241)) (lf 94298575369917379513745432) (lf 14027448519) (lf 62129454227497)) (node (node (lf 56628003282983) (lf 3342703) (lf 56628003282983) (lf 56628003282983)) (lf 96114251527134608588390430) (lf 1777753) (lf 110016824881924623630434348))) (node (node (node (lf 86321931657363) (lf 132507192074417) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009381) (lf 126456722931776) (lf 4094009381) (lf 4094009381)) (lf 125907840344261) (lf 9298167940976408625308)) (node (node (lf 837756402579759250) (lf 1157563658807279808) (lf 837756402579759250) (lf 837756402579759250)) (lf 1532087) (lf 113813212455107) (lf 1876069)) (node (node (lf 864779649745649816) (lf 3277117) (lf 864779649745649816) (lf 864779649745649816)) (lf 34638710399003) (lf 62127843418185) (lf 128108474212521)) (node (node (lf 127005875298467) (lf 128653061865496) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833775) (lf 123159866671256) (lf 139104127590605)))) (node (node (node (node (lf 13423018121) (lf 61030076833839) (lf 13423018121) (lf 13423018121)) (node (lf 101716168335497) (lf 102266661453876) (lf 101716168335497) (lf 101716168335497)) (lf 106115691323553) (lf 122060556427418)) (node (node (lf 100615985504407) (lf 2072701) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449600047) (lf 128657088397396) (lf 7449600047) (lf 7449600047)) (lf 126457260597442) (lf 1144037465621479582)) (node (node (lf 14832345237) (lf 3162383) (lf 14832345237) (lf 14832345237)) (lf 34088619008038) (lf 7315529805) (lf 61029808136231)) (node (node (lf 29139809902627) (lf 3342667) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977645) (lf 1080987069898653896) (lf 131407546245323))) (node (node (node (lf 1695919) (lf 140203907735727) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 116560447045686) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 53332555767837)) (node (node (lf 88520954912905) (lf 8523726942) (lf 88520954912905) (lf 88520954912905)) (node (lf 62126769446959) (lf 138553095848026) (lf 62126769446959) (lf 62126769446959)) (lf 110514274869385) (lf 123710025179345)) (node (node (lf 14966595743) (lf 3244315) (lf 14966595743) (lf 14966595743)) (lf 3825655849) (lf 1695823) (lf 62129454243941)) (node (node (lf 99517413531813) (lf 3195235) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956087) (lf 414377900465750036) (lf 59930565189677))) (node (node (node (lf 29138736029715) (lf 62129856946225) (lf 29138736029715) (lf 29138736029715)) (node (lf 837765199746654370) (lf 125356808634426) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 139103053766861)) (node (node (lf 10404224882845128286226) (lf 141304359002305) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132503030833321) (lf 139653412798566) (lf 132503030833321) (lf 132503030833321)) (lf 7969930299079227113608) (lf 9445746397715736690848)) (node (node (lf 10625756950164884652056) (lf 3244331) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 101717107875993) (lf 14966972619) (lf 7584161865)) (node (node (lf 56628540203047) (lf 92369177608216) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405471) (lf 5973385289) (lf 132507057873101))) (node (node (node (lf 117108525670547) (lf 132507057856721) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611234469) (lf 139650862661696) (lf 11611234469) (lf 11611234469)) (lf 1026932878649893058) (lf 53332690034719)) (node (node (lf 1286173) (lf 3219847) (lf 1286173) (lf 1286173)) (lf 1532051) (lf 129206375243971) (lf 59930162274341)) (node (node (lf 1008911880453062808) (lf 3277119) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 34088887476250) (lf 12396716465226540220488) (lf 1049465172316979368)) (node (node (lf 1035927981128999074) (lf 98967321215016) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 9371810785588751548574) (lf 52233044189267) (lf 8855504637150434525356))))))
set_option maxRecDepth 524288 in
private def p2388823 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x347646d883711a1346e0f587349a33004c1074d178bd6345600984b29a27065438a4d119022342a687c57b096134362ef85b89a1719f445f4d0983861dac3894d0787722302682c6e50e05340e3b5870e9247248c01c4d018ece1c3a67fc6f3113933f63f68c9c99f7206c45f4cf98792230a67bc8df183533d62bd86b699e7002c07a8c9e99e31ec4677c627114533b62848b3307121892675c70f0e56112a674c7c50e01339e0ce870299cb021c06a4ce38f8a228a670c8090dd61c8266fc57b0bca1aba65bc487196d336602e8cd899bb17a465f4cdb86d2021c1b74cd9889a174266bc1ab1709335622684de99a706ac3824cd1980a2252667c7b10e012e562478b950071333640888be999701b41864cc983b21c8a663c5d90af61aba662c1ab0611330e2f18c5299830e341bf4cbf82b61ac2631c6e518c532f61638864997711742dc4cb9900e224a65bc8070e4132d640588be9967196c30e4cb18dca1ecc3814caf8eb22e1a656c1510d69244e01484f1132e244a655c1f70e7532a631485ba994f19544594ca58c4e16ea651c5a10b7532860ad8bec993f14343124c9d91b622c264dc8db115d32662868622992f206c3904beb88ba2faa64ac57b10c5324e2bd886a9923206c3914c8f88b61c02646c6790c39322e31388b699131ec445b4c878f762292642c1d90e49320e31f8c818b4616945974c7f87660c8263ec6e50f7a117c3804c7b8dca1ecc3a9870098f3001c4aa88fd93ba23f263bc159167b2cf401c4c758f3a1e5c28c84f098e71eec58d4c7190362ff2637c153077a1052636c069061531ae1c6841298d3073c3914c67868e31961c6830898c71ecc59a4c618ee21cca62fc91300513176006850c98b70e644534c598c7a228a59ac759189123ee47d8b3498af0ec42174c558f76228a629c06d0b7531463d888a2989f0e8c4534c4d80da0c2a625c7b51145312622e8700988f00e44148927137627524cbc9db132d3116223852b0905310e4748c41916622c433787f2987f0c341968432979b164c5e64c3d86b607c411e4c3b8a6a14c43874c3983ea1cd261bcc370cd21fdc4574c37976222c261ac1730cd61b6a619c53b006219ac4014c318a6e11f2617c537090530866108c2f140e1d5c5444c2f8ec61d545084c2d9076225a610cc2115a5309e45887f9184d30ae4588c298fea309e5a288b2984b0d24611c013016d3086547875d142d2d163308b44983f15842aa8896983b20f42c5889698370f9c46a4c1986ce05d40694c178be61b7a60ac4990e65304e16d840496e320ec5b84c118eda1cd2607c67917f53036171842a98170b7411f4c09900e2302603c7b10e1d301640388be9807073c39d4c018cca2ffe23c85d497fb0efc4604bfb877e230a5fcc03907a625fe49289d312fd25ce4ee897297ef0ee44614bf583861dd43ed8710979f15145e74ba986c22ea25f9c15b016d26d64ed89b497e30b5c214492986c20b8c2144909807224244944bef87320dfa5f6c57b0d692fae2bd84b697d31fbc0184be7904a22fa5f2c7b111492f8e23c870e979b1fbc44c47f38fe62f325f0c81117bf1b8c3904bdd8dc61c925edc1f10e692f6642588d097af209c4604bd5856201025e9c4870e412f4634086b5179f151c45f4bcd8fea00c2394c81b0e512f2e4b2893b93b624ea5e4c67911852f1e0a58402978b230c2a988c0978700e40708921127b277449e4bc18762230a5dfc817117d2ef61718430977720f42c6889497731bac3914bb788f600c25dac393114d2ece23785ca97631fe40184baf8cf222fa5d6c83711a52eae33e88c297530b8c2194ba78a1218925d2c6510c3d2e8e47387ed11612e861b081c3046d2e7e40888c0973b11b40074b9b8c5a229a5ccc48b0e41255e4ec8956972f1f8c4584b959246264e4ec899297271bac44e4b91903623025c7c8e7115d2e3646f88b092c325044e9896097170e641844b8986620c325c3c45d0e092e1637187029707168444e4b658a5a2d925c0c28d04912dfe4cb89db13092df638987110a721fc40184b7b8e261c4429c847c96f315945b54b77909a15940204b7584ba1eba5b9c6e50f661e5a5b8c83900812dbe41787ae96db1b943dd879496d70ad40204b698dca1e725b3c52f050200c25b2c52f115d2d8e128838a96c320f446d88d096bf1ecc3804b5d93e201b45154b5b9012218a5acc30916af067438a4b5580ba0c325a9c0f50c3d2d460ec831e969f14ec3d34b4d8f4223244584b4b8d322d2634b8040968f019c2dd4b2d800e06b45964b458cbe00c25a1c2fd16830bfc0074b3f8a5e00c259ec921167700a447fc8ff12292ce64048722966f23ec0338b3591f2001a599c5090f592cc60378b2f800e2cb601488f913b6244a595c7530e052c9e593891e9653265c593c9db13412c963f587e900612c8e2838b218d2e187258fc3c911812c763e28b1b8746229258cc45d150d2c5e24a8b158a06112a589c1dd03be2c46003803911fa27744904b0f924200e2586c4470f4d2c2e1af80d2961307ac39c4b0783e21ce2582c0870ba12c0e0e18712960328bc3a38a3295ff0d1c51d4afd94760d445004afb953a1d1c5504af9955217945414af795ea28ec1a38a1c95eb0cd419d8a2095e72bcc567874715a52bce3a0875315b52bc654a8aef8bb62aa2576c1170061) (ReplayFast.packedGroup 6 0x250c0ae4e7b8b4218a435786b1179e24644a3815d020218325e8c6b117a218ec59e4e799cf20d441a389fe9cf328141a58a209cef230c73ac3b914dd39ce739833f06962872739c9ff066a28026fbc38d1bed39c655a8aa90cfa2a9a737c2530f5539b62ac856309c939ae1d98e6987261042733c5790ae62cf2732ca6314f20ecc1bf4e63899a134c4494e619cc228041aa89e29cc30d0419f89de9cbf292c3dd8a469cbb0d5400982129cb72b343168ac09cb32b5c3ad8a1a9caf04fc0bc4e558ffa00c423d87149ca707d439d4e5184ba372c3d44e4f9b961e9a726c03f0abe392e3d789d304bd39263b687329c8f158c2af844a9c8b27e44fa8d5313d116762ac859c9c87158c2514c918dd63242717cd5b1c5d39061dc83c91475356e4618cf91ab538d671a8e3f95ca1eec56b4e3d99f2293465a8a4a9c772b945748adf1c7320243ca4e37828a03da71acae51c5a2b5a719cd3d1c631eec3804e2f94a62fec51c4e2d8dca1c0270dce1b15c21eec5694e199bf63862642cad714362b7c52886e3190938ae2b388570d3f00ec350469b8d3e00f434d4e2990e621f43d34e2782920282712ce250bca17ac4f84e25950e17a44f44e2388d6137a710c1490149387e18c82f3039138760e883229c371ed43e28ad09c3311cc28485d30f4e274c31187e515d9385e15580409c2b291c6fe8a1c9c1f18b45544e099c122aa24e0c9c11c1e228a709c473001d38462e8811f0b9537ee32c8dfa9c1f22941cc8a2b0c5a28a2706c2e7050a382e13e87a89c1317a44f64e07888e11bc6ff4e0598b6228c701c7c51459380639a873b098e1e0a6ffc7a713a620124e2c193138937f60d58b8a9bf7185432e89d3006137e628485010c2a11fc2e549c19382228a6fbc343198930de1d9833708212f8617c89dd85f6003a4edc47313b3142422549d38f4e0a043d749c982b60d3c20b49c584fe071a4e1c3b3066e2d424e0ca5d0c5a296a4dfc1a9170926ee4758c3693071cfc5f04029930600a2003c983000d25264c189489223260c4884039937600e2482c9bb120926c64dd89b0933b26ec4ce491993a62462483c9d3120d240e4e98902924f2764493490193b224024a7c9d9129d24de4ec8936925f2764497490f93b2243a37ac9dd0de926b64ee89c8935327744d6499993ba26624aec9dd12b925364ee894c925b2774496491d93b624724bdc9db12f5256e4ed895a92a7276c4a9493393b624ca37ac9bf0de9269e4e286f4924f270437a492593861bd22d5c9a90b5524764d385aa8073249c01c4919924a00e2014c91d0051245e48b8028920f24640144007920e001a482c905000d240e4818006920324040034c498dca2e0a4bfc81112fd1d0e3a18c489beb23a46154d518dc63542394c6eb0e51358e39f8d6299af1d1466b4c3591d630d26c5c27f1b152e061348b809a7714ac69d48f98dc61bb43778007036223e44ed894a9be7056c1a284129be3006c0694def901623026f6c6dd0dae05d42fc4deb8fba22c26f4c5070f4d379e2b38559112d3796448855b1131378e28388430f4d378628385689b4f369c5504ddf843213826eec3cf1181376e00d80d49ba7070411f4dbb838200c2074c0e9001d24860b28030922b36fc41080391242277448a8dd31b7537663ed87a71126375e2aa8dd58a52165a6e9c7c30f8200a26e8c7e50f4e14ac3874dcf906a373641980409b971f7c3f080309b9309cc13883089b8f0444453491f923e00e26e2c28104c1370e29b87149b83053c35b4467896a12dc21b84669b7f190c6dec3ab114d36ee45288a307560ea432080289b730a7c14e831e9b6f0f446dac683118536ce03483ab061536c619a8daf8756229c6d6c1110615246e01489bb123536ae44d870081df03bc0074da98f621c526d3ca9f1b4b1ed44524da38c5a2a5a6d0c8910a6a225a6cfc67d196936760b9842e9b371b8c54d48fd91fa001a4c5c9bb13153666220889c9b2f18b46254d95859223fe01488ff12cd364e0148461122e26264ec89889b230a44147831e930f27744c34d8f8f662a7a6c6c053022e023a6c5c1930399362600d80ca9b0f151c4354d85980a1cd26c1c84111b136060ee86ef0e4535fe2c786d892ff204c40a803912fe0f526bec67d19f52c9e2bf8b27007135ee2b380409af31ed454f4d778c5a338a6bac139022a05e26b9c627189535c6432819d057208d26b7c7c5114935b631688a29ad723b42ca889697d311dc38747fd8fe22fa23fdc7fb005e1ff26b4c2c91acf00e448f8964931f276c4c74d658e061c1c37384609ac71b8c40887229ac31d5c65e4d5f87920dfa6aecb1f1182356e1dc8a3a9ab300b401587fe87ff196c45943fd87fe00ec1fe4d578c86229c08586b09aab19bc33680308cd319a433580309aa715ec40487490f6a218a6a8c7410e49353e531839314f1353629a859698931b8c6244d4b87660c7a542c45d150935260db87109a8f20fc6a2c3f311a5350e16c883f112d35061fc88d49a7f00341804d3d8dc61b9456c491f93b6247a69dc4470a1934e646c88d107c223da4e8c9db13a134de163886a9a6b1cfc3804d3390822342698c2c7082934be375881b199134b619a8320993f002c02b8c9e9a57070c11a4d2980b603da693c45d0961349640387a89a470d9c2144d218762230268fc1ab0619)) (q (ReplayFast.packedGroup 6 0x3ede7db8a0a9dab190476a4fbf96763efc5874fb797a20d2c7db4fc185c222627dfc6811eaa2f3c3208fbd9d0e1ad27ddc78d04953ee623c87169f6f17f47dacc5b0c8236fc1e583cd07320c247658fab033e2cec48d8381161e258c340824b122a22fa7d9c4790b953ec61848ecb1f5f067c5974fad88e6172a7d5cecb0616241c0238fa9928203827d3cecb16753e9600080050b553e7e5e88f9f1f322b327cfcbd11f3e3e647d04fa39276317a7d0c399114a0df446087b10f12090440387a9158d1e463c8824a9f3f2f447cf8f99141d3e7e1e583cd0bfa3e761a5839918b6229478683091e860c2c292819f00ce16c462f89171202227449d895b0de203847cdc24b07013e6631e8c5a9eab1a047aa4453923e114c5874bd197a2289a7cbce670d5d3e563728a309f2728cc4088a2e9f2328c44058a329f1f01ac05b4f8d82b62782032c5db123e2c3c7878f790b7616e422f845718be019447e4f8b8bb6247c5878f0f1f163de42dd4f8b80d60184229cc5f08a623f27c4c999161d3e1e44e8f858dd21b9c47e4bd197a22aa27c1c81b158d3e0629085bc9eff04d41904f7d9592202c5634bd197a22aca7bdcf0f18a63de62d185a511f93dde48f8b0f1246240462f8f0f08a53d9e0cb825e9e5f3dac6334e8b9d963d0c0cf8f6b1ece0f341e588bd05392f467978bd11d153dd61c68df29eaf29fc1d98a5097a3282c1a58bd09d0b11742de4bd194163a146138aaa853b176c7ab815d17a1082e2ed830d00da019c7658f431182230c3418681053a3d9448f8b0f1216250c4b28c5f127a3c3c0ae80e10d6e0e0c2ba85790312005c166820a853b0a4c14c829d04160e0c10680e10eca24fc48780169ee7035c30f475d88ba1d742dc889b170d3dc6149829d04193dbe44e85bd087a24927b2c5db1ec93dae2ed88c30d021a0c4608f43033e3dac0d3819f035618ec7878f0312362c3c44e8823104e0a64492843d06fa0c1c2de4f6b968e3dac2d185b91edb10f444e4f6b920624044a0892301c20a641c14f5d834a3d0c5a38f6b060e3d727b5c5bb0b823bfc22f8c5e9ed3247c5878c5f1e1e117c2e04f678bb63d0c45f88c10d061a041e58f65923e248c5878c5f1e1e114c7b1cb4712013a162ed81ab0eb63c2c7424b478b4a2d1a229c5a308a616e27b0c0d706fd3d7e1908db91d12025a7aec37f1e4a0df27adc5b91eb3113438a4f579286251448f8f0f1eab2f3c3574f5388ba1c1a7a8c80b155d3d3e4088a7692c303844b0824a9e9b2b4c4058ad09e971b945574f4990ca218c15e8e669e8f09543d44f45871a054c2094f43872e3d06037830a9e5f3a2c7978ab29e7f04fc2174f3d8026084279dc7970a321e7279cc95d161d3cce3ed8f3083ef201c65a881b1e662b9c56e807f0ece1cd438981f71c253cde3f387149e6b004c25b4f33996a206c5738add0ffa3cc63b387109e5f0ffc54a4f2d8f8e3cae2bc88629deb06ac3718cd7104e3bd2756c6e510463ab2791c3b9071a3c8a794c1ab0e0d3c9e573881115b93c9614c8bc29e470c2c1bf84111be6104c023810105763c86039892f12453c7e5fb8a6c9e3b22cc78dc6611d353c662af8d3a9e2f1a1c3428ee50de623f478b8b0e9d5316842dc860d0c16230c45f80db0a2a15347544f178796208c4604f15905e1cca789c80b163d3c46562881115913c3e31f863b16753c361a58eca9e170c34784c89b0b661c12783c62b16753b9e3d38ee711693c164088b1e9e07067c0d38c809e0318a42d08c529dff168c2d288fa9dfb18ec76a4efb8af6179c3574c538bba314a77ccbf714413bde2d489009dcf13a47734ef58e0a2c3c2918b3a9de73a7453c4ef18fae00a44e74eef9016218a776c2cd04253bae0d58cd89dd31d945444ee78c4e183a66cc70519b20c32772c6f11dc7169c44e4ee182ba1ada76fc6eb113a16a42d38edd0e46207c4918901048e067c0c74edd83ae074c5884edb871a0c2a76cc19d18cd3b5e3158ed58aea1aba769c14f085d3b46389870f050e071a767cc3b0b2d3b3616384109d970e540d383089d93084c108818303c93b1e16389c89d8b2b842bd8a8c9d2f1fe44584e8b9d2e2ad45788e71152a2a9c5138aa90b4218a42dd860d118601b406d8e8a9d872a7c65a8aa09cf7330c73d4ec187922d4275fc2c70686104275ec3c906413aee2b2849c9d673a745464e979d2e2acc7598ab49d731d841638c929d6739c445f88071d3a2abc65a881b15623acc5564eb78f72317a75ac47308953ace3f687670e1e223c399847908f63ac62ab85969d2f3a5c5554eaf857a21a274bc3731d2e2acc7388ab51416289c1a5875b03563a7418488c3117e2abc1cb8395079a0f2c37288211d5b1c0c58787bd16753aae1e68ea987962cf2753c6e511393a963d88cd69d4703745974ea1925e245a74fc04b0c253a76459866f1d372c944584e979d2e296274cc6e30dca29844208a629d2f2aac5788a9514162a9c5138aa9069606ac2d08e849d2b118c749c0071319124622185430b7616e403384a70a361242748ce711d1f230c55a4e8d920224fa248c463130a263c47d86ef09213a2e1e583b91cf53a2649b892283fb0be40fe4b6596ca112c29c8537115d3a1e0ae8907128d3a1644e830d06121b9c374806f00ce0e5447d8c5f1d0718ec740c45f0b7139fe371889c9cfb) (ReplayFast.packedGroup 6 0x2c9430784e90f4d3dbe7338b3b02ba18ac3594f2397a23ab41a585e918da3c3445f88c30ec232d440b83cb079a399c7ee86af1676189c31585210a4a2aec7948f8b15713c1e1a588bf100e230c1b9865b0c3a187c79180a70bd23c346368f071e5e174c223852b1d5a1d8465a8817102211341e583cd1cce3f743578b3b0a4a3cd47b784bb09a611e47948f978e662b3a7b7c47f1ed73e2c5464f2f822e014c0454f2386960dcc7568f0d1e0e175c5e1c8bf102e230c1dc83cb079a2f0a756cec311852f0e5e189191b5a251c7f640639566282c031820b17a23c3479188c11ce20d3463686790cb6187c06b838306fe0e3445b82990cf2196c30e861f0d021a0c5878ead12ba2ac44058aaf0496142459281811e4b03ac0074f239e1a2f44738834d18da196c45e83b90d0229bc7ee88e916762ac42bc87611912218a031c20b00c62acc2eb8f229d870ee47614f238cf20dcc7388f078cb6172c2e7861f0c3a045c02980f7088e14ac01e850d1dc32c9445b406384162acc0318bd11ce2282c1a58dad1e1a19e4313861f01ae1a9c34086830b5a3c8c77088c107060a6445b8b0f125a25747568ab11016092c000819f00e60c32770cec30ec23e5a761cab111d229ba031cbd11ce22acc33c865b0c3e187406b8a0b06963c3434086830b5a3c8c03188c106fe0e0c1cb8299116e24644a38ee115623ab647487ed0fba29d453c8e8b83561d6c75640638d021a0c1e588bd1fba24644a38a6f12ba13a44748ab11dc20e5c184830b0702067c031824b11fa1bc464487948417082c5544e7d8c4e3e2a73dc30b06fe0df403381311e4928367ee8f970a3a2cea14ec91913721a22105cbd1053a082c46183cd07960ee473e8a0d1412168431485db1cf539f646183b907960f3445f8e7d06923a2c5518a9714da17a44748f0d1542205c6368fdd1676399c31586ae9d173dbc7f34e7d91860ee445f8e8b15462a5c536834b11d22a8440b8fdd1e1a39f43178f069cfb2bc45e1c8c307960f3445f88171232251c1dc8fed1cfa0e5c185420b8cfa1a0c3408a0d157e2a5c2ed8f6b1e1a3f8c10583cb07723f7448c8a711e1e251c474815d157a399c35b429d97a22f0c7978a0b11860ee41e583cd117e189c14e83491ede2a8c5368f0d11d22a847618761102e31b45878b3b0a4a14847c58f2915353e2e3f188b69edf18fc31d806d0bba0d2446183cb079a22fc786830d0356067c7c5891b17ce20847818f6e853b230c1dc83cb079a22fc14e8aa314da0d2c4748aa1102e24644a38af11e1a3fb46d6c3971b593fb60ae8fe19cce1ad214ec63f11860ee41e583cd1e1a0a72797ca0b1fc23cba7cbc8bd1fba218c7aec52516753cbe54a86810bfa3c347878fdd04170d2c797820a97872f445e18f5d11860f341e583b91f2e28645048a05069a176c03688e9142e3d0c18586af072a399a7cbc8c307720f2c1e683491fce2a8c53685e91e1a23a45508c6d1f2d3f9e46183cb079a3f9a7f5c19f06193f9e2ee8f551f153d762fe86830d023f8450c8a09069a176c03685c11e860c2c186844d071a0e540ce8a0511d2285c7f388c110163d7450a8a111fd31f8c38a4fe78d021a0c1e588bd1fba247c7338b3b12ca148c16488669fc33f8454a4c6d872e31b27f0c5fd1ed73f847b54fe580061bd27b5c06d06923dac1864fe187961a043418f8b80da0d24786830d033e3e2a5e1ca0b17a22f0c46188bf079a0f2c1dc88071d162a8c53688e915423b0c40b891f12862bc4358815d01fe0e5c0808b25070209043d44e8b91860ee41e583cd1e1a3f8c14e4bc3952a2f442ed8fe11fc61a043418e8b071a0d0c208837f057617f45a38bc29d1717f4105c34b1d16082a7f0cfe11fc70d2c7a14fe19e1a0ee41e586810d062acc5778a6f11d2247c7f08ab09dc3399c7704fe19cce250c7704fdf87362294137837c9d5f20647574fdd879a0f2c5874fdb979e154425a4fd98fa226fa5e8cbd1144d3f3603f81209f87230c1e583cd114e228c3578f550736147c59e4f9f8be23eca72dc3931b33056c2094bd197a236647cf8e5b18b53e7e6cc8bd11f3e0d2c7e14da38c7a368a7e1cd9917a23f0c7cfca0f1f3e28327e1cd9917a23f0c4e0c9c1156e0e6462d8bbf86fe180446149c187320c240cf830b1d96331455b83cb079a0dcc4e08c5b0a4a18e459d891b161e258c4e686851f9a3ec47728bbf0fa93f5e3198c5a9f872f447dacfb51f3e3f0a73ecf550d62247c0848e7c9f6b3e7c7da4fb7823a03527d5ca9d10222a827cfc62d18b536667db8a1b06963e7c7db8a1b159a17f45e88d991f553f56096804b01c13eae62d8399061601747658aa5198a2b5c6df86270c82173c2e989170bae11e4497837f15263eac023812d024a01cc00980b49b333e7c7db8a1b159a36645e84fd3826604a405a4fd18dc61d143824fcf825e3eaa6ccc39918b636fc45286270c820e645528cc515ae0c24765830b033e245c48d805d125e258c2e785d30bae113423c8a930eca3f340398fb1002612cc2218d989f9b011c0248381113a0a5c7dd4fb79f3e17f45e88fb7141e0d2c7e34fcb8732316c45285251d9636cc7e4c649120e26ba7e3c39918b622946d68fc58a4a19244d98ecb00513ede5e88fb71f8a282a750cea100e53f162fe834b1f870e6462d8dbf06fe230c32086831f55))) (q (q (ReplayFast.packedGroup 6 0x251484b4949935626cc4998949212f02640b080b0a12b424483a8abf2127239c45950918cca194455f508f8c02282a846c37d210f0614135824a9ff71d4c5084fcf830e06c24dccfc90d0a3aaa300c9b91fce421c300908c9f371f14431460187320d2c62d88a5206a0c248358dad0f961ed40cf860106fa3fec46046019b5a0e6462f8fcf12b618047cd508d87321a941a58cc51e1a316c4528dad0a4a246c4e687d52112422e1be87891181422662d8399114a14941a58dad079a0f2c75586851f3a3f12843c9b91562230c1a588bf102e3b2c1cc8c5b114a36b43e58eaa8deb10f437a50858c6e18e4755508381ba036403950819b5a316a83fc5cf0c4e316a83ec2bf082141ee0ba86daa0f30d146265077897a111423f50758ca2173a839ca0d194e2aea838ca0d15a14166224855d0939415633588b2a09306ac6584ef3917e32d44088ad89ceb3c1c3d449b99372282a59bc9a10af92836459866b1d3526e673a8a0d20922ac45598fe71de60d2c3b0907120d6417459b905511820f3454a8f0d06961a942ef8f4313722f3c2a784b108ba2aaa82ac34b20ba1d848358f0d0d4a154c82a868720e60d2c3b08f0d15363314587839716761f1c22d8f28a0ab417454a85df20aa416455c50558caa2aac22e9054966f2a2459b8a80a0e33c343b09071101623044058c2715062a9c7b586851d5603fc4dd50738bbe3d0c4dc5071972e2aba835c3cb20cb20644604bb18fee2ec282ad0551e5141660d5845d0eba3ca431390558f6222d27f2cb97184e2aea7cbc12702c13bce46188bf100e204440b8c01172e1e0c74e8f0d06961d8454a8f431de641947554ef395123e5c2ef8eab090e15dc22c84b0980332d45574a0da0923f9c506834b18022b9c82a8a7c98030d2c600834b20b241543b08f0d118622fc65a88071022205c53c8a771fe629d466283971de63aac8328a6c941b41247f28a0d1561325e3758c96941b2acc1a587611fce41ac5068aab166f06ac832830d1e12227437386e9166d28361a58fe720d63d0c786876120da168444e8685172e2abc4058f1711820374506906f9d5613ac308506d984e2a9a835d05d1529414e109820f051e0b327f2d04915622acc7f38fe520a541a62be90678052269259bcecb1e860c3459b8c5ea0cb117c3e38f28a0a70d2c3b088c319f222fc65a83b1100e204440b905d20c6414c55581ab061a3c240338f871fb9418e4f58a3f208b05d41ae842c9fcb3f9c1a484070d4a1d8463688c319f222fc65a83cd0796201c408881720ba41148298a9b1fba248c48f806d0bc624dc4a1830d02c2067c0588f7901323f9444e5045869231b47658fdd208a3aaa82ec6651165416e74e8ad0a0933f9c8248e758696416c73a905c9373246458789b90d12168459d906188b2417e31885b8a0bb0d2c53d83b9071a3b2c633830b06fe0df45e288c1033e04c40238103053200e448c8b0f11fa258c4a0824b1dca038282dc34b1cea416282ac3b920a941665fb8a7aa0af2f3c2a784b49803300473ace7514de41561c68ecca0a72abc7f98aac9fef3fcc54e4c018d4a29ec1a583b9071a3004185837f06fa2f144608413021204c414c8fba98030d2c53d838d198a2b4c1858ff700ba2a842f68c00a0a301b468f504f80da16f2826c5ed209719447d9504991d62aca823c497001d41160d587c7061a1c0c821c05f1f09410681a903d18be40fe32087cb114540f6321903b873a229a7e3c57b0bce3bec76a86b50c863f1a81cc989122d40de6ab8ed518bd40d61cd90338f9a2292818c279114940be1cd88a4a05b08441078271059940ae3e188a4a0530d3c0ad8414a04f1bbc0e987229fe71f8c3b48ff30f5140962e59023888e4086295847ea03f187c80ecf2f0ba53f9e7f38a26a037243c48b501982b601ca80ac6af02561ada6e1cdc32029405e2bc852310c53d6618685c1033a3d6280ac7150e2221cc3b98b0d08f9404e2d085b8a023090406b8380a01f2274806c6f11201402e0ac81110d61402602e85d2a00f011404b50058dc62b7a801c2910421400632d85ce9fcf018c55a4fbb9fce057a0c6c18d1f753f3e48d896307323f3a7ffc57b140d3fde1a48c4c9f9f2e2c7e78ff69ffb0b0c3e688649ff720641258ff99236258a7fbc381033e092a7d3c34918da3e9a75fc38d1d7d3f1e0a88b3c9f6b15742864bc3978618727d0c7db0e1d2706497807280c7018c7da8a0f069627042fe8fc715323e841e683cb1f393f1e2d6834b0bfa3f1a7dacfb51feb0d2c5054fb594163ed40314ff3938a1c427f8c95b04953fbe3b387ed0e213b0e3178ec280c7018c5544f6b8aee1edc4314f0784820df2761c0d90c193ab630685170c253a2e284800e80c7018c5594bd190423a2a0fbc05d061a06740d581f715a9018e0318a0a97870514311420b85f2003a031c20b00c62f447618f071d5a1a6c1a58f0d196a196c5e185d70bca173c02e830d03562aac7d98f6a9d5b2f440318eac9fdb05747f3c919128d3f6e35a851d0d613c1e7838eac9edf1d940098fda9e4707e439d4f07869617a478688bf11861d8465a88170d3631b47ee8b3b07960f3473386af0a421494794865b155e3e2c5554ec380c6230c1058bd11e0e3c8c7618f0d117e205c65a880711860ee41e583cd1fba24644a38aaf154e3dbc07f862f01b2) (ReplayFast.packedGroup 6 0x42b61df831ea1571be445150a9913a429e37e85bca14b16dc18646f9913a1be42dc50a3861a1bfc2e04d259a4a2302850c75b03561c0a84fc14b028a0e2a84ec1470195426e33c8cf8a1333bfc84bc94b035d425637386e911f54246163820ca1130764106507f9022219261bc2c7186d41ce06a80d1027605ea838c45f08ae2cba837c8431c95418e2af8622a0b704fc0bd4d05835a3412825c7e70fca00c27f2c02d0056200a7f1c0ed0c453f5e22284a29f9704e436c4fc5852a06241244fa783861c427cec2c70ec221a27c3c3a702aa105a7c0c321186a0ef448f4f6f8a2a1182596c1a516593d661d48f178fa2229276fc6e91139129e371873f10221c8440888bf0a9e129c4608edf026e1cfc37187c512122654380854f1e1310dc2474ee796763ab2253c8110e7e1b8c3e28863094e1c0276fc29b1ac53b2e1cc830a9d5b153c754c137161d30d6190829b06452f9602f830a96731ddc00d84e293731bac59c49b18e161c3429e44658d0a2f9a1bbc5eb1505067e1bb819f07960f347eb8f9c86ef067c1cc908f1fce0ddc2328be5137217bc1a589b0937337f44f944658bae0ee435289b914da17bc2f6846513cd26e61e483b111da26e483185ef13d926e654a85d70d4a17b42324583905e1cd2232c34907320f2c1e68f0d18b622946368b8b0f6214940ce8f3108ca004c3b28583117e415c1cc8c5b114a14947868eaa8b073dbc59e446595163aac4dc8be686ef067c1cc83b9211e3f9c35284650696331453a8c5b114a2e2c7658dad1f8a42143d8819d21122f9c1bb4465a11e3f9c476819f07320ee41e483b10b0630d42328dfd8696331261ac19f17cb0d246fe8aaa9363331454d4583a11e3f9c476819f07920ec44d890630696316c31383990b060c2a5e8c6670cc600c25d1c2db008126c67f3908f0692067c1cc86a517163b2c185819d00ba26c483f8349150217ac84488bf18b63f2c7b7908493631dcc5f287108d9711342e5419fa11e3f9c365819e917311ec680478f8d0a22fa365cab311720ee42eb8f0d1fc6239c1d890930c4e1b2c32a866b168e1e3c53885a11d523a6c44e8f1714f11e3e473878e9173239c1dc88b9188229b245cc8e70762424c365878f885e0b8433441f783561d6c682419fa11e3f9c0cf81f68deb164c370419f86960ee41e483b1033e3314626878f11ce2e8c232ca75148e41144f943779e6229da0cfc34b07720f2c1e483cd0762216c3528397072a1bd41bb8ad50f1e178c036830d033e22e43138464917301b42f18b470b763de484b446587620f241dc878f00da0c340cf819d14fa23b42328f3115ba22e445f86790dae1b6c2ca814f184a2a4245cc8251d563f747bc8f811eb1119647684650ff90dde42d83c907960ee41ca86f506ed11960b984648deb0d2c0d5875b061a019c7848f87113a25544b386e90dc63e9a1bbc8e706ee0e541cb83b90dea19e45d18a7520e237d461a87f3157222e42d086850c4e41ba493c2e1085d1bd6473837707720ec445986270caa1e1c55c87ed0de91e1e2d0860c8deb249c53841f78772423c7f3834b03ee19e43c38aa314da30d43f986f5198a26ec54d46f59546239c1a583b907920ec41cb83950dea2f4454d81ab0eb60c3402f88b50caa26c454b4bd191ce0ee453683cd07622e5c6138a9f152e22e4342866905c210bc36788990e7a1d9c76f8a9c93631a147ee8eab1f0a1c0c29187048fa717ac79a41f786960ee41d8908f1fce07dc66287d3154629b454d87ed124f239c45c866905c210bc3678cd08fa7423c3c38fe68f1f293c53e89fb11da41123c3c4f51565149e170889488cb10bc44386e083ef0ec41e483b908ca1bd445f8377072a0e5c1a581f70a4e3f74755892d1d5a16a42d380731fd623f2293c34b1042153430786270a4e06ac186858380ba173a293cab311ce22e43f6905a83ef0ec41e483b908ca1bd445f8395072e0d2c1e690910b062f4484a852703ee293a37acaa313d628fc53688e72089192e0ba842c8b07249c5594465917e0dd41bb8395072e0f2c1e6885b08ca160c7ee8eab1212275c756889b0b52169c47e819f031e3b7441484eb0f3614943074583917e201c1bb83b907920f3441288210a9a184c30785a90b4e189c2c1805d0b9e2a8c54f88e70fba3b9a2c1c39706961a94186819f035623f484b85eb0b062a8c54e8a9f15363fcc5404583936213d6473905c88cb22fc1ca839707720f2c1e686a5152a1bd47ee8eab121224644c38999135226b44d28939128e192c0b08fe5152a424445f839506960f241e6885b0d4a0c340d584650bd613d4293c8e711720ffc3f68ab889eb2afc56a904b1521119618681ab184a02c42c1809900060134232889d09ea1e1c3c7852689eb1f4c27a85268deb2a5437a8fe580ba42527d3c1e512930b3410646f590420d2c42d830d0356252484886f50bd6249c4d8cad51f662a42493c8e720e51bd62a68547104220941a583b907920f343528f6f124e1bd444e494995462a6c4738fe4924f1a948488fa68deb0c340d5819f072a0e5c37a8003124a249c4c589b11236272c23290988deb0c340d5819f072e425c37a89489f4f0c340d58395072e172c2268949009a02c40b08945135226b47d390998c9642624a4c30d03560e541cb89490c96425c4d68fa721331f4c2935097926a)) (q (ReplayFast.packedGroup 6 0x4a2e23c85d2a5130f2418f528787464a161978308a50707648d452819dce12c263bc15318ed017e02f830ca477419491d527f9a76187293ec00b01ed49ee2fd85cea4f31a045f34b09893a2c2293bc3bf235149d60cc81faa4e711247255271832607225e9cbd309bd12362468720a4df17c42e7526d833a170402e8318a4d724c4039526984ba1ea2933c3650be2021c6ed52658826105c14882caa4c720c4471926187c2234a92fc5f709bd36ae6d585b8a4bb112424e523d8dd248f292dc9d7105949663d98862a4af237c4594c7998f20782658c7531961304641b8c10a4ab209c460829b248d3c5e1cd8f169317262c4b552538016022a928c27504f6105a927c5250a3e1ada926c2730595492e34192498786230a923c6e30e4549163e48c5ea4871b8c3a28cc8a48323cc44a523f8fba22ba91ec1830e0548ee40c8868a473080411a5237821a104a804d009061548d631c86371675381e2398e06a4670e9c918c647114d48be32284590b71458615f9160a45b1f34162886483fb07f4195522b8e1e1c541158780a453182c45184e9244f1ec43d35225a156118a604c3b11811488e40c8ddca0670e9481952218f9a22941398864a43f0f045eb521d889a1c3a603c44d180d486e1c988a4a43315142a98862a42f202c68352158a121872909c76b160d48461638416a41f202c5fe520d84ea1042905c8dd1165482625184e0a40f017488d52058f9e228a901c6371145371e1d58dc7062148063dd8702a3ff01ec2fd5067a0ce15fa8fec633114547ee31e8c4aa3f303d431151f78c66330a8fac3a3061547ce1e78819118947c61b380d2a3df03540698051014902ce1aa8013016547b61a58d1ea3d7021c2e751e989ca3f5c27351e78946479622487a6a3c700e44ac81e0a3c30e4c51c51df85c622428d8c76b236147763d98794a3b7177c65d5021961a40828ecca3914d234bc53151d7823e30c48eac00b0119474e39e87110e261f6c56d82f305ea1d7c007846d1515275e48489d6a0cb0a4483251d19146229c3e5839d18bd473e15a8405007a215277bc5a71ded2c9e33e85db1a1616e422f845d0f0e230c7aa86af025e0a7c593466b916619ac3f988b0a39b16542f686d6a3971dbc8e4c1ef0e69323e3e78c8ea38f3b5435786b10ade042c59e51c587d623528e1c8df238321348dfc3e911a546f647482e3113146ee45391b98d52104a8dbc8c1178a04ac1498b0ea36b29f45338d4b149d46ce17a82f3001e0bbc1788e4b0a5e111c22487330e7607ec68491b18ede2012890c5df224146be2ca88ed0dc146b601489cf0fa946ae37d830898070f2458f831f100e300a831d0630c3d46a6197831ea34f056431f86b0a34b202451851a39562296475f8a6ea34327fc5178a1d1442270c50f519f96a22ab28cec4d3186145861628b3c9ef701b40ad917322c202dc7bd890d0031466e08c838a9b2722744518dbf0876190431e8d92a33314e423f51978be2022a8cac5f10199464e295850a9b330d4c6cc519184ca0a228c7c665171d46363e28b84a31709fc12f518985ba08d28c3c11b085d461608e8178a3070cd41844d2b86c234aa754c5451d5146060c481e2a2ff0e8c4554b2d88be115c596517d8dc645dc8ba917b22f945d65c289bf22e945f676e8b0f041a09d459d517b83ae3dc4391517991d628328bbc1a922eb06845975173834a0c328b8c3e722df0d6c195516d908a42ba8b5c84111a545a646d88d2a2cf1f441d288a4a2cb21c436e51638ede2f6a8b0c39f035a0c426e0c56b1b810b0616081a90419457e1d3915d8c72229a8adc687118545660b68430a2af16848aac6330b71454e2168429111623ba8a8c4510dce1c128a7c4871aa145362c6888ea297056c0585149857e399a8a3c3c3167945161d18df2a287236c46a514190661e9a89fc6ef120144f630e913b8ace1e9a89cc8470d2e2362095c1290256230a89bc8d910e6235289ac3f111b144ce0a080a0a25f238c897513182da1b62897c3e711a544ae14d912aa25b060c184512b851e1042894c5a51139449e2a18580a24b1adc2a2857ea247113c597512188ba2cd444d85bca23f18f4453511d8c66229a88dc5a10c6616ea88cc57b10d1445e63c81e2a22b0e7c184911384e21042888c1a5031d443e1d081590825443633e8bfaa2170cbc63f5109a0360052883c94f036144162a78720a20718f462751018c66313a87fc3a308213ebe0d38fae9e830e847a04c6b865e0ecc63550fd81aa04ee09d80a4a1f7230c5e2829ca1f323f475650f7877e2e7a87acf79161d43ce0fd873aa1e3208448f50ef8aba1cea876c8bf0a9a184a875c3d1064204d446150e98f9e3ca4873c5211145439602380dea1c70ea481950e187a2025419050df875e241c4bb4c0d91d2303286ec6451145436e21c84f09adf0e646b750d98c7a338a86bc90712ee0eb286ac6990c39412600c80b28eaf1d5c82450d385520b9a7a2c3b71e8936d61e68db4989b0d3462650d19b2221a2653c8eb194d433e20a810b0821433646e88d0a1973c3c864c06f0b75431e434840d0d6d43162d08cc2a187205c34088bea1830d9c72b50bf857e36e443250bd83de0b5c15b50bb87c2239434788d4a17323ac45950b78732229285ac1ed07c60caa859c1ad073e0c22858c3cf1b722302857c25b0f51) (ReplayFast.packedGroup 6 0x1ec43d48e5ea84b3114270542384f6471aa10c62d189d507e1fc869511b150763b493249e9336fc8718f48a837283c3b08ac8a833337c545541781e601028b4c83f22d150564b59264a8270fe402054118ba23844045540f83da0caaa06c5d30176172aa03c6c1280d502e3b88497160d50261af93fca80f1aec2e554058ee24d32a01c6932199500616b8234a7ff1ed458d534d90964d329fec3f927f7027c19553f98f6a42da9fbc5e30bbe27a29fac3a308254fce3b58738a7e32dc439d53ef9326245a7c7c2a711292dae2b3814b16d505560aa8f8ea7db0f941f18040a7d721144218040a7d3225c447828505c94f9e4a78916a7cb20dc47188d6a7c7142499453e18f6a21929efc39314dd4f761c88e66a7b72ed41bf8f738c4e3dca9ecc11f0119449e2599127096d4f5e11e823b05060ba29eacda3114d34661aa8d18a7a70a0c17353d18aae12729e7c5ef17a2173a9e6c84b2797213402053c991ee2342654c5db19514f1e06880cb022a05ec36a88d0a78b295c9e1c2f7147d4c7e348931ea7830b64449495383060a541358952a77f06640ca8238a77b0bd49ddc2f3001d43c641190f0a7730fac46953b78c6618429dac88b10fa0a229d9c61f0c3a03b487fc5010061254e0f1895303613d761d190ff08262c6c6278275236e04347ae53b193a63d9a9d7d3af13ce0cec4f153af86a60d0451d53ad93ee0d4c53c517183e245c404f8b0716ee2f6a9d5c3f7262d4ea63b08862a74f06dc38953a595624e8e4088aaca7431ecc5575029858e40a275dc7351d761ce29cfc19f144d48d65539085a0d648d4842939d902e1e3a842c3cd206a421448f91d0a46b41ac81a88c3178a1a1c48f8b0f246a47429cdc83d00814e66556939797262aba9cac01d09bd3fc61d98ff0a7270e4c6d2425984b201029c8caa9271f367c557538d8eae282a9c5cc6714dd4e261dc8baaa70f2eac5545385876629ba9c1c73b0e6a1da424e5381909a234a9bfcbb1116d4df634a8040a6f7222436d537990362ab29bbd1a9144d4dd64a3815ea6e71da460a537191ba41729b7c8db18814db63498040a6d7236c4595369828a01029b3c8b310fa22da335c8e70cd54d96505835114dd4d8e4608bc5188d483613d920ca22709dc8894337866e07448565361870e4c9a9afc83500814d7603d926ea6b74d6c508874f159d4d6e3a0875b14254d6656a875b14314d5e13d90d6a6ab168c2d28b12a6a703b401853518e8206b45c2827b06114d3e3b68839269b126439b534b8dc61d0438053498fba1eaa9a3c65d0cb200c2900c6e524014d161a28be4a687355440053418a7214ec2e9533f95d20efc53d533d948a07645624ff186763fc299dc2870631387e04183631c3d4ce631e8c54a66f0ecc7f85335964a1ea2999c031168a13f430e516590de4592998c11925754cbe39c8733056607ea996c5cf0ba617b423f532b8cb2188a994c7ad0f4e0abc12f5327855a097a992c4791f661c3c3898e110a760a1c01853238aba11242855321801a1414130531f8a0200c432b931d81ce187a98dc2fd001d4c6600580a0a62f213446c4b279a1618a42d08811164d4aee0a092baa62b1b6c44186d8a6271ed4518531182964c0a987c7670e69349e2ef87591a4d4c363728c870f7631544118703191e044c13b8907167626bc58786830d0e1922985c7690e694c265cf8a32a60f206c518529f8ef24a7a982c34114394c0e0a1861ea60323b48ef495392a6252a97fc94b25fb263c24752fb9096010297cc3f925ef0fdc02052f583b207740d752f3874a0b1420852f182ea1b7a7fccff91f893fc61c98bb5243640d418f837f06fa149408387b518be44ac0c48ff0a5df006c2fb50e58c22182c09890e4a5db20f446852eb8ef22262974c24105114b9e16a8894a5cb0fac95152e38dca2cd2970ce2d14614b7e04d800ea5bb05b402052db84fa0b9296cc6c702e6372c44a52d782a6399a96ac1eb04754b4e0fc8734a5a3158c5ea52cf98be256c12452cd918622fc305829f0a9a311a965c6e51c614b26296850ca31b299452f8a03231a2982963ca5f0356280a70ace1514014b16197834314014b0e0a383faa583189430e811901ed4afe01586769c07380c51952bd94ca1f1452f52bb80ae03da95cca21143a278450f8e5b86720ecc72d52b7945a313c53a4d0f8eaa11742ec8d0e9a6b1b8c69a51a5946646945174da39b462a643198ab6a56b168c0d28b30a56714cc33b52b18aaa14a42cd52af988a189430e81190a6e19da956c3f725514aae42388d0a553212446952a7856a214a952c4a309c613942988482a5470fa402052a1803608fa94fc01b04794a761598040a537368c4514491913612428c6c7c519ad067e181819e8c03080c300434986924142847c8bb211d018e18180629c671e147194d058e7e4632428c7bf1a09213e427803f10a1067e101819ea5331d5464a46019176180294bc74f1991423e181908e9b871f6c6e140639176018a8eec6e523b922e63f788b89dfb176477e49bf8e8a26fa726c5671c9939763b28e5c9fb31d147ec51cb9076472a8c5c8410e7542d61ad90b49edf10e47b7418d84de06327b3c2ab1ecd064e0c9918aa52b138c2ab84e6982b3054020529390962ddc5ea8738a267015c8995291802e084a947c63f0b754a360ce844d0e2d)))) (q (q (q (ReplayFast.packedGroup 6 0x55ae5f083fa9b33229c5658a7d1b3227eaab4c0412abf00f40a18d3b0c4953b645784010cba00fc01d8d3b29bb34a431254bf837e0a22200c8af089a3114a778c2f00162daca5f862529da052c33c8b452abe0104200856729ba53ee17094faaabf052c32a9526a9db052c46688cf0d2e0104153889528f552fe4578c2f29de53b462283b1089a1cf4a5f94a72abd531633c83b12989557e4579559985e3114aa9c00b2aa32dac3125531a9be228aa5fc00b16d6189c39e862502962334467869717aa010439d82a71a7a2e7644a8b5fa9be228c5af4b6b8232050c07b48afa97e22bcab48b6b29aa2e7423993112aa655aa5cec8af16d65354ab494bf2a62052caa88b9d2a62052c45794d52a8a55b25b5cb6b262255a4a9895592aa222bca5f955f2622408cab6cd7b0f4d55ae5a9800e96d722bc622861d16d61e9aab4c8af29aa52fca98956582965592ab3d3032ac55426aa2950908f955967268040aac71874ab0c5070081557e235800eaabb2c8c0205021a0421e9aaadc61d0c3e408ca7c94c0aab353544575557861628daaaaca47068227caa84c02f2651532e15a87a6915f52fc45794cb2a1253f2aa9c00f2aa301042af91f8a9fb2d4ca94861ca997532c1f98b4907e6532c5a9952929f9553e9fc8fe714c6299c532880b2a7d55361708288a1172ad44609307155e2e4456e8b9114c20e6484590b6aa971e241be554995c6293c56e8d2f1431369e453863d1b4d4fe653493f915d547ee8fd8aea915f52fca9788af2a1147ee5728aa515d247ec56651d994c247645014f919f2228daaa3d51915695516295844708f9550e5338aeb1432180451a553f918229a49fccae515d24fe451b48afa99622bc1f494bf2a7d467e520919f141555065648ac5158e2914a818a0eaa7f2d24a97551994b2423c51348afaa3219e44578e8eaa33532c4579519080154f653187b514c954ee57287b515d122bea9886971a762334457862301ae0ec45598a5927be0dfaa65c03d1a76532aa9ccfe714d154de1c68c4caa6b29e45c88a76aa6700fc1fd5531a97e54be30f861d00b654a2a95c6792a5554b647988950ef554ae22694a4aa53111c0075527807e1a82963d2c7143d4c1e9838a2eaa4b0cd4185552394a20cd451b5521a9f2510aa8fc4bd2a2d54764058d4eaa371afc3608894aa3300fc93f5517888a1272a8ac0570141544e85b8a30aa231eec0fb550f95c6206c56e5241aa164902a86ca6314be31ec532550b899e14c42cb55098cf23a3aa83c1cb05113a3e1d88e8ea0a341444fb550581ea003a2ecc5d91551540e0ec89b895ff2bd457f550186422942a7fca6d067628faa7ecb21008153ee4748894a9bb0ec4a6e54f980a65322a7bcc5915852d7e56a8ae316be2b9a70dce1b114953d654685df153d53ce5338a3514fa53c66fb8a18a9df133c2988484a9db12f42228480a97f0bf4a5f54eb94ea0e8c51641b983720a22a61c8c315d552fea61931100820ab415a87a9297e510aa74c2c714e9539e0b98030a9bf386ca6f8ad4a9cb229452f83991459538e1f994e187ea0102a6fcae30f662b9aa6ec8c329b72b5c5728c7b15d153669d288c0a9af295c62689e4a9ab0ad415687a8a9a7230ca68ca1b146e0d2c50d8adf16a22942a4ccd3d2931533e4768894a99b486c53f54998e0a526456b54cb8296050c31054c9822e03daa63cfe714cd531639e94a4a9870bf483194bf81ae22dca5f54c189a6173aa5fc3b105e652f65598a2717de2962a5dc1990e7552e655494b79f32289aa5aca9f0dd62a72a59cae715c628645278add29632024a57c6eb252d52b699e8a0ea9570f9c9e454a99fce2962a41d4831535529e33c94a59186526aa51cd3d29431c147198a310356285220ec41d08322252a4fc7bb214152765c88aaca93738d457554999a7a2304382949795a2206c567549591c21b5aa47d48f1559334e6698a36a9271c1456a4cd39436334c56b549185ca4902a47cc91155d52365748adb19222b82722ce4513ed34f669e8ad10dd62b3aa3ad4751565522e226947aa9132b8450b8ad303ee28caa43c2dd051151f6a3e8ac8a90b2b9c5718cb115a9520e31e8ac2a9031c0c555547f8dca1c12a3ecac318f62b1aa3dcaab156251e663d8aaea8ef2aa454a85dd13d951d65548a9528e72ac48fd8aaea8e328f45268a4b1492354c522546f945628d45198a3123f62892a36cb1b114629b4a35c63d14e551a65738ae318f62b52a33ca33146231ec51654658a6211f2a31c86510c622944518577022609cc7e454618a3a3f225d7cbaf0c39517e01885011c9d51760a080570149516e47692f0a8b31d0492354578ee62f8aa2ac3c5078e2c3aa29c1c306c20c62a28c2f305fa28dc1cc8a68937723ac82a89baa89f075ca26c81f0e4525260e989488deb23b437a544b8f8a1c0aa24c2e30ede08f2a23c45d18fa4ad65c38b470b824ad42dc54458fea22c2a21d0631a76188aa20c895111e0a8c13e877505c950fe2d08aa6a87b11a42708529089550ee0da92d4982f165460b541d8bda5072a1cc2f5001d50de0f593f2a86b1ccc39d876b03f550ce3b581b716f5301e4318c07096150c60df8318a21305640ad9108a85f243400a43d993020f6296bd2d7082950b63e2921aa8571dac39a4ea381b23a8a766c3511d9950a615881faa84f) (ReplayFast.packedGroup 6 0xfcc5a44403ab72111c11988af08064d1ca4c95b9080611ac45793470cb6111422382330c4e0ec4226873d2abe5314a9595c7870a1892ae2ca47066a28b2a62c73d07e60f84ae18041111a22242ac8bd90c4a1dfc69e8387051206740df94930e0a4ada6e6cc4f1459100eadc8447046622bc6e68b450806526612b87ac8807373411988af168a14dc242876d29de56e42228447089a557c6fa95c30e7a526417b8402a9330ec415682a729320a226e6c8af0a6e12143b682332b72111c22294ef2b860ec4226873d1b9a4abc312865701e60e1c0188b331f1e52660ce94989f1f4ed41448f8f10ee563a6e6c2332b72111c22294ef2b8611340a594c529aa373458655c387e60fd40208697107a15a2ae0d4d92b7933a656b8ae919d22baaadfc7750ef211fa7a8cab11ea22302adecae515d2312c575555f8296557a7a5cf4b155510062008ad8ab77527455755b9968608caadbc2fd0395378634b88471bc156be12b959390621ea2ab2c2ad07be010220dca4b0f6a2932200ca1516a2292a119c8af08365354119800d2aca5542119c8af04661944ad74233915e08cc20083b118621da43bb87732b6a4ef4ac955b585de551aad9c6150f4e159c42b519d8b864672ad7c233080222bc31383b12b5e196c9de94a90ed61dd4ad995b529b229a2adacc5b156556cea6c8a36ab5f30c43bb9584aaff0bbca544233883622bc1198615119e1e9a119c41b080222bcaa882330cae194461887690eee0ec49de8be12b5e0facabf55b1976a29b2ad7d4d52ac1569618c82f5011908ce457841b2aa21004a6a86272b4a11e432e85c90b86196c9a395af17c256c4ad9823307d65586694956084670ec41fd92c31b3204f40668233019d56ce20d94d5115e189c1d88781004220c43d387a90a0e09f4a85889511c636641b492c301a156c66f1876b1082547cab755af915e106caa893bcab4b106c20088af18621da43bb93bd2b4956b61f58040ab4b535429b8be12b4a0facac686772b530464ab0d5610c4956961d8957eab2b0cfc5a8555180161424aa8556d9df627aa20dd5a50802106c45795a9076256540a583b10eea56b4177956d2b3b1a3435d86b92b3956b60a583fd2ae2101435082b5054e1ae4a6755ab91862a4c5668cdf15d156a6ad28401115e106c38685370ece1dacad495530caa52a2ad4c14b05de55c420286a1055a0a9c14495a78cae00c2ad2c41b029622bc31388cd0d2e01041f488b12b41568e5418aa9155e2ab46a98ab0ab432964559959f976a29baacecf8f0081562e52c93bd2b15565e52b8aa5211e2892ac5cab32ad3316caacca33189628c2aa9d51927f1106e20d84472aa622baaa7ca1d260e2c7a20dc401115e106cab495590762553caca5571807a55c2aa7c65b0ca20ec43b593bd2a9d5566ab488af0836100432883b10eea1d9cab682f516d60bccaac556d9fce298c5308b9114d155a620d8be12ada55a445793470cb6172420084790e1a189c3c0958b28a6565aacdcab32b33289c5588c5b1896298aacbcab3144e316c52c5569aabe22bc9a3865b0ca21004386959707d255a45ec84210512066c132559791ee0fec15a88d0aadb22bc200841b17c2557c9a3865d0ca21c34ab6950b111a00fc2aa862501ee00248c8556da68e562c1f4956d2ad1106e200870d115e0ec4618919d099e1da43bb877308365656a6c8ab4ab275464a6855918bc627b2ac7c5690081106e20d8b4517c25634ac555039412540c51f558d91be309aac5d55f2af756041fd441baaf6106c5f0958aa5e32394978558baabe53e43128d3b0ac200fc1fd958991ca2342a65c8a71565106e29b957b0cae00c45f0955f076256041fd88e50dbe106c18c94caab030ab41538288aaf714dc1d8867702322f84a6582f305ea5566a948624a99739cc8cf4d7985e6296455894b91af1100645784012ab2052c30a94cb2af635ec586557b880222bcaac86152996052cabd8be1080955ee0a58b48aab31004457957b2ab211acac0958917c2194432d93470c4e0ec4ac5803d0076563400782f52b1e1dc4a54558f9566228ca6c92bd1c0a2ba2ac6cf4710ae1dc41798fe714ce4af4451558ba9aa1012ac4c6510ef256169de94a8ab0322bc200957b2ab211ac2e484cf09ae134c29b90772b0256141f583e92b06378402055858cb61944ac2865b0ca2189c1d888f711a20ad41fd92c3027a03349de8d999b3245165338acb14fa28d47ba89fa9b33366452e8a5313ca451450f4d999b32561e1cc8393144156161fb83f92956560e4238040ab0322bc200957b099e14dc83b8831161a120c9a38de11e8e56044718526ab031db43bc83b125f2003c17a957f9cf2467aabeca6116a2280aa76ca4f15ba2d4450c54a794be2ed453a4b9da9be228ca3444018e7a11341d88b9d115e100432d94a729d93e3e15a8f8ea9db1004abe846b173a53b45f0955f080955f6457957b8a6e408caa9847eaaf307c439d55779fce298c52f8a67258e4802abac76d28f555c601f8404973b22bc200865b0ca2189c226873d2ae2052c46786972a3e2f54a8595730d2e233c466814b00820a9c5ce55738e7634f2ab8c8af2ae2002c2239550aae31004aaf88af268e196c29b844d08fe12f426794ed2ad2189c39e956b07ce55b45af8d3d10961dc4ab7d4bb21e555b6471883d0a4d)) (q (ReplayFast.packedGroup 6 0x38146718a5eac5f299462d8a32aac32124a49c2530f514da6078800e884b235447b82dd11b221249de962d2ac2003c5f0805900b608040a68425046a06749b4949315aa1b8c56e5369a6d2297c7028ad2a6d31c1438386e326d158b616e819b03660a228f8d2410c3e385c99580d50ef6134c95784d70466173c8f8955aa6d31f1456d51f1828204e49de88d51e5e47c447b532b8ee2378cb15902308fe574c3d3932b108a4da270bd24101aa08cc22687830efa12f4b168e171b0558b639e93bd2c59385e6f1916b0d3223248c58e170f5158b6aa18fe7257a297c9638706ac57378c6178483188a00bc3d68bc304b24ca2a89d51314c55396a6f94690e025392b14c84d03de1ceab13c8d92c0a1872b12c8f10dba04e40bb562394ee575c53e84a714f55886ac388a4ac3f42dc5155619911a22faae1d5c3288657bc2e756058ac234eaadfd49b29cf38f4a86524181aa522a810d5c32886173c34c94f881ab57b406a448194a606e61df8a3881ab113481096192482408406a844d09022f0c2808c45204656fc269876d29ce21dc3d296132c0a06e42e7561382da46ba0dcc089010200c40dc800ea9cf03542408bc320461db426985012b7e311481096128903490481080d529ce56fc3bc82e3005a00bc29584812ba6188cb078e370b9e00246e7951b2a4f1eaca93825eac370e641c054e781aa373c06a960d099e134c92090212c3611d4aad85cf2c1e141c35088ed235e149ca73561d84b21ea2920d021089a4904b0cc5372b5611fcadf876d277a5812a48c2550f59490681080d5292256fc3bc802d005e14ac24095d30c46583c5e18e370012373c3d5825f0b9e00fc16c951b2481585e07380f12c21524681080d52c1a135c2698be12c2e52444038bc3188a173c66d961d0cf21a449de9618ac3b187c08b8053257604e406993bd01155246b0b80d52c1a1db426784d32042524423a9613ac26173aa48c03b09063114017861d0d225242b0bc0d51b9e0354b0684d32c3611d42e7960f0a0e585ab0dcc450f4d58667f388bf14d1584e22696030d22584cb02cfe72c09585e3d482592bf25856afd8030ac2702240409611ac0200c2b07c61d2bde188ab06d0230efe20bc3d356078c3a579c311502181aa408429b907708fe133c6f08831185e4d1cb03960b846644dab04c831226e581e34c86151cde0102b02ca5f14064b1c7e88a60ac07187c57680532c033d1c0075021a042134c11980d51062234c71487a9188a066c2e795ff80aa003aafed5f70b9d57ee03f800eabf3094c02055f78102003a810c0d510624082afac3c9147d57ce2a89454abe3510c80095ef828a53e206ac0d52bdb567445b4cd197463342af4c83b05b6533a64dc8bf156904ee694862281ab035433c8c9b089a1cf4af4876d17c204eaaf5c3592aed57a6811847f090200b499595e780b638da09dc13b2935579655595e1156504eeaef813b1185578e45f94972a1e57867198aaeabb7526ca52d4a50276573e53383c9149d04ee72f83c92bb5035664d95cf2ba61db43bc80d511da56acaf140d5aba6135c269844d0e7a4abc5f095c30b92526cabb95e106c6035417a813b01a1578e26984cf0dad578673091d92a92397c1e4919eabbf299c56e8ae3149e206c58f55dbabb6297a72fce5f148d57761e48d5f163e43ac7ef8bc5073a36e459e55dba596298a72fca4b1cbe38b2ae7d5cf2b56576630e95c31889575e52f83b914e957565098a61033e28baae7cc9b089a1cf495795d309a61db43bc8be129da526cae795772b8e47aaae9d02308fe574629b861cab9f39848ec8e41233d573653383b914f9572653183b914f14ae60d58a3499374ae464d959d8cb630ba95cd2b909a6133cae48be10ef208ccace88e3226e2d2c41f95cb85b62252ae4c68f11c21b5cad5c651185d5676ace873d2b921a64a7695ab2b8e510ca7c85ceab571134ad555c9a9da4abcae195c78c4e35eaa76ca671432293c53e833f076653b2ae1c61d2ab600f469d55b9907e0102adbcab32b5756ac7198aaaab57353c88fca9f223e2b1a95cc2332b3a34f4226873d204611fc240877f005a00bc298853726562c8486a861d01ae53e407b92bb0d1e00240208263107e0b6415b88950442088c0f688db11c60bd482d8e3181962acc71888af14b2561c95c8e65149538c64578bef14be38c4531559d8eda20dc811847f09022364016932b0d3234a295cd587216e321c72f8f8f876629d26bdd4a7114e31546a748afa57228aa446c88d1022202c56c488d95b6206c570440385e256da119c233115e14dc31383b12b72111c2228d7b2abe100c386846d111a2d1432a8c272b0201047c7859f2b3a23d42108289070e189433c95aaab3b2d2446585689f1f56e41198d7b080622341d88767193a56ec55a488dab72100c239846d0e1a08cc6bd955f088e22bc29b888d1f1e195c018958100821a34ae354d394f253163da8a7a9f1f189c1d8867701da189433c8b492b552236201870d046656e46bd955f088a111c4578537298a195c018959d0c4a0e1c144888d1f1d53162018767115e14dc11995b9088e11146bd955f08e653143ba83b10cee03b431282f10cf20bdca6954c587e6570c02085590b1a189408c8676880708ccadc84031af7111c3d694d5161a0e1c312814b1af5100e201948a9693) (ReplayFast.packedGroup 6 0x10baa28d13d250258d4b43861f2d3e19e489e93bd06025874020880705525a6401881732d1a10a402e832d117e555ca288aeaad0f1a9489e85ad0bfa53e4a29805b1a520c0407f961d100e596c46095cf2d162964b42c3992cfb2c7c50e565b95d65144b455635a27a00ecb3e963510ae23bc30f87a9027e066c12f82dd085d4a06b43965b0d425a1cb2d861f29f2173c2eb80d7277a4a04b42565bacf61664b1293bd2cb65a7e02a80410b9e1b0cb46565b860201040cd81992c3a0aa4144965b2d3b00c4b4dc085279d589647896250bde1b5ab43c03d2c6a5a1a89ec50722795a66129969785a60a22760c33f1d813836706842f027e187ab49c0d50eee04ecb495695aca622fab49d3bd2a8d59e633c9682a277141c89d5281956659e45348ae9159a28dc53f8a9324362ed4819903d0d4e2fbc1da852525015a4651b834714fd3d3e7a78a7aad1f0d1c7ae568daa4e186c090803104a60b44144562591e2187c36e81152c4956d609d80d50eee56d2aabc8bf2aad5a2e45288a70a4a3f243e68279149a460c5194c9b8cf2326ab44cdad1f911096aa2847d2a121e9c3d69527005a0024212803d10ad5a1e30f86792d0b2accb41ce2f2d0329a4574967f94fe3fc4528567dacf61a44b1a861eacf7141c346861ca2631a448985679a9b259de53796758772296209dc8b7027559ce56d8b9315c159c630f86230d2e34eab36c3812cd30df409780e0acc7011424584891625596e00f836b046958fe5628b93158d5646434827510c54cdeac88a94a4ff0e041bf8297049514ae07380308463290499b8a6e827704ec34c861f01e2003c07390d50a5600c4133823301aa08c493f813901ae360c01e85fd11aa4ef45f0963f0b5a11e43c085992cb61a9447286d90bde2acc52c93af2b0e0dfc45288a729ce1f2c7e48dad144d596eb1688f6ac7f551426984cf0db2598aa5eca270732296293fc699007a49fa118c6992c1504ee06a8233027611ec118868f0c3e52f4591963f008203acb2bd561006152f63479626a1a7561c51383a314a5354e41888d68463354c09d82311646035423c847b0466595c47b90d3119258743d3861b001e015402085cf2ac217ec018816f0241434e591965a9aa708c406a8831164658743ba87670466234c4718be1001e0bd473c96668463035409d84790466510ca7c85cf2cd253e406b96271a52016c34b802b022a17eca8f8d5304165174869878106ce032c1188428a1a71dac80290d3119210ba6a9c8f711a6082cb36800f05e652f45138ab315fe51c4b15966f14c629545308d5314c959bea7395871b4a3992b36c697279559a606a813b08f2510ca7c85cf046659a42fd566b86d2032ab34c775004253e4694805b022a082ca2e80cb2cd2238c217887711a559a69dd8368accf29645208a6f0766467a09dc13b0d1e187430f954509a6133c36c9665822a34a2b2eca59270a2902b2ccac713722b12b20d61d1e4a5904018413b82762c8cb2c965d1192587400782f52cc72accb2fca592cbe59861cc8a26acbf57b4453565d964608ccb2dd64d11b1596659182332caf59344695655ab3e2962b15cac914ba29cc99b8a44abdb2aa431e8a94ab1755146bcd527008104ee06a813b04661cf4af696270d2e34ec3118d2900b600b423e8777277a562c00782f9296655046bc863d14ae42dc5125623885610bc1b38d74ac0734ecb02869711ad04ee3b4813aabdb03543b9813baa8a04ec23e54d7a9ae287aad5c7050e021f24a74d3e7035d539e53d83b314994cae2de81110b714906a748a10a00b0104729800e9f9729646ad8ab481ab57b406a405180a2003a715d4e729b533a631e8ac4884b03dc12c85670c41035621295ab01aa1a44ae9861f09a6133c7e540d581aa49042128ce90e7a38ac33c868d26561dec26980412b561134a938c450082173c80295b3aa4e1404b0e87a904a65852a93c7a7055e1eb2995d241084a38ac34680d52b5658ac995878309a611d402088452c3a1ea412996150b9d38ae21295ab0c3a556c6224e17866a0d344f14de994be2c7c5234ce9ab561a3cae9861d0c3e134c2678c450db204e4aad4425a4820354119844d0e7a385c995877b09a61094b0195271bd200f401d813f10ae38ac0079623156623bc33c95b30f5209f421785cf010233a2b11c03b04be1ea2715c19b0f5133a667488c32c462fdc50f92bd163537a606a92411c2e4cac21296031c5637a43505653aca220445268cf914c959465308cf91491593e0d98234a00b201c45f8ce995ae40146745527985e120c622802d005e188c5e18e37001238aca93564d90920102b20d5610081580e06a92411c2e4cac3bd8425097a133c6f096030d325904b25d3472c9318540209647909239bab20c0d52482385c995877b09a612f42678de1084a1a64b0184750b9e590401882330082212416882532c8b0adc10d8288aa4b291ca928a2cac872934a928a32ac8301fcb1fc041109258f6b0e800eac771f149a556038d3230bc2418c45027700b409d442581aa490470b932b084a1dec957847509a6580c31393bd2c6158e65338d5d15d558de8ca80d106ce05eab1ac03b10ae585ab19d5cf173d580e30e85070b9e556cb0191f18076215a212c0d52482385c995877b255e135c119844d0e7a47c4313865d084a4d1ab18cab32c5e))) (q (q (ReplayFast.packedGroup 6 0x5c8665a9634ae3f0b5c2148221056d5c76a978ab4ae371ecc4059298980b301439d5719944a06ac5045715955e2ad4b89c8bf1186206cb6956dd916e5bac223913d0c4603b45e196dd0d2e1a3c02097132e2a522ab8bd6290f055c56b7584470c4603b489e96dd0d1e2f0c34b80412e26113439e97150ede0bc4557947f1555100e20193b4ae2b5bdcb89c47308e200c4a3a82510e1a0b5414456ddadd6111c89e862301da2f0cb87873d089a47ecb6e949aae2323bcb1151fb8e1a11cc238803105e25b7451b8aeb23f654ec34688a500820e8cb4b8a7eadbb19e4b6e569784a25a5ab87d6eb088e44f4b7887672d8d5c3653a8bfb148d5c2e00681cb0cf21134018826705120944020853f0d1a54aca4d8af9117e0a7c555947f15c62a34563882913a240daaf1c44d2bc55c260f682b6abc7526c33c95e2ac8b0944b224afd95fa5c1e19d833f14095c162ac856711295c0e53c8bfb14955c063b396f0a27b2f0c89e8d78adf30b5cb7c56ff8f662ac2b7ecb5326355bee41888d8adf3079c15b56c19a7a22fcb6093070e0a06ac509881b14295bde226873d2bc95bd645296f395561eec55755cb907e238cae556f18cf25bbeada8ab4addb292c1df8a78add7035417e96eaac1b1db43b7960cadd72d0406a56e98d220102b63c73d2d8d51fea3f8e2d0f764ae2b63c44d2d8d5b9e5688a31142a292c0d59182adcb2a345708c93158d5b8e2b185670e755b8607a931aadbf47e498d56dd955e32d455856db8eae2802b6cc21b056d5aee69e8aab2d76528c95cd2b9143140368068922adaf3d7453d533fa67e2932b6ac8ed1bd95b4e53b83bf1491244e6d28c4b0f6a044c43287970f3209cc378891299d333a455056d18f6a2ac2b67ca7727fe2b6ab66ca6f077e2902b65c6eb0f395b265708a7924222852b63cab3155e4b2c55556c58c7a2a7ab61d16d00815b06a4b88bead7f19e4ada56bd833a5aee3828aaaad73495459e54958d1e5252a2fc83128bd5ade6d28aaead6b1e9ca9388568d3f00fc34f56b393fe332450e56b1ac1e510c69d96af807a53e2b56ca13197a29dab55ca7914962b644e18a14ad5329a456f8a1b14fe270c528518da31a287ab51d1a31415176654185d915295a3609d8a9cab0b57b45594ce995ce18f4564413b99d22b7206ac0d502765a8c32d8c310eee5a3432a9584ad1b035409d96a30cb630c43bb87692b1a5a329cdc83f27355a8eb51813aad4f434c45356a5ad3e2acab51c62714b22acc62d96a1a77a289ab4fc8a71146353c3da969394ca2ed453d568da77a5a2e73c8be12ccd04ee45b813aa93b1dd4a54508b94b20ee4a4e4d2584823492212cbf71e9e22fa105d08f1a0e288209dc13b01aa1cf4212820b0ece1dd48458ab5155e47645568b912d0f0f24520508b827603541058775084a422cabf5683956a575655793792261422e39e87670eea17f41778ab50d4a2abc84595d52cff206c64b8c91117e0a6c2a7967e86ef0ddc4f6567f826e0a72b3eca55077229aab3cc29b053958962f791eaab6b22fc9bc8aaea23f447c571552f917e2abc461881b2b15082e212813b01aa082ca9755439b4a2932a97d5432a8e54bc9de93f8aa5f56d4179952eab6b19e4706ce3d1c1a298aaa1c76b2a8554865348ae92cfe2baaa8ac7b5291f294c58d8a1ea3772c7c5204baf95d22b9456f8a1b29622942105c13b2376109406a95b52c4a1dac5d7948f2a42173ca8a85fb013a082aa8ac5ef2a2a510aa47c0d5046604ec21296250ed659e455a873d22de073ca475679956a22348984bafaa8a2ad44468baeacb729948478a32ac6b298c8478a30ac4b04ec2129624a6274c4c519562585de554a7abcf5714d156ce5338a5d0c7a295aac5ca61077229da8ddc4252375550e55a9509911a518e5208b1f14b14d7e0a4935ea8a329a45758a7f2a76486a9afc1410c4146ee01e8d3b178539565588aaf101644c2706ccb514c9109609d80d50e1a08cc2128e0d08f644f4a8491bb26be1ea4b0e8e550c3e514489e86a0a8a323b4a3151bbaa120354706913d0276109438694512a1646eaa84c0d51c1a11ec09d84250eea4204ac251bba6be23cc8dd5463a8c6149c17086c78d8e10baa31c25f2c2a0b6ca8d85cea8a344f49af94509cab3c94afc8e54a8a344f4b0e87a90082003cad982a304a6173ca8d8e55250303ac30f51bba8821ea2898ca6f1a0e2962840c6910c3e585c09c887310ea1b72706c0d5084a1dccaa295090f4e1eb44198bc304b1109606a84251c1a378c3b490810f520104155849d0e75420642280409e9333e450e4e0d8e7a035409d8be1084a1dac6f182330ed24a0423d85992376101c2268123210223bc7068807277a550c7f38a551406297450f8a6914ca28e42bd8f491ffa17946df92231e6a1f2c7df4e0d8076585c70650819786378c2cc85ad0e7a17f435291310d224c7c2eb85ef0c3e099cb0b80f1100e003c9de95431ce6420445f88c128a229545018a1f14ca28e44f29463244636cc00987cb1dce12caa28d08f2cf942065348a372102596a8ddd3bd2a8646ecb3c9624a37739e47f38a5d143e29a451c8a532d060e8c1df91baa50355145e1958a837329bc68381b91181109609d8be101aa1c34119844d0e7a5a4c3c0842508f644f4940963528a223bcaab96650d42187aaabd153045e) (ReplayFast.packedGroup 6 0x2ee2b70d4c501aa111c35d8625001638c408c80f7007600f429b803108da003438686272a9a1e04b5a8265156629645da948714dd5536a6280d5088e1aec312800b1c62046407b81392c1600343868627046655346e18b0d10ee10bcad0554d8c4a046407b803b0a6e00c431382652a9a5682a62ce310d765c2c30c94c508da58e635d96e10c495316b958e31168a099ca62958d0caa227cb1c870d0dee582c35d85370c4e08cc226873d0bfa551423e8781086a189407982f707122364144880705720b44020853f05e20dcc5788ab12e622a2c88c8ac4ae632bdc43288690a3e5cbc2dc85c111361c8cb98806f021e042420b8a20ae63246c0148963139a267c7e287d909e21e72b97ca990af62a02b95d7272e555cb631395e2ae5758e4b0586bb1c6214dc31395450c4a0464a6dc0312932578aa62d6390e1a582c35d8e310a6e53145a286610caa309c47a94db2e4e551423e859f2932111442786250ad2505aa62c6bb1c6214dca62803101da5c2ab94c6192e155316a62972788da2d0aa62d60b1c6214dc01586772c721aec31382332a8a11f43c09499109e5c2c17880f32e4e53145595727888a00aca9582dd008215a436697258d9e10baaaccaeb15ce29f456e90f7149d531645388a32ab25b041d194c4ac731aec11991370e1a582c35d8e310a6e1dccaa2847d088a189408c80f300620bc4b1c8c27111221ccb6e93b4add728240ec8a3ead8328c46278a78acff23b4170842f085605d41b65639ac161dccaa28e310a6e1aec3128119006252640798627046617f455991fb0a6e19dc35280310ee611f422295450e7a23b4170952b085e01043678569156a201c55788c12cfe2ab2b05d6c12dd658e435d960aae4720c4586571d84ae526430c838aaddf1bac3925639ac725b04b75c77b08d65baab6ec2512b1d58e6718865b2d824d1c31396ef2dd65c042238b0d2932201cb8782ef2c7244c4b6e5715872629a2b87d6a722622baab85c62505fa0bfca9456ef9c62196cb608651268e1aec31382332dd6111c23586250efe5bbcb80cab32def5bcc45156ef85c238a4b1156e984ae0bf40e5954cad8311ccb75556d88e62d0aa85ca992ada2a02973caaf15622aac5058aad144e1ecc66b513b94ba2ed453950c18d2e1a649c08040980b10bc860842a8d77301489d844d28f6301471886bb0caa5bac33c862708da2ac45548cd399be2a0a602d2e71c621aec602913b0a6e334a973ce310d7619545a286970d32236ca858041107e4b9a669c679089a1cf4b7484850eda1de46698df52e39334e69e82f12d82334ab74c6790ece37d4b8e82f72e295796b898aae8d7744ec71886270d76578e5598ab12bb7312c557511faa922baa35ec129238d1aee7188537180a1aec33b811d023e44ecb7586790c4e113439e86bd0d2e1a64a8580412b96576c242876d0ef22acc555911f05e2528aaedc00b0e1a11b43ba85f500422accaed96a705de0c6471080cd06dd576e55982f123f729bc64dcc4f144d1af655a86bd090a1db4ada46bd8ece5bba35dd13b089a326ca3d8e310c4e2acc29b865700621af435d95db046647ec52c8bb514de0b4c21751fb9c62326c89d96eb0d1e195c34891fa993738c429b86570062576c16a86bb0d722254403868f1935301689d96eb1c62189c22684730cb630145ce515398aa28c2602d13b1c62196c60296eb08e619449a385c90cba170c235800b0cf2189c11991530d2e2d2ca8595cb20b64b2c1778e212bc61dbc01080cd2aed578e3bf81bf06320d94abbcd7b159629f466e89faa5975a9c559515388d611cc222800d0cf2113439e95e325961dbcabb9153027e1a8401f856705de43ca602ce310cb65bac239913b0c4e11345ce82331c62185c9a38c0529372d8c5a54c05add638c417b865b08d611cc89d8445001a19e4226873d29365ba401d95e50ede1dfc0fd8c04add338c432d885b0466185c9a382f10cba5bac2358473227614dc39e838b04fa5bdc38c876f2e1544eeb758e310c2a2c3489d9527100e010434c8c9aadbb29a45da8a7ead8b22fc57555eba16e289aaedc68d2dd156fe522863d147d56deb628ac6a5c34b847168f291429414650a8a3120a22a7aa95c70d08e2536eb4b8030a8d30b6c2174e31add6111c718861ca6f74dec36c4e31916e38c2965c44d293654acaeb95cd25965722718d6eb088e44f4a348e310d1e522c2399474a94b2accac28c4a9c6351a434786972a165bac2238bc30082003489e96dd0016188c71b802b04c60454016960f088a08cc226873d2b965294718846b0eda56da88fce331a9e447a718c83f01ae113439e848529b61dbc16c8d3d056e086c110822303da0c64a2e8e30a9b7035c3bf873b039e07e4a2e8021089a1cf4ae185fb01960cb48da8e5f1af60c7c7c794db114a38b46a754db91421eec7324f8f9f1e297aa52c83f001a11cc3b3877511a6222c15b81ff05de2accac296a6a8d35bac22386232dba44f4b078bc30cf208cc226873d2e025c3ca52946929be526c45288c31a9e38b4aeb54a5801638dc08a802b0cf2003422694a50392536cb918e0d06b20c62a52c73d294a23bcaab54a58cf21a3402082d708520d6cadf5153a2a61cf4aed876f293657aca5255db8e7a1dfc171842906b6576ab80c6792e025bc43b58ab52e460bbc7065723acb6)) (q (ReplayFast.packedGroup 6 0x582e4e2838a8e1b0bc438690af22821dd406a960b0e295836ad393b2ac1727143d4880711820ec44e2960b008142be41a90aeab4f194cad351418a0e4502b05c0f307151c363868ab48d7b189c9a388a70d62099c35e55ab87ba51a2386d6bf0e1955fe32885caa0570ea4815554da48622faa95c3a9114d1c3655a952b0e1a1dcc06a954d2aa7554cabac5cb0ba6021c2fd555385d64d1aaa6c73d15662ab4aa9861d09d22abc375881b0f2a1f0caa655538c4e4d1c4518267155e553640d8c9719222e443e08aa9117e0a6c5138dbf1dcd54d648f8965059954ae38680d50ca22e942e585d30bde0bc4797470d8ee61dd439e870d05e23b7655a8af1155a2abc40d8c9719222aa445f854f2b0a282c54a8a83144e1a0c5a384891db95486281800ea9df140c02052bf805e4afaa62c2f123f530c65528c31159947ee8fd8ab2a487206c55751fbab0a47ea618ca37220629fa386c70d0ee61dd492196d50b26187c0768c31006151fe2938030a4871dd4178873d05ee2ad473c92432bca22f4b85528389fa003a921d53511824c1c9218b911eba2b72921cf5d15c5464656e8a1914fa293c9418a348e1b194c32b80310eea1c34618c2f111da30c41d883dd07be0f6ca6888c1100e149c718c58d008130c617b967e8e1b2acc06a86530cae00c431391fb05d7071438a4233946e313c53f40d588061aec119844d01aa360c89b947b01aa1aec119840311aa490c46f8e310cb62d146c188d92c0a212c89b93170e1a1da43b58c3105d600346e69190a48708cc20186bb01aa360c89b972d1c61373602080f30c4903562018e311b9a196c29b94c5090a1dc43b6865528fe035422286610d76111c312800b01ee04e45a28233089a51ec59988b104fa55fc92188f4a98b38c46e68655080651fc06a84450cc21aec2238625001603dc09c803b007a00345a282330ece1daca5482ef116223d4a1a8855166609f4921547f9c62373432d8b45080614dc226947f188a1214a4c9574a8ff38c46e68b450cb6195433084030d7614dc39e870d0ece1da4613859f2a8a11f447a8625088a54ac07980410ad2201c1c4828905722ac45548869255f15ec5414dcd88061aec71885370c4e08cc6e6947f01aa002c2238625023203dc01881392d8e2c34599960d100e09f4957865111de10bcb8782ef22625482957d07729de121495784d30ee21b7caa388f105de490e214832d248551fe71886bb2e5253147188dcd268e189c226947f29322e72a3fd4c50d76189407984031c6214dc6e690770ca208cc9a382f10c4e113439e960d0eda1dbcae98af9001a072caa682e12d2e010441c85690ad62224217814f0d6e2b0ca3f8ac6aa9b2aaca3f94dbad822b8aa62cdcd1c6214dc20186bb0c4e3114242876d255e2acc32b8031293254c26e6c6bb1c62373423980d52e523734239963901a9373620187670ed61da435d8e310a6e189c119954508fa002c00684450c4a046401894db01ee00f401d813915663734599827d2caa10a4196954705de490e55a8a59180629026e6c8552aa60bbca1a4dc398962ac2201d60b1b863114718853709061aec6e6862501ae2d14330800b090a135c2698233089a1cf42019243257603dc09c91370efa51ec5868b33048222c446f8203298a0c0c5558ab1100e29645378aad0dc64d2ca2c87050f8e060cad583910701531604780cd14b229bc54a8a272a6e27b2921d499193a51ea201d60b1b863114718853709061aec6e686250cc2002c226840301ee00f492196b528f5490eb058dc3188a38c429b84830d763734312800b0cc2100c07b803b168a490c71488b0a487120c006844d0e7a34f413288b12d7a4ed2201d60b1b86311471885370d7637343128b4529de41dc119949901e6100c3be884f0ad2010416896448807582c6e18c451c6214dc35d8dcd0c4a03cc5a2848529de41dc3bc88b110e65b742014dcdac16370c71885370906002c24284d329de311435d8627255e189432b92431b9a03dc09c86df11ca5682a51c83f11ad490e71885372c16370c24186bb255e195c62286250016121426994ef0c4e11346e680f7007a04e436f92431c525ad2921d47b11da56826e6ce310a6e582c6e186bb255e195c0188c450c4e113439e94991a7a2d7c71885372c16370c62286bb255e195c0189499090a53bc119844d0e7a1de46e682e111da533c21588072d760d645598e5f14162ab49218aaa9b9b582c71885371b8612143bc8c450d764abc32b80312932189c226873d05e22acc53794a31b99370ea6280d5088e002c35d8e3104665534330862501ae03dc01e803b1b86563489b88d910a62ccc120973105de29645378a4107660e0ab98ca5914de289c1c68380ae57290452c8a6f076633045135683ae56235a6e1d4c501aa002c718954d0cc2111c35d862501ee00ec01e8b4508da003438697311b865ad4b414dc3ac1638c4aa694c501aa1c340068447168a002c33086bb0c4a03dc01d97331b8622c2b99c70d04ca4ed445857319bea1e04b5a82dd232139067208f56adc3298c5348a6114a631c451c566b804259aa493c92700615536a6280d5088e002cb0586bb1c6214dc31382330c4a046407b80310cee00f401d81392dc25534b988b3304fa5684472842eae63214c46b88e52d495cae403970b94162ab45578a4103b2) (q (ReplayFast.packedGroup 6 0x189c38a861d0c3e06dc0e085012a42003aaa1c1190c4954fe85b8b8b16af1ec45ab4cf1a42a33c471d4913937a213c48996871e4d548607580309e4f23047c98f271a4b0e6485b87b11a49244e2008a58909f10044de884f2a8e1cf43bb95431226223446083b10772289c559961914de0e6462d90b70cf2189c3d8919b0c3a187c06b838104821c540db821b045245bc15b814100ae54840204913911a17f45338a5514ca298c3da88bf10c654fc2bd85770ae204dc48982970539550e2fe9713111a577cb428b1f2a86292ab94ca25066a28fab89c88d14ce29545328a6314721ed443188bf2a7e15ec9cfc57107a20f3c14e49bd956a466c9cf89bd0fb61c540e28401037a4ca4b6ec5092871570604495c09a4b34941be539f880226f43ed877514b2282cb6e88070f5209049cf8a2715665c461cc837cadbb4e7c46056bb86960d544f0500383ae400aadecb57061926f655a8ab3080226f2aabc39b073a0dd479d8eaa937b1dd4505873d137a2ab2a80caed0c3d26f652c8aaf0bfa206c3758c971722513c45f854f2a02229c45285250f860f344848eab137a190c34455018a9e1bac40d837517261e7479d844109e226647ee54d194060cfc51c519b8e12100a5d7d0f118bd100617882f708011516313849191462aca200c70d0a8a412c3f384010dee2ebc3bb80ed0f621cf42489191ae22188a248c6270cba569c4779191092253441d8974323360a8c173449191462b7450c8a35149e2b9c5518acb1022076494b88630bb612443935191ab7a228c5279191077e29f25d7c0ed0f621cf4b6e8baf2766188c3d185070716427cb894baf8f0203fc39e8627023a1974ad396bb152a23bcaab83b107be0f745d78adf15d62a4c51b8a512a462ba4566804111562d1ca80831f19be14fc1d4813503be077422956dd8f625d043d896dd2e1e19e49d9570f918622fc99f88112da55b7631395a7175e56f65758a7f22fe28da5d7c8a315ba2a445738acb102232522a2c2f10a8a1cf4200877705ee2ebc446970a8a8b0bdc20085450cf256f4b0c8aeaab7b0dccb6e970e8a8b10043868545100214bcaacc53b0c391516aac870d05fe0a1401584010f021c243d8873d0a8a5ca431386512b7a2234ba4ccef2e8f2a445738c9515955ca62e985cb01160d9c2f780c311de10ca2a2c4010e1a1ec439e8a952e522b745758ae3149e2b9c4468863117e2e7c5c98545026e4d544dc57298e1a556420087b106e65c3c3c08a9505fe099c10184070e7a290417e888d11820f441e788a511465ca408986451b2a2192aacc2f70e1a10043d89558ae1f5c3c51b56f1911a2302aacd559144e3b7658d8a6e88031c3439e87db0eea1dcc3f887fd10fa21fc20096f105e203b4ba297472b4e3b72ba3cded1db95d0e215842f02de0db2200d74305e219e43d882f708025d02ba1c2f12e855d169a3861eae8703b430f865d2b4e47eaba0caeb2e7329fc58d8a36ad8f0e1454856bd91c64bb29bcc44b001d0e16540863d150d07fe17880d50e2a0e143ba96c70eea2714386828303760bfc17b81ff2e0a538cb05913726f2051446496bcae0b54845905379ac1644dc0a2970525db351c0204d218d2e4bb21c2c70d01aa1c5469082f10eea5b1c3ba81bb26f20bfc46683f307ea003c02083850a061892b5fc83d1129348606a871505e21dd43868d212d8e1dd4386828303764afc17f937907e60fd40078041107a140c44a85571d694de6b058617226d348634795a7050644dc1f983f517760102386c0d50e1a348438a9379184e5afcb9c573b968a3e2ab5fc77510e659fe4e287a89a431c3406a87151a420704b5f4d218e1a035438a8d210f025cec38a9379109e22dc613865511ea0bfc58b967f2e7f0f7cb89c3dd0081100673c97132dda1002b9ed5810081348655a80d50e1a1c54690973b83765afe5a288b69a431dd438680d50e2a4de46fa8e79138a22dc17f8d21001e19e484f86171c8e0104b0583ed07625c4c2005379916e07145a24d2181aa1c3438a8df50eea1cf4613888910e6003c690967f07620bdc73c88c126f21002b3fc1c705062714b0582f701e65afa690c5032cfe15a2386c0d50e1a3484b9cc2fd1c762d02b88c509168538ee284844b0f4e1594b5a4d218e1a348457583732e1e28dc06a873d0e2a070c50d8ae515be2ba440486eb2a76312c6d28e3b0f2e3ff439181130a2e3fe2b87cae515be2ba440486eb2a761cf46258da521c638ec3cb81130a2e246c4b18fc5137134861788d20ab834d1c2e94d218e1a2234b6e8d212b815aee9a395a70bb15706b5d87770e1a03549158715038208a417b95c10c3e1894ad3852d11de00c48cd824108565c3caac55c185ee0bfc17e80ed0062003c27e861d0c4e569c52095c12e220efc53757378c3e187407684fd00615cd65718ce115cd5cce313973189d21872b94ca8f15b62b840078a4d0dd6324464b84352252122c589570f911a230499f96ed2da61bac3da8796adbb19e4b0c56bb8e1a5b7406a96bb01e6582c38a56dd911a3482b5dd69701aa1c343c096bb2d8f0bf40e356c1a68e465e2e991970b9558e6ad39638ad772714446884f050606ecb5d56bf83fe5af615b8040ad77348417f82f703fe0adc0208b17962e003ab4bc0d50e2959fe2438aad192e2abab1cc6dd09b21b6a386c70d1569) (ReplayFast.packedGroup 6 0x4b64217579d90b62a54bcdc4070dc61e14461979d1fb25e6abcfc20b2eba1dfc011979f2c731654bbb88bf100e58e4537579f97ee5e7c9e1ca5717f64f0abcfc4070e7a1b8c3c2885b2f3e3f64bcd89c8af3f1cf442d979d880e5e3c371878517ce230cbb5979baf1a5d4451a576ba1ce5dba011c20b2eba1dfcbab976b00462ab2bccd58b2edb0bdcb6940239416008c1a88df514dd008e0118a94a78b0ee41df93c4a2fb056c2f4924f0d6e146c9a542758d065e3c3718681161e26b44c387d716764d2c5c2815908c210dc3908725117a081420a40238e7a1b8c47384a510b65db4011802703523f4422b82752f2e1a04341912922f95e5e6fa8a7284eb26fc371889f0f0a5d4490682752f2b5e54515576d91ce5db2bcac3b905e22972bb5d76b15593dc67b888c105220a6c10657938b2a5ddc4769639100e21dc4198835118201041d8816d085d5dde3ef80d52f095dae505976b2eae082c3bf8ab3152a3f64bb6c73d094a2aa4bc786e30d021a0cbb6977712455e463408683161e2cec32183a7114d5dae105877f2eae1b8cbae8ccf2ed62acabc7c1d7104e491abc6c2f12b995e2e2928700aed71654bc28a9521ce1cf435285fd2efe23045e288070cf258e4bb58a6eac73165447696390fc2149ab1cc03102e658e2bb5cfd90e7a1b8c25292332ed55e2612b8f472f0f2ccc00757858fbe1404329853ca46f0e9c91b88a6a1cf1f3c873934aaf071b8cbb48fd924625dae59d8c5f13225dacbc0ceff11395dfe3719255117a04dcaead5d50e415df60a18040aef72d149d948e78caa239c91f57798a0214f2918c3ab24615dde4c9976aa40b1904902577580522cec4d28b0f0afe04ac35a557f8bda55fa667c73d089a333c2015773967615fc32181590d6549c613f9270aee3176c62c863d1aae3f0c9ab88a6aedf48cc8a3575daeba2aba4e4d20d137d09d61a886830d0222f41e090272eda248c4df81a904ea09ec48782131392005abb6c68300c95dae00281d3091e1c92bb4c45f0f9e1c02baed75d15595d9e0ac86b6aecb37d417796d2aec3152c86d575d841634f43bf84a50e7a206cbab975d117e5d846fa8a052ec7325c5c8854f078204dcbad576194325d7e9008e3318aa321c64b9255172209dc29081131dcd5d7667d8d3d094a324464b8b91026e153c0eb975b9246264cbacc89d0883153c220848eaeaf082c555575591da305e0ba8c16aea72d1445a575183560d2c38290a10a4645ecba888252eaa0f0cba957558696247c4e393510fad5d4e90687d7138e273448f891b02560e84209575183560d2c8bd90270e4222fc46097431d595d3e09c811502ed5d3645f8c970a9e32444288c7d172204dc14d8ee7161e01bc8b99742ae97172c2e985f11e5d5d0e7bc889cae833f143ce57338ca24732a50c7bb10a2528462a8c870a42044c6c98fc89deb209477a45af8b5e2272b89c1ab24015b8662a973316d9551e5178a7718e62b3aa4ec34b2a7d4fde9fb89eb0bd62a025c7c59300611c3652a85df14ad100604085d284172ad48cd840104161f8c38a870d03825cea386d19b0802082c3f18715171e1c34a4e9179295e52a2a4ec7e32a8d082ea4e82ef041558ce52b8d0714d957562a7829c84172e3c200820b2baa309c4758777111a1cf4b0c86792c661ec4456861d09d25a16b2987950dd62a2c56d8c951589594e5708ac71d8a218ab19d19b116e2d14aefc1c10e29575638695d484172e3c38684010e7a58cc3d895df111a596c432820b14060b1c5295633aa8e577e61388eb29515526660910b025a012c5895547916e309c32a88f4aa430cb47938e60aa1329345008ecd147554065328b1f149952765c7870d2a1135766ae96e08e1b10043868bb10cc203b45c787e3111a22fc33c861e971f10048cd87ed171e527438a94af838a5ceaa4ec4010fda1c346fa95d4971f10045c787ed0e1a52725c7c7ed0caa2e3a200c401156938ee323864518bd2c163128119209510962f88b04880310941778400937b027400749138bae2bc45828e08909f22f4a6c4401884a10044de919b0e7a244c25287771c76213a793c083063138ee7938e3b15ba2b9c7828a4e9c7752bcb298553117a38ec5268811149138ee7ef8e3b0f62412c3f388a301fe5704a8088111032284c54e833f0c8a43ac59e5501942e565456d4e3b9c761c540de9438a95f2c7c46088bf1402293452483cb1ffa409ca5788a51146218c90c839d0a3a3aaaa57ca49149a1ec43e58e3b0e2a07140de9329001e1404021803101fe245c7738901273f1bb4390484f94ca53444274f27911a55247938cf09e9f106c19f8a170f6a2852793c88d2c325bc458f8a4b149a292420d86eb1b4a4864aab4cf194c2280c53194af1471244e2128401137a466c39e85fd0f02070ca848f370e2a1ec482595c1122633c456e963315cd33c60e18f370e2a1f943d888a32436189c793965319e23d3a793c8bf1aba33c633c950128a5244e5338a5514c2299451c8a571022316443188c1273e22fa212c401137a10943bb9518909f29845018a3910224a5c0ec922321d622fc37687270a9e2e52212c401137a213c52c8f271566466c20089bd109e1e044898a59076233c445f84251f260d6c85b953f0f620d3471d8715036e086c007832b013a27b2678c67919e2289c85b8c5b0f62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x524e30f967b01e201046e794928457099cbb2878500461de4101885b0e7a189cbc4822b13972b745488aa3146a1b8c2ef845d195e16e40d285a50b46240477f8dab1396242c2e087d700da5322bcac015096d08ae2fe86272d4e0b7c36782df0c4e5a9c47686a50e7a10bc21983b104560d6c5e29699080a048c556925505391b3e0b686cf1b9e533abc9c36702ea10cabc8c50913a55e262fe873d0046080c3bc976504ce1a94181978d037e0b7c144825322825e22bc6cadd15222a8c53386e30bbe117465785b92132060c0c29247117a154c413838302620a72bc4c04102465e34bc4978f94c22ed453b578d91da05b45d455b1ab62295abc4d255053a5dfc5e2577394aa2ed453557658cf2082c01187792eca1ec43f082752ee65e16bb78ad4aee71ec4451862727655dbe56e8a910e862a8abb6cdbf2d715d9633c975d968658e62849141215e3732a64c0150a3e12daa60c5932f09459e16f8257297d3bd67ae8cad87825dba4d2c02916762694587857f195909d69a393b280475d5cbae802304ea3bb632d8cd18fba22da13ac20b0efe5d7401182750fc221f443f8dcb268e33446768fe71dea3bb45304ef584161dfc6768fe7268e1ec43718eed143e42845014eed81da4642676d3472b820224a604cd18bda1b8408d907484eb09d4bae802319da33447768fe71dea2982776c2f105de5942668c73d0416216c3bf975d0046315c13a80d519da334450c8a0f1dda3f9c5018ef5917e201cb1c4eed894a10944ef85e91aae439c92a8be72eea099cae0803099a31cf4105885b0efe5d74011827501aa33b48b38fe710b63bd420384a5117e201c6689639258e287ca63834b2f1e439c7ec94c91b7e029c48d8eed122d58e617e82ff1d161e9a668ca2b14ba06ac1a58cd116aa174a8b3c0d5094a109439e978f11860bc48b382ef2b9d459e178916729933f648738be72f5627942f48d572ee9459e1788a5d19f20bbc5224ef5894a532450c8a0f140a3bd44ef84251cf222fc4ff8825104e3d7487383c322ce36fc59e54c9894a53247f38e79117e2094413963914e6288453e81ab1b7e43a47ac97751236245c2f48eed92d6243c00b8eecac73230c5fd83c3161e247c4d0963914ce5ba617b8a4eac73439c7ec8b3b2ee60e9c51588a70356044418854c9894a10945f388c32f1a0bc48738fd9299229ccbd28a52a9932fdc52e89e51deb33742f488bf0c861904412882722ce5dd2676c0d5041655fc3bf427584161dfcbae802318ae09d45564c578fbe14042c884750cb214f213ad75d004619e413a87e1268e5d1457686e3199e174a13ac27514152726873916724aa5e4213ac0d50dc6082c3bf975d004619e462b885b0e7a17f4bc78275080e33b44e488bd0e4233245598fd921ce153c09b803913020f4cbd2829c939323044e48fe7298e287c52e8fd91b7e1a0c77a49c99182201cbc78679084a4f0c313934704ce2acc5e284a521ce229c5548683161e247c59d89a1207a042c2bf89c913c933b633c8ced16853346b74934684eb1cf4bc780d504161dfcbae80230cf2315c252885b04ea29f45398fd921ce1a043418b0f123e2cec4d08dbf0c8615fc51088a7084a042c4f389c98bd21ada13ac0d504161dfcbae80230cf2315c42d873d19a209d445e913084eb0d4446089c9100e09d47f394c71eba287a13ac6790b5a1e1425284252786189c13a53c38c3e485420085d32c2e532213ac3512f1e4f0c56589fb22fa09d29e1d0e7176a5e4452e4cd18e7a5e3c371820b0efe129466888bd026e1c842a7975a99a35d7401186791182201c668937ba68e095c3d44cd196a65e249d94c578bda19445d291cd26f659ec90a887d10e623b408a813901aa05dcb0e85cd110301ec0074023aeba082c3bf802327862b3c44088e711865d947f38a6105ee37d4b69488195ba2a74252885b2c7229dc4408ac50276176c6ab8c59117e230c7aa87cf0fa20a7cbba488191da5e4c668888110da230c96c8c5699a323b42ca97930d221a346685639880e2fdc530976d11854f0e011820b2eba1dfcb1c93c3118637d4b8682f72bad4f0e3ee84a510b61cf447393c31412283c2ed8a0f0dc622fc5f388272f294f0e473873d27855d462a18720a7875d449e18df514d94f0e5fb93c2aea31294ba888bf104e5e5aba8c8bf104e5d42bcbcbe70dc61f7442d97970bb65e5664597838d621abc095891f134215fc22f851f0e015d464618be70dc61f7444f8785094a216c1e197512f2a5e0c45b57a78a02164429e57838bb6247c48583510c4e2d143588cdd04ce103400b80650342084ab1cc20b1556282cb1c802304161dfcbc197a715455eae8738fd9207a5ea65f38eab11855e9e252885b153222fc41290e71fb2230cbd28a57104e0bc45128dbf15e25dd2bd2d03d1d555e8652e979b873a3aaabc1c73d04161dfc25280232c725e6c45f88251566230c8738fd92f065dc451582f12f3f2974bceceab2077191c81d579bac72008c105975d0efe129442d873d2f1e5e6c5518a9922ce439c5f388c307862c3c48f89a12ee55e6e42d979aac73008c105975d0efe1654bbb979d065a0d44b1c86910d1a29bc4768595117e230c40383b12f4605cc5d18430af3b5d74011873d2f3e1a44346979d2f415e8e6e5947eaf4322fc4618807076229bc02088ed05b6) (ReplayFast.packedGroup 6 0x4ad455587851a4e1b8c4e587852bba2f9ca878a57144a588e1cc90e718b63c5c4618fdd1d5625740888107061e069493f550f8dc62f9c65790e7166a230c3e8950f2f3a287aaeeca551502288c8738f1724625ea2693ca8b159e2a7456e8a2f0bbe3d6491888bf11860a7c98e8c5f13a220a42a885471a4d4c76647889b245d4ad655587850ef2080c42d873d0dc64ad44e5ca9115465dbc51a85df08ba32bc0d681a5139614943eb89c7139a3bfcb1152b58dc61de442d873d263a176492a8be7256a2a544618be721ce1b8c6578b3504f25daca87977114554ad695a8a80a63b1de439e925517ce22fc461931d100e577454a56b987460d1ca0acc4f07863f2401c810d282957761d890e70dc632bc59a82790f625daca878a2105c6555e47694cf0f5210bc2c6825b25b9543e91881a529275e0462f531d9502288c8738f592462317c48f83d105ee28f278fc7850456082c011877910b60bc478f8add15aa2a44551976f14ce1b8c5f38caf04f2230c1d895cd1fba53044d68acb1dfa1f5a78fc2f10456082c0118779263a3c7c5458a9d14c2177c78b88bf11860ec414f958b079a530409d8ac5238e229a98ec3030ef22a2454d8a5f11862fdc1d895d729822b0c77e97709e3f0bc4181822b0e7a524c5f38f1f21ce4954461931d1532295ca7bcf172f494c7646190e70dc62cd43e8976b2ee25e7a78fd49305e208ac0119497263a00c407f8be7117e230c41383b1298253dc78f8a56a9ef1b8c8738b350fa23aaca7b531d84ce2f9c45f88c3104e0ec498e94f717ee29b4873979ca9ef295cbb58a52a63b0b7c98e54938dc60bc4181822b00461de439e8a5529262fdc4618a6b07625306171931ca92f164cbbb549395025b1c5438bb52ed25dc298ec361261b23b421552b5ad8e5e0c543516788ba4ad2640c5c10b7201bc640487f8fc2459a115c20b00461de4101873d0bfa08ac69e887f159e525c5448ad115aa324464b8b910536153c7568489026e248c4ae899912ae31d40c481e107923f143e1826d114921fe115820b1a7a008c3bc82030e7a17f443f8add15c62a44a8791279922325c5c8829b0a9e3ab42448137124625744cc895718ea06240f083c91f8a1efc135870290ff21fc1159127004549b6518839914c5449e39e8779155e16b433c96e1103620849868a8a90ff08ac1058d3d00461de439e85fd10fe2b3ca4b8a8915a22b5454d8c91192e2e4414d854f091204dc756829d12ba266431e8c59114e1f0c3e0955709e25d027d4ca6b0bbe29b243fc22b041634f401187790e7a3ea456e8ae315222a8cbb78c91192e2e44657845d18fa177c3df887e9f533ea455787bb166a5d7c5454fa9953a5d7c54f487f8536060c7738ead1ef24caa3a1cb3b121a268c00a9126845719e40118779041608ac3d8887d10fe1f846e587431f522b5454d8d2529ed1d0e11587df1b961f8443f887d0f625d9433c820b00461de4101873d0e863ea69a397450c3a272608b90230ba51d0e07f8679090a34943a1976f114642dcad947439f52272445288a307365b1c9368ac50e862a62936c6810d0618f432096b915393496ad395dc84575d5c11580d52eca1e1433c80230ef2080c42d873d24da349456e8a9115461b8c657976f04f23ea418181a51396227477f8525138e1f5a7d4caa315222b743718caf0bbe5dbc13c845d14ce1e1442d85fd263a2b2c34086831f523a0c9958ef09f53169484c8183030a491c45e882707060df448c81051f514c765518a9115ba1b8c65782790f0a216c2fe86a529825e34018852501fe3bc2936d3e3268e5d1430e85010062039c07592bb001d43fe0b880309a4b5d9411593e30cf2008c3bc82030e7a49b498e94930c4e56cc87f800f2576048c6928681207a18f43208a9d144a495448f8f5918bd34962fe8ac52eda5dfc6925493914e228c13d9492a63b4f8c06a86792982569c01892810cf2003c98e92baa4db08acbb2867924da5e2487fc61f0c3a03ac87f5789a7c64eea95dd14125755db62ec8ac5150e2a6400786e321ce11740c08b35170e1f440d7909912a2588e995891a9393295452b95b314c21d0c4e488a6a4db008c3bc97650456588c2ec83030e7a189c45388a304f61f3c4e48bb5073a49b434086832d722ab2936cac5150e2a6453986e308ba0d849368b86a7c700349f149c98f9e176452a8a5714ba298422e89c90b82043c9ab562381aa19e4a6095a700624a0433c95a7242a4eeaaeec6d70dba05c42fc552d801e4aee02088352c3942064768ba88457082c555822b156532de284844b196e393a115c6790456035401190810c3e5e5c02985d2a103082c33c97650456420413380230e7a189c95d9493914e228c3e794b90d021a0ca498c5b073a5ae451754b994ba316c5155493943e5db453052bb85ea189c105908105be00ac06a873d2f121424aa8844b1c52189472784872c46201c5ef978ea10300bc3288ba5242a4204a7c932c84575d9433c822b1566082c0118779257e485416f802b005e524cbd6800f0c3e187406b92bb01e2141c6e795630b2e54b485a8a5929722ab4b948a3f21ce5772bd6c2df2991524e95f921500460b7c0df97890c3e03c4ab18253051108ae11580230cf2524abd5c05b0c3d5e5e90a82df2f1353240075493a42a0b7ca649493001d53260d982550511)) (q (ReplayFast.packedGroup 6 0x536452083b1013a0caaa7dc023156139ee2f885ca99cf2ab4537820b00461dec6738d3d094a1cf4a7d8aae9abb0c2c0378d0711862f1473d4ce799ce4c340118d5d11ea22ca7e5c4371ec34bf462f4f1b871a29926aecce7194e4c3410580230ef61df45588ee102e222dc3d88d5d1e3629dc517958b14c20d1c1c6830b00ba3d840904f1b8416008c3bd85f30efa006c5e9c8110e7a218c2b58bd29abb05c401585f300364ecc33c86911aba0d7cb874bd38e7a1b8c4088ccf17a5357617b91ee99cf008c986865511ea3c6a653d30d0416008c3bd877d0e7a35747e58d3d111a329ca8d88b70f623564178960709d21e545574ca79a7a329c1b0801b2bba22dc6ac8ce705e20bbc18c82f52c0e0bcc043800f2562311429784490ffe137c16e892d018608041588428abbb0d845a281bf05ba24b417782f304020ac4155842b115a0a227e5d30d1aba082c011877d06c21dec39e8fcb2a3622dc3d895dd033a5692aeecb851559569618c82f32b49339e3d88ce6ab4b22dc59282f100fa3a2cb07551b86c2196c5a28661037e56927e5c36100363f2c45b8b2505de020c0b7812128ba36227e5cf1d168a22b40df82dd125a5a6417794c90401357698680231aba23d4a8d4d5d80463f2c6ae55cfae6247727e5d30d0caa0bc41778fcb0cf256d690a93bcaa9b13e427e84a2aa373c746aec88d05de0bc46ae550f911a2b6c53d8ae12ec622faa7dd76319f553de4e98274a61b4c3455a54978b5e228aa0acac50bd227d2a00cccd15b94f160f394008c9b00a44d9864ca6f719044514b87955a2e1c555530d955a082c5558023170d4ad655084a715452e1e55884a7156508ae5c381ad0455459e2d2807099bb17a466e815b0c82190c35a8b3b134615fc2a39750a28f23a445a843302de1fca893c5f123d540de0e9902717ba1544247402380462ad27f1c001030a0df41c083b701c13d266e592ba9e7f0a8c44a4f1f82963cfa776c2db106a4b62737cdcb106a39ba641c3dd085d26b6785889c925b0d840df82348047082c0118aaa845706948b38c831139008e556822b2a9a1cf410580230ef208ac69e82030bfa2a0cadd88bd224e2aba228c90d2f2908ae228822b0046082c4d68aab0ef224b273bce7714b124b639e8cd10fba2d1432d86152932230c6fa892d2b1526b6228822b0046082c555873d0ef23bb466887dd0c4e2d1432a85d9135a2b1435788bf118615ac40394fb2f3126b678f892d8caa17645a282670c4e1e1444f885b117e230c5f388271bea59f47a48bf71fba29cc536892d135a4ad27a4ca5d14ae294c77e91a7228d1146105822b0046114455548e781ae33022bac38d068e1042228ceed0ef215d45568cd111ce1f7406a87790e7a11423ebc6dd0b5704e4020457591ce2be2228cf490cf21b8c78f86270cc232dc22888c10e42491c09b829b0a9e15d422e8caf0b72060c87a45758762295c9e28b1f14da3f8c51f4451968a0b7c37187dd0f0a17f440388bd0aa6209c7a390370d062d1413386270dc6227c42d85fd123224245878931139e4ad40078043113a16ac22884890e0212c42ba87d6a56b1b8c22e8caf166a16e42e087d70b4a3de40128575249e069425b80ad00e140de52e8a99053a32bc098819d25d20e0a7a4c6791e3e1f743c28a87150222dc52a8b451e92230458f83b12cfa28f47f1c35b18193d2613386830d021b8c44f885b104e24245878995139e22742208f7917ba060c91e87050a461f5a78fc7dd2c725dec16f86bda9922d02115c22b0d7a56d2693c10d24c9272e3e8870304ee229235ec20b15563c7c98689cb0f0a08ac01187791a4e2be435e8aad0dc6333caba8ab317ce230c8738fe329ee296235ec8bf11860a7c35e88bf11860a7c5f38f4915653f8e52e962314551af656e86bd15893d269a382670c4e439c35e97a1114d349e78f822b11860ec44e580231fc63d24ae68d272b9d3f8e1d896511a4e562a7a4d4970d4a230c1d888bf100e16b43c2820310b617f43718be7199e3f8c81b8d271e92588c52c4f499e92287a81bd0e717ce22fc461829f1df2588c7ac96b914a53be677c8a1e9fc719442e585d30112372c01893c305be546a78fc9cb0e7a3c7c56e86e3199e2d0c2848cb701da19743114f1f9e3e4ad498689cb0456082c0118779040622fc461880707622be49bd8fe3282a2ab445f88c3053e16b442d85fd17ce439c5138f59206d50563bc82e30b9617ec1b384290186174a81bd415206e247c1e18a6ea82b5ae4539537ba68e1f849bd52b59396008c3bc820b10fe4d1c7f195749e3f272c115820b00460bc455987790ca23f8ca4b88bf1186201c1d885cb0bde4ad455688bf11860a7c5f390e7144e3d6435285ad0406216c2fe82f71c2e3c7c5374fe38806408c7f18dcaa61b08ac011877915224c34a0a8a2314aa2a2c3c28be72c4550563bc8a5515163c5c5f388c3076259f4a608a8715f240f4bd286411f854c36011877915222a2c4e5822b10b60bc4511930d150e439c7ac8dbf150e2f9c45f882715f25dd2986c77914462a4454586e3292e439c6678f590ca21a945118a910b5a080c42d85fd17ce22fc4618807104e0ec42e585ef13d20d3478f8a6b256b0b8c476842f0da605ccbd14f1f87465052693c35b05c64c324e5c7850456082c01187790406216c39e8f1f1a4e) (ReplayFast.packedGroup 6 0x5becb9e8add15aa29f45338a3515961b8c1c6834718ce32dc0ce800f276a010c120913702460ec41fc841108260dec5278d9102b203845e582caae7b21fc64686272d4d5bee8a0804098cb2eec9a38627191a21fc01188db2c960674b7d83f715ee5a9c53e8a6718ca28d2676c02310fe23845dd80d50ef233b434b86992576072cad7913d0082315c007964b00625b76075807f0b9a04842f8817cac97094c9da55af8d321a5cb254ced9776315c64680d5004620c467692150c3e54b6b0b93b3a9f2174a676c023226e2eec9a3802311b621fc646877910623d1c0e593b504a6189c4449551001e33b402083f92acd33b606a8de10a0e131c31280530ba132365dd8023191a4d1c9d982ff227a2c8c34c952c9777008c4188ced0ef256bc47182e3112a3a2c5dd96c7ac121a5c2cb4e8b805a3a2ab04c83111a12eee41888e30d1e2eec97288d6ab5f008c64e96092e82008c41895af0d1e234289ec509227956be011960911b656bab04c02310621ea412d8b4b2eb933b60118ced1062238cb6e530d8d5e52e292fd263004533b643f802319da4c3492f80231062582469088d111a61a64347804107ee5d32b04c02324be56be4709740aacf5a9ca76530d91b65d4a92fc87f19da008ca2f80ed0046497c34c869710621ea412d8040a4bf008c89b94e30a0e1892676c023193a008c4188f47039633b469088d111a61a64b9e4ced80464c3495f88311e8e072c9da82531696559c89b4c8dab5e008a43fc0231062497c43f887d1b961f843ef95c119da0bc4811847f0f5e003499388d290ff497c06a8c8d10fe570601595c090ff008c43f8e8b805e517a43fc03105be21fc41881bf1e8e0a2412982f51d16392a646d25f0efe315c64693c399da00c2646c02324be1dfc06a8831191a4f0cb0488d11a425d6a9e1cc571062174c59184012786583c34c85092a59582601188311e8e5b1c89c9608aeb71a64b2456c780462334aa89438a4bf008c92f887d2d8e20c4b6ed73111a63484951550f86ca03441168318a82b348497c525fa82a008c418950f2d8e238cb9892bb24be1de417188952dba00b45918596adbb5b74a2f573187d61a6446b525f80465054b6380d50efe5d6cb98801d24c600ac9f188310f524c9c92f573180560d8c041816f2e615d6eb6380d52a1e1dfcbd3802311c620c4bd1858b11c64ee4babd2a311a55b1ea0a80232d8e0bc4ba0d74115655d36a769741ab0a5952b87ce612ccd497e011913711a6390c444925eadbb20c47a396dd0f4d32367a38c8caa1f505401196c71062543c95f88e305e21ea43d3861511ae5c3c993573191c62ea418c842d03925c3e1f592baad8f236c78e5639aee62a42a87c62705e25682a7dc079001d5056011930d90621a3c87cc8e111a14056042926e8d7b1b8c35e4fcb902a491c14788648dff1f1c62f9173061a3bfc37f85bc994f205442e9015161d323612b82ff2f0d2f4e0338b2c92231f1c64046bda25201a2011c0231569082eb0785d28047082c0118aaa852b436c04ec99d12d501a63718b85165a1c02011caad0e7a082c011877d0ef612949868ca7013a1af4a0a87b1040617f45e9888d21f253ec55882950b5a3f2ca878c8d004a27dc9a58983069a055c03485e9086e02dc23080191222263214ac88d0dc63f2ca878863052a18fc3538cfb153d53ee39e802304161dec9868ca7013a1df425286bd282a2f4c44690f90f621a94a7d950fac7200949a588631306150c2be843725fa2682a7dc6e3094a42e4a874bd38e7a082c011877d0ef612949868ca70d7a1ec41018b2501fe2f4ca7d8fcb902258e45c2934b10c6405c4c181ad0ae63f2ab1cc811170a4d2c4318983035a146cb1c4bd38dc61cf45198f9317a628ac38188651e5a358c138923d29d12f4e252873d0d4a5b1c51285ed2afe135c5e956c78dc61c0c9a5886510c6260c22f82712c73150c83454158f62080c2fe86270cb62d1432a87eb1a7a0a546b88a2e852b223414a888d146628ac5189623144a36ac63e91dd10ca260cb0c8b912186436c83289991d591af698686bd116d43e65198c8d14611af601186bd041634f404e8ca7261a1dec252873d0c4e196c32a8aad111a289c14aca952c72260c6b1941513e227dc2ed87b318f62dcc67d8b91168e48f422b829521f158e64fc8ae1069a5d32a0ac34d00da330c8b98f791de6264422046bd8d7a2ab26b8c9f5069a189c32d8b450caa2a741338ac5282a01b466191730b823de477f845f121a317c00c8157016d1af698688b70dc60274653930d0416008c3bd84a50efa1cf4313865b168a19541338e092d8e0b746b8881113062a5435e88bf1c12153cb1c8aa913da2964341806d069a41ac7a18f688d7b095c59986bcad8f195447a88b0ad734ac42cd855b0f4d58e62a78a2b143e1a0c835975a8d7b0b7435e4d7194662a845a38d70ac4728ac2f489e0abbb287c1a689e49ae328cc4fc8ac915420d342f4806d135a17040ce8b2d051231b412b8a6499cf0aac0cb8200813b02745564c8da3ba32d42748c8c813b0274a7d820b00461df43bd8ce706ce006c39e8d63039e4e846b8409da9f6082c011877d0ef64c3467383670036329c39e8d63039e35c43d888111ac6073c04e88b69ae320446b88b84813b0d9c5a287eb05ba532411a8d8b1666003c17f8a59163e))) (q (q (ReplayFast.packedGroup 6 0x238c17796d99cf25a9c1bd86271142402451353498396008c67e8023269244da3ebc7d70c3d50560e293472ae94d2601181cb26920ec43ba941529ed592653b8a6107260dfaa4eca13145e527453055af8a5a1892aa1d6eb063e28faa7bd19f29b7282ca50c33f14814d2601188e12692238cba053499566008c0e5919b288e238c9a454478c3e174c0a194f8a69321f4313934705d65a9a967d4d50f5248fe0c9871499bb141c1159543164532de28394f690eb0ab49a48615247d100e3ee8c9c8457372c8a041cb955608ac6fa8023045632dc20181cb155e21d42ca877911c61a3c89b8ab307621a3c60d8c550c4e1b5c2f98c2b9cc2467a43ac68f11c630ac31396d510ea164c2c6973111ae18741f48cdc996f08ac6fa840303965924557440388062aaa620c041107e44ba444c3b111ad100ea2380230456238c444868f0ca22e94b99861d2046100c602c3e101e64e6c46b44038046238c6208403156522261158023196e0f84444944711c631040e58d3d0e7a333c6028add14324b3c60d88d7149e201c6644c0580460f844718c550c4e3014b70880711ad32de011822b11c6310455980230456238c0e58d3d199e511c62a84030c4e301634b86990082008c47183e905b632dc215842f1cae03042e94889a88e008c11588e31882072c69e877905c6333c44483e115663154313842b0b960d9c2fd4889804608ac4718c411566008c11588e3039634f466782e3288e315431384030d2e1a6402083e9196e3012201cc550c4e5b844039731179508ae555944704561a944448403039634f439e85fd18562acc64392011c6616be2908277022616bc7e4422b9112100c115964b288f072c557535384ee3f22976d36b168a0a663fa8c9c8457008c444822b05324b3e34c869725d90a664448c4103962abc559822b039634f4555873d18aa38cc2908298911308ac1788888a56f1efc4df48898046236c47081cb0e7a222457892cf0ef24d4c55996d929064ada9a9cae3146229e4b1c8c4ea59f5614a23488980464b3c46686990d2e236c43e888b10e6222411581cb0e7a17f42d69353094a1de45558aaf156634f4a508a26a6a734f45578aab0e7a03541b98c2b29b6189c274853d0c464d4c3bf964500814b3e11582f12b5d0a6662a8627190e1cf4900827702261eec1b996e10c3a13a43cd818505324b3ab6cc7bb240251b4b8c933914555b1e53c83a32dcd592e5559649ab0a30aab1cd5b715c556be01188db0e7a08acad78373039634f430e84e9155e2aaca6dca2718562acc42895471c66321c3dd8b6d240214841d5879b103e069496754479a7a4adca6d8c5515462a44bc28a350f7e511aad7c6270046236c0e59700a6cf536c61592b7a56e2b52615cc551565100ead79366845708ac6158402ab5f51145a24cdda9de1432201cab30046072c11584030d1e337292fcd4f06fd33766bd86270c3e34844689137107e5df2201c4032e81244e1fb88d288072acc2018779094a244c33c81cb1a7a216c39e8d7b2b52189c8938e0919ba189c39e8ccf2b5e174c274960e8807072c69e8d7b2b52189caba8403199e1ec4810ca752436297a489c0230396244c6bd862724be134c81049139af6189c30e902324bd08ae01188db11c25d0401188db1566008c1158679039621f406a88e11a7a216c39e8d7b0c4e56a4aba85d3122612943bc84252c1e13a4ad78cdd959e29d452f8ac315a227cc90d87c319b956beb1c95af0f7638cc9008c8716da486c3cd852104ee0e7453b8a7313ce091440e89a4ab5f2b6453c8ac7142a56bc4fb563994c2294c52e8a0313ca56be7ec8cdcab535bcc1bd422b8046236c470822b2e8154b61b2831898cb35ecad994832b6e1eec90d8a6d267229ca115d52d0456008c43e80d52b82187c2008c6501ed54b60e5802311b6523e313887f9af62aca115c02311b621f406a888b11c2072c69e873d10fe497ca478ad514fa299c51a8acb15c62a8c6fb85db18fa08ac50c87791521523e6bd95b3290658843dd8a31158e3e6454f545f94fa299c51a93b3871a0d1c804525f8c3e174ca7c8c65828644da43fc73d0c4e35ec56a8a7d14ce28d45658ae3071a37dc6338851143206743bc96390bca511c5519347051209041be83b1226d072e0118831039621f46e58c6510fd3a2e347865719db05cc36e4c6580465cc463286972ead32de8c385d30b9e134c2fd877f02de0d9c2184c65ae62235c1f495a92ab921fe01181cb10fa21fc6a388311696234243fc1cb0fba1ec443f84d897774ab402044d995660deeb10948e8397072c92f80231062072c471973117760354745837b16462f2c3478c650082572c26c85ca991b0e646fe4c658046238c418877f2d8e0b8c44a4bcba766187a1bdc02311c63a2c41897310ca219749a397a32d8e162cb2497312546235a0e5c02310fe2eec1bd8bcb2b5e1a6434786971d1620c406a8c650ef2010495d81cb227a003c64696dd28bd3236418958111a531963bf8597112a0b640204bcb804658241bdcbbb01aa008c418888919da1dfc1bd86970d32233495d95af227a5de4020800f179600c403f85d29797222cb2582532db10dee646888917760354011883106f6485430f97792a590dee39e8c8d19da21fc01188e10efe080c46d8bbb01aa20c442d85fd0cba4d1c1338f4718ca) (ReplayFast.packedGroup 6 0x8c3f288611a4a36a446888d925ee2394a764da980461f9426781cb10c2466c46888d911ca0ec4967955b0f62195cada8da8a113016c9dd4da9ac4229945018a1f14a60e8c7664d25908e141cab495a70c39327e312949126d121864308ab2960b569c98f861c90c3008c3f284cf23364b943bb95a703962184b3d861d0c3e140498f94f90b3200c4692811511ca1b642fc964d11b24b3c582870b2a592c1696787b106f521868cd904d2a061e023f2c86103961f9455995e30c4e33a4b4696390c3a1ed46d4405780ae327c312852d0c3d1f963f281cb10c24224429803b160a133a844c7e50ac200f4312861d023234a2582d19b179655f455949218bee4e52430cab310c2133c49087770fca008c424884723360104915871503262ccc9de8195001e071c07892bf0c3d21865598023099e466c3f289210eee072c39e8847109201040918b05277a2f84739922b2a821c541f5819d032a071c007826701e2016402a861f029a1744313814f0bae58bca5c88a30d6e15cc430949d211254fc8e889ff143a247c0ef820ca113280c8448a38adf72964a9f8a26960b2c143f38f3704fe2cca490c4cf0fca2acc8cd8023108e21240e5878109422764020922b0e2a070c0db800f01e2187c31389212d4d48ae3d8904b0f3e228c07386270c41248601183eb2336072c3c092e511461ec49158715036e08a499484290a022482aa0c8f726075a9c46a862726052c162849215160a4f8aa81d2e5268e5d142e9861d0a022bb2972c1c11e6d36a62748e388fcb2acc01181cb261a133c39e8da90fca1ddc97295e32a8233a4b4696390c7a540a678ccf114c229944048a62adbb0bcc17a8b16a5cb008c6d496dd25ca072c9e48022adbb141c3d787a704821ec4b6e83b111b15b7645186272b661884b6cc0d707051f966d481cb099e1e043f295852336573e45187b10e2a070cacc4de1ab5a23da3f2c023099e072c3f292e527911f9601f85072ad21ebc3d3825f0fca003424fc59f093e37826d4c02303964f246d4802325cb4b9446c4e398dd638e2abec6272afa4d1a7a7c65d268e412c79b827f0f5136a601184cf233600f45e593470cba189c0e5930d1b521ddc7a788d8aafb228c3d88715038a5662ab4c50713a53d3e1d8955b11461ec47a7841b0e2a0714ab4957caab7412c967530da95623626d4c7810382262e6d488a28b5f235415a9412899f2acc01181cb099e235446882b50b5e01041f581432b9e187a2d7c8470ac2537c677861c899f2acc011898b11ca072c2d784cf261921b652f839314e916be56d8acf14ee50b453044cf8046262c47284cf039621b435285fd0b5e2aac403873d0dc6333c390848713b22f822d7c5af283f2b4c52f8a751fe2291a436c02313162394267886d0396507aa4bc13d028e034aa0fc8d90d4a525c5698a5f14ea3fc452392f7a83e4bdaa4bc5fd0b5f1b8c2d78ab10f8a4d2c90d949714d916beaad86e314ca4af468288a50b5e4d2aae7c6272b8f529caadc8a3114e4af43e2839314f5027604e82c896bf228c55587c515612d3e1b081b50631262e55981cb099e2ac4555958519c51e962808b4e899f072c3bd84cf0ff60354abf81cb099e34f43bd87a515ce2b7456a8ae31012573c5658ae315aa2b9ca6f85ad094a1cf42fe862716be1e544318f2d0a823dbc5bf90da8f4b072c267886d1316214c01d87a49317072c47b8023131655661f588d89317072c26787a5a9be33bc9a444cf83961dec3d285ed174a19444c581390db2133cabf498b8ca24d223d2cab30046072c3be877b10da23dc4c587a515b62b3c53087c519c6189c85b861f0c3a28bc2808361224e4f0c6ba90d585ba10a23d2c8d910920104aac92150c3e435407880e70a021e7c3d2800f006206cca43555991b22124020862718a2189c9a382dd0e7a0354a6495590a121e94007828905ea0674b178d051c0a297aaacc8070c4a04e40788429001e0d84b17844b1c0a121c52f8e990e414d26aad8bca93174b9447b486d9566072c436898b00462394986d4df1a7a571c30e84e92546229453b839314c14a8e4528d4f0f2a2024620ca65243629ea4c5c98b039621b4a6f8ab32b0a228a4c5c1cb10da1fec06a877b0efa1cf401e8c411a7a2f2c313898b15b62b3c6718adc931723dc20385ad29be12941018627268e2d7c13388a315ce2b545338ae310121e5c43291dd048a0b244c58f6e988319445d285ed29f21732436c1cb0046211c283886d2ab237fa436c5070046211c3d341ff907e0fa446b41cb8396008c62092a326921a5c34c930d03fe21b46a2cd450081508e708939b8ba602142fd530d80464a8c9865349839631040119349261a07fc43694e311ad4d2601181cb18823484986c87d03fd4a8e46d8c26a3431fc43fe80ed2e8931060e5802319fa008c9a4868f03961dcc34c86970cf21dd48cd91a125462acc52c9741188201041458af9155256145418a4129ee229c45183c728454a8e559868f15f21a6434b86792db24a8caba95c1268e19643fe82e10b2e4e6c44a52a3a5464c3431385d30b9617ec06380c308594c36451930d00821ec42b595caadb31a3cb6c95c1282a1ff438a51a180464d2434788e315665d040e5802323361dd43b9934910fa238c34796dd2aa639e4b53837b0c4e228480491a0adbb008c0e5919b0eea)) (q (ReplayFast.packedGroup 6 0x54cc02d8d29060200b462e501180ae008c30e9011293a53bc5f049218046015c30e84e9099e187c0328e99052a24843bb919b0e7a072c011958d01ae5cac0e187150f622abca869684a78f2b1c0ad89f69243035cac688d907620bbc52c8a27198229ba02bc4cf00463a6414a919b168a1fe417580230396133c0328e99052a497ca59865b0cc2197cac683690f02466c01188d92a66166c02b8b6b0c4a136e69f850c80af008c46c800b00ae14342518625124236340a193c702f6136c06754b38cc24044a4e804124162f8292fcb450ff2466caef45b78cb62f2a2d9cd3d11390a560e5877d00ca133c011873d0b6e16cc46f88b311be101c1018b4528f6099c40385fd14b20a543d888b099032ac463cccb115550a5669e8aaf15621e543cb886510c614542a08245052a0b222d9c1cb00ca497c2d981cb00ca16dc9ca877d04061dec267865b168a099ca3d844d18f206fc640832d275e006cb6e8853253a0aa411a4c79a96629622d9c1cb00ca16dc9ca84cf0b66550430f45b3863616dc40381cb0efa080c03284cf0e7a189c32d8b4504ce51ec1778d3d18f22abc55885b3145a28bc512924719621ecc0c1952d2f02252a2d9cd3d113a29bc1a3838d0b660c2aabdca7b196229d22dbc1cb00ca16dc92fd25f0c39556e53c833b149554365568809156116de2db81cb00ca008c17a88d916d6189492fc4e9155e3e8e5588aab1f462ab2640c3031a7a2abc558965d113a2a545208aab155a0c7c65881dd213116de0e580650ef6133c011873d19025764459861f11be035cba5955b0b6e296451389ad871a29ba2dbcaf7135a295c50f950d24be16dc185555ba022550602d80f72a7f356445b4c81899e008c64088ad11a152cea3d8af7144e52cc5375533807a54ca640c4cf00462e3464054b3871a34f4185889d0b6716cc54a549d87ee236292fca5f14c2299452e8a5714c6287c52987b30bb62d1c7a08068a0230fe446c4c81899e2d148088c8114b1482e01e800b0a0603dc31250118e7a072c032877d0406189c267865b063631e4011949d16893e8e40491dc9f1b15d420a8f8d145531e652f8a6114ca297452b8a63143e20242ed87b319623f2c6d581a528b22d1c22b8c7880cb133c0e580650efa008cac687e323361c54a5789c516665a2a032c4cf00ca466c972973a80cb133c01180651d3319549054065899e008c97b80648d7b3e8c7ea40658d7a133c032861d1ae31e7c45b49adacba0dfa032c0230d7a212442381cb099e1cf4313865b168a099c3f589ad05de0194b2e93bd0a122ccc312896184825b62032c80714be29845328a5d14ae3a640208a390bb6048ca2c81dd03be1c8403285730a9e1aba146c41108260a340928960935b133c5a287eb04ce196c31380230d7a072c39e8d7115ee26b4640d65d24bd26b64038a5f14c2299452e8a571d32287c5298a39135a176c7968b471e8236045968c809ae3133c5a287eb14b235c43f2901114ea1b8c53b5011871a2f842848b33202218926b8c4cf0cb61cf40118b450fd603543308849108e201c0e5877b04060be417d808f296601045a287eb01aa129439e8be10a1227643128487098e132c0a081390e4203346b88acea96728bc0078721090e276235ec4cf00461af497bc8df1e393dce290978a8fcb28b43718a2e8d7b133c35e82ef1ee51af626787e50e7a4bdc52c965d2966187c06b88b70f622c9407f8a27198229d453b86bd14d954b65168a2f035e2e12a59cb450fd6497aa4ec8d90762497a97bc023099e234446c92f716464be297bc3b1168a22b492f8a58a5d329bc1a38a26a4bf29bc5138c67071a15d40ce837d05724ba27b9cf730c3e485445b8b2523cf03ac9dd4f739e3a008c5a288ad01aa3d1c7b9803d23ce2764a1c4f73837e55ec46c486194f60e3451947e58cb6187c9a492150c3a039c2808b252c2d133e0e580230e7a1f9435288611ee61e0425284cf15ce2b745338a1915c652cc40486eb26d229f41a882c71f3a2194670944f0a3e1ee42a1857d1342268c48f8b3b076e433a267c02303963dcc92f87e510c2133ca9f92f6a7bf2e4c53b52f7a7be0bbca4e44cfa4be133c3f281cb1ee621848cd80230e7a4bdca96953f8e7a201c9b4970aaa5b4e54acc96210c4e1ec430f80d72a065884ac3841b2cde0dfaa81c71505f234a401581c6a4bf008c3f2958924bd5276558969f0c4e187427496ab0f6a486c71c8a76a4bf008c0e587e510c23dcc9ef88d907622ac4b4f86270c3a187c27480d72c92497c37587b525454f7e39e92f799e229845328a0314c64da440487b5245732f45294f739566133c8cd81cb10c23dcc9ca877714b24f7c520922b03860bcc17a87152922128497b54918aca15849bc53df899e008c8cd87e514b20bbc9b48a272c421ec438a819d27154e5601e803b10a54da64728c1a9ee73dcc55952cfa7be2292915ca27066a54fa7b9c02311a223647b98143099e466c43081cb259d3dce26787770fca008c472922b23360ec443081cb094229647b981c305e60bd438a92f7801e112c27e8801005634a4967c61f0c4e573a915c0230fca239401e803f07f60ec41778a591ee7289cac388a71ee62fba6d4c651288d349647291c490c32acc0118da910921f9426788611a4a466c0208b050fce3cdc13f81c516662f8473996fa9b53) (ReplayFast.packedGroup 6 0x1ce2a19d4332faa2d4c30f861d01da54a459f58198c3e03b49bf581788fa545cbbf58158aba1372c09c6eb0f2d60463a58cbcad9f28bcb678ad8b01f0bf4768580d8b1a1a3444b82e1083e569c36e580b84820ada828d05115a160260068ed0894f297c5308a6914ca129c533580784ae412c3d65805803e08fa59fd801167e1c3ac01c12b0825600638982870e1d5ffe5a197b1807600f4bd857fd87c22352bfdce052c5d5fe6036830eafef00b40158804afeb0acc3d74f8d9f1a2a72199c33319955fce0f6823cafe329745398a451386283abf7c899111e0aa417257ed954627ec51a8ad506922862bf5c7bb14615fa616c823cafcf0734bd157e580da02dabf1c4e509c614c42cd57e1929606c2befcc8917095f765618ac9150e318c56342438f662dcc5c2824321322272ba6d74d15b6284c3b18a8aafb729cc5648acb158e4ffc51552c98c4a4b2430f4f7b8bba3deabaeca7b2eba29d2b37d66f14650cbe1978320afb3291c52587b314995f5e2ae8624a58b287451d89e3258a332abeac661168a2ec4be9c1c10e215f46154823caf9f14e424256c98a0e188a9e3ca79278e5b2295ad2b515395f363f78be8900300b40158800af9700ac0e28b7ca2331d2488c57c98f62322abe3c57b22c221a2be2c90b18be005c0d38212af871a64be0c3f511a93cae3e58f2aaf7f18fcbdec1570d615d9ebb38b3aaf770afc43257b9af660102bdbd7b32f6b0104bd7c2ff2f5d5ece17e803b0d322d04bd8c5091b995ebe424825b263614243d757ad877e0cbc7ae4e3f954a2b345758e3f18b14ad695a8aa4af53372ca6757a78fc652bcbb2919b0e295e965a2861eaf4708fc11d82a504015e8630a8b45115a591a050c2fb014151ae90d946b1145503e47682db0fb620d444844f1a3ba31f4278516986be503a43ac87522d141e653a907913e55e7e44b8d4d9a9a2242954c3e925515d6e404975aaf3b2d1c0345799801634fabcbc5350b355e3e16e81c125415e362f9816b0db55e2e1db8cc0a51f01bc94750cb9d065e248658b3aaf131f240d68b84af0b227cbc24915904624528e8d03523a158de00d963680cb0194a5955f18cb657c2059c5eb016534663b28d18af0f1a9403153b78b424edaaa0c85b2a811bfe3e486fe9ef70d147bd57858b5a561262ed6bb18b9570eae185caac6f17c4b1b4c9f9666327a8e9c1c323a5067e45d819eae97196cba54fcb8e7e3f2aaf8d5f12ec14b663af8c928d931b2496c4e1f8056387abc1c74124a91806181860083b71bbc0ed4eed8d923bb266ec69719b901960328c26ad631724b585433801a50caa27c6eb289d512e3a9944aaeff00349974e8b91ca3a2a80ac65d202939be0158e6e9a4b1a54692492d85ba24b2aa0c7192a815546aa892149693052c5a453438a764d0a7f5c34b1fd539061b98e408673101c19c41ff91c607fabb0c65b0b95145628a976095ff0c0c57f57798ac61272990c03f2641436e28a90daa3af17248eb5665827259928c9c44723254a861b392a0aeef319c0ce83471e8a1d1c1c6830b00de019cbb8848d15565dd4557889d19c226e42d185b1225a23f44c88b0f088215cc357448d8e8e4d4403481a50f8e3d9462f8813091a23eabbac7e30e215dce0a986b083b720540ed8722aee320548958722aedf204c587481f903e077c5dc51418fb64502bb6c04724fd5b763f1870f2dba1c42bb5c38d25095d963f194af0e215d8e45b975f8a5e1ffabaeca7314f229acbadc7b325315d5e44c8de50b2d3dd67ba8a26aea7117452a574dae9a1d443a48a16ae9b2a3c3a58a06ae7b0bcc0e1823f04760b5c100572b8e2611b49de4339ad560ce44f056fb837a2deab6ed5452db3549c0c987acad9754cc46c56ad832a1c42b24c61f0c4a14b428696491a7d5aae197833313cd4ad695a8a9a811b014c08b808cad1b3f9c5304f7594b22aa45378f7513d95a2e5078f7513bd5a165558a272cf7282c3ab8aaeacdf28b43d98a30acbb28b44ff8d6114415926005870b0c4957d699d80550119578e7f38a1eaa930eccaa455df88ba2a3aaecd65b15d1573e1588200ab6b2b9c4088aeaab132b4c4088ad6a3e300f48f8557d8a7620126f4cde915ad5506446880915c954b62aa85290b31548622e8a92aa0706440075331867a2d4292fd5f514ad490e9218ab49f1b2a7c40d8aa49b530a0c2174cf19b52235a5e9d3952e61248630e93310c49133e0e08288852b01bc5e94065968a22b41754057899e008c0e580651d320a54ac6873d00ae201c4908f8d0c3a13a492f88b70f620bbc67896ab0f2a1bacb568ab0a4bf072c0328057272a008c7c6861d09d2133c74c82950c3e24848cd88072b1a1cf4b8595030f62282c5588cbd14ee38e453c522b94ca48ac5014f8d9242019402b88070e7a5c2c1778023099e072c0328e99052a466c02b93952b1a24843308b450ff2201c73c87151a52067431284e914b2282c7c6925f144e0c2463383752d9629da92fca3118ce29e27c6d1a3144d31761638f8c9243008c26781cb00ca3a6414a8057100e1cf43bb89210c3a13a462e50118766290262ec8b70f625a12490c023099e3a6492f82948e1715842864057899e008c0328e99052a015c49090110e163172a59d5c126fd1c2e30f958d11b24c4469488b70e165484b334c5d8c3e1874ac688d92622)))) (q (q (q (ReplayFast.packedGroup 6 0x44dc1fa88d110fa035458a83e11a3a0e1c313876705ee1dbc31280f5001e0bcc5138aab2d8e2aca58acb1500810e1e30e861f16a603b41c394ef0082157427c93f10062540c9da4cb3935e15c434b86991ca632cc9a38615168220dc5a48b4b175a094416a887d056e0354397844a99671a6434b8e53168215c44d7883716922d2c5d6888b10fa03545b3861b08921cec155838a96cf112c311872f07120ada2b8c9af0ae261645b382fd0ed60bfc65993470cb6194469c884b001e0bc4239804107ea03cc877d60b07163516140871499670bfcc2c861f2e0a505a5b3c571135e2d9c06a902319661fea5b3c9af0f0615c4c2c8b670ca22e9430e8b5301e653bc0078e5303d6212c8774b67935e1e0c2b8985916ce351432d8d391096505c9644d458ae25bf25b3c57130b2002c58a80412f860fd4079861f2e8a196c17888f705ba62522b8c6970d3201042b882f105fe26bc3b5868f0d321a5c729884d07e64e04007988d08e6174c2e585fb018e0214061937f11ee0b4c0e38b670e290b4e169842896cf1ec46a2861b16ce0e2a6a2c2f10e7a16b42fe844b0c461cbc1c482b705720b4c018851115062ac4435857b158e2b2c51588a521c6312c1d58fc88ae31a5c4d787830ae2547cb148b4a8ae31a6434b80410d321a5c729868f07e662342b8800f01ea59c42ced1ff0b9515c634783f327026234aba89af0f0607bc426828b04062be42ce873d0bfa10d4b1484870892188c0768d4523865d8486088b705ee17ec02e83890f62029c15b82b905a21ffc2888af72c8a15c45698a8925b22b0ab22ca7b14e6324c53545718b5a5914804917307425b941b986e51c5a214448b891b0052243c4c48963133e00542308249096a2ac42b890db0f3559165158a331926288a6a2c7fb11ee14f416b9645006126be4d7956d1a8a6164ae9902330aa37326a2c9af0d2e1a64a8b981e935f26bcc2c8d45106e23641fa804130aa2d0ab63cc552d8d35164d782f71a8a6164328989b1749627617e870f30024d0cb9b8b409a8b26bcc2c8d450cb6187cc4dc61d01e660740204d4585e226bc6a28d3910966164c4d94170c3d626e1f089af1a72212c6799859268e0104079838b2592189413e84492efe625669185fb2821348e0b48d229a8b34e4425985911ee5f0c02049af8cf21a5c34c868f05fa526c4d788371a8a010447188db119a623417b8408b123165c4494409aaea2be42e9805d0e6a612c8e581cf03ee1ec4449856b15ee6264c488a790f7629f20fbc40914ea29e451081f71409102657b98993122625cc4a92e123ea288c50e8a3113fe12b418f8c8708120842c4ccad529d65492c4bc7590eb6281ac48d891312b28d4c49d2b9061962468fa8a2b0d6a2874518831f0816321ac46d3473117185c5b1549b8d1e1a6434b98010e26607ca0a81c716962ddc9e5c1ef285526be34c8697279626bc020884d25a54f2e9e583e10d1e1a6434b85d30b9617ec06380c30082612c21453cb87c24d1c30b949aa183196c2e949af8d1e2be49e5865b2aea196c34b86990d1e17f44d78d45119e43024d7c89f0cf22324020828b0e6a22dc0f787b1184252244d78a7514f228143ab8a20935f5c1cc4686e5135e622ac46cac7151a3ae450a570795122b0c75c8a10935f16b4c469891140228544ff9707201231ec1d085210c9e26bc1cf8906b1230b1c64990a11445622ec4798910dca622c50581a9196162465638cdf1519623e5448cdf1585622ec45988d94564284507588b94161abc3588d610a8e62262bc8c76a7971a5c34c868f11ee4f2c6a258879bee282ac37d86f14f9621624b84dcb0c71a5c34c9862b1070154180588183de1cdac3fc8d902864b2431284490e6561ee42596ca9cb72b9c72d8a7ab05f0fd4079982eacbb61ec8f7550787ee4e02920c2652a0d32ae65592c09fff3084b29886310ca597492087571ffe283a655d4ef1956003a9d5d3ab10961cb49fe80409faf3f5cbf1587d8d2e211c65b587b82f6046cc3cc11d0b9d61de17a82f32a6612844ed800eafa3010494e97d0b0eb094c16882b6b0e701ec2e85871ac1e173ac37ca67149e0ecc8a24e5b93f229345648e5b14c961b64ec8401001d61ae81187aeace359c42e958698d2e2f62c33d1870115619642291c8b0c71274c0f5861b03a1124c0f585f8a124b02905c8450f5d0466312861d0232482a729c00d008212744268e52b0bb281c0d58a22b0b7213400784970e6561661f99316b0af03b46c6817b01996156425849b0e65614e284844b178614dc24258518c360e2ac27ca7d077e293ac26c5630ace1ccac25c2a9054a1cd2c24caa515d22b9456b8c631525611e15582af0e696116c228a32ad0b5a14558584595422b4c4fc8349142d6096c128aa0b0871174541584188ba60fe0d58a06b07b095c3f087a8b05b4804c16583b951e202c5464f4d9e9a2b5ac1cc00f0a1237fa679c0f519e62d4ac1bc731112532ae2b0855d195556be24d844a99e756bc6795835b03e2f545bc8734b067202c8ee58318dca1e52c17c0a302fe053258ac49b162960b67a98a8cb05700fc01e94ef0c3960a639c873305662152c13c4972efd60964058a9e9efb3df4566571d968a1984592971cb0475decc10c7eb116d4a665228a3d2532291ac0fc739253a1ccac0ec5610aba1ccac0dc7350aca) (ReplayFast.packedGroup 6 0x55444208b23288e1274583c7090e6526be19388410d2e1a646fd949b1c32127480287090b9b01542e94409864e21041c384091b062344aa895d30b9a337424e918b0e662f54158876f10fa050c1fc87a92e8a09540fd45cd9b06511c26dc84111a2360c9a3865b2ad2454c6f04409864e21041c386970d322d2c6fd840929e6472c26d85cd30c5136e42084db0a1212748c58bd5055645ac43e87a889b7482c71482ad22d5102634b86991ca60c9c4208dfb16960e1c204849d135e002c28498390c4600b471b4409ae2e607a193c3870812136c583832716121944b0f91370c390c9e41b88d111b252ac39a88e3064e570a584ccab160e136c204838722a644dc30e86250cba4d1c02d8d29300200f4239951717c22c2493a8738a26f607469d870f10022cfa655cb0709b610241c3865b0c3a44dc610d81d1a752c1e2048387160e1944b0f861d09d2408ca2388d511b2238447296fc960f2c1c32d83870cb24d1c31384091956201c425884d106e0104a6f948507d652246109894a9131fec40382dd2e8e1c2c0068265297e5222ba3c8070c4a16aca44964986c210a2a44d4892b324902a44d4df2b325d1aa42c8f711aa050c31284e92dcd4ff63af8a8899572c1c32d93470c4e136c204838711a223649fe88e3295652148da94892b860fdc6558040ab872364c3d9834a913002c17788d907f661ec158849d0e6d521620484db29560e1ca429488a95700f4c3f548591b252141fb81f10082157439b5489881223641c3862500b62daaa42d6c707f54ff646c88d122a623dc1f58421008260743fd92c100120bd41328289033a5664a424b0789b610241c3861d09d2408caba8b07288e23644038837269230841c3840909b618748119575160e454c3fd861f2756212c2d5944711aa23dc02080e701e24ff4584cb09001d4ff6006844909fa099439c8fff00614906573875315a93ffe16e8429042e0a22583c61d2046187c68e83ff11be43042db976300a600f4c3f802f0a1a201c006844906022c1c6448ffea45739e41854fff9ffe522226dc409070e1cf426d87670ed61c2491586270cba196c328924110964ff4177959aa7fb19449a393fd0f621c54a0a81bb2c92016c18053fd900e194432d9748a483454c46c94ab21e649d40208d292fae1cea915c4db0e121dac3b3873d08120e1c2d685fd0c3a187c02d94471796174c2e588d901ce201c3969241001e13f4018826727fa1a94b0f8d250bde022c0e287150f6248acae196a5114a486c6a7811314f629ac7b58fc8ab872b9c50c8cbd14f94ff62fd8cb3018e4ff2920c00d032a1c2c29787148e131c2406a51378c3e2f2c445c0e726fd136e204838709b620dc9b791370ede234447088e3111621f406a989b0c4e4d1cae190f300820fec65582ef00124902879c03d02860fe49648625001a1124879589b87624dbc30f957501ae289c8da956f27e222845f78a5f190e298ac4ac8a32e8d136e26d97798cb6189cb8fd4df0921454e4269317196f23441f488f689b710241c3861d0c3e13a481184db2c3e32dc8a988e527565bf640396e7a9be5b9470d8d4f16da4082b72cae715c6477456a561f91ba0ffa26dc4090c3a408c274873d070e136c9a488072757511c46c5349a9be594c3ca86e515a62a2464a8ac2a2a761a4bbe88d489b7102430e90232aea187c1c3976121824d24a2385fb00a6031cbb1803d11b200bc9d584da996f00ec9a44409996e10243b3949a881332dc9b786990d2e0e1c02084090c4e570a204ccb70d321a5c41b9153008253cc347936f2d8e19e41c385cd093a1cdc15281f9081211fc8cc853111251736010800b30c21ccc39a960f0c4611140fc85cd01ee5174aba83690bf604540655153996e4dbc34b8699070e454c31380412b8721fca79c8e3238146d66bd94f315a9454e34b8699008246d48a9919901a9454e34b86991ca646d4007868f070e454cae151b5996e4dbc34c8387001646d4a13c0d528863f9407b51b58d1e32dc005876f106e1a5c34c8e53070e55d48da91c12a0e234c71082b10e761124b0786230b9a03dc2fd81152cd546d63b7936f106e1a64471888b119a39e4b0f8f230e76073c15591b51af60deca1388a1063e5b9c6438f8eac3f002c224872f0c460adc07b802b04c532de3478679196e526cb0f96298c4e196cb1456c7909a4722a4dc6970d32394ca4d847330c559c65228d4b14e5587e65b86990d2e0e1cc31981f30c211141055553ac3e297265bc6790d1e32dc313865b070e1a5c34c8e532aa6003c17a9645ab324ed2aa9d62908e658a49da88a32b321ec4aa95629a9be228c9dacae71596337c5484cb78d2e1a6465b8040a3ff14bc45b5153a3fe174a65bc84d0d2e1a64729868f070e454c9da849d196e40129dac4731966174c79184492c1d454e1c39153109a1a3c34b86991ca61e0ca6f87fb2c52035424e84492aea002c31180d701ee00ac08a8263276a0ec41f48a272adf4fc4a8fcb1b216e294a9f8ca67198229f29dac8d32e3e23da8a9c84d0d2e1a64729868f070e26bcb148f230f0632cc0078cb780aa016cb384cb3801611ccaba8300935f5de422284492c1e43021c3c38710825ebc5a58cb729c2360a2b8d6c722a50e1e2b88837196626bc89b83f530b20bdc3b78041070e1574ab743878ae220dc6599859135e)) (q (ReplayFast.packedGroup 6 0x5b44951537794ee4e4c56d501da92a07dc20c86510c3a2e949bb88e127ea163469d8cf1107e16ac36d85ef20394dde0fb84192c3e5254328861d09d21a9411585ad0bfa528c2f7937714b22acc5708a3114f24eb481990b72d4a1f2cb44537794b22acc9bb86eb2d4a4a8c98987c10f8629bc1a39688a947194483a96b10b955256557822b03ee1064b0f94951566194430e84e91b872ab4a4d8dc3114238e4558549b9b4a2ac2a4acba501e6194430e88e127ea164c2c6850d29de0fcca5153f591c22e9432894950dba17bcba7537794ee2b6c9ff8a2e9ba70b746e94b0998aa4ddc53a4419a7ea106432c94eb0cb62c2411581f700ae4d1c313949b1566228c3d894df2b37071438854eba7ea08ac0fb8b0900ae106432d94eb2b52566aadcc2df037e08faad4d3470c4e5f2c6bd559b8832196c5594cb98ad632e2a75c6272d494fd620c865b161208ac0fb80570cb24d1c31393f52596526e47182e115663144bab53f58832196c58493678c4e566a584c1f708322c249a4865b2e594d261f08f2191c62352584c2f108323c8432d93470c4e07dc1158b0903964d9c8d0847326922d0260fd349001d2c2620c865b045616b458483b107e60fd41f88c1e9613106432d88f716113c8620c865b268e189c0fb822b1e42072c9fa97012342505438b53f58456072cc009366a6ef229c4518c4f2fd653aa790c4190cb608ac2d688f716120ec41f983f507e20bc460f4de18f62124260fca6f15ee4ddc52097db1566289cb6783a327ea0cbc02081df061637cc0848153008a14fc7904b0983ee235220cc22b1bc2072ca4d81f70c3e1874adc8b0911c6306ca2e95a92d6234ecb018c1f0b9e1064171841f0bf6008406555a983ee187caba956b02862f2aab5c8e30c3e235c41e85ab0ba6172c79780c708594fc69f88a34a91329f45278a3514ce0ecc9f851f9a9da46d41bd88a123f14d260dd8710a34b1d043a68a889bc3526c0fb861f0c3a2c244d795a9234a5ac48119605261a173ca2e85fb1bc2514c1b180212cca032a8d2c22b03ee187430f949b161226bcad4805709d255d48d28bcb01ce2cfa8d2ca5915e6537c9a491a5216e2aca9bbd37714812c26a4d81f70c3a08acadc805716125224b028d3b088e00f4ab588d89c331d1c70c4b09a0462c22adcc1f72936187c30e95a996a603cca77931aa93707dc30e803f1a7600ec5e581f72936187401f8d3b2aea187c67983e90ba6172c79780c701860b4cb9b931aa937526c0fb861d007e34ec01d8bcb2b3320fc1f988d8a937526c47b81f70c3a00fc69d803b1796551e1f988d4a93700fc0fb861d1a7600ec30f822b21825d845e5811700a60bc404580c7018a4dfc1f9803b007e1dec46c97d12d0909460a9916083ef094411581cb0d1e1a5c34c846f04a208ac0e5868f0d2e07dc32c8597268e1974313936f169620fc16a84d911261ff443f519b810e0c6226cc3f3311907de128822b03961a3c34c869703ee11be237804083ef094411581cb03ee4dbc347919b2912510c239847b0d321a5c020868f0d2e165ca4d87b10ffa03ac00782f309b1526e41f889305aa00c407596ad001d52262e985cb2c1e17ec0428b3ea33707dc128936f0d1e08aca44844d15662aac55787bb2696466c5455489aaea56a455951f995ee626418597ea88df20fc47182db2f3d07de12886990d2e5af40fb8f19288647e42378473263511be17880ed089a094411581cb26de1a3c34c86972b722acc237859700622d2c16a88930f6252149a58a75163628b2a42d54715b111be237931aa3371d6471941f784a208ac0e5868f03ee174c2e585fb010a1ff438741f78d1e55d4128822b03964dbc34c86970cf2174c2e5805d0bf6021406380c515660bdc0fb8a3b1496291c6398a1c83ef466c018919b0b2e2be4adc81f723970b7c11f82871125466e57c802f05fa5f9c0fbcaab155e1eecaa381f70813076450542518d1e08ac34b84a10cf2102412886270cb6185475a919b276a4ef4acc519b85fa08ac34b84a10812094430a8eb51681378652c8ab123965212689c809155d32ce53b8ff115b9094620482511966510c239822b2336378402d8d12a90b5adc55951cbacc22aca8b4ca2f07322b72689ce37001e2004b564cb384a210242e9960f0d2e32cc006850d0a5e344a659c4090ba61a3c2e585fb00f60214a0682512c1e08ac0078b4b167e32cc3c083f722d13786347840904a257c42fd8de1288611cc8e582f3116e003c0758bb0a3971a3c20482512b1a57c42fd8de108e6309c46488cd0d321a5c8e5800f00820be40cc819b14de0adc15c8a5914820ecc2ba8a26a3971a3c20482512be217ec6f0944301d64dfa70cc75f151537866f085d284a310241288f1908e65b7a128cb4b05fa1a3c115869709420fcc2e985cb0bf601ec128800e9bc302149bf44098d1e19e4b14948b08112d2602d953f1c6d1026204868f2aea2d24a6f8cab94b257ac5594b4988121a3c4d78b09aaea2c1e52c8a27276629ba4d7c8df07fd102634786792c522d24a4586990d2e0104347822b0d2e12845a182518896186c27e838b04a2508c018438795aa28d48508a18864f03c4964422b864e08ac328868f174a2c8c90a8d83028612745ea918a84570c9c4208409135e0e1c32e8f4f09b608aca8b8b06870f0c9c1c389af1b06) (ReplayFast.packedGroup 6 0x11bc13a88d893b7485430e861f0a02039c6e5961684eb07dc08c88310456072c13a8cdd13ba00f42378403076255441f5813d02860fe40a3861f2e8a276c31387e11e8e008400783691b3201ec0654cdd8fb6450476787110f52224c0c982d9138927760fb811919ba046413a822b039601040fb883108de277446c4c07a42a574c5e549ddaaa20a9cae994470cba19646e5989093b71894ba28dd50fc20b7c449427583ee11bc418983d04e926ce0e28f368b3b07dc2b7d7af078b61f4bdc4119845615bc0fb81192e9a2bcc95191d2823315bc2378ed50456015c2ce81191f8e0104177812313662a0c57c89db078a1134a0a8712878b29045588a59155215ec82084b10916247c40a83c510c653dc3d88fa693b72ac452c8aa90af6410455587c510c63f2c409891e92f7253c97a468b8af6564488c86e328b23cb4390828f18be122c48f456f9e9e101c76a856f045611bc02b859d11762be408c90210082048c4ed8ab30d162a3c5438a2314aa41041cc90b718b625ec3d887c50c4e2a2430f871101ae06745f7961b23060a5c1eb468b8246201c02b85fd0d1629624dac7c515551a2e9518aa9156240f42bd903510c641043e287cb136a2cec4a28aab0af6218c3d88c070e22122c0ce8a270d162e2c35a834d02b9276e11581f708de3b542b781192042201c250805715162b1456d8add203a1d7c2bd88630f8a2b3c17c89db13b9408676a81191e9e11bc2ce95590081127e85b8c5b0f62189c3d392150c3e1404b0b411988de07dc1158b230a0e046432c849ea03b2b6c5178a6115ba45a45249183114a06743d887c50e222b3a7a7c46f1daa15bc47b8f4f26063f1e76a856f15653d3e2ce81f72b063b542b788f70b3a11bc98688d707f6050c30f8627259515be23781f70cb6187c2b780e71dc13b562ce81f71daa211cbdc4ed583ee11bc13a8d390cb660826fcc8a315b932ce9678a588b6f247c820459d8b3a11bc0fb884907d223622cec46f03ee5ebc424803b279215be32d85b7242a3e2cae9446f8ade1a3c11586990d2e16740e5846e921b237c74e459d8d321a5c0208a830cf21a3c57c856f13660a2c0fb97af135e2acc424859d0456296448695750c4e4d1c30a88a304a61ec43d5490da5462acc3c2844d1c0e2aa45588ed5207a15ec81a90410d6a12c425b8b3b12b6053c2458011121a2c3c7e38129024a27b400a8383010e0d8c101824b019653dc0c089bc97771134aba459d93664a8c34c8697008207dc424856f0d1e10644d786990d2e17f4559859d151e2a1c5118a55208240f41cc8c5b216e24ec31387b1227a587400780430f520904b36459d8cf21a3c57c856f136607dc20c89af05162acc4248a59177616743138f4f2ff52eee5598a59089a2aa45588a271daa40f42bd90350d6a12c459d848b161e04a40928bee8b3b1a3c11581f70ade10644d78ab314b2212434b84a10d32276451390b70f6258742ce49b384562ab22b7ca6f03ee1a644d9936f0ade2acc5dd841919661ec495d94389967486c52c4bbb845607dc34789b326de1a5c41881cb19662eec2268419094244f44ed87b119e24d2c8108ad499e329dc56e921b14c115be5dd844d03ee1a5c34789b304564dbc57c86990cf210645568ab300822a0c537874d06f60a2c5548ed514b2289c81e8c67068e09e47a28b3b161e15bc24584b0977707dc34b868f136620c411581cb19664dbc34c95752f6a2eea659c65d268e196430a8dcb0b2e30163d5827d11252eee25089d915660dec3d892bb0b3b003c2ce85d293671a3c34c86970cf207dc4d988f7180a37e45dd8627276a44ec66f969297771a3c5dd95751366301434b86990d1e23dc02081f7045621249568e0711a661dc156902323321eaa602c6990d2e5ed40fb4bbb8d1e26cc47b86990d2e19e40fb84191bf22eec6788627276a44ec66f962e977726cc3478af9045607dc34b869911ee10646598df9089a2eec6024cf18d1e33c42fd85ca9bf32a3c5488a6b14aa01047f892ad147933c60fb822b0d2e12844ec86991366106410585012c9a174ca2f807b010a0dec01887b12c0132ce56d8a61008232cc9568a489367196c459865b0d1e2be411586990d2e19e40fb88c9136655d42268cf115e6408c5568df9151e2a249138d349bf32aa4537804115622aac66f828b0af61b8c69a97df1ee612c435a8279091631da678c7092ec926ce0fb84190cb61a3c34c86970cf208ac4d98cf10bf63e2c6fc4cf183ee08ac33c86970d321a3c464841913661404284865b19e23e2c8114cf1a18201ec0428b252c2126ce32d8af930e217ec54185ad0cb6583c860844d014e2ab444f85fd0e9a2aa4537804115622964513828b0af6337c1a384b1096e36b47a2848b1212248c4d9890f0c9e00542928eb8980b1d3457b8a41155229bc5588a59144e442c2bd8f4507660e3425891a92cc60c2a20cd7af169507de20c901d11ca07dc3288ba5045642ec0e581ff180a33c441e85ab0fae010443d937787d610ba678c8e50ca2187467888d7301a34ea83dc5ef20f530164728c04a17710640fb901d11ca194430e822b17a642ec5e5960511a14a8e3a3874d151d40760fb84190ca21874274961f0456525402b901d254623849fa85930b1a34ecae08cf10062201cbe58ab315562db455752a3955e2acc52c93770dd6))) (q (q (ReplayFast.packedGroup 6 0x4b22385c00d0a1a1c2c2ae94ba9a73537c45196e499b74e540a188d896ff0d9c6f844cb9cf6407a21bc1bd0e290dc6556934b15550b4e17882f702320dc423c82d30ba201740c0843716fe336c3d8841b26260cd4ade42d383020dc4265811908f210dc32d93470cba17c417f82d3023211e458bc2fd162d336e08c818106e211e421b8cef16fd0b4e69c939510a64a9c0bc88d5300223dc3bb836d05a52dfe265865b268e046423c8ae315ce2b74375880916fe286494b96e896ff1ddcc0044cb823211e43b4989c886f187c5a980ed232d0dc62658af306e2196ca6f8627023212942d688a329be2b8c5738acb15aa2b74404886318f615cc2bc9735086e118497e898489970dc432d94df0c4e228c0c083710cb634e4425880730b2537c571804107ea03cc312838b09d209043cc4371830204645a9861f01da522c8cb41818232060423c83710c4e4d1c32d84cb038a378438a44cb89960dc430bc65b26cd132e1b88617268e04640c0847909960f841c5827f1a89132e1b88119030211e426582ff282218549a3811908f22d0cc0084c71d69132e17b83710302046423c85f10ba2185434c8b43264a3ad43bb84cb19b659721b8c119030211e42e9837116fe35bcb0784e90efa2abc6e18ab29adf0bc41b84b7f823211e4a5943718302046423c85d30d2e0dc402a8b7e98d32b9c519839914c92e763da8ab296ff11e42e98fb30be23cbc311919708de00ac400850d17c61c540068777038d1df63b4913686e3060408c84790d321a5cac68c27119a23245bf877d173a35bc7008b4b06e21d1c40486eb18d138065188a63276629e26b7ca3314f64ecc5324b9d945e29dc9d98a6086e311e42e98fb30be23cbc311805526fe11bc713802b0a1a0034180826306560adc1b8822f044a1c4a3bec7690e264c2c0c8877c96ff2abc0c081191f6617c423c85d31e5e188c2748699184e232417e877d119a173412088b70f622d26a868798935f2bdc3bb8237033a24761868a268efb1da4985937303de3b420a8c1511ccd060634c8697030201022a4cf6f16fe436a0c0c119030223241ff85490efa11342358f192112188c467c62717391df60c088c907fe537c2a285490232060446483ff109a1a64ae0842502f20aa446788070ba60bc4b0784e925623754b73877d06c210c22a4c181109a0abc08c88c9119e201c48e83ff094a16b42fe85490c2e0e2a48ec181109a046446483ff100e12942d685fd123a0bfc2a4491d8302213408c88c907fe201c25285ad0bfa2474235800f05fa152248ec181109a046446483ff100e12942d685fd123a15265798d3d2e3e53942908bf30e4210dc2308985132e26bc2a490da935f537c3ca95132dc924760c082af0232233c2e6c5cb0ba617c4797838a8b3b1f5c9dd4181aef21a6434b80410b9a0604a458400830304642e6818108d64eea0c0c91d0ff604642e6912703021a642e585d32b82583c0bc92b1135e37543be93bb09fa00c418a831305a25604214859c935f046466e8e0105e60c5415282ab001e616c14484fd278524760c0891d1692510a48ec1190b9a35bc0c089af2be217f42e9960f05de24726b7c73d15e60bccc2d491da24e4ebc274805d1c1219e45558aaf14b21b946b7891d1f4537562248e42923b1b942528cdd116e1ec438085ad1c020bcc00781cf113a10d4b388d9308c224744c24d938a42146c3574d6f913a013455489ed229629ba66ec7712391316e57186e515a9307e3578aca980f42845054bf3980e2b723ebc497089517363eb948b0b992bd61bd945e8faf060408c87d7089a11acb589443001e173c71b84bb1ab252ec45b89dd9a7a2bcca7247d78d2e0464237859b0302172c2e991970be2583c6ac8e270a1a112445b800d0fae1df418083f7216a16723bec77d003a13823ebcf23060111be0168475232d060634c869700820bc43eb846f05fe046417e800f08d634f40c094df07e612942e9919700ba046c0768623071613a412082a308520cb43cd8ad9158e2b44571934b1462402418682771b251f5e0c083f30b3b23dc469446f87e604645a1846b07af125c39d844b055661420c0c8b70ff635641788180845729144f18bf3147507de40489b910ca09c497a418187e61a5c08c818103ee1434b6f41f788ea14bcba586228303002c23596c12e962d8a08cc46f03ee04640c0883121f106060fb846f0232194490a8ba5045606041eb82f100ae1f5c32881f708de1874280921516462e944ee88490b3927760fb86512ab91676b2091e720950f5e0c081f708de04643289215174a08ac2ce805707ae1f5e58280f10fce307a1ebc1f702321944591964d023211bc328861d0b3a2e940c0961f03ee2c8c280921515661664b2087b120963a2c1bd418183ee0464328846f242a2e944ee80f1001e0bcc237811903ee1944591861d0a0216645d289dd2c3e4854078800f03025ecc01d87d711ca2c14133812301ae1a943c285ad117617f45598a5907ae380cb1043d7ab0e316c85b961b17de49fc292829712ba5a244be8af5068e0f5a603cadb145e29846b78ace93bb11bc08c86510b3a301c0fb427586f60e1a08cc46f03ee08ac08c8831039609d466e89dd0fb645047d097cb1ba25c8cb20974499bb00f44ed865d268e19646e58f470b2e224c13e8b33287109d60fb81191062) (ReplayFast.packedGroup 6 0x22c0e5934726de17f407b808b05aa189c41f885b236a03c41fb81ed00ca362c12782810472003c44984c5089503c631391b5051619e425285ad030238241b580f1039e03546bd83b1228906062f885d100ba47e400d84e31a7e390a07bc4d900a903c669e889d05a601245558af7156635eca4288af0e8235443918f730aa24d440888fc9120e269493540d5846e362c15b408b8fae30440fa800e80ab014c34b8119232e11bc2e981170c4614342248055160e238c16d83e9230d019616c970880ab188c27485d300ba0464029883f26de0fcc2e682f711a6090415588e32ae662645598aaf0f761e6a029c0550d1e04645d285ed00ca014c83a406580ca01543478651242a4eec03280550d1e2e9408c904d2c3e19445919215011617b406a844d0082003c98881391b061b6426880550d1e587c032865116465ecc08c85ed174a04e436d88e50db215ac8268af302822c1430e8501242a4cb417c805d1e5e034c1b48bf3093e201c3cf94c9057221a4634964281ab060402a408b8076212430b80f680ab015417a811901aa11ac9dd80558832102408c80d508f20154032808b078a558a045c0d5023211e402a8065011615bc0788de10c3d10662048055119e0192204c0550116196cbd542fb803647a20bbc75b142d015604582fb01aa113408c847900ca1a5c045869900825ebc20484191c1201545798bf30cf22124004817707d22aac9a584d50f624d1c30a964689ab113423c817717e617f49a586e3199e135470b8a330f8a28d226ac44d08f24d2c371870504f2067426d828b094a16b451381ab0a560b5c26a81cf2c622acc39187250a4a36b47e487c50aa226944fc44d588ea11acc3a82392c2a1352295ca190f8a285a26dca6514ce58ec52f41779cb60dc455587c530dd015634b86990082212408c8dfb00aa05dc2e744198232019434b808b0d3201044248dfb26b91026032869701161a64020884901aa0464610811900aa40040bbc4bb09a61cca045c0650832022cc3e8cb68117046406a841909b611d4235806517be2774bd9800f05f214ac0158409011605da204c0650232035423589dd001e0be45ef97b30832136c655417788ea14ac02b847915e611345f9849f100e05dc0e78ab32c6210243138d3909ab13542e744099cc246342048e149a7306cc11c823b05ba0daa295c52b2e8932ae02b847915e611d422685f1202a3f5c018801b17e6127c4038cab00ba49bc3138d390dc65acc38281ab258e4ae47028a16995737c46558a2c9be339cc37196b30e0a0c2c96383992571127e7a387b1269628b452f849f15a9277608c80d508f2106426d846b089a0194007804104b221244ee87a897bf106432d80d509b62f7c08c44db823211d4235847900ca136c6c1884116464c44c1a90772009106603280d5089a046423c846b062637c420c86990d2e2d2c424800f2c3a1ec45f9934b145a297c85b8ad49be3046403280d508d60c4c610c65b17bf113423c8aab155a22dc3d8934a93bb1ec41b843138d321a5c42090051696003c25e8c3881ab277417a89dd00ca035418984db0cb64d1c3138c2100ae60046f888071bf22bcc2438bde9bf327649dd4bdf97be37e43908e018dc62aaa6fccacf15b61f146fc4bdf95aa2f7c56e4df1a68e5e449dd4c2180ca5ebc6104de18c4e58c21e2c62700ca0f14b184cdb8be261ca4eec06501aa0c4c26d934713ba015cc008cda9a732b4c52f8e0515a9336e18986270cb658c44eec06501aa0c4c4ee83c4996f00f428392c09957297c56a83992a4930861e2806493bb019432d88cf90921df665b88d886270354032921506261df207bc03b2f5e03da3bec0d50e17132c08c4177a48e2aaa06ac0d500ca2d2c4248dfa81ab05dc03280d50802174cb0785092775185e016802b1bfe2014284963c81ab1a6434b80d5008116763bb93a681ab019442481770ba6583c28480d50d321a5c02a800f2c3a1ec465545899c2e4c144f0431388024eea169caf7144e29647658ab282ef1a6434b97b500c90356032865b08320354ae08ee081ab2434583406582320194328868f0bda2e94826961f0c3a1fec1698d3b01aa00f42c4855d0dae1b6427288e5022a05dc05f907485a701940c0d57f0231019608c806508f2060416986170626378422688cf15e634f4a6f861d09d21c045688ad31c722b3a189c11908f211d46f087fb01aa11ac189865d0b3a1c2c17a95288b3b1894a6e80f127750c4e610861c80cb185c169818100ca167417783128b3b04643be80570b3a60049a3477d8efa0bcc3eb943886270194a6f83130a8a0b4c0c0859d8c3e336c5e5431380ca185c08c818122a60c4c31389dd100e212c020859d09d234e22cec62501e216724eed15311a2236447b83eb162a4ef2189c06529be0b4c30b8119084a060430e861f0802511c2e984e91aea235446c88f7100e0bcc1899283001e10a4576849705720b74bbf873d2dca219457096e115a5019630b82d30302196c30e84e9288e23640328807116e1ec45559831155d185e08c861708f211346f888cf05a637c408c861708f211344ee81810c3a185c69d855d023237c4b0284790ff603543994df18232185c23c82d30302378632d861f0c3a34ecbb1803d005634a230bc1810232132c16986169b87070411b4d6f8ed260026a2c55d0892)) (q (ReplayFast.packedGroup 6 0x14c471811918ae20c416d83e90302225c32e91870ba613342e740c18d321a5c060804081ab0ae420b40c180aa014c06a869901820464893817d00aa014c1e28c5710620bcc078846b001e02042e780f503cf372c01882d51cc503c617997af0232174c200986d2c1e616c6ea40c180aa014c5a580c101ab4d1c30a8e6e8183014c08c83c500aa315c41880d50302405402980551062046462b83c501aa0604956936f018203c423584790d3205f41b580f50626003c95d87b115562ab437182751a860b640f384d1047906066e5803105aa224206ac6990232014c02a80f108d6093c0be936f018206044668479078a20c41bd80f50626003c17c80d486f70464029805518ae0b4e6e59656849f4d7480a8f49001d060662b888505aa4aec018800f202a05f407a40f18d321a5c029805501e24d1c30a8e6f008103561b582d300ba048430d87af2a4e0aac3d880d506f653b207ac0eb1f9903c658380c18d321a5cbda805480ff10bc060842a80ab014c9b78119078a015407881ff11c601fc23c846b08ea060424f861d0c4a4d1c1708c1d064e16ac5b5842e80ff015402980f111c607fc08c83c500fe4d1c1708c1d238a010203fc05500a603c4471811900fe1094ae081ff078a187430f8d7501ea11bca238837124e1644297954d11321384171801c81eb0464212805311c607fc1f080f312524f9446b842f29de007441e887b241103c603f80f1023203d4178805326de11e4a4740f581e24d1c32e807f0232014c1e280f50ffa093a07ac05326de03d4a4780f180fe015430e80f11a7600f401f80f52c4e0bbc1fd40f180fe046402a861f0c3a014c1e2936f2b82135c41f883d282e2cfc07844d780aa4eac07ac2f100ff015408c8053078a4dbc03f847908ea03d40ff88e3093e1874312934705c2307402085ab2abe10ba24fc8e32c0a34ec2c58c1d111e0b84401418180a6238c0ff83e111ae580c24f40f78036465207ac0f5023201fc23c80f70c4e060207ac07f00aa014c07a9605107e127e41e8dcc81eb046403f8479089a014c9b78055078a135446c83f301ea305408c40f780aa046403f8479089a014c9b783c50c3a34ecc0e80f595562acca4287412bc101fe02a811900a60f149b780f701ea01fc471846f107a127c313934705c201041f583c509ae382455988a329721ec444c8dc1085d135e0b4842e893f014c41e861f2efa55aa237c05311c60464b988bcb268e0b8460e804080ff046402983c500fe4d1cc00846e864f0c9c020446f80fe189c07a8180841707c49a641818302014a07ac05500a6082c9a480f48417014c08c83c523422f8a07ac0f700aa014c07a807f0cba0bdc17f820b107a60bc020420b8232014c02a807f05fe03d407b936f09aa4d1c31383c50082162c23782df11261ec41058a2688df007427084952635082e559917f161229e207ac0550232014c1e285f101ea11bc07983f509aa189446a8d4510f2137207accf301ea082c312446f80aa014c08c83c501ee17c423782f70cba189c9b7849e89ab0fd446c449f8be205ec020858b09ce006c24f836900ba0294067449fb13215c451a92b914322e24527446f8c3a187c07980410417162cc0a40f780a64dbc02a8119078a20fc0ff807f0c4e19749a380f7293a21fc3fe8d6f0e2e0704ab34181a6de21fa07bc05300aa566203fc70b00ab015417a80530d2e1a64020883f01ee0464029805500fe0604004800b1682189c23c867926de55dc0c0865d20b6014c9b7805500121a5c34c804100162d0403f85c90b86046441f8059041510660f78409803608e21e2c76d0395082e23a803105aa11e48ca80cf2c6e135c25f84d106d23c8c4498d3d0f6209d20c0c05500fe016ca21407f80aa0bd408c80550302336c70480530ee61a5c34c8041107e002c004867926de01fc313865d268e2d043fe82d5112622442b588e32d4e307a03fc05302321dcc41f800b00120bfc2e9807f2c1e1ff42868717005e16449e081c68303014c34b869900aa010408c81810cba4d1c16a820b11c60fa42178cdb1cad082e0298055030200240058b410c4e19e49b7811919b655da0c0c0530d2e1a6402a8041107e002c17f818129e6238c16d81cb1b421434105418180aa0bfc029936f01e1015608c818108d64eec02a41818d321a5c0c08040849f071438b418180aa57040298119030207ce3fe945683030154ae08699023210940bc80530302238c16d83e9085d060602a805326de0bc4078caab155e2acc52c87bb259d03263a08aac80ab1a6434b804102320154235847900a64dbc41f800f01e2189c32e93470b920b54127818105fa0324a7988e307d25be40e58d3d11221ec445183868193416c064836b236a0b543bc81e7036608da0c0c3f703e60ada078c053107e03c407bc8e3237d03c602a944301ae0464235800f00a620fc23c844d26de1a6417e942718720be4a4494851af62aac3a0934b1c66397c4508e64819317c4710808b819e465400d836880ab1a6434b80410d2e014c08c80550ee64c945f187132f9a60042f887b1268e174c79786230a1a00340e382d90116238c1f4986681174d1c2e9805326de2bd402982d91e5e017408c83f305ee0e2c1b582ab135d015602980550cba4d1c16a808b11c60fa4215842f1cae032406085d08117046402980550c2a) (q (ReplayFast.packedGroup 6 0x29645588a41155a2aa4537833b0766270c18f8321234e07740fc84d9944e3c74bd38aab09b25e8464444d9970a34d48898d9329d107e61d9833b071a4a141858f45222a01147b288f910261c8204ec09d00aa07e4bd780532e8107e642488db10e9027602a80532f5e5d041e28ab100aa027439e876130ca282a04ec05510925ebc145809d07ee0ab499a80ff0cc229645208aa909b229ba04ec05500a62bc442497af05161a5c33c916b2f422aa45378a59234e136452081f90e761cd404e84871556343c541877105de121226cc69706760ecc18f81cf23161cd404e84871556343c5418771141622dc1638ecd0f6221ac26bcc6f01830e3c733409d8fc64c2c89e849c80ab03040298af100aa0fa433c8aa9013a20fc135c8e305b6072c44b856b09ad02760298a95155e2aa40608aad00aa101c14585fd156254343a394a513725634555947b0f6632c492c845710ca604c102826b0ae6027427844d79da61ad2060c05300aa53cc8e1947480ab015402980c125da5d02060c05300aa0304a6244d185e2289a266d1a515161d6456740c187e603049b54485b10e289a0f3ca6314be295496386e5195d01560f3805500a62bc433c8485155a2a545548aaf156254345378747137233848d381cf08de529461388cd11920bbc1bdca83155a1d1c55786eb14825c2c6c081c309421ddc1bd844d0e250dee2dc862706f511be8d3857b1dfa4464245846e894316942d18eff1ef224044c884a1091e15cc35795910c76245a250c57b1dfa564462f448583ce014c578867915e62ab454a8aa9155e2ac4a868a6f155651ecbad91a719c2496479687b308ae15cc432848f058a4fba0f3c0550d321a5c0f38ab10ebe1d4c54184011555079e5578ab100aa0bc4426805315e21a6434b8679078a2aa452c8a6f234e121420085f51ca62a0c66f857b05de189c35a8a4105ea053c0ad833b0766003c05289ed03ce0c7a242c30315563d2ca3d87b3196231f422b8485093f0bbc520448586760ecc894889d063e444c8bb923d213111be12886b4884b59c452e44018ed2607c180c4972779079e0e7873b28561124010960f0199015655880530cf2015425281e706022bc42008a95155a2aa45578a59144e29bc3758347071a2e4c7cc830b0b4a168c55985b120165ddc35787770af23ec4505440183ce10043a38aac8803289c55780530cf20fcc02a84a503ce0c04556950d14de1bac4dc93ff1566030461388c9039e0dee644837a87af1edc75b43c580a62a521bdc8650f2e0c4e15c980a86032bc45798ab1144e2abc54a8aab05db31ec4288c7d08ae2ab4554950d14de338492c91a70ae63d820f3c1e7109a0154176930b039e07e457b8a41063e4e1452c42ed956221345138aaf19ba4e3455541e780aa079c3b482fd05fe616a169cab104eb1d4c555424f8ee262020f3c055109a0fcca3d844d05fe0bf41eb800e80b72b1c5618a2b0eae283a02ac0530cf2015402d8a59156229bc5138aaf15520d1c1c68a9515060c2c66f85b117262ab202dc05500a619e402d86270302591431386970d32394c0298b450cc2197c82d81e7109a5b1c39a8ed103f2605a0f3c0530d321fe442685f50cf21c243b58715004206744e28283184e233415b81f906d247bc558950b14b229bc96283b318ba282a0c0caf101161abc76280f11562623c0f386e50301079e3d9988e8303334c08cca8f166a2b4a078d72f1541016e34b884d00aa014c33c805b11ee234ca8383b1056251bc57f873b093a112431180d727e258acb22956f1142369a02dc0f100b6233445940f1909a1a5c34c8e532d8e03c439995171da103c602a86970d32394c42680f130c607e4005830080b71a5c34c8e53109a015408c876b26fe00b4015826305da0adc0fc83010016016c64c41198d2e213402a878303de03c639d849d089254fcb03405587e60154464884d01e2030445940f1ab462aca02ac2ff00a903ae951807b95161d7c56d405587e6234c47b80c100aa01ea060d88b168901ee47b80c10c4613a41f988b707161ec4120807a81831a5c25088f700a6186c07682fd001e22dc2258bb12f9d015617f86970d32394c02a96c700420fcc46988f700a617d400787330e6a6184a8b81f90c460294c2b8e79301e22dc82898450f622a54537970718c66174658405580a647ec17e8055116d022ebee8a9880ab0bfc1f98053001e022c5d880550ef600bc5b18285090a186c5b3408b8f620fcc0768623071613a4224824105561cec03dcb49155d01563d8873d07e62ec4018877b2ebe14e45b382b9156221ac9578aa880a7046402980550d1e2384b99405580a601544188119078a03c432e93471b9601ec47180f480f703c49a3805300aa20c432e8dcb1e8e5e44a1c80f1268e014c02a88310cba372c7a397910c4e03ac060811926de15bc0c0800f11b20ec409e83f9258636642f8807b0115060602a811900a60f1407580f110624d1c32e8dcb0082162c2838c0481e3015459180eb0182014c41889db008103ae08c805300aa315c075865d05a503ae08c80f100a64dbc060861f00aa485441883c502fa07fcbd78479089a00eca7c8c570b9e079c075800f15564aec3d8934b19e105f601d803f306a360a078c0552f5e00ec5e580c18232014c1e280550d2e1a6406080f1008103d6170889081e3) (ReplayFast.packedGroup 6 0x29ba2b7c7b905862192060ca410302022c02a81251a3a61ec020871d2022048c6a581cf0ade201c43a81d51552030450548758e161df6b518a268e3b060452c41d58ed65f547d381d50c3d1c2e3b597d51116187a0eac0e7176103061638ecd03aa3e7486780c08adf049402a88d9285643ca13acebf03cf254c1be408b80aa347455880530302015468e8a95155e022c53741af86762902045c12500aa61ec020812301160c0c2fe81e7100e2aac3a987b3196231ec92c8aa910ca35842b98271057e248c484894f133e06bc86d81850f31079e092805530f6010446c8aab024a015463181e71505022e029805530f6049454a808b100e01040918a2714de2bdc7a0856f222a2abc554827515561ecc92c914910c915be30b84f10ea60dec2a0ca630766292a278cf8f148d0dee3d9925910a221941488e668117014c09280550bfa23641d883fb0246022c0f3d0f30ee252aa045ca950b56022c278854106f6080c75f81e68a83288ca33845d145913c62788a7886f72abc57b8f41222a0dec2a08575071a319c15f837d0616399c12380671eca0384406893f24b2441a0c0c2f700aa3474092805303020ec41fa856f184e232c02093730a7e1c2c1788ab10ef617d41b48a6f0e3a2aba3bdc75f0ec2281a38eca2715ee008438e880f057e21a420a814f23de2aa42bd815b13d11c7657b80211552282c16390291d9a1054867839f029e054c8f78b0f13d22cec3db8eb88e171daca19456f80aa34742b78ab08b9b1efc88987028adf06042b78125155653845578c7b089a0bfc58b456f80a6015468e8a9528f6610c55544db88b22cf20bbc4d702ee2b4a26bc7611ff50bb622e947a8303015446c884b19e6060417682fd0ed20bc42b7800f08da603a176c18100aa23644258d1d00a6049497d80f30c4a0bc49648d4505da136cbbf42ed8ee25a120c0c05511b2212c40388d51a3a04940c082fd008203cc5a0861f0c4a1c2c22388ad0e2a09fc1c5418180aa0494029804101e6187c178862703020a2e2d58ad30eb22a3a0c0d47b03022a84aef8ad283032bc4a3d81cb2eba0604176828b029e1ab40a68863218e0244696966e85db5f6494c428ba55e1ada0e5ca9916322b0a0beca570bb62972092c1cb00a60bb4092805502f9072e02a81cb109204943be41cb85da04940298055039509ae1c993da839751d40bec1ff2e81049602a82ed03960494424805302fa015c2e68af315e22a545548ab114b24bdc537949d14822aac556833b07660c8418f828b04d6135a26dcc45256215c497784dc84d7212446c88d1055a09aca6a44d78076617c007428b8766565450586e306760a2c01d803f04b2587499a87b101fe34d43818b3508be444c26d897b122d05f602a81cb024a2124a4e92f705da4c5c0be82b1055a554439d93350f5203fc3d8873d051600fc5548ab114b229bc520849d06761dc45058c37058e135c69b41cb9a3a072a30bca5d148a0ecc53945ab8ea64ff22a0c37b09e233045118c63145913c65358c6314e90dee52a8c6314bd0496176805500a62bc454a8aa9155e2ac452c812500ae2ab4a86837b19ee29bc250c3f308830bbc51343f38e8e33843759777068e3d147a0848b0b550dee5568aaf15621d1c0298a951372073c67086eb2a1a17f4520970b1b0244a444e8f790b462644480899b07e6563453783b3067613c451381c302aa0ae415482a72232433c220837a82ab3de44c8823704720d94008801f13da12940aa8441094113c644e85a32eee122caa443f395622ab43a3950d15563e8c92c854109e1049652c8aaf00a62a5401d803f262e21348e183b107ee0ac45378a41024a0cec9c18f4b15561d4c3d98cb118f6444c22f831f259248f406b978106fe0e4462f42ed80aa0fcc176883f11b10bb617697af00a651d2176c2f700aa0bc430b8af7078a61640e5871d1552176cbd7828b155e289c5378ab114821baca8687470e425c2c7a08069155615bc541857b08de3dac24595911dce3dfc2d540698e8e176c3d98c6324b201a417686a7168d1c7602a985915591c2e5a297368e1334ec59f4697958a1d1c564461b9b762df230bc3f311be2352295c94d035d072e41f81cb0a55173601d803f10921f8c6e8956127c65904bd245ab9ed65f1a295c8db0a560a9c61488908ae34ac4a12456f8eee5f54c0c452b907e236c46b44d9a2c22cec1c78410891b0e3c59d41258016049439d44018f5209ae99a88ad2501049622492c0813b0b1c94840558d321a5c02080552f5e014c04e92f7024a07e655982ef2cbd049602a97af00a607e404e92f707d22bc4424828b0cf22aa452c958515662904092826b156104966ab88a3206a1abc35887b11cce1ea41e3812504820e0a0fcc09d29e6014c02a92f72f5e1a6434b8679078a2aa452c8ab12b0a2acc66f8a8319c62aac20094b6813b014c04e80552f5e5d0204ec0550806015404e81f915e61f8cab0973a83f30f14029809d15e21364537805503f20bbc33c828b15622ab45548a27234e0d1c1c68c671e8a0c2c0ce8067091a2aac3f196972ee91236371848c89b30154bd78a5883f329bc0fc8ab10cf20a2c02a97af14b22ab45548a41234e0cec1d989c3063e0c84b3381dd0e3a1c7c23784d909b72a0c19d838d250a0c2c7a29777008a12343bb8aaa83f319e414580552f5e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2586be1804100aa1a3c625862730562d0a47cc7cb21b921fe44f9530909b015446e8ab28b5f015434784d10b5e015434784d1119e23e4426805712c221fc0ff8ab090ff227c43f883f11ae0a9c44887b11965258626880550d1e233c44f88f910b621fc1f488d4924f52f46d248f989a201543479546919f233455945af807e16bca4e484d909a2342466ce9900a9134602a88dd11ca238446684d105de2acc5588aaf0f6a5884a8a48cd80aa237447288e110fe134602a88dd11ca23845588aaf14de2acc9ff84d0915f3fc4550487f94b22ac45378ab31fe2290234cc6991a8121ee41f89128efb1fc4449448595462a846718a9a878b1ccc0f5878283f31d9c399418fafe22b12092d483294d01a65328a5f14ce56cc6714055878a01a40298485031e44e402a83e72e8101560c7806900aa04941e2884722720ec44688053090a07e443d80570842238c54a8aa92b0a2acc52c8aad14822ac4aca8f9919c6282c513877d155521ee02a8069078a063c28388471b0655a43d7819b264d07e6a999138831f014c24283c503f2063a43ac0e1030a0e020c7c06910ea014c24283c515e2049402a887b10fe015c54a8aa92b0a2acc52c8041155a29041f58f990f4a289c55888a7114641043d8870f1f4e1c442268a0b29ee06742dc81d906ea226c0c78efe911740d471d91d090ff56b46c1487b80a612141e2974090eb014c24283c5024a5d04ad6805300d20f14242974100aa1e94ac28b5f15651ee66718ab0830320540c047a591c6354a345c19703f5121602a8069078a121442392f711b254cc250d55117c112160348055078a049452c848519ee128453780570d165e9cbba8ed9144d1a2e029806900aa100c5588af1024a12142508aad0e8e01041fc88d9100e0f1402b8a5915522aac3718721090e2f8455586e319ee29bc0298a9508062ac4c2984a505de5ddc5134485878a2964034805514821214ac68a6f0676352c0e7868b00ae5e9cbba8a270e3f0674bb5468b9b062104aa89382890b2aac02a8069078a2aa409280411482014c57884031562121455686e300ae29640918a9525ee29bc19d83b31a961e9434597772d411a2e3a98d0f08ba122c38f935526561a2a3d2d2150a122d1431287eb12c2327a242ca591b0621041f5955114de0cec6a581cf0e761cd424e8771277a1212250d4131b050f16034805500a60f14bdb88470a0e2c8431292bf01da1e9401843f187e244e4bff8040878b01a40928055078a01041fa84a0878b211c1e288d089435c74c1143c58a0e2c84bbd88ad04ae1eaa045c109167501a6045805300d201541e28c1b11c651d21e2c3c50116014c034812500aa128402b8a9515522acc5208aaf155a2964a3a8f9911c6289cb2587b914161d3caca83b12d05214e950819104011ee6171877d9742135617982008943022c034805500a60f84790947488df290419a8a26878b11bc1e2808b00aa07dca398aa888df01a455943f381c20e020fbc83711c623420aac1c30e2d022e02980692e82014ca62806980d2022c6fa8ab08117022c029805500d20554ac68d3d19ee237c092885b17a6010429f8a9514822abc5568aab28f629640fb8cb1066a3d0c8948b2c82ab237cbfe406980d2049402a81551562450c5b0941282ab01a4045805315e2015442d815500ae2a545548a6f155e543455684a114b1090e86792d682ab0bdc034c06925da2ac2034caaf10b6022c0298af100aa01a402b8a95155229645208a6f2a1a2ab41f983b306761d1c3758a272b2a5c2c5c985a31b0233844dc82431ef2073c55589910386055415c911910d215cc247406990b6022c0298af1024a01545208aad0e8e33844dc81cf03be135429f806909a107de3a38ce110b62aaca3d87b31962318c22b92ff03ed01a6537885b2a1a2ab43a38aa900a62a5438e8d810dd64a5c505833b024a01547a080691eca11bc55544d590a61354020446f80a62a5419d812302a60ef463780411a5a0ae404a813513da11bc3588a830c4e1ddc2048b53036e5c1238ec2c50f7221920c0c1df248d022e09280550116237c060c8d517b256b2045c0551a3a2ac4537808b01821c740c08353068e39e438589e08e3b0bbc045418183022aba385d21303e20754a048b768303014c57880c10116060402a8d1d024a1df409183f90e162364403871d10ea289c8d18a03071a3304b45841301ae027c0a7814c90eb289c5058761058e3e7465e856f0a3e29641c68f43076a313448384171cce4dd238eca9914ae2894504871d071a0b1c7868f9d076a48ac20b8e670d5a402a3bec041109623641d881d50ef91c7652b8a251d7e28220eac1f128550306045812500aa07541a983470e3a0fe443f805306f60bbc73c8041145a03046318a228e3b2364425804105de39e438e89e086f70bbc51241d580a6022c0c08055024a17f40ea804107f223644038a59152a0dec43d8ad110ea21fe1778a3090f7048c554887b0ea631ec92c91dd16e615cc86d82451f1121ee43d82ef145921ee1c68ebf20f21c74508437b87f2048c1bd8aae90eb37dca9b8a1513ee1c760f8940886f723644038aa905de2aac51387531e820dea0eac0530116060452c8a9505de2abc5558c63090a2a0c060c1f12809022e02a8d1d15620154092818130f6022c02080c115ee075457e40c18182) (ReplayFast.packedGroup 6 0x26c00d836701a201e40438c19135e2c145a482ef2e792c161b3801b05c6162c11e92a109ca064424a800e935f1ddc3bc8b488d3b015c04d8b7f029e006c1b380d1010e017460c86790d3a39b43bb87790ee202e457889af13ba1ac46d18aa28d3b026c5bf81690036306403f4423836a4f14020405781362dfc0b4801b06ce034403c84bd18320bcc007805708462c6401881bf05ba4a841778771160a01fa211c49500ff1a7402986a080af006c1b3809b01a201e425e82f3001e2dfc0b48057092e125402082d7216a008c03f929f05623032011c0532666008c0df97a280ff026c00d836701a201e425e82f3001e2dfc0b48495008242d416b8c1900fe0fa45ea842307ba39c469582351d360674584407f8136006c1b380d1062a006c1b3809b01a201e404382f3001e30645bf8169092a010416b807f11be39c417890b508924a8411a877705660aac3d789db84d62aac54a943f1d4d015e00d83670136034403c8087097a0bcc0078c19163200c40df892d05e20b7417792a10ee2080415580570ef20a2400d8201007e5e5c66a805d13b52c6623484e309be1de42c297970a6622da582c03f0ab2080426f892d08d200c2261c53b0ce112f61b38083094705bc6ed40bb925a00c204dc2ef0136499c0b48b188137026c58c40b980a6008a04dc0b90eee1de404d80bb06ce006c01e814702d205246ed805d010602f40178b05097a130c251844916962d7c33492f115e92d7e54a82f115e2189c02b943f0b752d2e0a380bd02921b649af853d15e22afc5928d3d152a50fc44e4b05828e02f402e87790eee0bcc028846909be163c29985350a524d7c45b8af1157f26bc54a89dda87e2afc2dd49db952a2bc4a1f85bc935f2b245658ac31b46338a05cc09b01760d9c00d80b9007a027c0b4973d24ce26bc00692a4935f02ec1b380b902d2376c04d809f00360ca618a97a2817302ec1b3801b01722c141948041092a0bd44ee432981762c1404d836700360b5c950823d036a07b44d740b9813602ec1b3801b00f2020c05c89db00a20ca4271849500820294213c2d72fe50ca6028846900620b74194409b81760d9c00d877116a6026c0208499160a139403c855b17b6029204dc77106ce006ca1d80bb0136051c0b4800f1bb6125c04184e509c614c405ed0d5006102ee05d803d017902ee00d8367084e1dc45a980bb008212645af8b4b06312d7e3b88c3d16312d4e0f782d7047902f605d84270ee20d9c00d943b017a0c6458b80410136051c0078429092e2d2e10a8738968b1264596c58509c1109e21383670be617c405e801b16422d1446f8b2d00a62d265598da316bd2d1621683eb07ce2c62596c8e317512c8e9ea8ab2884f0d9c05d842706312c8617787772e79109e05d8b2305de0bd405281471a4608a42138b20964706d417a800f0176006c17780a5028e348c114842728792afe6d18629157d2c86a2e81b5037e070c05d80bd0be217cc1b3801b00622c5c194812105c615c459084e1089a120c00580a5007a051c42b842d11de51ec45687a6964317cc2cd803d05de2c6617a80a486532c5c11e84290652080258bc03f00760b5c11e8bd508512c161b3801b1bb61394271816f0a622486a188030884f0d9c00d8427047a4a840c88920935f080401f803b135d248617a82ef040200ec052442786ce0b8c16b8b05084e0c64a298b4f1bb606742f982f505de0bc4710800f0892125449088571ce2392c584cc8104d52c1e6588ab0960b0d9c17a82ef014a051c0b4842c95eb2e1c55a49dd801e276e05281b503d208ea4d7c4a31337002c05249619b462aca493c1470809233e04d81691b11017e1a6805e919b48040d288510dca31546438f730756227448b8ef71f9123263b4870e909b156c2b386de909328e485b8a1c8d332324465814c8d1f01bc085830a824f04a4093832089ab23ac1ff44a1956219e4600828c87e33d346f4428d80a62ad2135ce0d15c90156552952115ad014e13580550d1e014c955826b00a60a3402a868f2c122ac21bdc7e11c162242146c26b00a617f402a97b7119a0fc41bd828d2552266a1f8c8cd2f6e101c2fe828d06f74ab434c405384d6014c1bd805511ca00fc01e913907f60dec02a868f094244e21bdc507108e01543478b752c1a1894bc8950480a701544708ab100aa2394537826b09aa0fc452c884d00a60d1c220405380a60e4c02a868f0b5e1e142fe903524660104091888b1276256c1778a2706160c240338fe301c249fa029c05310920d1c1bd484980a6015435285fd176a486c81a85251f9236b41bd45af909252721f8c0550d1e5ebc1f844d580aa23841358ab100aa239446e97b70bfa0a363c28ab3148229bc19d8a5907260ecc81a8d4b18fe48dc1be837f0312012c14644d18ed63e9a135caaf12c2015434784d104d661a402b89dd13b6015434789dd26d22904268826b30d22ab4375896100ae233c2d78ab12a1a249c94b8a0b06c213544d749dd89a209ac4b08a59119e29bc1c98d212935276e41e980d11ad26be02a868f135e234226ac89f0c4e569ca9882dd09aa370a4d7c56100aa1a3c30e426b8b5e09ac02a899b80823494537426b919e258426885af04d61a6634c804084d7296452083b300aa1a3c1354961955e16bc46784d112c25f0c0208d21156125ee3e087c3122d)) (q (ReplayFast.packedGroup 6 0x1a4c9554cab916241545d84c9f90be105a64cd53311a6159c46a4c818a72172a63cc45d13d131be0448b2495db172c2e7853915d9179e0ad85e70d6d31a654487b3151931766c78a9a98af1914622c7c1114530e647c8b3a98530c34184810f04f6437a613cd930b7130860ec8c1f97ce20942a78726983b23744584c19834a303677b889c85d30a141744c05a1d60a72600c915118222fc1e78681123d2fce7aa8fed0d612fa6316952a97bf18cc6864bd38b2a1de42724bcb85c61de46b5432b87ce0caa5d2c08502e203325d0c7690e6d2e262f686651f652de6015825726692dde4748dea96eb14c429b86dc96d7198c6bf4b67954a18f45754b658d3a612c41d8d4c8f1701ac2dd44ed8fda23a445843dd89da20743ca40038b42447445185b904f6043c2918c5f120e00a4498898d139e1e2c001807116ca0f7444e4003800648923c5c5a10b72148c22e844f0faa2d940388047113a1e2c9db4b658b72148c5a3832911f52d8e0018047276e1e1c2a584f296c329246888a508ce700ac339448d872212325afcaa9156618b45534b49ab7e293a596d71514fd2c8655a8b1980a62c1a584ca3b23c2293a583d43f152912067ab8e4109012c1688d8abf8b7a2a4422e8ad4935f27b45548cbf14dd233e53e863314d9215e720831e8d3b612c6164571807e0b92296c5512b2113de45188a70a3204149ab44bd8f8e4912234c48909162c42211c62f2f790f7684a86f10fa90ca676f8cff0fa90c9e25d849c85633d9cbfa426b829201fa0e6ce711c55030e5ed921307ca2de204dc49708da1382047c03117622fa202bc01b06ce2d4c01182e328924a84020816900ae00ac143827f03823ffc2199497028e0fac47488ed0be2032c047809b0e6213048e5409b8016052c1d88f151c7e0c9c73888c280af006c01182e306ce512495081eb00ae05a401881cd0136540c24b846d09c210cc44188c881370d9c03b88ce80af00b40178591039a11dc3fe983709c1008e1b3801b01362d84011877116a650ec061803100ae0b8ca2492a104d601040b480cb00f21a7424b950284d716445a288390a72224a02bc2f516c2030c018802306ce006c3b8943b097a411c011836700361dc4a1d800f00ae006c01187710be217cc68485710fad030e01187711611008e5b080570be6026c1b3801b084626bc011877709a6131c13589210062030c49682f3017a0bbcae7426b84d62d3c17a800f089614b48ff426b81720d9c061832905ae42d421482b1056a0ab41ee83e9046a39c40ce933504d50ca603c82f3001e030c05c836705de080419488530d3611a4178823501f605342108b6488d302e44298e71007a215c0ce822908520f7c1358b2509fe1e9a135c26b160e2b3cac48de8865301e4179800f008213dc225402396c20d9c00d802305ba0b5c018846905e60ca2429c8df07d610b2194c2ef065111a604d8367003636245a782f502d22cb2011c423135e2d8402b85f301360d9c00d823d2542073c0ce81c3036a11a41778d8910a60bd41788169160a003c15982ab0d3e4cd40118af31ce2523463c826a88d32d8495081bf006206d41b3801b047a015c03c80c32a062c5c55f8468935f2d8402b85f10be60d9c17187791bea1fcc8a391bd0a6619c2211c2f506ce006c59080570be217cc211877901722d22211c09b06ce108c02e8d8902d22d84490801b135e06d458c823d05ae2cb6007846988d22cb40204b1981360d9c211805d1b1205a45b089210036003c2348b1917aa2cb624a8b2c9633003c02b85f301360d9c211805d1b1205a44d78215160a2d8449085f105de10ac42988ef05661a7c34e8591112611243d8853b0c3a2acc6d188a2960b015c2f982ef10a600fc15982b100fe23624d7c3670631108e02b85f10be6175c1b3801b0846121c59089af05c64a7c0e78aad1aa22aaa55fc21516320802211cb6116be108c01f80570be217cc2eb836700362c8455f8b0505de214a5b0c09b06ce020c0b78d8896bf0d9c00d8b210076015c2f885f30bae2afc582885316330f946914b0585c626ba429c3670036214c11e442380ae17c42f985d706ce006c211807900822c8449082d7160a2afe3bc80b9157d2c1611e929d135e1644449853909c126be55f805315e9108e4d784230172010400d8367162d108e02b85f10be6175c21187770ef22afa211c01b06ce108c02b85f10be6175c04d869d157e5cf485a80408d3b0d9c00d95b90d3a00c24d7c01b06ce108c02b85f10be6175c0618b21124226bc55f87790d3926be2f9807f0be2006c05c869d0ae2003c234861d0a66138234ec01b0b22138425ec469001d015e04d83670036034460c84bd010e015c582869d16be26bc05c8b1896bf2c1404d8b7f02d2006c1b3877116972d4c02049af935e2c668f484e32fc614c4adc80308d3b026c00d836701a201e434e8b7f02d22c142118057010e12f460c800f092e112458c89af01362dfc00d836701a201e460c84bd010e015c34e8b0502d2108c007849708922c6402090b523d25e8cb9e81bf006216445a44b198172187495991e8960b2c6434e801b097a2c1405c8b4b05ba00c42c284f92ba2139a5a5cb190136006c1b380d1017201e425e823d2542064400781bf092a50f40184b19897a006c3b8849909ca16140188b09837e0b749504b0580ae) (ReplayFast.packedGroup 6 0x21043d0804126be051c0a0838b160e24b40e6872c84371ccc10d873a97bf2c5490580408fff0d842148b4f00461ffa58ad565264d24b65488ad5154649047a947ff87620bc4b0393270f5e2c1c40388411566230439647fbad8a22fc396cac1154a2a4c02a8bde880300b4015808328a62012180c36106021fec2008b250fd605bc0418319169e0bbc17882f5001e1ffc46f88ad02421cb421493610286101407e850924151cb616b8229044e1cb40a080ca8fff10cc21682d70452089c84e872c8ff70d8417188e90fe62ea408e914688030d84180802301021ffc46f88eb115a100418c9453169e0bbc6ac97cf05ea1fec11685f521fa543a200c7ff115a23ac46f830100460204041807905e60bbc2008bb12f9e1fee00782f1125a1124b0387fa925b1ccca48982888030c0401187ff11d602040418bb12f9e237c03c82f3001e0bbc1788401007a00fc58a87fa88030c54040830106c21ffc46f88eb115a0bcc496821d0802010416b8bc1885202fc11a4401860202041b087ff11be23ac456808317620bcc496821d05e2008c177816921aa10043fdce710ff508760f7821d1a460102496c079001e0bbc041802306c20ec417891cf2ae217d4496873b0446525c5ea492d8892581c74847ff8602020449682ef0ffd24b602992570a7624b408f94531ab124b6018867110ab0b74bc947ff86020d843ff876b1ab20bc4459853b124200c416e8433085602fc0b4957117aa24b23ffc30110aa0a1c0e18bc10ffd21561b08319010622cc29d803105ba08fc05f843286030bd418048538e6a606c42a430186020d84605933b0632514c5a782f11166003c29d951b0cd2248408e8ba9086610b46ac82d704520ec439688531d21302e180808127b222ca5e0c53b1165276e4fe834114a11fee7158e0d00a90c0617788df11d60c043fbce7105e22ad434fc8c32d0e2962180c301115a23ac47488df01020d8434f8319011a187cad284a08d3f1dac14381b504361006456869f0c3a5d7c28487a30f3e1004007469f8d3e1284b7182f50082003c2848bc28e5f29341a089f8860322b447588df06c20c0459298650e5e0c645a782f105ea003c39681650242050c07384291ce208546c28ab48e5f0c04c328b2511be22b44758361022e01f408d82f305e20bbc18a800f0146569434d8e71156a1cb45e0814c8e5b0104c30906e86030c0447588e911be02041b0872d1a120bc417782f5277a1cbc236951730511cbe01e981d309a4b047388e0d15691cb66ac95f50ffd0c0629c852f060256bc9de430181021fdc3f485350a5e14e447585f711be22b4474872d06021372396c2ef06c2007c5a9804105e22f0c73889da89ab1dbc1718236839b3624559408186c20bcc17a81cd001e020426a872d08e614e47f28921010e0c54605472d89aa073404082f505e6003c1b08d090ff60b8c396852f0a761f5c2e98087062a6012396c4d5039a020468487fb05c63f9417a82f3001e0d844908031010e56e400f84970fae1cccc30886f1b1d13560e6808105ea0bcc0078361188613546848d590e5e1ffc4908287010e1cb2397c52f0a761f5c6cc472d8ffe0b7411f8237003e07bc24b87d70e66607442a80530a1d13561b084730a7235643ff8921050e021c60541cd85de0bc41b0876f0ee21dac26a844d0a721cb43978d5912425ac404391d724ae22cc47581cc8e5f31bc6bf472d8ee21dac29c847f0ede1fec8d88e071afe1cb4043801f125913563b882f505e61354017852f0a76174c0438315003e36649bc876b0ede1fec1b0872f0e5608d416b91b29b3322cc475957489ab1dac3b8876f05ea0bbc17882f306c236643fd8d590ffe003c49082dd010e007c496872f0e5a112c6d08da30a1e1354a8d95749b4700f4ab88429085623ac0bc4da180a6237c2878e4711a136663b8876f05ea0bcc1b08d7f0112021c5928031003e0b7449681ef0e5e003c4ec844b0a0a01046c583eb1b06349472b84289b1f10cc09e842a9b170bc45598ab51b13296491a8ab0810335fc18a82f301122c94043808106c2003c6058d8900620b7411f801f092e1f5c3cf8732981714e42358031003e302a6c4d865005e14bc8d9844b0fae1cc400f823a9aff35fcc328d8926820d8499d9453100a20bc8d94d899afe0d8499d87e3164a355418c8b4f05e20bd400781930ba611ac222986b0e72210c10a929d02ca04840a184289aff0d8499d8d891afe362c4868b251aaa0bbc18c812105e208a421481430809362e3b5876f06c24cec6c54d898ed61dbc1b0933b108a07bc6c48d8baafa201429c85d29b134cec3f48d550e7641dc2e94d7f8ede1dc43b58d7f0082210c5a782f105ea003c2828e4a9aff0d8499d816d02ca05a459289212afa14e46bac5fb0ba935864518aea8a5320bc3ef88930a521e9a6a9cac123fa2a926a6c7df0b26223a6a2c3df085d35060ba8d408dff044c37f4d418be62dfa69fc1f10ede160a69cc6dd0db616542fc4b6f9072238c69992630abe5b8c9d88b6e9a6f014c5534d2b93da282c54a8d2186922aaa688c8e52381343e13e82e699e702240184cf18bda3eca5e9c5f300362f4a66ec19103f50fde0d2800122e60c240878ea084170fdc1fc820b0081336e7b387ae99ab1ddc669c1c32e55333e45f829f11852ef61b38bbc997f1ddc5f14cb78082))) (q (q (ReplayFast.packedGroup 6 0x43aa83cc76f05c6477c44988ed1bad17562f785d4a0ef1a1c924507582ea23b45de506f8dfa4292688c86310d6205c6b44bd991ca34445ec506185e657da0c8c191038d416e0ce8332a0ab06947858edea0a305d41ae843097b336145ec8d250081413e5d888b0a09b1de46a150479ee63a02810c5530526247a3aac7550f9206a47a9501f8b42343280ec8e307ce0d6c2155011838219a2806c7591c5940163728b2a8f17191c3c54fffa466315c62f8cad1ff743c44604fe3a1ce5e0c59e4fcd835a0c227e3c8191f6f0f044604fa39aee29927cac75924013e3e341812b0d613e0e86b8f7f821e1702001c00322353d86033830c88ab3e143818701034a11527abd04b09213d3e40498128f331e643cd880f101a40327a4c16d0db93d1e0408fa69e6f17bc2e78fad11013cd6565857b15cd0af62f082bc8e7f1cfc8654ed5913e3b52632c89f18c92f063718bc0915718f445548578636215a793c75324b13bae2ef8eea8447210411143dd8dd60f725f6c5e517d917762ee97be83031cfcbc440fd8e7e060207dc8410f4d038ea058be0801f038c007407780ee003a02cc059001d010e021800e8017002c07d40f9801603e2052c00b01f9028e00580a2801300240524f2393d627bc88e89fa9e43233c5384f0d8bc6413a77ec6292ee53bae2d090608b5f00fc01d807f0b5d2ffe042866717fd2c2e00d8b0a9c8f613c5754cb79c8e28723a5caad0e96282a1fcd2ad07f232da771ca41155a296450589c314dd3a462198e9108593b5676a95b29db30ec42164ed5a43651ac5364b6796ce2b32769c91f11153b2e57595b511813b0e3208b3c982b619460a4bdfab4e2f7a75bc51d10c52e9e45f8ea91181150e2a1872684b3010412c920a8d431a8482580ed0fce569c8c846a19d6e2e9c82580ed00a61ec4761814b19de5b243504ec38f620e2c3d18cef0c453ade3f18ab2974f412c0768ba716853ad62369884982b01044218c149d4314ec216842b023a0a14018422393a6088a74cd43728693a5e92b853b116123161e78db911893a4615393d29d17021c92b836311624cec6aa4e7b8ed60c047d34e6f81021342732cae900a62af2731d0231c0e46643d343318dc60cc43a28eea806b00cc01a882893bb2a8455e8ae7159218b400189dc9cb7052cc1a4b81930a26344ad891f11f600a45c0867f0b523b0a72bc08720e5394e5628f831599392e0ac86b4868b2dc439b43398672278c50e83451475391e51083bf146d390e219842b027a461271fca8315562aa4557971b156138ee45984db9d2e355215ec2bd09b63cd271bc7cd20fd211e423964c9c672b0c56387b31591318e5198c6314592a165428aa486730ce4b558a2083fb010404f83e503f938ae92f8aa49c4f34ac5134e219e0227b270ac03d00762162709ce0b0dca018c5314e0b9f2a28b2702c8d302962342152c2b3054a2242631ca2318c628924cec54b0492258c4ce80390d0e1452701c17511da10ca6f8c7732f9921ee43d8df09bf70b6c1f484309bf333b44694df1983634949b642a987ce33dc69288d30d260aa40204c7998f227aa6f5ca8f151a59f46f74de1876a0edc1c793dc85eb00ac3f18fe905e60bd26eac3651e4d054635881510d5d22d647588b49b9b52645bc85612325130e45984c31161370e0418fb69b830034b7d4dbb829601fa6d1c2e51125368642d80f110c532ae46e8caa80fb01f40074d998ff2566a6c7cc3b2fdd362625c94649b0b1a4c9be4d7fa72a33b62b3807e85eb0bc417a95292651336e2168433054e0b9a637c35f27f530e60068eba85ff0bf476882ff1c2501d605a80b7008a01d2605d81b0e723aeca8b980897bf4c7c5e143438686347a37fc5e300da0d3437f8c4c97831cfc409975110c52ede37186e903c52d3697992331871115647e845516752c563d485610f592afe3d487af0a5e142a542c6291581087610e8a9893b32d3484f45e78af6179a2dbc6830b6d24b62d085e1223616e4917806b00c2448a3ffc827079623023fdca4519f22972396c8ed19d91cae3768ee28b3b11e42ce44dd892e11ac26e42b7808207d412c8845056d1246388870f038a2eda114c9fd101627da113c04103f65b8a0e4c2870391088e4208cdb23150736a808ae8818b2a542ef8a8280f3073403c93bb039a0c54062421d81e21aba062c21d093611240e683010802412c011808106c2088c4038841108a1cac3988041047608dc0b480c505ba2014abe85351786089c33c86d91ce1089e58387fa84470d8410e849b089200340e682230f5e274c58a8bc105ae0bc412f4223843a11243d789d305e23d9a10ec1cd00f2020401183010802412cbe7821d10861cec0f5800f0a0a112a10ec1cd00f2017404080230602100482597cf06c21ec411387330e7607bc0f58223001e0874020949713b20f7c1f585d7160e08a4396849115422a5c8428a5689232c1c11485bd092218cc5428ab884532afc55142278102008c180840120965f3c3cf844b277907361b08319039a05a411393eb0435089e0e6816902ea0d841808401124214bc18c819d20964cecabe808100461ec4113803f0ac6558c4b088a31259089e5a7836100822f7c16b842b11de01fc6c141cd86c20c0420089210a5e0c640ce904b267655f404080230f621ffc16b8229042a089c39a981b0196) (ReplayFast.packedGroup 6 0x14945c582790d4a16b47e4891b12c625444838931061601746d287c5239634543028aff113a17ac05786fb242237ea68ac39906fe586c14b908695ff0b5c85b92c915762e2c13c8399114e36b429285ad0d4a3f24302889d030e3a8c1cc92c905ae2aec85b8b8b04f2229c6d68525120e24c448d8963061616b46d291cb17ca2bfc4a886fb0ec21f1459d895500ba1bb47b68d151bf63fc41638ebf082e0ed40568ec89bf729d49598a6a95ff0b5c85b8abb171609e41cc88a71b5a149448d89510df6110c7d84abb868e29ba43dd2c1113920fe47292a915fd192e472884122910b5e96488e506520e6432582d7107e361443d8d3315762ac257fc8e522923494ac14abb80a62a9c1cc90e3114e36b485b8525120e24c4185891b12c644748e58be5122e2e2c965889d030e24043768aac90f7192c557483f8c962abc96488e525510b5e472832d06960d3450588a7107e36141f482d7086205d44fb92ad1c2d20fe313833511ca014c1818c1b1c2e290c83d911d2e51192e96488e506520e646d2883f065a0cd41a68a4d13f20f9c325483f80a60ca41cc8da5157a2e2c2b4c399216e229c31c8afe86534b24029839910b642dc45387b10a4a21ec2b487850f865bcc41f8b8b061636b44bd8029139e37ec1948abb152e16c4033900e86531f0c2928329157616c454b4dfba59242dc3d8887b0ad21e14b798dfb107f2384196834b14160b8c3ba9137112220fc02083eb22b137ee85b85ad0f860e6445385250d4a2e2c6d68fc915ff25ec55dc52507323804965889c911337ec6c2487b911221ec1cc88a7216e149442d834718ce22741858dad206246ac0c38917235a1bc43c6838114e3011c480488990f60e6445390b70a4a1ec496488e100a629c444e8abb1c0229e43d4824115fe22241be4aff87324b2447090b70f6221ec55d88a70a4a014c538889d1c0229e43d3889f1e42189c3498d85255a464c57f90089c031bcc3e192c2957720c441b93df14f121ee5378399114e42dc29292c90d4a0d1c633830b1b5a09e42d88fc92596245a35fce0115591ae635f86b890ef238443d4569a592014c1cc856925d65bcc55d8ad110ee32344548b8b142a18dc31c81ad122e4b2c2d9876f22464412975d2c9233b2384418914991a60fa48a44569a59223841cc83030ad2067418492eb10ef238443b834d02ea27da43bc34b066a0d345058a4b13ee0f9c5de4569a592238443b83eb07d201046c291370b1a20f4170841f111e1b7436f8bd10ee61c548ce9545088a15a243bd2c911c24bb40ff88d7107a010438888e110ee431a976d2c90d26361441f92ed0e294bbe590889ca5db014c8c987a7155d4bae41887a9138a4b5e3ba91dea5873b943c692c2a597181477b81852c354b2644f805307322d7c45352c58af6119a961cea3070130661cc834718ce46ac60c52c184f24f9c37d52bf88f65d5a72dd84d1cb54aee01980e09f9f1dbc8ef46fb8df63f3a959c4790bda17427b6c43b1ed94ac64758e9ca55f0b6c70152ab805e00ac33a52a788d6494c2e852a59906010294ec34b14354a66528833f14354a5ea7e8f190c454a463b380b8a5071dbc05c52818ae619ec35751dd81122ec277ec67f1df9468e5908ea6901b15cc4068f2685430afc89583b5101e09141504911922236aa542c6e51236245c4b18901087247743cd880f049125e61468a84813b06ac3b0834b013a468c13990952f89027648d891712f2243c04e83aea4df194407986910c3d49ae44085d0a457003491551778f8245da930c58f08ee139a698cd311415497e0c9803f23254966bba87e32db21c3c8c9847708da00fc0c9922aa493125c5a1524785de609c9de51c5a38a1ea20ddc1bb006149162e780851dc149062268fe8a3a7021c8e95235932e13cc9db522f82da3512915c7a90f5a1584285474b8e965c2a913c03f2a2d489601f803b00fe6162721cd55050a390a90ad54115bd48265458809151947feada8adca3f329145668f7d163d479e41787a8a3c3115c3825031875240c4184478fa0ee247c878878e9b8b37141c551d3a36a17428e5c07300025db28e4c77117b54716c2392db112547068d888b7176202248dfc5d3236b11cc9de51b18cde35545d881c5234f4ef48d2c4730e29468e3e48b2a8adb19ec315856d0d5d46866c297c10081465e31c8916a32b180c71c5191902a5dba489c8d1122636128c6c16d085924b6319892ca30f18cc0014e5786ca395a8c2c3c3300545fe44080d0a2a723b41719152a2ef1f0c67d8b911dce325a8b4cbd12399454e2ca92ea9b7b18e46de514d97a241ea89bc58d226d452e4708d472293361446851238d2a448a7c4cf8909e5451e2d0845d22a945163b781f10e6d450e5b88bd50e6d44e661786d6a26f238cb5f48599122379442c510591da2dc48a69104a2470fac9f2510596e2010416d8890836b06d426a50fd8be646ba87cc2e1006143ce6c288d6a1bb1db42c5888ea197238c41b9260854b4c3c1528cdc8d731ae42e584b92a2d431e0b69376a183204c42e9767194d42ee62f84bd035a1c1a80cc04920312f9e5f3882522090fe61fc88d2a14b1dc405c4451804e149428e84551e52114284ec45d0eb2177c44d8705166a06ac0d681a51dfe242c62f85250a3e170425b806d002942660958160a1131dac05c507f866a)) (q (ReplayFast.packedGroup 6 0x52bc6cc87e30e1e5b6492c95450703355445b432988d61742187d06505910b5e89286b084df0d8c701419f959a176c55240e194d2012451b40af815e18e431b891a815f229c45183a70f9e246a031c7fd0fe25a6a024c0af00922ad2027c5ed235d012602783990092229c18197871cf2018c0cf83f2809f0e6402488a70406013c55d8dac809f42dc1cc88a70a4a09bc13c89072582250402740498092101c1cc88a70886038432181071b5a067c1bf8a0b07620b8c57f8b8b1551038685b8399114e14941378279120e2504187806304064b04027c89d05ae013c000818506fa0e041e680e0809f09bc85b82790732229c292891b12c6245c4a78907128206c4643927f009e0384019812f15790c3e13790b70732229c292827918be110c02486a511da05d40cf92c1113a282c5de83b12e222fbc0c286051dfe3f22024c26f06520e6402489f90c0242dc45382d7069a31346d98be504f2149448389170ad23f22024c30f00c6080c02482d70732227c45389610b5a018c10190b70a4a09bc13c89ef156e0d346d98be5120e245c2b4c5691282253c64385b080930c3c03190b70f6209bc0ce92830e2201222d8c1b11b6a21d2024c5fd07320c3c45390b72de61e1402485b10c7a31344f845b1873227ac1a68be50ad1012618790b72de61e142fe806304060e64453852504de09e42d685b11c2e0c2c6d6890712364b044988963113a472c02485688b6316b418790b70f620e6445386272de644f43c28063250617f4171826f033a0d6c11b81e9008627b42b4d0b70732229c292826f04f20ca41a68db3120e246c7e491ad1282258c0d2927f1b6a0382187c5690d4a0e64453819f061e0fce6d683f2861f23b41968e17061e282a1f9c26f0732229c85b85252582227413c86a5061616c416b8fc8833f09bc85b82790732229c2928329191a067c1a58bef061636b48d68bdf0b620fca16bc26f216e09e41cc88a70a4a0b5c8cb45698d4a1e3429f826f06520e6485b88a70a4a09e443d8a970b5a273c4f785690c7246b448b81ab05ad273e13790b704f20e644538525069a36cc4e78fc8952f09bc85b82790732229c292889f1e460d346268db3152e273e7558bbe90f71ec494880b91bc65bca3c6c58d11da09bc0ce8399216e229c3d886271bca223c17088330ace5bcc396878d0e2e00c423b8dec8f1b1634476878d1bca1c5c170847b17a21cb4018478d8fe21ff45e8872c87e718147e4430f85c64fb4215426f87320c3c1848329216e229c292811107e61bdc43d826f120e46b44a08931069a22743c6837d070204bc02389cf01c12f7e85b889d033e1e34b88426f8732229c85b8fdf04de5fe431e85ad07621f0c13383f308860c2444f834b18ce282c3ba8aff183227c44fb8f2313ce4504a078bdf008130661d89785183229ba57fc34b14160cd468a426f87320c3c85b826f0702011c7ef812f07620fcc45381110f62110c184889f0696319c19a834d141601cc495893b01c217f45cd8aff1a2b291451d90751c2d2bfe57f89eb14da258460cc2e3171723b48284aff8eea1c3c560c47317c121ee1cc830f114e044485b83090b62012443d826f1fbe0e04097860501c224fc4978ac090f701242d881110a4a241c4988ac087e70e6418788a702220c241f985b1009221ec560c34d00e521ee1cc88a7216e1494057892b126224ec4838f5904de3f7c56b8381079a181407043f387320c241a6889d216e5bcc3c28399061e229c088852508860c2419480af060621ec56b91ad069657141378fdf141634fc1c08acf008e1bbc3768903120a2504498896307e6273e88e807290f70e644538111216e14947ac8edf120e246c4a0893112c6472c93f8633139d110e5588329873242dc4538da521c6149443d85ad158218e42218309061e241c48d893112c60ca2221cac1073202bc42d8da521c6229c85b85250c72246c4b18d1501ba18144a88907126221ec2d687c50606227437d82030c023f9c94e8ad70ec23ec418584431eda01748e592b31a2e2a4a560c87b0b5a0e6405788a7216e149487183031582080c1a58fe71b5a1a947e44ac1958242dc3e28399114e438c6d28afe90f721ec057885b216e1f1487183991b4a229c5608b8b154a180457fcaff020e586c68a8185220e257a57fd0b70f8a0e64453852521c63694483891b258225044a88963113a06c468a804f15fd2e2e56090b70f8a0e64453852521c63694918888b123624ec4ad89511a2a273c185834b0362000457fc1852cd1273e9188399114e42dc2d88067113a038409789ce95830e64057889f10b6229c31390b70a4a1ec48718da506060dcc184830f069a0444483891b128224c44b191cb0b62019c44e89cf07e64fe45609523227a2f821f9c3cb079a06341f949cfae222fbc95d818c90f70e64057885b114e42dc29290e31b4a447431c8aa5120e246c48b893112c6180416b8309061e0ca61a691ca85af0e644538639216e1494965887a815f0e6444f805306520b5c85b88a70a4a2aec5c5830b1b5a09e4483891b1282258c0578f21139e369468a804715fe038488e8a9495ff00cc1db8abda10e5c424e7cabd223a2a82057d2c906520b5c55d8399114e36b485b8525171609e401489cf122e1a942d68fc9015e29ec2b48c190fa902be1cc82d7114e4b2455d8dad216e) (ReplayFast.packedGroup 6 0x29bc72b83ff0772289cb478ab282c739b4135807f027e034a08ac65d010a385408a81630c3e418c03f43ff8cb60ffc80a88f50fe622da70ac35f1bb538063b68837054e4fa26fdd1911f393696a67858d245e01026d1c817161d366e00a890f124536666c88d949a8f34cc72d916a8da700fc01d807e82d705ac96f80cc8da31b443698e909943408462f4c399d624fa260cc6790c4239c24e6c14b25a1090e90682428fb3246c4e687d897e31ddc3378bb118312f0e0438b371aa920f601f883d1b4519ce0178672966f0d94a184b33839e352a3dec9ed14de3284541477d810e0d940e183188ae35fbcbab85710b2d1d46541875115591aee0f58c388d4300ac3be828316f90bae04482eb006118560e187771f71170e48f8b368ad3286c9c48a028a2f1dcc7dc44c79df228da260c08502410a3e7668a1084db1d1c1368811243222fa136ccb50e8e0a3c5cf8137161e204471c9813114a228c089826d0a2e2cea147c81110ca0a3c64844a19022419443243ef944642dc52a4387900e07544464369807e0d6c9f68bf08503069c1d4918284c3044c7e440b985e20a045a180f30172196c30f84a104c21fd445b40b981720a065a197b10a122f0c9a38257213d02e617b805324de0fbc05c80f302460a0433c8ab30ad2187a140c3692de60a021b4ce4729850a06b9c88bf2e06230c65b88a5074624545394221892e392205cc3ef01e60da405c861f0c4e196cb8040b986d20f7c1788b43001a03cc09f80b9252e174c2e58261071600ac13e9253018e10a205cc05316860da417b813f0cf20f7c079803b05e20fbc937803d06e6189c32d93470cba196430a838b050209f46a28429070e02e493a82211a4623bc95385971126201cb7b96c4870f189c2e1844b11de0e1c3eb84c7098238544494387865a101c2fd83672dee2b8c51a8c5b15aa0e1c95c87bd185102e609f8429065a014c0a48679017223bc35086bb2506174402e96f7146a624c56a46a18e721cd424b8445100e1744929836711ca22fc35040b9807a014c70a805311de02e44498597254e2dfcb7b9359223d0da61ef8b4301e614245e1934704ae0e2a10fc0cf019a087c1b446a195ca2b5c51b8a1b2e262baa1f7cb4307de1a84599913d04ae4d1a1f7c47307de03cc1788d4704c25d126a3d801211243ba130c00d0076098484f43ef81e6052cba2956d300202e40a580f32e8a351cab69801211217441f783df0c3e0bc40a3813d24de35bcb3585c31ade17ea6a3c0f307de0f7c0a5861f2e8a0bc42e285c9300202e43b48d47211200841b494969a8f03cc30f865d1a2b494c5a14d0f902a5eea66dc8a3207a32a63e187c118bd3056309860f1dee18bc48b4b078bce27b255bcd9b15391836107821104e254d227bc60d0c1633e427b4a5b95665eb451349dd857210aa4b0ced511452396c4b8ee914210fe641883f891af594456f48898ee230520bcc02b02f11fde58f8a5a8f23168473f44c3963e33e41e48ebd216243ac2a98f5f007201340258963113a357c1c1826d0f21000e01183630fee014c19480031952237c6fd84c3116205bc6cc40039a2a29043fb832900460d8c05384a51112239400183b107d20fac020831f039e4d3c8cf4003814e014c471885b12c22bc4216842b029e05a416d8041107a235c33c8ab30d622a640018ab691cb2bc402989dd11ca2c1a591c2a31a1d2c1e578805312c22c1c181840715662a545538aa90b76447494d810f11f24d5a472cb2312c22bc45838ab3114640d41ce87cb152a00a44c68da491130ca4011836302ea17cc472888900a6336c7488d99085a4aacac08d850db51fde1948d471482345401180a7094a2ad43fb958515e22a5455490b121d63d5448f8923161e261449b8a0b156631646d285a51ef2025c70e4da58b7242ac7b6852308c51fde68a8a410fee2ad40118da51e3a37d445682f10bfa43ac8588a5907922c7c75e8bc5100e24643d48941048236b26facee11f16387a6d2caaf0fee37d45208ab515623c4c6d24dfb91d213b470f84c297e7333c6ab8bf28fef351c3fb4d8b94161d845584d479a8e32a64758ca89a8f37ec1b18d8b0b2a0bc46a34dfb8d4a290468a82f11bf643ac1464dfb94b217f455a90b1079243ea6f6c3c91bc743ac87d4dad86fa0e0c0828fd49b4b0bc452c4ca980460d8c0ba8da4982f1684654488991ca05d44448c169b4b19ac6d24329a77a17c41944d15a94234526d2c8b11b3310cc1428cda9a8f17cc0ba88ed28b64abc2168d852ae2052c3514d17a77a0ca604383289a2b008c5054c9582ea43f2646cf1f0dbd003e0078120990f1d7c64a4c2583860d84171877505e608fc11b945305de3354ae7801f017e24a260ccfb90382355227fc08724ce006c1b2816b277a0bbc4cd80d0854f1db461682a71759097654a8629155103be39e870f15e5039612e825701de039427f803097df05a496f8b7e97bf1c4c2228b7a979b1f145614bbf8c8a3a025ded01b00312d6e476842f112e05b471846f58e8e2d6a331c6630de92e2e8d891be95ff1de42ca8d4317960b8c41e90c700812af6470914b1a8e20f48d04a9785c60d9c94f40e981d200c24f7c7751799273e9398be090f70b740f4964e90eb16c45f0478d8cfa58622f0c06d0bc230922d8c46b0b9515a631396f688871f6c8f343f3aeea)))) (q (q (q (ReplayFast.packedGroup 6 0x22523facc6314611eae49e80de8e4b2c74537468ba43a16e2339ca2300da27a2081c0470206037a2e4ca3d221a29aa2cdc6291975162e92991988b0b41dc6678b0e8ab7425438244a388c21c12213c2ab0d150ffe006849b28690b46223870e85332c1c541428d80ce2cc2141c91f195109f653d833b149909561b1919a845f24346218ab1156a2ab454192b1155220446858aa70cb63224643417b810a05ea100c301116d07b63368d550cb60954915417b86ce128a0a0c20119ce20d43d44139a6962b1204fc04914b102467048aef15e22be42eb809f012205ea08ac01b06ca370c72b409194820c0c19a81151556024450581410eb606ac02e918303da2acc80081390b9e33646aa866f1e962c946e68a591fce0e344868a6e83db012452c813903d311ac5a14091812204e207bcab315562ac45c38d77051a2a9a048ca41066a0454555827d03da2ac43a9844d0036029c0f485cf01ee2ab435f934b0e0a08bc3e2819d039e2acc6aa809106ce462213ec05d03d107b63bc844d14820cd408a8aab014e07b455686bf0e821c140ce81e90b9e0c1c313822f039e102416f8d55299508be19a87410e4a516418f83231b7215440998e89200d07b62e780f78c4e11d407b80311aaa07b207bc77100362904015827d05060d9c048ca6f08d6290411780f70122442c14c422f845e29ba14ccb4314b109f600d846b089a0cd408a8aab039e07ac13e8ab118f6109c557427d83de07ac3b8801b0662015c0208a6f25be0334117c14f168631ac52c41e9803611ac23a844d1552290419a8115155608bc0f48aad05322ac463d827d06162abc018830d033a0b442e483ff039e07ac213c31f06460ec40489637019a2fbc09f8a6f1b0642b455a43ff803608ec2048367050a29bc8fa838d15662964ace8dcc85a3173c770888115660e6417e8a58853329045548335022a08bc00d846b08ea09f401882df0532173c9df8880853311d4520833504fa00c40f48aad15520454117846b05321fd4ace8aa705a229bc64e910d15690cc624c858b09c90b4602b858b23790a663138303156619cc0298ab514b6229c5378399152e29640f58b4084fb02142e786270cde07b608e8ab31bb6229c1d1827c83d32aa419a8115045e11d40f481ed006202142e7866f023a2acc6ed91f504fb0d9c53741e995520cd408a8aab0e821b8c38c822f003611345588fd7007a14fc1858cd926a24d2c0ce87b10f8e1f1455988b70cde17246aa963703d2024485d8b3b120e0c847c0897728aa0eba117c44d15560cd439e87790ee242945588aad0d7e2a9c1858cd926a24d2c6bb9173033a1ec43e38ab3116e35540f48c0d122d07a61d0839714de29640f494868273290419a81151556174402e81410036172c708813909ce4a5429980310b3607b616f801b066a0c2c186819d254208e453781cf074649dc55982991569050668f8a0a8273290419a8115155604e43bc876d14160cc455641398e7a174402e85cb1552290419a811515561294558830b22e60c340ce81ad0356282c3b890a5155a2a9c07e8d771566355409c87b10fd634d45e08aaf1dca138a09ccab1060604e45a195ff14b258b44d641398ee22ab400d873d2f3207a4144822f04fa04e4a4b838a827304e40a080d283d3090412b8aaf0f663d3a08ac4791f661744708862700ba4c943b981e91561027e5788e0915f2175c04f82d1144e07b408a8773264904565058aab07fe310c08a8a6e87ff2acc1afc04901710d2e1d1830885a3175c68b41ed95e2382457c85d702f607b4555809f15e22be42eb8a0b069606ac168846b17c10b465aa85d083db3824558809f14162bc457c85d708f23ecc8e985d11c22189c513805d069607a6ade8bb12096576c559417b9a2e289a08acdf701730bdc52c409f95f212947048af10bae0d7c00d81150ef21dc43bb8ab1155a2aac05c8123292e027c63780d1039e07a4440843528b235444098815172902e60f68af10bae17440f68af9022a1ddc5558aa90ef22ac43b88aad0e7a0ffc05c8aa715e2382457785d7010e289c0bd82d11aee2aca168c01b06be172c3368d5505a221ec93542d195622a9c2528435084e0b445578b931a6a2e1471c85a9034a3a4c7b7417b80ba2aac5548ab1154e006c2528a6f02f60d1c58581811aee45cc55985cb0cda355417c89bd086a109c69a8fcb1782138c55782d18fd60b42271c8091c72604c796886517023dba213cab10f621ecc55782d1ad72137c24a93231af109f615c82d1050a010424a8e230ad615542ad886b0f564e820f6caf9022a1de4558877715560ffc05c8e0900360d7c57885d7089a11d4235803103da22040f481b3046a09f4142922b28f107b61af80d120e621ec4de411587fe2bc47048af90bae04540f643ff9c122be457885d7010a61e470a41ed80360d7c213804103da0a0c018847509ce14cc2e541159c122be400d835f15e2175ca4b809f01c631bc0688aad264a073c0f48aab110211ac8a784e28173382457c801b06be2bc42eb8115214a0ffc21380b90082027c585442780360d7c2138031252a11ac14181e9137a45fa141c23b050608f2213c4750b0a139a1ffc1ed047a0b449a3887481732be485285d715e2382408a801b06be02e4020842702f502e62eb8af91c12006c0298ab515e2045405c816914b2) (ReplayFast.packedGroup 6 0x29ca277c4650b0913ae27784eb165d01ce42d81ad034a06ac2b480731f4e12045d58ab480e701cc44e86e315be562c5d540738b423bdc2d385a912d223f44818931104a29a453f838d24ca0c2c0ad815900e5209633e8bab117e562c41285851fba294a7d3cd3f156a19f45d58ccf117e57243728821113a3bdc4918db514b115a62b48a048b6335542d84f97868e42ca144c2df05113e0640797ba9eeb06ac85091ed0612043c25e4dfb858e1d1cbb88417148605647338dfa9917322c2dc4f4f8af61bd27a3c3a3068e313c45286430c821f0c7ae8b3b24960f047644f3d8fb61ea4a2b87a71bae5102796c1e10312001463a464f8afe1abc725864e9e47493c9bd4269877246dc2078b3b04d20df2261cbc5098600047af4f21877246e45fb4f1d8ec2084a77cc89b214d3b1e1258dac9bc31ba413b94e88bd30b1c2f4815b20523b1c6f0886b2f921ada774cd9308c13b565a1847327363eb2766ce9d115a3b32769c8b71d9b1ea412b8d5483074b040c14ec9922a1a0458740358d0600d445f4ebf83563dc2748c3e11b05245648a88be9d131ec46434e819cce3ef2591c42d085223a45914e79a30236b2060c8df238603024ecc8df07c25ff446989d919d932be39187270dda123a488c45d0bca1b8c3a0857b195e4d2c0d581ad034a244425b86ff1e1e50ba738c8df172d329eac882c889b7237c26d925697af0a6c5fc49c78be216c2455c3a90f9a22aa409c813194d1f561e78bd685af09ec4b889a1138e0eb4012810f02161f542e0845d05ad39ae3e1902e9caf3c5c7f14e379eb206ac62f805f212a512a70fd6e304d50cae1f388df0656052460d464d868e3d02228c3472166177c22e909d1e1a16f4686806708a2193270bd6f3243538062d1890088cf1d342334c238bd6308a6efc01300e902a62f79244808b0cbc209830b1a2e02a4022815f08aa25122d8c5b11c2d35be2ca88e11c0133962d895fc86270ecc18946c591221b1444943138726352c735837d039e0c4a4f7c2e313dd1b1e2ca8773111d03a63a7944f0dd62f9c6978b9119f604dc5fc40e584b6095c072804109f64c8407441ff91da163402081ff07d20b6c3634cd385c60d842154bb39b4a05cc6e54161824e058255cc087166e4f3a514cbb32bf923de0ba85ef19ca42041948020919741ac769487182161ada398c6e317ce3f8a08ac0230be204548934305860a229236fc2e31c0519d66c288f68b3b48f418f4555821e435a264c777264910268058fe086731bf444e42179572014c56b40cd86ce01dc06540c78ed2334c2a287691cb6085c94983f507d604f446582b5106e0ec40638f7506d603340e793f327ae132426286de819b0ce418f8a3f143a278c51d95371471031e3b4821725260fd41f5813d028e0ec406680c70b390ba65518c4f14d9031e00d83f5018e06dc71b40cd906e1da494983eb00a6396c4658147027a006c06683f510960ad4bf185550e6210241748710819b15143b4978d0be64984066811f209e19d22cecaf700361da406685550e2612ec9f981cf1bbd15560ce821f94b24e2c51342178ed21ccc24b93bd28561da439993cb26e6051c09e83eb0a8a155400d849703d61da4aff80cb043e085c25d87128aab0fd41f58e5b076215548668f748aab0fac1fa8053152a2acc86994d70092447451445458aaa1da45f18e1f10e2412c3f187b10b3a1512438cd6f168615563b484791c3e21c438984970aaa08649f94d6f9c3e11e4684859d0ed22f8c6b7887126864a2c71bc0e3310508962168225085d21c63b48be31c3e1ff43f6859d0f6221c424b8545abf615149454ddf863e2902438ce1f0ed211e43898be303f24fcc4388dde899719e47389347099538c65b8930e9c3f1da49238e1e8aab507423c876917c6026c3eb85552f2d387e3b484790e260654768408d86c202320dbc1b70ed64b5270ec82f1125385e2e585cf08ea585220cc01b047210640f58041110205aa70acf8f1eaa2fe25f9cf8f17e538467a3877d275d37e64178221277937ce171842b1752477c09e8b7087b300e41ec4dcda70236126e1c62d19bd138eab68b588687117c22b834303020a321eece3907ba13bc2714d799aae1abc45188a71f86147c9ab4c1b9bf2306a6b4c93d0205354e68e8837175a45142b192f8854b1d9c79888370549351629191ac9a6b077c1dd831e9a2f0ef4093841299b3217c8c88a43882204a420b4183a45a1c8c48b8183220d02ce7cb80b2817716342c988ed29822ea409e817317aa02ea400c3eb0f491fde3198a94888f0d5479e408d85e2070c7d382ef0e261ec49de945308da11cc8ea8447088a023400f91d72e7a08fc31182010e660b8c40088071082290c3fb8e2b11822a92521ca4f14ce2c7c57547f79aa647f43fb8a4293830cec18591151a5a37cc48b8045138132ee19d83bf23722fea635cef70c25318e1708d44988b009c2b68f2d0f8e15e4315886b0d5e1adc149867f02b635a25f7c77308f217b42ca8bc109ce070400e4bc18bda2f447d94b9595ba35b45624b879f164044bba4b81913652d42dc85bb1eda116414686f30dde2b625a0c2e32f252cc694481d109852216214888508592c2e3a0920d22262e12583c64118892bbe83b8465123d26b6518806d13ed25dec0e925c858b0b1471b487b808a0c8241ac7a925b6)) (q (ReplayFast.packedGroup 6 0x18bc2f28cf487f30c7c0ee911307f10ede1db80db06fd2076375912b28991fc6375881d1731145e157826483e7145c5af81f28a2f2fbc5e087f10a2d38c631985a12451220638787150eee2712128c57b0bca3e744318869057e220424586b50cfe248c4878e3104a2056c80b97949c631adc9278e138c5e4582440c57b10d20afcac88f9d0bca12d4258901722122fb435b867f0cf618bc59e46b58af61ad476b825088330c0c1a695dd009227ea143cbd51c6106ce432851f10d105ae5e984990036165426e82df08320a1c0d98893110205ac5b8430f8ca2187215ec2c305790b3e18782ce990b1d146424e118dee384a6f9d3ad278d30ae3b78c2a960b168458249af9c1226ba60dc76b18352f763328bdc9b1300acafa4d5391b6354a136c7b504d90ffe42583fe84174f2c1054aa791be3a5a351c02b300d17f62fe86a28ce317f4338400b8bfa002a07cc5fd01f102962fe80a48a1f17f4287450b8bfa142a34dc5fd0d35188e3118aa68c3f187c5534d33aa0a2a9a3b1cf25154d140e2818aa68cb31964553465d8cba2a9a330c661154d186630c8aa681cf039c55340ed81da2a9a079c0f3154d196e32d8aa689fb13f4553465f8cbe2a9a348c691154d1a363468aa68caf195c55346558caa2a9a329c653154d19463288aa68a0f141c55344f989f22a9a284c509154d14062808aa6857b1d8c15e47bd86ee1ef2642c005206d0cd619a90b098570d846f94b638c662d8a5b2c03f16c908ae9d7822a984718b45da4c1b85de3842608c39b2f352ffe1f38c1a97bb22b47214ba586e65a5235cc5590d7107f61ae81fc8f17178c3c54327888a0c9a5b7ce591909186e3ba861a888f1d94223435586aa308a1ffc03f07fd13fe2f984fe8fa71d943e9420b83aa3a6202bc77100ad02f61b080bc818f082c06348f786c623da0bdc5f102f50cc63b6833095ff238c57f4b6b907243725afc5f117fd2ce63b48eb4957f237c74542a991ba0aa2105c771041525de2f68b6a92671ddcbc7492186c2248204dc769013520c62f78ba481871dac061482b906e4c3a37dc2790df520063f3959a8f4b002455a46d3888a3622349c46d167118965b891628c43337c5f686430c82438c667812b1f7d187630e8aa68aa3188455344038c4a2a9a189c7470e45065ea008ae6815f224c44782db11e5014e11c8367003d00ce9258ccf123d00260cb8403062600cc004805310b62d7c5598aab155a014c55388bb0f0a1b8c45383a7074a228c64d80af0f9e0bbc4ea891714820cec3a0889d1a6a3bdc0ee8d811aa21544415432594ce53c456a4197864a065c41892491c910c961928831032e49a48b680fb05561dbc82c918b05ee07ea155c9770e65065e19280fb10621ea420183130066002402986931ece0aac0cb802f26463c543b781fb05de101c3698a6715aa28646fb8a348da7014c55390d3173629749648a2a8d270c9407d8c110b8f41648c5441da43635b452e43f9913a1cac5a885a911f6425a1facd6d15510c9602983130f62100c5598b5f114500ce2018a6f24c60c4c5548a6f14b207dc418912f0012014c55388bb0f0a216c1fa85a90b4e29045598aad15561d046b6903d17361f3c13d8c5f167624cc4e888fb03ba36045ee855128aa20ac192831f00660d0404b43f583ee002406941f791c60c4c41881f716de4ee403f4313a33a29bc418800907f223848ce85c707ea2af45d686930626299c52783b308390c4e41883f5157a0c4c1fc8a4086272384879833b06262962349c8e121e62b745248a7714c20cec18945c791c228321facabd07ea20c4470919d07f254cc55682ad80a634cc0a58d8517aa0ab48c5920b08922afa1fac00911c246741d883f529c6283420e42fb8ef20bea20ec053083a2a9a293ca41067629ba20ec41d1cfe2aaa20ecab314b229bc1c988a70c0a0dfa1fac83111c21a4c46840e593e6291c9988a1081a71afc44e40099062002447091490012238441887db1f861e9c02986c71faa0fe455e80d30eea3b8a004c0091f86096c41887db0f4e03941fa80410a0a2d0a072c0091f8620c43ed92690f4e039420e8fa10e2a1dd4178960a883b00243ed97231685002600486d310621f6c3d38fc300a6034c3b38775083a1e9489783b11855107641887db0f4e014c7e1841d03261c5406997230eea1d9c0048be12e1d10764188fc30da60ab446c40d38fb6034a004c8310fb61e9c7e1805300121dcc069c71124be3e82004c8310fb61e9c7e18dd70012224c15181930e21002641887db0f4e375c3698fc30eea00847eb87a511c644bcae588010a4e107444a819304be107c38a800901a655142e380ca9faf20c43ed87a71bae3f0ca2088db2b42014c5af46d390621f6c3d38fc300a6157c3699193247d3f560fc876712ed3f0e3ed959282c7006c0b143f991c20fe27decd8526d13eee69e8797142a2b448508a308ad35bcc2b449d78b722a5233ad16b0cea360a1f6c9d71055019612d83ed00c9244e41b89129f7317c49924fb3a36222ca663c629198d3ec6b3d8aaa97cb0c244288be518da069459745b78d0216da634cc69151d1a6634c884684a305641284c15982a18ac3074f39a19e10545e290771f75092679c82488ea31d445054fa79b020f72640ca6d0c5229ca52dc53b1901209652d8a6e8ad335b44528a2b0746) (ReplayFast.packedGroup 6 0x1f2464486270cb6431c86a90dd14c5437e7458380a1bb0c2c1cb84bd1b6a41ac861891ea1ab43345638ae10f6222dc17b86270cb63554525867d04ce3a2c56887c7061622fc42e86b32062042c59d50cd958e2b843d88a15116e189c32d8d550cfa099c66f9619151a15145688d1f218f2b1c33e8ae10f8e4e7445f881910ba045c359810902522cf285bc67f161d27061a3910f138127261bf8a58822f045c461479f88d61f5a269c65b09773b8481b84de822f2eac32d86790c3a187c08b8f5103eb196c7708f8b1391045e32d88b70c3e187485b8ee10fd6141c284879f01ce045c3b18aed0082174c25d84d329b207d439b50b789d25bc42a28aab156260cc55747e18a0e18720aac77502a9107e0b9841f2f511b3e7f882e10fc21b3c2194237846a08dc3bc801ea1675b646e68318a14f070c8d350a58c46579c30e509f9dca18dc2d48605122e240412383829ca303b48448e511a65425e83c87a6a11314243d35087962a186212cc54b0a024ca4311861d028a096230cc25729325cfc30c838a8e93141cb9f47238c7e18ec86f44898c76405c2e041df9b021c8c39081df08d103663a480db01b2037459d89172322360448086ed09121c825d3d223174d133e16e8257099d41ee0ba8e812e7e4354839c1751fe241cc2808077006141cea9380410d221872740c5070d463a02831c0370d11413e3d390378a122d0a6d1c8191b4540c69118db71b4622fa817d2231b6e22fc40b8fec8a97210c2a550298cf21872028c1750be601426f0cfed249d376e3d3983d0a0200c26a0ce971a924002653c57b194e446265cc8bf19721aba5bfc7011bc21c1a402c3cf07a23efa182c3050e0d0b2640c82c88d2705bc33080768b1f006c0ba85f31a8247bca4b81490b1e4354abe458f8db2163c86a880480ef03b417e812100ee1424311452b84e636541678c8f08b6259c374852b0e0d06de2bd8c8710d6206467186430c82365413988a480a3006c6ed8b7f036e014424b8692a0371ff40b78884a02b039c30f45358a6a16627e5c0ed0c3d3a067f88d738a0e328e346861c88530ec42bd85e50eb2101c5f88cdf17da053c086812908520ae443588690f921f1c40c8e8097e31a0c34088bd10d256448328d67059d2e5607684c09607140430e45a5a18636d48358fec8ad7202c432454f90221d1c390889d199a168c2d2854f0d062d7a2a5c5070f4d0f76658934b034a06b47e583dc89bf03b431144cb86061514203891d09963f9c5578ab5111a2304b0c8aad156204dc375874713722f9c14d8bf906361d2a265c4cb137620f2265c91d003a101c2a28479099617b4992873d155e2ab4375854b0e42121c26f856b10c62ba450b908f01d1132e5578aad0996152e40d8ca289970c0c7f38ab50dd633ecb7898130f2a132c5588137052e152c133831317f20774124491d9ae62e545f8928b08f21ddc389819d1606017448e4d73a01e1ddc23c8b0319e340445134b958a8a2e5455a8ab3155a2ac41368aae8997132cb0c4b959a6e2acc5ca9397155e2ac441e919511452e562a28ad915b61ed45ca8d7319e140461a689eca01f1ddc7dc4ca3a42a2ba2394d2130ed6545c387434f8caa1872103c627194619520c4c0370dd6153c2a58c970e521e747e2818907260ee40f0834f040e1042805c77505b22242800cd330c3d3fc6329865700611596272856523d1374e00f8dd300613f860b68b709faf07c48b74fd591da16342b0872d28fd27be47689ee9f871d9c8824de58ca6195c87c8de4867b004c19e82109bcb23b46f288992e7e5c927dac8ed0d2205b469c4ecf8b1a1a3436e46f186da10b2159c6f1056533ae32a88b6987756ac02048c791da0b8c917485981ce1542429c4491f6920ee33c861e85671bcc146424586fe0df406d80d90f12091462f88c70d0a247a11cc8ed16821dd417192d7003e216415982388e23337439b4215a8ae1dd417192bf0e1d06463508893042a06421ffc76b24261c3c2228be081f334dc337866d16860ffc8d2847329c6143c4e2838b19d603e40a288d88aaf13443b38f31105620dc38781bd285207ec0fc85573096224c25c8ece8a6f1c4438785370ce200ac0ca81c6819b11b4047816f019913560f8885280a70b8c02984d48da71dac41d81ef05b21cdc44986d30e1d0abe3ba889910b2224415a82af071603b461d861a87131c4438a83890eee55142014f2586460ccc04b4eb58ece3a6674b8b4284930a5c1244e9788e61c3a745c76b2fa539666568b909c2719847094e4b8cfa35e2721c4e90c3938c6460882316d1384e32f803096d3492c3a2cbc5161d10fe58789990dca2da463a8005087e325c394874523c5373630e95ef0c452e7678c8d3b2d5e187a425cef7122d20f65ce8ab08aaf212c2ab81f88ef7238487947658ef6285c3b28a8e8aaf158c2ab93e510792e765ce8aae99eb2ac4649caaf0f662aaa62ecc5d154120f626887672f9620f25f7c7c5051f0a3c53a4bc18726228453d8ce314e92e66c32867491ab373446a47e98cf238c2156c84111ba500c156916a8d6b109c0fd87a90f5e00343f4855f0a1511863158e1282a715ec2f28bed0d6a392c0a9846096bf123c4c8899511fa076c4844461923e12f464943f9863a22742d485a10e561d0418f81dd11f626141fc8b850e0a1f1c25e846102b2))) (q (q (ReplayFast.packedGroup 6 0x34045865b01ae17ec27a800b0b8a174c22690231e3218740a2867900fe33b4a978e2f1186158c8a295d71fce384496388e50e09171604287f3218d022e2f4808b156a196c0069123100e3b32045cab50bd2196c6aa82670c4e00340058371014e0bdc57c9387224622f414f97030b921c042e288211f1e3b5c358808b161d171657c92e9270e448c45e85c90b8a1c047c78ed70d62102c0858e868e0329cc5fd8a448bd313d466885e88dab140431186c19ca203cc6e745e9956a17a434cc2f7001a4e1c89188bd0cdf29bc5fd8a408b9317245434609810a33922f4c00d0a1e33922e2c8c3061632da2d8c5fb1e5e162e78c85ca8a1f03b478c942289eb003455a88f509ea3a7472a44f5801a23d455a8e9d05ee21f222ace9d07f900369b8800c84bf2b042e941f594de296455692431a0d01165378a591e960e341dc889d0c122722006c4f5001a011433285ed10e9003622a8ab5001a19947c58e54814b201c898400d8cca00342f785cb089a4914a3d400d8a1e11540fa828b0cca3a7477088b7005a03fc01587b10b1601742e985cf265a1b540068121014a00ec091825f30d6201c8988a7f15d22a4c0bf886310ca15dc8b0458b88aa002c1b7ca27202229bc76d8a5883eb199474e858b204607d41b7458b9b9a187436085ce8ac31e8412d958e8abf2e7c556450f973a115617b8045a6e20112054c00b144d011605480450bde19942e780850fe6463a054c299015201121fcd0250c3902a633280a8808b199484983f91712002c14c83f90bda11bc33286a508aa12045588aab13da1d4c5138a6f148229647cb8c89071a31b402244559dc20bf401585b087f3199484983f888932c5428543f9853219947c5828b00160a641fc86651dc222dc3d88ab501fe5b3455589ed1562230c4608a2714de29043438da31f2e34b4049845487fb35642c543f98cca0a647c582990cca22cc77083f9156a38bc33c861f03ea18721fcc4df01da408c1b7d4070c3d0ca630f8f19280d0a665c58a6e849309245b9425395863a9c5634241959a0ee452e41a98f7e06a2115cae9077229920f6d675156905fe9ce8ab481af2cdc2e7400b81ae0ca4177829907f23a7445686650cde05fc6aa865b0c4e035c86681ed05e24ef421a800b07fa3824051936f0d32290499a87a7048209fc129850508920c64020836f024631845548ab1155a29bc9408a591a960ecc63f8b1300960e0a0f6c29907f23a7445681ed0cca19bc0bf91b10cda196c06b90cd060601742e295f70a1e4dbcb5c855f05e2002c70480a315562aa45588aad14b21a6437187a70892388c008822b1aa229ba2afc841092e137499a873b0ee2109a287c29907f23a7445681ed07fa57da243ca7715b62b145308a130bd227d2225c50b0f5d0fe614c8ee10112442406b429985de0fe414c91c126de035c884866d05e24ef4235850f08961f5c2438af31562157c556450f8a1e34da2afcce1155d0fe6177829926e20fe46aa82670cda47049b78d3701ae12942d68a410abe34f45798aab155229bc55796ff0e022ac45568d0f10123e9a2afcd3705e657dc178850f0f3d0fe645b82ef219a0fe42af82f12ccd157e14c8d3701ae0bc49de879f0a5e143e287855f0ac25b2a1fcc29926e2035c8e08a4126de34dc86683f90ee24ef43cf98550a5e143a1fccd37060634f45798aab155229bc55782f115622ab452c83f913710a6606b83292226035c14c90fd135d448e45f911f8cfa2aa2889c0d7053244262e9846b27793c663118f190c3d43f633285ed0b9d4356589831e85330a644d7808905323392727d677270d21f643e8a6e99cb435445b4b9d9caa2ad259bcdcd173a172a14cc0d70cca088e2f6910919c9035e86680d71aaa46c487e87eb04464dbc14c808705de2cdc3c182f1220e599a1fec6650cb61a6c6aa866f1d3a23d4727817f05e2028c1fe800b0299393e6e78e4f266a1414afc50fd81ae46c4111936f0532021c6aa8b370cca2aa45578aab150629bc5588a0b0f663ae26a8cd4b07f30fe463f42998446035c9b786650c4e2ac4554829914dd088e06b865b0cca0bbc1788222935f196c31383708a272c4c6a84371955226bc138c67d1569088e2408139a70e2ad206bc0d726e255d409c8f8b116e1ec406b844d06e23e2c45b9199088a408c178822281af0bbc09c8f8b116e3a743ee88f51dc202243d8802b01fe00b486683032212173c2e9932d0daa1b0481181210c3a0bc406b844d0516120455880a50076097cc3588071bd2290443288630e0e167418f82710e020814a74889b0a2614743084bbb8b3a3bda09cc13926de47049b88bbb28f543be0ce8d3d290106a60d4870282730bbc09c4ca3955e2ac490b8a588a07140c6514139827229bc3358b8b956a21f65578a41241e2ac2437d1dd171504e687788b70f6204e456b8a9315ca2eec8064139a1de22dc45988f50fe6022493d886f10fa1ec4aba90fd089a408c09c9113223e40a4a97511f89022eac72981b8a227137c33e95e4827304e456150ef9f6643bc47a5109801a4ef2883c0fb10820aaa87ec0870ba646642228732a1df1fb48d888b6a1ab22cc3f988f4a19b0bbc29348b589fa57da331c1750bde198a3e4c7b10f92199445a47c998861ec456387c9111a342c863c65b116d1f2662190cd158e2b843d890df15a2) (ReplayFast.packedGroup 6 0x2a49b7807b123a151417b8a4114162abc55694b1156101ee019800b015201ec07c884105fd03e65bc8d551f1501ee54180f901524dbc165874d00f50b2e01980a901f20dbc16588b71aaa099c313936f1a6e17940d18aad15622abc3db90c104a10b2e9b7837307ba1ec45458a8f151a4a8c90486eb0dea15e438e82cb13710f763d8936f03472ab45588f4f155d03e6054800b006603e40198e3b001a068a17fd36f1f160f743c082fe87bb1f8c69b8d550cda095c35192e5162a11cc28542cb8f622ec43cb80ff1ff10936681967e81f30bdc5a18473116e340c07c41a3915a3b545d841918ed61aea054ca6f006613d43f69457081a02a401984f50fda216c0c8800b001a4ba42d683dd081e2b345498a692a722b7c3a6838d04061dd46a4830b1d2e010c3958c6702a60674bba8ae5172620743f88923007224bc480896b049a068c1658416881f0034727440d87ba13d40c8803306de09c42068ab50fda0112206caad155e35f455a4409a22a0b2a1eec03307ba13d20c8c00b001a00cc2a284f50fda22e47f7819d015210241ee8c670ece29a452e867d117e201c39a87331d620642204c0330ece1fb474c43dd8fda431a1dac15b0bce118420b415381b65e2a07ec3b520f901ce47e88fb1bf65f82019caab14de03f418d80730016003497481530066289c69b84090f0a0024579840d081e1afc1ee440f82a62962206ca5d158a2b247cb838d1bee319c371872b2ee222740d285a91dee23f44af895524fe078406d919128b1102669e8aa914b20f76513838d1bfa34dc2d6889d1f2e319c18585a90b4e069477b8903126209344b4805d071a3d149328413076a248c2b9867b0d66102431385d70b9d03f607e8a6e849b056480c40fd82a6002c0398033144e34dc126878500122ac452c838d18ce034c0d28ef7155a29044af80fd07664232126c00b0066289c0a9800d25d234dc9b7824c80e701cc555419b920a2492039c03300e6002c0068153033629bc4208a270b5e29646fb8a0b028b0514abc42a180122ac20cdca6f0016054c019819b1a6e169c2d4871925d2289c52c8a41071a319c6fb8d4b034a0a820cdc0730016054c0199799001a4ba45138aa914de02440048ab10336010c1ee419b908234dc0cd94bb266a1ebc016855d0a150f7644e86e71dbe1d4c7cb87851a6e16b484a89051256258c52c838d1bfa49fc1858ea3188a420a150d12b222d01ce55583dd0016054c0198a2700e6354c537988714b101ce005800d02a600cc5138d3725d229bc5548a5915623d2c5578c671e8a0e3444e82a1101a01ca1eec00b0066289c00692e902a634dc1e2824d15550f1646d8bad1a3a32646dd424d94de2aa452c8ab1155e29044068f4504990eee8c58841078907d61ee8a8a82a7054c252803326de002c5138d37001a16b4974809107762aa45378aab077a07d455686bf26de2ac42528d370b5a0dc43a98f971a6a2274395840d0c5618bc3018605122e30544c481a51dd21c12206c6b10d5e4a04c4441f5a49207d21decab115563d2c557947b113a32c47728ee90b52069474941f5a44a34dc0fa82f71082462c63086b48777003400592e902a600cc9b78a271a6e19e45378ab1155219fc33d8aab094a34dc1dd8aad0d7e0ef41b8440b95561d4c5578c9307b90ef63a9872b113a16a45af8512877734dc0fa824d06e30bdc52041f59b0607d45a1424d95561d4c7a58aaf192622746588ee5217e16a40d28b1083eb1e7c28294e282a729bc55582f7001a00cc005936f25d20a2c0fa8aa915f20dcc5138d370b5a09345418ab10f7a290476b8cdf0af62fb47cb80a7077a0eec1fb862f081610340a98c5f122e0c2c434854d12763bdc0818612849b4dbc69b85ad15062ac45208ed719be2fb44e08627081e22dc3d892d883eb002c974803326de0a2c1b98a271a6e19e4558836f0cfe19ec5418aab1f2e07d435f8aad04a2201c8c8950d102a44d44ae892314820934395889d0b523bdc589911083eb2ac4541857b155619e414582f7148207d41d88d8306e223620fad10f03e90dc655788071e4d07d65558f9706e634dc8d481cf06e207d46c1437195562abca3d8c931d4e116c2ce85a915090dbe0068aa883eb2d0c8c5849b29c500ce55a800d0066393c00580330cb607d473b42418a121e7a0fac679144e29bc52c861f0772239a019c0331569011645f88071da500ce34c800d06de07d412082f7001a024402284a5117e5c0c405882114de196c00685ad113e2fec01989a11356193c7ed814f02b633945ca89e286df196c74e8cd111e9090600682f70e0107d632d86790c3e03b4672414585f2273a045d0231b9901fe5618759150d01ce49181a51ded0116005800d09ea022c03f8045146e29fcb488a6915ae2b341c680730611011627a80450fba01fc045800d15f2002c9748a2722464e1cb3e95d7053e22f40fa8ed700e60c24186810f116e189c6aa8f551f1e099c59e404580fe022c0068af9001616b49748a27008a448c9c38aaf199e2084b3e95d70eb21b9442881450c4e0dc405381f51dae3e3c1fb8c0d124507d61208a72828b022c006800b00fe2abc51393872bae59f43729123100e011471781f509ea05143ac85d3089a1c140d5916314150516045800d00160174304836e80ff051403f8ab4828b196c66884f480ff)) (q (ReplayFast.packedGroup 6 0x22cc3308e9a89630034554449b94da176c5394493892631ea0d6c1ad1739124e86d9832891b28c46cf8a2a89172c3c7b28f79251d121e1ec8ac6835b0dcc00688f5156a02441a781ad0b4222cc17886270b76448c513938714de3df445e8b4700de0f0c7aa85850f561e1a0d6c00d11ea41b400688f511621ec417881ac88c30e348468c6688a3214462f44258b4218d48644415a0ee10368589362849306e45e28a6f08de092462382932162104450e838d14710d1e54f86e515350b4636e8299ae9e187a102c0f30d22187a006c66b0019079e51e8759148d04b6530908f145d003655a8205001a0a640f3812d15620b44b3b855e85a31f8c3b488c92eea11dc23696d9303a142a096c205025a0a620f3c2050532003425286a5025a0d1c4038ab114de079c3bb8b86853329bc14c8ca283cf362c0f38a0a85330bdc102800d053210341688a7f14a2103c3b487772d51103e53483f32eea1c7c51b42d1881a120410282990fc600340dc88070f4e1ea409694d90ed25dd46e882d1032600fc285440d881a2ad21a3cb79068d10365378299081a2ac452090f71559103610287e3001a5c9c4644351826e2f5a1a1c15f24a10bb620a924d0825081655a820522622aac53793a5100e0814006800b15622a5417683510676282c8e48a4085db29641dc8819102e201c35282ed1b460a8412885e309863ce452082c72392282a176ca590772092409591c91a610b2e0d982ec840b29bc55582f1069e103455882cb144e2aec3a988c11f8e41541e183bf040a2ab435f945917ce478c0d583431fa108167cb82050b424e745878b831f0a3d047b0806716761bf431885be881b2ac4165800d05e20d3c5558811155a1d4c40c88171022201c10285a120ee368c01c8959144e2aec76f840d141606ac7b08f8523c223f2206c2032392078c93b8a4087bb6094b1942cb80160b2c57291a315ad0b2e1658e5487b3415401942cb85e233d40d6c373156a2abc5588aab1e96289c3a981ac840b195410282cb0d221a34020825b206e1eba1dac33b1a95003655a800d14dd0dbe37b8785089a113c7f489a7033a00040c58f2486a729641df8370801b00341df83b9035d0b2e422884304fe0b2a1a7c00b152909fe3488040835f02e4520400d801a002c0d788c10fc6201c3d487a72a8a3fa413f83478cd23e2a0d7c1af11810bb6834886885972114421804101e635c42a842a18d4a43ea128c5a10486123426c84130c6a04242dd42438b42117c82f41af95562ac4145800b152a06bc12182f714b22fdc0988cc10881090e0d7800b018a206440b88110d4a368c491890f1326090c1a88353068e0054128845d096e12cc42e8b350dce124a128c2ef1445090e0628243150506be00586a5049206bc555424994820cec87541af818a206440b8da3150606bc121c45d123e43ec2d08eeb2656458459d90bb097a10443aa8b7e840b19541a7850903db0bf4800412d8fc633aa006caaf156a00345588a6f03da37ba025c04b025a1e620d6cb2b035a069401941e7858e4e7445f868703663e747e385c2801b2ad40068ab100e71d7c541400d80160bc40068a27152a2ac40bf8a6f15062abc7758072801b2abc0068ab10caa054e65a8679023222da039ccb51bde04dc405807282333f2c5d8400d86e61a94005889f05e26124555800d01532a542d0807b9e962272006c28b0fea00343728a79151a2a7c326845080e73f1c326871d167900360068c6905da3172006c28b0e0606b40d2800d00662a3459a8a9e806732d46f7880b243204dc124400d82322a82005ca6f001602a451388bb001a4ba4019807b02a611e42a28cfd00e61f8c7f48cbf110203bc0ce87a9100e211c0918c6714c229745328a03058e60447ce820d0ae6075c0ec83d9048501ce019800b001a4ba40548d37144e01ec0a98cfd15622aa448e854508f21bdc52c838d18ce0c2c02e85d10be237cc77281e710121d1c4dc86eb17261c7489685a900e5079e5098761090d054e03d800b0152289c00692e9006608141b7825103ce38640048d37012229641c68c6702a603f40ce97751fd21e042268203150634dc2bd84b709622ab424583b51b3509d642087a901f6441c82c876b2316271417f842684bf1574a1a4251840a0a840544205815200340f38aa9040a38645418aad1a6e344c1284205815200cc67e8ab083cf0814019807b0016289c974825f0e321bdc0f38be108e62d641c68a5883cf2964520838d18ce0ecc18f8c3703cd097e1028033015201ec0058a27001a4ba412f8be108e633f478d8b5884bf0f145584205806609d403d800b001a4ba410287f91aaa2ec4165825f17c202142fd8fac85972a0c3d88c871d72201c52c8a0b14822ccca15420580661fe46aa87ed0e3201ec0058a2725d21bdc5328861201211cc5f094e7149a15d41be91a9250a08144a94275815200341658275193a2b2213ac07b001a297400580330e32289c97486f718ce067413a82ffa34a2f82165c00b144e01ec0068a5d071a00cc38c92e90dee1fe43f68d5515920c2c02e8c6704be09d652e838d0c2e09d4212407b801602a400692e9006601ec165936f0a8a1f8c65f847901de3fa40ce8a2701f20bdc17f88070f0a1bdc44f8f8b1aaa138c13383a11562282c7ce8cbd0af21f6217fcac9141e52b484842cb8066) (q (ReplayFast.packedGroup 6 0x87c3ee800b041e2a9456685a10c5216e422682710e1e1dd417b953884e32a945668a370b4218a42dc8c1700ce29fc77e8ad7052a319c13885a10b72115c76f8e8d02050cbe31482ba841f087c005800d035a01343c2885b1552083c5368c810575083e9c4885b0f0a083c54a42bb8cfa16847c792cd0ae616e43058ccf08ca10e47c44249965215fa107c6290cfa16847c78336831f0bbc09cc18f043e04e402681ad001a002c1978aa5159a067c2d086290b7211347d087730eea103c27a418f835a087c09c8bf515fa01343ee878510b60034005818f14fe2a945668a51033e286c2d086290b723bf42268fe91a023e840ce8adf0e7a1dcc0ec8a93041e083425484ad05761c9c1f686ae831f063c12482f114a5063e02681ad043e04e45fa800d06e639041f98767118619f40c74249801a002c57881ad043e01343c2885b001a002c24f90770b420924522867d0c520cde27792cc8493013400683bf270d04e602681ad043e00340058249066e390409c4249956a1e1442d8415096209245fd849a8963127cb8687010b422c9c3148f8f25991056237878510b619f45398a99158629142d083bf113a1b8c20a4337809a0034178848114d22eac52e432f8cde01340068271009a003488f404d843e06b4006800b009a0cdc17b832f0aa63f9c258455385ee1f743ba96dd1be2186c33088b6896302e419b440f90e62e5a19bc00b035a087c02684b1065e1f740068a591fce1dd46a496dd2eea1c3c6f881c108da186c3b183370cf2103c53f8cf91475103e00581ad043e1f7402684b1065e003452c8fe70eea5dd46a481c12dba1c3c2368df10c361d8c19b86791ab6103c528454d88861b4c0c9432f8fba2e5c1f987731c521404aa288b713660cba258c1ad043e1f742a6821f035a1f7436084b10aa653545e345538716095c19788b689631f743608461a06e100a026c04d14dd0fb62a983ec809b2ad40268461077202e2230c1ad043e013417b878510b600341a784b10b7e170c97485c91fce2fdc6da87ff02b22f141018b69123e25744b2846105da28b43548b0b0b89172652f8a1f1616443c3a09055178a492c90f8f648b8b247c49585db0e821b8c7b48c5f208e45f48b345bf869e06b410f804d05ee00342e192e90b7e28bc530838d1ab916fe17b85bf14b1170e177804c8b7f34fc1778fe68a9b197c36a43378a9a187c197c6610061092651f85db148901360268ab482b305641c88412809b087c3c281ad10b6003400585cd25d209240268481066e0cbc5398a751476294c53b86e3063e22746da927926a90cbe97485bf0372492c5e285c3104e2c3c2e2895d0b92118444e8a1d26aa0c7a026c249001600342e692e9043e06b40268a6d14e629d451d8a2114ee0cbc1e783d10bcf1b8c3a0927920aa43d444e45e38cf21a0c30f90071949013610f81ad0fba1b04124800b001a173497485e32496013419796d307820efc65b9279161e291c3a086e320aa5d0a197c7dd1182230c4038679211249a480086611bb501369258a9b147e2a7455b8a25077e2fec90f8b0b24f20cbc887889d118219e45b4804d0c3e2cec7af862722f9178e5228ac514560efc90f907f21f509262e681ad043e1e1442d87190bc6120412445e3843e06b43ee85d1905e413a2e6c1ad043e0bc40dc87dd100e16ba2e4c6e30e360ed452345c59472297c19d86e311861a04341889d26aa42b22e1ca4914c20cec67c8683081916fe5228ac506761f546f14337953229b451f8a9d077e0cec52b963319f2270c3ff8db50aa6130c48f83368b5f42249de45738c76309a2afcd1900e113be314867d09de41dc26cc93d02071684081449f953229b48868a3e843f00340058af1043d0d4e54f85db158d0cde0ad896505d9087e557849f043e1bac1a78353066e2b7c8458a76893f0bdc55a821f0dd60d3c0d683530fda127c680844d113606b43f68c8a866f0cdc0d6449f893e29da19bc89b0fda34042268c8a843f2ad419b8353043e29bc17b908a843f06b47f782ef033a0bdc10f4337956a0cdc537849f948231c45564337869e06b41a98fef033a12c419b8a6f25d219bc92586811482289c1df912906663d7c4604337896206b43f68d01089a13445378a4114160efc19b8e311ef2322a138c271159910fe21f86e520aa5e020d4c6e503510d4e1a98ab4820716ec081878686a729bc1a9866f06a62fdc05c4353801a447c1a94451a6aa227221fcc7d08a10d4e25886830d0229bc5578aab1e960d4c556881b0e822ff43908bb91722487c6838ead007210fc4ae899912b23f1495b8f2c86a7002c54a8aab001a29bc0d6849f09b2341c1a988c089b329bc9748a2701221a0c340885b100e208c45e90f112322c3c4b2893909b21d643ad8f7b14160bb43548b47012e0cbc8b18a40893f002c54a8aab001a29bc0d682f114b2341c403849f0a4e458c9b2449f8d0643c44b2868110462c3c53783b90122216c26c875b05da056c261849e89b3268463e85cd1e1e317c26c8c770afe104c22e8f7e8abb22cca228e128a9b197c581451392221416371854e89eb1f8c3d487a7138a55147f444b39e0240bc35841ad94de13d425881ad001a23d455a8d0b096513d6258834f156206b400688f5156a205c45984b30c4e492c9c4867d182e1e1c6b4858489b331dc78786b68967) (ReplayFast.packedGroup 6 0xff42e7440f80160a2c5698a4d15c228cc4fc8a8f159241fc4288335022e0f24532840f0c4e196c7aa867d161e108c76b8b3a881f0a2c45b87b11ab238b42268d151ae90fb61f6828b0406002c003840705e238341f883ff022e19f45f88ec50cb60a521ffd1f914b90fb60058a4d1592045c1e482f114c90f5e55085df151d0f16b5d8a0a8017001c4dd800a876b223457d8a9f153a52d466686850d0e227430389b920d61e7412391e2873f298c530819b14ad0e464918b0f12022cec3188b4680a30d9c028438f8536111a1c1ce7b000d0de65178a1d0fca3e4c1898b9f199a04dc228434f88ba3a1485d806721290ce60038407113e019c7b0830b04ee0eba077ca9f1c5637ba005c00722f2002c05480ee866f45e400340ef8caa03ba156caaf052b32d4c1986791c8509c62d08a94843f41ac6f6420fa0b2187209ccab1009729640258aae81df42e400340dd8d9651ea026cab1155e296455a804b9e262902005c00711d64172003c0070016083c578400d82062d1c7464007800e013406e400794de012c0068a2704e2037469b834f0b4218a42dc844d000e03bc7f4819d18ce02e2077c00d0096289c55d82711a6e0d3c2d086290b72305c0338efd1e8204e406e86f72ce64a0419b81391559001e025800d144e2aec1388d37069e168431485b9089a305c0338efd1e8204e406e86f711760a543c287e31fd203bc0ce8309073e0ab494080070c524a042d085b9182e019c7808a49043e025c80b8b3a855b00340258a27157609c406e8d37069e168431485b9089a1bdc09c82951fd20674184839f18ce1f8c0778785182e019c77e8f411176293456d8a651a6a0ab46c08f770ada0a3421a8b42855b0fb42b986b10d5e151c63b42958b4218a42dc8c1700ce3bf47a082ad25020a5419bc747000f001c44e429595b20a5452442ad949a0a54570424d96422e4a09cc0dd001a33f453782ad049a003469b804b144e0d3c21285a101ba09c460b8f010c52019c5588aaf13da4a043858d8b113a3b94379890111f60f5c09c424d81ba012c006800b0fc6210412683ff01f63fccaa242ad8016003469b804b144e2aec107834f0b420ab45398c81147629ec7808b470b724a04226824d14f233fc77282bf91fa025c093c67f024e1ac204bc935161e025c61a42ad801a34dc0258a2715760d3c21285a101ba1bdc1388c170c523bf403385b9089a09341568a4d14964a04772889d0de623f447d8b0f07ae0afc40792d910ce15e474a42ad982e019c14a8aae849b0374025800d0fc621041268fe8852b3bf43148f010b423b9467f88fd120224d449f8097221630d407e810284e32aa4107c0dd1956003206ec0dd00162bc410740078dda1bbc47e80072322263480b97c708c5094e212843e841f2aac1a7800b001a012c58c8a6f144e34dc974820e84a317fc30286031ee60fdc60a42438e5644fc44e421f9b72496a107c89d04863e5c76f86e7040f0a3477c830c82ab22ec97740dd801a055406e800d1176002c5909398835b2adc44e418f953e2e4c54e40dd801a34dc06e85a1055a01ea06ec00d1176002c590800b001a0ab406e40fd8cf642da025c04b001a002c07e8af102ab237450640fd8096003445d800b15e22c84655807a81bb2a7c7538a9a80970bbc025404d8fda063a025c00d1a6e0d3c2d0804b009a1f8c06d8cab05e22aa431485b9089a3fa40e18ee281b7210407d84d10f52109c8c5930b20b1013653782f101ba03f40068d37069e1684026804b0dee16e422680db0fda055477140db94820cec06d8aaf033716845c94159aa1a1d2a07eca6f001a012c655834f01ba0bc41e2804d1a6e1c642d086f70b7211346848afd1482036e2d085bb0b7229641d98d4b02b221ec44e8ab11eda062c06d819a81bb00340258cab1551036e7728cff113a03f41c781ad01ba036c751837909d61edc3cc41ad8c221e4c1c1404d8016012c0068cab04ba34da025c2ef0096003402680090f0a34dc00582f1035a29d45618ad31536291c27885a10c520cec60b889d10f616e418f8efd2502081c7b6818b033506b6178804b009a002c1078a9514de29040068d370012087c19d85a11dfa2ac43a9928114b20ecc0d6421f8b422b245228a5d0c2e0cec2dc85bb113a117c22b86e30dd20ed443d80fd212a0e441c78c5e841f0bc4025800d009a00243c28d370016189c6408a950b4218a431a86311592291452e86170ea60cec44e86e30dd21b9c1da80fd071e22dc7518c5f0f620e0c4ad90bf0495081e21e90d4831f3274006404d85de012c0068d3700160134178818f040e2a6a0c7c00d009a0bc40258d370016063c54f82078b4222741e28d3c831f003469b86e517060d3a026caab0016012c0068d37009a1d4c1a785a1031e0dcc12986292502312453c8a4b2ab6150477e81ad84a21be485f8b0e831f063c1788a62831f002c0068d37009a0d3c2d08cb1067231ea09ccf811dfa248a026c04d1541012e00688dd141a0bbc025404d8b423a9c570404b801a19ac46e82f114b230743d88d37009a168409c8a7515a62b4452384f106762e4c67f8ee5076a31fc07e8391071e22cc313820710f613ac3088379009503f607e8c3706fe037488b4139801a34dc0268c49155d013600688bb00162a7c8d18a9a801b00340058af1031e003409c804d035a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a600380032186029c08d8db7244607a458782031bea189c10083c909862c7a100ca5714aa1d748ed81a11ef107a63a990c31b6e488c587891f124624f4485895707fa00540d4ca5717d6295204ec00704aa08bc04e81950f0649c40e4932f20b21eb204ec007045e2f0c100405b801600cc23787531552016c04e8a39143a28fc7a1906b1b6a430c82a8f65072a3f3204ec05b001603bc053803308de1d4c554889f03523f9c96395971406287c0be91831e163d84741928f113a0d3c04e41a9801600cc2378aa900b6046c10187532186488c875891f161e248c4b8893d12ae0ff450f817d0916295a08dc67d175633e42118e2a80b7002c0198435155100ce5588033155501162bd8bf08067011407780a7001600cc178837308de016c08d8a9503d20de40d441e98bb611bc3a9848d0846094c525411b88de0dcc2d6811b03d2196c14a8a4b1462430c10941e988de12349ce87570426292a019c2f10ea601141b980ef001611bc01982ad03d22a542148a4b07b22872214c00b06e600cc15681e9152a0de62ed87532186488c6db891f12122c3c4b8899f0916124c51841e9800e0d9c10180a70cb6045c14a8429151a17c40f485ca855b4e3c019c753158e3df47198a2b10a22dcc802818500650116555804505e211ba022c2f11482002c07782ad08be0dcc053804509a612b426c87532186488c6db8487123e2c3c2ed837912e2122a26ccb25000e22dc2a5865f0c3200c2256c693000d122e82a8f79251e227419c8f84808b0dcc053939d1a16108c9118db7100e0114243ca0904262892022c67d05fa001c0538407008a3b3459287eb01fe271c7f68bed1505117e3a98373014e001c203889f148a283c1788a2b0356084c40b8bcf10c61f1c6144213a4461d4c0038407113e41fc0d591ed123e460c0878971075e09cc25e8027042621ac79484ad2f890ab652083ed06e603bc0818423055a2a52211c5db069319f41a442ad800e0d9c10180a709a6045c33e8429008a2c940bd8a828207002c55440ef95622aac52080ef1cc2002c08182ad155229648dd92891d7a0f246da84c31b462a540498a0b1f0a0744ba143498c5236dc26c9030855b002c08184231551040e17881028237283c50a8cb5101660cc63d87b3218619f4643854882072ac407781030236291c0d4ca4b2db6287208dc0ef001605dc081805b06e6398408d9477152a0544341868103523d3456889f3145a2844460806d0ade0f3c7f5848a835305dc1568f912cde28c4a3389ff1c16488c3ca8b2b0f2e06a40d0899c855b0f6450a834913ed046e077800b0206016c73081171556046c14fc65b0559046e1e883cf0cfa12349ce8d0b196a40c448f8229142a47b48218f7482070bc40778e270206002c88f84d2820703bc08182f1308a002c08180ef1cc20a7c22f811b13da282c6908a2688bf291c51f8a1d13c60d24500411ba3e62a6c5128a0913d65c6402f90eb2186046c818429f95862a644f88a2b0692283a08dc91f1f0a3dd2081cab100160bc407781770b5a01143d88091023612945548a412062282c4c38a27155606ac7948d931ac903be55880ef0206012a077cab1053e040c077800b223e117a21eca3f14ae3c1454e43fd9e0a4a2475e83c91cf10b4e5228a5d1e0a2b1214fc00b01de040c1fe8a5923762e94403830082070bc4077c00b053e040c1698e0d07fe1a0c34080ef009613aa077c0ef15410b4e081829f001651dc2378373152a10f424386830d0213ac5138aaf15560b4c1ec44eb88de2b4c5268ae1146627e4372806d113a0cd48b990f487b31ecc42883d8890f11bc0a88ad3149a2b8451989f9118a01b462690e11996177445f827710423da20a8c46f000e101c44f8cb5149627dc51888c5189a332c2ee82770e46054221ecac315922b1c7198a2b0ea621442434103853e002c237820302060ff421e8ab114b241ac8dd8db52186204449189570d3e289c55582d3148222f454a831f20aa078a258ca5f14ca287c2898a6082071e1414f800b06e62a5408183ec893f1f8430f80f30081040ea3b85a1093e18a433e8f8f0576040c45f893d1b45127e2378ac313e228ac5ae90a91995126e5688a8d135a448222fca592376201c4088aad0603001c18085ae88af297c52b8b3514a911463fd8cf919be28f2223ca592376213c5d2443d9592291410f8a5c87db12ec00386610cbe2c940188257210d072ea3b8ac3159227c454381cb14562d742e086ff22410a7e0058091053e0fb421cc00b07fe10d65208423884629621f6c4390cb60a7c1f6800b087a11bc21a8a4114b2108c10f443d9dc202248844439853e002c1fe429f85e20fb414f84390cb622dc6ac8b4308d6494c2e94439801612942d69123270e289c7be88bd07790a7e269800b08de0fb42529123270e201c14f88bd1d9a3b4c77087b101fe103c5798a27155a3c4440895890dc64d2c5f3935113f2364c4d2440f9686125c63043ed881e0fb221aca4d15922994211c3c9022d103e00585fb02360ff4045c65b01150ff68919387117a1a7a045c5cb0116173a08dc00b0bf6134c89193870d36201c1d88b791d9a3b4c57685cb0b9e3b8452d91990716408c08d859f088a028c0a6856087db0fb4207800b150610542fd83fc882b002c313865b22464e1c7be8229117a3bea1fec8b70b96) (ReplayFast.packedGroup 6 0x1ea44038d0b01b903e63f182fe81bb00048e081e9001628ac847912314ba201c07c405b80b62ac2035c8071a15016e06e805b00c30bc409c405b81ba00043f1805b05e24ef4844880728c5016e00080dd1f16189c0a2805b0cfa333466f82f107e6046cb2887691479016e0008f8b0c4e1f8c005814528ee016c7308a4513e2283c54c941b244616849ce85b90b761134030806b1fd2067408788c9150e3bac72e8d19089e0b0c0e88b2e821f291499e8ac51e2208345cf8d8105860f4422940dd80160514a3b805b0002001c203889f1fce06a406e8103021e19e4341868114823d445138a5920da2abc4f68a0b152a362c1e788bd00da3134199856f1fd60464587819d0e463de47ad40dd8352002c0a2947700b6123406e8a99084a51dc7308a45158e27c47be8a0f1532506c870922300da15bc9ce8ee51fd60e420d4c05b00163f9c00080070fc606a47c58e1314b2080630c85070d4506a600087e3028a016c0058fe702f219f445f880709ea3fcc5b084231f5505e6005947713e228ac54c806d0b42329445b4145800247040008007028a05e42658a2682f3051400585fb2722196c2d885ce828b016c000800b1552045c1d8814502a3196c7c541458fc60db40039123100e1ea43d389c51fd2469423d850b07022c8c01e817880b70004005800700b60e0c0e1945305e233549de8145111a05448ea811f116e0b4c744817a82a321bc8d24145a77a001ca2981c303d20bd48ea405b8406000437b800b000e101c44f809100b6054455481450cfa1a0c3408a41144e2abc4f68a951ea20f3c789880b00da3134199891f121209dc4a5899f0e4606c42e086f3030a14543ce4119915a04620a8c05b001611bc1018001000e101c48e85fb08722a0c3af81a9111a56ec0a88aa9008a32d20d4c00121be1fe49a18fad1685016e005800100b608040d483ed088d08060f487e31d160804104ce131f1508063f1867d224609c440387a709d239f430541e98fc6001c65f90df045d072e00384070f622ec443280ff052237246ca417b951628f47828a5482a3001c51887c92ca5051671e810f82a22a52077c85309bd037633e8d0b1c7a0544c12408b88de0004003840706120c340878f8b0c4e384c685867d16c212cc7d5405b8002002c52289f11456022c02d86968117002c52289f100021f8c003922320fe016c1698ac51e22133c1f688b71b024e7439586271aaa248ca3b8f631531016e3f1876b21be5dd482d8a98800300045584033900e448a000c03305de2aac081808b000200cc18d800b000e1d4c02d8fe7040602744468d3d1a1641ac6da90c3124624245568957133e2abc7968d62813b029c7a88203080e038c541857b17e22fb466f810d0b49022e55580010066002c00381030116016c7f3809d0406101c06e8aad0d7e289c488854e81bb430c8358db51246264c48f89650ea63eac54e8ab7117e260c6539758813b080c3a980a701c602448358db52186247c4858015152a2fac541408b801600cc000810305ee001c08b83b100b63f9c045822f02f606a432d8ee08117001c0f88fd717c231bc9f581452af261d42228d552819016e05c8032800300cc18d800b00b651dc0458ac313e628b454d800101330bdc52f4001869a01b4300906b1b6a31b48618b0f123e248c6268ccb129a242c49b839503622cf478780010b82026422c90488117002c02d803301163f9c17b83c5258e565c4f28ccb143d022e005803300b6022c17b80dd094a027407781cb04120d3428289f4839727ac1a68a2481df002c019805b011651dc86182f701ba129404e82030636072c34181e920d603bc10485e7040227d2104ca2f0fca153a100cf4300da31341ca8f6881df27ac5128a9d18da03ba0f4c4b114ad072ea3b87532186027445f88c3199a3e4c7d58a591fba27d403690551ef2314c0c0c5bd20de227206ec08b013a03743418a59144e2ab454a89ed20d60d342f340dd813a22fc66680dd1f260d344fa40dd813a22fc6668f931f5629644fa8a8b00da4374890409d81c60bdc5138a5915062a544f6806d22420d3486e408b84061d4c18d89f114562a641a690550396038c5628f110dc62e7ca2c8ccd17ce0a6c09b91e280b72aac005809d0116016cb1a8fe7258e32c202dc00b013a022c02d80dd0f1a0a7a06ec00b011600cc0718a830bf6105406e405b8ea62b1c4f88f7d14ba28ac02d834d28fa3c9c7b6851b17ca0dd46f7408b99e2027400594a90206002c08b83b1013a00cc003808b0406101c52c89ed20d636d43a993a3117e289c5f88aad18da060473341a9a746342a045c00701c63f5c2fd8be1263200ec0a288071a16022a084c68317f103be835875303021b8c5cf8d6317ce3aac1e691e30f8e48f204ec2f70065016e5638f7d16e500ce5588aab01de002c003805b000638fc00380ef00b6000c3a98033014e002c0818109013a176486181a9147228fc51e906b1b6a11742bd8b0f123e12dc48580150eaa0824787875c8353040c005803300b6001c0778003013a176486181090ea6029c08d833f1b6e488c48f890b002a06a47828b1f100e07a41808a0a83d310f45f58a8a8213040c00380ef00b6000c3a98033014e002c04e85d9218607a451c8a3f147a41ac6da845d0af62c3c48f84b7121600543aa8f0f1b56170435b81090979)) (q (ReplayFast.packedGroup 6 0x282c5a3804b1482430c91180971cce01bc9478feb1ef1016600381030066002c0088fe700b211bc006805b0002101c44f88b7176202e407f816f01da28c450a8a9f06a6048402e830b061a3fac0d38723075e2d1c2dd8e0112e9012e75786b70d1e3fb2008c0590096003402d8007000200444998e1300361ddc1b3805908de41b445b8bb102de03b458b812100ba02e4518830d033a08fc11d842103323712008c08f04060164019800d00b600040058007080e0044706867901ae033470987f91d15035e70680eb02f60114b7840cd86ce1dac30f861d1b1a551459f816f0bea5174067401188de00cc00585d9011e001c02d836700b20034000906d152a03343138e13115a3a2c0e082dd290e339c11a801101f228c45a380d681f332d433c838881af03ac4468a4b151a3b1456c8cdf10d212d46c086831b2211a2066c00700662a541b9846f00161764047820300b2003402d8001080e227c45b87b1176202e407f816f01da28c45468ec502421d7c643886b00ba0c2c40c82731b2a1c8c22c85c0811f0164006805b0002002c0038ac7011e24cc709815307fd02e68368cb50cf20462047c00b145629140198a9900b23df4563820308de003400085d9150e1d7c7b58def21d6072c45b86271c262d1c1338e8b158a2e040ef405995620004006803300b6002c02c8fe701172964035c7e3000e12ec1008e1280b3001c1b380591266082202cc3ed000e1f8c2ec96dd0ed605ec169857b00b23e2c70981c105ba5324b4c923880b31cf4008822d248212da019cab100b60004006865b1f3e002c0a8803329520004006815100b6002c00384070406247402c8129070e2aa408b88bf008a2a0a02cc00d0002054400584390067196c45b850f17610036000800b006601645648aa10cfa01ac570800d03520bdcb2d400d8c5216842ed867d1466293467c8f8f19fe3b94006406b801601645648033154218a42ed87850575016600580591fce01ac04582f701ad022e0358033001601647f3808b011e367c1a9408f8cfa32d45258349153d022e08d806b80660164000808b020619f4035808f199a0bdc096408b8066002c02c8fe70002022c035808f0cfa333452484231539023e3f187691fe62324bba884308ee11b44e2850b0f5901ae03584f4811711bc00087e30066002c02c8fe7148a28aca0d8a5d24464e7445b853721d6247c491890912e2264c04584a50ed22b14a568f11195d022e0058a990b42227400085d9011e2a1a02cc059271e046c02cc03300b600043f1805901ba022c081867d1a1633347d58cc71515022e00389330eee006c6a4870f019a11b44de405980021f8c003805b011624cc3bb801b1a921c3c066846d00b1022e081867d00021f8c019800b0bb222fc40387a72a8a3fa49728d03033a022c7c9408f926e10942d087e306e622dc19c862704860dbc2dc40339562002c01980b9021d00ce0008145011e002c3f180f9138a00cc3d44145828a046c05cc05b014e00040038407045e19f405c8d0a828b023c000800b0fc6448c9c38807117a1ea44e28fe908f23e2c76986270ff63f9c66f8a54825307a448e800701d6484c06190df1fae2f8422287f926865032047c08f0cfa00040f4891d00b6029c0038407117e02e640c881730762fb466f88c3025204347f6408f800207a408d405b9562016c177800b00b6023c7f380b881af58d46cf8a5c811f023c00580d700b60c6c0008203070e055c0a284a501c60bdc1098187144a28c40bc8a2e830f094c0c7825d069a3134b788395072e0dd41e683cb1996430c7b28eab030e153c79d8ad884bb27dc0bc89f4831f2a7c54e8afb2de2063c66683cd07961a0448c8bb91f4a478a129ca6314ae05e45304213958e1a5c5628a5d0dd633345cf83cd079657520a2c1570002016c04783870406002c06b8007080e007c0a280eb04265bc4779819b97e215ec76280f1151605e6375854e82af000402d808f0406002c06b831b000e055c07182f7073e0ed42d0878d2c7d055e1c3801f028a342c5638a9903362b12047c00b01ae51dc02d80010dee023c17b8179078a3f9cacb8a1f14ba2794501806d0ec23fac0ab84a504a604b440884891f16189c2e08b47198610ec74a42538ed25dd40ce8cca82af280c3b08a1f00da1e1437b889f09ea295440385e10af6321c24481572b221f620bcc2f70fc603740bc87772eea070410441798fc604767c58e130cc2197c972954508fa1e9cb5a91f10ace49f4201408f80021f8c00580d728ee016c18d8007080e023c7f381790cfa22fc66788c3199a201c70a84f50c523fda047c0010fc6016c00382530eee5dd438781c108ee11b40478f8b023a0bdc1b496d903261122129c00100b61f8c06e800b01ae097409c867d199a506209cc9f11456431454c40dd83aa038c421872881af00048e080d70002016c09c82f70cb603745f084730ba63cbc30f86792e41035e02d82f70272002c06e8001123a196c2fd80d684272b1c5438ac5173e22fc09b96590fe259e209cc0dd000204e4109822f8a8a1e32109c213027219f406e805b0636002c0038407022e32d4861848d199e2a348478bf902562fb2109c1390cfa037402d800103530e1c45f414586b61dac5a984d48273037408dc00b021f3df489140dd8002054400087e303d2470402d80f9138a) (ReplayFast.packedGroup 6 0x29bcbd68a40822f42245f0410382062aea02bcaab0142289c047805702125bcc45283a314de043e1b386de82135bcc472982d30824b8202bd6f3011e04245e9849900ae3b72084d6f3114a0e8cb7b8627192a29e4a888a04820711bc0158ff482032a8c07cc04914ad03767538a6281a718cc86240b98002316c44e409d813a317a047ca951556023c05c87a50002289c04780b9014227b403680d301af209452040d391da4cdc417911b019a389c7e787b122422a0a066c8ed105e1db42ca8d6b1a9a0dec16d80311fe205cc3968ecf04fd02e65138a95266e0284b79846f114a0ea41d596f70c8a317c55589ed013b01b48b98eff0301023e047809d017103064178e49092e2f8205cca27014202a6b798edc81430004559402b91da0b8c1ad802b0c49023e047809d9a7e389a047c001011e007c04b97ed144e239404e8a9b14125c4c54f409d91ca5bcc1e288a50756126c21f8aaa812f0b8c3b78c3c811f00040718a27011e2a6c5048a9f068e527c551408f81c6023c5688a15135a47b2047c0e3011e2aac3728c06811f00042ca876d11da1ec4b798b6b2bd2226456a804105c23124348816d1fe234e2045d73f231a0102035d45516a101863ad8a0a80b3282c0d58f0a800f1a0441088be8003001c00084ed00b200040038061188602a2030c001000e23a42ae405980022ddc003404b8b42166a015c16d07ca10c2005d73f085d000600380011176237c92b800b17b226ec50686651a7a4bba005c06b0002002c45d805905de2c84030802b009659ca015c00b0002001c92b8aa71a6e016433882f305de00ac03588df23860304173808a80c3002c03580070002016445d8b2105de2e343f1806101a5016603580070002002c46f8fb3121a01641ac808f02ee2abca86970a811f001c02c8359171a495c6aa828511be470c06082f301173c7c113406b800e00040058aa7171a495c46f8d3706c201640358671006221546c4406b800e0004005925711be2e341b08ea107d20fac02083e1023e514c5a78d591c9a211c4684059800e2e3492b8abf17b9012e0ac8aae80170004005800709b622ec590805900964e6202cc001000e002c92b86271376136c51388df1a6e030402c83e717fe04fc216835d0272388454a40599562001c000800b1376470c060805901160fac035408b808233b41138563297501ae0008d37144e001c00584db1376495c31380c10cf2012c55480910d5e15e435888df00b201ac053840711a6201c6768123152a10947438a0b155e362c2b7406b8cf202441b68aa919be2a0c3588769029e396c2164059800e0004060800b09b622ec59089bb0122470c92b862711be1dac72d984d008204fc1128713089a275a025ce71000d002e00088bb00b2002c69e92ef0002001c46f905d0016001c00088df00b2012c1f388d3272a33b467b400b801601640038001009633dc46f83e711a6159c513890d255a07f4695405995620004513800b000e012c46f83e722d63ec2025c0070002012c5ec833700164b9a025c001144e002c035804b15a6285c56d80071d4a2e32025c04b144e002c7d8404b80d60004003890d00b22b4c02586e315b501ae0008a27001601847d88ab080c3001c06091c311be34dc4208e050d6a5b8c020400b800e000446f800b07ce01847de82a91a4a42d482880a080c3001c67b88df07ce234c0308d7f000e237c1ad83e719ee234c423813f08590186003835b19ee07c4195404b8002001c45d890d25dd002e558800b0096000402c833700b734f40aa4059800201642378a271a6e22ec0488b21035a2aac520862925022d1c7808127155a1cfc04b4059800234dc5618a990f222b12025c00b000222ec590807b000e03048e18bd911be21046a389d91c0a1dc4020856307763932005c001000e237c82e8001000e243400585ad144e34dc554804b094a102c556404b800234dc003890d15e62e343d88a2711be068c2d68a8903ea3aca005c001000e2f6406080910cf22aa402580a706ce002c3b885f102c5002e2378001144e001c2d688df1a6e01645448eb3001628f202cccdf0c4e22ca025c001144e001c5ec80911a6e243455480c10cf216b402584a50779012e000800717b22aa40608679171a237c2fd8a8319be189c93d84550b9500ce3b0857b00261f4c15e844d10d62d5c78e401184aa06540e4400d88e61d8a005c80d0f6640140d2875310a21b947728ea70b52094415f4001956a0034177800d00c2016c003800d00060d8c05380010016101c3c28f8b2382189c2ec80110066384c4d981c5089a0c6402e85c1152900ce2ec80330cfa3e3c10e8ccf0d621e1c08082bb25023fb2019ca45141e0cfc1788b3114b900468e08f8b0fc60e0c0e182f1277a37547f4954508e22c34b5a867123e2159c6948402801b2ac4008800b05ee52a40008011001a012c25281030066016c003893301c6384c7c58a95155a05e4557404b8206004418d800d0002002c003840700963f9c17b876514aa280c2bd8eaf0116298c65a8def21860422025c0330016040c008800d00b6000400384070406012c1c382f7117e230402c80eb033501665418a590ebe0272025c7e300d6037408e40119562002c0088fe714b2040c019800b0022003402d8007080e01643138e1315e2099c2378a95144e362c7c790c3014e))) (q (q (ReplayFast.packedGroup 6 0x6a47234025804a148c29285190e0a0c3444d86e90dce43943088a71127d06a60008a7d14324d643d887bf05822b8c0e7882f0e7647945f041a7834e0e8418441a7a0ee3bc462f819ba1e23edc3c7411b944e1c6402b85ad080e01840cd80a10236282c0d1c7d11b7a1f3c48d896b059a245c4c4895916761eec0d58005041a460c83f81d111422c3c77b86852599066e18d8407144e1c6402b85ad014236f43e887cf1236245c4ac896b1312282c002c1ab1ee20b3410681e5000a0fdc3748e5d09450666476876d027e16547e08bd0822304440898310811f065467187c5114a044c9118753004e06dc3208db702b2023c13b89871ac9065667187c5114a044c9118753273a18dc0ca8b3b02b241dc047419599c618dc91187c50ea609dc13992011656219444d86e721d6023c49189991f0a255c2798bb7063e0c8c45e8e9e82d717b42ca876f003605ac27384752d39063e3489014830f1e8c1c54181876236720bdc04f1fc22f2a0bcc529112e00c42c6816382e6002a0accb3b21ae25541e49289216216740f1402782261f140a286e50dd243ac047893d12ba25cc4d48649004e092c1d683c91b5a3af20abc3c921d6103203ac5eb002601d20a9c6030f3505462ca876d2389053e07180b8828b044c3818f7326a504fe3b685ed192a584c00e8b7106622e8c6b540759676245c4a2892f213201d209dc5950eda223a094c77122e103268759223011f2c3c6d18bcf1f35015e0008057011e04a40648a9915464ad469b862d09090326000805702522bcc04780c915aa520c5618a2d15a62b3c2ed88ab24622d1c47c8917027e34dc09d413f8b42090a09dc00115a62b544518b3b1026264456b8f8f173e430c59e829b20ca04b688c8cae82532a5402b808f019228b40008ad529062b0c2ed8c4f14ea2b4c7cc80692462438c47c96f702522b5c10b8e9110821fa2094d0c31f1e2cf491182f7148d03260008057011e04a405080c908de0bdc02480688193015c047812915e20322094c001146a28ac86c8a32811f023c54a4109a3da13cc02386870c25023e0478aaa820732b459d8be7179e307c4aa86ef1f3a0782047c057011e289c05087251561023e5558057011e028469b86330f71040601b90650595023e0008057011e2bd206bc00115e9023e555808f144e015c06b846f05ee0a2c0508049257a5d4c18240d7811e289c00080570516031406b8ab2811f289c080808f1555040623780dd81c63fd2047c00101ba289c02b8ab3266e2ac43e2875319c6023c31985b514160124383947b0ee20d9c52c819d2542038c2c7854b05ba41ca06eca270193015c05080d70ea62ac202bca951556015c974846f0206289c7fa80c90173025c00f81f10c4a0f9463740578002015c08185d910b602e456a9483158628b45448c4f1f32297c91896f7114e228c3c28009075246b456b8459249e3e3c7aa85c100da0bdc7f68335148d02e602b81030bb2289c06e8d370012168405c8109020216cc08ec76f106e238c171979f112e156446840dd8002015c08185d9144e040406e811d099a035c5758add15961b8c92a889d213a179c31f8f8e8203040406b807f0eb218f46278a6a820300045488acb14fa1d647a09055213a3a14741889d0dce3e5c14640dd80ae040c2ec8a2710b6028402480d700fe1d6431e933915262954b7b88a30576040206bcf5901ae0372081ca951556015c08192e908de289c7fa82e315e24074081846f144e3fd407180a102522b7c37192ee8253040c02b8a2708de3fd40718aa90c7a2ab43a092311f1e5e743e892791fc5040e54a8aab0002015c8fd8057144e12940818af1023b216c08e8d37001216842d9411d8002101c08e8f592462035c06e8741158a04ec56f8c59240a3e3c7aa90a320ce01b408fce870d6d04760008aeb15ba2b2c3a086e320aa49542f3889d26a21a0c0958f8f1dfe3f6c31f8c5e8207015c5788057144e02840248f590206035e44d86e901ad040e000889d2b0a29642d088a32dee04063d885d081af1b9c5df820680af2a5402b80a11a6e18cc06ac0092ded02760768dcb0d81015e5558057144e0274064c0a1155a1b8c266923101ae3b7c84e8a82813b289c04e81010be6165402b80a101921cf49ad874100362f4c17d84e70aca39b424a8483179630bc29c8a770db2224c1d1814f01a9040655d8ff52eaa2f4c54b89cd20e903260648ab481bb415406b40c98be616547ac808f155a1b8c8738be71dea29bc50588ed02ea2f2c42682fa813b289c02b9337014203248088f592462415406b889b0dc62efc855809d13e9035e7ac92312ed2524a04ccfd31185015e0008057144e2af40808057001234dc2d080b9144e2af404c80c18092297a04cca271a6e168455e80090092037202cc8e1106e00243b685f30b2a0a9c44b888f1b0a0a1461986d680af2a540008059144e040c02b882f018a2acc5558ab5011e282c69f8bcb01ad023e3ad81ab20aa3d6491890e91ec2317c838855a80b32aac04c80c10142289c081808f156a04644768b411eb2239402c9055177e282c54181ab1a3e4544146411b866a3afc50040998142289c0248099144e028406080570092023c69f88e5105e029c42d9187022e1ec46e581710cae01dc52a92c71ea503060508a2700ae023c06080a710b6461c0668ab50233) (ReplayFast.packedGroup 6 0x5443d888a3163622941d582f728c2291c43180c910d5010e000803502221a9403082030142001442d8a2700ae16b458e87530f8a338c87188a5028a0eac13094610a223e6c43588071032205c15c82cf1bfe25942848507123e4254091907f0086010417e82b721a60f8c424411180ae16b45138005006a028403086a51556000442d94df04062c743a98ce30092438c70d8261119a14747cd886b030e032640c8817059e43ac6b340619556032451380050142135c871803500ae16b458e87c519c6044445282610756245c59d898900c207d42f281b7190e38dc6d186830c41018602b85ad094a0182064c0010142015c01a800510b6289c2d686a50ca203240d185090a061874311869127d601043d387af2fee096c93e41a390b6423c0d18b4314bd068e35284d721c6216c84787c519c6229413090e91686280a064c00109ae438c42d80570b5a537c70d96f707560984a30852110c64b847a64035800a289c01a80a115561d4c3e28ce3021218b431c90e32aa62cec17b80c9148900d601a8aaa81172e9c4344035806a080c002885b01160a2c0508109144e438c6de8049163a1f1459d8967059e21946d1907f035d061e53182f7149500d6050800510b6022c1458a2700ae00d455541098f96480a01ad0e31b7a4e7435285ad0f8a338c01a8637119a317c5058997035642847b8915111364254084891e8117015c2d68a27000a1a9425280a1155600d63a990e31b7a4e7458e87c519c618dc48d8b3b122e25ac4d189890afa35947cd886b03560b22002cab51556000401a8a2701162b9c53d83a3000a2b244538f211976299417b8a4c800b00045738a27006a29ec1d18057000a194402488a51c3629943d8817882a3152cb6140a980922992045c00102a200d40028a270ede028404588f3030e02a441781a30f623b720d1c1e3111d061e0248a59015220bc207416b94e629141df8f5c81171dbc02b8a270ca2068c1028b7102d6061c0d3808b1b96072e15584de834f1a9402b85ad2de622941d181e103bd061e32882050c4905ae02b8651040a2dc43b7816b0bda16540d3868d008207bc16c824f185a061c1b5823d097e501a0d1c057144e434c0d196f51a7e12045e486510c3a408c80441a382d617b42ca81a309022f240d3c65105321b620d1c76f0bda165426e8be0830f34fc3b785ed0b2a1374328820516e2346c699858a82f7000453e8a672b9a0e346838bf70aea4614149902112ca10220a8c001006a0014513805702a22b545698a751636000456a818711e605ea0c3c00115aa5bcc3d88651011603020a8cab1000200d40028a2702a223cc0508edd02f71ec4b79882f0f521e9c0bd876d1bae3cfc41a417b8f520dec44882a305c905463528a2700ae16b4050815102f61d6c0d1417b91462c6c7ac88a5140a43a4130415180ae19443d896f30116027a0a7c82f02a1022e417854b211245b4934827f200100d65558035000a289c0508ab1029e01247ac81cb1146229431383ab0116481462f8b3b148236dc19a891f1d922f141d88a59155e17446e584df01da061a045caa91562028402b814f034e19440bd808b0eb22a0a045c65102f60b8c3b786a50b5a228c7ac88a5119a09842908707033a014c0e781ef14822abc18f882f07622d6a01acaab0002101c0028a270e32015c2d6808b03d205dc57395d9142e2b240d597131eb204446df8f7115c2317c48d891713a225ac4c4803520a6247c34088bf100e413c3d88f291aca12bc0f241f5b07e35920f4c08b1fce101c0028a270e32015c2d6809101423d640e588a3114a044c03087590222098462f891b13a225ac50581ab2e26414c7b8803503cb004c7df4111a40a43a4507406180c2229445181131eb2282c0d590e920723592045c005144e022c0008057000a19443528a270b5a05dc57395d9142e06ac4668f5921d22b840bc87b1114604447e44179a09e45b49f58691093d022e02b86510b5a04fc47280a10092072c4518f59009223b43528179114a0984288845b21d24b84501882f307a00c40b98ecf00ee56ac17b836d0115072e3d896f3105e413c52c41799eb201244668a07151a29540d590e9105e371c8278fc918a100165558ab501420014513817903962ac20f1cdd70f4d078653c87591199077e53597ad1479072e76e96f3039334fc08c41798142289c0028ab105c61dbc0bc912301224e1c45e8aa9035335b431687b1197105e67ac81790e7a1d645588dbd00ae053c17188ed034e228c313863702f60fbc51e8b3b18be0cd483f8b0f0a7e1a14b9f88bf085e201c87881732602372c54641798d4a012402b85ad119a2ac43b782e311da2abc52c882f307a05e20d3c76f0f625bcc4179300800b0014555411b9ada2b0a002c0051569011e8748f591b7a241c4a08917009206ac00983f723da0c2477b802591424392002ca2700ae0094050800502ee1d6c472811b008e068e58d8a04833741dc0cd411b9ada283a023ccef027d001638c85ad1416228c31c86371eb2245c4c4891b12d6256462f8b3b163606ac85080051ee2226c84a907f061a2c3c023868521d9009651380570b5a046c01280610e32068c1d18cc51415068e3e887cf1b7a245c4c4891b12d625645028005066a068a012c0010236289c5739359257229f41928373004a069c0008a7d241a)) (q (ReplayFast.packedGroup 6 0x27cab682c300721dd455a82c906ce1dd47d0809f2b760ec480d8e98850735b4316812705050b36076865d1e310b2e32e865900610b2601c870f0e261ec40ce88a30c4e2d546ba42c3956a00e43ba84791f420b8c1618091008e394c89142c388f21dd45f187130ffa067432e830d00ba4a2a160d02b18bd0afe5c88cfb06a2324215ecbd102ea198c018883128ba130215dc3db20890ade01f88331b49096e32882051ae6010412d903724150ab68788ddd123d0aa66db8c008003000420c42a3800220f20cbc001032d02be00080ae853f00042534299800219d214ac00105d103de00080f6852700048ff429180022d9a146c0011cc509fe0008eca84ef000479a42738002391a12ec0011ac1095e000840084a70004467425180022c12124c001161108f60008b48847700042424069800201a211ac0012c7108be000930c845b000467442278002531a112c0012b6508760009450842700048d9420d80023f92104c0011c0d081e0008dfe83fb000447841f580022b8a0f4c00111dd079600088f283c7000452741e1800229f20efc0011469074e00089fa8357000455141a980022b9a0d3c00115b906960008aca83470004575419980022a420a8c0010ced04fe0008802825f000456a412d80022862095d037061d046e48b90650536264c09640c18002046c56a4057813a015c3a48622807300e4555405781ae02741c58257168600c4284865d0c45011e33e81a8807300040028039018234dc0238add158a18b467180d515b5011e000812b008e00e4565800501ed011e3a080390256030451380570b5a04bc0238ac8825f34dc6bb8ab08257000402b85ad0072030469b8a270e82002455996f31ada233456340c1814203045138ab50e82012437189cb00722aa46df87311b6e06ba06bc6590fbe1b52032c6430cfa169c3078d570d6613cc2f28248802f179400b4039814200e402b8005144e2ab435285ad15621d040234039807201940508009144e29bc6398aae80cb00e40028a270142019457f80092de62ab43718d37155e2a0c09f810f13d9019600496f3155a335c5054039800a00e406b40478dc63d643e28ce31cfe34144528f73034a044c425826080730284023805700ca030455a874110b6080c35285ad025e194401c8a21009223345298a79013a40dc31140398e82495487386e3139600e409583c3246e23fc17640398e821b8c5f392550e6200e41d3896b1a4e229a097c7410dc6495487389cb01ea29ba032cab5018204bc02382e311da028402b80650ca2289c024815114b101963a086e313962f9c0c38a271b7a3f8c091868720fe373c46183b105c623b452c8a4106b601945d98430830f061c1ce915c830f3c5c3a086e317ce439c7f18eab22b50546102809d1b9e187c364868d254904fe3a08b85034a21446478b931b66212a097c0a10d4a015c2d680c10e82289c4668aae818300145564047956a000400280a10182289c57a800500ae011c50581ab069629ba027c8ed1b9e223c448858d1745011e505935b155a439c3718be711da101c42d80490f0a16b40d58cd70f622964027877f150645440238651027d011e0d58f591b7a317c59d899712ce13cc0239052809f06ac7e890e71eb201242d684a5009e36f43988c5f122e1a1c4c78989118632147b7812f18d504fe10286c11b9e187c448868d1745013e0278a5881eb2bbc8af8c5e809f23b43288205239a013c3468eed0081032607a80308183028400286a500ae16b406096f31a7a4d6c85088cd14290306b798005146e28bc51889ff260e516445f8fbb03ae074c9a589bf114a2db446083751339018641b8abd0ede244c5ec8bad11a232646c286951a861ae48a140358bda1db42ca813f03322f44142889716e205b46464005955600145138d3711761c6402b85ad00c2216c3a980a1163a1f1467181090092438c6bb8dbd0c4e233448b89890182554c563884105fa032410182f7006a2912064ca0f0356359425287830e6a0bdc91281fa8183317c3a988bb0e3203043258a5301920bdc088c035147503260d590a11e52425422691ed00be01742ea89e681832f6453c4061819201840508005144e015c060873d02220a2c0a88bd9163629ea0a8c0011a6e1ec4b7980fb0c962104c328889303a2e643998d85027a125c4bb850a8223015c00280a101821d640308009157a5bcc1f788a515fe434a060c6a5144e16b402488cd01822ac2030c061019302840028ab11a6e0024b7985691ada432caa94061800a01840bb88e517b235ba030c6a50142001451380570b5a0124466806116360304570864b14f503060048abd14c50186b7980090c96285c5328a7b03564a1c1b84043906e238c7e74005800a2ad201ac0351b32219201ac91b13aa36e46ca8d87105900165558057144e001401a80a100c2010c10185ad163a1d4c3e28ce30092438c45283ab0182032490281b712362cec52a896b05ee0b3c51e886b0d4e40c2064d0e30f8a1d4c58e82032aa6518417b8f9b10d6291440c8817059e41fc6b340c18f8a22941d590e30ea62c7410187711552481448d8b3b12d60b3c43588650d4e201c8188bdb1481010e03080a1006a00145138111008603242d580c100ae194410288888193010c0888057006a19443528061040602840028a270b5a01248718a5f040a) (q (ReplayFast.packedGroup 6 0x503c0c98f3080172ad45138057008e002c0338aad01421a9442d8a9514de0e8c9188b1b189e487c8c297ad0a4a2abc40d902b19f645dc4bd8ca91cb2246c483874f12ae256c4b589470312057c9324067808e00e4160800b01421f6c8578e8100821a445378c4f0c4e127a005caad0072011c160806700160dcc12e40678fb6413c6e7820504023fc2005c7750016195c3fe8de480af2ad402b804700720b040508a2700de07cc03386510172037a0aec74f0e9a281a06fc75114de2ab45418aaf141627b492183a3243e461464b9345204e11a205cc2fd1e6d01be32882050fb6373c82740678ca20b6403387fd01da187c33c82f72bc9019e3ba8651040a35040338e970cf21a3469988bf00820ca4403900a80cf1dd46a440578142011c01c8057044e23b4328820500ce010416d973f05ee0bf479b836d0855019e328858d0d1a1cb430e87fd09f23f5202bc0470ca200e402b80670016038404f954f143d002e17188ed055e1ff40b98ecf0015019e3ba89ef0ca2013c0c7861a80af0b8c3ba89ef0ca207cc1ad805702ea05cc6e9405791da3b3c9f68430809f1f6c02740479552011c02b885b0172067c0ae867d02f6077c0f081ab0bb6305c3148f8f00de019c3c393891eaa037c49e858482f71c640bd41afa30e28920cfc0b9008e067c0d18a37284229fa0cfc03900ae151445c80b9008e07943b3867d033e078488688bf03c6201c0ea92d3187207e20cfc05701721c6442d817b8c5a024464d82328173011c05c815d035e028205cc17b008e00e402b8767013a02840d78a372a7229fc17b83a314a2460c0cf80b8835f00e402b817b013a011c0d782f7049a289a0d7cfe72bc6294c7a38a6282f7011c0bd81af02bb05740d141af82f6011c02b80a1144e06bc0e482f7049b093417d41afad4e0b4c31e80f882f7011c01c80571172186c0bd81a3146e1e9453f83a3114a1ec46818049059a29a20bdc03900ae22e430d865d0406011c42d81af03be07840bd80ed05ee187c60781e2835f00e402b88b90c3619742a28047035e0bd428741af813e0b4a0adcca92406317a05cc19d16f9011e55480a10072015c02380b9013a056c57881af154a25e451b8ae5164216ec45388a30f8209ec159889c849b05ac520415b808e00e402b809d0172056c6b687b11d6908ce316867d117e333c7c78f55188e24546bc415b8a8a3ad40ad87fc8173011c04f95e2813b110c4e28f32808f015c04e8ab500722bc41718767008e02e411381af86e62abc0d7816b144d089e04f8a26817320bc3ed904f0a9a3cca04ec2e30072015c3b388b90a8a186c05c8091013a28dc3d2804914d2067c0facd6d0f623a620cfc54502b71974287409d81fe00e42a28767008e197404e850f013e287c50e8a311b6a2c7c7358b07175d02763b3882f1bb1015e02b809d02b630c40d1415d92f208ca0adcaa910b600e437b805702b60276126805700721bdc42d8407013a2b7c55281a3159a25e451b8a1b2a72067c3a792311146229c13d829715ca2c1c5c9944f19522cec77f8f0312ce252204ec09d155104b631985a10157330c8c3409d80ae09347f380ab080e00e40ae822703be069c09692790e9e07d43a785db24f2101c42d87850fb60bdc19781e3013a076483f90b10646247c58789091232413c4b289951272201c8169027117e1c9c6578f7909523c342f1415d80ae09347f380ab080e00e437b885b18b20574513863d114e09ec2ed86f71b7e0a5c556825d880e035a074c06d135a03a44ef415d8bb618f44538c5904f63d547c78fe714065a3450f874f01d236fc8d68523249e16e42e0889b00da0c1c8bd8fec8157101c42d8a2503562a6454e8a5714121d3c6df927915e20bdc51f96eb0faa41fc1408323123e317ca9a89430c820844451924f01560572126c05700721bdc14a8adf154a068c5668979146e067c7cc8a6924620974453827b052e0934572429790b61e148d6851f0a461abc2dc86790b420bb214acaa910b600e402b82970dee056e5788295014200e437b885b0c7a31647c788a71eaa09ec1748a2f144248cc90f8fff123e46b44958523249e16e42e0815b22cd0ba68818a6e852b28940d58a6d052a51b46df83a31e8e19048d68279061103e607c81aa852f2aa402b8af105822a541b982e3080e00e43ba86f710b60aa417480a1008e0a5c51342e995e2216c3c287db065e028431e8cb90cf20bb2154c2f705810a5e62c863d114e09ec2ed8f551f1e48c417482ff0dd6206c5c88b9302d60aa45fc85a3132e0a5c63a42ff8bb618f48d68a4b0a46493c3ea85c100da3fb2160ca59144e012405042a99b7e2c1c160416b9b7e0aa202bcab500ae05ac7f3803914b22aa417a8a6f01422abc7a38a2685eb079417a42fb94625bb4b478a7885eb3cf440388bf0cf219f4176c09d08c1015e55a816b1fce2aa401c840714b2015c173caad01af282c0748aae80af1f6c173805701ae080415fc65d006107d60fa8d2f057d0ba66df8ad914920aa68158b070552317a173c67d05871f6c45f82fd100e60f40e391a5168505ae51382c3007205ac0d18a7f00920e8c58d8a690f62138a0b5c0a1058600e40248a5905ee05ac16c95bb14de3d1cb7642d98eea1f6c74c42d3944228ac0ef8a1f21a63c84b5342c38586289a164ce6b160e2cea161c0a10072) (ReplayFast.packedGroup 6 0x2e651384070552002c0f48ab508de0d9c10180b91e222b145648697148a2e7c1e783b11b5e438c04589dd0365022e59d8d95011502e620380a705522ad423780b91b7e032454a8c590c7a031c52087cb1f1e438c9118fbe81930aa40058ab5080e029c23780b90072080c80780eb156236fc87190c3019229249118db71fda3c8c59e40c990222e7c6668f2b008a201451e40c788de18f445383a91eaa3e3c62c8dbf00721bdc0058adb149a05ac3ea8de1235902e601c8203080e002c2eb85db0bca2a5426480eb15162a3c4088b9f117e1aac5f840ad834e2e7c0d440ab94be3e8c52e40a3834e002c0d48747034a2ad413b827f17e2065a005ca27001611bc1af80a0813b40f46da873080cf235472d88d080af20dc4708d6f0b2a031c15390f28017002c0504047a23a015a005c067008e002c5138d37014229bc7078c4e810b18b454c40478142011c033c00b144e2af404f40478142011c42d800b1a6e289c1388091152a18cc05540478142002c51380472196027a023c039001634dc0048a27155e0aa420388bb008e019c04287b107e90216471821480cf027c1b98aad01220574554862d160e2fa46de8b3b1482282c4be881f024e0f545a84047944e027c01c800b0ee634dc0fa8aa880570d7c513400b8056002c023804f84e2028451389ed23ee2a52023c2c1009e00ac01c800b008e029c042885b018a028405c81ae80af03e4512403d87ca10b2015c03d00562ad45138119014100f617b8039009e1514023802b0ece22e401e861b17b6199c403883916e21ca40b387b122ca19e426388bf2a3e068a01ec76701d100ae0278039008e23b404e816d00ce00ac01e88c707be1bc201ec039008e013c04e80670056015c1b680a1007a201ca3180e0807b05b401d803d11da22e43b380a30cce02b4219842d110e052c39640ad8a8a1d9c74b8f31093a1c42051c7fd0191015e01c8047009e027401581231172186c07f80a101c2028401c8047009e015c476800b28c6201c7e787b1114a49b4878815b1cd62962033c16d11da00ac5a0803b0a8a1d9c010806719ba302a033c5ef0ece2df40338149106100ae3b3802b01d1027602388ed0072013c3b3800b014602b40768eb50ffa199c0b995ab013a0104443984d0e5903b60568039009e011c00580a30ece03a41b6804f008e00e44768767220a1ff40b9842d182610ca074c2f915823b42056c039009e1514023800b16e223b445c876705c6186c7e788970cce05cc2c680410bfa07bc98a834500a60c9c0ce85d300ba30fc51340a396e21d9c39980a30ac617f2051c5ef02ea23b4a2d914d00ce16341438da880cf1d9c7988067262901be03685bd251a332a027c00b008e1a9401c86f710b6013c03780a1144e02b40628a6f189e18cc55680a3154902b655a8aad14de16b435286f710b6028c074837681470e8c62788a5014618dc31c8465243e2bbc4c289a118be160413c925115060c44056846681d3029c051cdbd189e2c6c83b921f15de18dc4a1834318bd01be027800b008e00e451380a103e629bc8808a94809f2ad451382c10016011c42d806f0142013c05180c5017304b454a40a3918e008405c88c7014502e60b688ed0576318c15e404f801601bc05082c1008e02e4556804f014e0284062885b01af461c54a40b980de0b040238039017200e4203837305ce1f6c6e782c301ae60f43d3867917a213ec7ea40b991da0b6417180e90cce05cc64180b881d327bc3fe8031038208e205cc2e30eea27bc47680410c3616346f3872c81470f7c0b688ed085a0bdc1b6404fa7ee00e405188ed10b602e402780d70fb61cf415b812d05ee0ae45408a09147e5bac19e89ea81af373c47680412e7e0b6c0b187fd2aad02e62038373152a03a488d40a390b62a5408786330b424fdc055409d886610bc1ed836c80df028402380390582002c037804707be00e4463816d0ee623b404e91fd0f6210bc17082fd1686071c2368716813b07cc54a406f955a1dcc027840706e6035c476915305c62f2c3fe880703022302033c66716f9018e3b3820f0e6d002e01c800b0ece011c160806300de1a440798067040a100c32880a280cf03cc348803d0072019c2ca82050ca6195c7f887fd0806027400e814f0136143204ec76705be070470e8d3b0e2d01be031876716e201bc04e86510cae3fc43fe814d031e010204ec06f003e2dc4033876701720104969836b01be02740bd861f0c3a03b438440df83de5fa205cc7670b1a1a3405c861f117203b4350803080df2dc43b3859501be16545b8876701de007404d8df1013a1a8401880ed09be01bc30f40ef8a8a2dc40c480410da6093c3ed87fd0fde03ba0c4d34f0d1a140c0f5900080c71d9c03181890d2203cc04282050806028e32b80a28313018c3b38b71010a053402081890cae3fc43fe818f85aa2244366889283132dc43b38041017205ee0e587670ffa612c362414d8ece163434680b901bf1a847f840b98c3e187407680a3aa8a2cfa042c5950be62ce45a1406f8d1a1432033c08500ce05b434883df01e605345a182f70145019e476876716e2019c0b9806e810b23b40ba8067040a318c7f8406791da1d9c5b8806700df1ff444788910b2643e2033c8ed0cae3b3c61d4063917219442f780630b9e3cc479b80850375015e3b384430fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x30e3b581f101c6030c9098ebb22de416489993190d22100a00bca27156a0054002800102ea03e4063801700a303bc5204017818e0054002800102ea014407c8203080e002c080804901e62a54871805f2462005c47c8073006f259c167811920fe488c01b4119883615ac52540f394aa1d7c079410180a219440c88f3681f31dac0f880c318de606c1b4804081df36bc87180ee812b004c04a8b3b016f1f2c2bb88a30a421f4a04acda3161e415c45f4077a7ee438c00086a5080e080c03b875f13d22a043398db300be23e44a28bbd213202da03bc203080e2a5402f923100ee41fc911809480ef48c44a29099136e01244f1806d016203a403b8135178a1a22079ca3914ae41fc9118db1012903be911907f014503b69ce805f244641fc58740998d0e0262074c945213222fc46180b10266368a069d2c5130a263448f852d005103266dc90d08003028400a80ed144e03e4000846f0192389408d40c988de001469b800b0a8a51dc0248ab1019227c40698a9881bb35b4074400181f203b4513801501ba03bc17b800081df024402480c7023203ca070c7b102010376513801501ba024407c80ed144e34dc0058015000a151407780490192038207cc0ed144e005407c812908de024408d4129802a03b4513800b07ce04a47fa81f11fae50249e68e1f045d04a600a80ed012203e4513811b80162ac455481199a6e01240028d6d0f6203246cb810184ea2aba07cc0ed144e34dc005801501f211bc00285450122012407780c9155103e60768a271a6e002c00a81291fea00142a28091009203bc06480f385ee2972064cdbd0c5a2fa46b68d9725021f2c0148c5f133e24ec0648a9481df04b455040ed944e2ad405ac35f1552031c520922320fe02d2074d1fd153102d68718dbf01d1028e9ce810916790256871805f11f200de6d1808a802b02845138015004b0d7c2374015944e2ab411380390dee031c00a809505ee028c8718747021236f448b84070d4a0dcc0128a411b023bdc5c980368147025400a8227080e1a9406380390dee0dcc0128809006f2ad441f8aae804b36f43a3810921c609b44088b9f273a22fc09b8b3b18be246c48b897d161e24ec4cb8951244612840ed829b006e3bdc18981b10dda0c2418684f30049025669b8ab5018e089c1b980150d4a101c1368811117e19e404a802b152902560958aae812718640f6402b973e1d1c40888bf026e438c47c923100ee0f3c14e8c21005501de022805fa1c623e49188b3a808b04dc4be89b720c60f4a01bc74710222e7c45f868707a648ec0eb8101200612ac393402b8e8e2044911808a802f0d9c0ba907b0fce412c7f88076802b028400a800b080e00ac2c48017006e28ac5628ac90d2e291450794ad13e2012414095951b5e0c8c04a809312fe33246c086ed1202245c3e588a30a3a4ea201bca27155a101c00a802b002e00dc69b862d1176031c2c480a2806f031c2c48ab51fce03b401b8747102233345cf86830d020f3c6d78b0f21c63cac59d4017802a00ac2c480390dee002c10180171a6e289c0228ac515921a5c52289f102121cac6d790e31236245c59d8951016a06c402f8900816b07746c08323012a4642022c017144e34dc10180150056162401c86f70c5a031c70480491b7e438c6b68d9725021f2c48d8029120e245c59d8951133e25045568a410e8e204c6c0872b1dee06c427990e50619006640f87f10505005e1018015005616240058407156a005c7c98b01145628bc50e962313c228cc45f8b9f07a20f3c340891f1246242c4c9804517e2006465786ad063a02d200bcab50406101c55480491b7e031c8718aad0e8e20445cf80171e560f3c04540e1953218cc09c40378e8e20445cf88bf0d061a048718dbf1e56046c5fc4017a1861d1c4088ccd1e561a0c0228b3b17f2264414d8cae802b028400a80a70016101c0158e73002e22ec69b8a2701c22b145648697148a283ca568109050256540248daf0e56246c014832313022654099897f07aa1c9c01b8d912006123c255886881c32ab420380150056029c00b8a27018e34dc31688bb1ce6028e45188a702121f341d583990122246c0148b3b1302265440992810e8e290450581d92b2a049c65783d51b22446200bce7300163f9c55a801714563c445628ac90d2e291450794ad117e2e7c1408137079e36bc3938c1f1dce042414e40178016005c7c98b01145e287451989ff117e2e7c0ec86830d020f3c4918b0f13263ff479580a3195e2cec2bd864310e2229a00bce73002e0384076ca491426488c6d782811b6e03a6861903f167903863a38811173e22fc34186811b7e438c79580a302363efa051c6810d0620442f286ab24762fc44918bf903b2264c65740179ce6002c56d8a4d142e1d3c0ec9595050236bc1e883cf183e248c7f68b0f2a6a243c59d8211002e3c8a00ac0a115520b041b980a3144e34dc154846f00721bdc10180a7001618b406380911b7a35b45f48d9725021f2c0148907122e26344cf8941121e00540648a95201e03ac9628a828193168460b85b921ca3db427940c780162ac205cc62d238e19ec07e8fed249e2cea051c2a908de00e4101800b080e2ad405c829303be06940d381a90146078c3a38b9f03320f441e788bf0eee1a047dc8b0f17e2360454a86a70d562d1c2a786ed11f9) (ReplayFast.packedGroup 6 0x16e41cd8523235a208404940c7800200ac04e80b5018600544768c2528c601dc40391fd0f621b1a061c0010056030c0448667237d030e00091b500021ff438a81c517a20c542e940b58122101c058c025155102b63528015006d02a6000847328710036000865102e6022409085d305e6003204fc8c1163e3aac7358a4a813b000400a802b14b246ec4038aad10362abc04cc7db0b5d025629e88b50ba5024e1cd8c5f235a022e6088ffa80ef2a747159542804b002c012406f80020d840e183190112412c853402b81422ad4015806f159e29d452f95d700e72e7c5da807324362e449068525235901be556802b0e821b8cbc189cb14b2061c04e806e80e70ee491b406f94de2aa41c983b9230a0a82015c02b014101161cd88a880572aac55a8aad00da2ab40158015080e01143528038808b1d0437189cb008a0274554402b955a00ac036c18714b100ae01586a5002a00e652c803780ca2902015c015080e00e40158aad23763c5c3a0881b006e02745634065879233e48588bc51809017e00088ed2de60d8417180bb0d9e3d240244051801644742aa911a809f0e4c5da92370c8a3c5c5fb8d07230a328420840498f625bcc6e78894808b002c14f8a6114ae29741128a5f02fa216cbc18c5924f2229c62a82d71f1e247a01cd35b0072011456f8a51159a085c50d8b6f0dc6481481e8fd919922d4459d95f2808b4d6c0228acf14223b0452340459e2e011c5628a4911ae481481e8044808f3c5c04e8a0f1d82291201cc00126b60a7c5308a3914d2280c52e8a5f23b207647ec8db724f251647f1880701fe372c2d740378f0a00dc5678ac3148e1ffc93c8db525123af41e48b0f03ba3f7c49e895d1d8d00de3c285ad1e2e00dc1ce8039158a235c5249205008b36d434090b1167900e678b809d0e6243ac52240379e2e229c45285250f8a00dc81e809d1236235c52489d50d0242c44148b1e806f29147e481071abd00ae005829f14a6298451c8a6914ba297c42d86e30e8248144e58be71b6e3f8c07f8643114e5bdc62a810b020a372c015867d00ca13da015c00106c20b8c17993bd02821424b6c8255046d00963168e4a802b0bbc000400b8606000651380a100160144024804f005600941d18001157600e400a88a716364ffc3d880451a6e18cc0238a9f108203ec8b68036805700ac7324049808a00540638001157600e42a2805116364ffc0704045809e2ad2012c2f7004a011402883a3008d009617b8025009e000455d8039002a151402883a3009222949ff8a690f6209d4531404f808a031c02883a300022aec453863921c646147e380a2808b34dc55a809f001601441d188a716361ec43138015016a05e41514037853249a412f94e2802b028455680c7002a289c02883a300020aa457b80390dee34dc3a38109114e18b431c90e316362cec03989450e560c240c182c71f5e105c521934502bd00ae8808aa0804b0bdc01240158016000402f8af700721bdc00a81a3146e2b7c5748a7f14a21d1c1d18d17114e460c6d790e3163634d43e58073122e2cec6c0894f161e06c40ec85431f39005602f80150d4a0114027806f006e00ac01b805f009e011400a86a500ee0e8c0008af710221d1c1628b9f00da22fc45383c10c8a191c48b8b3b1dce2c6c4a78ea90e423e7437d83088057000453b8a3b14da0124076802a80ef5eb4524406d8746000457b8747058a229c03687cb163500de02f800115ee013c01b804480bf017c55a4073993e33640868b3a80bf028400092e900de0c6c03b80c7002a1a9455690e310221d1c5cf88bf00a20e8c6278b1b243e1494036923300be3bd4754807280ef002c0008b01145e28845198f93144a0b145cf83c111f248cc081407397ce3e74960830880df028451385ad002a1a940008abb00a2031c8718c4f16361494556806d9f8e03d46d78fc880a30004537404f8002002c13980ac808b00040058a2f196e4c2201bc00100164cfcb6b4015956a028405a8a26800b2b1c3da8ac8800300140008bd90029009600580a8800b028451380250009005e1e6915a800b2ad45138037002a001402280170a8a013a00bc045002e00dc00583771b7a2ac40bf810921c62cec4f68a0b1506004c04c8050808b005400086a5002e00dc2038073018e011499b800b000a27b45208a0b1b162a5483f92231b6201dc02f806d066623e43b48b0f01d23c0c03787b12431011606380010d4a101c18d93370016423c4f68a9500be01b4918894501d2426402280b1118204d46d14073806e005c00a8005001615143b2807305ee031c03bc37721c627b45208a83141643849118db1012901466d18b0f118241941c74037944e2ad403b80c7006e014203bca27156a005c01b80c7148201dc0008015000a194479b82fd00e501de039800b244641fc0008d8b152a017c6d18ba7161e22fc431853f0cf21ec415190732932142404940738016546201bc00b002e0bdca8c4017944e2ad400b800b006e0d7c0288ab0806f005400282030002101c06380c301de027c079803704b601da01bc073244641fc871800b1b62022c01b87cb0aee344201bcb3b006d022e911800b151a60ec3da8c4b1d6e022a079c015000a00040618a4081df00540008005018e080c3528407094a151499b90e3152a017c47c9231128a2ef484c97e513d9)) (q (ReplayFast.packedGroup 6 0x23b401a882f019a04ec3d88dcb114605cc31386331a722a9452b909b147d00d600080350102454a038c001002601c469b8009002a032406e87b10aae5bca064c0710012004c2a296f3018f0fd469b40b9883a35b453940af906e44ba038c00100261db405c8015090201c44b08a590f62031c26897cb1be202bc0188ab514de2abc07f8bc5072632a452091850559031e4b087b114b212040f2801318ca20bc44882b91cd229ba05cc001002601c400a800314b227b40358cd5015e290455a8aa92bda2abc8dd90e121e2336a057c76d105e110c79987db1f42109c0c98ba1097202ba038c0130a8a0054037ca5900d72ad45548aab14823c5c6da9205207a0f248588b3b0e89004e00980a08053002c88e8633114609ec2d08a530e1a48cc2dd8907005224c44cf8b6300e1016e1eb811a80572b4c5508a8f07ae451a009c05b00260054558823114b1004e009805b00562ac45568d37107e0a8c55788a31c72180c5c940198c4e088a009c0a1005634dc55480c700d6016c0158d37020a004c00c8ac5159229744f88a87153240d42d0889d0dde24b200cc05b020a00ac69b801301ba01ac712810b0dee101c3168b9b002a09ec028903d02524a040848b3b01de000402d810501d600ac69b840700d6389400980dd173609ec028903d02161bdc31680150252042459d87b128a6070c05c805d021a3bec60b857b01fa032451f4013955200042d6806b020a389402d80eb02161bdc0158d370c5a35b45cd87b104f6005400c92810f9601bc3c080131eae03fc0818a58802735b43e58d970c5a38945319471142a2a347628e45207a004c064812701a612d2037d0a70001006602d810b020a00ac69b80eb1ada2e6c00a827b00d6389437b8adb14ca2a3c52689f9207a006457091ad00de147c29187d3142d0416085806b00b600ac69b810528ee03740958ac5159229744f88a99206a222c3e587b50b421e2c88d8997122e2d8c121412b8002129437b84071a6e18b45cd827b19aa014481e8015025241043e5898f1676245c4c4812d0e8e04aa096ca9d0b4216e47b6846282574a044098caf2dd616842dc8f09273e118a094cadb154216842dc8b931a890416554810b002a00040158d370c5a016c6b68b9b0f6209ec30a809114b240f455887cb2502040e59d80ef94825154a7b406b814201ac08240c78c5a5952035c10b018e029c02d802b1a6e101c07787810206176406e87b1002a046c08487cd00a201ac54c86330b421a2a035c62d207a4a04035857b1b86048635b867f1d0d01ae5458a3d140e2cec035411ba30e2a82028ca6514ae23e4028410380b603bc0638781021600ac69b8aa9000235b4080c7b101e33a5c9de40c78002016c0158d37018e03c408c81c30efa17644b087b10e2a1134081915702010466ae380ab0c5a2b24539942d158503c600080c7014e00ac69b810b03861df406e87b10e2a11341778001005634dc2ec810301ba1ec40e1810d01722a64319901e817300040158d3700b603ac0e185d901ba1ec408684070c5a2e6c81e839b28a6017460b8aa1147e03c409380c90171043654083850b423d6a085c05b01ed041e5e68ac881ef03dc55440c78002016c0158d370046045466a80692b8e18cc080401b80020d9447085950ef217cc5e9801b209a139c22295b91b0a45a489c405b8142031c02d8aad0e9a2a0a063c0c70056002469b805b155a29645578a8314de1fc45da8393103a39ac31b8639076e2cf202dc0c7020a016c0f9802b1a6e296454a86332b3d04160158d3714b229bc7078bb4820708948098a5681af031406b410194da308c54c40c7818e04043a78aac8203000402d8c25141503be00080150005011631985a119fe24b43e18044818f2ab4000805b184a101c015800910b603bc063887702022abc52c8a830fe227b4520881f29ee282c1e381d900261832080c02b018e016c0048d3703e609c49cb40c78002016c612802b0012005452c8aa9207a2abca7b8a0b1482076406340ef800200ac004810111ee2abc37580ee82030004053805b0056002469b8015000604048e985d714822abc52c8aa902062a0a080c02b0012216c69b85d9020217648c38a9f147e2a645408103a07a0062080d18714ad03e607c91fd14ad03e6451921b04a503d6b798cb280b700ac00496f300b632ca079c5ef19de47aa060d6f3114618b45398e1714b9016e01580090182016a077c155005503b65c18a9a81d35bcc06e8d368183030455640e5873a22a2070c2470f350306000800b080e00ac0048d3d2de634dc00a80c126b6228c31686370c72229404c839b122e253c07480e111ee03945c28a4125ea0c7a074c375113a1cac2d486030f362b448ba8a14818300ac00496f31a6e03a4266874115fe0302074c00100160b8c1b0802b002a238c20380091a7a5bcc69b88a30c6e18e4452842b076202641cd8917129e290418f92f5170a2aaa070cac32c7e2eec52240998016297c4e590d6805700ac0504077ae9e1b72015c02b156901ce04c800080572ab403b802b0dee296453783b900e501de03b80a0818f0b24b7795f3177101de03b8ab4818729648428ab0816b000428490b280ef01dc04eca5929b20f2400a8a4080ef000452c802b0dee216c612809d016a030c1388015018e031400b946300ee18cc81d91fd223a) (ReplayFast.packedGroup 6 0x101c42d87190206039c55a823300fe23b4615408f90b6023c00788e500225bcc2d68407114a026400a8ab500225bcc04f88a281cf000404888f706ed023e0008011001e004cb7b8627011e021c47b82550ba64ef48118f19088a429430e821b01ce33b2081c0010026101c00896f31146189c04c8015011e021c2e993bd089a111472f8c031c69027e1cd80112de6044c009871901fe027c5238de900ca36dc41088231d85027e1cd81130dca05147b98db5000e317c878809e81ff055c5254099ade65bdc452811314c6297c3728f730131023e000800f003e004400983610ede0b8c04b9449047e073c0ce808f15ae2a4c7ca8ae4811f0044007808f01fa4a240f340fd94aa1d6452f408f809e4a245259201148d013e531920114bd0046000808f0026210407f800f00221e0c39a82ab220e274c15882128023003c07f828b0026013c0478103108222ec00895c70c6e18e43c287190406005452c941f01fa486c81a81108207002c42095c715a6310422080fc811f023c07fc009156a216c3c280150259038e3868a5514ae451c52f408583a2092a027c0110026003c02780850f0603fc071864b220e1ec406e40ff8002013c00780850f06004c07188410c96441c155828d040e14ecaba40e3809e023e0088785002a03fc03740858026013c00880850c96048a042c0150406013c008878500de2ad4842800b00261c6452f8195147101de048802480df004c38c8ae902762992027c015002607dc42d8785026500de55282331531009e31980848023003c69b81390022571c313802700de013c0008d3703fa0054b4081b91c5e201c33c828d07f21f8430f80372ae901be00781391a6e0044ae380270f6222946208203002a0924b40806f024a01ac352821e80df002c2d68139004e1ec4452801100260054124941f0406310438c808f285a296201bc5ef0a6a01da013c1391a6e003c00895c70c4e004c01b8027009f29640278a7f15d250b456b404fa59e2f040278ad32bae0a3a027c7c5154229ec115804e804f00540134037827234dc00780112b8e189c0098203002a507c01381290d4a01ac01b968080d74af409e40278002152c69b81fd00b216640139625156a38bc33c82d0804f000455a91312aea201c104847e802334dc09c8011002a040a008c00100d634dc09c800f01c61ec445288a3080e16b4008801500de1a94013839b04c204145748a93143602dc4fe41059a6e04e407187b1080e01ac00a806f0d4a16b408240279a6e003c145802714d101ae000800b1a6e04e4007828b01c61ec445188a50226004c1018081002a01ac352813d006e2ba456b8aa500aa23e45bf413d8016228c45281130516299452a8a5714be23e422e8b7e8277055c52640b5800202d49de40e3801600542038d370272003c14580e3100e37a40e68ce30f8a3e6c91088a50a3a044c86b91bb156904e642d8d370f0a0054099cab5025b004c38c8a5902ae290207ac82f212d038e2d78000813700044178081212d003e009800f01ea038c2a2809b1a6e04b4b4f863304a62a7c52b9393154104b60008d370ed221044008dd126161ccc7b38499092e112a08cc2492a11038e0718d3701ea003c00a81192b8e18cc1298a3f115e295a08cc00101c634dc00780f52b8e006408c40fd8f624af445087c50f52539c78340e3801e03d407180fd043a386c0dc951d156103f607a800f01fa571c3fb800f01ea038c099941f0f8a04b2099c0fd001e03d40718961114a1a941248a59243629ec10f8a7e81fb03f4000801304824ef2071c0e301ea32ca071c00f0026038c07a92bd178204b43e28bef2bae2b5a096c00f15610496092812992c21f1411640f5800204a407a801282575bcc5ec80dc8253004c007809b1a6e2f64091cab1136a0fd2082c177114a228c01b80278016299451c8a5f2446009a081c07100d503fe52c90851569009655a802514ba4214564409b813603f600780c381862ad204dc0010026026c07ac76919aa491a04dc01500de01c63528a59006e2ad2035c06b00d10166017865904b1015e319803594b22a948428aa0801f0004009876d00e2165401a800f001220dc4708057054e04ec44b82ef00b236143bd828522d20fec09e8c331a71003e081800e803b1fdc451400f802603fc07e803500e2053c0079337003a0414680844d04e21fdc086401d800200d4009800f002a03fc00e8071029e16543b680f5156a37c4085809b05e638bc0188ff10ec620ea007c01300e200d407f814f0eda003c07a810baf960002007c00100e217cc009803501fe053c2ca876d01ea37c46808f31167200c40de810b001e189cb2a410d8b7256c2007c00102e253ec36c810d05ca224c0078b70821b00fc01d85fc82173fc4084c7631e3104163fb8d7a81ff03fc081c7b1020503fe000801309a203fcb798103806a32ca07fc0710b2a004c3b68e1d05be20bc3d48f670b0503f600080710b2a004c3b685ed09ba4ef2077cff10d222162069d4cd14d100d6038801317b200040098071002a000c2ca803519aa007404d80c9a77a000201ac001002601c400a800311da00d406496f32dee22943138113019a007452c839b01a6048c7da86330c6e2a7c62f8aa501d743c4a3140d38eda2dc48828d6b041a0b6c1708031008214e45a240cd80022f2c7f090808193))) (q (q (ReplayFast.packedGroup 6 0x101c55a8025007a1ec445288a3044a0e14116839b0ebe41ac0328015047a33e458f92891d7a0f2490c81351246368c4ab893d12ba0ff40428dac80cb202c65a8def1b4248641e688ca807b00042038017001a003c2ec8025156a001c00984d10eca005401e88a3044a08b411e906b19f23af490c8135123e4104032403d802a005c55a800d000e1bdc01e83ff1c1a0184a9e841b1b4e36d481e8681163e024c4659824807b005c007800d0bb200542038025156a1e14037803b11422964007906b08a216dc0328a448077229c112823d163e0f244038e74801b00ec0098bd9002e030c00080171a6e003c00380131cde1d9401e87b111462294089803b001a412c32896250d4a16b41778a5907360984a3080b6807b000401d86512c4a001c009800f002e39bc3b28d37001a1a942d68491015e00f403a80a9086e228c452847b02260be4018826704c2518405980b781960384431822900ca286c05b8a9281c334dc0328ae8819728044f18a4d016e28f2059ca6914ca3bbc53140afa37e0002054c0010026001c01d800d0922005c7378d370ca21a9401e953b00ea0be420d80652a7901d600086512bee02a48d28fad05d60c5c27e86d1136100f60008dcd0a12418201dc001001e001c0098e6f080e00ec01e87b100e900f6000803b001e001c0098e6f080e00f403ac8a31ada229431386390c6e283c52e8a870736241c4a391bf0002017404389f101660d52030c7cb0f822b8201ec00b0002004c003800f002e39bc01e84410546013607d88410f52109c2e3403d8076005c20380768077000400b800f000e004c01d88a30c4e0bcc00080a92ae900ee3d882a3000200de02c91b5000226cc17582bf0ba5005e0008013000e003c3b3804d1b82005c027876711c620ac057803a802f002c000804d0026001c027800f0022101c030803701ba228c4528d6d11da18e43198637153e2a045528a571412005c1cd807502b627ac878836302ea3b6446040378026003c003801100c21d9c026885b080e1c643d8870f089a00dc4768fc302da00f404f80c504e2275a04fc5250c66228454f8aa514ae38ac3e18244807b00041ac803c806f17640139013006d0186003800f00260134027802100c2228c313809f11da025c2fc8fb51f861ff40b986db0dc219e44438e8f085d027e3138007001e004c1488225002a08f49448b1f19f2073c403867900c501860268013001e001c0088767080e1ec4387844d2a8a027c03080cb114e0e7400a8aaf14822ad48dd8ca907923af43c4893b1b59032e3d887670e1e551404f82912b6e228400a823d0792552c58f4061801e176452b8a63044a315c3e18060813f1d9c387810b11da3f0c348816d01de2dd4018406180163e0c453404f80021d9c268808d038637543fe403b83f600ec5b281ff0d3901360008013000e22e43b3810b0062022402687b11146189c8df404d80021d9c07840118ece042c41784431e663e847b38193244e1cda003c00b00225bcc0038d37009a018470d88a30226353c31b80cb0406013c90d839b14ea55ec37294e9013e3b7a027c00b00225bcc0268061001e0a2c62080cb0406001c69b88a30c6e386c6a7811314a6297c02790330dca53a40c281531139018603080cb801e239402680071a6e0044b7988a30c7218dc4528d4f01c2486c1cd8a75140a245c90081a101950386008804d2de6003c47288a51a9e001c69b88a30c6e18e45298a5f1406013c1d281a1122e032e77b8ea680c301840268011001e023a030c013000e013469b801101822384030404d809a001c69b80110256004a056cbd902390136007804d000e34dc008801317b20004b7988a30c4e18b4aba844d28f9027e30180e080f718e4072404d8002003c0098007008623942d684071a6e0044b7988a30c4e18e43168637013222941cd8917120e0054497894701ce2aa447b8a4102c2013404f80ad0762427c03d40ad91c620dc9f290f30d8651a204fc8e50b9e172c02e844d1c5a2a24508835513e501360058a8d13ee377c50a404380020204021400780020bbc0038011009901fe14596f315a22b8454681b7158d001e008800f000e01fc047d6f3114a353c047839314d629d49718a6c811f297c372845680ff01fc00380112de6228c31c88a51a9e4b3c5348a5303360e940ad407f800e0044b79800f114a353cb7b807f10da022e00086270b5a1b947168145089a1a94aba407f81fa0e4c535875914e9001e03f80112dee1fdc03f800f0022023c472808b080e0264b7b80ad000d025e00088ed06c609bc0ba82db05c23b3c2168041028e1a4406596d501062e3a045c0551c69001eb7988a507360e741489483070a08d43728b35028a3dcc0038db50116317a047c00100fe0044b79800f00260d84171808f01ba027c04b8e03003d027e00088ed00261dbc1b0800f01d5023e00080130ede0d8403f8011001e0054b7b808f0c4e03fc47686df1f6a334c00f809e81ff520c3ac8384811f0004009876f06c2080c03f840700225bcc0078719013222941ce839b011e23b4075c6df2102334c00f816d013f55c45a5408f80165bcc45288a3046a08f41489483070a38b422d815880ff003c03f88e5011e101c42d80112de6004c38c88a30c7218dc04c88a50736005462f8ab5002e03ac07f407f8002004c0078081011e) (ReplayFast.packedGroup 6 0x2b5a016c03f05c6003c3b788930a6600ec0229079000a0cb40128015008e17d4024802f04c600b402780a12de601040b4804d019e5174135805181ba1542026c0a12de603746e640418ede01040f790bd068a0ec49e8927d1832230a01fc001001e013c00a8045000a0cb402385f500920244012876f007e083409f892102a206fcadc805d00a602fc0f78885080a0aac0a581430aa2094454a403f80020b8c4498597007e55c4132892902de52fc018404980020b8c3b780f51b96020c0b79649019e6194493404780020054007804505c61dbc04080471126201c5b88d230762230455a40478002021c02389210b2e05bcab89648808f000429985312ae90116000800f009e0054002832d000600e400880450bee012441780468093001400a80110072004c31e96f6808f1dbc0238049092e3c52024c00105c61dbc0128e490b06131410c8893063201f46e5404780020b8c3b78529009e512406f95b906623d9c020803102ca2ea402384970f52120c44184e6808f139444191e6808b0004012804f0ede02046fc96f3008a4ef46158497044211ac43c873909c2145c10c828919e60c62022c0010b2211d46b68659012900ee41c8587112500e60f1834103a500a65728a9300aa4032012c00103d606d2007c00f004300542938004802f078419d81e2801f0284000885b000a003c00b8021002a00a473040218002005c0078005065a005473080030042380c00088f705c23fc404b4017800200146128015002e00944ed803700da5552014c0a7000623dc06b4017802a0b8c00788ed000a0cb401289db005216543bc8016806f27d41a08a48806b0004a6090812ae20ad496e40298002003c61280250052001400a82e311da0cb4266801f01764204669816d2ae210145ea82b5046e107c877402980020b8c47687b122a6007c05d805f0d220122012c00f000a0cb436f4017912e30242154013947e0d044f5400f880e001400a800f2532009442d8015001e00a437b8091000a398400b9299014e101ca688db5207a2ab43ff92791fda3c8c8dd8807065a00d40398012806b00040438319038a0b2c05740298002001494c8e6100061d4455694d100520cfc0238a46801f000400a8203184a003c55a802980522aa2007c005001e00ce4f28341147100a60058aad24f202442038005014e296481e87ff1b6a247c7f6896d1e460d5c7df83c91fbd009604880b08027024481e8db5004a1a04af68012804b2fcc45f863d1f19005e507833f1489004e4518093114d003e4ed800f002329141a089f0801f40f46da8011068229240078a46802336d481e89f513e6003e93c8e56801b00043b5808c800f317c7558ffa800b028400380051965001e00580010022004c0068d37000a001c00787b108821344026841b00c254f4a6983b307262ed491b8fdf06fa0dfc18f86052256227462f895b031900460098007001a004441b8767002e23840334017801a34dc00280b88023002c00087b1088213442ab88e105490036002800d0022005c01a911d165a0004009800f000e00340088017006a18cc45180050f621344b4987cb2d3e1e1488e827b210a00940144017801e001c0068011000a07f400b8c410066228c45280d30d4a189c01b8d4f1bd6202c6f78cb50ebe4f8409b921920ca0a7201bc0151c5e19e430e80010a0254b4aa286dd0dae26cc87f85f8802f00340088005002e5a7c10e80612a7a22841ee903b29a60ee420882690825005e0088005002e1a9400a80392d01005e0008785000e004c3d884d1001a00440028ab5002e120403781b900760464450913b1b6e368c54a8b4d14dd005e052811680230034002801701f2004c0078007001a004400b80c5000a1ec4680844d002a027c138810c802f001c007800d00261d9c0858005002e00cc7f888a5002a092406981b91c5e201c33c8063039e215c52c4033800a258200bc001000e003c00680130ece004408580050f6213446809545002e3fc400a8481006629a45728aa514fe294473583930f820c841bf903b0d7900ce8148e2e802f07946c78570801b001400b8b9d000a1e1401980171882003452c9085299900ce0008017001a001400380130f62134400a84812d0201bc08c88c311821f34911868710be42140028a53219e028a012c005210a294c5018fc7058e3e1c83b80a2802f00040068005000e004c3b3810b117200c40448017000202e45e891be802f000400980070ece0402006c017001a00145ce40178002001c00b904b011219748df40178002004c01b8006801b00040098007001e1d9c0858011117200c4044865d0ba611cc1798108800b00140098bd9002e003401287b11146015c019403d80021dac03c808c804b003400b8407001e005401980350c664474451827b00a200f43c287b5004a011408d403d8002002c00780070026134481d86331146447413d85a100de1f2c8e89085132e245c50d8a93125e177c686911b1eb6113c44e8b63033a00f448040518e1a014201ec18b0abd00ce00a8071000900961eb87b529e900160058001001a005c2038013000e003c2ec80251a6e009c06e88a70f62110413d84d100a20e7401e800500c2106c0938065008a365c9408a8d142a00cc54f4045951e2b840228aa080cb016c6cb8ec5023d00f606d8000804b005c007800d0bb2)) (q (ReplayFast.packedGroup 5 0x1cbcaaa8bd90021001e00080030032010c1018023000e028414580031a6e02ac5588aab0002002c3e28ce3114a01ec31386372aea11345bf4019802a00640164011800a00e40018d371aee004200cc019000e03da00cc01500060014196800911c634f400c8037007255543a096f300020b8c381819d19a608dc17995ce8033028400180092de6001c063400f804e21fa006c2ef275d000e010800500060054a6d4003880e003c002820300061a940128015003200cc4ed8039002600c4397800d2aaa00bc3e28ce30ea6129445286470c8a0e6c8358d951676219443589a3102e15f2017c00b0e5e004c01c828b2aaa1f1467188a50c8e19145bf845d005e31e2019c0010032005401280030d4a080c203800f014e008c0ba80350066028201ac00100461dac2688d0903862f7c01e82570a72082c8e780bc8067003c002806b156a002c062828b006640d48359085006a23e481d891b12de0d5c1e48cf921f62a0c555813108ba1f145bf8d5e806b002c842906b206a0a2c11d8a8115361f14452839d0a565184435403385162a3c5698aa108ba4c7478b903b0e850066000800b002a009400186a50406101c0078005065a16b40408c1b000e276c01c955500621cbc3e287530032338c4528627073a0e6c835908501165184435852b016a2a3200cc001000a005400180070072003c3978025183655543e280010032228a018c0330009001e55c8000800700040078005065a07a401280150006335460d876b09a234240e18b7b001a00f412b8539088a00c410582dd239e10aa001c015005a101c1018015000600ec050800f000e0094002832d00ee00d201dc00f01422ac455595ed19c500d600080870069001e00783ff000e0fc201ac00101020164490865d0169000e0008015000600b60148004800f003c55a920505160264706903d1e2e36d4340800700fd00a6520834113d90096007809d1569003e00280150a4e003c00fc01529b60012007c001002a003c002832d0ede0b8c01288ed0dbe033400f80bb006a225a012c001001e013c002832d004a0b8c3b78015008a02840148011003e17ecadc823f005a004c31e96f711461ec407a402f868228f2016c001009e026cb798d6d005a1964514402d800200c418a865d0b9d00a600a800f009e011405082e3000a0cb402385f500925bcc014802d100e2dc446083b11a4500b6007804f008a011c002832d002a17d402480a12de600a401f802d0a5e14ec0178169009a033ca2e814900a100be000803f001e013c0228047000a0cb400a85f500920284b798029005a14ec297876f0192266c02680d10632086439a40298052) (q (ReplayFast.packedGroup 4 0xc62007c00b000e00142ef8fa9067628f2005c00729fe0012004c0050012001c9b24009800e000c69b8005002a005c004827d283e1f1407c8001002a00140038017001209f4a0f87c515720042004c005002a001c0078017000600240058001002a001400380172de603cc008c005000e005c00180b91a6d003e0028007002a005c0018d37001e09f4a0f87c5002203e427f8000802300040028007002e000c69b811501b9003e0028007002a005c0018d370012006c060400b811e001e00f8001000634dc0028015000e002c01c80130b4218cc00781c300224fdc2dc844d1315004666a8000801f001400580152aaa000c69b8039000e004c3198ce301aa1cba005c0a10002008c00180070016070c0628d37001e113438a87b10039003e13891551529002e05080010046002c0538007080e000c0078bd9000634dc2ec8069004e016c06e823b19c61f2c3e68107151215ec6e1903b0241003e00080230016001c00a80031a6e003c13881ad0c6620fc43f400f800634dc01580e30bb2009c00780dd0476338c3c287cb0f9a041c5678a47151203b406c90410dda4a0491a400b8002008c00380031a6e0024056810f184a1764005812f0356066402581a4801703a400140078002005400280070efa00a2003c0150006001400c8043000e) (ReplayFast.packedGroup 1 0x105e200040028007001a001400393650002001c002800305de005a001c001001233543be81c3002a002c0078001000634dc002832d240e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2388823 : (runProg 6 (evenMask 217) (s2388823,get4 s2388823 0) p2388823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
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
  intro h43 h58 h59 h60 h61 h64 h89 h94 h107 h122 h125 h188
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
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
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2388823 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z950 u67 67),Z4033,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1584,Z2280⟩,⟨⟨Z457,Z2898,Z457,Z457⟩,⟨(R u70 Z1093 70),Z4102,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1743 u66 66),Z2390⟩,⟨⟨(R u6 Z635 6),Z3321,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u89 Z1263 89),Z1886,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z792,Z3611,Z792,Z792⟩,(R (R (R Z1453 u25 25) u61 61) u157 157),(R Z2035 u8 8),(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2820,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z986,Z4050,Z986,Z986⟩,Z1622,(R Z2326 u125 125)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3178,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨(R Z1132 u151 151),Z4119,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R (R Z1797 u67 67) u107 107),(R Z2433 u107 107)⟩,⟨⟨(R Z682 u94 94),Z3384,(R Z682 u94 94),(R Z682 u94 94)⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u6 Z1923 6),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z849,Z3689,Z849,Z849⟩,Z1493,(R u57 Z2070 57),Z2730⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2843,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1004,(R (R Z4067 u43 43) u107 107),Z1004,Z1004⟩,(R u1 Z1655 1),Z2343⟩,⟨⟨Z565,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z565,Z565⟩,⟨Z1174,Z4139,Z1174,Z1174⟩,Z1830,Z2467⟩,⟨⟨(R u71 Z723 71),Z3446,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u60 Z1385 60),(R u7 Z1962 7),(R u60 Z2649 60)⟩,⟨⟨Z884,Z3769,Z884,Z884⟩,Z1543,(R (R Z2143 u58 58) u170 170),Z2761⟩⟩,⟨⟨⟨Z425,Z2875,Z425,Z425⟩,⟨(R Z1053 u69 69),Z4084,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1715 u2 2),Z2365⟩,⟨⟨(R Z602 u5 5),Z3298,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1204,Z4158,Z1204,Z1204⟩,Z1848,Z2487⟩,⟨⟨(R Z763 u8 8),Z3522,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1412,(R u71 Z2000 71),(R u60 Z2665 60)⟩,⟨⟨(R Z919 u3 3),Z4016,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1564,Z2238,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2807,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z965,Z4037,Z965,Z965⟩,Z1589,Z2289⟩,⟨⟨Z466,Z2902,Z466,Z466⟩,⟨(R Z1105 u94 94),Z4106,(R Z1105 u94 94),(R Z1105 u94 94)⟩,Z1749,(R Z2404 u43 43)⟩,⟨⟨(R u6 Z644 6),Z3328,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z1895,Z2579⟩,⟨⟨(R u1 Z804 1),Z3635,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u89 Z1471 89),Z2042,Z2704⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2829,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z990,Z4054,Z990,Z990⟩,(R Z1634 u94 94),Z2330⟩,⟨⟨Z528,(R (R (R Z3183 u58 58) u61 61) u190 190),Z528,Z528⟩,⟨(R u71 Z1146 71),(R (R Z4124 u43 43) u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1803,Z2439⟩,⟨⟨(R u7 Z694 7),Z3390,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1365,(R u70 Z1935 70),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z858,Z3703,Z858,Z858⟩,Z1499,(R u57 Z2083 57),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2847,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1025 u5 5),Z4071,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1679 65),Z2351⟩,⟨⟨Z572,Z3245,Z572,Z572⟩,⟨(R Z1184 u8 8),Z4143,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1834,Z2471⟩,⟨⟨(R u71 Z730 71),Z3475,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1389,(R u7 Z1971 7),Z2653⟩,⟨⟨(R Z894 u66 66),Z3811,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1547,Z2161,Z2766⟩⟩,⟨⟨⟨Z433,(R (R Z2884 u64 64) u184 184),Z433,Z433⟩,⟨(R u6 Z1060 6),Z4089,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1720,Z2369⟩,⟨⟨Z612,Z3305,Z612,Z612⟩,⟨(R Z1213 u72 72),Z4164,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1852,(R u57 Z2497 57)⟩,⟨⟨Z771,Z3547,Z771,Z771⟩,(R Z1423 u124 124),Z2005,Z2676⟩,⟨⟨Z926,Z4020,Z926,Z926⟩,Z1569,(R u60 Z2242 60),Z2787⟩⟩⟩,⟨⟨⟨⟨Z141,Z2811,Z141,Z141⟩,⟨(R Z976 u148 148),Z4041,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z474,Z2907,Z474,Z474⟩,⟨(R u7 Z1118 7),Z4111,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1769 u3 3),Z2412⟩,⟨⟨(R u6 Z651 6),Z3359,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1295 u58 58) u154 154),Z1905,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3644,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1484,Z2049,Z2713⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2834,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z996,Z4058,Z996,Z996⟩,Z1638,Z2334⟩,⟨⟨(R Z550 u140 140),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u71 Z1153 71),(R (R Z4128 u43 43) u107 107),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1820 u164 164),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u7 Z701 7),Z3417,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1377,(R u70 Z1944 70),Z2639⟩,⟨⟨(R Z868 u2 2),Z3747,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1534,Z2124,Z2753⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2854,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1032,Z4076,Z1032,Z1032⟩,Z1696,Z2356⟩,⟨⟨Z577,(R (R Z3258 u123 123) u125 125),Z577,Z577⟩,⟨Z1190,Z4148,Z1190,Z1190⟩,Z1838,Z2478⟩,⟨⟨Z746,Z3495,Z746,Z746⟩,(R u60 Z1393 60),(R u7 Z1977 7),Z2657⟩,⟨⟨Z900,Z3818,Z900,Z900⟩,Z1553,(R (R Z2167 u105 105) u122 122),Z2771⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2888,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1069 6),Z4093,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1725,Z2377⟩,⟨⟨Z619,(R Z3312 u124 124),Z619,Z619⟩,(R u121 (R u89 Z1249 89) 121),(R Z1874 u5 5),(R u57 Z2505 57)⟩,⟨⟨Z778,Z3598,Z778,Z778⟩,(R Z1427 u124 124),Z2017,Z2683⟩,⟨⟨Z933,Z4024,Z933,Z933⟩,Z1573,Z2264,Z2792⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2815,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z980,Z4046,Z980,Z980⟩,Z1618,Z2311⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z2911,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,⟨(R u7 Z1126 7),Z4115,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1778,Z2424⟩,⟨⟨(R u70 Z668 70),Z3376,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1321 u94 94) u122 122),(R u6 Z1915 6),Z2594⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z3663,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1488,(R Z2060 u72 72),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2838,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1000,Z4063,Z1000,Z1000⟩,(R u1 Z1647 1),Z2339⟩,⟨⟨Z554,(R (R Z3210 u94 94) u122 122),Z554,Z554⟩,⟨Z1163,Z4133,Z1163,Z1163⟩,Z1826,Z2463⟩,⟨⟨(R u71 Z714 71),Z3427,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1381,(R u70 Z1950 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z876,Z3754,Z876,Z876⟩,Z1538,(R (R Z2138 u58 58) u170 170),Z2757⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z2858,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,⟨Z1043,(R (R Z4080 u43 43) u107 107),Z1043,Z1043⟩,Z1704,Z2360⟩,⟨⟨Z590,(R (R Z3263 u123 123) u125 125),Z590,Z590⟩,⟨Z1196,Z4153,Z1196,Z1196⟩,Z1842,Z2483⟩,⟨⟨Z755,Z3505,Z755,Z755⟩,Z1402,(R u71 Z1993 71),(R u60 Z2661 60)⟩,⟨⟨Z907,Z3854,Z907,Z907⟩,Z1560,Z2234,Z2778⟩⟩,⟨⟨⟨Z450,Z2893,Z450,Z450⟩,⟨(R u6 Z1076 6),Z4097,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1733,Z2382⟩,⟨⟨(R Z628 u69 69),Z3317,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u121 (R u89 Z1257 89) 121),Z1880,Z2547⟩,⟨⟨(R Z787 u72 72),Z3603,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1436,Z2025,Z2692⟩,⟨⟨Z942,Z4028,Z942,Z942⟩,Z1579,(R (R Z2273 u107 107) u124 124),Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2804,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,Z4034,Z951,Z951⟩,Z1585,Z2281⟩,⟨⟨Z459,Z2899,Z459,Z459⟩,⟨(R u70 Z1095 70),(R (R Z4103 u43 43) u107 107),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1744 u66 66),Z2392⟩,⟨⟨(R u6 Z638 6),Z3323,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1269,Z1889,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u1 Z795 1),Z3613,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R (R Z1454 u25 25) u61 61) u157 157),(R Z2036 u8 8),(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2821,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z987,Z4051,Z987,Z987⟩,Z1623,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,⟨(R u71 Z1139 71),Z4121,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1798 u67 67) u107 107),(R Z2434 u107 107)⟩,⟨⟨Z686,Z3385,Z686,Z686⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u6 Z1924 6),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z850,Z3690,Z850,Z850⟩,Z1494,(R u57 Z2072 57),Z2736⟩⟩,⟨⟨⟨Z368,Z2844,Z368,Z368⟩,⟨Z1013,Z4068,Z1013,Z1013⟩,(R u1 Z1656 1),Z2345⟩,⟨⟨Z566,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z566,Z566⟩,⟨Z1176,Z4140,Z1176,Z1176⟩,Z1831,Z2468⟩,⟨⟨(R u71 Z726 71),Z3469,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1386,(R u7 Z1965 7),Z2650⟩,⟨⟨Z886,Z3773,Z886,Z886⟩,Z1544,Z2154,Z2762⟩⟩,⟨⟨⟨Z427,(R (R Z2880 u64 64) u184 184),Z427,Z427⟩,⟨(R Z1055 u69 69),Z4085,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1716 u2 2),Z2366⟩,⟨⟨Z607,Z3299,Z607,Z607⟩,⟨Z1207,Z4160,Z1207,Z1207⟩,Z1849,(R u57 Z2490 57)⟩,⟨⟨Z766,Z3524,Z766,Z766⟩,Z1413,(R u71 Z2002 71),Z2666⟩,⟨⟨(R Z921 u3 3),Z4017,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1565,(R u60 Z2239 60),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2808,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z972 u148 148),(R (R Z4038 u43 43) u107 107),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1590,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R Z468 u66 66),Z2903,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨Z1110,Z4107,Z1110,Z1110⟩,Z1752,(R Z2408 u43 43)⟩,⟨⟨(R u6 Z647 6),Z3351,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R Z1900 u69 69),Z2580⟩,⟨⟨(R u1 Z808 1),Z3639,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1478 u94 94) u125 125),Z2043,Z2706⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2830,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z4055,Z992,Z992⟩,(R Z1635 u94 94),Z2331⟩,⟨⟨Z532,(R (R (R Z3184 u58 58) u64 64) u190 190),Z532,Z532⟩,⟨(R u71 Z1148 71),(R (R Z4125 u43 43) u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1806,Z2440⟩,⟨⟨(R u7 Z695 7),Z3412,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1373 u123 123),(R u70 Z1938 70),Z2626⟩,⟨⟨Z860,Z3742,Z860,Z860⟩,Z1500,(R Z2086 u43 43),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2849,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1027 u5 5),Z4072,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1687 u105 105) u113 113),Z2352⟩,⟨⟨Z574,Z3246,Z574,Z574⟩,⟨(R Z1186 u8 8),Z4145,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1835,Z2474⟩,⟨⟨(R u71 Z732 71),Z3488,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u60 Z1390 60),(R u7 Z1973 7),Z2654⟩,⟨⟨(R Z895 u66 66),Z3813,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1549,(R (R Z2164 u105 105) u122 122),Z2767⟩⟩,⟨⟨⟨Z434,(R (R Z2885 u64 64) u184 184),Z434,Z434⟩,⟨(R u6 Z1063 6),Z4090,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1721,Z2371⟩,⟨⟨Z613,Z3306,Z613,Z613⟩,⟨(R Z1214 u72 72),Z4167,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1860,(R u57 Z2499 57)⟩,⟨⟨Z772,Z3550,Z772,Z772⟩,(R Z1424 u124 124),Z2011,Z2677⟩,⟨⟨Z928,Z4021,Z928,Z928⟩,Z1570,(R u60 Z2243 60),Z2788⟩⟩⟩,⟨⟨⟨⟨Z161,Z2812,Z161,Z161⟩,⟨(R Z977 u148 148),Z4042,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z477,Z2908,Z477,Z477⟩,⟨(R u7 Z1120 7),Z4112,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1772 u3 3) u43 43),Z2416⟩,⟨⟨(R u6 Z653 6),Z3372,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u89 Z1298 89),(R u6 Z1909 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u65 Z824 65),Z3645,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1485,Z2051,Z2719⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2835,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z997,Z4059,Z997,Z997⟩,(R Z1639 u94 94),Z2335⟩,⟨⟨(R Z551 u140 140),(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u71 Z1155 71),(R (R Z4130 u43 43) u107 107),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1823 u164 164),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z703 7),Z3422,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1378,(R u70 Z1946 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z872,Z3749,Z872,Z872⟩,Z1535,Z2126,Z2754⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2855,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1034,Z4077,Z1034,Z1034⟩,Z1698,Z2357⟩,⟨⟨Z578,(R (R Z3259 u123 123) u125 125),Z578,Z578⟩,⟨Z1191,Z4149,Z1191,Z1191⟩,Z1839,Z2479⟩,⟨⟨Z749,Z3498,Z749,Z749⟩,(R u60 Z1394 60),(R u7 Z1978 7),(R u60 Z2658 60)⟩,⟨⟨Z902,Z3823,Z902,Z902⟩,Z1555,(R (R Z2168 u105 105) u122 122),Z2775⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2890,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1071 6),Z4094,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1727,Z2379⟩,⟨⟨Z622,(R Z3313 u124 124),Z622,Z622⟩,(R u121 (R u89 Z1251 89) 121),(R Z1875 u5 5),(R u57 Z2506 57)⟩,⟨⟨Z781,Z3599,Z781,Z781⟩,Z1428,Z2019,Z2685⟩,⟨⟨Z935,Z4025,Z935,Z935⟩,Z1575,Z2267,Z2793⟩⟩⟩,⟨⟨⟨⟨Z187,Z2817,Z187,Z187⟩,⟨Z981,Z4047,Z981,Z981⟩,Z1619,Z2317⟩,⟨⟨Z501,(R u57 Z2926 57),Z501,Z501⟩,⟨(R u7 Z1127 7),Z4116,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1784,(R Z2429 u107 107)⟩,⟨⟨(R u70 Z670 70),Z3378,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1322,(R u6 Z1918 6),Z2607⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z3665,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1490,(R Z2061 u72 72),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2839,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4064,Z1001,Z1001⟩,(R u1 Z1649 1),Z2340⟩,⟨⟨Z557,Z3211,Z557,Z557⟩,⟨Z1168,Z4135,Z1168,Z1168⟩,Z1827,Z2464⟩,⟨⟨(R u71 Z717 71),Z3441,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u60 Z1382 60),(R u70 Z1951 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z878,Z3756,Z878,Z878⟩,Z1539,(R (R Z2140 u58 58) u170 170),Z2758⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z2859,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,⟨Z1045,Z4081,Z1045,Z1045⟩,Z1705,Z2361⟩,⟨⟨Z596,Z3292,Z596,Z596⟩,⟨Z1198,Z4154,Z1198,Z1198⟩,Z1845,Z2484⟩,⟨⟨Z758,Z3517,Z758,Z758⟩,Z1406,(R u71 Z1994 71),(R u60 Z2662 60)⟩,⟨⟨Z911,Z3866,Z911,Z911⟩,Z1561,(R u60 Z2235 60),Z2780⟩⟩,⟨⟨⟨Z451,Z2895,Z451,Z451⟩,⟨(R u6 Z1077 6),Z4098,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,Z2384⟩,⟨⟨(R Z631 u69 69),Z3318,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u121 (R u89 Z1258 89) 121),Z1881,Z2548⟩,⟨⟨(R Z789 u72 72),Z3606,(R Z789 u72 72),(R Z789 u72 72)⟩,(R (R Z1449 u25 25) u157 157),Z2028,(R Z2694 u124 124)⟩,⟨⟨(R Z945 u67 67),Z4030,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1581,(R (R Z2274 u107 107) u124 124),Z2800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z4035,Z952,Z952⟩,Z1586,Z2283⟩,⟨⟨Z460,Z2900,Z460,Z460⟩,⟨(R u70 Z1099 70),Z4104,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1745 u66 66),Z2396⟩,⟨⟨(R u6 Z641 6),Z3325,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1280,Z1890,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u1 Z798 1),Z3632,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u89 Z1466 89),Z2038,Z2700⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2823,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z988,Z4052,Z988,Z988⟩,Z1632,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,⟨(R u71 Z1142 71),Z4122,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1799,Z2435⟩,⟨⟨(R u7 Z688 7),Z3386,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R u6 Z1925 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z854,Z3696,Z854,Z854⟩,Z1496,(R u57 Z2074 57),Z2742⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2845,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1019,Z4069,Z1019,Z1019⟩,(R u65 Z1670 65),Z2346⟩,⟨⟨Z568,(R (R (R Z3236 u59 59) u64 64) u191 191),Z568,Z568⟩,⟨Z1178,Z4141,Z1178,Z1178⟩,Z1832,Z2469⟩,⟨⟨(R u71 Z727 71),Z3470,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1387,(R u7 Z1967 7),Z2651⟩,⟨⟨Z889,Z3774,Z889,Z889⟩,Z1545,Z2156,Z2764⟩⟩,⟨⟨⟨Z428,(R (R Z2881 u64 64) u184 184),Z428,Z428⟩,⟨(R Z1056 u69 69),Z4086,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1717 u2 2),Z2367⟩,⟨⟨Z609,Z3300,Z609,Z609⟩,⟨(R Z1210 u72 72),Z4161,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1850,(R u57 Z2493 57)⟩,⟨⟨Z768,Z3545,Z768,Z768⟩,Z1415,(R u71 Z2003 71),(R u60 Z2667 60)⟩,⟨⟨(R Z924 u3 3),Z4018,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1566,(R u60 Z2240 60),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2809,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z973 u148 148),Z4039,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1595,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R Z469 u66 66),Z2904,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1113 7),Z4108,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1758,Z2410⟩,⟨⟨(R u6 Z648 6),Z3352,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R Z1901 u69 69),Z2583⟩,⟨⟨(R u1 Z811 1),Z3641,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1482,Z2045,Z2707⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2832,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,Z4056,Z993,Z993⟩,(R Z1636 u94 94),Z2332⟩,⟨⟨Z538,Z3198,Z538,Z538⟩,⟨(R u71 Z1150 71),(R (R Z4126 u43 43) u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1812,Z2444⟩,⟨⟨(R u7 Z697 7),Z3413,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1375,(R u70 Z1940 70),Z2627⟩,⟨⟨Z863,Z3743,Z863,Z863⟩,Z1502,Z2117,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2850,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1028 u5 5),Z4073,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1693,Z2353⟩,⟨⟨Z575,Z3247,Z575,Z575⟩,⟨(R Z1187 u8 8),Z4146,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1836,Z2475⟩,⟨⟨Z735,Z3489,Z735,Z735⟩,(R u60 Z1391 60),(R u7 Z1974 7),(R u60 Z2655 60)⟩,⟨⟨(R Z896 u66 66),Z3816,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1550,(R Z2165 u105 105),Z2768⟩⟩,⟨⟨⟨Z437,Z2886,Z437,Z437⟩,⟨(R u6 Z1065 6),Z4091,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1722,Z2372⟩,⟨⟨Z616,Z3310,Z616,Z616⟩,(R Z1215 u72 72),Z1866,(R u57 Z2502 57)⟩,⟨⟨Z775,Z3581,Z775,Z775⟩,(R Z1425 u124 124),Z2013,Z2679⟩,⟨⟨Z929,(R (R Z4022 u43 43) u107 107),Z929,Z929⟩,Z1571,Z2260,Z2790⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2813,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z978,Z4043,Z978,Z978⟩,(R (R Z1612 u64 64) u160 160),Z2304⟩,⟨⟨Z480,Z2909,Z480,Z480⟩,⟨(R u7 Z1122 7),(R (R Z4113 u43 43) u107 107),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1773,Z2418⟩,⟨⟨(R u70 Z661 70),Z3373,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u89 Z1303 89),(R u6 Z1912 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z3651,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1486,Z2054,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2836,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z4061,Z998,Z998⟩,Z1640,Z2336⟩,⟨⟨(R Z552 u140 140),(R (R Z3208 u94 94) u125 125),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u71 Z1156 71),(R (R Z4131 u43 43) u107 107),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1824 u164 164),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z704 7),Z3424,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u60 Z1379 60),(R u70 Z1947 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z873,Z3750,Z873,Z873⟩,Z1536,Z2128,Z2755⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z2856,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,⟨Z1037,Z4078,Z1037,Z1037⟩,Z1699,Z2358⟩,⟨⟨Z579,(R (R Z3260 u123 123) u125 125),Z579,Z579⟩,⟨Z1193,Z4151,Z1193,Z1193⟩,Z1840,Z2480⟩,⟨⟨Z751,Z3500,Z751,Z751⟩,(R u60 Z1395 60),(R u71 Z1988 71),Z2659⟩,⟨⟨Z903,Z3824,Z903,Z903⟩,Z1558,(R Z2169 u122 122),Z2776⟩⟩,⟨⟨⟨(R Z446 u2 2),Z2891,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1073 6),Z4095,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1730,Z2380⟩,⟨⟨Z625,(R Z3315 u124 124),Z625,Z625⟩,(R u121 (R u89 Z1252 89) 121),(R Z1878 u5 5),Z2511⟩,⟨⟨Z784,Z3601,Z784,Z784⟩,Z1430,Z2022,Z2686⟩,⟨⟨Z937,Z4026,Z937,Z937⟩,Z1576,(R (R Z2270 u107 107) u124 124),Z2794⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2818,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z984,Z4048,Z984,Z984⟩,Z1620,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z503,(R (R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61) u185 185),Z503,Z503⟩,⟨(R u7 Z1129 7),Z4117,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1794 u67 67) u107 107),(R Z2430 u107 107)⟩,⟨⟨(R u70 Z674 70),Z3380,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1339,(R u6 Z1920 6),Z2610⟩,⟨⟨Z845,Z3668,Z845,Z845⟩,Z1491,(R Z2062 u72 72),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2840,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4065,Z1002,Z1002⟩,(R u1 Z1650 1),Z2341⟩,⟨⟨Z560,Z3231,Z560,Z560⟩,⟨Z1170,Z4136,Z1170,Z1170⟩,Z1828,Z2465⟩,⟨⟨(R u71 Z720 71),Z3443,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1383,Z1952,Z2647⟩,⟨⟨Z880,Z3757,Z880,Z880⟩,Z1540,(R (R Z2141 u58 58) u170 170),Z2759⟩⟩,⟨⟨⟨Z421,Z2862,Z421,Z421⟩,⟨Z1048,Z4082,Z1048,Z1048⟩,Z1707,Z2362⟩,⟨⟨Z599,Z3293,Z599,Z599⟩,⟨Z1200,Z4156,Z1200,Z1200⟩,Z1846,Z2485⟩,⟨⟨(R Z760 u8 8),Z3519,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1407,(R u71 Z1997 71),Z2663⟩,⟨⟨Z913,Z3868,Z913,Z913⟩,Z1562,Z2236,Z2781⟩⟩,⟨⟨⟨Z453,Z2896,Z453,Z453⟩,⟨(R u70 Z1086 70),Z4100,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1741 u66 66),Z2385⟩,⟨⟨(R Z632 u69 69),Z3319,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u121 (R u89 Z1260 89) 121),Z1883,Z2551⟩,⟨⟨(R Z790 u72 72),Z3608,(R Z790 u72 72),(R Z790 u72 72)⟩,(R (R (R Z1450 u25 25) u61 61) u157 157),(R Z2033 u8 8),(R Z2695 u124 124)⟩,⟨⟨(R Z947 u67 67),Z4031,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1582,Z2276,Z2801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2806,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z958,Z4036,Z958,Z958⟩,Z1587,Z2287⟩,⟨⟨Z463,Z2901,Z463,Z463⟩,⟨(R u70 Z1102 70),Z4105,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,Z2398⟩,⟨⟨(R u6 Z642 6),Z3327,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1286,Z1892,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z802 1),Z3633,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1468,Z2040,Z2701⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2824,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z989,(R (R Z4053 u43 43) u107 107),Z989,Z989⟩,Z1633,Z2329⟩,⟨⟨Z527,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z527,Z527⟩,⟨(R u71 Z1144 71),(R (R Z4123 u43 43) u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1800,Z2437⟩,⟨⟨(R u7 Z691 7),Z3388,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u89 Z1359 89),(R Z1926 u166 166),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z856,Z3697,Z856,Z856⟩,Z1497,(R u57 Z2081 57),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2846,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1022,Z4070,Z1022,Z1022⟩,(R u65 Z1673 65),Z2348⟩,⟨⟨Z569,(R (R (R Z3237 u59 59) u61 61) u191 191),Z569,Z569⟩,⟨Z1181,Z4142,Z1181,Z1181⟩,Z1833,Z2470⟩,⟨⟨(R u71 Z729 71),Z3472,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u60 Z1388 60),(R u7 Z1968 7),(R u60 Z2652 60)⟩,⟨⟨(R Z892 u66 66),Z3810,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1546,Z2158,Z2765⟩⟩,⟨⟨⟨Z431,(R (R Z2883 u64 64) u184 184),Z431,Z431⟩,⟨Z1057,Z4088,Z1057,Z1057⟩,(R Z1718 u2 2),Z2368⟩,⟨⟨Z610,Z3304,Z610,Z610⟩,⟨(R Z1212 u72 72),Z4163,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1851,(R u57 Z2496 57)⟩,⟨⟨Z769,Z3546,Z769,Z769⟩,Z1418,(R u71 Z2004 71),Z2674⟩,⟨⟨Z925,Z4019,Z925,Z925⟩,Z1567,Z2241,Z2786⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2810,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z975 u148 148),Z4040,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1601,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R Z472 u66 66),Z2906,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1116 7),Z4109,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1768 u3 3) u43 43),Z2411⟩,⟨⟨(R u6 Z650 6),Z3353,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R Z1902 u69 69),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R (R Z814 u25 25) u145 145),Z3642,(R (R Z814 u25 25) u145 145),(R (R Z814 u25 25) u145 145)⟩,Z1483,Z2048,Z2712⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2833,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z4057,Z995,Z995⟩,(R Z1637 u94 94),Z2333⟩,⟨⟨Z540,(R (R Z3205 u122 122) u125 125),Z540,Z540⟩,⟨(R u71 Z1152 71),(R (R Z4127 u43 43) u107 107),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1814,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z700 7),Z3415,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1376,(R u70 Z1941 70),Z2630⟩,⟨⟨(R Z866 u2 2),Z3746,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1505,Z2122,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2853,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1031,Z4075,Z1031,Z1031⟩,Z1695,Z2354⟩,⟨⟨Z576,Z3257,Z576,Z576⟩,⟨(R Z1189 u8 8),Z4147,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1837,Z2476⟩,⟨⟨Z739,Z3491,Z739,Z739⟩,Z1392,(R u7 Z1976 7),(R u60 Z2656 60)⟩,⟨⟨Z898,Z3817,Z898,Z898⟩,Z1552,(R (R Z2166 u105 105) u122 122),Z2770⟩⟩,⟨⟨⟨Z440,Z2887,Z440,Z440⟩,⟨(R u6 Z1067 6),(R (R Z4092 u43 43) u107 107),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1724,Z2374⟩,⟨⟨Z618,(R Z3311 u124 124),Z618,Z618⟩,(R u121 (R u89 Z1246 89) 121),Z1869,(R u57 Z2503 57)⟩,⟨⟨Z777,Z3586,Z777,Z777⟩,(R Z1426 u124 124),Z2016,Z2680⟩,⟨⟨Z931,Z4023,Z931,Z931⟩,Z1572,Z2262,Z2791⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2814,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z979,Z4044,Z979,Z979⟩,(R (R Z1613 u64 64) u160 160),Z2306⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z2910,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨(R u7 Z1124 7),Z4114,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1775,Z2422⟩,⟨⟨(R u70 Z664 70),Z3375,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1309,(R u6 Z1914 6),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z830 65),Z3661,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,(R Z2059 u72 72),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2837,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z4062,Z999,Z999⟩,(R u1 Z1644 1),Z2337⟩,⟨⟨(R Z553 u140 140),(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1158,Z4132,Z1158,Z1158⟩,(R Z1825 u164 164),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 Z706 7),Z3425,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1380,(R u70 Z1949 70),(R Z2643 u113 113)⟩,⟨⟨Z875,Z3752,Z875,Z875⟩,Z1537,Z2135,Z2756⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2857,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1039,Z4079,Z1039,Z1039⟩,Z1701,Z2359⟩,⟨⟨Z580,(R Z3261 u125 125),Z580,Z580⟩,⟨Z1194,Z4152,Z1194,Z1194⟩,Z1841,Z2482⟩,⟨⟨Z752,Z3501,Z752,Z752⟩,Z1396,(R u71 Z1991 71),Z2660⟩,⟨⟨Z905,Z3825,Z905,Z905⟩,Z1559,Z2223,Z2777⟩⟩,⟨⟨⟨Z448,Z2892,Z448,Z448⟩,⟨(R u6 Z1074 6),Z4096,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1731,Z2381⟩,⟨⟨(R Z627 u69 69),(R Z3316 u124 124),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u121 (R u89 Z1255 89) 121),Z1879,Z2541⟩,⟨⟨(R Z786 u72 72),Z3602,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1431,Z2023,Z2689⟩,⟨⟨Z939,Z4027,Z939,Z939⟩,Z1578,(R (R Z2272 u107 107) u124 124),Z2796⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2819,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z985,Z4049,Z985,Z985⟩,Z1621,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z506,Z3158,Z506,Z506⟩,⟨(R u7 Z1130 7),Z4118,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1796 u67 67) u107 107),(R Z2431 u107 107)⟩,⟨⟨(R u70 Z677 70),Z3382,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u6 Z1921 6),Z2613⟩,⟨⟨Z847,Z3670,Z847,Z847⟩,Z1492,(R Z2063 u72 72),Z2729⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2841,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4066,Z1003,Z1003⟩,(R u1 Z1653 1),Z2342⟩,⟨⟨Z564,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z564,Z564⟩,⟨Z1172,Z4138,Z1172,Z1172⟩,Z1829,Z2466⟩,⟨⟨(R u71 Z721 71),Z3445,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u60 Z1384 60),Z1958,Z2648⟩,⟨⟨Z882,Z3767,Z882,Z882⟩,Z1541,(R (R Z2142 u58 58) u170 170),Z2760⟩⟩,⟨⟨⟨Z424,Z2863,Z424,Z424⟩,⟨(R Z1051 u69 69),Z4083,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,Z2363⟩,⟨⟨(R Z601 u5 5),Z3294,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1202,Z4157,Z1202,Z1202⟩,Z1847,Z2486⟩,⟨⟨(R Z761 u8 8),Z3521,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1409,(R u71 Z1999 71),(R u60 Z2664 60)⟩,⟨⟨Z916,Z4015,Z916,Z916⟩,Z1563,(R u60 Z2237 60),Z2782⟩⟩,⟨⟨⟨Z454,Z2897,Z454,Z454⟩,⟨(R u70 Z1089 70),Z4101,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1742 u66 66),Z2386⟩,⟨⟨Z633,Z3320,Z633,Z633⟩,(R u121 (R u89 Z1261 89) 121),Z1884,Z2560⟩,⟨⟨(R Z791 u72 72),Z3610,(R Z791 u72 72),(R Z791 u72 72)⟩,(R (R (R Z1451 u25 25) u61 61) u157 157),(R Z2034 u8 8),(R Z2697 u124 124)⟩,⟨⟨(R Z948 u67 67),Z4032,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1583,Z2277,Z2802⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2388823 ok2388823)
