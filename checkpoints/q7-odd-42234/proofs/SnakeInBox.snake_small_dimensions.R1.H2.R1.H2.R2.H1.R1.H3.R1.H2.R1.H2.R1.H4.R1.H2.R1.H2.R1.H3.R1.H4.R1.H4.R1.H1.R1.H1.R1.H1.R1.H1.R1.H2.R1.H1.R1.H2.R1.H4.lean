import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303956250817) (lf 155653) (lf 155653)) (node (lf 127004935774371) (lf 1187975) (lf 127004935774371) (lf 127004935774371)) (lf 106115557187741) (lf 123710025212113)) (node (node (lf 1695879) (lf 3375401) (lf 1695879) (lf 1695879)) (node (lf 3288703013) (lf 16912621692) (lf 3288703013) (lf 3288703013)) (lf 106115557171377) (lf 66528037642343)) (node (node (lf 50029725442067) (lf 3359055) (lf 50029725442067) (lf 50029725442067)) (node (lf 3691421747) (lf 136351925076026) (lf 3691421747) (lf 3691421747)) (lf 5436448843) (lf 62129722662957)) (node (node (lf 87046201075363972919820304) (lf 3375481) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 66524816023593) (lf 14899789974) (lf 13577312605488510992432))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 31339370061863) (lf 1106004) (lf 31339370061863) (lf 31339370061863)) (lf 9298023808194401697948) (lf 6778806307)) (node (node (lf 1812127763) (lf 3375413) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 98967321215016) (lf 15906349229) (lf 15906349229)) (lf 5033746499) (lf 132506789404901)) (node (node (lf 4093911069) (lf 3178845) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608782372) (lf 15435874376) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832771277) (lf 139104127639757)) (node (node (lf 2886000675) (lf 3383707) (lf 2886000675) (lf 2886000675)) (lf 106115288703129) (lf 1558297154291458122) (lf 132507057660081))) (node (node (node (lf 756683911430455428) (lf 3260687) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128105521160357) (lf 16912539772) (lf 128105521160357) (lf 128105521160357)) (lf 4228341807) (lf 13134568226422339960868)) (node (node (lf 99516339658901) (lf 3506491) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 105565196386356) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 61030211084387)) (node (node (lf 8117414157133615939732) (lf 3424613) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638307581975) (lf 15704342618) (lf 34638307581975) (lf 34638307581975)) (lf 100949364644900102929465414) (lf 7584211051)) (node (node (lf 55528894341157) (lf 11274616837) (lf 55528894341157) (lf 55528894341157)) (lf 34638576115739) (lf 68725987057749) (lf 17181909176))) (node (node (node (lf 1679517) (lf 3277083) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 1187924) (lf 129204361732267) (lf 129204361732267)) (lf 860289795624386718) (lf 13208364209916567142438)) (node (node (lf 13745439023113) (lf 3490115) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446953) (lf 123157516910646) (lf 62126769446953) (lf 62126769446953)) (lf 44535120437257) (lf 130857723322538)) (node (node (lf 14966595743) (lf 3285391) (lf 14966595743) (lf 14966595743)) (node (lf 31339772813353) (lf 131956831289446) (lf 31339772813353) (lf 31339772813353)) (lf 62128917192777) (lf 132507192090831)) (node (node (lf 8412526040113556504708) (lf 15033171973) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 33539064504365) (lf 6510338079) (lf 1153060608667254972)))) (node (node (node (node (lf 548883) (lf 1157563659344281792) (lf 548883) (lf 548883)) (node (lf 100617059360931) (lf 11275395112) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021045) (lf 141302345490593)) (node (node (lf 927837191354318982) (lf 3522857) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 102264782405656) (lf 7315234853) (lf 7315234853)) (lf 141300197728417) (lf 66527500754985)) (node (node (lf 10404224882845128286226) (lf 3342673) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959873587) (lf 12885639232) (lf 3959873587) (lf 3959873587)) (lf 5436448837) (lf 68726792429613)) (node (node (lf 123708011454623) (lf 3473785) (lf 123708011454623) (lf 123708011454623)) (lf 94300641436780481776779288) (lf 8120868937) (lf 13577312604388730732592))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 57728186064937) (lf 15033491552) (lf 57728186064937) (lf 57728186064937)) (lf 1564735) (lf 7181459523)) (node (node (lf 15944596496403) (lf 3506485) (lf 15944596496403) (lf 15944596496403)) (node (lf 3288719399) (lf 11274879016) (lf 3288719399) (lf 3288719399)) (lf 1613893) (lf 132506789404841)) (node (node (lf 6241624093) (lf 3318163) (lf 6241624093) (lf 6241624093)) (node (lf 11363464596172608667668) (lf 16912449608) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 132507057823917)) (node (node (lf 6644129827) (lf 3506559) (lf 6644129827) (lf 6644129827)) (lf 136901614280857) (lf 1558297154224209946) (lf 9445818464107210014896))) (node (node (node (lf 237573) (lf 3178773) (lf 237573) (lf 237573)) (node (lf 8560081976655523119240) (lf 11275477032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 96111964126363120197550110) (lf 129757943210148)) (node (node (lf 30238247673875) (lf 3277117) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 123157382692916) (lf 12819226791) (lf 12819226791)) (lf 12027628456416746422278) (lf 59930565173291)) (node (node (lf 4228128799) (lf 3359079) (lf 4228128799) (lf 4228128799)) (node (lf 11437260579666835849238) (lf 125359358771296) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040730831) (lf 62129856897071)) (node (node (lf 95119098552483) (lf 12214255621) (lf 95119098552483) (lf 95119098552483)) (lf 11584825526706189451290) (lf 68725718556749) (lf 68726792364093))) (node (node (node (lf 385041) (lf 3178785) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 15033573472) (lf 102816082649251) (lf 102816082649251)) (lf 35738222010417) (lf 128108608413863)) (node (node (lf 1677893641) (lf 3342661) (lf 1677893641) (lf 1677893641)) (node (lf 91882494649641645356941328) (lf 131953610063926) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1663051) (lf 1941613)) (node (node (lf 12819095703) (lf 3408241) (lf 12819095703) (lf 12819095703)) (node (lf 35737953558553) (lf 136355146301546) (lf 35737953558553) (lf 35737953558553)) (lf 132506252353743) (lf 131407411994831)) (node (node (lf 56627600613411) (lf 15435874309) (lf 56627600613411) (lf 56627600613411)) (lf 68723570860061) (lf 15101321423) (lf 25636487262)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 12214919222) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557138589) (lf 1013431976714698912)) (node (node (lf 663569) (lf 3260715) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 10201284632) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595545776) (lf 62129454227497)) (node (node (lf 12483526811) (lf 3490133) (lf 12483526811) (lf 12483526811)) (node (lf 3959840787) (lf 128655746220096) (lf 3959840787) (lf 3959840787)) (lf 7315497029) (lf 110016824881924623227781164)) (node (node (lf 123708011454617) (lf 3375485) (lf 123708011454617) (lf 123708011454617)) (lf 136901614297269) (lf 6510157849) (lf 132507192074449))) (node (node (node (lf 1122439) (lf 3195149) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 15436144742) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356211759) (lf 57731139264549)) (node (node (lf 46731190509587) (lf 3424567) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243499) (lf 125355600674856) (lf 4228243499) (lf 4228243499)) (lf 46734412161093) (lf 136904835899561)) (node (node (lf 12684861595) (lf 3490145) (lf 12684861595) (lf 12684861595)) (node (lf 103366442524820) (lf 15435874388) (lf 103366442524820) (lf 103366442524820)) (lf 6376005711) (lf 139104127590573)) (node (node (lf 93469629776035) (lf 1089543) (lf 93469629776035) (lf 93469629776035)) (lf 136901614182553) (lf 68725987057755) (lf 9445818463007429755056))) (node (node (node (lf 9887797121271134814212) (lf 3162391) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 12215001142) (lf 1400875) (lf 1400875)) (lf 106115691372719) (lf 1892455)) (node (node (lf 10256632912558071889926) (lf 3277119) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (lf 44535120453701) (lf 58830516477995)) (node (node (lf 6375596059) (lf 3539303) (lf 6375596059) (lf 6375596059)) (node (lf 105015642742935) (lf 136354475212896) (lf 105015642742935) (lf 105015642742935)) (lf 16040714439) (lf 61030076833871)) (node (node (lf 125906229436579) (lf 12885426181) (lf 125906229436579) (lf 125906229436579)) (lf 855787295844155546) (lf 139103322218653) (lf 1711436585126035516))) (node (node (node (lf 647199) (lf 3178789) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 15436226662) (lf 837765199746654370) (lf 837765199746654370)) (lf 11806208975238511067168) (lf 1071984270166769830)) (node (node (lf 88520954912905) (lf 3342663) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607919) (lf 12482838586) (lf 132504104607919) (lf 132504104607919)) (lf 50033081278531) (lf 62129722712109)) (node (node (lf 1318945) (lf 3539313) (lf 1318945) (lf 1318945)) (node (lf 66524279136281) (lf 138555109113976) (lf 66524279136281) (lf 66524279136281)) (lf 6241820741) (lf 1076488969238724782)) (node (node (lf 56628003266595) (lf 16107044869) (lf 56628003266595) (lf 56628003266595)) (lf 68723839311917) (lf 6510338141) (lf 210014103650366)))) (node (node (node (node (lf 172037) (lf 3293443) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 12886007872) (lf 1384489) (lf 1384489)) (lf 139100905971885) (lf 1153045214430625952)) (node (node (lf 1712273) (lf 3211569) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 128653061865496) (lf 12685025453) (lf 12685025453)) (lf 9445602263833815416992) (lf 66528037642313)) (node (node (lf 1946378261) (lf 3359067) (lf 1946378261) (lf 1946378261)) (node (lf 33538661834789) (lf 688200) (lf 33538661834789) (lf 33538661834789)) (lf 13758980293) (lf 132507057873069)) (node (node (lf 2617548835) (lf 3473789) (lf 2617548835) (lf 2617548835)) (lf 101717107875993) (lf 1549304248956157976) (lf 141303419347177))) (node (node (node (lf 40134926082057) (lf 3326221) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 16107233392) (lf 101716168335525) (lf 101716168335525)) (lf 4362592287) (lf 13134568226422340206660)) (node (node (lf 46732801155093) (lf 3211577) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 136350717116456) (lf 7449600047) (lf 7449600047)) (lf 97926090784102505085681668) (lf 1117020816129425576)) (node (node (lf 14832378013) (lf 3260771) (lf 14832378013) (lf 14832378013)) (node (lf 1499191) (lf 16912449620) (lf 1499191) (lf 1499191)) (lf 7449731147) (lf 9298240007368015970476)) (node (node (lf 55528894275619) (lf 1089553) (lf 55528894275619) (lf 55528894275619)) (lf 1531963) (lf 51133398294557) (lf 206716307046456))) (node (node (node (lf 1286277) (lf 3424537) (lf 1286277) (lf 1286277)) (node (lf 58827831861283) (lf 12886089792) (lf 58827831861283) (lf 58827831861283)) (lf 864796144299327662) (lf 61029808136231)) (node (node (lf 12282224791) (lf 3440961) (lf 12282224791) (lf 12282224791)) (node (lf 62126769446959) (lf 105565330604086) (lf 62126769446959) (lf 62126769446959)) (lf 44535120453641) (lf 13355938164155175485482)) (node (node (lf 86441664369572614550798358) (lf 3457387) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 855785096552431766) (lf 131956697071716) (lf 855785096552431766) (lf 855785096552431766)) (lf 62127843434569) (lf 7449927759)) (node (node (lf 125906229502117) (lf 688133) (lf 125906229502117) (lf 125906229502117)) (lf 35738222026805) (lf 138553297830044) (lf 139104127525053))) (node (node (node (lf 1433745) (lf 3162407) (lf 1433745) (lf 1433745)) (node (lf 3288703019) (lf 16107315312) (lf 3288703019) (lf 3288703019)) (lf 141300197744829) (lf 62129454243941)) (node (node (lf 828746454143238280) (lf 3195211) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132504104607913) (lf 125356808634426) (lf 132504104607913) (lf 132504104607913)) (lf 12175328513094859710530) (lf 68726792478797)) (node (node (lf 53330676293661) (lf 3473779) (lf 53330676293661) (lf 53330676293661)) (lf 31339638497305) (lf 1827015) (lf 62129856913489)) (node (node (lf 88859811084653856798556166) (lf 16912449541) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 95507501207548606221221916) (lf 6510338081) (lf 141304224686305))))) (node (node (node (node (node (lf 548869) (lf 141303956119745) (lf 548869) (lf 548869)) (node (lf 100617059377319) (lf 10200743943) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472891) (lf 141302345490653)) (node (node (lf 1433759) (lf 3408169) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 92369177608216) (lf 4094042157) (lf 4094042157)) (lf 106115557171361) (lf 62129454243913)) (node (node (lf 50031738724379) (lf 3457359) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959857203) (lf 138550948364346) (lf 3959857203) (lf 3959857203)) (lf 5167996997) (lf 68727060930637)) (node (node (lf 123705863954589) (lf 3408249) (lf 123705863954589) (lf 123705863954589)) (lf 66524816023577) (lf 6510256201) (lf 111225344864161882050265136))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 31339370061861) (lf 737287) (lf 31339370061861) (lf 31339370061861)) (lf 9298023808194401632412) (lf 7181492323)) (node (node (lf 3422773267) (lf 3391797) (lf 3422773267) (lf 3422773267)) (node (lf 8707709976289488486564) (lf 100066832859176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6644359235) (lf 136904835916005)) (node (node (lf 6241394717) (lf 3277149) (lf 6241394717) (lf 6241394717)) (node (lf 11363464596172608782356) (lf 15704342600) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906513101) (lf 139104127639725)) (node (node (lf 3422871587) (lf 3408255) (lf 3422871587) (lf 3422871587)) (lf 136902151184565) (lf 1558297154291458074) (lf 141303419314385))) (node (node (node (lf 237585) (lf 3293455) (lf 237585) (lf 237585)) (node (lf 128104984289417) (lf 10200743953) (lf 128104984289417) (lf 128104984289417)) (lf 4228341791) (lf 130307766132901)) (node (node (lf 85772108734596) (lf 3522875) (lf 85772108734596) (lf 85772108734596)) (node (lf 11745452199) (lf 12080185396) (lf 11745452199) (lf 11745452199)) (lf 56629748359235) (lf 61030211084363)) (node (node (lf 1302559) (lf 3457381) (lf 1302559) (lf 1302559)) (node (lf 11437260579666835947558) (lf 16107044954) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448523) (lf 62129856929839)) (node (node (lf 88253503491431971867082756) (lf 11275378728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576050203) (lf 53332555767837) (lf 16712007864))) (node (node (node (lf 1679533) (lf 3490077) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 737297) (lf 102815948431523) (lf 102815948431523)) (lf 1581121) (lf 13208364209366475784230)) (node (node (lf 1677910037) (lf 3195205) (lf 1677910037) (lf 1677910037)) (node (lf 91880723694654925561987088) (lf 125356540198966) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 4899512329) (lf 1071986469458493610)) (node (node (lf 10671579287) (lf 3309935) (lf 10671579287) (lf 10671579287)) (node (lf 31339772813337) (lf 136354877866086) (lf 31339772813337) (lf 31339772813337)) (lf 101553310987325458780586000) (lf 132507192090799)) (node (node (lf 8412526040113757855876) (lf 15033475168) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 33539064504349) (lf 6376087631) (lf 139104060407996)))) (node (node (node (node (lf 548899) (lf 1157563658807279808) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 12080021511) (lf 127005338427555) (lf 127005338427555)) (lf 139100906021037) (lf 123709890896033)) (node (node (lf 139273) (lf 3162411) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 105563317338136) (lf 7315365933) (lf 7315365933)) (lf 106115288670369) (lf 57731273269289)) (node (node (lf 10404368998033204142098) (lf 3391829) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691405347) (lf 123158187999296) (lf 3691405347) (lf 3691405347)) (lf 6241787981) (lf 110016382146554406048989228)) (node (node (lf 106113677893785) (lf 3539321) (lf 106113677893785) (lf 106113677893785)) (lf 106115288719541) (lf 5704851481) (lf 141303419363565))) (node (node (node (lf 188423) (lf 3211529) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 15301640199) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356244535) (lf 7181459491)) (node (node (lf 29138736029715) (lf 3522869) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 11274977320) (lf 4228259887) (lf 4228259887)) (lf 55530236715075) (lf 136904835915945)) (node (node (lf 85837127663781805736280084) (lf 3342687) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916265447589) (lf 737364) (lf 103916265447589) (lf 103916265447589)) (lf 1695823) (lf 139104396091597)) (node (node (lf 11208532131) (lf 3539327) (lf 11208532131) (lf 11208532131)) (lf 106115288604825) (lf 1810525) (lf 8892402629997261095088))) (node (node (node (lf 368669) (lf 3195157) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 12080021521) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691405495) (lf 127558718357668)) (node (node (lf 30238650343447) (lf 3309885) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 125356405981236) (lf 16040452263) (lf 16040452263)) (lf 12027736546106338197510) (lf 59930564976683)) (node (node (lf 6375612447) (lf 3408231) (lf 6375612447) (lf 6375612447)) (node (lf 11437260579116744491030) (lf 126458870415456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 13893198023) (lf 7584211023)) (node (node (lf 99517145063587) (lf 12214902838) (lf 99517145063587) (lf 99517145063587)) (lf 11584834533905444192282) (lf 68725718556701) (lf 208915598770268))) (node (node (node (lf 647185) (lf 3211553) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 15301640209) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238779568176) (lf 131407143297191)) (node (node (lf 3825410069) (lf 3162439) (lf 3825410069) (lf 3825410069)) (node (lf 132503030849709) (lf 136351656640566) (lf 132503030849709) (lf 132503030849709)) (lf 50032947060803) (lf 62129722712165)) (node (node (lf 14966579351) (lf 3441009) (lf 14966579351) (lf 14966579351)) (node (lf 66524816023607) (lf 138554169589866) (lf 66524816023607) (lf 66524816023607)) (lf 132506252353741) (lf 131407411994799)) (node (node (lf 30239724216359) (lf 15436128358) (lf 30239724216359) (lf 30239724216359)) (lf 35738221977645) (lf 15101321375) (lf 25636487230)))) (node (node (node (node (lf 10872733828) (lf 3219847) (lf 10872733828) (lf 10872733828)) (node (lf 8486285992611741450374) (lf 12482723847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139101174472885) (lf 1153045214564941984)) (node (node (lf 1187977) (lf 3309867) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 123155503644696) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595545760) (lf 66527500738633)) (node (node (lf 12483543195) (lf 3178841) (lf 12483543195) (lf 12483543195)) (node (lf 92484965266054652776169490) (lf 131954281152576) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7315628109) (lf 132507057873125)) (node (node (lf 7084274890716363292816) (lf 3391869) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115288719529) (lf 8120967193) (lf 132507192074417))) (node (node (node (lf 1237127) (lf 3244301) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 15704342535) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356211743) (lf 59930162520133)) (node (node (lf 46732801122323) (lf 3473719) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 126455112319016) (lf 7449468971) (lf 7449468971)) (lf 55530505183301) (lf 136905372803241)) (node (node (lf 14832345243) (lf 3514795) (lf 14832345243) (lf 14832345243)) (node (lf 101167217803412) (lf 15704342612) (lf 101167217803412) (lf 101167217803412)) (lf 7449747535) (lf 9298240007368016167116)) (node (node (lf 1351717) (lf 1106053) (lf 1351717) (lf 1351717)) (lf 7084382990303170461848) (lf 53332555816989) (lf 811059))) (node (node (node (lf 1286289) (lf 3211543) (lf 1286289) (lf 1286289)) (node (lf 32438613270563) (lf 12482723857) (lf 32438613270563) (lf 32438613270563)) (lf 106115691372703) (lf 57731273482279)) (node (node (lf 100615985504407) (lf 3350935) (lf 100615985504407) (lf 100615985504407)) (node (lf 26941189365801) (lf 136351522422836) (lf 26941189365801) (lf 26941189365801)) (lf 4899528773) (lf 13355938164705535475786)) (node (node (lf 4228112407) (lf 3359083) (lf 4228112407) (lf 4228112407)) (node (lf 104465954168998) (lf 138553498501216) (lf 104465954168998) (lf 104465954168998)) (lf 16040845519) (lf 61030076833839)) (node (node (lf 99517413531813) (lf 12885991488) (lf 99517413531813) (lf 99517413531813)) (lf 103366643761306) (lf 138553499295948) (lf 141304224653533))) (node (node (node (lf 647215) (lf 3195173) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 15704342545) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11806208974138999439392) (lf 127558852591782)) (node (node (lf 6789122479188201341064) (lf 3375433) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751766697) (lf 12482936890) (lf 106114751766697) (lf 106114751766697)) (lf 58829979639883) (lf 68726792478821)) (node (node (lf 35736342749209) (lf 3359091) (lf 35736342749209) (lf 35736342749209)) (lf 35737953542185) (lf 6241820693) (lf 1974385)) (node (node (lf 56628540137507) (lf 16107217008) (lf 56628540137507) (lf 56628540137507)) (lf 68723839311901) (lf 53332690051153) (lf 141304224751857)))) (node (node (node (node (lf 303109) (lf 3326211) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 589831) (lf 26940786663461) (lf 26940786663461)) (lf 139100905971869) (lf 6913040483)) (node (node (lf 1543675923) (lf 3309873) (lf 1543675923) (lf 1543675923)) (node (lf 15906250925) (lf 131951596797976) (lf 15906250925) (lf 15906250925)) (lf 4765294659) (lf 66528037642281)) (node (node (lf 4093878299) (lf 3391835) (lf 4093878299) (lf 4093878299)) (node (lf 29140480991253) (lf 737352) (lf 29140480991253) (lf 29140480991253)) (lf 14832738507) (lf 139104127639781)) (node (node (lf 2885984291) (lf 3506557) (lf 2885984291) (lf 2885984291)) (lf 136901614297257) (lf 12691900407449651839000) (lf 132507057856721))) (node (node (node (lf 79790579942186610048679940) (lf 3162383) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 16643981319) (lf 128104984289447) (lf 128104984289447)) (lf 34638576148527) (lf 13134568226422340206628)) (node (node (lf 46732801187861) (lf 3359035) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 138549740404776) (lf 11879702699) (lf 11879702699)) (lf 97926681079912863791333380) (lf 1117024664621465768)) (node (node (lf 12684861589) (lf 3309923) (lf 12684861589) (lf 12684861589)) (node (lf 34638441930803) (lf 15033172058) (lf 34638441930803) (lf 34638441930803)) (lf 6375989319) (lf 9298240007367613317292)) (node (node (lf 29140078370853) (lf 1187973) (lf 29140078370853) (lf 29140078370853)) (lf 34638710399019) (lf 68725718605901) (lf 141303956185273))) (node (node (node (lf 1417349) (lf 3162395) (lf 1417349) (lf 1417349)) (node (lf 10994520702001000833058) (lf 589841) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 864796144299327646) (lf 13208364209916567371846)) (node (node (lf 819742003801809030) (lf 3473729) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 35737416605737) (lf 12214403126) (lf 35737416605737) (lf 35737416605737)) (lf 7047028807) (lf 131407546245323)) (node (node (lf 10805829787) (lf 3178861) (lf 10805829787) (lf 10805829787)) (node (lf 104465886920854) (lf 136354743648356) (lf 104465886920854) (lf 104465886920854)) (lf 62128917192783) (lf 7449927727)) (node (node (lf 6641602578041397330052) (lf 1089620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738222026797) (lf 1826911) (lf 140754468831452))) (node (node (node (lf 1695889) (lf 3211559) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 16643981329) (lf 3020251173) (lf 3020251173)) (lf 106115691389089) (lf 66527500755045)) (node (node (lf 828750302635278472) (lf 3293515) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7084346957107568115856) (lf 126456320278586) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129206509478091) (lf 68726792478765)) (node (node (lf 53330676293657) (lf 3506547) (lf 53330676293657) (lf 53330676293657)) (lf 66524279119913) (lf 1826967) (lf 62129722695761)) (node (node (lf 88859811120685952352403462) (lf 16912523388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 95509714830349899919622172) (lf 6510321745) (lf 141304224686273))))) (node (node (node (node (node (lf 286727) (lf 141303419248833) (lf 286727) (lf 286727)) (node (lf 127005338443943) (lf 10201653272) (lf 127005338443943) (lf 127005338443943)) (lf 103916399665325) (lf 123710025212065)) (node (node (lf 1695903) (lf 3424553) (lf 1695903) (lf 1695903)) (node (lf 7315267629) (lf 98966247473176) (lf 7315267629) (lf 7315267629)) (lf 106115557105825) (lf 62129454243881)) (node (node (lf 50031738740763) (lf 3178833) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187619) (lf 12885491776) (lf 3557187619) (lf 3557187619)) (lf 6241755211) (lf 68727060930605)) (node (node (lf 106113677910169) (lf 3424633) (lf 106113677910169) (lf 106113677910169)) (lf 66524279021593) (lf 8120967253) (lf 13577312605488510795824))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 57727649128485) (lf 1106010) (lf 57727649128485) (lf 57727649128485)) (lf 9298010295745849426076) (lf 6913024067)) (node (node (lf 10109040946669330530323) (lf 3424565) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (lf 6644392003) (lf 128108608659625)) (node (node (lf 4093878293) (lf 3342685) (lf 4093878293) (lf 4093878293)) (node (lf 11363446580124630417428) (lf 16107044936) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738501) (lf 139104396091621)) (node (node (lf 6644097059) (lf 3441023) (lf 6644097059) (lf 6644097059)) (lf 101716973658265) (lf 12765570287955624935450) (lf 132506789224625))) (node (node (node (lf 368657) (lf 3326223) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 10201735192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4228309039) (lf 130307497435301)) (node (node (lf 98966516703364) (lf 3178813) (lf 98966516703364) (lf 98966516703364)) (node (lf 12819226795) (lf 12080283700) (lf 12819226795) (lf 12819226795)) (lf 56630151028807) (lf 61030211084331)) (node (node (lf 2214846491) (lf 3506533) (lf 2214846491) (lf 2214846491)) (node (lf 11437260579666835947542) (lf 16643981402) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027448519) (lf 7584211047)) (node (node (lf 88255274378863047984037892) (lf 12080021509) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11584834534455804051498) (lf 68725987057741) (lf 140754200363192))) (node (node (node (lf 918828892453732484) (lf 3522845) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 1187930) (lf 129204227498147) (lf 129204227498147)) (lf 35738356260913) (lf 131407277777095)) (node (node (lf 2214797335) (lf 3227973) (lf 2214797335) (lf 2214797335)) (node (lf 91882494582086001678942224) (lf 126456051843126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436416009) (lf 129758144315562)) (node (node (lf 12819095707) (lf 3342703) (lf 12819095707) (lf 12819095707)) (node (lf 66524279136309) (lf 138553901154406) (lf 66524279136309) (lf 66524279136309)) (lf 101553901283135817486237712) (lf 132507192058063)) (node (node (lf 1368103) (lf 15301640197) (lf 1368103) (lf 1368103)) (lf 68723570860085) (lf 6376087583) (lf 1153060608667254972)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875298467) (lf 12080701492) (lf 127005875298467) (lf 127005875298467)) (lf 139100906021021) (lf 141302345474209)) (node (node (lf 270353) (lf 3195179) (lf 270353) (lf 270353)) (node (lf 90673421238059478307651620) (lf 10201137176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 141300197630113) (lf 66528037642341)) (node (node (lf 102815008792731) (lf 3424597) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405331) (lf 125357211287616) (lf 3691405331) (lf 3691405331)) (lf 7315529805) (lf 110016824881924623630434348)) (node (node (lf 123705863938201) (lf 3187075) (lf 123705863938201) (lf 123705863938201)) (lf 101717107974313) (lf 8120868889) (lf 132507192107217))) (node (node (node (lf 319495) (lf 3227913) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582308) (lf 15301927012) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356244511) (lf 106993846205060452603936802)) (node (node (lf 46730922074131) (lf 3359031) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 11275026472) (lf 7449485359) (lf 7449485359)) (lf 55530505150531) (lf 136905372803301)) (node (node (lf 10805813403) (lf 3375457) (lf 10805813403) (lf 10805813403)) (node (lf 103915996881045) (lf 15033172052) (lf 103915996881045) (lf 103915996881045)) (lf 5436465227) (lf 139104396091565)) (node (node (lf 11476967587) (lf 57349) (lf 11476967587) (lf 11476967587)) (lf 136902151184553) (lf 53332555817045) (lf 9445818464107209818288))) (node (node (node (lf 630813) (lf 3227925) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 12080783412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691405487) (lf 129757741613220)) (node (node (lf 30238650327059) (lf 3162431) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040583343) (lf 126455917625396) (lf 16040583343) (lf 16040583343)) (lf 15503843527) (lf 61030076801099)) (node (node (lf 2080595991) (lf 3424615) (lf 2080595991) (lf 2080595991)) (node (lf 105015777091751) (lf 128657893703776) (lf 105015777091751) (lf 105015777091751)) (lf 16040714443) (lf 7584210991)) (node (node (lf 125905424130211) (lf 12482723845) (lf 125905424130211) (lf 125905424130211)) (lf 104466222637226) (lf 105180088500219139439820828) (lf 208915598770236))) (node (node (node (lf 647175) (lf 3244321) (lf 647175) (lf 647175)) (node (lf 129205167055019) (lf 15302008932) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238779568160) (lf 130857454854342)) (node (node (lf 84626873552489231146975240) (lf 3211591) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751783081) (lf 138550679928886) (lf 106114751783081) (lf 106114751783081)) (lf 58829040083011) (lf 68727060930667)) (node (node (lf 14966841503) (lf 3457393) (lf 14966841503) (lf 14966841503)) (node (lf 31339772715033) (lf 136355548954736) (lf 31339772715033) (lf 31339772715033)) (lf 1008921229322190992) (lf 1080995317913600174)) (node (node (lf 56628003282983) (lf 15704342533) (lf 56628003282983) (lf 56628003282983)) (lf 35738221977629) (lf 123160269275294) (lf 25636356158)))) (node (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447494) (lf 12483354682) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 139101174472877) (lf 9445746397716005126304)) (node (node (lf 1319057) (lf 3522861) (lf 1319057) (lf 1319057)) (node (lf 15906218155) (lf 125354526933016) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595480224) (lf 66527500738601)) (node (node (lf 1286173) (lf 3277145) (lf 1286173) (lf 1286173)) (node (lf 1482805) (lf 136352327729216) (lf 1482805) (lf 1482805)) (lf 100344827939109294114947140) (lf 139104396091627)) (node (node (lf 8265006124671624773776) (lf 3416479) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115288719513) (lf 8120770585) (lf 141303419363537))) (node (node (node (lf 1368199) (lf 3260685) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 15704580202) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4362592311) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 3522871) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 128654135607336) (lf 4228243495) (lf 4228243495)) (lf 55531042054213) (lf 1117024664621465828)) (node (node (lf 10805813397) (lf 3162467) (lf 10805813397) (lf 10805813397)) (node (lf 103366241058964) (lf 16107044948) (lf 103366241058964) (lf 103366241058964)) (lf 5302214727) (lf 9298240007368016167084)) (node (node (lf 29139809902627) (lf 139269) (lf 29139809902627) (lf 29139809902627)) (lf 9150449853405433594024) (lf 51133398294605) (lf 24831082546))) (node (node (node (lf 1417361) (lf 3227927) (lf 1417361) (lf 1417361)) (node (lf 58827831877675) (lf 12483436602) (lf 58827831877675) (lf 58827831877675)) (lf 105015911309487) (lf 61029942616103)) (node (node (lf 10671562903) (lf 3375425) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622121) (lf 138550545711156) (lf 35737416622121) (lf 35737416622121)) (lf 40136939708425) (lf 13355938164705535475754)) (node (node (lf 6375596055) (lf 3391851) (lf 6375596055) (lf 6375596055)) (node (lf 104465954168982) (lf 126459138850916) (lf 104465954168982) (lf 104465954168982)) (lf 8781650092566125297862) (lf 7449960527)) (node (node (lf 125905692598437) (lf 589829) (lf 125905692598437) (lf 125905692598437)) (lf 104466155389082) (lf 123160135041180) (lf 141304224653501))) (node (node (node (lf 9961593105864873607174) (lf 3227941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064422562) (lf 15704662122) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691421873) (lf 130857387475110)) (node (node (lf 720660063086346376) (lf 3457353) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132503030833321) (lf 12482986042) (lf 132503030833321) (lf 132503030833321)) (lf 58829979607107) (lf 59930565189709)) (node (node (lf 53330676293663) (lf 3391859) (lf 53330676293663) (lf 53330676293663)) (lf 35737953542169) (lf 5704818709) (lf 62129856946281)) (node (node (lf 56628540203047) (lf 16643981317) (lf 56628540203047) (lf 56628540203047)) (lf 68723570810925) (lf 53332690051105) (lf 141304224751841)))) (node (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 31338833174565) (lf 1105992) (lf 31338833174565) (lf 31338833174565)) (lf 7084401006900703232156) (lf 7181475939)) (node (node (lf 1812111379) (lf 3326257) (lf 1812111379) (lf 1812111379)) (node (lf 12684992677) (lf 136349643374616) (lf 12684992677) (lf 12684992677)) (lf 5033730115) (lf 62129453998121)) (node (node (lf 6241361947) (lf 3440987) (lf 6241361947) (lf 6241361947)) (node (lf 33538930286629) (lf 15033172040) (lf 33538930286629) (lf 33538930286629)) (lf 15906480331) (lf 130307900350669)) (node (node (lf 3422855203) (lf 3539325) (lf 3422855203) (lf 3422855203)) (lf 136901614297241) (lf 52233044189259) (lf 132507057856689))) (node (node (node (lf 79791760533807327459983364) (lf 3211535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 16644104312) (lf 128105521160359) (lf 128105521160359)) (lf 34638576148511) (lf 13134550210374361710628)) (node (node (lf 83417800140907063963435012) (lf 3391803) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 100067638165556) (lf 11879702695) (lf 11879702695)) (lf 13691822212) (lf 1117024664621449384)) (node (node (lf 14832345237) (lf 3375461) (lf 14832345237) (lf 14832345237)) (node (lf 34638441930791) (lf 15301640282) (lf 34638441930791) (lf 34638441930791)) (lf 7449731143) (lf 1957999)) (node (node (lf 55528357437477) (lf 10200743941) (lf 55528357437477) (lf 55528357437477)) (lf 34638710399003) (lf 68725718605853) (lf 17181909224))) (node (node (node (lf 1679493) (lf 3195163) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 1187912) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 864796144299262110) (lf 13208364209916567371814)) (node (node (lf 1253401) (lf 3522881) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 12214501430) (lf 62125695672361) (lf 62125695672361)) (lf 4899528713) (lf 131407546245291)) (node (node (lf 10805829783) (lf 3309933) (lf 10805829783) (lf 10805829783)) (node (lf 1515577) (lf 138553766936676) (lf 1515577) (lf 1515577)) (lf 62127843418185) (lf 110620845065368920025317422)) (node (node (lf 8412490009117514285188) (lf 737285) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738222026781) (lf 6510338139) (lf 140754468831420))) (node (node (node (lf 1302663) (lf 3227943) (lf 1302663) (lf 1302663)) (node (lf 4094009387) (lf 16644186232) (lf 4094009387) (lf 4094009387)) (lf 141300197744825) (lf 57731273498697)) (node (node (lf 828750302635262088) (lf 3342667) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8855234388183685070992) (lf 128655343566906) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13826097355) (lf 68727060930661)) (node (node (lf 87045020344130017658339344) (lf 3539315) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 66524279119897) (lf 1630359) (lf 62129722499121)) (node (node (lf 96218610196643) (lf 139271) (lf 96218610196643) (lf 96218610196643)) (lf 106115557187765) (lf 6510321697) (lf 141304224555201))))) (node (node (node (node (node (lf 286739) (lf 1157563659344281824) (lf 286739) (lf 286739)) (node (lf 127005875314855) (lf 11274616839) (lf 127005875314855) (lf 127005875314855)) (lf 103916399665309) (lf 123710025113761)) (node (node (lf 1695919) (lf 3457321) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 100065759117336) (lf 4094009381) (lf 4094009381)) (lf 141300197728433) (lf 66527500755017)) (node (node (lf 50031738707987) (lf 3211601) (lf 50031738707987) (lf 50031738707987)) (node (lf 3557187603) (lf 12885590080) (lf 3557187603) (lf 3557187603)) (lf 7315497035) (lf 68726792429645)) (node (node (lf 123705863954585) (lf 3449251) (lf 123705863954585) (lf 123705863954585)) (lf 94300641405253634983526424) (lf 6510256153) (lf 13577312605488242360368))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 57728185999397) (lf 15033171975) (lf 57728185999397) (lf 57728185999397)) (lf 9298023808193998979228) (lf 6913024035)) (node (node (lf 1220629) (lf 3473717) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 105564391079976) (lf 3288719403) (lf 3288719403)) (lf 11880144576919061954627) (lf 136905372803303)) (node (node (lf 6241361941) (lf 3211615) (lf 6241361941) (lf 6241361941)) (node (lf 11363464594523139899412) (lf 16643981384) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480325) (lf 132507057823949)) (node (node (lf 3422904355) (lf 3473791) (lf 3422904355) (lf 3422904355)) (lf 136901614280873) (lf 1558296054712582170) (lf 9445818464107210014928))) (node (node (node (lf 630801) (lf 3490067) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 11274616849) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4228309023) (lf 129757943210180)) (node (node (lf 1237015) (lf 3195197) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 12080332852) (lf 16040452267) (lf 16040452267)) (lf 56630151012419) (lf 59930565173323)) (node (node (lf 2214846487) (lf 3539301) (lf 2214846487) (lf 2214846487)) (node (lf 11437233557518980268054) (lf 16912449626) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966989007) (lf 62129856897103)) (node (node (lf 88255274414894044026257412) (lf 12080685108) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 11584834534455804051482) (lf 68725987057693) (lf 2072701))) (node (node (node (lf 253969) (lf 3408159) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 15033171985) (lf 129205167038635) (lf 129205167038635)) (lf 35738356228145) (lf 131407277777063)) (node (node (lf 2214797333) (lf 3293509) (lf 2214797333) (lf 2214797333)) (node (lf 91882494649641645491191824) (lf 128655075131446) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 99135754491495030974873608) (lf 130857655943338)) (node (node (lf 14966579355) (lf 3375473) (lf 14966579355) (lf 14966579355)) (node (lf 35737953558569) (lf 131957099724906) (lf 35737953558569) (lf 35737953558569)) (lf 123709085573325) (lf 132507192058031)) (node (node (lf 30239321546787) (lf 15301910628) (lf 30239321546787) (lf 30239321546787)) (lf 68723570860077) (lf 12913153249393756454942) (lf 7449862207)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 12214255623) (lf 127005875364007) (lf 127005875364007)) (lf 106115557138605) (lf 1153045214564942032)) (node (node (lf 401425) (lf 3244331) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 10201235480) (lf 11879686315) (lf 11879686315)) (lf 7121298999747529801888) (lf 62129454227529)) (node (node (lf 10604478619) (lf 3473749) (lf 10604478619) (lf 10604478619)) (node (lf 3959840803) (lf 126456722931776) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 110016824868412175078228012)) (node (node (lf 123708011454621) (lf 3219847) (lf 123708011454621) (lf 123708011454621)) (lf 101717107974297) (lf 8120967241) (lf 141303419363561))) (node (node (node (lf 581639) (lf 3178765) (lf 581639) (lf 581639)) (node (lf 89464347790445215167578120) (lf 15435874311) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 4362592315) (lf 1876069)) (node (node (lf 29139004465171) (lf 3408183) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 123156577386536) (lf 3154468903) (lf 3154468903)) (lf 55531042021443) (lf 132506789388457)) (node (node (lf 10537361557) (lf 3408225) (lf 10537361557) (lf 10537361557)) (node (lf 103366442524836) (lf 15301640276) (lf 103366442524836) (lf 103366442524836)) (lf 5436465223) (lf 139104127590605)) (node (node (lf 11476983971) (lf 1105925) (lf 11476983971) (lf 11476983971)) (lf 136902151184537) (lf 53332555817037) (lf 9445818464106941382832))) (node (node (node (lf 630829) (lf 3277077) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 12214255633) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691405471) (lf 1062977070777794724)) (node (node (lf 10256524826167014998022) (lf 3211583) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8781505959783715651750) (lf 128654940913716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 126457663250566) (lf 61030076801067)) (node (node (lf 4228112411) (lf 3457383) (lf 4228112411) (lf 4228112411)) (node (lf 105015777091735) (lf 131956428636256) (lf 105015777091735) (lf 105015777091735)) (lf 14966972615) (lf 7449960551)) (node (node (lf 125905692565667) (lf 12483338298) (lf 125905692565667) (lf 125905692565667)) (lf 104466222637210) (lf 139103322218701) (lf 208915598639164))) (node (node (node (lf 385055) (lf 3277089) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 15435874321) (lf 129205167022243) (lf 129205167022243)) (lf 11806208975238779502624) (lf 130857454854310)) (node (node (lf 101715631349911) (lf 3227975) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849705) (lf 105565599039546) (lf 132503030849705) (lf 132503030849705)) (lf 58829979623499) (lf 62129722712141)) (node (node (lf 8191210140627843104918) (lf 3482023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279136297) (lf 138554572243056) (lf 66524279136297) (lf 66524279136297)) (lf 1080978823360118928) (lf 1080995317645164718)) (node (node (lf 56628540153895) (lf 15704563818) (lf 56628540153895) (lf 56628540153895)) (lf 68723839311925) (lf 1843297) (lf 210014103650366)))) (node (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 8486322024707295297670) (lf 12885426183) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 139101174472861) (lf 1153045214564843680)) (node (node (lf 1450129) (lf 3178801) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 126454038577176) (lf 11879686309) (lf 11879686309)) (lf 9445602264933327044768) (lf 57731139051561)) (node (node (lf 2214830107) (lf 3293529) (lf 2214830107) (lf 2214830107)) (node (lf 31339638579237) (lf 138551351017536) (lf 31339638579237) (lf 31339638579237)) (lf 14027432139) (lf 132507057873101)) (node (node (lf 1335331) (lf 3441021) (lf 1335331) (lf 1335331)) (lf 136902151184567) (lf 1549304248150851608) (lf 132507191877809))) (node (node (node (lf 1630343) (lf 3293453) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 16107044871) (lf 97318121824421) (lf 97318121824421)) (lf 4362592303) (lf 59930430971941)) (node (node (lf 46731190542357) (lf 3178809) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 131952670539816) (lf 7449468967) (lf 7449468967)) (lf 55531042086981) (lf 1080992019110461608)) (node (node (lf 12684894365) (lf 3228003) (lf 12684894365) (lf 12684894365)) (node (lf 846777897163456660) (lf 16643981396) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989323) (lf 8855504637150434525356)) (node (node (lf 55528088969251) (lf 1187845) (lf 55528088969251) (lf 55528088969251)) (lf 9150449853405299277976) (lf 68725718605909) (lf 2039929))) (node (node (node (lf 1679505) (lf 3277079) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 12885426193) (lf 58827831894059) (lf 58827831894059)) (lf 105015911309471) (lf 61029808365607)) (node (node (lf 12282175639) (lf 3408193) (lf 12282175639) (lf 12282175639)) (node (lf 62125695688745) (lf 102266795671606) (lf 62125695688745) (lf 62125695688745)) (lf 5436416071) (lf 13355929156955920744490)) (node (node (lf 6375858207) (lf 3441003) (lf 6375858207) (lf 6375858207)) (node (lf 101167352037526) (lf 128658162139236) (lf 101167352037526) (lf 101167352037526)) (lf 1712209) (lf 7449960495)) (node (node (lf 125906229469349) (lf 1089608) (lf 125906229469349) (lf 125906229469349)) (lf 1548349) (lf 138553499295900) (lf 141304224522429))) (node (node (node (lf 1302673) (lf 3309861) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 16107044881) (lf 1417261) (lf 1417261)) (lf 106115691421857) (lf 1908841)) (node (node (lf 828750302635278484) (lf 3162443) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 132504104607917) (lf 123157785346106) (lf 132504104607917) (lf 132504104607917)) (lf 12175256455500821782594) (lf 59930565189677)) (node (node (lf 35736342732825) (lf 3424627) (lf 35736342732825) (lf 35736342732825)) (lf 66524816023605) (lf 1531274456545656852) (lf 62129856946225)) (node (node (lf 88858040197222780681601030) (lf 16644087928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 68723570810909) (lf 6510338129) (lf 141304224751809)))) (node (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 57727112241189) (lf 688135) (lf 57727112241189) (lf 57727112241189)) (lf 9298023808194401697964) (lf 6778806339)) (node (node (lf 3422724115) (lf 3277107) (lf 3422724115) (lf 3422724115)) (node (lf 15906218149) (lf 138548666662936) (lf 15906218149) (lf 15906218149)) (lf 6644342851) (lf 66527500509225)) (node (node (lf 2214830101) (lf 3490139) (lf 2214830101) (lf 2214830101)) (node (lf 31339638464533) (lf 15301640264) (lf 31339638464533) (lf 31339638464533)) (lf 14027432133) (lf 130307900350637)) (node (node (lf 6644080675) (lf 3359103) (lf 6644080675) (lf 6644080675)) (lf 106115288703145) (lf 52233044189211) (lf 141303419347153))) (node (node (node (lf 684626317392527492) (lf 3244303) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128104447402121) (lf 16912449543) (lf 128104447402121) (lf 128104447402121)) (lf 4228341815) (lf 13134568224772871192612)) (node (node (lf 83418980732527781374738436) (lf 3440955) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 102266661453876) (lf 12819243183) (lf 12819243183)) (lf 15302434948) (lf 1925227)) (node (node (lf 14832607389) (lf 3391845) (lf 14832607389) (lf 14832607389)) (node (lf 30239992635415) (lf 15435874394) (lf 30239992635415) (lf 30239992635415)) (lf 7449862223) (lf 62129856929895)) (node (node (lf 55528894308389) (lf 10201636888) (lf 55528894308389) (lf 55528894308389)) (lf 33539064487963) (lf 53332555767885) (lf 140754200363192))) (node (node (node (lf 1417373) (lf 3244315) (lf 1417373) (lf 1417373)) (node (lf 96218878664867) (lf 688145) (lf 96218878664867) (lf 96218878664867)) (lf 864796144030826654) (lf 13208337187768711561254)) (node (node (lf 18143619768341) (lf 3547567) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446957) (lf 12214550582) (lf 62126769446957) (lf 62126769446957)) (lf 5436416069) (lf 130857723322570)) (node (node (lf 12819112095) (lf 3342701) (lf 12819112095) (lf 12819112095)) (node (lf 35737953558581) (lf 128658296356966) (lf 35737953558581) (lf 35737953558581)) (lf 62128917192781) (lf 132507192090855)) (node (node (lf 8412526037914533249156) (lf 1089626) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723839311931) (lf 6510338127) (lf 140754468700348))) (node (node (node (lf 1433735) (lf 3309863) (lf 1433735) (lf 1433735)) (node (lf 7315234859) (lf 16912449553) (lf 7315234859) (lf 7315234859)) (lf 141300197744801) (lf 57731273498665)) (node (node (lf 1269787) (lf 3375437) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497320592) (lf 131953878499386) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1679437) (lf 62129722662989)) (node (node (lf 87046200935750735069642768) (lf 3252619) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35737953443865) (lf 14966907031) (lf 13577312605488510992464)) (node (node (lf 100616656707747) (lf 1105937) (lf 100616656707747) (lf 100616656707747)) (lf 106115557187757) (lf 12986944728738600452128) (lf 141303956250849))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd044e044678cee0dcc4e086b10d561acc4f289e913aa27c4608893f1282207c4108969132e2e5c4fc87f513c21d142b0878708ce32ba4dbc3870f9522161ae87c2870f306c4c8400193ea000461d89d081a31d145fa400193ea01241ae89c50f8619dc63789bd018e26dc4d7801b002e005400089ad08c631a44e480d118c22fc4428842903ca203c45b8387043232ac4f882e1045e221441088d9008203ec0b88cad08dd32ae63789bd018e26dc4d780150ffe010407d80f9026a057c0ca4c6986ce2704359834113e101264fa8cab18de26f402489c50f82006c00c839d075e0ec44e489d113820c0419288a3103e220c3de801b002e19dc6344cd386022722655c9f5009227144ec89d50b06278440187f513a227e41f78cab0b6e2772668c9a1127932ae00d80191955333e21a87ec98d331a41184c6d85c208d2024c04913a231bc4de83a90f8230ee40189e113b2160c4ea43418cee1ac43558caf13ca27a41a0861b0e8a30ec6084c4397d224f2024cc6f137a0ea43e187c1018e00044d68c6d139203446308bf110a210a40f2880f10d2275402483a90f821fd44f089b58b062762024c4630cee31bc02489b50036005c62189c10462220c442881f104224fc46c8ccf13e2202c17085ef08e2051c0bf4ccf8cee1a9c3568ccd999a27a2636cc6f137a0ea43e187c1086a19dc00d801718da1fcc3fa89f113c232bc4e082e1046a220444288291042267c46c87ed0bf211c2657c6770d621aac4f289e918221d1464ac9430fd6208c4d34c6d886a118c33b8c6f137a031c4db89af0036005c00a8c43138231b44f882e1046a221441088d908e201040b880fa98db19dc00d801718da1a9c356823113d232544f24c438cee1ac435586b313ca27a44058c11195e310a666cc1113c9234603a8449108225844684ccb83ca1982664c1d7198f1abc32448c7931e231a662c1d70d5e1c4c32448c58a622312619c39f1865330e413898a998309bc0094cbf87fa0cba422c39f05f2123a40ec075103a211265ec3e5078d32ee18089c499730c041924cb787221f0a64acc95182132d639380649113209c4444cb38eb21fa2658c987110932be60d893c995b0f5c19781ab002532ae1948ca999461f3a608c01d00363042653c7270f6132963958c8099472e2c4524ca18e8a327e30d865a993b186c32f4c9b8c361d1433c865c9933112c1aa4c97840e19ba64acc831105324e3f48c1b125932461648088991f1a9c3de4c8d8bc61d543f84c8b87221f02644cc8511ad231629987e887f723141fd4c8787461f02642c995114531c663887e89907265449f4c818e5a019263fcba1110131f65c3874517ed31ee5ff87ea98f31d3c3314c77915a31d64d088d498e720844c24c71983a2e1a42dc98d10b531be4ec858b13a931b635386b313d207bc4e04c6b8fda14fc3f5485d931e2172634c6770036005c0f7823513d20b8435389f097e72fcc4504c6785f2125a632c409079d221e443846b1046236a631c989177e1972630c39106a9317e1ef87ce98bb229c1188c5b9046221a62cc7b5114226844b94c578e62019262ac6ab18a70eb43df4c51914220a44cf87e8989f1f3c626c983189726544c94c4990061ef2623cc1b114131165e4899e98871ffc3f5874513e131061d187be987f2e844504c3d8e8a30ee49f865d1873207c4a54c378bba1fb261ac38b06a9303e607888698670be424c4c318e7a19ba617c73d0fd530b641388aa98570eb417c824c985310540324911930626544518324904b20944884c278fee1f02612c7f50f81242e4ca890a98470e9c3e14c219776229a60fc6230e9e196a60ec981183726844cf4c198dfa279260bcbe9130130562d887ce9827131432d4c118c3618f2607c96f13113036217846a90fb25fc43e4c0b872e1efa604c3c5117720a445d4c078606301600d80190649300e1cb87c098031c6c3ee4bff930e26925fec3a310021efa5fdc5eb0c2d23be4bf88ee97f3188c3da4bf793022fd6414899f0fd52f0e5e188a297e720a44cf87ec97e30e441ab4bef8d4e2fb63ff87bc912325844484beb86060f941904be9934225225f3c52500c92f9625a863c97c7186c31d4be18e061c140284bc78a362f1a06fc301133e2694414882111422354458832308da037c1a24bdf854e096a5eec64b0c92149c394806497b7192c324852709792f3e2a88bce97b309bc3734bd78c3a1bac36a4bd58eca02225e9c75f0dcd2f464c889539342254a5e7c2cd01112f360f281b0979725245e4c9a111012f1e28e87da978b24fc5e1c99513052f064598bbf92de253a5dec1f303ea2e465c8800c9777208c4a14bb983de0d0a5dbc81100192ed62068b9c97671b8437382a10a3a01925d8c83d175f01445d6c81310612eae39f865c9753203c059880d901a00325d3c00d00a220344c6882e974b0d0c5d1c981174326844564b9f8d1a18ea5cec7230e4201925cdc3fd079d2e6621f87ea972f1bf45cac3ef0f992e4e25a8b1c972301d4408898f10792e3e41e8074971b1f2c5c5c821132d2e261008672970f1a043dc4b85840e19ca5c1c68d0f712e06566868115a12dfe1bb8ad896fb2b645bdc38115452de6598868116692dde5ba8ad906ee2af25bac36506d62b025b9cb7316b62d8c33c8b6c96e72dcc5aa868116b12dce33d868d16c1) (q (ReplayFast.packedGroup 6 0x342a6a9c3ab091d1f5e4ca8db48fa7207c04c80950126014c02b8d5314da29842ea85d90c2e1fe46db87fd0fae1f4c53c8a7d14b21a346b38dc10fd626944c389850b1a1ee4522835d06d6356407e8d5f14a1370603d80571ad713f46b54d83983a1fa26a4cd830fd934be04b8095085234bc6a484969a5f025c04a8d2e9b7f1ed43f48bff97fe25da6b5c73d1ad5357662687b89aa7354c6ae447988f20cba6dec6a30cdd36d64c987ca9aa7354c52e4daf8fd6360e60e87b89aa7354c53e858914c1359e214807700a610bc52a8d5b821e0f3a6a9cd6714ca207c04c80951b5e29e46c18a751b6a19dc35186b114ba29c452486230e7e36dc53485611b7a1f0453c8a5d0ac21ac452486a314e219dc2ee87e9134a269c4c3896f129a25b46ad878714a20b846a94dbd8fee29642ee87e905c236ee4d387871b7325bc4b64db78fea185a6dac05300ae36d26adc6770d62356c32e4d8380f6015c38d84fd0dbd359e03c805300f6015c6c18d6714fa1dbc3518db58f7a1fd42ea4db389fa1b926c1c81f013202546d78a7d1b0636c63fc86169b5f1c9404c80970fe61ab43d84dad885e1faa6d5c6eb1b53187431d4da78d4a191a6d2c7b3068520fe41f80749b471a843234da18e7a1eb26cfcd77068924c649989309b3336643dc4d9d8dda1f2a5e8cbd10da9366e374864897930f943e749738f6a08c45e48972971b2e0c37e8b8c9b331a6452e4d978fd228043304d9597d226426c9c7cf037e36464ce8c2d0641363e3bf8d8d933e362e4d089669b130e1c3e74d878f960e1c3f44d85971a1ee26c1ca690b1e29726c0cc4b125d35fe04a80931afb035c1ce80fa9af71cfc311865a9aeb0c041904d61812a024c1ae836b070635845284d71837e2f8a668ccd11159250e0df863c903f207c4a18a689043253441089a50fd1250e530858314b920a605c8324904707bc32e481f9aba29842ed85ab0c0629946b38a7d0f821ef440f8a711aea29346b8882314920ec463a482394e229b430d8677037e297425a8be5127a250c414882312e6243c3da8577060202e4528839d148935ce1808c3983de1ed432e8c3912e935c63588a5d149235cc528839d1ae135ce1ae830103de35e46b98a589af310d466783431aef2694458c987116135d60248c75948a162c52e4a01934a24fe4c3894c903f1ef433b87c100f628044dd86a70d561a8c52e8a79149229b440f86e90dd629d449f8cf500261b941378a5506060c245268c8b14a124fe3e087bd0cee29743538a790d5629243518a6d103e1ba43ee83d706ba31d46b4893f149935a60df832118422f9263ac6e90f820d7431a87dd07ae24fc5268321114220a46b4493f9916321c5288a59086a0b842358c751ad1207e1ae8d7314b20b8440f81bf149a01246b8481f896a190449f881f110625a411a84e589ca1e226b9c3af1ae3162c5224d6f8f6a25cc4148575914224f419285750c7935b606b839501f535a648c8973133e16843da87e909d21b3439e8d689ad71d046b4c6df14e9359e5308d658b1229726b1c0a70aed358652280d701f5357e02989bb01ae030a6aec05700a617626adc1ef1491356604a809306ba0e0c07d8a449aaf07bc6aac2e10465354e1cb8a589aa31c543d64d4f85c21e026a6c3d7064130fe61f83449a971d043f44d49872e29426a3c3a70f7d2f165e2863a9a8b083433a4d43841a19ca61bc42f186d23764d5846d104f209c46e4d41860234fe21a83429a7b1d046874d3b86120d1269cc21b0f012e2e5c589409a6f0e441974d358ac21dfa699c5610f1134c604b8093040e0912697c429087e12542018a549a5b0e2c24c4d2b896618e2694c42b0689349e30e86f5096e18e2692c0a70665348e37987cc9a4310d468fc34318f622c25dbc9a50fd520464c788109027204c2578bb697632ec403a4d1d86020d12219c175086611c268dc0b5064534663a7865c9a2f0f642364d1586ee344e18183d906413446103835a905f20bc0284d0f88521faa5c6cb8d130934363498d0b896a18e2407c307101b203c4064d0987de1f3a683c0b90645341631c8d03971a25024b1c0750eba210c494896291ef095412c85a30b42040c08384f509de2e9a3f7c42f0fdd10864c688f6883f108402f841e9a031f3c4c88829133e2e62653c56b194d33fe1c98207049930a620b8c2899fb1d9c105866e99ef33dc67dc5cf0e5e1f6a67bcc5719ed33e60c785d10c2533de3ed87dd0ba230a267acbc709f933562668cd499e7149425e4cf18d1619fc58f4ce999d233c45548691163d33c634e868f156133be3b387ae99d333a45ac4ced8cee008c01289d70d2e33ae32589e699d32c9434b8ab699cf339c59086971565339e33e867f155133960ae81690929338e3e88ce19322337e41489730f6933761d5819101f5336e209833099a7334c1924cc38bd2183a5eac76717a922ae4558cc30f7133664ea80010b122762640c1390a52320266bc1ff06ad23d64b788f499ab1d943364caf88521fb2656c1e50ce932ae106835698df0a740324c69886a1faa61dc1e50cdd119e3ef87dd066204f45ce404987521f02000c9f5009200041a0c35d0f81000602489f500020d74063801b0032221423389d110061fdc40089e113f227c41a089c91932273418183e5064e229441089970f9e17044ec434186c2) (ReplayFast.packedGroup 6 0x2b141b287b9131225bc4a7896d13062654451899306023a3459682430432288452f89d914c2276c248849707ae100c0c88b39007e38f472087cd165e20dc3528e4b16611f867468b2d048629844ed8741166633041798e671672100c70184930fc2063c5ce4e679d1a2cb466e8ac519820bcc1768745166238cc56e8e69166e0d943dc8983132a264c1218e910dfa2cbc3528e669d231d145108a6113b61f341eb8493031e06240328e91011133063a08b330e7a090c660849099bb3a345968e69166e090c58c83fd19ba124a748cb310ace1cf43a08b3309f617a4747c4cd0aa93a367348e8b966e3a262c78b18907720ec03a4e87852a09ca121ce69166e2c641218e7d966a201473e4e858b8e3a0e1fb87ce9d031f343e583f707ea17140284e7f85720adc1a14e47888e17843f642439cd22cdc58c82430d6b0eac35a40b5816a0fdc1914d5d87ee1f3c6adc1270645090e7348b371632090c73f499f92d6259c4c389a1129a26144cf87b90fd60d9419e8ac51c3638fc59742439cd22cdc7198add043228844ed82430dda1bf45998b2f1c7e2b1418083650f72260c4ca89931146391c37e8a2114be27644ed83d7106e065c009424384861dcc73487c7100e399c59b8e3315ba28844ed8d5b05a2121c3c0896b130e26143dc8365158a004c65f81ad0799356e56e8d5d1ab5399e51089db0e7a1d147338b30848739a459b8b19048639fe59c87fd1cfb163c59648378e0a1f3c1908323038a049c43b883717c138860288837925220da6aec3d709121f347108d5c9c8731cc3dc4cdd83221ad62ca8a8e848739a43e38773100e39f459b8e3315ba288453089db1cfe0b4417682f3091a090c35a86a5165e1bf43c0896b12d2259c4c38995134226144c9899f17061f2c3f4836506e216ac2ed8ac5151e337407e861101820354032856701111ad67348b370ee638cc56e821914be276450f89db16621ad43178e3f158a0d9472187b9151e26244c2896f130e03f44b689a50f0e1fa406285570bb604f43084e7f9cd21f1c3b988071cfa2cdc7198add0432297c4ec8d5b07ae0ff42448ac51c420c043dc8983131226544b789931146253c3e687cf06420c8c37e8705024e2cbc5f086a510662cc44bf8e4b10ea07126adc48f031e06246ad4e7d9442276c39e87411666391c660ca2114c2276c2008cc1176539ee374864c9cf31bb43e64e6d9c7e2b12734ce691cd939c64c38941129a18e42688ca09cdb0eb43e04e299c521dfa734ce69075a2c647198add10021fdc4018b3516722cb42b08e6d158a0c0473887c30d562cc273bcd4b070e3672738ce711ceb2cbc739c6b10f8539c637e861b1cdf1dfc4b58977930e25dc3da4e6d8fee2ce44018b2d10022cd41d68e3f165e1bf43bf8969132a264c3e58e6b8b622caa734c3ad14c2276c39e8e691cd62cd435982f90f5212443d7840107fe148c0324e6b8e8a31545984e698e7a28844ed8801166a1d1459886ab1ccf19bc100801291cf186c597450989361422408c811001914263c0877f05c6142444d84b91252239a732c2e3175b01445d6889891cb25fc4724e6385560aa41a14e6184da0f32720c4911c82093a471c98f11c5397e37486fd1672397620187dc9cb7100c70187e09cb31bac5994e57835e0f3272acd8d0f01394e2d887ca9ca30e1c3e64e4f932a264c3e64e4d8e7a19b2721c3650f7226244b7894f0e8a392c4c28987134a25b44c1899511460c043f58447088a390a725c1f30c4e1972724c74f0fd1391e0098e4584de0f32721c7450f021e1c38288c500ea20f44c7883110e62f840e280b5064939061eb81b3064138fe0eb8cbe9c7b1bf43c087cd05a20f5c2484e3b997e2b1271cc6b30f7d38de35887be9c6b1bf43e64d8b8dfa38aa4a4cd8b129138ce1c9835303fe38c651089db002538be5968e2d8b222c62715c7811c531f34713cc4b12d138963438b189c470f541e68131176538861ae8365158a0ff42474cb58dd21e2239ac72919691cce39980630e69387e1bb8365160e112c56e48eb931a23aa70ec63b0c82187c25c4e1b8c361d1432e4e19840e0d4a70bc987129a197270ac6911a9d384e184843f078d38465cc87eb1c1f10bc56c4e0d841a0d6a22dc06100be1cda22cc45b010611626c7cd8f1731382e3308c7b98f62532606caaf169e2bdc1708c0c9c130f341e98457021d381e22b8bce9c0b2f0c1904e038b9e17440324e0180c2018c20e4dff82da11726fec5610e7e1a0c376877e982f19ec3dc8c170cbd37ee199832f0276030a6fcc45301a60d526fbcafd07be2c425edcbdb004a192a6fac023039a004a6f9c5230ad937c61b38def861210ac1a14ded8d66351a6f5c9750f6937a60e68648992300d46484de795e637965788de38b062bda6f0c6ad0c9d377e181830115ad377625a8ddb8f6a18e45dd89789bb306fc6ea8d709baf186c30e8b5e9077263441d4dd598420c82621c65b188618e26e9c3030641374637987ca9b9f0b843c44dcd8cf218e2486c98712191f5e3bf87d712d1372e4c3894090b3261c42c4d679ace269a6dbc4351b6d37264008c8e9b8f20046434db7860234241af8db69b8b1ab43e149438c3619fc4a14dc38dfa32846ca87ca9b83188c3a788229b6f265c6dac8b1068922d646f88b49acf2efc32d4d5f887e0d126acc61b0dfa))) (q (ReplayFast.packedGroup 6 0xb45de4cf38d06356260bc61b182d31e63118c7898a700dc7034bff8d62314a5fcc3951bf12f7e33f8d708ac71ff467c40cf8056033a173c08f05cd0b9604782e485d3023c174417d811a05f20c0c08d030105fe046817e817f006405f42e3811e0b8a0e3c01b038d070e00d81c2838b006c0e241f9805a07e20fbc02d03ed07ee01681fa899300bc26444cb805e132a25dc01d097512e600e84b8807b02442b14017802e00f201dc017007515960488564817b006405e4bd58fee39725e7c3a3197d28861cf8e3e9327009467944cf806e133a25fc025097d010601880408adb02642b6456f813215ba061c0210185031601080c485fb025c17e42fb812e0bea0c9c095032500fe018803e84f309e45ef4987806e2f3a06dc03301b5085601a8214842300d410844bd804a12f217fc09705fd078e01181e2832b02540ca4217806a085a109c0350425078601181e083bb008c0ee41df8046077a0edc02303b525b63d9830b038618ea4a0c17b06ea11b2456c063084d14265fc8bff0fe1119e4008e388487090c5108a61089a113c04485091282119c17c8bd50d521ebc2b48b19165a31542c78b3688cf2cd44a0850904862884530844d089e0224214846706ba0eb41d5847b166e2a3c2c98b2d130e1cf471e823d0cea15142a7861688cf2cd44a085090486112c56e8a2114c2113422780890852276c6d78b371c3e2cb44b68467158a0c041b288ad130f37cc3f548ad88521cf471e86770f7226044d088ad068607944c2c4cd0ce925b659b85090486112c56e8429167237d43f589a51346269c4c3899512de26144c9896d1cbe2cbc7368d5c9cbf1a3437e8b830f961dfc1b885ab0aae2a3c0c886189beb2504121873d1be9387e6d78e8a9be726944c389851abb35743dc4467880638fc23387dd0fbe32fc22d852903a601926d7c9410a1231524cfcd8d0fd525d64ca897517f125064a08b310a12090c5108a61089a113c044899f165a15a46f98b371b5e11ec2f486169b5f387c5108a610486113422780890ad20be42148e5f1ce236bc53089db0cee19ec4a68735165d387e121844b15ba387c1b88ac5151e0ff40c88c329ce329844ed873d0e9e1eb44518b329cbf10040c784989be70eb471c499f9be60eb41d5899f166d38ee38a87dc929f100c4a784989be737cc7454e1b831612626f9c9410a1238e266ec5530a8e1eba4a6c7a90a921ec24a0cb3104862cd43a285090852253459b894106ba2fdc5c3494196f22cc41218b350e8a25024cfc593151d2506214899f165e186c72f8bb7130e25044c2863b170e06cc70f8e3a933f090c2258add085239b44cf494d963214241d68e37165e397c30d867904861d1421487eb134a269c4c3896f128225344b6863919423306268877e8a1314244028cdd16591426121847d19822cdc2848a2114c21134227808908962b742148df30d4a38fc7368ac5060238f42668e1a9c7b13347264e1b8ce6079468f4df3966a090c6608b3708fe2884530844d089e02242148b2f0d1a337459687fd16721bf46f987eb1346269c4ca896f132625b43e5877f0b56155c2f486109be7090c5108a61089a113c04485090e7a37ca6faca2114c2113422780891be7133433a82011c6133767458cc18a12090c23e86b58d561f0a284c24308962b742148509166e1ad45978e6d1c7a267e5988b3516f21d146d746b58a122cdc71e8b310c36142459b867b048611f42258add08522cd43a28b190b1e2cb43fe8b390dfa1fac4cf89a51ce21dfa284cb31048611f42258add0852118c10c8a5f13b220043fb8803166a2ce459687450fd626944d189a7130e26544b78941129a264c4b68e750e8a19e470d861b0dfa2f8c65081f50efe18e43e682870ac21422121c2430cee2c6435a82f9166a1a646608b368d6b2c6466e8b370d6a37cc58c8e911662090c66e8b370d322cd43498b2f14c228845ea8e7d0cee276c24b8185007e37d41274e938cee1f0a748c2430d061a1c33e8b35166e2cbc1d688011c6d25664b789589d1b176c3084e89888a1faa2f8c5f10fd13a060ea824e8dbb1b743244df3848619dc53089db1cfa2c647408b3118aa2cdc34c8693166a2cbc17c87a90f5e1cd42008495031e33546f94e81848619dc53089db0d061a1c33e8b35166e2cbc17c87a9075a1cd420084909cfb090c66e8b3716321a6473e4e6d86ba0d947364e69864222964c388a492ab26544aa4e67825a124a72dca8f1c83165458c4e3d900a20f67448b2c90633a143aa8075107a263c4188e810df61be40284e338e3a1b7c28c86469abb1a6458c4cdd848619dc660c3ad0f8532060b383ce97c315ac30a494f8fba32043ef48a38e2e1c6403242439cd22cdc58c86b5048520de5ce87dc8fc3099c1e64243848638cc56e8e69166e288453089db1d1a2cb43f08b3505f2124424b83d707fa100c20083ff03222b1459c8065007e0c041b287b90ad6260c4c4899512de264c451894f0f9a0c8472086e903661abc35487ad048a2cbc598873d03ca18d432e47e19d1a2cb47348b37048638cc56e8b1914be276450f8a6113b6337456283650f72260c4c48985132a25bc4c38993114625b44d287e1106e0b4417987870f0215643748be11cb62ce25f0c36506021fac222844700ea20f44c788311aba2f8241bc7e11c662b747348b3719ba) (q (ReplayFast.packedGroup 6 0x1ef43e08f1b1b7e161c78e83af152a1a8c54b4f1d961a1a8c5874f1b965e2c1c351839716623b4c56e49419356209c4d2893f11622294181842f07b20dcc4a0846b1ba60894170821b1a320d0c3de87c1140a1a8c3568b609e2b2fcc1a081bf1e293c6634b8b189e2b26944528303064a1f0478a80b91e2e0ebc2c18a8c9e2f160c5824f15960e0ebc716ce2d151d2eb64528cb11ba60f8c1f08bac9e1f2aac787858515713c4e06b80f69e1f2ab455585ad1e1e2a9c3e083af0b0e2a0a788c0b915053c3e2ee8a0713820c0c21783d90fda26944d189ab116225dc45e88df104e0f1c1e285a11282041c08281a9094a2a0c40888530f82033c1ae839d068a2a8a6a4c42f07023522786c63d171e14445d74ebd837e18741bd87b9130626046418c85183618ec75e8dd29e1729bc5178bb09e13163c58d4f079e06260a782c62911c13c0e18189749e0307b40f48b909dff1a7c3dc4efd836634526c1cd830f713bee2c78ac29df31a243438aa89def06cc3244ef59a2a08942354ef38c96191c778c29f03b53bbe55c8ec916d93bb6170846a9dd7035c1aa4ee987c23b9e0dd83209dcb08d4119819903f526be17089ae9dc72c2c1ec8c0c9dc32c141cb8ada9dbf2b745838b350e4a1ea4337864905ee08340ed4edd9666352c59a4ed78e361b7c3ed87dd178e3b5a76dcdf31ce93b6638d87db0fba191c2928ed7827e175276ac82713553b4e650843f06c23b460f78ecf9aee39d2766c6ad0c913b2e21f8bb89d930b841b9846a9d8f0ebc3e24ec5909a217a6dfc6230e9e36fa761c9a30fd13b0634c8aa89d7f15142b64ebd8fda1fa43aa86f50dee0f8c75dc44308822ec25d6c231046a0aa45d682e69d731a9c3df4eb78f820e5c1ce8a8a9d6b0e743e04eb3820e2e9a758c0a10b513abe532801112053ab61ec82e113293aae45a83429d530c0c4704ea7875e1f0274cce9902113a9640a885e9d471f6c3ef84171739215642a883e9d43328474fc8e113453a760be881b10dd3a6e00688f09d2f187c74b4bf3885e2fcc4fd4e9990ba2e3a74bc62117213a5647c84f89d233a441c0837715413a46553837b158139f673e836f06f62af273ecaa106ca2a8a4fdc3d913f539d6184834284c309843714e7196a216c45a24e6d88560f7c2354e5f84de388a2adc55f0ab62ec272ece5d15460e145434e5d86e20dbc5414e3f95ce1bcc5714e3d955e163c5544e3982ce043a70fc2c7059606c2707c20b0ce9381e5758ca1160137e613788a30dc137d65448ca1150d37ae54d8dcf150534663118d189ae337ac6b84df3885e10fc56c4deb8fda32847074dd999422ba46a58ae69b871cfc3694daf9bae1bcc31c4d7195de333c56b4cf78c3a18e251aca3516ce1bcc5ac4ca1887e1fb263bcafb15ca0c2421f83c49483008c0108332947b024c0204a39808203f251ac6ed0dfa2d5a518cab916022b4c50e8b5a945b2b8c5068abc94530a3c370493b920616c449d4a2597921f2c37e8aca943b0f9437e8a0d1433328c3e64a15806e00d433a49a1835a2682508c69b0f7128360df8bea941319e45594a0595c60e7454a49ff86660cc414e81dc93f70c0c1b981bf064126ce215836708d526be0bd837f08e5268614881da932b0c24215836703de0d0c4c7cc7708d526360de8be292db0c044b6494f8ff6253a4bfc67f1bb125f63fe8cf692f719e4650401393e6004a4bcc9d312f125be4e5896e92c327ec4b0493b93c624ea49cc9f7127124de4f78936926b275c49a4933938e24ca494c9bf1251247e4f5891e9237279c48d49199386246248bc9cf122d240e4ef8902811326ec044490193722402018c01f0061009e4d8802691a700544694041803e010201fc01f007d005e04580168077022c01d40178052005a01dc029007502264d980888023004404440139472004a4bcca19002525be508801292c32904009493b9452004a49cca3d002524de51a8012926b28740094933941a004a494ca050025247e5188012923728b400949199412004a48bca150025240e5128012920327fc009407f80fe004a03ec07d002500de01b8012806b00d400940318062004a013c0270025234e4d780128103020400940338066004a028c8d300a10036469800c913b234c44e4075925201d240cc929103123fe494891691f724a447d486392c2218a41ac9611069206e4b0881a902f258440b484792fe211a40ac97f102921d64bf887490ab25fc42a484d92fe2132416c97f105923e64c788f8911b263c4464873931e21ca425c98f109518b64c6862c919b2634466488b931a222a43cc98d10f121464c6885091c326546f548df932a246a45ec995117921064d088409187268448c428d91be0a32095c8df0255227e46f88c2894f24cc2534839926620e2052c93301492256499891e8a8325bc2a047b592fa1ed2433c97b0f6921964bc87b48c5b24d43164863927218b2423c9370c59210e49d862c8a83240c2a048419202150228ac8ff0a29129e47084a68627227c189428d912a0a320acc86702b104ae432812a9073218c09540a5908e029203ac84300e920d6420807480a320e402848339066014240dc83500a1003640d800c903320640064817902e003240ac815001935a634086871649357633c8dc29ab318746ee40df86c6037a67cc6971ad1310e30d8c42977b) (ReplayFast.packedGroup 6 0xc0c1f285cd12422494491885b00a216bc13f86fb114230b41e4898b02161ee400380090d12218c66f4fbd802224627ddc01112713ee635187bc987f00046028c3f13913ede7428ca3016930261818c089f6b2a8c5538e3d18062ae27d9cb8b0f993ec63568c0a9f4b20d47d2884f000e02fa7d7c74f16c5211e0dd832690630f944528dd3036a283418183230b5e3014220844317923a143e685c51f3a206c419882f109e222c41d80bf001225dc7d683c9113e26ac3f48cb31062211a276c44108860c0c1f285df0fce20fc5c78815175e3cf427686f90c521b4a7d6c6c904b93eae28b856c9f53285c7538a029f4f035c07c4fa5906a2e3c4278f3d017e02744bb86cf07913e8e2c98a3a9f43374c2d78f9f836a2e9a7cec3030b5e0c8c40d809d10c2042a756c8a5064628347564f9b86060f943a6875b05662d3c5a583c50d4e22fc44f88a5133a374c50687cd0366366c5a44f998606265c4c888a512ee22ec1e383c503521b3c12e804b0376042c7cbc0b3064d3e3e18183e51f2a31ac4d289a3114a312c45e8f430b5e2f241e385c91f1e216c4174f9586060f9441a883b10c23e545e487cd0b92172c4178c098b5e09fc60488a09f2b0c0c4cb8991114a22ec7c783c69f271b3c12e4f9181760c9a7c7c3031e860c8c059810a9f1b3adc5434f8b86f60c0c1f289831302312c64288bd17921f346fa8dd31e860c8c28981b5016620bc419881519be216c445862902163e2612e83c89f0f2b443a28acc9f0b2b3c3a08ad09b3f031c6cf4f83929a15b27c0c42f157a300c56048139efe337c31e830f10253dfe310861f10213ab65a480b91d5a2a4a7bec3d9085e0c0c45088bb18360f1c1e287eb0fda0544159853f1257207449585e69ef721540aa83449ef32d3c3a08b4c9eef1ab43518b6f16ca3b3e3a281ef1d9e1faa7bac1af04e13dce192861d18b13dc666f893d0c753dbe10680349ed716147b54f6d8116023c11a4f6b8b062c9a7b4c2ad056e08b242ac3451cfe21540674f6787ae1f7a7b2cf4904b93d8e7538a989ec312d43204f5f8e8a2c3a7aec9e70e361c944f7874113e53d6e5ac874116ad3d66588874116253d5e1d78397150d3d5660189ca9ea702e47a8cea7137d3d3e7538a949e9b160c58f42258efe08943c24f4b8d5a1efa7a4c62912ed3d1e64483229e8b160c5544f4386060f8c7a0c0bb06453cfe36a85070db13bc6325864703563bc279ec85d111a09741e48f3b813a042a79cc88d171d3cde0f2822c9e6b1c4c799c6a10c91157e37f855f0efd3cc630e86f50da93c360df861b17be1d6c7864f2f82fa17fa455c1bf0d2a22ac6e94f2d837e1902795cb6f0e8a2d92169c2d31e532b245628f278b062b0a76ec1ef1af10b4e1698edd1e1f2d445968f098b122c72774c75f0cd93b761698b2d155e3b745a48ead1db13b8e3a08b989d5b1ef43e086a30d5a0ebc1ce8b4b169e2c2c7568ae09dbf227c4d54edd955e0d0418183b91dba22846428cdf11ae186c5a58ed715261f0464783af1dc53b760df834106060c944fd80b916163a9c5494ed995263b5e2c58b1c9d7b1a8c35685c396961d145a743bd85a21e1a169cf0f05a60ef42ee8f088b7f170c2df8bae9beb0dec2d7c3031dd10ef62c28f0f06f62cac59c85af1306260464288df18361fb465087e9085e37d41de8b2e9beb1cf476b8b331dba352c3a78b310d423b7a1dec42f160e287c52f89d913b629841bd81bf0d2a374c75e83bd16663a8c2d585a28b5f1ee434f8b1885a70b4c59c8b4716e217742d787ed19421c3e2178aed18062c5a2d7c5dd0b5a27e451f8303134a268c4d489ab12ee237c49888270b0e16842d18103020e04143878b5d0f7a1f0478f86ad06ba10bc1ec846b05c22dba169c2d30b5e17745958b451bea2cf476c858715213c963a28b98893f127c25d4ed98f7a1f0435186ad073a0ebc59f8b430e8a38426fac5dd14c6288c4ee85df0bc20c0c2c38a910f820d741ce83af15be38445848df313f60f644508ba11176337c1a28e7f078e187c3108b8f014220422d7c7ed085e10a41dc85af166e381c58a8587153a299606b839506a916be3f6842f077216bc3e085871d6e37d41d78d708b5f1fb42178ca1160e300c56e42d3935224c44d188df134a0c0c1dc85af166e27d451d8a7b168a16b42ee89770b0e168c2d08103020e0414274870f16b60b4c5b48ed70e361f743ed86e5027e0a4c16385d504e214940d6864c85a712944d188df135623dc31584ef09e61b1c408880d105e2e3c1f081bb05a60a32387c4a517e618743108811001a21ac47e817d0bfe140429684f88b5f269c6dc83030b5e17742f085df1656288c53189df14ca3b6459e87bd0cee1a8c3568f25167e2d0c58d8b410e8a15843bf87870e360a1417082d70fba2c2441d8c2912b613fc3874f2593461a8c4ba8b3e9db3269445289fb1db116be2d78f239e2a2caa790c6a30c953c562c18b1a9db32c242c38ea71521250634b8be48b5f3c544a085af1db2161c78fc7bd0f823adc78d83af152a2a1c3518ed3152d3c6e78e8ed315b13b665978b331db23c6c3e045af9356209c4d188df117a26944528303085e0f641b983c71ba611b41e2846b180a040c08381b50376023417082d504ba224c4478e210b5e16844bb84a5102a28ac5198a370d5a3b624a0c9410606)))) (q (q (ReplayFast.packedGroup 6 0x21847cc48479f862caa418c7ed1346312c7358bc88b7f12f4326459799462f22129c42f04a63fca276c3791a0d094e40082530bba39ac5958a63144617745a1830307ca2f244cb88a5132222ec4cc89591b721f9c2cb85bf09da1c1416e85f70f0913b61818bc9132222ec1f284430176177c7c0885d0bba02cc08583c9132e2294801899912b213b43bcc1a912ed16fe1938227044617dc2c187871649165e18183e5200617745f583230b5e3d0c0da80b309d915966518322893f161c52f4253887e0f947db8f571062266c498900104a616c4806899118361fa41818997114a400c4cd8931118622ec217844108861edc24f85830b6625dc2d085bf20121294366804f1d2a3e0224fc7e9114a10bc2208443166a352c3a5859684a74034418899b126240044c88c1b0fd222ec4cb88a5196210bc220843f08860f94181849f0096013c0dd88471cd62cac059858320123e0440e883f02fa2174484882d10fa17fc08580170aca0f243a282dd0ef2094c0fd822e893f20c44cd89312002264460d87e906060f944cb88a520063ff4595900f009a02ec19381bf0b06127c8048f80893f24344718977093e15da807c7e906060f944529003085e110422185830b7f40242df8b249ffb171c7fe500d943e402e2c18a1aa003297c2e09000a0131d2c5924ffd8b8a170475d874b166920c6220844307ca2f2474287cd0b8a17042d889d914be287c59a87050dfa156c75d8b2f0e961fa44d289a7127e20c46dc8e930f861e1c3518b1904422cc426286609f6f10fc1f2830306f23edc4cb8991114a306c50683230fd202e456e8b35165e0e5c3a28ffb16613ede18183791f6e11041f28bc90f9a17142e085b113b2297c50f8b350dda1c1475d8e210e96224c3f489a51346229445e892597d624947fe4d678eb213146b38cb2a00f001c04e884704b9401616e87050f01400e00c801b064d24562c88a1a8b2f20d47c08915111a165c7ff817ca003024404685fe8ab702442ad4fff80960c0c08f8117064e3ff61e481b504b9165e2ff85610b2d3fee35187c29ff3164459248f791ee3fde7a28aaa9feb03e407d8135032923de169800d11ee3cbe7978b389fdb0e743e14f2f8b062ca247bc3030fee1fcc47b8ff3085e0f641b982e108d6236446b88d5114a22f460d83231ba616bc1e387ed0fd631ac08c81b502a217743a687411446298c79e8b8e91ef0c0c59a8b43146e27c453b8b131fda17742d6842f07b2268c5f988bd11be2d641e288f70b4209445b384e90e361b922dfcb8f106a16fc4378f2e9fe73c5c5834ff18d462f6a7f7c3791a3616bc5d74ec987b23b227f6cb43186e2c4a7f5c42f0fd9211e18183e1108d3dae59b8f6b16a13fa638986469fcf31345e44fe58c9a3f8e4d086e49fbb1a8439286488b6716cc7ee4fe196d218745ad4ef587b23bd27efc55d0dde1dfa7eec1030b453f6e27c85a89e5f156c797417d82fa3f6641a886e9faf083c33a4fd584120d4a7e7c8bd11ad3c3e1818fce85a70b4c7874fd3885210fc2178ae114ca2c2a7e8c71b0fc53f3e1f18d5a9f9b144c5d74fcb971e3f26446825c9df710fc5078f809d5b09741e54e8b8e36193268dc30307c6346a512c989177e1982169cf6b1d150036169800d15422b2456385b11d5a3bec4d289a31162289277dcac9158e177477d4fb587ce1f3413f83c49f03110c2208b8e944b312c62f8ac10f7a1f041ae8397157a10fc73a81ef159a323c3518a2515a13bee6508f810fd92636384898c9abf0c246af4ead95a63a5e77d8ac8974b1a240f78ba50f710f064cb89911186168c2d08107078214e474b8976916f0f7c0bd846c8a032934008893289d713ac2d0400d85a600342808aaf148e281c55685b11f862f24221843f088210bc4c888c318362aac2ee87e90b0e168429c8585107622dc1c44501801a0b4c1b0837b06f214047da8fc31d5a2d12280c00d06f20dec1b085011f6b2b845a88eb515253ab656f8eb515211406006835d06e60dec1bc82d30f821402735c5c11cd51406220844306062d147388a3b14f617745e489971322266c4bb88c3183624c42d085a30fd214e436684a50206207441a88fd10de13e40be85010bfd0036169800d155e2ab47e1843f085e3ed2006c2d3001a3c3c5968b3b06060f942db8bc91d5a265a7e3c983130222f460d83c70b3e1fb2491c8bd1245003600682d29f8b19dc324400d86060f940068fc313ba288c5318b2b0b822f244c888bb18360f143f587ed18d60acc2f08f949f8716c42ee8bc9070e1fb2006c43f085e3f0c0068b2b15ba2c1c2d885dd1792265c4c888a5183628343f48b2f18161a8c35689fd96621d1459a400d885e1104221830307ca17045e489971322266c45288c3183624c46028dd31e8616bc1918a0d036a02cc05c8fc50bba1fa42d089770a721b342528fc709f223f402889fd00193f1e02385010bfe160c0be8869143620ea7e2c0b9016617045e48991117626644ac842f1446298c2768f1e9f873a2c220844306060f942e08bc90b0a265c4c88b4513ea28ec53d88a51186306c2ee8dd306461fa42d08977036a02cc29c84a517213f060f786609f7f186c33f863c924b053c7ce4923813a0f2447082b11f59248618183e517921f342898c090b9a047409383c70646229445f45cd8b9a206c49148638a26) (q (ReplayFast.packedGroup 6 0x1d042f185e5206e26944d189a7135622947a48977117a36e41468f430c563f7c75d8baf106620545c7810704ae0f2a81bc741173241245754df5947a37d27f7cb1f0b122cba6fac37b0d3628444c48c5b1fde41344c08c1b1306321464190371bea1fac5cc8589208a178c5954df586f628444c08c1b20a214fc82c85e50b1237d282bc029005a28ac82ac1bf046137d61bd869b1422262462d904d130632146fa8303180a320c5978a1f11562e3c1f18baf0dfe12cc7965037860632146028c8314362c7c58c81bf205a40c44704fef8bb640dc1bd8a111302306c4c48db90d3641543a087eb1732110c82d90571fbe3fbc82c505b8122023c3c34fef8bc60dec5088981183641444c18c85060630142c48a1f15ba2e3c8138fef151d41662c48b2aa0af2c6456d90270b1a2a3282ad04320a72c8c2c48b32a0a31104827c74d0fd5315e3978c56a09b3db40df8a6a9d5b2a3c703c191072a124a368d001147a3ab48258b270da22d6c0df869d14f628ec4fa8b371c0e26946e588a5205a40c45f2504b86f20d8454e902715d5381e5938a3d20020ee47039049a04e3bee2c58a9c8da31a7453e89f720422da46a589ab051a29f44fb902116d21d046a589a71b723f7c5a2830313463c1446f88bd134a29ec51d89f520922cdc4bb862b1df640cc4178ebb0da2203408383caa09329f44fb8b4520422da453d8a3b13ea13cc59b90330c5625da81fcdcb0c753bee18183e302060f2436885a89d5b28f41bd8a11130626244c08c83190a316c60d87ed19421fa43a5903f147a207c8218df506f60c0c602869b208a3d0c82381bf1d5a40b47b68baf1d763bec8138a02a08f162458f5045965e2b747569027151d410e81090418e36008c012864ca07f0dec50889811836352c5918dd9204e165454c481fa06e025404c881f0c3140f65b6903b964a162459a50318c3e1884818501794f227cc2ed856312f935268128b13085e35243f689a51356229480b50399d4620dc20a8e02814b0c0c0598107014940de04a80990c2d40d63a087eaa06716a42d08107020616d45d3428d87c206ec16e82550de20a327c8c30307c63e42818c3030b5e3d0c1928ba9975220ba816c4b70dfe3cb2810cc012023105c4be4eef8dd618e2756c3791a360c0c60285af037e3db419280b9143e3e048088eba9adb0c0c8008d6d204a0ade756902d056e3bbc51d8a7b162a10bc8104eef8d3628444c4898b177e209c777901f20572c14811c589160d3bbe2ed8429085e1f9c6f98a8b01ae1604260835b12f207941069022856f40b48128303205628ec53d8b15164e10bc1ec82e10d3a00e477788d911ae235465888a5117a306c11a82330b5e0f1c1e28c6b0fd606d415b8151106140ae508898b104e40c480f902aa06310bc815502da04a0c0c5b68a3713e229dc5898b25085e0f6434f87b91306260464288bd183616bc68a8323078e0f1463587eb036a054404e82b300ea2e3c40888931e0a0972756d02507723ab48178b1513a6284481689811516306c3f687e91ae210a439e8745161e035c7068a14a05f10bc80f8ed50fd940b634d8d49205716545824ead96da2c4c592869f1a9135b651e83030ffa28fc53f8b7116de404c594837b1306260464288bd1742306c2d790290b2a2a7c0c88d6d15da10fc1a28e751732079c6358155056e1d0403a8855112602847565029a026260460d8b2916e228f46508aed0b2a2a7c813c1911ad940961bd83731629408e3308b0ea0433bbc1ec884791b2235c46a88a5117a306c2d78dd3078e211c1e2501f87b23bb280ecb0713f62cba80dcb09203327ec59e5017904e3bd280ac78707ae0b442474eef962a0f647774ef596da3bd4589501396e22dbc1bd8a10a02306fc37f83250c7602ac7bf500f8d4e1f0a6ddc74d05ae36ea800c00d1e513ff62c18ac49fe70f9c7cdc7050f9934e664d86fd1a722f8a7bec4410886207475d896507ce1d7437d87cc9b7736ec3f54e1d86220f1a6c0c6a30c91332e2608cca83d3189c0f4865c981b238c5d781bd1c3923de6c085fe85a7026c0674253855608ca006c303001a0b4c1298a2713c2299c55788f716a60f946068801161610bc1b98b2d1fe61fb463587eb1f3640047be89971322267445288bb104e3d0c1e3846d02a23f667ec817e9efb299c1b983e5144e2f243e685b70dd23df44fd8beb169206cc7664ff386e60f9418189a5134626ac4528c4b117a209c7a18bc9078e11b42db85c9028a3e72606c253001a0b4c47b8b5307ca2abc53389e1144e0c0c4058b4f181a2cb47fe87ed18d61fac3a6900115260ebc7f989971322229445d83c702a22e3c4bb8f9716923af43e1500187ca0c0c1bc84ed114230b445d899d078e2f240a885b71f293ff659689a318963fce5e48fd38b6e2cea7dbc1a91f593e661cb87c29daf22941914c0d84a62cb476b8c0c9f2f06fc7cb8f7e924b388444983e50606249274ac3e5114230b460d899d0fd22f243e6874b0b92172c3828eba981b3f4c54948f7955e299c513830307721fdc3f98b0b169e10bc1ec8373181a236446b88d5114a22f460d85af1ba60f1c1e287ed108f31ac3f581b502a20acc418cb8f0e823f22129cff711ee0b4c00682531f860f9441885e10bbe211c2e08bc91322306c3f58a2314c60c0c4c888bb078a0acc03a88351126) (ReplayFast.packedGroup 6 0x2ad45518741087e1fac4d287f5138629243688ab50bb6158c4be8ab10c3a25da423c1910c250a361ba8d0681a32adc0688aa707b210bc18187ed134622f41e389ab104e269445888a50fea17bc1a0832308da046404e8145155602e4541817f1d6a21a45518851019e0d12068c7f5138629243688ab51a9626941818c491b7e25dc559861d0d462ac2052c2b70606400414689df014a28fc53f8b6f162e10bc1ec8373108d02964ca87f50bb60c0c1a080d1114e22844548c851776230c60d88d720a23b3c4e88a57142e2c246da85e30bca2c345c781bf0d2236ac47c8b11160e40b44098cdf00120294083861b09f2031c58785a70b0213342d5860f0fb61c842b74ecf885e407a6dac7f51f720d0406888a118362c3c3a28e111d6e2c142c58ece81a31fd418180d10bc61794768901d1b6a10bc1ec89fb203e0c8c2768a2b14d6236446a80b3152a22c460d8eb50fd621545714db58606301452b8a17161a06fc3489037064a214c5c78f81017202cc06790511d6e26946da8ad89da317942f185af0fea0c0c7dc8ecf1da210bc1ec901f1ba6236446b88d5036a25dc45e8c1b078a41443f586cf0e8a09745178a6f1e713b467dc8b0f0e8a2c142c58eb71be62b647688e109d9f2c1c598842f203e1d145fa88d481a32c2480d842f203e3ee446a80d1167d2656589837307b210bc53b8a3706062d0c2f185e5132a228464288bb1836235c1e287eb08d60acc16d8cdf171e1b3c0d48fc8932b1fd41b983d914ee27c451b830313f6374c1918b59036a3ee45b08b3509da02cc54d8eb515d226540f782d51cea2e3c45788111a5f18944704bad854210724efc80313be2dbc5d68b5d037e1a445ae89f914fe28fc401830318063a9c3e08aed153e0d7421f8d2f064a229c4508bbb1742306c1a2905118d605540648b8f10262ce2751cb8f1f0236ea5d6cc031f722bb45b2843f06c23b3a4efcbad10060c0c6018ea3202e0d841818ea313be26946e588a51ea63d3c7a8c6911b553d3e4018f4f163e162c59749df8606200c60187b71d46405c21f8c3f103e41445cc8c6b0e823d5c0df869113be17947a988a711422eec62d8ba11eda415c1a28b8f1ea21b447b180c910262cca7a8c80313b63d4406488129ea7200c40f8f57037e3d5419286d11ea6276a80bc81f13962b8c368869115ce3eb630e88651b55277e5a089df0da13d5e4f386d116ad3a8e401834110063ee42ed8563103e3a8c4d289a311623d5c21f8e7503de27ac4be4f57a042200c6018ae718921a8c7818ae49d4740844018c031d461d045cc8adb0f822b742c58f569d472b9c5cc8c490e8a1a8c5af4d1b8c3a33e25d6c80313e629e43688b6718062ba41b0901716b206fc30e880306061f041d78a9b18b20c0c5d68324851b0adc800828d1a362dbc78d8b169a37346c78d89d30fea0ee440f8ea3161a06fc3488fad1d6e35c456c89a506c2372c4528dab1ba62c441eb8837205f17443ef4fad9a363c6c7518b0d037e0c0c1bc8fad134a229419280b9160d3eb61bc8691037e1fa45828039160e02e425a8325114e2eec62d8f2d0eee08d27bbc1371dc3184c30c85470add3a8e78d87f50c5e3a8c7704f1b86e640ba770cf1b0f793a8e3fa83390f820d748178eb71dc237662c58b069a371fd41818b13085e0f641b987ed134a26ac45288b1104e374c191846b043639d45748eb515362eb605c8b34851b0adc8008bad051a346c5ae81bf10060c0c6018aed06c232844d288a5064a1f041d78a9f1a5f02e459c4d1b9006300c576843f06c23ddc3de428d9d4633a46978dd9134a268c4d389ab1b9622944588db91a5e200c1818c031eaa1d041468dab20b6279458f8a2b1e9e2b8c7ef83791a3610fc1a28e75105e03240f38f0510193d564018c0316ae2b9c7b181bf06c20c9405c8b329b5706fc6d54dd99006300c6ec4d2f900634bc4d28f55103e1b427aac9d713ce06fc4dc89b1002a22946e588031806276c4e5902d17ca0d848184d2f90061fb46508d2f1eaa1b42751c80320423a8c4d288b1114a26ac4d389a3204218bc40190291b72118c1818c031f5a0a346df874106062c8453789e9145e2b9434e8fdf1e0a10fc1b083451cea3c7c06481e71a362e9a814c8031f713a8e6ec8ea30d46302a810c8032027410c38d87d30fb53eb65af8ed315cd3a8e3f48d4b0e8a2d7a5d6c80308c62dbc4f88a7714f227cc59286d116ce3124753867715361f041bc8039072e376457489a51da6372c5b086a316b206fc30e8bad096618f215bc2b7157237d65548589155535b6482803c8da33a8c2e89038856f1b448128303056d211e423901e8da328f46b68303200240f43688b7120262ca4814837b1302176c5d08595153e064481386130c2e2bb4290843f068a15bc06385450b011b4651e90010da237d4593904b166e40845ad86bd164e12d4181869d14f628ec4fa85db168a179482285e32092229c4508bbb1176306c66f902d1e5a41443f586210e022e3c75d888d07c6040c7d683c8a09306fc53d8a3b13ea0c0c192903701722e3c7c08a9d1b7606442ab8616a08b06fc53d8a3b13ea1cf429f87450e9a2d8c33781e5171e40dc4538bbb18b63cb43bb822ca06f06fc18185af1e860c945d780b3205a3dfc432cbbb10c94086825869d14f628ec53e89f713ea0c0c8108b69168a))) (q (q (ReplayFast.packedGroup 6 0x2be4c88c1b0fd21d2c3a28d4b133236e40748379088210fc2218f1b07ca13ac34886fd0a8202bc048808f0f1102be4cb8dcb0d2206fc31d861f1e5a229418183272006264446188bb133236e45c780af109623e41e08d070a1e3f6a2a0ca1710063ea2057cdcb0d2206fc31d861f0c423cb44528303064e400c6588b8f107e238c7bf887d015e07ec7d2804f05ba12e43c484e1045d089e074835d088210fc78d83e506062f243e68ff30e061bf43768dbb1dca128c11385bd1ea63884417874b11261fa474984eb134a268c49f88bd03d209741e4852f820e2034278c62512ed089e78d843f07ca1f3437e84a31dca36ec37687031fe62f2407484410886089c2e58f551d2a206c710886111261d2c3f489a71b72268c45e89a5127e0d7478d83031d2613ac0f4825d0792042c0598327043a088c330852f0f0d089e78d84a31dca36ec1ae83030bde1734093811d1d2613ac3a287e9134a268c452893f117a0c9c0f483c9044e3f2a275c37906ba13ac78f4227844606d411383790f6e0c0c2f7874b0fd2268c4d388bd1b720f243c3825d0ab2224c47f859a89d71f0c4018f1c81d3110421f84431e360f941818dbb1dca128c07489971322229445d88c318362fac19185af0fd2352c0da874b171e223412e83c9023202745d78f3d102216ec27544a394ae0adc52740e987ca1f34376870317923fcc78d843f1dca36ec2208303114e3aec40d88331c421d2c427887d11261fa44d289a3134e32c445288bd17d60c8c49281b5124616dc40a80bf09e225dc25186250a8207ec3bd877d01d208ca772c9c9056e27426ddca17056e283a453c441087e110c1818f0f023a229c4508c5b1176306c1e487e90e8a1d2c3bb87751b760974449888f1dca01d26ddc1b5034208b2518c3e5060628dc4f88a7713be1fb44d289a3189622f45e487cd1f6a0f1c518883186e60d844184a31823a144c710895d106622941f28303141a2fac191870b036a02747a4881493bf10fc217883195d22c4c15bc80318050106052900113be0adc6dd8a7d10620104812483194620adc6dd8a7b147627d41f283031e9e178c2f28f57132e264445288bb18362fac2d783c520a21fac0da88309eaf17942f183e506062f247f9859f0b7616f41e38baf113e2e3c4d590509e9f0adc6dd8b449deb0f9418188bb18360f1c8288c6b02a23e52518c2b71b7610a421f8aeb14620d741bc8eeb153908a63bf82290f093b4637e877e94630adc6dd8a7b147627d45188c2d133a2f247f98b450bc63d4a518cdbb085e2c5421f8aeb07ca0c0c19180a7166e13b45184dbb87ca0c0c1bd869b1422260c4c489811896321445e8db918362f243e68ff320060c848288f0f0e061bb40da8dbb078e3f1c0a88a631f3936ee787830307ca400c3f3905b105e2494445859f1f1136d61e286c50fd526564c18c4b17920f943e68513190a0dec78788bd1156110c2208ebb0bc63e2c43142b796da0dec53b89f1146e0f9418185ef056e26544508c2d1176306c4ce83c5078e1fac5e482b302a2167c7c78920932b2db415b837b07ca29dc51b83030646029c59a84ed153626545748b430b6e2f244cb899d18e6209c3dc88511de926561bd83e506060c844ca83e506f60c0c19180b309da1fac6358db51792265c4588f7a9b6b0dec6a4c30307ca15cc19142b786f60adc2178b13087e2ba41bd83e506060c8c0538b3509da214454d49df814a277c8128d491e363b4458a8a571422260460d87ed1eae1fa26a4cd4916d928c654e8851832221424efc0a507ca0c0c80085ef13be36d43f689a5134632c44528c73189622f45e487cd1fe60f141e386e90e061bb47a7811d06060f9480183b917d60c8c50881b3036a29ec5188baf105e206c483888b109e192412e867700de01cc16b8dbb055e3e7401e82330b6e00e46834db59b6a3d3e1bd8a7d008301048254db588820f941818ed1180a16bc6da89a5134631cc62588bd14222f243e68a7b1e1e1c0c37689250b6e2cda6daced1088210fc22187e91a961d147be8f4f1b693df618183e5064610fc7ab8aeb147a409c54e8f6381722cda7abc74b0e8a16bc1818c05088210fc1f2869b1422260c4c48c4b18b62f243e68f0f0e061ddc4198ebb1dcb21f40148ee49eab172c2e48eba9ea716ec2de8eba9e9f29ec52f8a110b6e3f9a789c991118616826dacbeb036a16bc53d8db5142207ec4c18f1310f53ce644f899c9e270c0c1f28323189622f45e48f0f1e793b461f288a1185a306c4ce898b0fda1fa45e487cd1fe628443a5870313ea28ec53d8ebb0b7a2d126dac08b011e29ec6d5c69b1422303c1194d07820e040c05f49df96da28dc4f88a7706f62cd44ef88a1185a306c4ce898b0fda1fa45e487b90b96172434f868920123df24efc37b07ca0c0c5f5832309da029c54d819110a22ba421f8ca1132b26944588c731cea087c3dc4851872a3c4a15bcc2d13161ee4068c69f1649029680082b7014a2aec55b80d10fea281c52383030bde2144553842f07b20d0455685e30bca2aac4ca88a1190a22ec60d8cdf11ae0f1482887eb035211ac5c7874105be3f224cac3d9085e281c523830306463d0c05c80b315063ad45518995116221541a287eb019e26ac42b8827106a0b642354995885e23644d2846d20a23f62428c7f51386292418186d11806) (ReplayFast.packedGroup 6 0x173c09f8775083a0a4c14e8f33161e1a243dc89830a822c4437286e10a9a33d23bacc29003e00844e589bf03220e5407e44e58ff20eee39287da814b0dec217843f08520294455858d09ca1fe41dd8b0d15c6381c54a45998b122c122a0cc8511c20c8431181b307c33ccc58740a5885e10fc21480a50b1a1392052c773087e110421783e10a820dec181862f037e1a543dc8983131226046418c8518b6301419290570166204c470887b1132188430d80a48ac7163454a45418b122c7c1ddc7f90e4a1f72111cb37085e0104800837b0446176c59c8a6113b62c1c2b18ca5077622ac4be8b2e87c715ac30743bb96720dec1eb83e307c20eec2a08b2f0d2a1ee44c189550ff210bc58389db14c2276450f8a5f0fce1b445958b330bc63cc475d45418ff210bc58389db14c20dec214904316661f9470182f7092a182c3d886770d421ee47838b3084470dec21784290082400411188ab167229844ed8b07165e1c9480887f90fca380c17b84950c161eb43d8873d0cee360a272caed162e2a7c4028e0687830bdc3d6422387ae10bc21f84291c822ce45478add160e1fe470340a583f60b9c1164041a00202940028ab70082088a112c2290789088e50389c1148e0f941818aab044a2ae411187ed20a21fac63587410e8a2acc27289971322229445d83c5078e054403a8b8f112608a45f5832706ba02cc4bb8f7f1ff62ac2112ca07148e0f9418183c109ca265c4c888a518e622ec60d83c5078e41443f58c6b02a21d045c78873111a08941148e911cfa0df41938a83014e2142272ca071382291c7ab8aac89472f0c19143c195561fb4111c9a31896088a114c19b04f60972112cb830642066c13d81c480e33a441128e7c808310fc2178aa3154e0adc55c8041085e2a9c21f8aa3156e01c4112c37d03522a0a038c42f154e10fc551842907ca0c0c0388223132e229419180b914ca2a0a111cbc9015f16dc5564071815e281c4e08a4707ca17bc5e487cd1fe61c0c2758f0f185a262c038419f833e0712020cab9156e01041be8a83085e2a9c21f8aa3035328f48134041808202be4cb8c7300e33b043dc4041940e270452383e506062f243e68ff30dd21bf455880410fd226944528c7306421ee40d98fc480831c0c3a587751d761ee45e18f0e800b02948008041015e0f04111800480db2fd44c84005800a0dcc1b08ee5094600141b9837906c21edc1f283030bde36ec0368997133226446588db91176306c1e283c720a21fac63581510e821d145c7883b107e2234489887d12ee06a412e81fb03761c1416e85990d3a1394117406d800a0dcc1b08dbb06f23d5c3bd4005845208943be83e5060601b42a082250efa00144508070800b2f242e58ff30b92388444983e50f9a1bb42db83031176306c77a83c520a2001412e4071844a35245e4406d80e201b403985e31f1d08963be822904491df63db8303187e301419c8c851dca235c7674229943a0f94535822914de3ee4351880314ae3b3c46c88d7114a312c5f587cd0366366a114c6850e8a267c82d422587ca0c0c2f78225045215064cb8991133a229445888bb1836209c5f585af078a0f1c82887eb1d9e06d40a8874104ba224c03a802b068a36ea114c921143e3d5a112c5e318d60e1c4904223815e0f043be830307ca229c4cb88a52006264460d88bb133236e44cd822506f210bc220843f0f6e17bc6dd84a30a82088c38187050dda08a441885e31f023aec44680bb1ffe040c41c4831844a0de421f842f0ef71dec58442298bb616ac2db8831108d088e18183e5114a400c1bc87e70882110c11488c51f0220ec482891311fe00f434e8e2b200a088c7c88bae844b1f9c2178441087e1edc1f283030bde3b946dd84a3114e265c4cc8991114a36e445d8c1b09da3d0c5f585af1246089438186ed1d76178c49249238882110c462883b1d76244c47fc55d0b31229e217843f179216dc3bc4847885e2c22418c803108d1df6217843f0a5d1dee2cd85408ef32c24316c2b715bd166e4018ea68a832a2c4018f8c8a5f2c1c15b8adc89d717342f18eba878302bc4ef8a7713e228dc59a883107ca0c0c1e089971322229445d8c1b17d60c8c2d783c5078e1fac63581b501660544159883f00ea20544498f6487830f941818bc90f9a17242e58c091c422ebc4ae83c10e16283445088bb18360f141e387eb18d605441598b8e87830c0c11388a51e920c8c0598fa0844f22fc4d28db4815f0f9418185ef14623c6c05787ed134a268c4d388a5127e312c45e8db920062f243e68ff3078a0f1c37487030dfa1bb408e83c1103638845d7882f044e2184449890706c236ec27585b70a5e1de412e806f0e9a0abc4bb810b001218b434286611d46135c01e452f80e201cc803810a89d73c6c1b08dbb023a0f04417893f060617bc27585cd0d0a1d140f4852e8783019c034806b14ae128c53588031da63ee47854227914a0c0c1f2832317d606d40d9811d200632c42f7881b1c422ebc4278893120e097403780730e9a0b5c1578f9d0b6e341c11386770f0e08cc01c803c844f19243de8803161902be5188f1b087e128c05740e98dfa1e22057ca31087e3c6c6dd8227015e264460d87e90e960c0c1f28997114a400c6e5844108862e3c07481bf0d221bf47cb863a81d3089c4c88c1b0fd21d140748f1b09d5)) (q (ReplayFast.packedGroup 6 0x31c1a288b1134a30ba818c2cd08bd26ee4dd8021003e03d42c08187130d40861f7843506020d7c4d289ab203f2294458882706420d0c10d901d87de11aa7cfc1bb1f3d3d061f68f409a2f0d7c2158d169deb003c77a501b8fda31ac49550178d660eca808c9971a113e260078e311f2e27dc00789350b06162c4f18f89137d40263aa883aa00f009401186770c95400e3dc88e113053ffe223834502aa1fb27f3c7071e5a3f6e28787ca9f9702740844fc9801e38c27cdc3f51f353f162238fb181960d1249dc00f12753eb630d88e08077139c2ca803a9f4f03fc1e74fa58b1a276a7d0c3cf1f3b058c0874f97801e3d9449a4f95818e03d27c7c9290b1624d27c6c61d0c46279c7dc89ea9f130ebc7c44f8b8b921f2a7c4c021003e211a7bec49d09ed232640d88c907f13dee33b802500461a346754f738d223eb2631c1ef06de318c5084f658b12276a7aec77f09ae196a7abc3fd07993d5639f862318710396072846c824311c4090846a9e9f279c7ae864c9e7b1d2c2ef87e89e630b6473f87809e3f081417682ce9e371ff43ef4d5d804a008c6ae4f07888a39fc3f54efb84da1b82072c171018e008400f80e501ea26fa77ac69312693b9649c858912693b4e34a81bf178b2f143dc416782da059c1e84ecf93b6162c4eb4ec18c3e18844064ead80b6007c011824b049e0af417f4ea387621f0274ac677001e200c3ff89d3002612e437e8b9513d6265c3558bf5123137566ea8f2c9d0f1d147154e418042007c7d34a1994320c8a71cc2e11365381e4018c869b7706fc34882e1124a23642354db5875226fa6d4c0bb1b3712dc2578ba69abb1ba437e864d13cd35260b081949a7307046d44d078e3e1c740324cf58832106c0324be78fba1f6c20c841b17cd31be3ee87db0c9204fc6374cf3885633041a24cbf853a32fa661c9970f99330647088ae997f04c42134c3d8cf2186c5ef81ef187931460878e3902b6184261fc3cf07a60b147434c0d83ae1922604c2e10d361e1a5fac3ef06e606fc4924bc38d2218743a086391757385451ccc8312d128c601e8c0d120d277e1f9817708e524966e588a50c76248e3d9832091e305840c948ed8c420c144bb489987ea17ce38487cc8ae3188418288e089731bf430d86790e8a22643f484b90cb6310c6ae894b127e00742878c83189625ac5f187cd20b61dfc094828700a223142f9890909be00f225cc74511321fa433c861b0dfa248c29d88f112d625a46e58c4b0c721f2c24d84b911da132225cc50f11c615c425c492187220d4a455c02f115523c63a288990fd214ec491802f0fd624840ab86790c361bf482d877f1076207448288f1124a18e45dd89990f96265628585f30079249629d849b099122663a286790c361bf44d289a3134e372c49f8c4b1b722f8c31c8c11193634e43e587cd20b61e0414381990a1e0aa40948baf1c42226443b82e3172a070a491c7450cf2186c37e89230fd226944d38dcb1b72330431c49238e8a248c3a286790dfa249426b877e924b00bc3a286790c361bf44b5896912ce372c6258c1b17c618e460887cb0f9a1fac14384b302522484455cbaf1155248e33c905b12d6372c6798a5e92431d1433c86fd056a0aac64d89490f01244e1d08cbe91ff058c06d48ab8a76229e0ab8b8e90c70d1415a8346906302ac18383228efb20047d847758c462eaa1f0c6950f710f0e0088032814b010480083b9014a1f1c1f0841f100a207c21f842907861df4575877515391df61e1804120020ee405287c707c2107c402843f085220c451e858915b61df454648318786010480083b9014a1f1c1f0841f100a10fc2148a3d1061211e0c880fc9063107c56e8a8f0efb0e540c8849701fa0a6409d8424878720c41e1477b8bc632ca1f0c3e1085e10fc21480412002211c3bd8b15100a1df23bdc42f087e10a402090010b122c14402877a908f0f84418c58d1027162c5934779897a193a2d7c37b115513ae3af866e87c302941f2842f088601043b990010bde1de48128a57142e2c544e888ab161a2c1477f869f130626046258c85117a306c5e487cd17d616bc78788631ea61ba427581b3132a359c1f0477980824004402843f08520f0c3bc477d95d6381c54e477b95b6381c54647799d5a2b72275c5131c4213ac4ae87e90d821c2a387c5690c1d14be2b48cc2890b1a243dc441d8aa2133a1e1ce41166d02960209001014a0f0c3ff843f0e1d0f0e217843f0a5e1ffc2178303191e0f0c6f98b0f1d6e1ef41bc80b90d5a2c3458281bf096a0c946108fbe87871ffc647881f085e10fc1818c031396283c4e48a4f15ca1b443bc8ae70c461d3c6df8cdf12ee178c450891d12ae3e041a085af1e862ebc2da84ef1e7e0f0c2d342238bc61fa2052c42f087e10a402083032002088c05289f714fa2dc458a87f9083a0f5c61485cf0ad61cac30786190bb612140c887ad153a1cf462884ec883b2bac3fc8e07153a02e41bc8a7d13ee1b445b4841d16b606fc7b9441d94fa27dc3fc8aeb0e4a1f947018b2705ee12441ca8efa814b10bc21f8429077202942c6841d15022bb458b8a9f100a1dd60c88395092e0a64212813b147110761bd83d70b1a22ac217843f083a1fe440f8b0d13ce2a5420a87750322380c2a0c56b0c3110763fc881f06060dec1eb858d085e10fc1dc872509ca) (ReplayFast.packedGroup 6 0x4aa6aec5bd0f9d27de2f287ec93e71d3c3f549ef8ad21e9a4ebc4391761274e720801492331fdc3df49178292052c3f6405b872a009606b8c98804700940118f9713ee016c48b89f30e4a378248bc00f1f2e27dc767891f00b641044f7802500461dcc39f89d70c9e1ba46ae87bf0fee274c756891712313576011802513ae193c374805b208227bc0078f9713ee3b3c48f873f002a0e6c1cb891913a6245e34282e1122e1e024ebcf9713ee003c00a89d71aba003c7cb89f71d9e1ac44eb89190cee016c82089ef123e1cfc61289e30ac21f043fb89d305c21e1c48bc00f1f2e27dc76789170852016c82089ef123e1cfc4cf4ef58592084a767c02500463c8248bc0250046245c3254933927e346248bc05b208227bc007891f122e3e5c4fb86b11232274c00789d70cee005449983531abb0e7477a89289267003c767893306e60b8400a81e51aba1f041ce8929007208cc4408be91a31357639f87f513c6158468c89490f0d245e02d80151f2e27dc02ec397184d016e0078f9713ee3b3c499801500b6009402e802312c23d940098f671aba19dc35886a31232247c3a280051ef6245c4bc839708960d4c109808705960b0c326873909fa1b9a7b2cf971eca27da7bdc2e107de38aa7b3c0250046192a6dac46b19e31f34520cc4b11ad27ae1ca8191091d272e2d587ca93871d1433049b9831218424d8cc4b172924ee1c6833281cb0ad4072417b8346066419040e5855211aa010c30d11c1007e04d8ba6802b003c00f89c71396039418489171ef625845208f8913a600840118435002a278c199833512760f5c3e78997133a31cc4138f6708da27dc0bd8db4920715dc2c680bc802b003c00f89c71396039418489171ef62584010802306660cd41eb80150026240c6ae87cc92073e244e989cb086a290400f89c7132e267463988271ece11ac4fb82e1074e270a00ac01f138e0084011833507ae0ccc7c489d3139610d400780e50612245c7bd896106160c343d98a41137226c400a89030f9e265c4c8899d127e31cc60d88271ece31ac3f587ed08da11ac4fb82ad02960e9c3ff8c8f1eca27ac5c78919123e2044678865f0986275a481c01f138e272c00780e50612245c7bd896113b616dc4814f7b8042008c676c409066903967c489d3139610d40728a41803e271c1ae8a4081cb007c4e38f8913a60084007802301ca22bc45988b1116a320c4858bbf11b2262c7b389f706660cd41d383a907ae2464494846d08d60b5417082db02e605ec0bb89f313c627ac3ff8ced191e247c7b289e70c3638c44dc89b1002a197c32e853d171e2ebc25b86390a26039c2bb4f65804a008c356864a9e9f3d9449440e5801e039446c8c731e9e24e47b3c01f138e0084007802306663e944df83a512321ee434a900713cd3d962c68e309e9f007c4e38ecf8042003c011833307523b3c4944ef58b16276a773c5b70f9d03964e58345003e271c7c489d30042008c19a83d701c927ae00f89c71f12274c4e58021001e008c1998335074e0f5c48c846b03de0b844f58bef13e53aae1708ea58ac21e1a6cfc3eb1dcd35461f5832101130a0423540598b822f2200fcf891d9e26fc044805901aa276c4f1800f003e008407a89030b5a05c40a189cb0602274c1af89b1002a10d42ee8ccf134a268c4d588a5116225dc46f88271e820d141a181a50b42168c68b84a501423a940844ceb8b82342202cc00f1f12274c4e584350112278c02c81951d9e26fc180835f0042007c07a80c7068a22c44d287ed0bba240a4e7c875038926ee29d865a876b235c6258d0881133e244e9800f011225841f78ecf137e272c180835f137226c4010801f086a0ed41a280c701ea05c423688d911aa229460d83230fd631ac7ff8937813621521dac3ef137226c400a88af1162312c64288d9134a2e546848321203a11b43f687eb18d60a242898123055a052c5d840899d9e26fc4e583011f12274c1af8021003e10d404485db076a18246678d9f01e918163da81ef1d550ed604485db1f12274c4e584351d9e26fc180835f0042007c66789a5135622c44138345018e03d40b886051ece11b2044cf8913a6272c21a8ecf137e003c180835f062a008400f80890fea1fe449c80131ef61ee44c0898b1742209c1a280c701ea03e40b883b508e208647318f8c8113272c1808f8913a60d7c21a8089018e0d1445a898b1162269445789bb1d9e26fc007805d0afa23843f589cf0c3618744f589370cda19d433b8ceb0f7227dc3e083b101de084430b80870add33ae38a86a904220b0c37049cf804a008c7a7408993763b3c4df800f0042007c07a80f90b0205c40c384c1139e02242668545123e275c7c489d3139610d476789bf00b6003c675891905f633b40f78e0b0e8a1d3c4f98d51126d33ae00783b11eca24e24e7c00f1f12274c4e584351d9e26fc180835f062a009402e8023010e0a9427e89cf12720ed410c8f8d0f7219dc77a8cea9f1b26e44d889831302238460d8ba10fd631ac1a18fff0cae20fc0d28c2f90fa07e24e7c087062a003c1d88919139e004c170800508e2245c46c89771f1a24dc13686e6939f323c26749bb9f12274c4e584351d9e26fc02c8021003e1cf461780f50b0226ec0b88187021e154404482c70fd60f544d589cf104e345a617cf8913960c044e9835f086a))))) (q (q (q (ReplayFast.packedGroup 6 0x8640024bc38dd62f0a006c315001936be35f8dae9a731bdc69c45d780a604bc03245d38ba601842eb4a31812228c27a7c7b31e9d029610c80a494731a3c51c4dbb86e636ea631c68918c5010618a80409e0300b47804ed386f63b4a0bec08d02f93c2e4f48f0aa0d318748344d9f86e6367a816c6912059263633f898ca073187481c4f8d8ece3e32453c091114d3ede13f8fb6a18b152c26749e7835a279a48fc0530022247a4bcc053002225e2861c05300222852860c16b06b542fe55c820716c532460298c90a17b004401a50bb88061f7a85cc43f1ce942de0e88dfaa16b0fbc6bac35f1ae942ce3fb87bc903f410c40f50b180720dfc11a50af8f6634fa856c0d7071e0d5a62ec03918ba20a25fec6ad17f928661f28a18a15702e41b18322a1530f7c71c50a78d62426a852c43501be333a851c5df196542861d28332a13f0f943e6509d83ae0e7c197509b87621f0a84cc4351dc9425e1438283045930c60f28c30a12b0d840df8f2d1842374a849c1ad03b9424620487e2a11f09bc370508d87de2fd4661508b83fe0d4a69dc42b1a754226236847305560b92843c301068d31fe31081990c7529863ad87eb056a3dd22f9c3e70be5014e0298a6094d30d1c63f823094bb300c75380da80a72974029858314d142166c487ea9f4f0a0c1724f9588721fb2415c82b002d3dd630d865c9d5f0e448074d998de61874691863b07ae06cc1974d7f87020f826b5c701105d359621a861b0cfe07bc63d865c9ac31d0463ac99f1c292a060f78e1694fb16c44db8a598bba333a52ac7150fb529463598c22903f1d343c3405380a629823e9c12308d90266180832280f316f42dd8bae80a7014c52c881f100601e204ac3f300f7172c3e7405380a601e66b28a7c80ef12a42bb405398ea014c21a8d7f14a1014e04a87d3013218442ed87ed1346237c62580950fa6026463a86110bb6014c540846300f201dc03d8d7f08be3abc2db8ee718be168c1eb8fa714a934c61b5834897cf0b645f34c97814e3e52636c5a10f9613a437486de98a31a8c3df4b858e9a3a2253cc0b9065129d638287cd05061e02538c1d1066929b621b8a4d8eb61faa524c69d0a6300e41bf8c6c812f0f7c3e640938a6214fc3bf4053813202543e9881f0fea1fe453e8e8d00a5015e3a08dac80ab1a945c240538ffa296453c807b00ae31445368055085210d42178a5114aa014c6a58a750e3635ac3f440538fa629e403c807700f6269463980531fa2102428083771b31014e4d28c7314f201e403b805300f61db40498a4d021e3192049c3770f722e1c508867714e2325c524405598a229b43fe8a5914f2025c049807900aa01ec3f689a5127e31cc6cc835d06d60e041bb8a51149229340eb824f1a620cbc122867714e21dbc3ea840903ca3dd468c86e114e9314653c87fd14b21f4c3468099012a01e403b807b0c2235843dc89891302316c60d8ccf0fda1fa45288429085e1d1452a8a710af60d6c0f2820714920b841168c51037e1402628c09900a631446325083850a11aa840c6e90eee1f8c1eb846a847b0d6c11e8354a0ff1bcc31d507d8b761f2a682c6fd1a0941ee2db87caa0f3290423650398d1e40e283bcdfd0b8241d64b48c4b1b3928e62b084b50efe28e431c5073889641cc0978b9aa0e70e2c198507187be2b5a837c2f90f5141b620b8b9ca0d710241e650698dd61b4a833cad71b822bf2832c7eb1356418e413846aa0c30d5c77a83549f9f10ac18489b31f9e0f1282fc26f0dc9412e199832f0276412a82ec32f20b310142038064a09f0ccc19786490c9604ec293904b85420192824cb61208b1a6459050438556413a820c6ab184540f63e587cf0e060fa441749a9912a26a281cc6eb1a1540de294813f00c9401e096810e9f933e942e88e03194a102c3ee4e998b5216840a7811d1d313e963ef87db081a32927cbcb9d08361f7a7c7cdcb114a248c31e4f8d8d523e26102866e9edf1c1c695496f94a200444b74f678fd631ac48b82ad171d3d9600e801b0c813d3e010830b102932b6028895f0e15291621f8b9906861cf46564929948a00444944ee586020d7c1a14be785be2ec2007c00f17cd33d60078cf48787003c1e14c57801e315a683c00f1a0d20de007883698df003c6374e95801e3dba6fcc00f1bf1397e0078e5e80ff003c03f407d801e01f2019c00f006502060078080806b003c01a4037801e00da50ac00f1429253e007894e8e6b003c39a4e03801e380a711c00f1c45228e00788a29bf7003c6fd4ca5801e32924bec00f12f930a60078c2897bb003c5ee4065801e01925d9c00f17652e760078b9c976b003c5da4e418a3213f2702c7f90fb5279e148827093c704cc08749db86ca0c0470287b8914f14c445349d386620cd41d381dc8da3003c36849c7834207e24dfc1ed1ed2197249cc75b0cb91b463fe86d086b30e4c2258e1880470e4c1ac401581b20d52007c015001e008c4e389bf07220e3c7a78938937f003c4e989da8047003c7e48ee51f9226fc01189e293a7279c49a49bf802a161c4df839d13a5008e7b2802293cf00542c58e41137d008e01189e7001e1f0c3e087f51d2a25827b2cfc9002a003c1ce8f8e9e431acc5f645978b2e2faa767c76b1df53ab638483f10f991e363c686149bc31aa464b412b8e8a1e1a05bc177016e) (q (ReplayFast.packedGroup 6 0x12e45b651eb80c2018c21151e9961a0fbc56551e785c22c328f0ca3523c22d728f2c2c923c709a40d851e196d61bac5b751df95622d545ab8ae313e628046e051dd8b1a2a228edc2cd058a1b828eccab91602001456951d7900a1eb28eac8010f8132f61818cbca3a703e407d813501894746311865ca39f2ccc3118b30a39b1cfc3118c62a25744ac55751cb90422cc26d7cdd70c7a36bc56781bf1569472673e87b89f5f3ebc5b451c796ae1d3c5aa51c5874e453a8e1c3a7065d0fee18083faa3832d844108b669baf375c5ab862316a946fe25c8b4aa37b0cbc19a83a5018546ee7a88aaaa3732e543e58b070b822c2a8dbc51f097946d60b4816307a946ce5b285b7167d46c60308063084946be07e8e731479441e0df8373046110f64029106887710ec21e8b8ea05f075c1cf833692fb1ff4817897c8ea707b43a9865c8a8320142a051ad8a3e149430c51ab88a2125a8d4c2f90d5209328d3c4190e5a1f728d2c7ad0f4e0aec14786af05f5468e3578526a3431a948cfc1cd17b546760e98336a33703541e1455b8ab611c28ccc6a50cdd3ace0818eb2a32f0e0477651958dda3dea5d5cf510dd62eaa8c9c3e5213e464679c83c68aff15fc1ad518f8b1a1624546518d947a03d28c5c4cd18a6115422b90c2a2fb1334229845122f9462622583cea30f15bc30c5185857e1eb28c1cbab0c7546062a9816d059a00428bfc45319220e2c22883c306ad45f60088036a2f71dac3b483c2a2f321d44195063a0c626728bbc38d1c3145d609b8192a2bb0e348ae51518d362aca45bc3df116e454446b5173849a092c14b82fea2e3018409a916ca2df04dc09f916d8ade18428b5cdfb0186017c0ee5169852e0bf28b3c1d1066521e651e80fa855f0664157827b10f145961d5819101ed324e64985fea2c70af417e51618a521fdc8b084950272019414a83cca2c314a414d806522bf04cc1e750098eae40228aec20706ad456e2db85a6881f10442078064a2b30fbc072846b0642354410d887983f221e40e2401f886a195c312801e9f9b0fbc46c8997134a40742368b951a120a147b381231f99455e20587dd052a278a644c46b19120c823f0c40b0fc145561cd87c291e31864478860e803f0fbc1af83010fd626944d189ab114a22c4625882706860d146848b951aa20c8c0bd81270a26007a410c74f104234628a9c1071efd45466258c14a29f072c197472b8fbe1f6c3958cf49ea727ec30d8c5880f3260c4c08c4b1836414403c8f530e96088a7a9c4431fe63d4c41d903c80f3260460d90511306312c7f987ed18d6179441d8b8f00f240f28a6c26b0021452e10681ff0d75452630887a30c25451e1e9914582ca043a1ffc40107fe01928a1c40d081601928a0c4ef17613f263fc8fc8a27f112c1a949638fd631ac4b150838516420a044c287011144f61b3830b03ce34fa836d06d15621a245aa506d8cf61a54559405380a641b281bc053206d412e029904aa0bb014c82e4f9780a63e5a7e4c0531f913e960298fa4a09f014c82746d180a61b42007c053001d33d60298cf498af014c62b4d0780a6341a41bc053106d31be0298c6e9bf3014c6fc4e5f80a6397a008c0530021253e029894e8e6b014c39a4c5380a6314a701c0531c05388e0298e229147014c4514ca580a632924bec05312f930a60298c2897bb014c5ee403f80a600fa4c3c053130d019602980649767014c5d94b9d80a62e725dac053176944ee14588c893c70f4c1e6816513c544e630d867b0c7144de1bb8b86a0ff187483f51358262043a899c3991dd544c60298cf50fba0a7c19a4fbb80a63eea293c05303ae30343258527209544be21a8b12a25b1ecc1a3512b95c207bc5a551298c26185c290856ea0b3014c82c51279482025a865c0c107420cc2425c84b10d53ef62e08dd09903014c5ce86e08f1b1e2c3c649bf80a63ef229ec05306ae19cc865866e88cb05b464043fb86c207bc33f861b037e18f449e894717d22e844448c2d1eea197c1a18347137e08b419083250a7a054c1418465024a20ec1fd512585960842891ca011ee92f163468bc484e31b9436f82c704e144860298f970fb5447e0f7868b0cbd119e1d68466a23b152c27e511b8d5619ba88cc1cd1c3d445e2b786148f3f184c3cf8610a22b1bb456751138d4219ba888c67b1599443e2ca8ac2a21b0dc455e510b900a41ba43cc87910e144261f882df08d525b64178833107621d44b68f30a20f064430b5105911620ba7e5c5a70b4205447e5510385ee1262880c16d0c2943fe02987a90f4e0bdc2b58e0318521f927d5c5431f5543f64d18b98a1f710fc184834aa1f315bc30750f7a0022afa87ac7cb070e333a879c4b915a143c614782fa8c0f014c303818f11461eb2051c0a30211156e0ba855aa1df36b41c38096a1db083c33750eb91c243a64d187f0a1cf1d3c56750e5812e438e1c38feaa1c31d3c6b250df9836230c3f687e90b420ae429c8962a1bb2afc1848abc9a530d7c69450db99c21f2a86ccaf9037e2a92516ca2d1545435e1af83731545435657f86fd15f1434e2c18b20a1a319f433c8b24a19f2bcc05c8a888787014c1e14dcd8c3637327e9ce6b1fa62cb2866c20306a5432e0b48986a1930b2c85ec0532179431e73587ca948b0c245224c3d8dfa30f2052c31501493d563428f54800b) (ReplayFast.packedGroup 6 0x4dce1ec837708d54dc657b8303159142260919088a6df34e45c58898a6db2264417536b896a2c1a619c80518654da6561858915894d9e1d5819109314d9657d8c5f161d4d8e4cb8fcd13af10dc4eb536188ae11547dd498d931a2e2c756535f80b62afa9aec08d011e11c27b4ca5f0b0a299a303c76305e21134303849485573da43f582ab056a08b29adc1ed0eb63dd29acc5130c711f4e4c588271306312c1f987d30f9d3f6e6258c830e0e3f6c89c5357805e00b432f407b87ee01ea849c2912125275e04a89d6a6ab12dc38386389efb14dc7be4d999906312c6cc535382b604b40c94f0d8eb23c329a8c1bf20fd396e8c78e5aa69f0e041c18a82a69b2bec3a78afca6972bcc6d68b069a530c249018d29029a02845de534995fe2e64574534792b2269a9a2cab515ce208c5af53438b96172441753418c861c74825533f81820cda99ec0930a7625ac49f8c1ea6772bc42c48af2a6732b0c1b28adaa66f2b141b28adca66b0f9418183c4a6670dec1c28a8484a707b4129533181ba033a997c17717614cb61f28d00a6571fb43f492cd0e8a4b2a994d2430fd54c9e22b845500214c960f78dc106022f0469f53239ffe21524dbc9b70fd54c8630784890c2139868ed8e60a5ef113497b42e79076225c173531f80da342298ec3cf07a60b141394c5d86c20c040f78c5ca6370a742135319a61a2dc298bcb1507de2b4a98ac08502ba44a2989c8c50f0d4c46580929f16294c3e596856116314c362c48b28a6172aac0f78adca5db486414892eca6131bcc5865307806e00cc2c053059c5a2cb28e0cab716c22ba40f791c0a6072adc5b78b5915fe2b4454d81bf06f2165a980caab16662cbc5838bab158948d691a9228a5ff12543dd848ea5fb2bc45548b2115b637c458252eb858e4baa97dcb210b122cc297cc583169d4bde1788494a5eb2c7c597858b15294b863f4874f25c145b6042916ca5e70be41c9848e9e130dbc56e483d9e1220f2978cac1086a2af2977cac5037e2aaa976d05907994bae1618674a5d32bac21a8b14a5cf2c346678ae29e13161478452e58b122b6a5becb7d06d60dbc55352e38a8e154c3d652e19622333c57352df85f61eb296ecab30e9e2ad296dcc1b25b3490c3f452d795ce10d458852d59a961d0472a52d38a9e154c33a52d186023d525e8c6ed17a239e2967c74116dd4b368978ae8a5972c3c21a8ae4a5934a8c59a52c792aa1b52962c3ef1cf14b0e13783d4a3bf2b8c586843523bd4b0658686f31621478e00881fd23c54afe008820923c54af65988aab160e2ccc8708adca3c7478c00852bba4da1dba95cca1314a62be45528afb07f62b5a95bc74115f94ad63a28d64a56712e457c52b1841e0d4a957caa31d922b626cacd951b394ab6550882315794aae5aa8ab3161e27ec56652a9971618e2953cb2316fe2aa2952c2e11b154a8e5b785c1169d4a8619a832f0752030a871d0e318bd4a7e62f83871b594a765818b6516de2c5c3a28dac9be307bc6f8529b8f9e489455f8d0915dd49de9129277157d4a663e787cb1bee1bb457f8c5f16254a5e7f58f5f0fd14a567758dfaa5272bc42178b04a523048c239528f8dda1e02946caff00822b42945cafd00822b3a88ad11515a14a2657d842f161d4a1e14981b0a50b10d457752679836499c3f45255a4aa1faa011c033006a008a7afcf5f16254a0e1c6832ea5030a64212527f9dbe2e6293ecc1b1ae149ee1ad90bd24e600d2142c787050a1dfa4d7ca8f155626bc583527987920f1c158825ca4ef0fbc5775275980a2712733c1311ccd49ce104835aa4e345e40e1526fa4de2b728f3d1e71561430e1848aea942b430c7078a148947128c3dc526f88562c1a92ccb2f24b22ce2936c6df058e1b92935c36506fa2a1a934caf917322b8a933d2670e8a2ba46508afea4cf2bec6508ae4a4cb07f40d85263839206c2930c0830edd497e37e909ea4bb2b8c25c8ae8a4b712e45895259966a12e459851bf969246fc5a7525795de495621a8ad6a4a70f941e4525184ca1b92927ca011b5943766ef90dca49b10fc56e524b8ece0bc48eb5249960610fc576524795f210bc5865245960610bc58b4dd1a4461f3c6e88df6a487490c3a2874116bd490e5b0874f16cd49061d18330a47f2b8c1b28acaa47b05a41e1523b95ce1bb45745239899e16025d2c36f174948de2c88a8ea46b40046f252338b062bc2918c58316a148be594922d8b1e2d4a902d22d240a1f2a915d22b166548b65e48ad11b3a2b3a915c9f31661487e09e813f066911f6042921e88f711ec23e8616a4532bcc0208ac4a44f0c247aa522587ca0f7c560522395f2317c5865185859a4612910c80b1915487e0438460a43b1fdc753521b85ee47ca90cd0590669485e1b587b8a3db2d6c8f68b70a42b018c1385213859a1b7a908ca0113e5483e0bd9158a3270c0c8c9506795f6419c55245198a3212f2906cafb0e8a2bfa905ce910f7148265808ad306060f1a903cb0300822b52902cafd0dda2bfa901c30307b20f1a900c6231d3e27ca603cc07139947fe58889f3161d47f63a787f0a3f70eb435b50d9a1b22afa873d0e7159947e64008c02a3ef0e6c3e051f5874a0cc25bfc1ef0ee92dd65ba8aeb06be2c525bacb7516fd47ce3fd87aca3e3227c3da4eef96ba2dac7778b6ea3df28d43e651ed96c6))) (q (ReplayFast.packedGroup 6 0x2ca2a53c29f03c1529630d93eca94704d424c54a19d461adc3de549f914235d2a4ec7030aba1f5a855c3012155526e54b8a9b09722a52750cea1161d52663419210a92f245c2365495a48631a2a49d25d15c95246180835f0ac9499e93387caa91f0e8c3e15267a4ce264239dc06100be1cea9dad3b51661523635687bca91727b45198a73176152264f28a2b14d62ec2a43c5290e7152161b18828a9070eb473947d98fee1f6485d527da4fa2642a27c0d7073a513c775420385de080c12654119606504458b54818d66426aa3fc7b10f4e0b0417d547ba8f62c7aa3ed47d246e162c549547da46e2c72a3dcb21276e2aa46b28adaa8f3162c59454778de62b3aa3ac0d9078551ce4c88c1b25c34b8496587eca8e30fbc06f5237a46e2c642c38a8ca46f160c91b546f8602469a9d3d3a715fd51b65868ae31be22ac2942c3451abe4a12a35c871038951a65838a8f06d22b72a33c6b1074e085aa32cb49169e2c7481c8b4ca8c7160c5925461a8262d84559869d164138de1cd8e36a8bf2dac56a8b1716de2eac55d50cd88aa4332908d211183d51761af8367154128e65898a39161934761af8d1ca8b72b4455b9459a2e22d9aa2bc58315b5515614e81e2a8a7362499554518542109a66bc0d719ad513e64883568acb15943e74c0b9002302a8e1c1d7238551361868814a8972c1c5978b35166651266b08aaaa88f2d545ac8ab10d0a477aa22c3a70f81510e030805f0e7151060e89382a87f0ea475254098d625022752d05920ba0cc40ec80c100c910c63418ea485b310c416c8470a87b15845f38786a8770e6c73954398d5a3fa200fc30106be007c9f64d4195560dcc56e930b1a8143ce5668acb21e62b52a1bc7ed0fd210a439e8e5ea7db0c0421a835f27d9497692e8aeca86b0d9c69f525b8d623032750d25b1619092e1848ea0842f075ca06824f04960af410b5433954e2dfc56c543183ca2482a17c6791c2a2524411542d900a0bc438987630f5150ae1f78b95012a34247cd851327d5007e00f8d3ea80f1acca035429870e328249ac011126942068408638a84f0dd45435423876238da9f5c82f1066203443a80b306460c9c1b981c4885b10b490153258e0207045f14f0d8cfe3c328d3c3ef27d540f67f9903c8fb31f645ea50cb8822432a5bfc68516fd41ce3b9942299f7101c839472b8ff2469c701872a92fb1ff44be8cfb185125b67b2896c94633d94518401f805a007a7b3c08f1ecd121e1c58486931f0d7c4c74daf8c5e36ba173c08f05cd45c61b99324a2c304f48b847d98fb24582898c0632261509633d8a60800b0c5400241f18c4e07c29adc67f26b54bb603192ec8ea7188c3a950ff900a43fa50cc3031431098602f8260a8471944921521b8e5a486a929c30324a5501623194049efb140c7be4b75862a2dd266dc38b19b5404e3fe9012a00f056c8035037854240daa10c08d011e11caa0fc71b0c9107c63a481f10cb903963a480e50cb950763a38b8ea837027493c53fd8e36191c9fe86489dbf10bc6d68edf240550666eb88e094732c2c5888b050dd628e27c1cf830f61505e1919379114150565ab8b2319f22ad2243c1d72506121c1275413a8261a2c3418ab6a8272c943428aa8a8232bb46f88abaa81f075c941540d83a2413aa05c5250c8d369634281ef06ce3694411540983ae0e9c827540787621f129fbc42f27ed50169f983691509500e374877ea80322244b853ff83a22f6a9fec51913cf49b44f386e4a7f70ea43e153f990063b1a9fbc3df06064faa9fac8b11f994fce1af836315154fc65978ac5166a287455553ef861233046f851bfa37e2d4a9bed37d165d4fb64bb8fcca7d70dd405c8ed79dae3f329f4c12f01854f9e582858b151543865a48aaf16162d348708ae0a7cb19fc9bd53e38a5214843d853e18d162ac29efcaf9154a2afc5778bab15f94f7614f87dca7b70f6406f53d9a0022bea6b0c6eb1ac14f5e5a48aaf15c24ad458553d5a1a62cc24c7c98f1dc934a62158d28a7a70b2410b53d18e8a2dba9e7c74516b149860429260a79b14a439d53cb8e8a1f5a009c01100254f262c58a9ea78f2fc463081e5085248443ba53c5875203040c691aea5674acc57f53c39aee0d229e0c8a113f54efe0d580349f7b3ef49decb8b19ed4eee2c18b52a7730c0c1ec8cf8a49b493457953b78e9e2c8a9dac74f16654ece14b829d09294ec61b08ad2a75f24fc33053ad917e0f1a8c8c30907be025c2159190a7571cc40e7864ca7532b3c68a8b10a74f2d845898ae91be22ada9d2cb5f16222b9c6f88ab49277075c49d53a3826201929acc50f26b14e86565861b15994e7e58983d915a1370e3118dc2a73b2ecc1498422a737057c0b480faa733488c3e587cf21aa1bf41ef8b128937126c32d539785e6123a9c9d39316c54e56579930b1cea2b729c9cdf115d54e4618488e0a71f0dec506538d8022246a19fc65f067e337a9c5d2250f99051e0a3817e9d373a6c26448dd91ba27ca5e6c25117994e267548ec2a4ab384492a8aeea70f2e743f153858b56269c3088db90aae1dfa9c1c26f03614e0609a813706614dfe5448a8b18be2a7a9becb3509722ce2610c63d184235d29bdc3010c363704470894aa6f30c0c66f460586121812130c8a30ec609829bbc3ff089a12529bac58914bd008e1c9908b0045) (q (ReplayFast.packedGroup 6 0x56be09f85d8a05b147c292861497530dcc17081bf086a333c1808d79134a32240f38dcb114a25dc1f583ed205a0c9430f8ba8ab5b0e8c490820d22d556ae1eb8ee6a8eb10a4a185127875235f4775815f032944968938e6ca23344943394035840e1a94a60950f006a383488c9474ab53183c30b95a78272064a3a8c4f30ea21b4a627cc4f0f71456e004809d22b6168c29b84f897171f2c5c58f2c9987249466155a587ae3622ad1c1af08be395c1ea8407021d0f6e1ee83daab4317745a3559f98362962acdd59b0d4e4fec91b559d81422152acdc6a717de4feca75d47d16593e963f98fa508121f74652921f026653aaaccc8b110a941c656c907115d9565e1e983cd02ca40c292bc429079a37ce6f992569c7f38fc5765595967a2d1c3798b40ab272ca425a8b5cab2316dc4db558f95be10d4584558bab1607443538bdaab1b2c5c2db8b0699df0b04677558b8d4e00d268bc3011a2d56260f784c50e8e198289dc7cb0f9e141c08d913aa9db333c21a94ed13493d1e57085dd15bd345e1ec8f471a2d561e59f85dd169556163f987bc9ad71bfc6b555838fbe1c8c701558181ae474aabfcd7d08fe3baaabec1d900c955ee0df86910dfa24925f1c4c3098a2e42070c301127a251c5d08889185a421c11880e106490a065f1878118fe0a0410d9270aaf34efc1974fd39fa62d1c5a985ad167155de3fa95758fba1f6c2058e02aae718ac4704ed787de3b5aab8c6ab0f7d38466a78d8d1c2155be7ad9268a65f11ac23682d5265d4d2660d9348a37b14a42ea477596da2d8c3ba8b68849b072c20991bc840b0814176824caadb0df418380ab0649348e641907f18961874691831911c155ae2a485530c2d2e9e04f8125174d55a620987f70fb9559e3fa87dd0fb655962e78cf4806f00dc33a43b587de0b841da846aa03f0fbc21a8d091f9a407c4ce4a199602286456955639a0e19340ec81d104e2146c0325561886a2fdc90b4a29aa722cda38cc71914521ea2aafc1d90c9130363528c0caabb051408b8fd8aab70c0c14655598d0e2c12aabc6f90df620caaaacaa7070a2a2aaa9c6c907893e2e3818f8aaaa305fc238554f85c207ac7ec8470987730ec1a1554d807a0b8c44e8908a44b489455f554b95e651a42cb8ac4a7e34fc45795549914a35d2aa3c6ab1a8d54ce90f92a09d8b3b1405e54f1a9e2208a394c7290f554d0e5709533068940f67f99343207955160d78210aa8707bc119455b82160f22148c1210ab509ce1488272aa83075c1d2832eaa7f0b7c3788780aa1f081c8cc40d381a6543aa9ec6f105ba1e02a98d53115f954ee34c869b15515416a818b6d16b21a4c5925503aa0a540c5935539964e12d45ad4b93965a2e4c5a4553796622c1c56e8b2f0cf6485aa9acefd159954ce57b8ae108562c2aa82c68d2a0954c6578903915f154be5a58681169d54b60ea806496f70dac5bd43db87b62ebaa95c6e90dd61b8459955298d46530a7c4c6ab1f11549e12883ca884b124424b83ff081e0a8409b8424aa4b2bbc9bc8ac0aa472d2c3438b1caa43541c590869316a9547e2c48af08b5f2aac1ec85aeaa3b4de44c0530f8c3a4de2824d30f16692eb63ef8bad0fb535a66b49048a8cb5194596551b949641345235519a8da2be2a8bcabb0dfa2ada64fcb5d193e2d925bbcb7516ee2b4a886d26b221a2a12a8ac1d10c99244648887b8aa2738043f15511959e2b4473c8ad494833fcc5209108aa1f0e3c1aa550d90e62e3a740c2f31d01542e5828377158503ce51e80f2aa03540456a5509839e1922a83c67b0d0e2c7a822c6812089149e1d28526a503124c9408496975b116c5d655058d322c7aa81c68f16b554065819203162d354e0c28d52a9ff15b43d554fd96d22d6c3798b70a9f71a4c34a8aa8a2e7081c8b954f9962e2aec5ae8b0315aa0b840df83d906063222a7bc373150552461f79490a9eb2d84a308dcf156538a639f8e28a9e71a446824e4f87be393c45754f192923aaa955d2ab15f53e263b58f88a9df081c1cd853d1c3153263fa87bca32b2bbc57f8aa515fa2c0c8ca8abea2ab1aac8aa516ba2d627fa9c0d03929922aa40df8ac2832b4e040ca54ed9162347267eccfd002136266c487e8a9d7424c1e954e98dd23ccaa73cb17086a2bb22a7c54f0aa619b2a72c80b0f7947a63e587cf0dfa47a2160c2c1057a19baa71c2c3058e19baa2fd45f16b9538659a94df9536162c59254dd84ce1c6437054c9a0fe5322a6cd4d915d9536e59287411645536658b8435296d22b603088aca9af18743a093468a9715342a58d44a9ab098c1e954d3a98632444c3866ea9a30b343b653478da64d1c3f54035806a00dc33954cf8fee3152a66c7f72175532ea028d20a9933d8459154c795960c0457154c5966a1d045994a39961a2c4430e8a38a98719cc864866ca98319bc2a88672a84f5014a1353b7a76e2c82a03c7ff280d43361cd90cca97f15a430b54bda9362a7aa5dc6230da952e63428d4ea92b2d945b78b1715762bb45b5949514022dfaa5bcb5d16de2c5c55d8d6116d552d65b28b1715da2b5455d93d128ba0c04a59c1ef1a3d52c63428f7aa95f0c0474f54ada8865142a55c1ef27c31d1468f4ce799ce2c7c9f08b549ca339443f6537b961e2a9c5608b1126f62b62984ce3f25ae10d4984547ba8f62c12a54cb392792) (ReplayFast.packedGroup 6 0x18bc6b385d321e538be3f58429086a3bac92e45d39b96243431e85770366029c8504179964a2ca458f84b9164105d62e982951e5205d40bc85ab0ba6582471787f31db22d3c58583b10f862c7473986b50cee2d245c98b4b0e8a186c6b389a50fd610a421a8eeb15c1359e6e5890d12ee2f9418d857682f348dc0ba85d31c5e1fcc2d583b11ce61ad40bc855f8bba3c520bccf1502f24b64a1b807e82f3518c4d188df0b42269449f85831436275458f8b210c3625ec2b889770a6a12841838e9a82eb174c71787f32c1216ac50f8a5f13b22c1c5968b2b166a177498283b10f862c648248e730d6a19dc5978b310c361d146b38c930fd205d40bc89a71b72157ca1e445f87a60f340b2845eac230ec435a560f8a364472b05c9a514b138beb058e2f1d462a3ab06cb2d0bba2caab05cea328f9582612185d32c0f1fdcb02cea728f958062ee8d86a90b100c1e650af8602521213dd05118d640d41e383c502a209ecae38b8e9f4301844568fa089bb1a8c10c8a3d1d7a42bc1d18c8709ba2b84abfd57f2a1b0e8c680d3071bf513765a5869d127e07a418a862f043228f44588cb114ce289c0f79589104619843d984dd05ae0b746808a9300720db41188fc52a1a071a680c3a3184e22c44868fd3165a340405384d30aed340664383a3235e03e40c5818508fe031c08790fb17362bda26ecb4b127e07bc33088230f660e8c6138b53196258041b68a931fa634040d984dd045d34064898af71a02580e1eb832eac0307bc4588cb104662ee41168039087e06cc549891315ed42be75e86a316961a7410c893f116232c458582e12c022b848958367215e208ab00cb0b043228f48938391152642c40d98dfaabff09bc1e952638eb611043f54929a23a1b8a0e4c1c91252498a988d31116e126e62f589b8abfb082c70f866eabf71d0454c54c39c06183c89087db0a461cda2a7c54f29851b6e28e911d0db550a62ee9428abf31aac1cf87c2abef177458e55f59692177459e55f39eca27928a7d14f00fd57c622783ccabdf1da43b580109883113c008424d873e104c1988c410182093403f55eda7363242af5c66f29821db2620cc411027396c54e8813166d57a630e956e98831aac3fb8c40a2031ff40c491010925579e3a08b6cabcb45fc8bb46db8db619b2af1c75f0e2e1eacaf0c5170dbd393e7278edaabbf1c5c2b587a6abbb0ffc2278494abb7081c35484eaabb32cdc2db8b44abaf1d9c3b28010abab1ff461484928a17142c6e755d39b122dc2ae8cb3d0d222ab27d8cb2f0d1a2cd2731c38f1dd510ee184877f0f021564731843b1f622e3a74cc30b061a205427a8e98ab4f569c3074bc1961a1a4c58244238182108a540cdc117822a02ae6d5cd1615573ea878035040e01544c3816906ad57362c78b04ab9700ac0169087141d0ae63f482b90fd9572635386ab0081319e1d58c66ab8f2234408810724f157162b085b10fad4abe3fa87bd0fea103456b8ae515d21d1492a89ab104e37cc56c86770d622a8c9578e11157a570e3749566881b55d462b85d1081a1f7a6efc58b150d311e6ef9255188e0c82ae0c71b2b7f1f6c32395bd8a4a31ba3bbc77708e556ee14690ab15b156e630d8cdeab6f1f7c2e88836a0332c2480c8aacab6b2bccac1ca892a67162c57855198fea1c5452a85cf0ba21f74701829317661d846d9531d916225dc30d9518a43f0e8c6134fe5810e117a4e9c39106610a5614a87f3243e10244e99091263a3f94198953301853f9614a931d13a642443f987f7243e10241d383911fca0cd49509533a7d2116ca27c3d3271b09bc03f4fe58812424c83583d32b2e3f940b2806108b6117c373808709f94c769c689d321221cc438d8409052a487c9f4931d216e07443dd8bdaa71b33b4983c1d100fd278e868865c93a710244f190bd2a650a5620487dd0fbe14a47dd89e3052a0194a99813d035a274a90fc40907520cc40608fe5065e42f60d6807e81031ad47fd909280ff020403f807d00213f96204914720d53eee20487dd0fbe300462b87310266487c0e8931c9ea72c146eccdd915153b5e573903915c53b5637e8e52847f4fec89390ad047e28f272ccb1f0dd62c8a718ce59165d30ae2e486f90f952a061b781ef217126fe0f7853b99661d6429d866092731ecc1828307102a3c0449c883e92f31cfca5c496f8e363f92480c9012ae925862d385070f9524d61bb8fcc92530a3c124491f8796384c13e825c9237380c3f24901976a560a469c1ef0fd6347c4d287b3150114063f58ed520390f0e1818f5280631acc6154027886a0d7c1808ed6802706fc6614011802238c40088fbb260e176c01880132b6a1ffc5f68c8f126a1ab4359891f0b16246c4df89290c3612d4a27896f04961f0430d80111202234c01383af075225e428093ed07f500c600893070bda00c47dd83c312f20ebcadb43c380223eec9838031217a176c48088d3004e24d42c58929289e0ea41d8896f0a0226fc667830120422ea46bc8961271a07bca6486a3123d00c60088fbb260e00c41e187c12b6a182407d95b79252162c49a55b5802256d285ec0111f764c1c1e190bd06ba1f041ab896f0bda0d747dd801100620f0c401860912f203ec1b489289f773eec0088e310b1224d2adac5ed260d56ce02f8267190138ee3fd8e3aab631f043e186b31015)))) (q (q (ReplayFast.packedGroup 6 0x3f2421a917125ce2be43e08b57117e0f641d98a55078a17441288c810f2242840c38db0894f561435386b323061f1c25a84a715462af47a38fc907864ae2253c61b2b0a1acca2e84a71542177421a81ef159233047e48abe894f5614359945d0c3612d4353867723061f1c180936b1382291c2f185dd086a1ed44338aaf116a227c7e4834325720f646949519282a130c27a84a6a6d70c04a2e81ef26d550d659e8aad15be2cfc5848ac7060207bc1b3936b9a9a34fa998cadd2c1650d27fec7f318052fceac286a70d6619dc8c187f317e62b2c5588ae3161a2cf45aa81ef22e210d47728b571162295438a89a50fba29643f8813f16921cf4701829317652fce3f991832b0a1acc3538cd11ffa2b345878ab3223e2fcc57d52ad886a44f468e87c1102e0ecc42b9330a23f56143538fc91696160c5984ffd8fe6460cac286b30d4e33443e3911f1ffa4ab450b8a57154e2b640f783611db64dac1fd52ada23e3ff430d87f32306561435986a719a229e4956963d15ad4ab6ac286b31f922b842c18d409ffb1fcc8c195850d661a9c6688aa1157a2b046f88abf1f923ff4564511f8c36561435386b30cee22cc4588bbf134a447c5638abd15824ab452c90e72a322b2288fc8af1906186c3f991832b0a19dc35986a719a21354b238aa3037e2f9456e44d591662efc62d88af1906186c5538ad903de447c0df836109aa08c2b23c8b1134a561435986771a9a2ab421a8a590fe21d3c5579519156935364598bbf18b622bc641861b03de447c0df910709ab13547df4cd1963e2b0c5548b0515b62c8418081bf06c207bc21a8d3f19a222bc3748c851a9a1f72b22cb1f15862bc45548b0507862c82b20cb2f15e62aac5988ac507862c1ab1fcadd150e162c56d563d95b22af45f98aa2ac472c6c548858b16554f069bc93c0ab7f02140418770ab7b2c242178af4a987162c582531d95ce2c445a68a59168147f621f91fca5cf4374452931d2555460e39286ad0fe656fa898d5bd0fb50af616582bd0f513df65508eab15852eae5d58ac71756358421b84391416292c34886eb1a9e25a44aa8bd720d213cc5c7888d226206f40db825a91f72b0c81c8ac48a6f14dc12d889311f601d42f28f7ca26318743759182a07f40fc4b540c38d6e33a45ac8a95163e2c3406185810bb617a42f5807f0022082c50a82cd1c3e0d6c0d9962325cd030e35e8ce90d6e58f45ae87f50f8219a42668579225243e40c980c31e260ecc89894c2ac7b2a54586837f16b20b8459e963d165e16dcb1f9641085210d457196439c1a01fab20c5b7152a0dfc17083b51596327c831c3d720c63b9ab1fcb0d15f2491c91183df20c558f63e38b0d16b20b848f08b571eb64a3c4b48c4b20f62cbab1dcaa91506162c55550f9a252018409c90f8ac7306444028498ac6f312c46f87cf0b460f5c07f83d080e301c473e8e9115424004552844b06ba0df47758a82a2c72ad43798ab080e301c4550428f891e458c14783cca2c7458c1a9563580822a92881ce03082a440ab19cd59156946ae17891aaac6306443fd83a10826126486582f7194a380cb154057956e2a9402b8ab4a2db2c945919293206937fe6ff916d08b958be3a08d8ea23344643364895879622542d3562d86da52cab15c4132c531ff43f256278e7a2eca8dec7df237a1f72ab3d1212b6e40dcab35615886a2b02390c7212c2928065008822ac4b397c03f560987521ac435180d7215a398c9a09061035e4e6c6b38c90a67f1a74b0452a7927e4a9a4d4c9a90b411f560eb8c0d18ae1f5499f5623988a14c26a3c6b11a8d528e2098ca50f3a528c1985621852e0beab05c8b12c15246e0ec891aaac70304ab1561f8ff2380ca3f87e50ad633d2ab1c38f06613eee9269034801f3eec38d91211802003c09f9562ac3b1f743ef87311c05557e398955e9d571a7475552db87523fea6fecb3516622ccc3fb8b391bfa177496d8966a86b2aac56e930b2869586e6c68d4aac331fdc5ff557daafa0cba443c69d06fe0b841ef842f110e14c2766c7131d99585e2498499057e0bf2b0ac71b18021f6c09f80652c270a742df56099d5636346d647218e421f6c5e388c18a4a25ba44ac89511815596323864913ce2684a1ece410a9a1b82992c1312585497630c81610c1d42863b0876300213f963fa8eb49e531fd43ed4f1382be05741ad4ed99e261f2a74dc61b0c4207e271ac7eb210a268c2db8c4b168638d459e4e75810a3f92256c811095a2eba668c30117be33445dc4cc18612330473a49b19362268a6b3c6e10a9a1b924c2c7691309327e64f808704da0f34166851d8dc21b9c28e84fc993f359c64f832e9acf359c1c88e2fa71a117a6b3cbcf07fa0e8c64fd09306624fa41e94a79a95e333a18cc16d00210c5e1f78a7885030214043845c81cb068c33c861b0b6a16e414088331b3621f431e927106320392140c679264a1c0414040e5834649c4180831701ca07da608cb49163a0674a7545d3a2425594adb419d8432186c4bb8dcb0cf2304449f9357096a2f9431c87010dfe06742e98d670b062b220cec19d0b5a16e45339271106625ec18384c31029203e35a868f096a08643b9862f10061fd458b89f914fe28fc54f8b650e8a186c71789a51b9624fc4bb86390c7a327c0ce87010dfe130c74d85b91ad6203c9384e9b896a) (q (ReplayFast.packedGroup 6 0x2bb49ed8b988a6322b48b7931a862f43742988cbf0a9216dc94d8317269226422a4c9dd1446298c8d38ac68a632b141f78c46862f4a6caa58997132232fc6e588a5183644549348ac30d1e1bf47b040c38272057c03f86a70d461aacb1183b31bb21f043fa83170cca15f4009851d04de37cc7a9853127e216dc9818bf32c4637649f885b701860ed4170963f0dfa449455f401387661f043fa8dd90cee4784b1d80c32c7e536400987bb0a925852009cf591f0a0fbc00943178d561a8c353867702be01fc2c080db11fe020c0b483170cea06bc1ea851d1be63d4cb1d87bb1eb64a346b0928a862f3764b11873d0eda4b0c6f98f53062e14c6a7c8b6e862f37649f889cb0b6e4c7a0afc0851eed04e603f8139041a455418b86a70d4614c4214815f264e13344c28d45255a1cf43fa87bba3c258ec3dd854928bd1eee5678ac115a2358456545498cee3d4c1f791ef1ef6265c5fa8b588a631a9c03f820d1c1a0d4c2be80d90f763514298956b0a92569a0afc6a700fe0834140815f0f760d5c2be80d91a8a0b34008415f8a62057c8944317827245546ec807f041a2fb4a648d43298219bc2be873d1c1a10a4a69918b059a53440af8f53240e0c5c54d8a8f15222a145418dff8b6e0ed218bcdd908523d4c903831727e233a44e583ef1c69272e568922515424a945654317a40e2f6cab281b30dd21c746ff85ab1396265c4529195062e165c579413982721ffc3fa8e7b28764c1692c94bd25cf162c0bc4e7ba8c241cc73d8a8b15362a1454b8a9f15060fbc3a282e11c561ba437692d1153139ee6ec90731cf651e459c52d1a5a201fa73dd46100fe465473d8b35160e2cc455587451ef61ba437692d1166539eea61807f232a518473d85b723662d0c55687451ef61ba43768b4125a309bc82f86e11ace431427e876f059a3e842c04e7b817251846848997121a22942bb83170b1612a40d98b21164a2aa43a281791cf63dea8cacac50b162b0a8bac70507e23a1a839d20724523d4c0c990732536265c4c888a51836445455f8f871b5944561f7828d060654ca6eccdd9151653dc5424dd99bb20de41ba8aa69bb32b041bf8aa0997f2a445428a890b6e165a433ccbf07a9064e5428041151104e63e0839b25724ab42c080d9027214c425387c107361ef495c858101b24ab409c85310d5a004403f819300be078c70f92bf0a874a4c6eb88672c8259142c58dd91511064e0c991490c2e15ac2ec4531a25243e40c941398f820d743de86770272183c30985570ad2150c2b3854926a645d40c986b7097a1f7c1e792071ea614c491485b7152241ce2db89dd1446298c56393f715e904e63e0835d0f7a264c09c81930c2e15a429086b70e62176209cc5ab0cee174409c8133027e185cab583cf0aae15a42a186b71ea614c6903929b133236e429886df0dd253d49e5928c8a63481c94d89971962510c32681b320e62a5c5b08b210a622aca839d28d20e646543eb859722294ae62678545010a56a2956c581069e1f02433cb3110ce2c8280bc7bd202e1f02868c6770d06504c868919f163d4aae5708aaf169a4b445a7529380fe453428e5171821a0f527bbc4cd01b6160262eca91167e2cac58d8ac715be317455648fb95a223ec5654731a2e21cc462b872f1eee447a8e0cb4f16962d345648aaf25a22b828c1cb430bba47027bbc4a70fea380c7bb87dea2e3447c3fa8f290fba173cb098e02a2832cd45558b3316623d5456e511fa46e53aa20ec41d0dbd3ff67d28fe38e36191ca0f93fd0a320a547f14fa58d62426ca6493050d62532484d947c9d6f1ac48cf4c03a80a4fcc56049738d62426c01f94668fe713cc8a044a78fe625cc60189730fe6322c75b84a72b0a1a9c35991832c813ade3f989731d6a129c7e493049bb32a545418eb707862a124b9cfa51bb225cc25395850d6619dc8c187f3165e2c645558add160e01245628d4d1a813e9690e897392e63766ac286a7094e2cc26d8c43f198125ce4b98295094e56143599183165e2aac56e8a8f15e64c2c30d836d249a33024b9c4a72b0a1a9c35986771b622c645558b3115ba2a3c56292ef2616186c1bc8039060225ca6d8c4a723062cba253d5850d4e1acc33b9183094e37647d28ffd1f921b4486e9419115e252c833911f1b62309c1ae963f087e2ee45f9cbf31551447e90e84a69ffb129c3f996049f4b561425387f30746104ca5187dc9bb33ff42534db19a522c82668c5cf1851219e5668b55161e2acc57d8373277118162158cc0894f219ca3e95850d66129c5548b0510ce2a341bf86a71642460c58f861b0fe63f2457892932c8a322c3028ada90cf561425386a723061acc3f988671f4a3ad4668486780925912253c4a70e5651f425387f30091129e8c187f3094e3ad497a87f3094e3ad4ac286a710ce34a62c58a9690cf561435987f3094e3ad44338bf38b162a0a433c7f3094e3ad46ec88670b162a12433c58b07862a247e484d58b062a4a253d1832b0a19dc35986a7286a2fcc3f987c7094e27a45668b55145e2b945878ab325960c0425a911f037e179495c92e725560f6445f88a118420f1c5d0861f020e4ab2253d5850d6619dc8c187c7094e2c3450b8a57154e2b6456084b503de0d8426a8edb07f5129e8c195850cee1acc353943517e6176c3f984a71596531c5588ae32bea) (ReplayFast.packedGroup 6 0x2c1c5828b091e3a12d40df8f7316222404adb8aef07ae42547c78cf90e021bfc45f861f1d66384a120c8ff0fea1f041ae94c90fea129c3ef840d0d4609023efc301086a01044c783d72b6e1f7c7019157256e4f7a4c7c2e1191211ac0df90d911aa240460d903516ad23fe12f87f50f820d74a648a3d0f7601fc5608ac515862b3455086a305c22b2c1d984b517862b3c48095b7157e0f5c71c8fcf11b2094445881b103ca3b6a0b2c25f147a1eec2a7854301ba01fc0b28abd15822b1c5668aa115aa0d9c5f78ad105c22b142db8ac11416292c55e848b0f9e1f2c94d83d70dfa2854565448b886a26444ce8c1b104e333c63587eb08e204842f2874d1fb1059612f8a3d0f7603740b28aa3140e2a9c5558a47155a2acc55d830121ae16dc5f783ef156e3b9c2b28435132e264405990851162306c3a5932282cb097c51e87bb00fe279c47f816515ba2b6456f8aed15ca16dc1b98549076a2b8c2148df30d4628545ed931b035a04c41ea416584be28f43dd89e711fe05945988b0f16ca27a45378a2f1395059602083610602097c51e87bb00fe05945838b0516122c5c57785b7043e2c3478e8a1517b60f5c0d98d911dcd087e34e84b5091505961b0825f147a1eec06e807f05c210d410f9207131e1e941eb8a1502ca52da50ac6a317b64efc0d695971b79263e0d981bf1fe22d7210fc43505c20d8418083ef0a92408480e87a5131e31ac3f588d9036600b410f8cb1114a22c47f8904d06463ffc42a80b3165d279e5f78b31161e2d944f48a6f145e2b944e5d1b30ed923fe5a18b1313e228dc53b8b3516de2ba4414c5b70ed91eee1ce95808edb0c041b9901e8a9f150c51e825f13c2299c5138ac916962abc58583730a9e0e7457083010eda3f4c80f8b528edb097c51e8aaf0a9e0e745708ac916160dcc03f84a7169e0b843b686a31ffa2f6c0d993bf035a36f4a6087a529a240041eb83cd15ed1db658584a7169e0b84570837317262d240df876d0f4b0c0421a8c888edb129c5a78b0b00fe0f5c1ec8af717862d340b2d5ff1c8a09bc0b28731a06215ee73a851c8a9f2b24585837304be01fc80787c323a63fec5a780d501ae15f45c98b4905c22b840df8301178610d45a695c9191245ec57b83d71c1e09bc22f454986e62e5c1f7957b132d150e12f8ea7243a0ebc40088031fa62d4c3e18b4f15922d2c55786770d462e4c5a4848b8dfa2e2a23dc3ad0d690986a1b8b2284bf004c88f41fd887e3f0a0c9c58b1531057e86e90f72002433c2b2401380fe004c6248803056e19dc3e0835d075a057c25386a70d5a52a40c984cf03fa176c2f580110186437412f81b303c6018c27e82611bae50643da88af129630b48338beb145a2b347658aa084bf4374008807f1c3e4a4ca0c8dd71296268c4bb87b520ce22fc6168a2d087e33043f881e521ce06c4128933483fb129c4018c490b0229740ae91490c2e15ac3d295af19c9064e04285e90ad2036c2c086170c1e1544245818f0bb214a43d6415f8026200c3e083ad056e31240c9897d0d6e0ecc0fe85e902bd07f60fe807f0022082c0d892eb04be15e4701912909063c6a1d9c1e328aa4f720c9c013100607f43e083ad06ba312433b82b700fe064c351847b0af217a40088a1501861dac1d9447b81b619dc03f858102be1994008929301860ece8f094a92c76588c9f8907b29be265c4c88dcb183654c4ab79381143a2b3a0fec085031217ac89441938d6e0d7433b80db03fa160486284cf0a8a11ec30b860f0906063c80385ab132617641e7852921ba19344f381b32282481c9028193132e2644452893f183620a48338abd1f0e2e620fec6b70cee01fc2ed85e90022030c0fe92930e7a387c0d98c5d240e48a42db83b30c86168427489e68767237c76143178b162a6a0fec1fd159a09060208afa83fb43746df928a827346c424195af230d030e134844d07aa44d41e6401380fe030c2bc857b0bd617a40098bed2992153c3e18139076641ca09cc31700fd004e06185e90bd6004403f80130d561ac435981fd260a1fd43e082410362478c8a6825f1c062eb2009c0c30bd217ac008857b00fe004c35386ad0ffe405c93d9327059a150a009c0c30bd217ac00986b70e6204e2009c0c30bd217ac008857b0af201fca948a1523021dac7068012827319dc008857b0bb601fc35b90730a6204e41d9c3b3264e49ea298c07f2526460496191351c8904e68398269027206c43b691e51cad04e683981b3277e0d5ca4a92e118ba26944d188b11896237c09c83d707a603fc2d1958d0b6e0fbc5624139a92a514c77395112b1a350459840c380fe04e406185310a920ecc3e087ff0fea1adc83987bb0b0243142678545010a021c2a88e75042a2f6447f81b110ce117a47fc9a10eda0f3c803810f22be18423b6c8ad0ed91eee06d88ff02d246d41e792c31f4226843b6d4ad0b7d152629880c302721ac435993050fea4ae42c0931501b514c609c80c300fe2fb4a6487c307660c5e8cf930485ff3a8458b41c980fe4ca43f5826f0e7a147473a8e22818704e403f815f01862fb4a6487c306ba0ecc8d0820122361cf40e494d10eda538cafe81b30a620f3418b41c980fe04e406187c30766080488d873d007e07248d0835d29922fb40af8f8905fe09240d981ad0a62117c18bd2571ea60c5c54f8ad51606))) (q (q (ReplayFast.packedGroup 6 0x33a425a819501aa15f416786751c1e06ac0d780c32af20ccc09d8bb316ce18742468e07184e11fa246c1e515d22c4c1b395a3225e330457f447f96de47847de8b4e818701fc32880c2859f031c5928b351ff62d6425a8ce90f822adc5a1807f15d2194439e917b059e030e0b280c310510b3e1678e07184e2d3c5b792a323c25802167cb5916ce1874589912f06ce1fac4d289a31b9622c46cc8d3b1dde0a5457f4195964a2cd47fd8b59096a58446748a3d0f821f0c8e980f901f603045d485ed0b02133433282cf032a061c97c419596b22cd45a1819525261fd45b391e116de4ef483d42cf891211fc0c2848d2542004484982ce8bdb18240b092d30bd92ea633495790b0212243048d4897170e7406b8cab00fd29767d9864083c3529c0f080631f0528b66018a87157a0dd456c4a1d972a0fbca138d90942b24f460d9034940b0ec4ab849e7894e516c58949cb8fea10324c7c25f243a1dcc07785ef0f7601fc414898f11a62c1c5958ac516622b741809330931f2c1458d8ac3155257dc5908adb21ae0c0476e48d38b0603ba414c8291ff60d743518bdb277e36f439e88d31e2e1a8c5ed93bf1b7a1cf446994630bde160c3518bdb03662b0c5548adb06020b8421a8c8920020f5c50a8af091a72cd45838b1916562aac56e8eab1b1a2962414cce904c22cd45838b1916562b145558add165e296486b8301037e0b8421a89a7191248a4a258db907ae09bc69995972a55098678b946328ae3d347a28f270bde160c50d89d514b62c6cafb8ba8818703bc3dd825f00fe48741d787c3018620a49ea86a30bde098459a8b2b2c1a2b145558b3915ba2cbc1b083011daa3dcc9f889911666306ca1b42619e2a17bc2af90010b062c945618aa9163e2ca456d8af11daa0c044c88f7318360982414c0ef04be01fc75b961121a64962061c25f243a03bc03f865101863adc92c86510fbf160c0bc40c384be1eec32883af0f8619dc90e80ef00fe28f435b91d301aa190c061821500221f7c4148b191bfa2caa414c651230620a42ee95a1163641dc5a048298ca24b642c189a5254e2b6a3efc26f0481190e2f79001246648a2077c7bb04be01fc0b2865101de3a9c90e83af100620043e191bf15923adc51e90012556474c57b80d5018609bc0088215048306c43218d6681df059412f807f04821f7c07794811d463adc5a78ad1162627c451b8a7716b21fd430d93ed16dd03be3ef824102ca194407784a7169e2b445899413156e1fd42a7945881df05943ef824111a603bc5688b43162627c451b8a77166a2dbc4148ab681df1eec12f8bed0ffe1ab43e080ef1382281c5508a4715762a9ca528ab081df03bc5838b0515822c3418084b50a8b186c0df8cdf127a3efa077c1ef0ca20d7403f80ef15964e8421a8d6519821cf48738abf1bf2397c5ec80611cea13f2077c35d0602151407790a10f22061c5fd40ef86ba1944180854501de133c94988ff81aa17ac2c040ef86ba1944180854500fe17a473a80ef1cbe59122a2c1ef0ca2375c47088af1a7d03be32880ef0b02133c2a280870aa2185c307818d0bb2018c29492de81df07bc1ae8677018e03bc84391491a9a16ac5ae89e5145629ac3b648d393c2299c5138ac916163f4c5a9876d155d1f7e12087bb04be03741da8ad915b62af457494811546435c5708add15be2bb42db83ef17da1ffc33b86ad0f82281425a81bf1f1e40423ddc25f00fe0e743dd8cd714790ed62538b4f1fca2ba2120c1650ca2097c3b982410fbe28f43dd8ae115460ed43fa92af29410ed656c82e1157a0dcc56f8add15da16dc1da8add15be2bb42db8ad9157a0fbc03f877321a219446f98e8728a61ba491d85db25a11f7e03f8ea31d6e0ec466b8ae10fea524a120c16504be01fc12087df1d463adc3fa8b2d16762c2c6088745086a2eda3efc241067201fc3b9816521a2194412f87df0fea1f04a50854f06ba103486e88d3115a0eca469caa71eaa2c42456c7730a8601040f78aa48fbf0ce43288ac9161644ac180835f0a85153e3de87210d6d150e3a28d20848309040b243b38ca22b045508f870a85090603f82410ee6434432883b315822a847c3945d0a8710d446943b380fe09043b9865106021d1402080af154e2bbc0f783611eaa347c58884292586391409888ad263651442df82fe815f0c0419c865121ae10d4a5a8d1f07de4c2c0f780af210909063b990d10ca2065c75b90f324b20c043b9865105fe1d141af84350fd6347c4d289a3134e00b44528977189636e493a861b0c4a416ca158b5c82cb097c06e807f02ca52047518eb72c220ec45aa8acd16962cfc5988b61164227a45378a2f19ae200c3fa880f15ca2c3c8d983ef28a62e5c21a802706020d7c84285e30bca265c059959882cb097c03f8a3d0a86153c3dd8165094e53243fa86770f820d7412092cd15a22adc5928b3516c22ba418086a316b20ecc25a87df15fe55dc48086e91ab22d9a3efcad1037e0c04589939f13f63e3c45088bf17420f145e68ee48483097c3fa87c106ba532451e87bb04822b7456c8adb157a2a8c57282e10d462b8c25a81bf17862b9c48095b71be643741eb8c888483532433b87f5094e23fc180824115562aa455986a300822ac4552957712021ba4b19424191fe0c043fa87c106ba532433b807f032e09044e88a1714ae) (ReplayFast.packedGroup 6 0xe5424b4c698e8a31a271cc53f055a20ea711c68f0e0206f47b04c2b812a30ac41789d720121faa707cfdb284a2ec25cfc70107d607044918b9e9bff1d346fec4370fd531361bb8b83189a2e5a43fc30701660c92256c87f03f110ce7bf863b0c7206e425642918d220b842198121052220ec6b58dce9bf305440ab92089b7f427c79c93349b531bb43a095c49b23370c2ce87ca9a870d9caa74d4186fe4cba5e6c35f179903861b680e08f4b0d7c3d24ba780322e9a694c61b285d345e1af8d1699f31edc05249e38c36278a540c68915011d463118750943b2a3c5488ee7153d26c655685b715551c7eac68b088baf341c6b34547970e1ee43448ab689a31c6c59c93190393072405786b12136447a0e4c0af0d62426c10c87c51a0e1c6c38986e90c5e31243e1943b06ba01fc0cb81cd0a8e13442eb826f1b2236a44d881c88baf134486e8df324ee36a43e68a1d132e26444ce88a51162306c4138d512b9611b423581c510e63d9a2a3cad516ca2bb49e88b17153e539c18094cb0fd6079406f81b107b209bc58144d1a5e2134226acac700822bd2212c7e9252e4832057c0af0f8a1eea0afc0c3153504e626a8a8c825b2ab4a558b3e815f04b4057871b0f8a1c7c683871d0e261ba409c815f031e200c2688041084a2cc45908afb07fe585c1d78d2889a32b1c7c39591158910960af84250e8a030c12f4425900626dc2d58d92827304b438d87c50e2604e40afcad516ca2bb455d93d109a104e638d8713025a1f143748fd31a8226dc3e58f87132e26444588c1b0fda3d1c18083611772561a096c425223e04b462480ae825b109421480af0f8a1c7c683871d0e361c4c374813907fe057c97f812d079d057e17e82bb079904e62148dbf027248d40c792ff05fa021c2b790f90c32176c2d58d42827336fc1eb95af026e175c24b835d02723f4c0af8cf8827304e430c85470c25175ea3082d105fa021c2b7861927b24a347438cf8884b1c4ca308a3d085202bc3e2871f1a0e1c7438d86e90186062c1d785d71b7e109424982d107ae04ec42393d91d0e481a6dfc8032469190e3218af68baf0ebc1ff848f05fa0aec1e885d7235d364e0c78ee0815f1c6c37487130f8a02ba268c30106c252ca057d4611b261344a5a8da9015e2b7c55e8aa315ba435c6ff40af9b5251740578f870e8a0c045178a6f13d22acc690901e815f36a4a2e89b71a4202bc1d94da99ebe2c24ac689b689a34bc46df94e72596563c3a28da9160e2a9c56c8b052b1a41ec0f787d7132e13449d74dbfa9ce4bc496587452b1e36a45838a1713a22a9c56c958d20f61a14222830103de0d846c390db0fae265c3138625114e243445888110aee026c8434da98e8a10d4a588aa29b2727c451b8a7716de030c5688a9b15d244bc589946f16693646214932524ad36365728ab3161e38e457d4d779a6a353c5824d4d83a2510472f91e5042935260e881b0916f2ce45958af3151e2c1c45b8b2c8f8b1f141c89341196d1f166a487c50e3a416403f826f03a239148f2845e9a931f1438e943f2a19350e9338cf89a833fdc55747c58e361c4c37494090f8a4d043e14cf996062d9455d8a9f24922bb418493d12c591f161ae83a3072237cc6728cf91a421f142db8b43155a1a146a047c5a6161f126a0cb43155a2bd458487451c2134868d98b3099f31f2c4db8997133a3d7c4588827274e1d1457d8ae521522aca167c499059e124a672cb65282235dc94e4c898b122b0a62ed08b00fd2eb682882d71ca9279e2c48b208f8b2bcc59a924d15ba2cc418493e08a9f0734932442387423a92068c0d1156d0ed60608cda859f0afc8b440c38846030c64483b48187108c59a8b25059e108c0618b610a9e1f141ae83b107520ebc55b8bad1625153e33b842301862d843e08ea300920ebc2a789e68847108c59a8b250b062d3c9fc93fb18ba2b4265fce4500fd32a606b839d147a449c8e94c89a8c62cd2211c423166a2c942cd92f8884719dc0618b43166a2dbc2db8b25162632246548ae9084632fc995945321c6268c1eb8aff11be168c07f944e997f030c5928b3516862dbc2db8677162632246548ae90846317456882418bb601fc12084cf0b02035400892931c3e072c0e886b6848301fc1d48cbf0481108e5b08a77146e27c45b39243265248449009085136e268c26183f31e9e555a120c24104ca06b4137833308460cba120c2410362072c35b4cbf810e021403f8215277e06bcad195791d6e47ac1eb8e352096359c9214ca981862d846448c5d15a22dbc06b90ad1952176c2c0807f098243142678551035e48443738b6699532cd45a190ad07521fb44d18c4b1dce0f5cabc4c8998ba2b4421492cd01ae318262ec9f114ee2dbc51b8b13166a030c5a18b610b6e34244cb88b1003e2ba418a87ba988f16c46844c11875e1f0a601c5b12c0108b633f81ef110622bc4a589a3045a3ffc9ad853b05cd2fee0f783610cfe41525f9c105176111fe1b3847e979b4fd4772482986ce0c044144bb79b520ca25d6c1ef15a20c0469f88af11c225d430d8b670e422d625d4c41b066120a60df81648bdb0c040df8cdf293d123618081bf1ee111fe1f783011b250b3e3fa92f8832b32a419041659f9a0fbc73440c381860ea43288b35164a160c0b240c3ac222adc59a807f17163fec3e08b2516b2)) (q (ReplayFast.packedGroup 6 0x525c76e4fc38bd217ac0084fbf8b2a53f27deceaf1e4f351403f4eaf9d5e28d4aeb8fbd1dc217ac06c85809d5f1f1c51a8eaf29fa575c06c873d1dde1994335835706b60d7421487eb134a31cc3dc8eff0b2a1a4c7938ab09f7b1f1c75794fd0b1e3bba757ca3517163abc12f4fa1807e46a23b8c7a9129a1dc27cacb550de62d7a7c4c5911c153e0e2c18eee9eef28d47bb86a718913dde09a92f49db704d48078a34826b1edc53589e5145628d43e38dd7026a38fc76d84670d662c349f693fb1d6d04d61ce81349db7458c3e394fd16aa38fc7bb81ef075e0ea475b8b0d0f8e38fc53589e514564c245e64135946a1f1c06b9481147a35f407c8135018a371c76d4f7796aa1f1c71f94fd1bae458c51a91c71eee2004673882312960124a6388e09eef1f1ca7e8e9323bd3d3e800819c93df2014aeb89ef1e9d3dc678e858929f93d9e40285e90bd63d3eaeb801105e21ea27a3c4cd01b233f403f4f458b163c7279cc30b2ae53c9e70587c71cae426ca7e4e579cae3bba5c4cb8900fd15b6290856c9dc33d145a44edd9d862d5c384948a9d871bec37994889caf162478e44799dba395c79391631e7253f41b78e3f08f21ae674a90ac88f33c9c76e91631e7253f41b78e3f1d86395c1ae91e10dd2398c8568ef5035611e48568e631dea06ac77086b908ea0cba35cc6b912993d163798b4c9e733b0c72b91e110023a9a793cedd1d8647848b18eb706f653f440083409e3b2ccc3798b2e9ddf2c8c3798b1e9dbb3b0c1ae91e115763b7456a837b23aa53f276ecabb1d86395c8f08edd1c7e0dbca7e880100913b96228845300213b868bf8e629dbb2ca451e91e11cae3b0c76e94fd204e48b276ec8011d693b0e72b91e11dba2aec58b838106ce0dcca7e8e3f15aa28f47614edd9cae0d748b18edd161a0e041b3837329fa38fc75b8a3d0f823a848f04edda2c6395c3798b1107020d9c1b994fd1c7e3adc51e8edba3c23b0e0248ea18ffe449a72bcea122c6382c1bf92c11cae38fc7508e0b22c60e14a7e91f923c13adea3b8aca9d43395c71f91e115762a7c1bc837f070a2b5458b94fd1002322a72bce5715760db454f4e57a2c60db4705ca990de62a526f2c805081e124c248818f05ee01926f1cb3320f62d026e8d29922263742659c82f1ad6070432049bb99661d644dd4181922e06026adc36506023ffa6a1c7591825319e180836507ee356c6274935886a24d2612c5e51f292bd60c8880518cd11fe1f78ee6833b11fc56b8af3033a2bc45c58ec2926f1fd42e9447f95e62bc46f1847f15fe067461286ab154a3b6c57782e106ce2bcc57886a315f212d433b83391be62f0c57e8d4316061fd4adb83d708d623646e589370c7a18e4ae190d8926f3b6c19c8df315de067461286ab154a0d9c23f8aff05c22bcc57886a315f212d45e18afd1a862c0c3fa95b707ae11ac46a8c1b18d6495446c88b1121a2bd45298a130f6615dc7ff92850b1624da6a1cedb067237cc2f7847f15fe067461286ab154a2bbc170836715e62bc43518af9096a19dc57a8a5314264e6468290d5132e26644c8899d0f6643d44588db91836209c7ff80931a7e04842c58d42984b56d461293fb157d30966128b032992379a612c47f15fe309457c8c1115de152455283b11cad30965798c2527f23792612caf515de27345298a13184911fe57a819d139a294c50984a71606382c577847f2b163a8c55f8ea115123b74612d0a70eda2a9223fc19d08fe566c55f447f9c16067475b8a891dba2be457784a716062bd423f8c249dbb06743538fed15ad3ade0ce8bef1d432bdc2c38af29caf1ad40ce4e0b9b920672612d61115492bd6579923301de2bdc7038af1033a03bc57a8af925b63b0a57ac0ef15ee2bc42d584b515ea06748208aa515de2fbc57f87f522422f0c57e4af5960616dc57a48ad8d0a190e5dc87b3104506764568af515e6067461285b70b5a2c0c57b86430fea322a612caf1184a3adc57b4c25915a2bd45798e570722382c75083d71dce30945814ea1915a395c1c88af115e6067469b91c303a241842c580d71511382e4c88c1b132e32c445683911c162bfc76d8aef15e2067457d87450fd610a4731943b1bf62a245528e758366292272bce0b15fe22b476d8aef15e6067455f8643160649dc6848997133a22944139115151239d45528a3d05c20dcc75084729c1706743568e5717da2bda456cde715ae3b6c57795b51cea2a941b3819d15f63a8c57f8e0b115a2afa705cedb15de56d473a8aa5033a3a8c57f82e115ae0d9c57d81ef15e21a2c06e85ef15ea2bcc4e68a53142601243fa8df316061d142a1848b22ea382c186830b012a3e2c41784c310193b6e5788af31d6e2bdc4018ea71d87162c5444eb78b062bca751c6ad17d93a860b88d7c9cd31d147344e87873656c2692c1b31a490676ada8af315f62be4743819d1bca2bbc57d861b139a294c5098e75154a4ad457f84a70ffe2c0c02493ed157d067657d8e8715ae067458192b31d6a52043ff8ca8833b06747f28ca89d0f0ebc6138b0323aa4aca72bd23315e506767d28afb15ea39d457b84a71cae269457f8af915e206745794e7595f639d45818e7b8fea3a8a73ac7c7280e2c0c85392b28c8750ec253864315e61fd475a95829cd30dcc1808435296522b686e88ac9caf17742124e558322) (ReplayFast.packedGroup 6 0x27c453b815f164a2adc5a187570eaa2a844cb89911336372c60d907f19ee3dbc6128223036e06f4255883f105e20541f985bd02ee04040548838954341ec59a4a6fa4861a8c33b86ab0e8229767ad91e116ce2dac55a8b4116221d2c3a68de316ce2c8c4cb89991322372c6dc8c1b1186373c2ae8a5d0c7219040de8a6f0b7a3094a454a6f8c3e29cc4f68a33184a522c40e8b8f11fa3dfc27c81010b4d297626f8b22946b057c5928591169d27061c8867f146924063fa890093630f9485549798d46191a4a4c4af0c7914063a09068859f104c167832e85ab0dcc16a84370eae1402111cc251076402411148ff817e001ca0d460989f216822ebc74b0bc6360a2dfd10f15090ece9e18a5885032b345508ad10d0a0eca13dd059193d015e61093fb0cee01243fa83a90b36030c02b90a725b64f1451e85d70502339413d81c900fe074419791eb0b7d0a061d480d718c242b414095ec8baf4b6c85393fb0cee01243fa83a90186175c06b8c6108ae42b46be960920c210a408781af02e20f4c1eb860916ca4f1c5b54609a4864ca484289ab13621c7c41382e108dd175e245827b2929122e03f81d104de353470f85d70edd09ee921821d13621c7c69082e104f616dc8e78add26162ccc21a88210dda16749a3427b95be2d0494789491b81087610e8ad915462b94573923b20ea25e210ec21d259610d496b8d95286508769219329136e269437688b1127e2c445af8da51569015e61093fb00921fd42cd8057043a1aac5c5848b04f65362245cb8b27f615ec3b587690cca23fc008427b843a2e2c61093fb0d5601243fa80570cee0ea42cd80c301ba17bc13d86fd0c122c1c5558add1656297c50f82e1086a0d9ca25848b0af61f343b583d71c5d182637e860913621c7c2db958f1ac22d042bd873d18e9182637e87cb132e26646e5890d1b7227043048adb15463b5c6a7873d0af5270658284b51ec234942bb46098f96264460d85ef086a26dc81a873d0af62ad45a08a7314660b841b3848a8af701fc137857b1cbd09ee1d480dd0bde29ac5158b0d23ce2ac45718b2f167a0d9c2db848b0f963b9c3748edb07ae3b3c197808108bd087661093fb00921fd41d4859b0186037435b9259101e524c17f8179086a182410e8b55279e38d41eb8241a38a01fa10ec43527f6030c25c86fd1a4226dc87a82412485015e0ce8057184201243fa83a927f61adc40794930612496433b859b0186037417f8179085e18241ef821d1c6a1d145aa8a2f13d229bc59f8eb71a4212d437e86210c3e2644a298a5d183622ec13d480f99ae01fa304c7f516ba203c5a3421d885e0f7c71a874516aa348425a8d0480af30849fd86ab147a2e2c02487f5033a19dc1d4859b0186015c5868b05154e2b6458b8b070dfa12d44e0890d116208743048d5e93832c5c4cb871f0f95087658384b51b9624344588f61043a43ec304c0c701f21c7c6b14057971637cc3558a3d0fea067433b80c301ba17bc02b860915c62b6c5519071149e283c5768add05c23b7437e84b51b16265c4c8899d0e961d346e588bb104e18e423787b32aba0f1a304c36715622aa44e08a47140e2aec55595171dba464425a90e521de265c0a8874b0e9a372c5c7892b22a618e202bcb8b0d5606743fa80c300ae479c5ae8ae31cda449446c8edb1162182202bceed05c22aec5518edd132e26444588c1b0c12015a776cdf301ba17bc77683df20e20f7451f8a7f296e182445888d9134a11c46359051122e3f62304c3091a7e357c0f280c7130a03ec30481870b0219949494eed88d6236446b88d51162312c45e8c1b1dba28fc53f8aed0612357c7098fff173231acace43b395822b3455e945d07651d263a4941c9dc30b3491e4edd8dfa025a75bcb3f16621c845874e8386fe3bb2390c5b718bd003e00787209caf4e4456d4e0b83ca36f26d7ca9101722caa009cacb15a21bf46d7938b1c1640044018ea7002538fe2c58ac49c174da45694daf932e31cc5658ad115421a446d78ad30f724724905900103524cca6d7d001184317bc0774a359b32252c4d18d1928ea27ca09aceef0f8e04d47b848478872525a23cd0790f9d04d609a8f451c1504d651a81351d6e01243ff8f1d0b063b8209ac479026a211c25a8f1c908f211c96083ef1b5e11e409a867d0f8e395c71f8dd7146a30840df948122c5395e3dd8847146a322c52887ff147a3b848938f88908f3c744238f831dc1211e74187c71cae53f47bb86f31e3a11e4aca85b7146a20044238eee9d073c74705858b1ddd307e37d8e4913e622ac60f4dd18b7a3a0a6d7c4791f29243e2d58c4e908f2d7c33e84b5075e501c51e8847014e15dc4878bbb009236ba647c30118b242aa23cc7c71cae53f423c8e3f146a323c40087ff25823b84aca85b114b2268c6258d091ba13abeacf8990991f28d43e38e57191e53f26e8d59b1d6d1e5e0c488050f2e15acaee447988f23ef47778a350f8e3a541ad8f4701ae1a9c7df8e0a88f33ef42668eaf1dde28d43e3842922fa4b047f2801108ae3fdc35386a90cd253f48b184791dba3bfc16a89831316312c4138dd10f9211aa7fbce951d5e19ba7f2cfbd22fa10a475782a5041e11543378edd946a1f1c3548edd0d4e53f276ec7c708f2458c9608eaf1dde3bfc4c1898113161f4c6258c1b104e374463587c90a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0c4708c4b213e04d435f8c8507ca0c9c3e781270a26156c00c8dd3033601646d288bd062a01bc5ad8a2b195a0dec91f827f1f6a01c4aed83c916aa02743138625102e2064430884f1126110447fcee7017d01be62583e50f9e049c84f85130032369445e8303113215c440d8e2110c2213c44988ff24f216dc037455b83360f946428dd300b22db41be8a9b06ca2ba468a8b1306060c9c62587c70f9e029c42892c88337312c6d28059033627d43b98b37207a222c42d807b1bc60f9484f88bd190a0c0c0028daf0ab60c9a0cdcde318961dcc84f86fd1f360f9473c87cf117a382c0028daf023a494c5f9819b139e223a6d7c01b1896427c1f28daf0f9d01be625807b213e22f418180b311c2042c0a7806e9c17312c1f287cf213e144c7cd8e791b4a22f464283031ba60c9c1be8019024e206c7108861109e224c47f855b8166238403784418882110c7db855a80df4cd465e806f1f6d378e62583e500b21dcc3e7909f0a263e6c73c8da5117a32141818ee70b7a57644ec881b1c42213c44980051b8a374c193837d11fd371662583e50f9e16f484f8daf8a2636941818bea97e70f9418183c724a60ac41144beb8b3623825e4cee7143d2e4659785b7167926c651d89f517211df6357906e8e8725d45b1459f80b227d451d8da5117a4cd465e825702062fca2cdc28922f2067a037c06f021507f65478daf06f22aaa02cc05918961f1c0fe871f179107f6625877d03fa32141f2859f0b361d0c1ae83ad17d606cc6d78ff1136136be1f2830306462fac18a8a0d1e224bba3a1cc4b03fa167c40183e518a226c492f8eb918960f9459a89f1146e16dc3a149b198963b9c597459f90063214625859f075e4fe462886a7167a497c5a1459f96560f941818a911b5e13b41918aad06ba55c20fec059190a312c1f283030b3e07f45958b3d16121df4401859b152226c42768adf1c6e2ab23bec7c71fa62f220fec59f00b2312c1f28315077237145838b2f1bc61ab43be8add03fa31245964de38f8e1f3c91482611fa5371662583e51dcd167e62583e50f8e167c4f48b31145e2cfc69087438fa21bcc38387091b4a22f464283e506063aa42b8861f0c6a3acc93c8f912209167e1818fac80b322f46258303172a10bc68486e9266a09442cf87430c5e04d402c8dc51f5a2cc26e2c7c70d4e1d7c77486e31252145c3d387ff1fa501662318c8518960f941818059051a3b9c6428c4b07ca1f1c80c8b3b280e28723a1cc4b172a167c3b98303117a10bc7da8d090a26369465e811d190a1d0c6028e2112ba1c2c99a87ef8d923aa23a1c59f06ba0dcc3a18dc515611d0e2cf835d0d661f0a2cfcc4b1a1222f42178cbd023a2e54289933506063ed46d28c8507ca1d0c00c809d1c4220cc41788771126213442d87ef172e167c6e98375017e1c84085806f1f6e23822cfc19b0b3e07123f7cb35051a057a2cfcd09023a10bc18a83b904324a349628ec904522354037874d1836042c2cf87ee8e870c8c193837306ea006c0cd815f1c422e5c3a14da594be312c5e48d958b6e298a0cfc635033d143e288850f0fa135f62de8c4e9a9b0bc440281912c72125c81b91849a4b018c02f85d89a073f2c2bb4ce5a15a3bd47754c7b87be313a538ca7100fd31d6310830f19bd1d0e43b81c48daf187471088331126205424e90690dae1d0c12d4c4581ae590a524cdad188a29224f5cee513d5307e37c8c1e976f49f49cc4bb1a6b61d6c21b8c7a96bf1c1c68193548a07168c37e87cb1322306c4cb890d0fd21fb415c874b029e2e3c47c8b5f0a0612bc27c4b5fa9e615dc04e8f7e95430e1c83d4a6fa5761b7a52ec685134a269c49f8db90ea654f45d8486da83e1c6c4d08647287a1b920cac1bf06e60fbc684908d032a265c3848307060a22945db8f8e89171a8c7f144239d4e20041d78ffb08460184245483990da05fa2c8c1892bb90fae37086e50a9a13f2148c3cd08ae1154008406d886a01b4962426190062ffa0dec6ed1ca5064e4058fb882033fe40af40a9815253140af858b29b502a692180a90e8204045b581930f8658443de83af156a09847ac880b0a9206f47ad426181524fec7c241bd832602a49fc8f590e8204045b58a7313da28cc921873d25b636f47f68f8503ca2b9c96b8bcc83271d04afd81bd2989040605494c903260404afd41938326490c05494c91ef217741488f590e961d343a0873d0f8658441ae839d07522ad45738f8504c20c047ad8e0b1af10a4605490b282030404a6d426186e606fc2f782e114e627b45198463263a2b9c96b89a713561e946dc882707d60a420c9cb430e822d02054d4c504c23e14054859103262c8a2c8d4c50e821642054c0a901861d0459180490fea160c7bc4261815220e43fb8260907353142c887411646162c54c8ea704c3490c35586a3298a16443a08b230b162a6418a8057171609847bc45918186537a10fc0c329c106f62c58b228153490c35186ab015206f45b58ab5043e2a64591859b1ef2160c599421f96ce2d5c5a08b230b222b3c41c821f166520e62db8b328b232c8c2c88e07169906f696780a924861a8c8f086ab0cee3d6c3a0815f164a2adc5a18101037a2eec4cc8aa0837b4d447038ad0820316447bc40a9a4861a8c355867714ba4b3c7ac92430d463d6c33b86ab14ba18748f08a6f146e) (q (ReplayFast.packedGroup 6 0x435c525410b81020e241ae819b04320e041c2836f06f6295c5218a4f1496104c865832f17f2424c74a810b0cca3202273c0810712139c525859f044f293c31a8a5706fe089a31ac4132ad21fdc66d91bd027a3e5a2cfc36d06ce290c52b90cb173a55a2273c38906c20de452782279716290a040c045008e019c034806b0086066ca448677011e29fc0408a671ed229ec3538a7714b61bf4699896918963b54531408194fe0e240408a7b06de0dec5278a4b1d2a089a040c045008e019c034806b0086066ca44838906ba19dc04780910d4e29dc37e878912d2312c3e080811006292c1b98a5681031f341eb835d1c0e295c1bf8367012e290c5278a531a6e558c0408e0887130114023806700d201ac021819b291219dc047808d0122047453d86a714ee296c1c484e714fe1bf42878e0714ae1e244b5896912e232c462588271eda1f3423881b30b270f5c21a8d37149d139e49b850e8713086408e8a7b14b61a9c53b8045008e019c034806b0086066ca4486772a3632c44b5838914fe143c273808f0122416c3c4873d0dd21b84794855b8526380a287ca670b06297a276c73d20b5139e3fa95b68713023c04880e8844f296c2ca81e1a15a290a0dac08d07ae104c3bb8a5683371a8c0a7ca7b023b4dd452d410b8cea45ec1ab40b5a0860b8a052c2f300c901be3fa87be80630eb440082f90d6600c46f6824f03560782002cc4b000a0864052807b071100160378c4b07ca00143e78c85062a3a44113855a814b01bc62583e5000a1f3c642821907123c3c1bb8b0680df312c02c8005213e0f943e7851300de0a2400d819b1b4a22f41818b15085e4cd465e811d1c42257447082890c6a1b2438540058336001405a806f0036369445e8c4b07ca427c3e782890a26042c0529335071206fc3f78cac814b01bc00d8c4b213e0f943e785131b4a02d4002810b00b20c0c0528bea821701640cd8b6d117a32141f287c706060c541dc81150b8e04747878b51078e0d74402819108524a02002c0b508c622f46428c4b07ca0c0c18a87cf000a042c2e3807b023a3c3c11383c700e210a417c881708822cb2085c227071100160cd800509ce2d0a05ac19b00b2042c5b68a9b000a139c2c680b48217042c0a7800d0432139c5488593167502d6625909f07ca1f3c289806f0512006c6d28c8506060df405a85930b99053e625805902160f9473887ce821701642878a9d021601641f28c85060613b459b410b80b2143c54e81b5029e2ae40858aeb06c6167a085c8050726042a2cfc3e5060601642878c85153a3d8c191450f836a053c6428c4b07ca1f3c113850f0ab73c3c1c4450f900a0c541ae926b021601c21c4c3031b4a01bc00d8c4b07ca1f3c84f851317d5089e0378c4b213e0a241f287cf0a26006c0cd8da5190a4e3c1bd8f0f17e632b20dac5ef00de006c0cd8da5190a312c1f283030cee06d484f87cf0a260a241c4938f19f20dec78787b9195a31cc113438987122a44273c06f003637121c4c06f1896427c14483e50f9e144c00d8da5190a0c0c1be858d016a37142e641b5829e01641818a9d036a2ae435786a916b63eb45b141b580b201bc5a286771b4a321462583e5060606fc1bc8b5b016a20c43508389164e2d8c28785bb00721f442868507036a13142f18759108223cc27341b580b201bc642830307ca06fc5ad8c4b168a36941bc80b510620e242dd87d10dd206cc37c8b690c9a39040dd801b147606d43508b631a5e205444788bd24f204144088b27007219dc4028f811e0226c499a82a5054e1d6c128801104661b8c0c488810f22306c3f885db0c2d0e2651d801b037e3e7c5ad86a11a5e2d8a0a7c8050ad2053c1c48059147614ac042806f0036066c6d28c4b07ca427c3e786e90a260a245a285bd1d76167c5b48cad214206fc3d682f915710e2633b852b00de312c84f828907ca1f3c289801b1b4a32143e38303143a0df42c680b50f72287c5958ebb1f8d053e2b4880518960f9484f87cf0dd216ac3d385530c1d02ae0c880ab2c71042e17c8ee5092e0624008803f040502ae2b4894d0f5e337481b878c80df321418183e5064e00646e9819b1b4a22f4625909f0f9e144c093806f0c5e02ac40d8cad10c2213c1c4837d11c21b241e283c9029e027447f810a871336940cd8c4b07ca1f3c84f8513190a0c0c193801900de18bc09380ab195a016445e838915d6238421f89ce87130c0c02c8da50336312c1f287cf213e144c6428327003201bc3178127015632b43a186510ab6374c1ae88b9162a0e2454e8379157242fc7d048b980b236940cd8c4b07ca1f3c84f8513190a0c0c193801900de18bc09380ab195a374c1ae842f06e6480455c95cf16c50e2606e833918960f943e7909f0a26321418183270032049c6d280ab175e22e40cd806f0c5e32b46e9838917e7312c84f8059117a0c0c47080a5139f1b2499a40ab990a0c0c1f2832718961f3c2b980aa902f0c541bd807106ca273a055cc8506060f9419388bd1896427c13f83c9013a3ed40a784290f9e049c2ad8dd30f8e0c54055837b1a2a0d941be8071017e212442d810b182a205c4e7cae115b22bd49354817951e2c1c7e982f90883201472a40ab80b22cda037cc8506060f941938c4b0f9e049c84f85130032374c02c8da511c201bc1be80ab14762d6c760936c80df) (ReplayFast.packedGroup 6 0x204a44867f2a3502060408a7307de0dcca1088d91962019c034804500d6010c02380591e163b340d98f6d036b1a2c52d408187de0dcca1088d91962019c034804500d6010c02380591e16089c3748ec30d5a296c3458ef71ed901be4008eb880b3053c02c8045008e019c034806b00860204a44806f036606d40ef804500d6011c034804300ce522c04780911eda220c6588c8312d641fc53f84a714ee02a43758782836b0114035804700d2010c033805929160204a44861d00de06cc0478091110a19dc3538a7701521bac81f8782810301bc0d9805914b606d453d86a3037a29dc054869d010222147b641bd836a29ec3518bed036a29ec1c4806f0366562c52581bd04550e26ac58a4b06ba0dcc628880114ad08ae533808f011608ac0f28dbd0e7a562c52584a714fe372452b83ef2842235c46a8c4b183617c468441bd94ce129c53f8883189637245318c4714ad06d652d869f00de06cc0da837b260e292a074d3b303b50206a00905a80df053c0748a7f094e29dc02c806f14960114035804700d2010c033948b010225ac6e58f5114d61a8c32586490e5e12f2074c05900de292c022806b008e01a40218067291603a41138a570712299c6e48059008a01ac02380690086019ca45808f012229dc054878512d2312c0de8a6287130114035804700d2010c0338059291603a41138a57011e02445f78a7701521e144b58dcb1ea240a4535422787de0dcc678942081d301ac0348067008e010c3748d811d8501be08e8a7b00de290c074819b9c0e0a7a074c0592b3629dc0408971104e295c1bf94210b264d72040c04500d6011c034804300ce522c3b980a9011e02443c2905b0dd21bac33b864914d501be02c811d14f60114035804700d2010c033948b011e02441d4900f14b6297c53b80a90d3a1e1c4b58dcb207229ac351904e80b3020402c806f291e053a037c08114ae089c53d838100de29ac0748a770e263ccc0d981b50d3e296a085c435149d03a604780910d36042c50881b3131219246dc8cb480df089c53d8a5700de29fc04780911afe1a544c48db9033603a453b419b94ae089c53d86950335089e113829f8a1e296a113c08117de29dc442859f00b22fbc53b8a57010201bc53f838928424d741eb83df085210d45298a4f13a63fb49f483ce80b301bc53f808f00d601a4033804700860244022822714ee0164a4486fd0d221e240378a7f1496089c53b8045008e019c034806b00860164a4481bf0d221bf4040808f011625ac6588bf5209a08bc52b835d06c2079452794c11dca0d4a02cc22714ee292c040829f00b229ec1bd869b142217544c481e51b7213b43374059844e29dc02c806f14fe292c040808f0122139c324873d0dd2298c3c2896918962e547298a571892299a2eac08f01160dec6d544e780b2020432486db0dcd0a7e04084e7053e19ba2cfc69d14b5139e02c80810db90a7e0d7807e844f01641138f3514d5089e273829f149601bc53f8081043213aca7181e5035e084411385d514ae0fbc2cf45d580de29fc04084eb03ca089c4418da514a6316c4c4844b23120f8453d8397100232647338f9c8b3f316c46d83732841139e02c8a4b00d601a403380470086011479a9489010201bc53f83d709d6079411388831896298c7738a5e87c30dec1f0429f81021d7c5e986db0dc1089e0df808f011608bc0efc69714b501665258081043201ac0348067008e010c02281b31342089ca4481df03c651540d58063053e016453b875f125219c202cc06f14fe020404780910dfa1a442738a7b0cde530439e876b0f0600444b5896917ea016452b95f114a5089e10c89a1036601bc53f8a4b0102023c045808d0b3e295c1f78373044e29dc273847314f6236446b8cb1114a016411590b514a60794527866f298219cc1488c5310cd089e38982268b3f08644d080810b3e17547f48a768bab292c10c89a10b3e06cc0378a7f0102023c04884e714f625e477886e90cde530439e876b00221e144b48c4b00b21f3452983d72be1167e32286e10dca1da472044e786f6042a113c75f0dc1042e34d810b142106d63dc810b981e3db2037c06f14d6020438d86470216557c9fe84092122149470185d5027a29c2085c219010201bc4368a6a80df02040da8a7b09ce295c085835d06e60d9c03782271495042e04081b514f6139c52b810b14ee1a44047808d0b3e0a545298389085e11c21c4c081011e022c46c88db196236e41c4459f810206d453d84e714ae042c53b86910c5e086404780912a36316c65888db12d650843c4905b07ae1ba439e87e30cda583c36f44e792321b441d783b594be299c2c38a42836b042c53b86910c5e086404780910b3e295c27383b50f7226244c58db918b6209c3c4905b2a361ba40da87dc876b0e141b7837b1486293c52583b5082620da273c59f14ae18bc10c87fd09ce0d741c2836f06f6290c5278a4b076a104c5ce9387065e424c2ea851b0dc9139e0858a770d220204047808b09ce1ee22cfc10b14ee1a44040808f01160e045c184e7931236e462d8389a0b630c4119410b810208642538a7b0d2a042c3fd8a5703370e04040808f01161ee44c48c5b04660794275410b8ebe1c5437086df0f521e9c38c82bb0a2e0bec6148e3a810308641c48081021629ec27386d10fea24dc52b8dd91d6a))) (q (ReplayFast.packedGroup 6 0xece0cd8a3b0ffa09861308a2687131a044e14333844e285c115829f946e20140dac1b5144d09862c78a1a844f066c51d8377036a289c1158a370ff2089a115c19b147600b401786810e8a28945c34227833628ec1bb8a3f07de089c4c18c4b1792288a113c19b147604ac3dc41b5943e066c2c28a3a833706d4515819b146e12e451f87f5201a289a0cdc227036a28ac25388010ffe285c0168029005e066c64e8951111222d48839099140e3a1c5074227836a28ac016802f1416089c51b88010ffe285c513822b0e9e28cc130819b193909865df89a704c2284c61b8a2284c301fc13094368457186c016802f053e198a113c1b5145600b425c8745193628fc5df87f7052a269c50b8dad142506f65d9826f273906d60de81b5140e00b40178227045620044018a37144e1d143428661053f2efc4d387e904c31774511422b9416281c328802d005e285c1b981e1146e1ab41158c79146607247f48ecd13421b8437287611c8108ae3568bed144e282c50b8a3f1296312c68485b1144507860168029005e1d1434281e0844f06f450581b5140e00b4014802f094e1fdc51b8a170e8a1a141b981e18cc22f2c6aa41bd836a281c0168029005e06f451387ff100628dc50b87450d0a19844a88bbf1112269c6aa87eb06fe0d9c21481df9406398c50741bd944600b401585dd037a1f0c65b835d0746283c50b8435076506f6016802f0cee1ab451b87451b2d06d60da9409141506d67d28a3f0d62287c51185b7036a285c624900b144d06d67d28a3f005636dca1d8a0e833719f450d414f947604ae3438a1a823b047432886b6823b28ac33b802d00521acc503910720ae0de450b88011f51042e185944c811b127447188f909761bcc27c408b8e9e4844250934680d72d94690936480d3020c042829108bd019e03380690e2a1fec3ee875f0e2a1b7c3fd8bc71851019e38a87fb00ce129c5ad87db1802570461486af0a362302034c4a70e2a1fec59387dd094e1fec59b84b516c6186c38a806715a6100c580830300d601a417c8cdf157224f44a1406b894e30a459b856b246101a600784a708062c043b98c29008e1fec59b871500ce2b4c18184ff07ae2d8c33e84b50c361afc4fa8a3b23e61cf47548cdf0f6a252c49e889f1a86196c32e863d098606640e08eb32b8e3e041e3406788261f72023cb43094e2d12022c8fd09f1010e8f4871f172e2e42018ced5163d003e0338069008a01ac021804701163c2c08e8a7b001e291c046803114ae04ac1d383b10736292c5218a4f0602042c53f84a71f4a29dca448a5f0cf202e468b849f14a6299c480957729161ba46ac8a5a8217003c523811d14f604ac1d38a4b0736293c18083b114860d740188a5707de042c46c88a5051a297a095c29f0256047453d806700d201140358043008e022c785800f148e1fd43ff8a7f14ee39cc25c9488825704743e08a7a8063047453d806700d201140358043008e022c785800f148e04ac53f803104c2119ca4484b914ed00c60958a7f001e291c08e8a7b075a053c53b86b310023b1c5ff803f0061053e08e8a7b00ce01a4022806b0086011c0458f0b001e291c25c8e7314d504ae0078a47023a29ec1d68c268117297c0958a7f1b2a047453d800f148e1aac0458a671846292c8aa8a4f025629fc624961114ae290c05c94908117047453d800f148e022c23d8a56811704ac53f800f148e047453d86ab1846292c1f7808b14c504ae0078a47023a29ec35a800f148e047453d86ab076253241da40ed80fe06ac32440918732203a047c38d101d022e04680910bba16c447b87ce810316ac2948da1210901763768e2880b31abc653400f829e020453f84a714ee003c52b805914c6019c034804500d6010c0238f0b0d0a1d14045905b14d6259c60d8dad0fd2294c2ee89cb14cd003e0408a7f0fee0174527800f243e292a007c05900ce01a4022806b0086011c785808114fe129c53b868504320c040cd8f55110629cc470800f0c365222045c06700d201140358043008e0164785808114fe129c53b87450d0a416c4b38c1b12d624fc6588dcb043218bc30d8c9b10460794527808b1496546c0208bdf06e6294c3748bd514ad022e6878920810304ac525808114ee019c034804500d6010c02380591e161a14047808b01da32c414f8e0714ae1d1482d89671836015c3f58a43085210d41bf8a4f286208ca076c08114ee019c034804500d6010c02380591e161a14047809101d904ae0408a7700ce01a4022806b0086011c02c8f0b0d0a023c04880ed010229dc18a806700d201140358043008e016478586851962066c3dd8a4e82170fbca1040ed92d604aa040c08114ae03b4085419b80ce01a4022806b0086011c02c8f0b011e022c1b0954282172004753825e81db02040cd8a568103023c0468081149603b41bf83671486293c52f8a6302163b9c4ce882708de10a4731410b86ce293c1bf8a4306ba016410c83d71a6e33940d590ac81db020452580ed28424d741eb8429021634dc4908c61035600ca076c08100ce01a4022806b0086011c02c8f0b11b206d465888591496019c034804500d6010c02380591e16023c045808d1eda08cc0d981e503de293c1c88bf10666031c05380ed03c102060338069008a01ac021804700b23c2c10c831506e60fbca1088d91962) (q (ReplayFast.packedGroup 6 0x1d1415489a7206a410c15888b3251d0aa63a28db9177e1e041548d18918302a446048f383760fd44ed48e793d21d3c4f648e396d22b3c1b28ae691a341b46c248c9826a1f2a460d5e716d122e60ef8cde916b1bec37c826091674b1c4b448ab9cfa2ae49d88aea914f004464882c51a9112860e88912808b237c6258fd31b3a1f2c3e785a30b421c14381811b094214d40288044910b239c598402b90060ebc0c893670055190e5f48ba10c85202648e8997134a168c2d08ca11011007e1af86631162007a441c46f04c121b65ac84a716b9219e1d9826090b326943d98e1682170b441ff8490804b0094085400f801e26c22cdc00f0b3521560078cac909f003c74e46d7801e009436b4845804a003c49a4841804a003c52e483f801e307a41dc00f196520de012800f2035088e012800f04450656007802503291d26012800f0e911fce00780250fe510ce0078025086520d600780251c7108b6012822c9067009400788d09063003c0128e0e9053003c0128828905f00940078bcc82cb003c01281648edb0094007876c903b00940078c2a8a6f009400785369037003c0128e9887b7003c1ed40e5804a003c0724819801e35aa40bc025001e2f8a21dc00f004a10ea40ac025001e2e9a408c00f004a24e2407c025001e366a013c025001e009a406c025001e3502404c00f22751fbe012800f2ab91efe00792708f5f003c81e478d804a003c9f54783801e39923bbc00f004a4fb200fc025001e007a3a1c025001e2f9a38fc025001e4fda38cc00f11910b9e01282e68e17009400793628dbb003c012892a8db7009400789d68cf3003c01289628ce300940078eb28cc7003c0128fcc8c9700947604645804a003c8044079801e009403c43fb801e00941fd4635801e00944b645f1804a003c86f45d5804a229a2e6c025001e40ca2cfc00f1155164e0128f7e8b0b003c0128f0c8a1f003c0128eba8a07003c2e6417d804a05f2276c025001e2152273c0251031127e012881088f7009440a446f804a2032208c025001e2e3a1dac025001e20fa1d9c00f004a20ea1c4c025001e20721c2c025001e20d203ac025001e01d21a4c00f10350d060078e2080a3003c0284333801e20ca14fc00f175d0986007882e849f003c5de4231801e00945618b2913aa2aa4582876d15b508aea7d8fee844f04d4a3987ca83c31eb48c282fa83bf430c58041b595ba2bccb068ca0833710fc63e414f8d122d8208ec18501aa03da047c00f004a22f41848b99194210fc6af8f071ffe14fc42a80750142224c4708e13079609f47c9402f968616dc59a402d801e00942db86fd1db21f2c4c88c1b1186352c281402b89320a6cb0b40298726573a012ca1f004a28ec2c48a1a804b286c0478025145e047450d802f145600b4014802b171601245078a0b0602281450383610d2e06fc534411d943604745138583143d04763ff80571436023e0cd8a1e805f00bc04783910f75023e0128a2f1f72009451786a3023a28fca648a271446283c01587f7142e023c2ee94ed141504765118a0f005e0d740128a2f0d46023c50595cb115e312c3de811d142e200c1d78a27122a280a08ec47f143d023e01783a7140e0094517958b146e0e8c50b835d005a00a40158435069222cc62d8d550d3a286a017c0251ff628ba012c08f004a00bc33b87bc805f023c012802d005e047430d8a2b029e19843a2948d146d04760478025005a00a49ab89511112053c51581b503be281c08e9057220e0de450b8ec71405077e0da935712a222d404781df06ba0e6cae541df811e00943e041b5811e00945059445011e282c9ab8951004a281c0da8c8b141d06d6012808f0092280c45a8889005a00a4015836d068e0d2411883090366077a0a7c951116a22240478025005a00a4015814f1416351c50381b5046206cc6458a0f068e0d2418481df833a2f3c21a8a16836b00941a0808e829f053c4a8419b8b16280a0a7c8b51112023c012802d00521ef43e086ad0d620d7451b8a072b9635541cb8a16811f023c51d412b8732335a047ca1b0b12287a012c02d0056066c51d80251416023c095814f14561d141c4822b12a22efc1ae88b5134e1fac21481b5140e075c5108a1321f64a5450741b5870a0dbc0ef414f833628ec130812b011e1ff425c8a3e8257066c51d808f146e201413040f183ae0e7c17c86af281a093c123812b205e4a0c9e9803f01e22112095c6af03ae10445ee408f833628ec0958a17033628ec0478a0f06d60a7a047c1b5011e281c0cd814f147e089c50b87f903c228da047c33314560094505814f147e285c0cd8a3b03ae4a0c2048a13011e289c3fc8a370e8a493c1c4408f804a282c0478a0303363e8a113ca17044e28ea199ca17033628ec016802f182e089e1ae83830702280c4078a06829f285c0cd8a3b005a00bc0a78227182d053e50b819b1476089c0078025141628ac50f819b14761f1c50b802d005226b401788090456053c3dc89831312242c6258c5b177e025463c8a330e2633245118a070b6e3b9c83d8231212e0f5c65681b3066a14446b1414f8336053a14fc19b147600b401587b9131226045df8ba1225a4d5a113c35d07060e041b58a03140e203c5074025833628ec1138a1706660d741be83651406283c0128a13076628fc002894b053e0e26016802f0711) (ReplayFast.packedGroup 6 0x178c2dc8866879306743fa83c907960f5c6f9891b1a6d12c62da84b10aba13bc28a49379ea6234e253805687f72ca4a5483fb11a51ace61282b908210fee1fd89370d6628f4a54804910023a8249bc7bb07f5234e02b893687f72ce459483fb062a234a49ac96d02fd0fee594893729522b541fd959b00ad0feea548aed126a2ce4ac98b2916ba2d942c18b530d662aec1fd829b15a90fee0f7861b06c236c41fd46b396522ce42c18b530d6652a20f5c74d03d6347a4b8c64b0c7925b61c2886e921300f402889088d67426c359805692c71a8c7cc4935926a1ab45f68f2f16a5250e3e18fb9075e202a49acb29167224d49dd493796a6160c59c493596722ca402b93c885870b0caa249118356084a445c7c123f61ef241acb7116d22db45b186230e7e2f423ecc72728151b5e23390008c5b389c3e74591911a1042273c6ed12ae265c6c844d5816602ec44144ad89ce12b2243cd771a6a2aa220ed11d08390ec61bd83b088b70d0444d43b18d2a06fc488432d906a11c2096c5891635011e3ee845b2379002e005819d07622ab40968b3d0f6e277426a8047168e0cb458495bd090e2b1c0df830306e60592196cf2316760cb47038ac6865b13545a18f2316760cb4005819d0f6e13540238b4707ca0ec4556812d167a118c7918b3b080a18b226ac77300160ec426a8487926e121a296c74d1759121e2438a90880b06fc1808361064225fc642870904590cb65f78b3e8057475c2b4856b0b220042005c00b1e4603ba005c00b025a0ec419683a9193e0cb41c88adf025a0ec47918b3b0016381cac783a906ba00ac5a38b09167a2ab41eb8405080e41642828b430ffe2fbc451856b167e23c46b280810a361cf417d826d0dc5141637e82e11b6913de1eb84072c4e38aa196c12d07623c8c59d800b1c0e2c240158b47155a2cf40db83d7080e0cb44ff826f17661cf43e087c30ffe19dc9528b42865b04b41d88f231676381c0db832d1bf6121e7918b3b053701243ff8056836f0cc4197909307a601a4097810e80173c8c59d800b158e06dc7038b08836f002c563812d167a2d0430e802b2b2a2d1c1dc8f2316760ec455689dd126a2cfc5f78b43015257441708bc31c2a362c4b5896907e20fcc6e58c4b12aa366483f87cb072206dc9ac8adf00421b5a005c02b025a56545a08b4707622ab459e829b26a22eec4cc800b172a2c22005c12d167a00ac5a383b1155a3c8c59d800b16860a6c9a8893d17d22fbc59f8dc11a322b7c0f28397227d0a6e1d88aad025a250c59e400b825a2cf40158b4707720ec455689dd2ba21d047a8936f127a2eec6418953133225a45eb85011b3a39e49478ed10a0a0fdc16b852d04c2222c210825b001613da015c3b91e462cec1d88aad025a2cf43db8047094e1fd414a957512022b1c5958b41037e3d444a38c2d090e2c24a6684030fb2380c225829b15be00ac8578a9092bb17142e3886692871a5c58d493587622ab40968b3d0e9e27046b28ade89171d2c20844878ee60ec4556812d167a2d040548baa87632c6c59583b10b062cea1d8c935152239ec49a8a91280e2d0c1d8812d167a2d1c25c86b5167d0da689187ea842f0e8c358909b007e121cafc8216825b2cac09683691612200c78a8b3a873b50ec654436988c627741b48b4709162ab4b11894316861ab44ae839d2b162b1c4568fed15bd22b6810882f0fd6079439e9112873b250c5a186ad2c46122c5568369168e2cfc9fd87c3158e0e74456495d9fda563a4a1c463025a0da43b9880b00ae588a49cc29f0ba9216642c87ea926f2cac49ac58b163522b623189dd15be563c0f7882e8917429cb11436986d20a540ce812d0fea1edc0238fa5155a2c6c245933f1675122e25387b7008e02a43a2848b167d0da63db80471f4a263a096c93512723ee459f83691f4a04b21b4c937126a2c245a38fb9167e24e44a18a9106d210d43a287eb134a22c449f88ad155a351ca388ac69287250c7dc8b3e9287508c5568935161224e421a89dd03de04b45a3882f00922b1a096c65116122ab41b383390f6e011c253812d1cd2067414a828092732b7c75a8c8b04bd24dea468b42926b3a9cb11412d861210fc096492b876a21f40fb4921906a09823f9cc292c51095612b82550fe5246621f819c922b0214267491387be3f3a47fc429242123ae1d2919c9167104c78d489d913a1a44504489d956e19fc5b0472980be1ca414b8bdc8bf71fbc2364535876635b2234c6891551022e66a95d721da0042001c6810442188c3a2808b08d2352c001895712aa24fc4b48f5c88d31a044d289a7127e36e47ae42218c461d1499e87e9134a268c49f89550cb614d46e1408b8d021d1404585fb1a96000c4ac8955133225a43e589950efd000e34082a908d2055c1da887d071223f420887451b8652ec0018997133224fc6398db91a321ee43c0833d034208840fb40038f9a1f2c094827d0a0a167414f800309ed17ee34089a3134e312c4aa8db90f96370c3bf85050bf600f2045c4690d020aa43a289051212022c1d9889d0fd2360c41092d50872268c1108c4b12aa0b8c3e6827d297511a634082a90c461d143f589b7242231f49a389a51346269c2828535127e312c4aa8db91a321f34a5d87810efe17ec13e84690442135caa6408b8c4623ac1d981572422022c26442a98c46)))) (q (q (ReplayFast.packedGroup 6 0x37b45f7855f0eb60ab41598ab3161e244c572455f826a1afc0358139066e1ffc0248ded17de1dcc1c489650eba22c40ce92fd28da186c2c5897706122a1a035c33702722fbc00585b70ffe01246f687c7132e269483d8ee711920f5c1458c9f033a37cc035922324aa0f7c1f48c6b0e0e1d6c4e88866844f036c19b813917de1ffc024815d844e02142f5861702ba48e2113c0110bd256a206dc33702721ffc00585b70092020c06d873d214223244c88c1b0fd2176c5f68e070f2256a206dc3371b8e0cdc09c8bef001616dc3ff80491916020c04380db099e160494985db044d145637090f10f59127600885690bd210f2244c325114222a466f88250c6615da21dc4b50d2e33da211c7c725ce526a19bcc210271085603f826f28821b841658214857b07448b380778c9a029c03b42b9803a00642bb420595b62c845549227164504e609c803123f200c43e383370b06161c7438ca91519064e1028010827300c419b87c70272064c11894090fbd08c61c887c7147a32dc64586b72afe202a0c9c03102720cdc3e39155171608c40058193191612244058caf2b5908c62af8336827304e401887c728fa3ad4405805b1e9d064e3e38963032504e601883370f8e04e45c590a70fbd04e62c3813880630cdc78a8031066e1f1c15c86a30462250c91b42b9866e170415e89a318961f2c2ee88df0b42141c3e7828b0b46046c018862f057208c415e89a5127e24344d183370bba00c43e385c10aee160c91b8019214e2b6c5908b25155251843a280451f8108c601883370b821f1c3568583246e429c60893fb04610ae600e849d00a223a415c42bd866e177415e87e90b0648dc21d8b211d4e1d144008b24857b0cdc01886a30b0648dc608843a8573160c25d4211813a04640844031866e108c005803128ae0cdc2ee84630b8208444d289a31896237c3e587cf0b42168c283811b05163d342c189d516420d0430d88cb12ee092c18083f884230cdc2ee87e90422434c3a2946284230cdc4008ea7246d00c619b800b0bba108c2e08651006214543b982bd132e264460d88c30b4213a4108813528ae391c6508c030fda0ae42f885390d9a0ed44bb8cbb1035084640086a708ce1d7c77484eb0dbe1c5c75f8cef04222f647a742bd90021a9c3e588c90dd2119c3af84eb0f4e0af47d58211035e1b8a28ac5dd28c6160c4ea8b1f005a48dc55483af0d6900c62ee85c12b3612243f6842928c600c44c888c30b46160c07f8adb17362462244c9a31896518c018c5830061108e19b8f150846160c21dcadb14b22c12211c00b0b82268c62587cf0bba3d342c18ed5160a2c941f790e315860674acd87c70b82268c62587cf07ae160c0bc8b0507de161c5618a8d290206de1d481b6845b238411643c9a23219b433981af0e7a1da486495a52be10e8e0d7851c866f0cdc1d188012c090e9e4008f4a866f03bc1d3800b066e2d3c35693fb223d0e9e58587c716920e9c5a5800b0c360cdc5a7947d07520124a4093fb19522abc3c790e115c244ac1b38605033a06dc20381bd00fd0e9eacd83a3969e002c19bd11f07462b243e38773066e202c58585b7074e46fc5a48549140a2aba1d3c7c70ee6202c58589e128462abc3b6839d15c10e8e3e38773066e202c024947c866f51f407783a7132e2c7419b8c110d621374557433781de0e9c4cb890d1b960e8c2db8773163a1f1c8df8b4917261a3c37e85770c82029c8208c87036628f419b848901f90e9ea3e85b70f961bf45a48d9d169a1ba492d87050f9e3e2c55783a3163a27843e18ffb1d7a13745a589a50ef61fac1d38429033a3bac21143a787d2143a10fc3fb0b9a18d428a821f033a10bc3fa83a71586559c59183c91642188c4f989a31916395a1e4c7f52ace2c8c0ce842f2a8e2aa46b08fb9163d0e9e46983a71c7e2a121d3c7f519161fd43e088d3074e377c56e43a7874e0d743fa9567094e02a40ce842f11a61edc1848b991a3e26944d189a71356372c4588db9104e34ec00083c919d210ec06489371e0a54fc7ef891b28922cba48dcdcb08c640e44bb91e7034a0484441443b95322a3c81c8a9487931edc1ae819d094e1fd4ab380a9173226944588d3b0002269c6dc89a311be22f421783091a3e0e9c005846311a625dc0d2843b15322a3c5418f050d3a3844a9e8fdf079110ee0ce84a70fea559c0548b99134a22c41d3846329921a8c9d2835d033a129c3fa956701522e644d288b11a7603243db80010016268c1848f05074e25dc315849f134e36e446f88bd08c619dc351843b2a7e3f7c1e491408a2b0fec18a8514843f0fec253821e8c6b173423183fb11a6129c14a89012aee272c05486e90016246cb1f8a2d086a23ec10f8301086a1fac4d288a524ea18d45918a99126f162c5994635886a26944588d1d060226ac41388a51aa2269c6dc8dcb1836268c49b8b2f151e2c646b094d701be3f1434784f309de0fb431a493786023c147a088e10c3a18ac54a8b1f019212c444148fb959e325447d491b87f61fd44e58901052a0ee42e6893712361fd425389010152272c14a8463166a47dc9804937894e02a45928b23163e2eac8fb8aa892370fec4e585cd11a64bd43fa8901094e12d42c58a9915362f0c8fb8a828b9b0fec49b8e070a2b234c12f43c98dd2067433883c90d96095c2e685a70bca) (q (ReplayFast.packedGroup 6 0x38cc161c2c3223a1b9a108c0ff07f601ac598960d165a002c597821100fe423ca1b86e906e6268a108c73d0ebe300c37e8b34825f03fc1fd806b029a090c1fe8bcf2482424c1e983cd025e45120a6c0ff07f601ac7e98b070232108cb068ccf1346312c6848ac50f9e0f5c0a6959b042229440dbc1b7193d084608c91c301b505361fd806b160e34245628b2d1016012471640ff81fe01fa086c85305a5028678b8b0a80030c041af8ccf29da29e46bc89a5134600040d288a511be168c2d080a1029a129423d885f0422283c08440ff823209bc07f8bb5173a3914aff8133021a533439840ff852a002c07f85dd01dd03fe005826f20be13a46b3908f052a129ca1b89a311be28d42d480ff2586476c3b7825f2c22263a1cdc5290a361b8a1cbcf7d15810e461fd84a7113a21b45aa868515610dce6258e52856f268498d83d08233288c1fd806b02322c1c225805b1232097a08cca2307f601ac08c8a2d14560e4402b82b71a02496215bc11914460fec516806b056e28ac02b8b3507362aac1c88e9305c2270c7fd8dfb165e424c37e84f68233118c51183fb056e0e6c0358aab00163f4cb06839d158a0dcc6848991133a306c461882702320e5c0d992ef166a3b34597439d94460e6c9108391056e32dc6458ca90d5a1e643c7908f22d50e5e0358b07165a2aac2a483ef165e0e744d742b78736288c1fd806b15560adc1cb8a27145b01ac3ff8c8b145708745624a2780d62c645998b35298a015c376869d05c22a3c6a78f7b1c5625ac56283d719620e4473a832e872f118c51242b794460fec0358b33160e0adc1cb913f1fa658340f28e77166a302c037867723952896654911e8737288c1fd806b04860e6c7908e86873728941fd806b048643341cd92590d5645cc7f6803e944b0fec0358a272c1a2892513c3fb00d60874a048ac4944b38dc1fd806b04862c1c51286b11fa6202c6c494ef0e7a4ed47f481c91411289603583d707de470c5624a23852a1eea50fc303020a25dc9d64a1d8032006c1944a1ba28e0f3250bc5dd0015284e0ce8b00910713d427788828a9b06cc74542919cc21b94370845f0a9a0a42151c2f50545283e1f68322941706fc76983b10642049440c4a098a321b7a113c0d700fe38348c58d44813f027c1134a07871e33d4ab1957c940b31ac184808f000e13b211ac69b0469280e183847a93ff06fc15544c98cba198431284c893bf111452649dd8c8a2e624ebc38b06a5274e03f826f1acd273e137906a93971d143d98305060e37fc40b865a938701fc106826f130a0a42475c0a711d504b6048918e8017002c5a2812d1655197e40b865e938305ec49549bd871e31944d8d3e919d926b61f7882f0602483a4cac5410fe525fe4028be10fe5016617c8058849f357c7e280c9049d25e61808f0692db148caf040a58ffa30a4aea8491031e02924b1cc1d170525862268c4092871c0c433493785f20e7c248491b8e0e0a7a48ccc3519f63e745cd47afa0a20ecc3d749138c3626ec418431d8c760c743e6490785f258e2474cc2f0769234e63f830b0685232e313847a915301ac1fd486388a212523efc6e50dc249842a690c88b2f1d7c3d545398b761f7a211cadd00d62bb456d87c7043e160c57041199a12328c1f785970652168c2d08d89023214e4211481b8e4a3f7435081d92c3d1fd69a795548fbf24744cb8960829311ac0a484728f870e0434481ef0f722e8c69847c187e64a42285c7030a151ef60bf8472851f06441c783fd0896124c402828e8d9b0bdcaee46b78602218a35ac07511351ace0608bdc8d1f13bc2da85a08c6b0eac70d4633871615ac2b48ee51bc917c62af93b48b9b4ed492184a71f5e157e2c493b68a67486c70144b585f24d9a211cd091322230c3f6843907de1acc42e85a3042215941838108883b2a3c56e960d21490cde5df893f134e139c96c431787de265c4d28d090f9a09042de88b485bf10d44174241984a1dec1d9421d8bde0c540774139886a2b72073c2df22e901ae19b81391c0e002c035813900ae08741208997133226744868db9104e4bd49f3806b066e04e42db8423208233a415c85ef062e2a345928aa90dfa0b841bf8e151b9e277c3a6874b01ce12dc01e8905120e0ecc14f84392211039e1bf82e10b6e0ae42bb8d05015a039c2c984710baa00b218bc06b083a0c5a120c5b7066e01ac09c8057043a3b9c464939907ae090464f441d896a16dc03583370f8e1bf4347858b20f634144de94bd132e26644c890411b9624346dc8c1b150615dc6f58dff184a388c70a855d0a660ecc20882610162164a113c09b0689087619b8227043a1a8c159d3ff00fd0876035813900ae0872113c06b0272015c19b83911a01087603593e729be002c2db833700d6502410e80db033a1c841ef929f133a1d144138d8c81b7072410a406b82723a8c19b8dc701b60cdc09c87ff1bda2fbc67380491916089c2b585690022050c0358dcb0566107413d8dd723be342ca3d441d82720cdc5f7800b0ffe322c113856b01b615a400881430f7a01ac15988b10bd61e6c3e0835d0b6e01246f6819d1be64bf46ef8309083a375c86d441d86120d14063841d0b010ace03588b1066e04e45f7800b0b6e1ffc0248ded0f8e04d413d92fd0566268c625858b26fd0ace6f98c6b24aa067419b81390ffe) (ReplayFast.packedGroup 6 0x129c1fd806b1662129c1fd806b007200040ce8b07165a2aac7358c5f132e22c46f88a250845010e0008f4e8073087c0358039043a2b14820821f00d61f1c790940924b100e610f806b1456087c0358aab0002067458383df085e276418a8b1905362a3c1bf803900862cd428282e114821a74443846b11b2235c46d8cb1189636e46aa8c5f0a1606640e38877001616f41a04043843e01ac5558b0705362a3c1bf8001033a0f7c21789d92b363a8c5168b31165e108c00593951aca07bc4c688b10eb2393c46c89a50e0e30944064031835a09ca017c59104b50006021802f00da129c1fd813500d6000408c80311bae108c9da8b2b16662cc45558b2f180619fc41192bd165a252c7038d23158901b60368031005e000402181190142087ca23806b257902860368043015200c401780010232108c057806b07f60a5405040af966a2cc45558b2f160e38c469440a1a382002c0008031005e1f1c1c8829500da010c6eb81190846511c14085dd14f24dea036c02f000201b43fb888a80db00bc000805787f601ac92c4031805e00040188057043e08743e38ac514a2496202bc03104862c1c017800b165a01b40218b351c6202a45968b2f00022cc40058b190cfa015c56295c5052a0fea036c02f0086046421184a707f604d453e40578232108c1808b2f00022cc458c867d0086375c0548b35209238c47374031805e0464211806b07f6087c0ba94cd0086129c05482950002375c51c843511f652bc994402f80ae00bc1218fa5115100be0008043023201b4018802f014201ac1fd829504bd028603680af00ad01b602b800b0002010c08c8423043e31240358ea30cee2ccc5988aab166a0cdc6e040578016000402181190846015c036821f00d63a8c5998b31239e2aac59a93b528c20cdc411406d805e447a018c4a707f600c4b068b3316622aac58c930b0d16208202bc02f000204647d2897307f601ac5628b07043a0fbc20e402f80ae429c01783fb094e0a544c780c280af3a8c02b40479662473c5558b0729e22c62017d0a700d604640008b3126162aac58c800100d62cc43458043166658344104001805e01ac1fd84a7043e010c00087f708063ee40234001805e01ac10f80a1005e01ac1fd84a7043e01b408c8423008602a414a800b07721edc21a87eb134e36e451a80cb0b5a17740008396819700bc03583fb052a03ba036c02f00d60fec7d2802f00d60feca678043094e02a410f8a390d5600bc03583fb0232108c02184a70152087c21a87eb134a372ca32806b07f60a5408c842300160ee43db85ad0bba161c000909b150900be00580430232108c59980cb160e00bc1fd821f094e0a545968ac52c1a29644d38db900da3e94597861d14f101b659a80a9160e2aac7558b18805f1f1c0658b0700862ccc0058119084600bc5968fd32c1a296473b89a3166a312cacd8d09158900be5f781190846032c5838435005e010c59980a9166a1fac376806d134e2b146dc90411a9e2aaa017c0cb160e010c59989d90232108c0178ac501b618743bb40db81b600bc56287c701962c1c005811908462cbc7518b2d1fa63abc68440db8232108c0178ac501962c1c0218b33015201b459a402f805e4104555402f805e2b14acd8b350d3a2c62017cf1901962c1c08c842300862ccc4ec8b2f086a1db481088ad206a00ba065c0cb01b620043538ec7223d036e5f780cb8232108c1218aab00862ccc59a80af1006381c7dc8ac5165e0c047b940af96324124596824315562cd434e804301522ccc005960d1b521fa41fd89a717aa36e4a0140458fee200c1fd95c51659010e0228043015e032c351805717b64c1c12f40cb8ebe1c4c5049438815f010c08c80af01b6308402240af80860724022821f00d6496c5154043808a087c0358901015e010c92c821d0ffe37b456240438232108c022821f00d602bc1218b07086a276448086ab20822b1441781e522361cf427587eb166a268c6258042815f011410f806b165e04642118aab015e2cc40658b3501c2200c58384350a920d9c2828ac507ae06da070c045043e01ac5978aab023202bc59880cb166a1a4437e80e10ed21dac008938d01fe381c583806905c213da07fc011008a087c0358aab0232032c59a86910dfa24042118ac525de0d842a48cc3160e0f5c4b0818902ce125417e80631a4a445a070d38d008a087c0358119015e2cc406589010dc21cec5d98a1a81971d7c3ff86a72bbe19b4161866e815f011410f806b15562cbc08c8423120219449be87ff015e08745838ac51aca012439e8c9f04f6101c38b856b11e21eb40ae82bb073502be022821f00d624049be87ff165e12e4555867f02324c2c4ec842308c6381c5628ea725de2c641808361080a2a3c1fb83f5007203845fd8a691102032c5f485851ee9011608c842301fe0fec035814d08c6090c5558211008a2cbc097861b158a4bbc1808361187a10141fa822c808b084432880ff07f601ac0a68243015e011439e87450dc2423c59a826717fa076c766404581fe0fec035814d04860464108930b13b2002cb0687e9134a268c49f82150cee1ab433080451669085607f83fb00d6053412182110ca202bc08c82151822097a108c0ff07f601ac0a682431fa60464598960d04221a8c1e482d30e7a1da46c4896107ae32fa169c6a31b7a))) (q (q (ReplayFast.packedGroup 6 0x1dfc4b489550552259c60d87e90bc2428c4da94bb00ba09f44ae87d681031484040401f886a007a19fcbe9067d14161b2897883d711140f544339eca10ca27bc741175513ae2db915a8157201405544dd80c2364a26ac377173d12e609f915e896354dc07f44a78dde12c2243c01909a90236288808c88cf0e3c6724069abe201a2212c7fd2205108e1d287d4883b1a14ac4401d803a203a203c01b0f7d10169d4816087f7006c2cd419f8512067a1e9cfb101fd0f46a91819c879354bc0ce43b7a67204021d7d23f01450eb699b80fe87534cec50943a7a0a605821d1cb7901fd0e765c080f880e301c40d6439b85fa3a44560837d01222a2a1c8d5d71bc10e2674b83772b990e1e5608383150a3a4404882fc86e72b540978377162d0d860ae819d015210c4080435f8d021972000c0011f5d0cde00088e285fb00045bb42d3800222aa161c00111710af6000883483bf00040ef400f8002003a15dc0011fc10a6e0008df8852b000498842818002574a13dc0012a0909ce000881284bf00043ba425b8002286212ac0011451092e0009538847f0004a814231800253f2116c00126c1087e0009392843b0004974421780024c5a10ac00116e9084600091ec840b000490441fd800247620edc0012295072600090be836f000481241b580020eda0d6c001157106760008b5082eb00044fa416780022c520b0c00116d1057e0008aea82bb00045b6414d8002201a097c00116e104060008b2681ff000459b40f980022b4a070c0011539030e00086ba815300045b140a380022d6a050c0010d7901be0008b7280d7072c932405780023daa024c0d91955011e2d085a702a2028a022d06d2415010e1c48964807300044fa8b0116d2041c0818882801b0c246794001807200346e38039001a487c05080c307f6010c0358b2f0dfa01bc596800100ae2e2c86383870369010e05080c300de00340238039000202a41fd806b13b22cb402493fb042e19dc3518aab166208c4005960d0e8a06d402289a513461c0c49f81e9008501260508049001902a601c921f0019028688f806f8072381c006c00100de087c035800d0072200c0548c55245101be05480390002067405080a900de584488f406f801a0fec03580e0801b00345f780a8801b129c1fd806b158a02a401c806f00720004006819c81b740fc69a40a981b600e491b83af0152520c1d380f88153036c2f78039246e0ebc61380a90002067436b925881f302a4070c0012451036e0548b2d0072200c05480e11d4e036a070c21f0f8e00e440180010ee6015c5ff922881b702a4000819d043e2b141818039166a3a8c2338885165e31640fe40a980d6087c1fd96070071011e01c8001033a2c6403583fb043e129c592800b2bee011c56180a916421d1480093892c320532054c001033a011c58c806b043e0fec01c80a1a99e4002023c039163201ac90f83fa808716c446f8c4b000206747f98c150b460efc6978670801b0eb40064039808e00e4000819d2002010c05486b11f4a426c07040438002010c328800b0152011c86e80a10bba35c44d2815d12ed010e05093d500860284b0892368153011c3dd406d959e27ec55a40438072010c023c0db01f2011ca40806c808f03e49fd80db01fe040407c80c3007200040ce804719520812023c0db01fe19dc08080a901f2030c05080391952108c2c1804681ff19dc35880f9018602840af8561020202a4000819d025e108c07f8d8e82bf036c0808dd7001603e401c8001033a04bcafb824b0845046672c8b2481c30fec070806b28d1040607c80a1007200040ce800b0bba04040af80db0f8a496c0508001033a129c061816116621d1408c41618002028406d815f0f8a496c253800b0bba10944d188df134a22c448683a90b5a160c15e85a125fa13a490a8a0682bf00040ce80db0142002c2ee812f0846092c0aec8850b06434c0a6c61b163d04be01c823e82030fec7e9806b21c62c1a06dc0a10002036c25381010e7a02a409786ab01f21a8c1d48b8b1be6002c2ee8d71134622f40a68c8101822ea20a6c001033a108c18482512126580c1e2412f8e7a129c0548e4d0cde13341d1807e8203040435193fb01f104660978b348203036c25380a102020284000819d01f24fecb088b8b0cee108c5cc89a51346269c48688df1b72121c005812f0b5a0462097cb0716324cfc55541198bba160c2d1824b057216cc58f81070c96206207fce310b06396207cd237014103be36a82550da5036eacd80392442036c351959b07f60004050800b0b6217745db40dbab36036a070c3fb00d600e4000819d24de22da06dc03929c9028601c80a101ba53aa057c0051345028605780a1094e00e45498b0b00020674b088fa516962d2430d85c31b5a26944bb830926e208fc21140af8072010c01c8b2d0142129c0af8b0b155e0b8454989e1000206741d480af163a28f4217912727f63fec2118b4917260c241b381eb1ac22d3400580cb1b96243445889771c4634fc89e93430c3e0794063898501f203ec7fa80a702e205842bb84710b0216d446b86650a3a19c445e9526819723644d2812108e231ac6128934815f00e454980a1015e2c745a58aaf094e057c5858001033a1d146d689a509ba4fea057c0390142129c0af8b4b152608fc9eb40a180720fec0358b2c80db) (ReplayFast.packedGroup 6 0x201416181ad01fe05843e3810d02be1ba408a842b0152188c01580650ad611e42a986771872040418080f90b160ff407092f71f8610f22a9c56b100a1ec43d382f12b7e00442a98101087a18de2c580e08057045403182f70bb200ac23cc19104e500ae40293772bba1dc401580110f224b8c30a442b822a09d402b8147100a04d408686e90d4227bc0c4842b0d9a0192215c14700ae09d409a86e90d4227bc0c488051b463d9c81643c784ea015c402813502c205d4374873d00021a844f787a90f4e050c17b856b0c8a019408a88b4828f0b0c07f85b702c209d409a810d077205d43748167043a0d9c0a380010d86368c25483c7116a047e04a83f3132e11e4486811f0aed0f1e3ab8645044617944d44147843a059c2db86fb02be05d43748147210a1fac05483f3134a268c6d188b5121a22c446f8f390952216c2bb809f11063f2a161c275026a04340af805702c205d437486af058600043608c0d0d62335407c80110eee0f1c0b342c384ea04d435780ff0b6e043402b86e9058630343588cd500220f1c10e821721090f1e357880505f2062465395dc858709d409a86af01fe16dc08683b900ae058437480a9028e201417c8ca70ee20ffc97b8711031e54b20a3c6fb02be05d40b3821d210a1fac1f989a3116a216c023410d821a04bc11882c3028e077c509815f00ae058437483c70d4227bc21586290c561b0436486a1087e2e6407f81750dd226944d1890d117a0f2c1e2811b0f92191c45a84a908de131e04e85768857050c0ba87b512ee227c4d2842b087e0f2c1e2811b13ba22d21e3ca1302be10fc0b081df240202a213fc40f0ad610f20eac36301c104360ef8a1302be058408680a30576002c21f8977134a1ed444f86f70dea05d421583cb078a046c08289dd04c104363e3814700ae0b0c3b981df142603fc0af816102ea1ba4317800b087e131c0ea80e1032209fc1e384ff0a2614443f9842506ba0434364842b92ee2694215410d887e05d493f83cb020e04145cc89a5134624344588f491e7215dc1a2849f021909fe3748277051609fc70183c512fe22f42ed90e883ab284c0af814700ae10fc37482c30f8e002c317877303be03fc0b0817503aa0f1c13b828b04fe380c1e2962b117e03e445290aa83ab1ba402b81470586131c509815f087e03fc40281df09fe144c28887f31852380c0ea81ad06da2e644d2890d116215dc0718344898f1cf400086a121fd10ae3628b98878f19942dc8103055e22fc48e83cb0d96169a161c14700ae0a8c13a897d025d0abe7a489770c561b24363867111290a2645f89a5078d051e0ef8a1301fe057c0b0817502ce10ac0a380f905fa0f6414482a302ba18bc37886ef118240d468f89a5114a3d247a1817b0f190a260a382fd01f2057c5098167085605841448231025e18bc00288d7134604bc0b3815f02ea198c4f988a513590a260058a1302ce051c07c83d905fa057c21581df01fe05840ba86e90e620abc054862312ea0b0c50f850d12ee33044a588a1017622fc0fa81f31aea0f140d982890d8a1cfc37a8637090e098432d84c707651cfe66380a28e770a248fe83c70bc61bd41d9946a855f1cc410c8a1302ce051c07c83d905fa057c21581df02c205d4328873b1d524de44bb8cc11346228445f8d75078a0a2415786f5078d1cee5098167028e03e41ec815f0856077c0b082bb0d923f741e281b32a9222fa398ca1302ce051c07c83d902be10ac0ef8161035a17b439880a91fba06cc6ba88a11176554c9bc47318c464fba2f6c1ad1426059c1ec815f01460aec2f6414780ae051c118872b05450f1e1e383c5020a040c362825704c21fc42f183b2828f284c0b086e90e76051c7998731199206b20a3c15f1426059c21581df00ae17bc0b086e902ba1bc43779035134a268c4d588b11e92209c0a38c0d12ea02a20a3c15f1426059c21581df02ea06b41b382e1227a051a39dc15f1426059c21581df00ae17bc0b0817503ae06b41b3873b02ba1bc437782e1118240d468f89a51356079c4588f49104e051e94289b3024211c41ed826110d611bc06481468e77075c0d6816703be284c07f805702c21cc440d812f07be002c2db851b0d820a52398c15f02ce10ac054821f116226944f94711900a12d435782f90efa00fc3b882cb04911b9e1c7940d08cd1b5e019835a8d7b12f44c995128d77081caf546b18d4a1d9c17787ab236e191a356c3d707b2503c07c46ab835a1a9e3458100805f0ac401743cd89fe0f3479f46a387ae0fbc3f1812e8d231b6c4f943cd84a2450c1e6466d8de21bbc130466580a2257c38845b58cee1a842da45cd8b1604022dacdc101510cd6041803100d10cc6204906b18ca4fa41988335071a424a2d9d3e502bd16b612b8259001d166e49e8941020116160ce85830201026607c815f05fa02622a4c8df0b6514a646f852909ea1682294c8df11c2168c187867081a354ec06842a382c2057437580a284eb0584376815c83ab1abc17a95090f5209d40ea82a284eb0b1c13a404791be3ce44ba830d1106011a290c5b71896237c636451b99c23b9a1b3cb7b02be0d9c0d640f78756126409d80f68a13058405485cd0a11143618194168a171e042868786859342b41648e6285d31a0c4e540b5816a0ba2154d08f00fd000e376800280bb1a0c376873f0ac2)) (q (ReplayFast.packedGroup 6 0x8c402b802b019a1a8410782490532060c08682c70cd63c4c175c5eb0c210b1e37480f304621a840768672856f46dc6d141838dd2015c01580cd01e608c4350820f049215ac032818305321e5408685eb0c250a6635082490106378417d87ab0ad60b1a124d5d71bc243b400885692c421eaa107c0f329d208c20e4c085083e109c1169170828f0cac1aa40f381fe043437480570ff21f940158651019a03cc205829d08320a645098fdd01f2028c15d8137035a0724354824704920e6401f4137a782059a079c6e9021a015c3fc80cd0fca051c0b0802b07ae083c2b5810100ca450c67a81370276284c07c830301e60adc0d681b71a36028c163c4bd1b450ade1658e191dc23782079c101058e03cc1ab82b705970e6413940f3840e0d340798636858f0d6c1aa8207056f46340da420f8dd2043402b87f90056083c3d687b12bae199c789861502da4302107c6e900ae03343fc810d0fca051c10782ef24ba0042107c6e900ae03343fc810d005651fc17d8793230a083c307857f1fad051e04385690eca1eb43d382990d520bea086c02b00ae04342b481470eca021c7e18e8f0a9601fa0a3c057028e002c07f8e030ff2058408685690a5616ac06681670dd202a40008623056e17940808fc9142610bc16383d708320a6407c87b106063aa433b8977129622fc32d9203078a130c08385ac858f1ba402b81470ff21f7215bc62304ee05d40f082af9f92284a0f0c42f0fe2268c46f868f0a51051e02b810d0ad2033401586e9046207842f4814683c3021c3b286a12a1e1eac39482fa828f015c0b0802b019a043411880a90002051c30681010c4604bc37c86fb0a5616ac0b3817501fe04fc005897703c2162c0708091071e035c43c4289871e3a920f0c12f02ce4a7c07c82171a120c1c1828281210a26642f2843712b200bc00784f50db1051e2d58295001634940b3852b025e02142d586e9028e268c6258d0901f215a4042827301ae02447318581130e07820a3c17502ce04bc3748c2513e610a421b83b3116a04542ec852504e60244731810f056e193209fc997134a1a42086c057027e180430185db0b5603340b3802b02c205d4374800b1f8617ac8c2810d1c0609dc17587ad0e7a575c16382cb0152188c1ad835301ae0a2405186f5028d0a26101807e821b1ba48c280cd00560584118812f021a02a40008e49052a268cb1b82c72349051e0a38a13085e14a4874413f8b5603340b3805702c205d4374813f0462028c3fc800b0dea1bdc7e4872b0fba284c07c83d7085e0c0c157828883b3380c3fc807f0fba083414e9286827f00ac374813f03b20bdc4c98da285ef0044161c0d92471076601580571c061fe4374827301ae01fc0ec93ab236e461209fc02b0b56033409f8011021a000414a822d03b2086e06b8272840735242a781b483b30d6c104807e827f015c374802b019a04bc2d5816702c2020c06c813f03b2176429280a9025e05840008295045a0d6c1aa81e504061f3c4cb893f23a219dc0764203842e0e34488864c83b3050c2d5817503b104fe01580d90286015c066812f0b56059c0b08175027e076608a8183026622d40b78429045a284c1ef8645210904fe35087d90bb10436350808a819b03fc0ec8057100a03343098057032203a62e680e0819b015c23c805701d2380c17b802b019a07644028495297e3b92074c0cd00ae201401586e90462043410d86a113de3b940c492f309260e2c0c486a1100a0364706899301d2193a086c231019a015c402802b0dd210ac08687b10ee2182c431410d85f20f8a066c057005603346688231027e0f8c04883930d5e016401f8e8100c9033601581d900ae201437482c30906033404584530312036401a8615186a38342b580e90ef103362418057100a00ac374810d019a02441c982f9007e080c3b8410d88a211d43b840cd890600ac02b88050dd203343d387a90ad20bc42408015802a0042066c6e900ae00ac08683d72b7e0f1c17882cb08820334070837914250f1e0ec8057078e0042241c2c300ae00ac215c6af07c728f4813827286f306b40b080a90c460de2086c80501f20e2c319929513ae043448843c7900a1c3a1bcc0b906f21432161c1d900ae201411883e31851086e02b8569100a1ba43b285330f4e1a841184215884a26520ecc0570056076422882f1088209ca0eccfc300ad01664028058821b0bc416587ac819b0ffc89f84830a8101de4b08492808f03e4402815f05a60d8c35782f901c225344b08af48057002c08680ff02be015c2f7816102ea1ba4015812f008e059c16182a302ba087481a89a5121a033407c90910b56380c2e781d900ee4862066d0351356209c4d18f39134a22c445286ef0de20c0410a90991a3a23847828f41090e19b414f832508de21ac1fd821b019a0324aa842c3821a00ac09781479f92015a023c10d005604bc02b86e908061ff43ee402b81fe04341dc815f00ae05840ba86e9026a09d437d85b7058606b40a3802b116a216c1e3842b031227bc023442b80ae00ac0a3816102ea1bec13a815f021a0ee407f81350b6e0b0c0d688b510b60f1c374842b13de1f1c7b38273089e201421e856b0c2612e42ec442b82c2057c1dc85b7035a05d4023c0a903de011c4a586a71a310f1e0ba86a10b6a02a4023894a8057051c1e3827500ae) (ReplayFast.packedGroup 6 0xd749cb80831a0e019419b94870a460a5c4d182999896002c83d80fe852f3a346a5408385fa0d740b580f906c6038402e80831f86458408e426988522584509800513461fac792873d047902960b580f906c6038402e82d305fa0d7462b872f082e02943fe85d126ce0bb4008856f2201029638d805d014a534421488c102ba1ba4169819d0fd6269c6dc81011a6a1a0c11e40a58e360cdc17e816b01f20d8c0708c570316230420b872f02ba0b4c1ae80a5091e067416882690ac20402134c6e90f0a0a5c4cf4213830a354c06a82a1274605ba0a3c5230add017e17982a126cd01760a3810102d6051c07c83630426057402f86e905fa0174683871b025e285c2b081150a56118c134874d04921f2c4c8899b183624c4723817d0bfd09a66c382498b8203fa02ec05f0426051c0ae816b01f20d8c16982fd06ba0cdc4608249025e0174054826905a509260ae856101c21ba462b818b052e1fac4d38db91a6a19dc341824901510a5e39786e904360b443c28a172c35051e0a3805f875a017c030c589076d017e0ce805f0426341c4608c57025e0bf40b580f906c603840c886e905a60d74030806305e6086c4db83ad046f16dc00540619a0e0cdc62b812f04260bf40b580f906c603840c8815d00ca521c2b383ad0c22176c00585b71ced017e0ce82fd04260574374806100be08dc168897d0e720bf4169819d12fa04bc0b580f906c603840c885e904d202a43a28297085210fc50983ff197d0a5e3f589b7134e16ac6dc86110aae1e12134c6a5049313345c4423d841e02a211bc16b01f20d8c07082d305fa08dc3fe8239882e18d211bc06100be084c0ae86e90e7204bc1ae82fd02d6018407c836301c2064410d82d30bd208dc3b4820e846f064405481010d061d143f59385136d084e374816b05a60bf41ae82f90d5e1c943898213046e03e40ce83630156038211bc2d305fa0be40b5835d221a0d940558ac884270b4c3578147025e084c005421b885210fc24783ff1425084e6018cd50001083e8cc8209840201fa101c4d70cc1073e2f085df0fce1e1c14290430d6a02d20e4c8051852105c2018ca519a215ac23e9185063225fa0c1c3b70b120eb2043c083010e534a0b5c3b702be162456e415b85f210f42b5861301ee30a42ec41478b1e0eda090cfc30c2504363fe8e030c3103b63428681035901f618a837b00e100c60978b6516de0dcc638402b81fe00c4151805700fa00ac0b080ed043617a42c040ed82ba130426680a902021a0c47f86e901a6030c076827281a70244139407d805601f4069810d099d0056958801481a701f40188057005609d409788c1054605740b086e90202034c09080c30b160384076c0d701da0d6a090c02b00fa0436622827281a70244069897d02cd034e080805501521a0c23180d3134a36b4509807f03d2467c00880d90479034e23180e1114a24fc68c81e501e603e40698a1306b603640f4801081a71ab4aad407d806200ac13a812f118205840ae86ef054610a41168ee529a2284c0b3807d1e4e02a44f989a5114a034c04886ad01c203ccaad80f881e7075c1c68dfa81a702a44f989ab104e04040ae9499098a05d40d682e1018607f437380e106fe11c40908173108101f637484c11dca059c1168a130852057408094990152543c0d682e10d3a034c06c80d706a20d3c03f801101c242dc162837f01f206c41ec81b300f9034e2148ee5045a284c0ae84c102025264054950f02ce034c079866904e642b435e40f381da19ba069c10102ba06b434e82e109825264054864d0c8e06cc334835706ba01f41ec80f9071e2924070407d88d6236465888a52162374c07090ad01f100c608680570dd23814118805701e600ac00080cd00fa034c101803081a701f437480cd021a015c0b08e05025e1be437d80f3000202a40b3856901a6051c324864d0f1e14ac043862302ea03fc28c813f127e196c2608fc30aa9051e3748057019a043407981611c0a04bc37d86f901a60004054807f0366059c0cb81cd03a206b407c8217036e03fc295862302ea04fc452893f0652196c24384c30201034e054867700fe37a4355407d8dd2033408680570056381409780f30002034c29780318dd200ac07980a902c201f401840d3810e060a03ec5db002205b40b5835506b6079441086770c9208e4488403181e6015c015800102c202a408680cd02ce05d4374815b0ff204bc1018011041200c433b87a30d5e06b40e78a1301a603e416a807d236a0d6c00581e512660c5a069c0d304e501f60a381af00f9051e7898610806304bc3248031041e284c19a91b5053a051c0e4420f839e059a104c167045a0822101c7f9025e059c10184550413073c50942038ff2080c097415b81e6015c0158001021a033437487db025e056c0c1c1830407059c0e78a1303d301fc134927304123f5406b8202839f0f7c6d689a31896002c77380fe8307020c21484550fd6284c4d1800501f2229c03f415b8fb604bc0008161015205d400881430202056c214822d0fd6284c4d289a3000a24fc07c8cc9035a1a2c908875303d2205c188897482b70004054816702c2060c33b86af039e07941098d19035e2efc4d38dad14260f540ad8612839f3c4c30941838ee2192414b82fb046e073436b40f381e608c41078183039e01fa0c1c6e901e6))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc101810d0a2e159c0c891290bb63f0c176849724261422086c1910219080e27f815d0e8a1a0c0ba819d0ac23c944d289a3134e24fc45e8db91c260a14101800a847b060c080805100a6018416982fd03aa017602e819c8477060c080816b01f20c041d7823f1ab108e672582390c4a11ea11cce4b0cba196c0fa881684071a0c0828103020e0a7c19987491c9611ec31284c30cb5045e278847a80a3060c097815d02d603e4180817500a60b4c08b85ef00a21cf446087450e9a1d2c0548203075e1bf41548a13087e00141f2925f2326268c7288131132d0826104866e84071a9436f85190c8d01460288183025e002c2db80fe82fb2e143f485d50fd501460c1812f020205740b580f902ea0b4c10c82fd08c605f42ac855d00a20ebc11f86fd0f9626dc4cb8999088a111c6e58db900ea0ecc3c0889b05c6012c12a883a80a3014c16980510cee37a403f405183060574005855d0ab204bc0b580f9060205d416982030fd239dc14089a302c20fd41fb88df0472014469788fd0c11080e0c1815d001615742ac816b01f204bc0ba82d30bca08ec11c823d0406252c5df8c4b134e3e6c6e88b8512721faa11ec33d03ea26dc84284110e0a0fdc14f423b830604bc0ae816b05a60d7419b802b1b3a26dc4cb8999067a24fc6dc825f0f021a9411d417d830605ac07c812f00c20bf408b810102ba014c169835d02fa19dc341827b015208e419b802b1b3a26646dc878504770b4403f81cd0402091a11cc0a9025e4cb4509821b80fe073410093828427001c084417d832205d410c84630016084c0be89a3134e312c6dc90150f9d05f65c287e90bca178c0be42138fae00ac9968a1313a625820bec7d70e0a1c0c03a841111360a7c17183f70c5a1e1a091c0730bcd045e0c1816b01f2014c03082fd05a60d740ce8117142e0574080819d0ac204bc0ba8249024505c63a6848a8247048c2ff8c93125e24b43a6874b1896306c7cd87cb1c8e250a091ce850b8e23da08bc19d025e05c41fb8e850246045c4c888c30bf20a0439e88c10dbe13a42d2800a82e30674097815d02ea037423181710bea17842ef817d0e9a11144db87030e0a213a0b8c14d033a04040ae8171025e037423185fd1cee058410980a904361f3c14089910e9a1d2c60d8e4702f9086e1eb83e5092612645098961099a261411d8b8884271d1414087e907ae269c24c8db905a210c20eac7fd26ce1f941798e0282a3474419e87ea826305442088837020e164c4bb40538306014a06dc6390c821884143840680a7014c052c19d010f040402ec5830759014e05282fd05a60184029816b01f20c041ae805d075e0be4b1c9037100a2bd40c881010dd215043cf861907fe05b43cd8461010e02a430d867d1bb5029602e825481070be465287fb047101860b5910d03aa03e2029c05d075e1ba40b582d305fa060c07c815d020209ec03083370e66230415d805f00a606742b0808280c301740c1825500ba060c08083af01b6186c0548061014a0672030c05d030603e41d7816b05a60bf41ae806300c1045683d800a80c708244c2406180c204bc0c886bf02ba051c03193cd137200443b5929281b7017413d818302d603e418083af0dd2376a052c58301fd020eb178d3501b625ac4b48967037207046e58955183618e436a85010a6e352a030c19100c2017a031c6e904ee018c17982a1091e086c4b08a13000a0f9492f91931b7e268c7288997170a31ac0a888ed0b220972030c72300c1014e374874d170a268c4d389551b7234d43c0819d05a20a9c3fe8bd726ce014c0b0405f8322017c39940779906312c18e405f8ffa017c39b85230219018670187fd021a1374291806480bb0eb4030805d02d60b4c17e835d01f20c041b180e100ee0be439287350e4e1c4c097818b04360cdc07086e9010625845098005213e36fc4d189970fd61b3c4bb408383160be4374848f092e0f5c200878b0f9a394450989910bb636fc60d821304a21fac0088f1f000101de0b580f906c6038437482fd014a04bc041819d00ee062c11e4077814a020c0a6812f01f2017437482fd06ba04544d18c4b000a1f3450983d700ed04560528083029a0674097815d02d603e4180805d0dd20bf41ae8e47022a124c098843f1426100411ecd071182300c00541318262067208ac6e90852258481a87ed0fd631ac50981610bba1d341c2841107ca427c8c98dbf1a0e21844468997045204544528f3b064d04c650b87ec81070294097815d02d603e41b180e100ba1ba416982fd06ba0644041801105da08f44d18269091e10a4098426986ba0bf437480f9014a04bc0b5836301c2064402e808300220b4c176823d134605741348a13087e04c2134c0a50dd204bc81b835d05fa03e40b5836301c2064402e808300220b4c176823d1346057420083ff1a0e148c14b8336847b312c00287cd14260f5c226848e82631fac39e87450479020e0b580f906c6038417e8191014a04bc0ae830100ba1ba41698219028609a404183d70f9a265c4c888b118360a7438e8d0707fe04c4509843f1b7e1fb48288f2518d6176c1da816f10fa031c4e3834a853b0294374812f01060f5c3e6899118360a8481b816b01f20d8c07082fd0322057419b87391a96148c746408385fa0b4c0b5805d01f20d8c070815d014a04bc13481910dd2) (q (ReplayFast.packedGroup 6 0x6cc0eb8d15158508f63a08257160a45b4ab089a515b631cc3dc8273070208f212bd0230e8255842c4934b15ba269463982030f7108fe0488aaa8347046413d81690346059c0158a1301fe092c051842f142a33da0d1c1a304e609ec3dc8741047e1624582956104930e04123c23d15b508fe5978b071afe558411dcaab01222b720d1c9811836260c641916d0e8240d49239039269505a681d815c8233046401581610202057446081690016068c11d86830d3a02a412281ac847703e40b088c102ba0404015816702ea08ec11f896b12d2259c49f8c1b0fd6309421481d901520ba44ba41d980fe00d410681d91c1908fe460815d00561dfc6a781ad048a02a4080815d02c2230411f89a5127e135c6bd4245a34201fa11fc7eb085244cc139423b81f203fc0b38175008e08740af9035060226944d189a71356306c4ba8d1f114a22c479c8db9104e129c7a08d511e62353c61783328347068c0f0c6770565068e204810102ce068ca0781ad1a9e25ac4b38cb118361fac21483cf1cc64fa40708e7519d9068e0b3821d206a269c6dc8d4f035a550413941698232230407f815d02c200ac0b383b904f6092c05182bb19ee320c4b4953f02d203e467b8c8312d224f44a98c1b1bb60c140494169823205840ae80a3118200ac13d80ff049633dc49e895317ae094460d8d3d20d5046608c83a682b71f8c70185d100d104660b481190cee03448cf807e823340ec3a08169023217bc0f0858915862c140b995610f72360c56d8983131226044aa8db9177e306c81a8dff02b610a40ab8b210016188c4dd91d1048223841e681a31256241401e8c0883c31d044ec8b19160e2b14ab0817315ba1ee46c18983131226045df8c1b206a056c0ab8b31239e0ba4470416984f6046481d83b90e8205a42c48b05163e558427b8adb025a2aa20b4ce31165e2b1430e81730f722f144c18989130207040dc89551b72306c0494119a076002c08c840d02d210242f7874103c22c14ab08adb281e2aa41c08a1105c2175c6c18989130217946dc8c1b0a1630246ff853483c316243a08409160e558456e940f15560e0450882e1131226046dc8c1b0f0240d437484292122398c1e78e0327d24bb208cc27b20761d0411d8589160a2c7c08c956115b607841c0815182a208f60488aa884771d047188b2f160e558456e81e104070e041c181ff9556024454741e18c3a10243dc8bc5130206cc60d832f1a7a26f20adc07f234208340ad86750e7a1fac214964303b30d4c06b81b482b713342be815a82d3102433b80d11ad24ffc21181d7181a26c461f40939a9640d43a0809302ae05a20e5cafb15fa2a948e68ad683930c145014185820a10b20c1c6ff1a5505de33b8de901a105ce1bb839a82d7359c27e4169805e2f5a087c1af0fbd0186235846d02e60182034c26329aa01a4087415ba64e3832086c1cb021905465468383160904360ff908b06ae09140b482bf08b902961b38b7d02cd019e30d8747182501860bb874280bb17746c1403980ba00e40548e030e5a076202ec0390152380c39685cf0ff201743508c6e80bb019c01c80a90016380c39687f900c203fc0ef86bf0576337c450897712ae028c0af8a13005605d418a805d008e3d0c052873d2bae050c07740a58e5a1fe43d490ff05ea17b2033ce030e5a1fe4aba405d8cee1aa424681ac8073194402e81670e9e188c00580ff1c0609dc2d586bf005605d40338977117e255c36994bb09ea3f24509842f03c209642f2803880ef19f46ac40679c061cb43fc95751c06284c181806181f210643ee405d815209cc08087f90c46017461484b5035a06443a7868b00c21f9430c87250f4215a4051963113d616cc07c4061832210941ca83a102be35cc07c405d8322173c2a040399426058401586d504ae1b4c0ba80ef09e600e41ee8e1d001d014e2db90da808f0b4c17e805d05f205ac0c1805300c20d740238067025e01dc05480a5120e2bd408683af02a2475c2b5856907fe186c07c8429060247c407c8a13266a094427e86e282a32bd485087611dc217ac48a8580821b2bd4402807705f21abc3be942d01563b847e19238819b11143ad81f506d101de17c86a900ee3ba4af18ebf0b2d011e1ae82fd05a60184029805d008e01dc052c183014901de35482f90322241c4028af5221602acaeb8ee10bd6056a023c18302d603e400080471426021c02e818300a6018416982fd025e01dc0c881d503922bd203bc05d05fa060c09787fb14260b4c17c805300c20d7406684990922061403b40cd8306067402e82fd066e02a400080cd02d605d41eb800b0c4617748fe89a3117a25542a48e13020a03ba03bc7fb08ee11f423087e50ada4612023c18300ba0bf416982f906ba011c4a7812e808f060c00080a900ba0bf40668337020203e4029816b00ee028c08680470339043631183011d3e1fac19e82490f96312c4a591d109b631e203bc6230cfa01dc4a589a302a1021e00290fc80bb060c0ae805300c20b4c17e805100ba021c0ce81910ffa075461483ad040608f419b802b021a08ea11ed013097d080e17e83ad0da2060c02982d3066e00ac6d3823a821b46b46d3405d80a2060c08082fd021a1ff402e40878306021a086c18301520144080816b01f20c04029806105a60bf41ae823d07ae30a420a84031426) (ReplayFast.packedGroup 6 0x19e2388fa708d9018628581fe8077260c4c48981190625542b88db9183634e404940338812380c034807e802b046401d816702ba03fc00a871b00c202a43a2803327fa284c061842f1b5a26944d188a5117a019c07c830307b20a341e280e104a20244372815f0a3215346ba406780c200ec0ae80a90e8a059c0198a131b5a268c45e89a5121a10bc00a811927fa030c07f81d71d1612a428c80671fa216ac701857711d609ca033c71b0dca094450983d708320f1413881df025603ca019c119002a018438d80330e363a2c32380c300cb073403f40618232005401d815d02ce01849fe86a5035a0b840fe93fd0d4a06b438d80650a32050493686df0ed2004437282510e7a284c21783d708323f3c138815f00920d7483240658e36545403f406182ee019428c806080cb1c6c82f807e80c31c6c7458da712de26846b380610b9e13f2030c71b1d16369c4d08d6701f2059c0d682e103661a8c3d2807f02be4c9c0ec4015807603fc0ae810102ce046413d824b01460184214821d087210bc21b8a130fc2380c0a880f9002a02a43a280650dd209cc06b835b021e01fa032c61b1886377426284c3060a0c1c00740618076028c07f824b04f60574080816702ea0194054806101f2002c30d87450fd626944d389ab1b96243449f89771b72209c5f289e3060e0c6c0df80e50aed018601d80a300ca02a430d815d0e8a03fc125827b0202059c0ba81190132284c3f589a51356372c49f88271b9a2f940c189e312f6019c38081b303320794261897703be0c448568dfb08f603841ae833307ba018204cc409013242447018267052102663a286e9192a3732032c03b02ba059c08c86510196284c08880f907b2026400581fd043209cc031809102be011c03f81970402080c4508d75036606c41328e030fc60f641818e010ade36cc1288293078a019445f88bd031a22c44d186110af2291204cc03b0196284c0b3811101f20f641818651014603fc13d815d020205d408c86e90e462e746dd8e03035a002c1398063031a02440a3815f008e18446ee85db1f86188430f8d79054a080c25688a101660262088c0cb023209cc089814119ea106c2e7815b02221ae422c415b8bd21da427d85671d1d05063f18e030b9e01fc928826502d5044e3918b9d1c06106c060818d028247d451e80f502c6044a088c15b0ed63f0c008818701aa04440b7415b92da4a4c0c382ea8197046401d80a301fe092c13d815d0202059c0bb80f9002a057c02382730b16032c0ad81ad00fe0b840df826f0f4a0f5c148415b85521cf403f87eb04de056c10089a503620f5c0d98f8e81970c04005815d0bde1ba45ce818d03f606b41708f2d03d6372c06541fb8e46380c03181470c2217ac2984015844e07ec00a82a8844f08b43b484cd1e4d080e60d8ba118d637fc61288e9213105de20481770af601fc137959683f72ed465f40338a321b7c9368a6f20be00cc7e185510b0107a61b58dee82ef10244e1403ba05600ec217933b023205dc38d803b085207ec4e9807f03d2004472f89cf002a49820fdc435036b4b9456e4177807610bc81d811902ee0ea413d8435086e10e421481b504e6162458f820315b6262404880d71cc6316c5548e9106b62b0c17081bf1e6d06d656e823f130626244c087e1190632145df8c1b1c0605445628173036a0054b1241b5965e135458c89d904f62cc44428d4313c60ba40c184110766282c14f892b07da05ea00ac76b0ed200540088c45036a03646884177807610bc1d48119007610a439e962482a310241989563270d00ee81d811900761c6c0a887eb134a31cc13981fb0b12080c0bb807e84071ee490b824883f72c6434c87b9242e0e0411d41518e361cf436f86e10a3242f4745403b80760544823803b02a22fdc0fd41ff92121e1a0a8c27b0fd626946399217047e2b7201dd03b023200ec82381fb1302306c0d1815083f709ec2c492171afe091c13941518e9a1d2c3a2873d04f607fc10181fb070216240a841fb86720ed443e882d170616244c4898115e2316c63a81fb04e6163404880171aaa2aa2101c589044e2c820ffc74b0e9a0ed443e87450e7a07fc101836b25c9080e5c18589130626045788b2115b62e84184823c83ff07fc1ae8367008e10248a741ff8e961d341da887d0e8a1cf413d8b83130626044c58c831742209c2c489d516422b6cad98e03047a1ecc01284af210100ee13d8b19165e095c56e823f130626244c0898b190636e447a8c1b104e097c57981a304061d343a5874502e20ed441688ef03fe157437f81830966373c30f84cb007507fe4ec83db232e01840ff423f965e35fc11f827284bf1cf43a28b3115ba089e113827284b3046c2d34257963209ec1b59217130626044c58c1b1742209c12b8af306123ffc2ca8a0484af1d145988c83165e2c643a6874b0e7a09ecad981a31c060ed443e823d13b21ecc01284ab210108f61a188e118763a6c10c80a083473094005404380861d7208cc3a70232068c0b48741047a059c0808a131b5a26944d189a7114a36e412f86830d3a02a40d6825904ad097e509802b1a9e06b412b8259015225d4181809101e603e212cc6a52a1e00d416686ba84af284c0ef89750152095c0d981d701f2011c68942578d4a2f6a11ec23d0cee034434c8b0515e245b44d288a517b6))) (q (q (ReplayFast.packedGroup 6 0x36e45df8c1b00da06449a28d8302a2176c668861280db011c3dc89831906375c03680cf0b1a2a5c5418c63150d03ce5ac8ae916ce2d8455b93e515a1023e02f803b00de00343fe803301e6044409b8e5d00d9017e01d8dd700de003404780470f72260c089805f080643744704113811e011c01d806f2076044c036408f801a104c1cf808f1c06074c197408f91660032036c7b9023226042c68c1b15122a647718a8680770034368808f19d20504023903b0f72260460d803b022e4a2c0208ee3157900ee02387b913022e8460d89891b72260c6428c83001a1ff41dc84030016175c067858d007606440a889ed16ae2b3c5738ab50ae20c046ad81eb037e23841da887f00d905463a08d4b206a176c2148617092a155c1de403b95322a5401d8a84819f033c5974141801a1ff4139813787420644167408f801a1b4481d80ef008e044c86e8117023216342c48b1f1706260c4c0813718362e8463a808f15cd04de4c1898111c2306caf44119965e258c050411795f22afc57e868d00762e0a089c00d0772100c121858d00be2a54542868d170600ec54c405f801a017c0ea411195d22d9c5b08a81156d03ce0e58afe81df093400640cf96662b1412191ba81433eec5994033801a1ff401990ba80771bac01d406d8c3e11ea019c5d1006501a624f88530822033c35b40459a5e232c470403980fe08346a2866f0afa457405040158d060402006c00d00ae20f4006c015001a01140b380ff0072045c39580a301f20464054861b01e6284c18183d907861ed40d68c2d01220a340704039808a00540b08039001a3f2450982730e56024407c81ad00d2139405140698c3a04da022c01500da045c395800d022216340a080f3008a2c345878aef15820e6c545861b0cf60c0c0488aa7037e4de42ba4045802a003403681110b1205042c681170e56044c02280ef043205cc3dc8069012219ec54a4113802a003403681110b120504079800b022e1cac35f8773130626244c0898b190a22f45df8c1b104e30940a88a6d0ef610444468ac302e6044c2178162822732146038c830b1a2be433d861b012623840df8949102103be08980ee82c70c0c1ec82251a2905469448afb159a19e43f582ad26e5050600a811900d9044608b872b158a05cc59781111662221433d87b913063f247548af28223045c597872b158a2c1c08895db0b5e2bca036d02b002a01b40a08fc902c605442c493b7075236b44d18b2115863c0c1d3416b95f61a1c5784163802a01b40a08fc916624ed49a589a518e61cac56281731c4a1ee20a3c3810909050635087f90e4a0502077d50b0f7101b600680151f92054481580ef01a608ac9058983130222f460d806d16ae2be456592471b5a0f641818ea90d9e0f12036cc852a3e01b430e9379191103be5998b2f15e62b1458c861d02e61a4ca8e87b881930ab43f7400d802a032410e80ef022e057c39580f90602011c35f80ff02ce028c08c80a90c363f2450983d9001625dc3da8605001a323c50f88bf185a07d410283c51ba6041c06782291122215a077c0c9002a1fe40b080390776032415d81610056057c10e80ff02ce05d400a80f31426077c00588e119be1ed44bb88af1142227c4ab872b01f2011c1ec8f4324060614add80ef020e1d5427640c9802a03240a381178e561c543fc8fc91802045c70083ea828f40ac00a81470016032439580470d7e1dcc7e48df321ba058c0ad8ae32b722b920b1c047130212c43dc85892a0e2c820adcc1b1742043c92a92850686196432b8655067d051e00a80c902331c543af86e1022f1fe452a855b2b6d043e60d8ba1184a037e78386788193005408c80f31be603245738ae50c4627cc4d289770e564372064c01502b6043c08c800b01e637cc3fc80c913a22c1c5888aef161e1cacb0e830915021d3c31189752a4a2b041eb87b512ee33044d188a11e86287c190817b113e255c0fa873b01dd032600a815b021e1c9408c800b01e637cc2f7815121ba03243dc867701be16249db8d1f24aa269445289770ca61924a9a8afa81bf27645998af316622b149da922b07b23b7c06f8d1f134a23740818105020e07cc08b88388193260c4c080c9190a306c35792550c924d3477e90e6819337cc4c18981028e306c5d087b3184a4954635928506863c1c9a688e7140a06941da93a5019218a423d415b836a04646eb800b01e637cc0a8804721ba056c4e88b0716222c345778ac1161e4de43a7867b198224f445090eb1a72349c0fa8f430bc61794433415ba1ba011c6eb8df3028e12c42c487b90b1a044c57888e119be29e41ec88af134622842f185e50646495405984ec82a31cac00a41479306260460d925527224d3208cc0f31be600543fc81190e4a1a840a0d1311b450466005872b036a437402381190f7219dc0a08c850f7204ac2c488e1163e1874318840515f9050686e8047115e268c1a18c3124a904ae59786931631046686e80470ca21dcc4c08c1b17423ffc783867902322c34577930f158104661b586511306260460d8ba1184a04643d98f070cf218747f7411991c20c241d44113a2222b2a088c75f0e2a1fe476794dd1c061f948a1856b2bbe1aa428a410f8e56011a079cfc900290396598858d152d032e0b3809986ea06dc07080910359024e5528091151101a654b80911565) (ReplayFast.packedGroup 6 0x1bf45c1898318961f34094898118361a342eb80791daa16ec038871904c237fc61283b280e32e0c4c48c5b1b72260c641868d050e0b743208789046a1384518405185e2004201dc00d00760144108805101fe161401d827b0172002c0068051014603e407f803b02ba01c44cb890d1b9604bc37e85b7020209547b0831f0aed02e601d827b001a0144051812f0076057437e80ff01f205d407788d712d2268c05c8167042e2e5c6618997037207046e5890d020a37fc4238112820b04142e580bb02a215dc18384af093d02e600680ef134625a44578051014604bc01d815d0dfa03fc07c817500e2265c6e5890d031602e40af83011ffe2e140a88113020b0a7c21985c9096e02cc2bb40b980a2028c07f803b02ba03bc03889911176265c005800d020a04bc07c86fd031622946e588ed01710416006812f0dfa03e41fb80bb2af6096c1ac81ac8173003423189a312d217bc09786fd01f206540d683591426096c1f29051014e02e405980e1086645944358113018e060414d8443020a05620cac1bf1e5a21fc00e4071801a01c4097418b87ea07044924113882205c44628ed081df003402880a3025e00ec0ae86fd0531014641e8051165e2b1401d8b3507a6062c02380ef0225062e0068b39158a313458386fd13b217bc5c68b83130626244c08c831896237c0028d2318b6306c44c87cd15e60fdc1218aab25de3f9c76982ab0a060a7c13087b30c3e192c2eb841108420ec427c809d0bca16a2039c6db053e26ec462853b10f6189c60481f680c301cc821806080a3411c0068c890076062c02880d300f9062e01d827b0f72260c6258083207601c637e8114807700ec02b883d007701c407c803b008e09cc0658177a04e024451e413b801a04bc7d9863e8077003403880a3007602a430d80ff01f204bc0ba810104aa09cc33e813b02ce05dc180815f0122002c0d685b7032904ee05482730c3603e440281830a8a06b457a84b508522384457818b027603120c5d16510a2031c1a2815e83070c0c1808a1300b6057a0bbc00d01f204bc0b3821702ee316419141778ae6338468441638b922d7a0a8c3f70b9602ec2b24071807601c4597888516622b141398117001a2ce433d89d90f72260c4c48981189600145df8c1b1742226457989bb02a220c46ad8add00b6068c58341519ba2002a0a0c3f7189e049c2514071a08e00ec64495210106279c03887b904e6045e02380ef812201f2038c983131226040028bbf18362e8413985890752312c03d88992a42320c666861b137620c46ad8adb0122016c005807d00e22c12041c00d261901c62db87b911a2260c4c489810e12312c5df8c1b1376309404a88308077003401d80ff01f2028c097827304aa045c023815f060201c4090802b0576020a038c0a3022e057c0d68071014606b40df83010202050407782ba80e300340af812f02ea01c2077c00d02020c040d681bf02821a5c51e812f100a064411b800d0c3e1884097830101de06fc0a88f2d127a25144a38ba1104a30b42bb8923141a029c1eb8a1301ea4bdc06380d5210e00440f2898482a31c1c2438488828321944a04117801a04040978175012206b451e800b0d2e409c2db819502cd03be0df870907ea3752038c21d1052059a01dc00d04e603bc4ec8ac5165e2ce401d8b190d261ee44c189891302320c6258c851a46001462d8c1b174222645998af3024201c455592ef147a2b7408b8fe7197242d44ed8c671ab6029c58383d704c20ecc40281910a5603d497b919a81df00340778c89007616240908b29163e27545548695037e0f844c18c83189632142b8889900f63f9c43f8261003a25c2090c75f0d52082208bc50513fe2a8a077c00d04e632242c48b29163e0e9c09a861d1da62aa40488adb0602020e029800a807705cc023803b00f901c63af95db29ba01fc0f1820d270500ee40282f9072601c41c8403385f21aa467f400d801a01dc4be808300ee00ec0198140810701dc395803b801a01dc36880830076028c07c803319d20aec01d815d006606b40b08f51127a254c01588c117ae094401981ad1ea224f4246937902be045c5094083801a01dc368808301460aec07f80f9006606b403b82af037e4de42cd4083806637d40418fee81d3258400881890925020e03b8fc901d20e9c19c90dd00ee00341398191008e00cc30e9369037e020c5798a3d11c2337c45788a11abe325c19240e9806637d47f780771f920e9c139803301d201f49b440e980ee00340c887fd26d203a456e83952356109409040e9810616241818af0810706fc34a861d1add01de41e8056806700cc41e8057006700cc139800d0322020c1d5821480e306242298496806700ec07f8585001a25f403880ef007600343fe85d3014602a40b0802b006603fc080807701a6077a038c15100e2054400686d1007603fc01d8163012203a20b1c03b057600ac05180f902be0c04080827b1bb9054601d805681830e840c580c101f904de03e935e82330b2448890ac807301fc01c80492bdd045e006844b2909044e547837d1589044621f8a05173103ce2b081ce807700ec41e40cf95f22bcc6868af0811f164c31c403b807601c64be800c807700ec006806d81a60f8a02fd33300e100ee00686d1007601bc00687fd1bae490c02f808f008e03cc3dc89891302)) (q (ReplayFast.packedGroup 6 0x2d3c1e48ae118fa1ee418084450852260c4c489810282312c6dc8c1b1f3605f427f810b0a1505f614f878302f903d6048804701e905be1fa81c481eb086423180310b1e35a45908b250f721d1463e89891302360c6dc8c1b0bee073a06cc031008e03d406c8205027b075463e81e281eb011c0188acd157a2b440cd8abe81b300c406c85c315ee021c57040d9808e163c1338af0806300c4023807701ea03e406580d9006104ce02381770b7d03de1f48d5c81eb00c403b80c501b301b402340c582e60e1a02cc5b1165900c601d803100ee016413985eb0d42061c06a807f23422f6c51e81ab01ea444c062813d04c6184a02cc03b0d423354aeb801119fa3e34160803b0d42016439384bd1de5016601d86a1056e1eaa025c58d03e900c60058077007600c4025812f01f201640b3821701b21c4c0548175025e007c0af8085051a274c00840d9815205d40978161005600043118b95133226444ac8c1b29761d443698c251c9227cc15884f50b3a0ed40e48ce280cf2a843f4405980ee012c05480f9006200ec139818300b225d40b08713051a127422780f680b3252c45781010306016c02c815f035a2ee43458dc10852058407b8713051a1272028c0d908ae0d52025d36900a2002c033804b03aa2c3c5908ab307de1a7c62785b71661012e0338051001601dc13b82730bde037402585b70b320fbc627858908d1019e97d8051001601dc09981f903321a1c3dc89831302262c6428c1b104e29b4612824110d2225c14a81f9043217bc3b980dd012209240fd81f300ce0c047a0817e826709cc04881330b122754582801f15b504ce58c81330d0e390a0b2c1a308221444283885d1a05012e58389d915560fbc3448147189e260c4c0898b0b76321460d882714da309402581a282672c1c4ec884515b90146018807700a2113c13980f78bd6062440280d5087a184c0b7856b0266096a028c277006201dc01d8273100a064424e82f125ee4ddc1eb8ca70a8219dc4874031801601dc3b98051006204bc0ba80f90152284c181800507ca22bc46b89a301ee059c6d6842f02ca1d6c23580890482225c1728085043d03de0188a1301f2014403b8189100a04bc00288af060602a42f58273087a035413286130ad60be407b825a810b02142f582c280634da41d4803104ed014603b85ef030a03e40548a1300a20a1c07f4051807601dc00580f9025e001445783e5060602a407f85b704e60994357805084cb06b451e8ecb204e057a028c05102c200ac3118ce2830b06140fb81d503321a1c3dc89830b1209a20c2d369030a16ac03b826524ee313c018816a84cb16ac1d4830307ca159462780a704e64bec428868704c9091e3dc8d85189e26244c083e9177e306c931883e830b002c01d862f0ee60a4c0c289c503ee2b3455f8ac315821a1c21787b918f6260c4c0898b0fa616ec113cc4b1836209c1418096830b0a4c0058247040207540fc81c10406066418186870f72260c4c088bd1836089c0c2877b24c6041c14bc0450769091e1d4803184e64bec00289830f721a1c3448031048d0a4e9b4829304ed0a562ca81f4852701dc402803b075200141398983134606443dc86130cee176c02885f10fd10166402805907fe12d2146c7631df50a1e09780051346235c1f2830302ea059c0a8871f085e36b4423846d18d61d6c49a4283a10627cc42a428195de2bec0a38aa484ef020c0f940518e260142138c8b520fa0982134c1f3000a2bca133c00513061ee41e8858f164209960188ada84c71e54308425f8c8a3a241d94031800a22bc043865521710036006803084b700342ec4257801a0dca0dec00d0379093600682bc849700347954249801a539a11fc00d05fd08f60068294847700341404179801a05e211ac00d2b1908c60069592844f0034a804225801a08c2111c00d292508560069258842300341084205801a4922101c00d2489080600689f883ff00345b5414d801a05320fdc00d15d904be006812e83f3003458b41f7801a2b520fac00d153d07ce0068b3883c700345b741d5801a2d920e9c00d16a507360068b5c8397003455d41c1801a2c0a0dfc709123505260a487bc837717146c240178b1e005a0dcc67b0f72260460d8989177e29844c18fdb0c36320c62581b71316209c0dc891708721f4c22d8066837319ec30d89bb14c2244c03a83f31136422462741b78e121f34143863a836319ec3dc8981183626245df898303620fa46be41b1989617cc33d861b13763f6c418850f13ed0696a9087b880a3201485087a70f5215a402841a38f72260460d824104c20fcc6be4199801a2ca20bec17d0f0d065e38185bb1b0906565858ae1086a198a0aacc1b086a333c3f58c6b02aa13b20c5c43513590606006922e82b32c144228ada817f1aa437481350ebe442a025c04b03760b6c6cf832908e60c1c0bf884b017d03be61280ee820b20143038fc281df19146fe822281bf2e3437e8b831306312c3e681291302306c5c289891b721a342eb85bb01de0a7c06f8c25022503be5c685bb1706260460d8b85174226246dc898311be320c37e868d050e0a0c83f8bc50f021ecc30f8fff02260ed447c859310fa13e474d8343068e1f9c75840df8f7226045d08c1b1306320c14f871910f60c2421f90b91e0e234c0fc40b9887e3ffc06f4071971a) (ReplayFast.packedGroup 6 0x57bc25281430426210a003c0130062008c022803b001600a40808061035a0ee4317865102ba03e40ba812f11821d043a6874b01fe00f40af8301000e1f9c2f2817100ea054c4cb88b112ee0d0c0f388430012162c2764007860205442db874b0e9a1d0439e8521115e268c7ff817100ea21740a98997132225dc46185a30b42042425280071085018600980f9008a00a41ac815f06020864005803b0c5e00c409780b5043609d40b080610bc6179407f85b720f6014c4db89970c5218ac22288a5001e1044059887f10e605bc2b24061802602d4097806701fd017e39e8208805300ec0228031002603e40fe8a13025e001445786a50052057c0438c312171011600980ff0062057405480f900be01140d680ed0202002c030812f0b6e1d140ba830103de07ac0a88c391a3e1894313844700d2178c208800f02a602cc4cb890d127e15dc269866080d304bc2db874502ea1fa411d8067134a0fd4381893f04c210741d9406182be016c139404584e6086400980ff0062057405480f908c60374048818302be04040058683025e05443a281750b6e01142f185e500c226944d188a5116224fc4bb8c4b1a5e392c7c5907b00d20fec43f40618d061d145c28075076a104444d8153132e2664486893f1b7208e403080b300fb137c2bb4045825e16dc0a8874502ea1fa411d8067134a268c1fa8703114a25dc19983fb10fe011202fc01300620574054874501f204bc0fe8a13000a021c4d1815f01e61faa011c0570027004c13b4017888627da009c031107a005c049804701ea01f402f805b0046004c55f40f5802e00a401d4093a6d2002c06c80930062005c01d824501a21ee44c189811896321460d8ba11f36374400c81b5170a356c00d409b8b6e1ee42eb89831302242c6258c1b17420ae40a9809a816b1cf4107409b970a356c2084093802e20f401d803d84e6008e01481a88037175c0cb8866802f09dc00b801b159a0df408b8a96802f008c00b81330035008e00d803d00fa006c0118046807b006c1be837b00fa0364023835d0079018614280b50f0d00f63a28093000a268c3f5842918b9006e06c80170bde118c01880f500c227141ce8acd0f723e1c0018c7d130626244c08d831896237c6dc8bbf1836055c00581970bae006c55e89df082223e453a803d053e208c2de8625189e13e412c403d8f72260460d89df0766241444b841111f20ed44c48bbf032e36e44c188df0006053405a85bd0f0e313c01e811b0472169c00484f88037016c2df40198032006c669406181b2002c030809b15ca411418087b9032e175c0a089831302312c60d8ba11f362e146ad8f0a80c3005c07a800b01360ee406c85ef08c601845c38983189637447cd89811836321434081970e8a175c3f485e5030a0c044ef8c0510cd06165c38981183626245df8c5b1b722724551829f02fb233c0be406184322e1c4c18c4b1ba23e6c4c08c1b131236e43408197077217bc231874518fa175c3f485e5030a272441980610b12090a0c2cb871306312c7cd8981183626246dc8c850309048e63e86810e8a360c0ab8b871306312c7cd8981183626245df8db9190a3e2c03d81230602111460286dd137e05320c2c301180a0532091c9c902a6048a04dc0f50136016c072409b81ea016c00b803b06720ee431780d90bde118c3408b871306312c7cd8023001637440cb8b871302306c4c48bbf18b636e44c18c850d021d1463e877b1b06179441981f1056a0d7c3d98625180a0984466817d01362a0a0a9cf9b1f1601ec14f412382ae233c49381230891008e225802281eb03d406c8031073a1ee44e28abf00f2002a07ac0d9002e03d409b8983131226046258c85000a36e462d8bbf18362e847cd8c0715f62a94340800b1ba2065c14f818521ba2b5c0f78ba5210e054c3bd81eb082106163408197053e233c2f78463067205f6340874518fa360c2f28449103e07b4030825309b2198209bca11170e2aca07ac0d90432002c07a813721ba118c3408b87032e05044c189891302312c64280051b72306c7cd8c0715ae05363408745170a05f207ac0d901ea04de57d80051306042e82287b881eb31f4079c42900450366018903a81370d041998877038a55b423d4017a23e036400b80f303f607dc03e803b039600c40ea854713122efc0f18b7f03fe13441808981174207bc1a38ba502a6306c4c18c8501da074c100824b21462e1472588230822189424f809b1972030c77b401781b2037423180f305a600c48008017159227842e18b4b169e0f245708aaf2256360c2a38c7d060223cc0ab8989130211140a08bbf1836198429d859f032e1b7200bc2d30062005c7c3839d159a2b446c191c918fa262407a8980802f0b4c00b810b15ca2acc1808a110d3607ac0a0898111e6306c7238f3d1e161c0c0dd410b85a600c407685470e8a31f44c489811b0603d66dc8bbf1836177c2f087450b1e17dc40f81cf076a20cc0f788ef0991005e169803116c22ba455b85470d120c040f78ba5131226044798447088a316c5df8c1b0a760ed4173882d002e08ca079c0d9200204dc02d803101b24a349ec8c7d0852299206cc18108c602440188047043203647c3839d15922b345688d830f7231f44c489811b72306c0798ac281b3118c04880d90062053402383ab043203d44f085c31696)))) (q (q (ReplayFast.packedGroup 6 0x27cc63e861b13122efc4dd92631316209c4c1890b190607cc10090830016005c1208c7511c21044424895b0622127c38684af009a4d64481402382ee012a00fc01f00462d545868af913ca491c597952118fa1ee463d89831302262c3e985c9044d008e00f802313d22bec5879289166254841ef87b918f6260c4c0898b0fa617246258c1b104e17cc7f58dad108e248423540238cf61ee44c18c83199a004c00f861b0cf61ee44c48bbf1302306ca1289831906312c0db8ccd1fb62bbc0d1800a803f20f400f8b2f02ee158a00fd2fb0cf61ee44c18c83199a20f400980050c360e2c57981771bf606cc5f28af0802706c4005400d842a16240bc4009802e06c43bd8ae324d20c2421f90b9140a34bc1274007862a0016003800501f2059c0048099008d0026018800502ba001c0b380f902ea04bc0048651001a057c10e803b0602009c331862f114a22c40c588d711aa312c60d8b951a123e6c6ff8c6b1ffe1c0c0938866801b00ec018800502ba04bc003816701f2004c0d682e1001a235c80e8429000e0764004400d800a312c0064013800a03e409780092a1e00d4011873d0852284c05787ea800b001c062800500622b4400986991585004e018800515a2001c56087b91302306c6ff8983189607dc4e28ac5012a002c6128ee707e2006a002c2770052004c002800702e600ec31780090ca2007c34c8b1915b6275418084350089007e014801f001500a6009800507de001c0b9803b0c5e0024328803113e24b3457486630602009c16f88a5116205ec8ac8d1d013e2354071815480270364005803b001200c400f869b0d32004c0688023aa1e01546298034803f00141f7800702e61ee462789831302262c2de8c4b190a306c4138f9b143a211c00ccdff0035004e58c812d006258d2002c00700622c4c009800702e600c458987b91306312c583800515de002c11a8ee70f9636741eb86e91622001c00ad38d0521004e34c8b048013001c004812f02ea03e40b380a9003e002407c80070196002405480ff006205740978007042e059c00689971322267448688a5127e306c4138847002a00c4003815d0e8a059c6ff8339025e085c07c817501ce002c2db877b08220ed4009829f1e8202ec3d981c9093615da009c3b511de1c0ca4e8f7b13821322006c0ff025e001c0b380f908fe002a004c007001a0bf400485ef004600a400980410026003400382fd0052008c01d862f001217bc00c89e916622b949658301008b2114013858d114a22c4059818b1a3a055446a401987de001c17e87450d0244dc0738c7d0032360c6278983131210d421b85c90b96312c6428db9177e2724199829f0b3e2e5443a85d50cb630240cf89228083001c17e8031161e2b647af8b070d02021c04d812280330fbc00382fd0d0244dc0738c7d189e260c4c48981131610d46258bbf1836209c4e480190e062e52009c00d000e0bf40148023006227c40098c73007b35a43dc400d8062001c01e81d5049607cc006800704ae00c40f18c7d03f207dc89b8989177e176c21486810b1a07d406b835b1996160201ec007018a0ce401e8031000e27141ce8acd15822b447c38ac50f72039c63e8437130626244c08c4b1b722efc60d8f8b012a01ca01ec009000e036401e8137130626244c0898b18e6312c6dc8c1b104e3e6c02089e9161e2cc4559866307de211c7c5815305c21a6c36d8171262501064c18c4b1f36262c4138981183626245df8db9190a0ce42f787450d0231f402083ef1a122e5450e851300321b6c04a88c51376302402240418062001c4c18c4b1f36260460d8989177e316c6dc8041067217bc4e88aa7160e01ec0a9817d001500f606c810b01b2002401e809101c900f64c18c4b1f36262c4138981183626245df8c8504320ce42f7868118fa024401e83ef1a122e5450e851300321b6c04a89bb008b0fec491403d800e2c1c2c68a8a80330fbc4238dff0e8a1a040d180190a060b843e040198346140c0a087b3060a0d7c4dd892a8013001c004812f02ea03e40b380a90032007e00f815e803300c4004815d01521d140ce812f000e085c0b380f901fe161c2e080e11a1242144cc84291b7244cc1b082e103590026003838900120064014c0070062092409e4019800e0e2400480190047001c0188acd25e231f45684019800e002401883891ad21ee44c18c8518e600640ca858f02b1004e0038031259a198c5894009a23e004c0c08007071200c46b487b9131236e40048ac915a23e1c1cb4009800e0e240188d690f72260c4c48db9189631cc71e91b900461c0c382800913c22c2c2e18b1d165a30242ac870a801300c46b487b91306312c004805d00150026003803100123d7a011c00700622d3c5898ceb1669004e0038389006235a43dc89831302312c60d913308521fac12585c31ebe3e1c004cceb13f9001e1398031000e011c009809100b607f2003c01300c206b401483b9001600ec02280230062057407c8175025e118c080869d000e03fc2db949d001209d40b0806720f61f5c4db85e30bca26646dc9005251e0b5c2ea8833053e0c040a84009825e04040d6869d0b6e52741dc862f02ea00f40af830103d6054400485e30bca10440a9829f133236e480240098d7e16dc32880670fd21c0c38289a513460d041a4897711be148443085a30b42) (q (ReplayFast.packedGroup 6 0xa7a025c1771079000e13b8273107a012c035802725f640ec00183a680d700140eb819100e61c74326851f0a4a184403f8fc304d601aa039c005081e4272025c00d004f012c03d8005007e01cc00480270d721fd2039c04b00e601ee0048079a0560dac0da40738096002441e80d300c21fd2034c3811555018600282c91cc6021422e405983f20e040e54055801601640048de72b9a438c1c085dd155d012e13b8005107a2014004835d009600fc72e8191147a03ec06a849d05e2126424b83d7081e10a40408540809720f4004835d007e01248c78add06e22a3a024c00503222bd4483804902da1184207856b1a9a1502024c00504fe241a01fc06d1079009e002838d012200fc086807e8013002413b401f8d420acc0024011984a006a004c011004e00ec4c18c4b00121ba400f87ca807700143dc867701a200ce0eb8bda8013001401380110012303406887b90066002a01cd03b0dda0e9a019c983121600e42db82b9207601e41d44027800a002400880138d420aca008c011026a004c13d8d850f72007e01d800a8027004409a80130066235c4c189a30f7208ac00f8bc1004e09cc1d3883d0256025c06e8091001617bc2c489911be62b6c45d846b08da32343f580c91c2500ce09a8c8318961f346fb803307be2c145868b070c3a3432019caf90c3a033a013c01f07be2f02009c01108c600cc11587b91306312c641801304e608ac51e800b107a409c0134033800a00241cf86a905f220f402480332bca02ac01f4049800a201417c80090d520e7c0248005081e20f41398805032215ac9f186188093241c6198937007e062423e8192802704d4af988c90f9a04a457e8af90c3a4d64009401f95e21a4c57c40118022007c005827b0f72260c6259399007716dc01cc9d90095007e0058011007208ac3dc898318960ea400f898b104e260460d87730d7e0024328803b18be40aa01dc0170b6e08d43e4934b085e3fac235853f055a010a01cc121001100c660c95f280230024008803904f61ee44c18c4b001600c402a4039800a0e2c01c403184f61ee44c08ba11836002c35f803113022e8401d4031801219440348afe802300243b9800b0d7e00443748031024208ac3dc8d85130216dc60d8ba1009100c600280110e2e103c4518009071620f4402818f1bca34b4229879d01150046005800900e608ac008803107510126004865115e6018456e4011800a0024039875f071620f4402863302ee0f049258dfb2126077437180490a96004202cc5b700b101ce3af86a905f2335488595e329fd01a65748061861202e2025c04b15e501766748d8480ab2bcc86a907a807700ec03c8cd91abd012e03c8b348083040c2dc83dd016d00f6002809101861b9a01ac29f1055008e8d18004803f361404b82348027001c57c81b70e31002613b8013001600244f48afb16c201e401e40098026002c01a80090c5e007c020842f18fa27c46b480228083273457f868118fa065c07384370345007e57789d1162601e45c340138ee6002c01a80551be6004c57d8b0f15ca0f7c1848b310b6e3b9c28d929f132222ec08786cf18ed004e01a80551be6002c004805d00820f7c00f80130f72012c4c88ee715ba2ccc1849200803f001402e83df0ee618bc35f8cc5003e051c5518aab06123b9c0ad899080bb00145778ad906122e949008aa7198a2c42020c05d00aa2b5c020934d02d65582020c00500aa2b5c4e6805d006a37cc0058009198a0a04552804115e226045d287c30c86306c3d9830b061a0cfc3ad8c25102d0176002803500aa37cc0048aef15b20c245d28aa7198a47fc4d28c732ab21ee202ac005001600d4004805515f62c3c59885b718f619dc2c680690dce2a5a02ac00b006a002402a806100ba004c3dc81470cee01a496e8aab0b6e4a7a034c00503ae24ec359827280bb00140048035001601540308af300ba075c49d86af0d664772030caef13a22c4411a9559048d004e21789831302262c0098c4b1836209c04b8c5f0ef627cc00b92632106144ca454055800a1dcc0058035001218bc35f8713198a015402e801f0f72051c33b8aab0c92163408c8a82803f10bc1ef89831316004c62588271dce025c62f89d9003d01760058035139a2bcc1408aa50b6e260c4c08c730d12313c6c2890b18360fc41f9877b184a29b40d183850a72144443084c70211015657789d1154e08d43448c4f1b0a1ee41f383e9130626046398855183614e43bd801724c6041c1df82968097306c5d0925513e647fc32a934d03d22b9a011c42f004501160028191074203ea01ac035008a35a2023c14f156d01160028035001203c4020cef916421a7c559403b939201e4574403580160ea4004883d005200c613980278f72260460d801701ba009c0da4029800a0e2c0bb8d00804f26045d08c1b0222260a011cc7d0f7231ec4c189811316004c6258c1b104e025c4f9801fa106144c42a4013885e1f4a004c009003e07540e081cd03f6186c33d83092005002600f883d0bde004c5aa8af913ca2b8c0d289831302306c5d08009087e0c2460d8ba100463282009c01325f5008e7838c6b0045004e1d4867b0f72260c6418ccd0025008e7ff86dc803f007c0e681d50cf607cc0e0883d0f72260c641802303f2080c01382312271009e00381cd03aa19ec3dc89811836) (ReplayFast.packedGroup 6 0x3639e8bd88013113413680b68007000c13940078bca111c3f6400384ee004c00380030cee026c06840038022016400580030012004c0068b7d1b0a1ee42db82351306260459a8c4b18361f341f8801a8023004c6b48013000e00f40018009001a2df46c287b91302306c00585b700322cd2006c003000e002405d83d70f9a40ac4cb8c73242e06d2001c00d000e1ba400180130012028402c8b7d0076262c41380d1001640ec0088c4f07ae005401c401b80122c1c4ec801b15b900462db82350f922aac02d9196801b004c0068011007e011a008c0090026001c01e903b001a2df43dc8981183600442c48019960e2b746348b3080230024009883d000e00f400580dd001a2df40188c4f0f72262462d80351306242c15c898b104e237c14585ef009a1c0c00c804b07e60d24437805505b21ee44c08c1b0021012e004804a803300243dc898118362b641f98c25003101360098007007a18bc026403585162c1c4ec8b3515ba2aac59883f30e0600d46ab403180122df441e85ef002603742db85bb0b7a08d43e489d9166a2b7455583a3242e1c14170898b0692209c4378148801b000c00980070dd20194326851900fe417c01c40078026002c0068051000e01742db80311669001e028800d0012004c13d800700f23612003c00b002601bc004903b0432194400685b7046a276456e8b2f06d6001a037c00b001a0144009806f0012085411185b7019d006e61283f300350146009903b0dfa3fba00dcb850035003641e8013000600cc0468eeb01ae03140288c911f861604266800c819f36141b5823e80bb00240098b7d00b901c62758070800f001c06f400582320012060c0c10009032ea8a80048193503c00240c58592001205eccc5000902eeaa0800481730a3c00240b79eae001205ac0f1000902ce2338004815f398c00240aba7fe0012050cc0d0009027e00384068137149c0024099a882001204bd1770009024e85b8004811b42b4002408ba0ba0012043c00706250216510800481070e2c0024081865e001203dc007038d01ce00381c280e3001c05e406987fa0012031c1d10009017e1cf800480670e3c002402387420012009c277000a00cc0f080050066004c0058033004618bc3b9805f00122df43dc89811742306c4c48bbf009a2c1c4ec8aab16322b74598805b184a277c0f7913d17721ecc186865e809b1624026405f800a002c0018033004600241c782890e4e119c08c90ad1dd6014419792bf035e10a41eb8d6700be26944d18c7318961ee4773806880bf1fac2af922a80b704e45834023800a0e94011405582fe052c0a285a2809b001c3dc89811836260c46f8c4b121631cc00480dd00060ee42db82b920f63b9c145804b184a02540268c6b103a215429c85110a0e15dc7e5809d1d8901363dc8983189602544c08c1b184a41ec773828b0b6e242c15c88df00060ee421b92cb0ef60592025c0071306312c83d8ee7051616dc48582b91302306c46f8c7300060ee456c8b0f00b620244ef877b009a179420888c707f100ce13b8009006608ac02a8b7d0f72262c4138981183626245df8983189620f42f780030016017c6278d8511921ba4145804b0ebe0aa2025cfef19063334004902b25f63094025405f801203742db85bd046a16ec4ec8b2f15ba3ab4612834904c210d4667886f0fd605fc1964055907a00cc005805500b200141c7800308ce3bac06b82c9023201442148fc3065e16041eb90c5130e42145ec85f080ab001400486b900a9016e003828b00060ee45838b0f15b21c644ef877b1012049408d85e50aee169c046841080ab41b42db82350b7627645558b2f00d22cc44c68bb10345012e1f98912806709dc0058009009619dc5e09521006604ac2db858902422b6c09a843500be26da025c09104321dcc004807920561ee44c189811906312c60d8fef1d5a012c090813511920e9c7b285bd01de09c2025cfef0f72260c64192fb199a06e2019c005074a19dca908e19040e14f2004c00500060024250807e801309dc00280090096000c41e828f001640ec01885b70b1200cc5c68b1e8063001c4ec8aab165e00c4038404b8006090c04180090006090c00585b720761624025805b15b62c7ca6d8b23026a2e344db861d0676014a025c0050006090c00483fd0b1205e40318961197d00260048a3d000a000c1fe883d0322201402292f701aa1272004c00500060e841fe89071079000e004800300961fd45be805500b31ae400240558012000c025805916fa1fd4030805480d301a4583404b84e60024001809100f100fe34091508007396c0018009009600c42c4803395520dbc56d40319e122aaa013c005081e55f200bc005281a01fa001c277000a000c00b86a50065005e013827b0432118c1d4903b002e26944d189a71b96312c6dc800b006241ec2c486fd163d00c60038ff300622c6459786fd0f961f341f485bb01b6137c3bf87890e9a1e0a00bc027207600fc1d4801701420e9c2c48ee315b5005e013903b007e0ea482886bf00e616244ea8b1f15b61bf4184843f1732002c00b805320f605c431085931322223408388bb123d01ce001883d00c6009c81d803f075241442f789d9249a2b7459787ed0fd631ac18486fd0e7a002c00b817100e6265c4c8813111760f2c128851c80e717cc3e580f70b76))) (q (q (ReplayFast.packedGroup 6 0x224ca4e82290fce0f2a003c011048a000400180090036006400982190d7e028c005801f003a057c07f85b720f6265c4cc89911b9624346dc8c1b11862e14003810104f609547b08017022615dc310887311f2023c039804f09d500760088207130a007200fc0030012006c00c800b0146004c35f8a1301fe41ec4cb8991183622ec069815f03be10fc00f8b851732328463a800718d605c4098888d1c260f2c1f3825c803f002400c94291da900760088003045a025a009c0090032004400186e90dfa02840514011803e009400180090036006400e86e900ca193425487030e0a1bb4054810101fe00440098167043a1d143f589a51346243462588df012a09841998421109a002c2db858b00e215da012c003001202a4008815f035a07bc00980a501da059c10e874510b2150a00fc0090032000c07f8011002602a410e8745046e26da008c0090002000c00c801b01520404341801d0026059c3a280ff01ce00441dc802504ea0584110801f035a0b2c03280c901160f5c27f87cd049a04fc4c8893f183634643f581a1087200ba00fc0190002000c004802504ea03fc05487450026059ca5c89691896007a012c011003a01fc00080630156076c9c140118012006400180a90026059c07f8745003a284c00890ee8043000c0048e8302cd007e08a80188023000400c800304ea1ba400580110b6e08f200ec0010006084200bc0030032002405180ff04aa16dc68240138002000c0048019015208443a281010d06002c00e815f002e0584311801f010a004c0d6401f8006057c50981df087e480200bc00100060844080801f018609cc0118016803f000c07f8583033a01ac31b401d80060004108808301a6030c00b40139b8200c449f84e6801305a4000c001003e0064001800900260874000816702be03fc00585b70146040412a801d21ea1f2c4db85e30bca265c39e8dcb116200840b0843b19ee06b433b82088043000c000825502020024009815f014619443b986bf0242010c0d680a51cfe1a5c3d98638803b000c00c8013001200040b3815f0016028c37482250de61d7c09080a5003a178c2f282a900060064009800902ce057c07f800b0b6e000432887731426077c11e8c5f0086265c4588e7e803b000c00c802101fd002600180190012004c07f800b0b6e09cc0118077100a064412a801d014e15dc48689970fa20f5cb1c8493120e0bc451e939b093900760c8802301fa047451e849d15ea1134024400984e600640018225000201dc05f875f0dd20aa45098a3d0026057c00580ff008a002406a81e5093a261433a8037249645342b5892880270004002c05904e500060018019004a059c00580ff0b6e00741dc80050c5e02a4009816100560004311806720f626dc02985e50bc6265c4cc8429043a10d421b890d12b202bc1da83850daa1b4c07088e5034e13bc27a8087015a15dc2c584ba802700740098004804b000c00d8019001600a401580011806067405481610c46001405a81ad01fe16dc00e83b90c5e0404345803302be07bc61c8dc106160c344a589511216312c4aa88890fa21b54369827d09de13d440a802508de15dc447887109c609e403d822e8067020c05c801480530074034800500ee201401490a103121e5c232861680531c4c154401d800600640058005142603fc2db801d02ce00d462f80bd00ae265c0d688b1043e0184139401d8006001405a81ad001603fc50980a900ee00a40af8101147a000c0f786370013006440280230322011406380d521f6127445782f1189656ac24c400584e6000c00d8019007200240b380a90146186c03b801d035a19fc4c68bb101fe058c00585b7000a057c052821d1aca1cf4000875904aa00cc2f28411023e0a7a019c0190043333c29089a2800b000c0548033018a035c05780b3000a28f47e180fb0b0210a46298081031a13040de921102c10076001800902ce02a405182190122057c005801d0bca178c001801901fe028c30d810104aa19f406683b5082221d401092a920f5008600d80190e1206fc04a83f3132e146c6e5830b00e62f9200ec019000603fc2db809102be086430d8ccf21ea26944d187090e0e372c4bb8c4b00420c2c04a809f003a040433e863c8073000c00c801b0076038405180a90012059c01c81ad131a19fc509842f07be186c07f8163001616dc773823d21c626743ac85e5104e203201dc003007201dc2f78a130012028c06e80610032000c0b380a9035a2ec421783df02be029410f8d65115e22c43ac88bd11b217ec7094039800600e405480a300120864070800b0032006c00180ff02ce284c21783df0c36146c2db8ee706220c3c11e90e3132e26743ac875b0bca24344138041076a10440078875037e12bc09d857700e603ac04440398006006407f800902ce284c1ef80a90146186c04881df0a36002a01ac003003200ac00090ee8013000c07f80a9014601dc01a8039035a19fc080800902c200ac21d8273127a05dc5f48dc102bd00261398069020a00244028023087a15a4074403980d2201425a8272806b000c01a81ad142601dc05480a30c3601b40af81df087e07bc4708cc1115e0db487d80e1018e28f4022403580ee017c036804904e500c650087e88037000c0ba4019800604ba00ac09300fd004e389801180fe274c0658e4120bd) (ReplayFast.packedGroup 4 0x127c058807c8027001c000800300120064007800d000a057c460800b01fe16dc4db843f142608740088101010a06b434e907b133236e4802895900ce17942f180530daa0c2c01740118006003c00680190012002c05180ff20f6265c6e590390201003e00383a6801b001c00c8001000609d2003c0090022000c00c8007035a004c0b382e1001e0034005807f013209bc07f820d0416117c10e80a520c5003e00480190036000c5098007035a003c0af81df087e004c0b380a52152236446b88d51162312c60d8c6b1ffe1ebc07f401384e6001c51e800d0182341c0088077000e28f40068023008a030406a95ef004e01fc03180cb0102264c28c851f26421b8c1358fc2801f006400180111426001c0d6800f02ce10bc1ef800b01fe1c844ce882700420164070400f80ee020c006817700290036000801b0006006400480a30dfa001c67481ad0d7e004c1dc8101001600140af80ff04aa005c2db907b005a187c3108997133226442f185e5121a36e460d88c300fe15dc5c28113001e217447c80b11f9613ac274800d29390016002801080270004001801b0032002405186fd000e33a40d686bf142603fc0808255001616dc83d8017132e26443d9861f0c4200b42968dcb121a22ec2f185e51c463d842bb83b300ea003c04e80b104c2)) (q (ReplayFast.packedGroup 1 0x2c07f85b720f6019c4db8997133226442f185e5088a10fc10e890d1b72306c12f8411142600440428101035a1a7480287d71fbe098400986290c56) (ReplayFast.packedGroup 0 0x3800100060024007801b001a0064460800502be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h58 h59 h61 h63 h64 h100 h105 h107 h122 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3308,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z928,Z3942,Z928,Z928⟩,Z1510,Z2463⟩,⟨⟨(R u71 Z310 71),Z3508,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1069 6),Z4012,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1624,Z2652⟩,⟨⟨Z587,Z3680,Z587,Z587⟩,⟨(R u57 Z1220 57),Z4087,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1909 6),Z2766⟩,⟨⟨Z763,Z3858,Z763,Z763⟩,Z1393,(R (R (R u107 Z2221 107) u108 108) u123 123),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3333,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z956,(R Z3958 u106 106),Z956,Z956⟩,Z1530,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z379 1),Z3563,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z4032,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1653 1),Z2674⟩,⟨⟨(R u6 Z647 6),Z3742,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1291 u58 58),(R Z4107 u100 100),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1946 70),Z2787⟩,⟨⟨(R u1 Z804 1),Z3881,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1413,(R (R Z2297 u41 41) u61 61),Z2901⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3386,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z992,Z3976,Z992,Z992⟩,(R u63 Z1549 63),(R Z2567 u58 58)⟩,⟨⟨Z459,Z3595,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4050,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,Z2701⟩,⟨⟨Z682,Z3778,Z682,Z682⟩,⟨Z1339,(R Z4135 u109 109),Z1339,Z1339⟩,Z1979,(R u63 Z2808 63)⟩,⟨⟨Z863,Z3905,Z863,Z863⟩,Z1440,Z2341,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3446,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,(R Z3994 u106 106),Z1034,Z1034⟩,(R Z1586 u127 127),(R Z2619 u59 59)⟩,⟨⟨Z529,Z3629,Z529,Z529⟩,⟨Z1181,Z4069,Z1181,Z1181⟩,Z1812,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z721 71),Z3823,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1377,Z4154,Z1377,Z1377⟩,Z2028,Z2835⟩,⟨⟨Z896,Z3923,Z896,Z896⟩,Z1486,(R u63 Z2392 63),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3312 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,Z3946,Z935,Z935⟩,Z1514,Z2471⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3515,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z4018,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1629,Z2656⟩,⟨⟨(R Z601 u5 5),Z3696,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1229 57),(R Z4093 u109 109),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1918 6),Z2771⟩,⟨⟨Z775,Z3862,Z775,Z775⟩,Z1400,(R u44 Z2237 44),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3341,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z3964,Z969,Z969⟩,Z1534,(R u57 Z2505 57)⟩,⟨⟨Z422,Z3569,Z422,Z422⟩,⟨(R u7 Z1116 7),(R Z4036 u100 100),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1693,Z2680⟩,⟨⟨(R u6 Z653 6),Z3756,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1295 u58 58),(R Z4111 u100 100),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),Z2792⟩,⟨⟨(R u1 Z811 1),Z3885,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1417,(R (R Z2302 u41 41) u61 61),Z2907⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3412,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1000,Z3982,Z1000,Z1000⟩,Z1555,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z477,Z3602,Z477,Z477⟩,⟨(R u71 Z1153 71),Z4055,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1768 u43 43),Z2707⟩,⟨⟨(R u7 Z694 7),Z3784,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1347 u59 59),Z4140,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1994 71),Z2813⟩,⟨⟨Z872,Z3909,Z872,Z872⟩,(R Z1453 u61 61),Z2346,Z3178⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3469,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z4000,Z1041,Z1041⟩,Z1598,Z2630⟩,⟨⟨(R u44 Z542 44),Z3641,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1189,Z4073,Z1189,Z1189⟩,Z1852,Z2753⟩,⟨⟨(R u71 Z729 71),Z3827,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1381,Z4159,Z1381,Z1381⟩,Z2045,Z2844⟩,⟨⟨Z902,Z3927,Z902,Z902⟩,Z1491,(R u107 Z2413 107),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z3950,Z945,Z945⟩,Z1519,(R Z2483 u108 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3522,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),(R Z4023 u109 109),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1635,Z2660⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3713,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,⟨(R u57 Z1235 57),Z4097,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1924 6),Z2779⟩,⟨⟨Z784,Z3873,Z784,Z784⟩,Z1405,(R u44 Z2241 44),Z2891⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3373,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,Z3968,Z975,Z975⟩,Z1539,Z2545⟩,⟨⟨Z428,Z3575,Z428,Z428⟩,⟨(R u7 Z1124 7),Z4041,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1704,Z2688⟩,⟨⟨(R u70 Z667 70),Z3762,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4117 u106 106),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1967 7),Z2797⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3897,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1421,Z2332,Z2911⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3422,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z3986,Z1004,Z1004⟩,Z1565,Z2594⟩,⟨⟨(R Z498 u43 43),Z3610,(R Z498 u43 43),(R Z498 u43 43)⟩,⟨Z1163,Z4059,Z1163,Z1163⟩,Z1800,Z2719⟩,⟨⟨(R u7 Z701 7),Z3792,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1365,Z4144,Z1365,Z1365⟩,(R u71 Z2003 71),Z2818⟩,⟨⟨Z880,Z3913,Z880,Z880⟩,(R Z1478 u125 125),Z2371,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3488,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),Z4004,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1612 u64 64),(R Z2643 u113 113)⟩,⟨⟨Z564,Z3651,Z564,Z564⟩,⟨Z1198,(R Z4078 u100 100),Z1198,Z1198⟩,Z1863,Z2757⟩,⟨⟨Z739,Z3832,Z739,Z739⟩,⟨Z1385,Z4165,Z1385,Z1385⟩,(R u44 Z2128 44),(R Z2858 u127 127)⟩,⟨⟨Z911,Z3931,Z911,Z911⟩,Z1496,(R u44 Z2436 44),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3325,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z3954,Z951,Z951⟩,Z1525,(R Z2487 u108 108)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3546,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),Z4027,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1639,Z2664⟩,⟨⟨(R u6 Z638 6),Z3733,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1274,(R (R Z4102 u100 100) u106 106),Z1274,Z1274⟩,(R u70 Z1938 70),Z2783⟩,⟨⟨(R u1 Z795 1),Z3877,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1409,(R u44 (R Z2248 u43 43) 44),Z2896⟩⟩,⟨⟨⟨Z161,Z3380,Z161,Z161⟩,⟨Z979,Z3972,Z979,Z979⟩,(R u63 Z1544 63),(R Z2562 u58 58)⟩,⟨⟨Z437,Z3582,Z437,Z437⟩,⟨(R u7 Z1130 7),Z4045,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1715,(R Z2697 u100 100)⟩,⟨⟨(R u70 Z674 70),Z3771,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1322,(R Z4121 u106 106),Z1322,Z1322⟩,(R u7 Z1974 7),Z2803⟩,⟨⟨Z854,Z3901,Z854,Z854⟩,Z1428,Z2336,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3434,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1022,Z3990,Z1022,Z1022⟩,(R Z1582 u127 127),Z2613⟩,⟨⟨(R u107 Z519 107),Z3616,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1172,Z4064,Z1172,Z1172⟩,Z1806,(R Z2726 u61 61)⟩,⟨⟨Z709,Z3806,Z709,Z709⟩,⟨(R Z1373 u123 123),Z4149,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2017,(R u63 Z2823 63)⟩,⟨⟨Z889,(R Z3917 u106 106),Z889,Z889⟩,Z1482,(R (R Z2380 u106 106) u109 109),Z3204⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3498,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1060 6),Z4008,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1617,Z2648⟩,⟨⟨(R Z577 u108 108),Z3663,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1207,Z4083,Z1207,Z1207⟩,(R Z1875 u5 5),Z2761⟩,⟨⟨Z755,Z3839,Z755,Z755⟩,Z1389,(R u107 (R u105 Z2207 105) 107),Z2865⟩,⟨⟨Z921,Z3935,Z921,Z921⟩,Z1502,(R u44 Z2442 44),Z3304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3309,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z929,Z3943,Z929,Z929⟩,Z1511,Z2464⟩,⟨⟨(R u71 Z311 71),Z3509,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),Z4015,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1625,Z2653⟩,⟨⟨Z590,Z3684,Z590,Z590⟩,⟨(R u57 Z1223 57),Z4088,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1912 6),Z2767⟩,⟨⟨Z769,Z3859,Z769,Z769⟩,Z1394,(R u44 Z2234 44),Z2882⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3335,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z962,(R Z3961 u109 109),Z962,Z962⟩,Z1531,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z385 1),Z3564,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1105,Z4033,Z1105,Z1105⟩,(R u1 Z1656 1),Z2675⟩,⟨⟨(R u6 Z648 6),Z3746,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1292 u58 58),(R Z4108 u100 100),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1947 70),Z2788⟩,⟨⟨(R u1 Z806 1),Z3882,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1414,(R (R Z2299 u41 41) u61 61),Z2902⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3388,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z996,Z3979,Z996,Z996⟩,(R u63 Z1550 63),Z2580⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3596,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,⟨(R u71 Z1148 71),(R Z4051 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1749,Z2703⟩,⟨⟨Z686,Z3780,Z686,Z686⟩,⟨(R Z1344 u59 59),(R Z4136 u109 109),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1988 71),Z2810⟩,⟨⟨Z866,Z3906,Z866,Z866⟩,Z1442,Z2342,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3456,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,(R Z3997 u109 109),Z1035,Z1035⟩,Z1587,(R Z2620 u59 59)⟩,⟨⟨(R u44 Z531 44),Z3633,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1184,Z4070,Z1184,Z1184⟩,(R u44 Z1814 44),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3824,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1378,Z4155,Z1378,Z1378⟩,Z2033,Z2836⟩,⟨⟨Z897,Z3924,Z897,Z897⟩,Z1487,(R u63 Z2396 63),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3314 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z937,Z3947,Z937,Z937⟩,Z1516,Z2476⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3517,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z4019,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1630,Z2657⟩,⟨⟨(R Z602 u5 5),Z3708,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1231 57),Z4094,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1920 6),Z2776⟩,⟨⟨Z777,Z3864,Z777,Z777⟩,Z1402,(R u44 Z2238 44),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z3965,Z972,Z972⟩,Z1535,(R u57 Z2506 57)⟩,⟨⟨Z424,Z3570,Z424,Z424⟩,⟨(R u7 Z1118 7),(R Z4037 u106 106),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1696,Z2682⟩,⟨⟨Z656,Z3757,Z656,Z656⟩,⟨Z1306,(R (R Z4114 u106 106) u109 109),Z1306,Z1306⟩,Z1958,Z2793⟩,⟨⟨(R u65 Z821 65),Z3886,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1418,Z2329,Z2908⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3413,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,Z3983,Z1001,Z1001⟩,Z1561,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z480,Z3603,Z480,Z480⟩,⟨(R u71 Z1155 71),Z4056,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1772 u43 43),Z2710⟩,⟨⟨(R u7 Z695 7),Z3786,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1348 u59 59),Z4141,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1997 71),(R u63 Z2814 63)⟩,⟨⟨Z873,Z3910,Z873,Z873⟩,(R Z1454 u61 61),Z2348,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3470,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z4001,Z1043,Z1043⟩,(R Z1609 u64 64),Z2639⟩,⟨⟨(R u44 Z543 44),Z3642,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1193,Z4074,Z1193,Z1193⟩,Z1857,Z2754⟩,⟨⟨(R u71 Z730 71),Z3828,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1382,Z4160,Z1382,Z1382⟩,Z2051,Z2845⟩,⟨⟨Z903,Z3928,Z903,Z903⟩,Z1492,(R u107 Z2415 107),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3320,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z947,Z3951,Z947,Z947⟩,Z1520,(R Z2484 u108 108)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3524,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),Z4024,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1636,Z2661⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z3725,(R (R (R Z632 u69 69) u73 73) u109 109),(R (R (R Z632 u69 69) u73 73) u109 109)⟩,⟨Z1237,Z4098,Z1237,Z1237⟩,(R u6 Z1925 6),Z2780⟩,⟨⟨Z786,Z3874,Z786,Z786⟩,Z1406,(R u44 Z2242 44),Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3375,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z3969,Z976,Z976⟩,Z1540,Z2547⟩,⟨⟨Z431,Z3577,Z431,Z431⟩,⟨(R u7 Z1126 7),Z4042,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1705,Z2691⟩,⟨⟨(R u70 Z668 70),Z3763,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4118 u106 106),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1968 7),Z2800⟩,⟨⟨Z845,Z3898,Z845,Z845⟩,Z1422,Z2333,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3424,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1009,Z3987,Z1009,Z1009⟩,Z1566,Z2598⟩,⟨⟨Z506,Z3613,Z506,Z506⟩,⟨Z1164,Z4060,Z1164,Z1164⟩,(R u44 Z1801 44),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3801,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4145,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2004 71),Z2819⟩,⟨⟨Z882,Z3914,Z882,Z882⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2376 u106 106) u109 109),Z3198⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3489,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z4005,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1613 u64 64),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z574,Z3652,Z574,Z574⟩,⟨Z1200,(R Z4079 u106 106),Z1200,Z1200⟩,Z1866,Z2758⟩,⟨⟨Z745,Z3833,Z745,Z745⟩,Z1386,(R u44 Z2130 44),Z2859⟩,⟨⟨Z913,Z3932,Z913,Z913⟩,Z1497,Z2437,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3327,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z952,(R Z3955 u100 100),Z952,Z952⟩,Z1526,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z370 1),Z3550,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1099 70),Z4028,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1644 1),Z2665⟩,⟨⟨(R u6 Z641 6),Z3735,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1277,(R (R Z4104 u100 100) u109 109),Z1277,Z1277⟩,(R u70 Z1940 70),Z2784⟩,⟨⟨(R u1 Z798 1),Z3878,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1410,(R u44 Z2249 44),Z2897⟩⟩,⟨⟨⟨Z162,Z3382,Z162,Z162⟩,⟨Z984,Z3973,Z984,Z984⟩,Z1545,(R Z2563 u58 58)⟩,⟨⟨Z440,Z3589,Z440,Z440⟩,⟨(R u71 Z1139 71),Z4046,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1716,(R Z2698 u100 100)⟩,⟨⟨(R u70 Z676 70),Z3773,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1323,(R Z4132 u109 109),Z1323,Z1323⟩,(R u7 Z1976 7),Z2805⟩,⟨⟨Z856,Z3902,Z856,Z856⟩,Z1430,Z2337,Z3096⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3441,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1025 u5 5),(R Z3991 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1583 u127 127),(R Z2615 u59 59)⟩,⟨⟨(R Z521 u73 73),Z3617,(R Z521 u73 73),(R Z521 u73 73)⟩,⟨Z1174,(R Z4065 u100 100),Z1174,Z1174⟩,(R u44 Z1807 44),Z2729⟩,⟨⟨(R u71 Z714 71),Z3810,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4150,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2019,(R u63 Z2824 63)⟩,⟨⟨Z892,(R Z3918 u106 106),Z892,Z892⟩,Z1483,Z2382,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3500,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z4009,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1619,Z2649⟩,⟨⟨(R Z578 u108 108),Z3668,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1210,Z4084,Z1210,Z1210⟩,Z1881,Z2762⟩,⟨⟨Z758,Z3840,Z758,Z758⟩,Z1390,(R u107 (R u105 Z2209 105) 107),Z2871⟩,⟨⟨Z924,Z3936,Z924,Z924⟩,Z1505,(R u44 Z2446 44),Z3305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3310,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z931,Z3944,Z931,Z931⟩,Z1512,Z2465⟩,⟨⟨(R u71 Z312 71),Z3510,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1073 6),Z4016,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1627,Z2654⟩,⟨⟨Z596,Z3689,Z596,Z596⟩,⟨(R u57 Z1225 57),(R Z4090 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1914 6),Z2768⟩,⟨⟨Z771,Z3860,Z771,Z771⟩,Z1395,(R u44 Z2235 44),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3337,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z964,(R Z3962 u109 109),Z964,Z964⟩,Z1532,(R u57 Z2502 57)⟩,⟨⟨(R Z391 u41 41),Z3566,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1110,Z4034,Z1110,Z1110⟩,(R u1 Z1659 1),Z2677⟩,⟨⟨(R u6 Z650 6),Z3749,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1293 u58 58),(R Z4109 u100 100),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1949 70),Z2790⟩,⟨⟨(R u1 Z808 1),Z3883,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1415,(R Z2300 u61 61),Z2904⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3390,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z3980,Z998,Z998⟩,(R u63 Z1552 63),Z2586⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3598,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,⟨(R u71 Z1150 71),(R Z4052 u106 106),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1752,Z2704⟩,⟨⟨(R u7 Z688 7),Z3782,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1345 u59 59),(R Z4137 u109 109),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1991 71),(R u63 Z2811 63)⟩,⟨⟨Z868,Z3907,Z868,Z868⟩,(R Z1450 u61 61),Z2343,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3458,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,(R Z3998 u109 109),Z1037,Z1037⟩,Z1589,Z2626⟩,⟨⟨(R u44 Z534 44),Z3635,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1186,Z4071,Z1186,Z1186⟩,(R u44 Z1817 44),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3825,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1379,Z4156,Z1379,Z1379⟩,Z2034,Z2838⟩,⟨⟨Z898,Z3925,Z898,Z898⟩,Z1488,(R u63 Z2398 63),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3317,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z939,Z3948,Z939,Z939⟩,Z1517,Z2477⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3519,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1079,(R Z4020 u100 100),Z1079,Z1079⟩,Z1633,Z2658⟩,⟨⟨Z609,Z3710,Z609,Z609⟩,⟨(R u57 Z1232 57),Z4095,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1921 6),Z2777⟩,⟨⟨Z778,Z3866,Z778,Z778⟩,Z1403,(R u44 Z2239 44),Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3353,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z3966,Z973,Z973⟩,Z1537,Z2511⟩,⟨⟨Z425,Z3572,Z425,Z425⟩,⟨(R u7 Z1120 7),(R Z4039 u109 109),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1699,Z2684⟩,⟨⟨(R u70 Z661 70),Z3758,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1312,(R Z4115 u106 106),Z1312,Z1312⟩,(R u7 Z1962 7),Z2794⟩,⟨⟨(R u65 Z824 65),Z3895,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1419,Z2330,Z2909⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3415,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,Z3984,Z1002,Z1002⟩,Z1562,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z486,Z3606,Z486,Z486⟩,⟨(R u71 Z1156 71),Z4057,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u107 Z1789 107),Z2712⟩,⟨⟨(R u7 Z697 7),Z3787,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1353,Z4142,Z1353,Z1353⟩,(R u71 Z2000 71),(R u63 Z2815 63)⟩,⟨⟨Z875,Z3911,Z875,Z875⟩,(R (R Z1476 u89 89) u125 125),Z2351,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3471,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1045,Z4002,Z1045,Z1045⟩,(R Z1610 u64 64),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z548,Z3644,Z548,Z548⟩,⟨Z1194,Z4075,Z1194,Z1194⟩,Z1858,Z2755⟩,⟨⟨(R u71 Z732 71),Z3829,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1383,Z4162,Z1383,Z1383⟩,(R Z2059 u100 100),(R Z2856 u127 127)⟩,⟨⟨Z905,Z3929,Z905,Z905⟩,Z1493,(R (R Z2432 u109 109) u127 127),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨Z949,Z3952,Z949,Z949⟩,Z1522,Z2485⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3534,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),Z4025,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1637,Z2662⟩,⟨⟨Z633,Z3729,Z633,Z633⟩,⟨Z1269,Z4099,Z1269,Z1269⟩,Z1926,Z2781⟩,⟨⟨Z789,Z3875,Z789,Z789⟩,Z1407,(R u44 Z2243 44),Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3376,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z3970,Z977,Z977⟩,(R u63 Z1541 63),Z2548⟩,⟨⟨Z433,Z3579,Z433,Z433⟩,⟨(R u7 Z1127 7),Z4043,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1707,(R Z2694 u100 100)⟩,⟨⟨(R u70 Z670 70),Z3765,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4119 u106 106),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1971 7),Z2801⟩,⟨⟨Z847,Z3899,Z847,Z847⟩,Z1423,Z2334,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3425,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1013,Z3988,Z1013,Z1013⟩,Z1571,Z2601⟩,⟨⟨(R u107 Z507 107),Z3614,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1168,Z4061,Z1168,Z1168⟩,Z1803,(R Z2722 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3803,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4147,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2005,(R u63 Z2820 63)⟩,⟨⟨Z884,(R Z3915 u100 100),Z884,Z884⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2377 u106 106) u109 109),Z3199⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3491,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1056 u69 69),Z4006,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1615,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z575 u108 108),Z3656,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1202,(R Z4081 u109 109),Z1202,Z1202⟩,Z1869,Z2759⟩,⟨⟨Z749,Z3835,Z749,Z749⟩,Z1387,(R u44 Z2132 44),Z2860⟩,⟨⟨Z916,Z3933,Z916,Z916⟩,Z1499,Z2439,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3328,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z953,(R Z3956 u100 100),Z953,Z953⟩,Z1528,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z373 1),Z3551,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1100 70),Z4029,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1647 1),Z2666⟩,⟨⟨(R u6 Z642 6),Z3737,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1280,(R Z4105 u100 100),Z1280,Z1280⟩,(R u70 Z1941 70),Z2785⟩,⟨⟨(R u1 Z800 1),Z3879,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1411,Z2278,Z2898⟩⟩,⟨⟨⟨Z163,Z3384,Z163,Z163⟩,⟨Z986,Z3974,Z986,Z986⟩,Z1546,(R Z2565 u58 58)⟩,⟨⟨Z442,Z3591,Z442,Z442⟩,⟨(R u71 Z1142 71),Z4048,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R (R Z1741 u97 97) u100 100) u106 106),(R Z2699 u100 100)⟩,⟨⟨(R u70 Z677 70),Z3775,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1327,(R Z4133 u109 109),Z1327,Z1327⟩,(R u7 Z1977 7),Z2806⟩,⟨⟨Z858,Z3903,Z858,Z858⟩,Z1431,Z2339,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3443,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),(R Z3992 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1584 u127 127),(R Z2616 u59 59)⟩,⟨⟨Z527,Z3619,Z527,Z527⟩,⟨Z1176,(R Z4066 u106 106),Z1176,Z1176⟩,(R u44 Z1808 44),Z2730⟩,⟨⟨(R u71 Z717 71),Z3816,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1375,Z4151,Z1375,Z1375⟩,Z2023,Z2829⟩,⟨⟨Z894,(R Z3921 u109 109),Z894,Z894⟩,Z1484,(R u63 Z2385 63),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3501,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1065 6),Z4010,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1620,Z2650⟩,⟨⟨(R Z579 u108 108),Z3670,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1212,Z4085,Z1212,Z1212⟩,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2764⟩,⟨⟨Z760,Z3841,Z760,Z760⟩,Z1391,(R u107 (R u105 Z2211 105) 107),Z2875⟩,⟨⟨Z925,Z3939,Z925,Z925⟩,Z1508,(R u44 Z2448 44),Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3311 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,Z3945,Z933,Z933⟩,Z1513,Z2470⟩,⟨⟨(R u71 Z313 71),Z3512,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z4017,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1628,Z2655⟩,⟨⟨Z599,Z3690,Z599,Z599⟩,⟨(R u57 Z1226 57),(R Z4091 u106 106),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1915 6),Z2770⟩,⟨⟨Z772,Z3861,Z772,Z772⟩,Z1399,(R u44 Z2236 44),(R Z2884 u64 64)⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨Z966,Z3963,Z966,Z966⟩,Z1533,(R u57 Z2503 57)⟩,⟨⟨Z421,Z3568,Z421,Z421⟩,⟨(R u7 Z1113 7),Z4035,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1661 u41 41),Z2678⟩,⟨⟨(R u6 Z651 6),Z3752,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1294 u58 58),(R Z4110 u100 100),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1950 70),Z2791⟩,⟨⟨(R u1 Z809 1),Z3884,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1416,(R (R Z2301 u41 41) u61 61),Z2906⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3408,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,Z3981,Z999,Z999⟩,(R u63 Z1553 63),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z474,Z3599,Z474,Z474⟩,⟨(R u71 Z1152 71),(R Z4054 u109 109),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1758,Z2706⟩,⟨⟨(R u7 Z691 7),Z3783,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1346 u59 59),(R Z4138 u109 109),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1993 71),Z2812⟩,⟨⟨Z870,Z3908,Z870,Z870⟩,(R Z1451 u61 61),Z2345,Z3158⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3462,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z3999,Z1039,Z1039⟩,Z1592,Z2627⟩,⟨⟨(R u44 Z540 44),Z3639,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1187,Z4072,Z1187,Z1187⟩,Z1822,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3826,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1380,Z4158,Z1380,Z1380⟩,Z2039,Z2839⟩,⟨⟨Z900,Z3926,Z900,Z900⟩,Z1490,(R Z2404 u43 43),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,Z3949,Z942,Z942⟩,Z1518,(R Z2482 u108 108)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3521,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),(R Z4021 u106 106),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1634,Z2659⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3712,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,⟨(R u57 Z1234 57),Z4096,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),Z2778⟩,⟨⟨Z781,Z3868,Z781,Z781⟩,Z1404,(R u44 Z2240 44),Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3372,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,Z3967,Z974,Z974⟩,(R u63 Z1538 63),Z2541⟩,⟨⟨Z427,Z3574,Z427,Z427⟩,⟨(R u7 Z1122 7),Z4040,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1701,Z2686⟩,⟨⟨(R u70 Z664 70),Z3759,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4116 u106 106),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1965 7),Z2796⟩,⟨⟨(R u65 Z830 65),Z3896,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1420,Z2331,Z2910⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3417,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,Z3985,Z1003,Z1003⟩,Z1563,(R Z2593 u122 122)⟩,⟨⟨(R Z496 u43 43),Z3608,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1158,Z4058,Z1158,Z1158⟩,(R (R Z1795 u97 97) u100 100),Z2713⟩,⟨⟨(R u7 Z700 7),Z3789,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1354,Z4143,Z1354,Z1354⟩,(R u71 Z2002 71),(R u63 Z2817 63)⟩,⟨⟨Z878,Z3912,Z878,Z878⟩,(R (R Z1477 u89 89) u125 125),Z2369,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3472,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z4003,Z1048,Z1048⟩,(R Z1611 u64 64),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z559,Z3645,Z559,Z559⟩,⟨Z1196,Z4077,Z1196,Z1196⟩,Z1860,Z2756⟩,⟨⟨Z735,Z3830,Z735,Z735⟩,⟨Z1384,Z4163,Z1384,Z1384⟩,(R Z2060 u100 100),(R Z2857 u127 127)⟩,⟨⟨Z907,Z3930,Z907,Z907⟩,Z1494,Z2435,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3323,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z950,Z3953,Z950,Z950⟩,Z1523,(R Z2486 u108 108)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3545,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z4026,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1638,Z2663⟩,⟨⟨(R u6 Z635 6),Z3730,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1271,Z4100,Z1271,Z1271⟩,(R u70 Z1935 70),Z2782⟩,⟨⟨Z792,Z3876,Z792,Z792⟩,Z1408,(R u44 (R Z2247 u43 43) 44),Z2895⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3378,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z3971,Z978,Z978⟩,(R u63 Z1543 63),Z2554⟩,⟨⟨Z434,Z3581,Z434,Z434⟩,⟨(R u7 Z1129 7),Z4044,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1710,(R Z2696 u100 100)⟩,⟨⟨(R u70 Z673 70),Z3769,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1321 u122 122),(R Z4120 u106 106),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1973 7),Z2802⟩,⟨⟨Z849,Z3900,Z849,Z849⟩,Z1427,Z2335,Z3052⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3427,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z3989,Z1019,Z1019⟩,Z1572,Z2607⟩,⟨⟨(R u107 Z510 107),Z3615,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1170,Z4063,Z1170,Z1170⟩,(R u44 Z1804 44),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3805,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4148,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2011,(R u63 Z2821 63)⟩,⟨⟨Z886,(R Z3916 u100 100),Z886,Z886⟩,Z1481,(R (R Z2378 u106 106) u109 109),Z3200⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3495,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z4007,Z1057,Z1057⟩,Z1616,Z2647⟩,⟨⟨(R Z576 u108 108),Z3661,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1204,Z4082,Z1204,Z1204⟩,(R Z1874 u5 5),Z2760⟩,⟨⟨Z751,Z3837,Z751,Z751⟩,Z1388,(R (R Z2142 u41 41) u58 58),Z2863⟩,⟨⟨Z919,Z3934,Z919,Z919⟩,Z1500,(R u44 Z2440 44),Z3303⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3331,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z955,(R Z3957 u106 106),Z955,Z955⟩,Z1529,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z376 1),Z3559,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1102 70),Z4030,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1650 1),Z2667⟩,⟨⟨(R u6 Z644 6),Z3739,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1283,(R Z4106 u100 100),Z1283,Z1283⟩,(R u70 Z1944 70),Z2786⟩,⟨⟨(R u1 Z802 1),Z3880,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1412,Z2280,Z2899⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3385,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z987,Z3975,Z987,Z987⟩,(R u63 Z1547 63),(R Z2566 u58 58)⟩,⟨⟨Z443,Z3593,Z443,Z443⟩,⟨(R u71 Z1144 71),Z4049,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R (R Z1743 u97 97) u100 100) u106 106),Z2700⟩,⟨⟨(R u70 Z679 70),Z3776,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1336,(R Z4134 u109 109),Z1336,Z1336⟩,(R u7 Z1978 7),Z2807⟩,⟨⟨Z860,Z3904,Z860,Z860⟩,Z1434,Z2340,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3445,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1031,(R Z3993 u106 106),Z1031,Z1031⟩,(R Z1585 u127 127),(R Z2618 u59 59)⟩,⟨⟨Z528,Z3620,Z528,Z528⟩,⟨Z1178,(R Z4068 u109 109),Z1178,Z1178⟩,(R u44 Z1810 44),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3817,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1376,Z4153,Z1376,Z1376⟩,Z2025,Z2833⟩,⟨⟨Z895,(R Z3922 u109 109),Z895,Z895⟩,Z1485,(R u63 Z2390 63),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3505,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1067 6),Z4011,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1623,Z2651⟩,⟨⟨Z580,Z3671,Z580,Z580⟩,⟨Z1213,Z4086,Z1213,Z1213⟩,Z1905,Z2765⟩,⟨⟨Z761,Z3854,Z761,Z761⟩,Z1392,(R u107 Z2214 107),(R Z2880 u64 64)⟩,⟨⟨Z926,Z3941,Z926,Z926⟩,Z1509,(R Z2459 u64 64),Z3307⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
