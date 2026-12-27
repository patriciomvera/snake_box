import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 62129856897071) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 16912449541) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401697964) (lf 123709622493385)) (node (node (lf 1695889) (lf 1144050660230742198) (lf 1695889) (lf 1695889)) (node (lf 128104447402121) (lf 15436226662) (lf 128104447402121) (lf 128104447402121)) (lf 55530236715075) (lf 9298167940976811278492)) (node (node (lf 118207768879251) (lf 141303956250849) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 138550679928886) (lf 16040583343) (lf 16040583343)) (lf 128107668906183) (lf 123709622460577)) (node (node (lf 4093878293) (lf 3195205) (lf 4093878293) (lf 4093878293)) (node (lf 66524279021593) (lf 139653010145376) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 128108608659657))) (node (node (node (lf 172037) (lf 140203907735727) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 1572871) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117051) (lf 6376104027)) (node (node (lf 1712273) (lf 745531) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034107016) (lf 119856968712216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377182403) (lf 69825364418639)) (node (node (lf 252219172996694036) (lf 3350935) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 7084346957107568115856) (lf 14362869846) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1486237360290627659) (lf 130307766132933)) (node (node (lf 2214846487) (lf 3318163) (lf 2214846487) (lf 2214846487)) (lf 136902151184553) (lf 132506252353743) (lf 136904835670185))) (node (node (node (lf 1122313) (lf 132507192107241) (lf 1122313) (lf 1122313)) (node (lf 56628003266595) (lf 16107233392) (lf 56628003266595) (lf 56628003266595)) (lf 9371806279240076607646) (lf 51133398294605)) (node (node (lf 46732801155093) (lf 139104060407996) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094042157) (lf 123156577386536) (lf 4094042157) (lf 4094042157)) (lf 47834057990211) (lf 122610245099679)) (node (node (lf 119309428007061) (lf 3178773) (lf 119309428007061) (lf 119309428007061)) (node (lf 846777897163456660) (lf 136352864600136) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315529805) (lf 16040927463)) (node (node (lf 14966841503) (lf 1106053) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 121510599237829) (lf 15973564586))) (node (node (node (lf 9887797121271134814212) (lf 9445818464107210014928) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 12483436602) (lf 1384489) (lf 1384489)) (lf 141300197630113) (lf 123709890977949)) (node (node (lf 7822230218758660702340) (lf 140203773386943) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (lf 8486430125394151096454) (lf 436900847076114464)) (node (node (lf 120407194837147) (lf 3211559) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107859607) (lf 131955757547606) (lf 101717107859607) (lf 101717107859607)) (lf 1695823) (lf 62129454243881)) (node (node (lf 123708011454621) (lf 13422862408) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187757) (lf 14967054551) (lf 16980484325)))) (node (node (node (node (lf 1204357) (lf 69826438291503) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 1187847) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808193998979228) (lf 119311307448473)) (node (node (lf 1433759) (lf 17249018041) (lf 1433759) (lf 1433759)) (node (lf 101716168319113) (lf 16644186232) (lf 101716168319113) (lf 101716168319113)) (lf 46734412161093) (lf 53332690034775)) (node (node (lf 100615985488019) (lf 9482770506747171700960) (lf 100615985488019) (lf 100615985488019)) (node (lf 11215841098488869093392) (lf 116560715481146) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128107668906181) (lf 8302034753247350751392)) (node (node (lf 10537361557) (lf 3162439) (lf 10537361557) (lf 10537361557)) (node (lf 136901614297269) (lf 138553766936676) (lf 136901614297269) (lf 136901614297269)) (lf 62127843434569) (lf 132506789404841))) (node (node (node (lf 1220741) (lf 17114718415) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 14227767303) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117039) (lf 121510733373595)) (node (node (lf 10134659219) (lf 8389500989) (lf 10134659219) (lf 10134659219)) (node (lf 102816082665643) (lf 131951596797976) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 105785658223678075989245982)) (node (node (lf 88520954929301) (lf 3178765) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 15436611686) (lf 1482805) (lf 1482805)) (lf 13893214411) (lf 129757943210180)) (node (node (lf 6375596055) (lf 3342701) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433594024) (lf 132506252353737) (lf 9150634525732254580904))) (node (node (node (lf 79791760605864921497911300) (lf 141303419363561) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 16912539772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197744829) (lf 68725987057749)) (node (node (lf 86321931657363) (lf 8523735103) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315365933) (lf 136350717116456) (lf 7315365933) (lf 7315365933)) (lf 98531217785703672605851654) (lf 140202699579551)) (node (node (lf 7969714099905612644488) (lf 3211543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103366241058964) (lf 119860995244116) (lf 103366241058964) (lf 103366241058964)) (lf 3984911095072614334532) (lf 16040911047)) (node (node (lf 53328528793625) (lf 10200743941) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844155546) (lf 120960776315076) (lf 62129722662957))) (node (node (node (lf 1286277) (lf 9445818464106941382832) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750325284) (lf 13422960712) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9445602264933595480224) (lf 139103053766861)) (node (node (lf 47830433718291) (lf 141304359002337) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243495) (lf 139650057355316) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 141302345490653)) (node (node (lf 102815008776339) (lf 3178801) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282290327) (lf 123159932829786) (lf 12282290327) (lf 12282290327)) (lf 7449731143) (lf 66528037642341)) (node (node (lf 8265006124671624773776) (lf 14362386518) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399665309) (lf 14967038103) (lf 16980484269)))) (node (node (node (node (lf 1335431) (lf 16175194343) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 11274616839) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705591) (lf 136904298930329)) (node (node (lf 1187857) (lf 141303956185273) (lf 1187857) (lf 1187857)) (node (lf 128105521225897) (lf 17046839422) (lf 128105521225897) (lf 128105521225897)) (lf 97926090784102505085681668) (lf 53332690001999)) (node (node (lf 7896026202252887867526) (lf 9482761497348356702400) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132503030849709) (lf 125356808634426) (lf 132503030849709) (lf 132503030849709)) (lf 128107668906121) (lf 9445746396616225063072)) (node (node (lf 12684894365) (lf 3244363) (lf 12684894365) (lf 12684894365)) (node (lf 101717107875993) (lf 138553901154406) (lf 101717107875993) (lf 101717107875993)) (lf 62128917192781) (lf 132506789388489))) (node (node (node (lf 73735) (lf 62129856946257) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 14630469639) (lf 1368103) (lf 1368103)) (lf 140200551866551) (lf 999920078253801626)) (node (node (lf 1220629) (lf 141304224653533) (lf 1220629) (lf 1220629)) (node (lf 12550774955) (lf 98967321215016) (lf 12550774955) (lf 12550774955)) (lf 8412670172895966150788) (lf 123710025195679)) (node (node (lf 119307817394327) (lf 3293453) (lf 119307817394327) (lf 119307817394327)) (node (lf 32989107363876) (lf 17047224446) (lf 32989107363876) (lf 32989107363876)) (lf 120410416439491) (lf 129757741613220)) (node (node (lf 10805829783) (lf 3252619) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 8855446076609906933904) (lf 16040960171))) (node (node (node (lf 7379454313395251101828) (lf 132507191877809) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 10201735192) (lf 100617059377319) (lf 100617059377319)) (lf 106115691323553) (lf 68725718556749)) (node (node (lf 117108525670547) (lf 17249067247) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218155) (lf 102266661453876) (lf 15906218155) (lf 15906218155)) (lf 118211393167559) (lf 9371950412022486253726)) (node (node (lf 7969822190145161560200) (lf 3326235) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638441930775) (lf 131955623329876) (lf 34638441930775) (lf 34638441930775)) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 88521357631641) (lf 12080685108) (lf 88521357631641) (lf 88521357631641)) (lf 33539064504365) (lf 120960574849172) (lf 68726792429613))) (node (node (node (lf 1679533) (lf 2040023) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 14362484822) (lf 97318121824421) (lf 97318121824421)) (lf 4765294659) (lf 123709890928797)) (node (node (lf 30238650327059) (lf 141304358904001) (lf 30238650327059) (lf 30238650327059)) (node (lf 11879702695) (lf 116560447045686) (lf 11879702695) (lf 11879702695)) (lf 468418346611163144) (lf 123710025179297)) (node (node (lf 837756402579759250) (lf 3326257) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772813337) (lf 136354072559706) (lf 31339772813337) (lf 31339772813337)) (lf 14966989007) (lf 66527500738601)) (node (node (lf 23092294615075) (lf 15301640197) (lf 23092294615075) (lf 23092294615075)) (lf 106115557138605) (lf 119311441764553) (lf 139104396091597)))) (node (node (node (node (lf 1597603) (lf 140203907735783) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 12214255623) (lf 125905424130211) (lf 125905424130211)) (lf 11732696719070832476190) (lf 9150562459341049888920)) (node (node (lf 663569) (lf 1024091) (lf 663569) (lf 663569)) (node (lf 8560118009301034123428) (lf 102264782405656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111478853827) (lf 69825498701855)) (node (node (lf 18143619768341) (lf 3219847) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751766697) (lf 138550948364346) (lf 106114751766697) (lf 106114751766697)) (lf 8560262138234951729288) (lf 59380608049188)) (node (node (lf 14832607389) (lf 3244381) (lf 14832607389) (lf 14832607389)) (node (lf 101716973658265) (lf 139654083887216) (lf 101716973658265) (lf 101716973658265)) (lf 114912858317001) (lf 128108474212521))) (node (node (node (lf 1122439) (lf 508967238281003088) (lf 1122439) (lf 1122439)) (node (lf 30239724216359) (lf 15301927012) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751548590) (lf 53332555817045)) (node (node (lf 46731190509587) (lf 140754468831452) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550758563) (lf 109962437656616) (lf 12550758563) (lf 12550758563)) (lf 56629748359235) (lf 140202833862863)) (node (node (lf 101715631349909) (lf 3244303) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916265447589) (lf 123158724870216) (lf 103916265447589) (lf 103916265447589)) (lf 981897982156300482) (lf 60480119693382)) (node (node (lf 12819095707) (lf 3309947) (lf 12819095707) (lf 12819095707)) (lf 4228341803) (lf 6174711876) (lf 15973843114))) (node (node (node (lf 368645) (lf 141303419347153) (lf 368645) (lf 368645)) (node (lf 6715398561535624495238) (lf 12080783412) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557105825) (lf 105181121531399715726917660)) (node (node (lf 117110136316053) (lf 141304358756543) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992677) (lf 117659824472116) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 53332689952801)) (node (node (lf 10404224882845128286226) (lf 3277089) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 30790016876566) (lf 119861129461846) (lf 30790016876566) (lf 30790016876566)) (lf 14832738501) (lf 57731273498697)) (node (node (lf 123705863954585) (lf 12483338298) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810909) (lf 6308945990) (lf 16175177957))) (node (node (node (lf 647185) (lf 2089143) (lf 647185) (lf 647185)) (node (lf 101716705222823) (lf 15033573472) (lf 101716705222823) (lf 101716705222823)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 84022336846697872777953286) (lf 141304224751809) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 125356540198966) (lf 12819226795) (lf 12819226795)) (lf 128106595147973) (lf 141302345474265)) (node (node (lf 1286173) (lf 3277119) (lf 1286173) (lf 1286173)) (node (lf 66524279136281) (lf 126458870415456) (lf 66524279136281) (lf 66524279136281)) (lf 16040714443) (lf 62129453998121)) (node (node (lf 93469629776035) (lf 16107044869) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472861) (lf 136904298930391) (lf 9298240007367613317292))))) (node (node (node (node (node (lf 548883) (lf 69826572574799) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 16912523388) (lf 29140078338083) (lf 29140078338083)) (lf 9298023808194401697948) (lf 136904298930389)) (node (node (lf 1302663) (lf 2039929) (lf 1302663) (lf 1302663)) (node (lf 101716705222821) (lf 16107044881) (lf 101716705222821) (lf 101716705222821)) (lf 46734412128323) (lf 9298154428528259072156)) (node (node (lf 100615985504407) (lf 141303956250817) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 139650191573046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013061) (lf 141302345441441)) (node (node (lf 6241361941) (lf 3227973) (lf 6241361941) (lf 6241361941)) (node (lf 106115288719541) (lf 126459138850916) (lf 106115288719541) (lf 106115288719541)) (lf 1712209) (lf 128108608659625))) (node (node (node (lf 303109) (lf 17114718439) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 1572999) (lf 125905692598437) (lf 125905692598437)) (lf 106115691372719) (lf 423388948615217178)) (node (node (lf 1204243) (lf 1702429936700833850) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (lf 117111747322053) (lf 69825364418591)) (node (node (lf 252215324504653832) (lf 3178761) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 8855234388183685070992) (lf 14631305306) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1486237360290619458) (lf 130307766132901)) (node (node (lf 4228128799) (lf 3342687) (lf 4228128799) (lf 4228128799)) (lf 136902151184537) (lf 123709085556937) (lf 9150666052579048063176))) (node (node (node (lf 40134926082057) (lf 141303419363565) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540137507) (lf 16643981319) (lf 56628540137507) (lf 56628540137507)) (lf 106115691421881) (lf 68725718605909)) (node (node (lf 46732801187861) (lf 1153060608667254972) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315267629) (lf 125355600674856) (lf 7315267629) (lf 7315267629)) (lf 56630687883331) (lf 140202699612367)) (node (node (lf 101715631349897) (lf 3195157) (lf 101715631349897) (lf 101715631349897)) (node (lf 103366442524836) (lf 138551887888456) (lf 103366442524836) (lf 103366442524836)) (lf 6241755205) (lf 15638257863)) (node (node (lf 8191210140627843104918) (lf 1187845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 121510599237781) (lf 1941613))) (node (node (node (lf 1286289) (lf 9445818464107210014896) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 1572881) (lf 26940786663461) (lf 26940786663461)) (lf 7121298999747529801888) (lf 121510733455565)) (node (node (lf 7822230220957683957892) (lf 1153061708313116862) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719399) (lf 131953475846196) (lf 3288719399) (lf 3288719399)) (lf 8486466154191170060422) (lf 53332622835744)) (node (node (lf 102814874558611) (lf 3227943) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642742935) (lf 136353804124246) (lf 105015642742935) (lf 105015642742935)) (lf 5436465223) (lf 66527500755017)) (node (node (lf 123708011454617) (lf 14227767301) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187741) (lf 14564384919) (lf 15906676941)))) (node (node (node (node (lf 1335429) (lf 13503521126143398363182) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 1105937) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 136903762026649)) (node (node (lf 1695903) (lf 16712016089) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 16912449553) (lf 128105521160357) (lf 128105521160357)) (lf 55530505183301) (lf 53332690034767)) (node (node (lf 118208171532435) (lf 9482770506747171700928) (lf 118208171532435) (lf 118208171532435)) (node (lf 11216124826914795126800) (lf 117660227125306) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 119310502109321) (lf 9445746397716005191840)) (node (node (lf 12684861595) (lf 3211591) (lf 12684861595) (lf 12684861595)) (node (lf 106115288719529) (lf 139653278580836) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192783) (lf 136904835915977))) (node (node (node (lf 1351813) (lf 17114718383) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 14228185172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117023) (lf 122610245001371)) (node (node (lf 10403094675) (lf 8389369917) (lf 10403094675) (lf 10403094675)) (node (lf 11745468587) (lf 136349643374616) (lf 11745468587) (lf 11745468587)) (lf 7822338331541218279556) (lf 123710025195735)) (node (node (lf 84122774184073) (lf 3195149) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538930286629) (lf 16107700336) (lf 33538930286629) (lf 33538930286629)) (lf 120410282221763) (lf 129757943210148)) (node (node (lf 6375858207) (lf 3285391) (lf 6375858207) (lf 6375858207)) (lf 9150449853405433594008) (lf 8265082710607389065360) (lf 9150666052579047833768))) (node (node (node (lf 110512261243017) (lf 132507192074449) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 17046683655) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389105) (lf 53332555767837)) (node (node (lf 99516071190675) (lf 8523604031) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686315) (lf 138549740404776) (lf 11879686315) (lf 11879686315)) (lf 113812943986883) (lf 8265145767599913156766)) (node (node (lf 7969822190145161576596) (lf 3227927) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163456660) (lf 123159530176596) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432139) (lf 16040911015)) (node (node (lf 53328528777241) (lf 10201636888) (lf 53328528777241) (lf 53328528777241)) (lf 103366643761306) (lf 990910679573102740) (lf 68727060930637))) (node (node (node (lf 1679493) (lf 9445818463007429755056) (lf 1679493) (lf 1679493)) (node (lf 3837174991453258285064) (lf 14227767313) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 9445602264933327044768) (lf 139103053766813)) (node (node (lf 30238650343447) (lf 141304359002305) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468967) (lf 102266795671606) (lf 7449468967) (lf 7449468967)) (lf 44535120437257) (lf 123710025212065)) (node (node (lf 120407194820755) (lf 3211569) (lf 120407194820755) (lf 120407194820755)) (node (lf 855785096552431766) (lf 125358956118106) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449862223) (lf 62129454227529)) (node (node (lf 8265006124671624741008) (lf 14630469637) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100906021045) (lf 14430036119) (lf 139104396091621)))) (node (node (node (node (lf 1597575) (lf 17114734831) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 11275395112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216672815) (lf 136903761928345)) (node (node (lf 139273) (lf 141303956054201) (lf 139273) (lf 139273)) (node (lf 128104984289417) (lf 92369177608216) (lf 128104984289417) (lf 128104984289417)) (lf 97926681079912863791333380) (lf 69825498701911)) (node (node (lf 7896026205551489900678) (lf 3162371) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751783081) (lf 126456320278586) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769540) (lf 1876069)) (node (node (lf 14832378013) (lf 3342667) (lf 14832378013) (lf 14832378013)) (node (lf 106115288703145) (lf 139653412798566) (lf 106115288703145) (lf 106115288703145)) (lf 62128917192777) (lf 132506789388457))) (node (node (node (lf 188423) (lf 62129856946225) (lf 188423) (lf 188423)) (node (lf 25841275035683) (lf 14630838362) (lf 25841275035683) (lf 25841275035683)) (lf 140200551866543) (lf 120960977551514)) (node (node (lf 29138736029715) (lf 141304224653501) (lf 29138736029715) (lf 29138736029715)) (node (lf 102816082649251) (lf 100066832859176) (lf 102816082649251) (lf 102816082649251)) (lf 8412670172896167501956) (lf 123710025162959)) (node (node (lf 119307280507017) (lf 3326221) (lf 119307280507017) (lf 119307280507017)) (node (lf 32989107363860) (lf 116561655005256) (lf 32989107363860) (lf 32989107363860)) (lf 13893198019) (lf 1062977070777794724)) (node (node (lf 12819112095) (lf 3162491) (lf 12819112095) (lf 12819112095)) (lf 34638710399003) (lf 8855446076609772716176) (lf 15906463915))) (node (node (node (lf 237585) (lf 141303419347177) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 11274616849) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744817) (lf 68725718556701)) (node (node (lf 117110136283283) (lf 17249067231) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686309) (lf 12886376500) (lf 11879686309) (lf 11879686309)) (lf 127007486189767) (lf 1843297)) (node (node (lf 1269787) (lf 3178785) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 136353669906516) (lf 34638307581975) (lf 34638307581975)) (lf 14027432133) (lf 1908841)) (node (node (lf 106113677910173) (lf 12214255621) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 990910679573102740) (lf 13429734148748914294828))) (node (node (node (lf 918828892453732484) (lf 2039991) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 14630469649) (lf 101716168335525) (lf 101716168335525)) (lf 40686628405315) (lf 139103322218701)) (node (node (lf 47830836371475) (lf 141304358772929) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819243183) (lf 117659958689846) (lf 12819243183) (lf 12819243183)) (lf 468418346611146760) (lf 123710025113761)) (node (node (lf 981871590655615122) (lf 3277117) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136309) (lf 138553095848026) (lf 66524279136309) (lf 66524279136309)) (lf 16040730831) (lf 57731139051561)) (node (node (lf 11208532131) (lf 15301910628) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 136903762043093) (lf 139104396091565)))) (node (node (node (node (lf 873787397950718084) (lf 132507192058063) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 12214919222) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405495) (lf 9150593986187843141784)) (node (node (lf 1187977) (lf 1024059) (lf 1187977) (lf 1187977)) (node (lf 8560081976655523119240) (lf 12886147096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907571876035) (lf 52232909938767)) (node (node (lf 13745439023113) (lf 3227907) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030833321) (lf 139650460008506) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769480) (lf 57181383196708)) (node (node (lf 8117414157133615939732) (lf 3277149) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614280873) (lf 138555109113976) (lf 136901614280873) (lf 136901614280873)) (lf 123709085573325) (lf 136905372803273))) (node (node (node (lf 1237127) (lf 508967238281003056) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 15435874311) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751548574) (lf 53332555817037)) (node (node (lf 46732801122323) (lf 140754468831420) (lf 46732801122323) (lf 46732801122323)) (node (lf 837765199746654370) (lf 116559507521576) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834058006599) (lf 140202833862815)) (node (node (lf 119307817394325) (lf 3260687) (lf 119307817394325) (lf 119307817394325)) (node (lf 103916265447573) (lf 125357748158536) (lf 103916265447573) (lf 103916265447573)) (lf 1679437) (lf 60480119693350)) (node (node (lf 14966579355) (lf 3342715) (lf 14966579355) (lf 14966579355)) (lf 279256166205571098) (lf 6174711828) (lf 130857723052202))) (node (node (node (lf 368669) (lf 141303419314385) (lf 368669) (lf 368669)) (node (lf 8486285992611741450374) (lf 12214255633) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197728433) (lf 123709890978005)) (node (node (lf 117110136348821) (lf 17114718431) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218149) (lf 119858847760436) (lf 15906218149) (lf 15906218149)) (lf 127008023044291) (lf 53332555735073)) (node (node (lf 10404369013426501156891) (lf 3178789) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 279253966913847318) (lf 123159664394326) (lf 279253966913847318) (lf 279253966913847318)) (lf 15906480325) (lf 57731273498665)) (node (node (lf 123708011454623) (lf 1572869) (lf 123708011454623) (lf 123708011454623)) (lf 11658617006051033448476) (lf 6308945942) (lf 16980517101))) (node (node (node (lf 9961593105864873607174) (lf 1892567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 15301640209) (lf 128104984289447) (lf 128104984289447)) (lf 111063963566275) (lf 9298167940976811344076)) (node (node (lf 84023517438318590189256710) (lf 141304224686305) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 126456051843126) (lf 16040452267) (lf 16040452267)) (lf 119311039013063) (lf 141302345474257)) (node (node (lf 2214830101) (lf 3309887) (lf 2214830101) (lf 2214830101)) (node (lf 31339638497305) (lf 131956428636256) (lf 31339638497305) (lf 31339638497305)) (lf 14966972615) (lf 66527500509225)) (node (node (lf 1351717) (lf 16107217008) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 123709622509721) (lf 1957999))))) (node (node (node (node (node (lf 548899) (lf 69826572574767) (lf 548899) (lf 548899)) (node (lf 55528357404707) (lf 17046683653) (lf 55528357404707) (lf 55528357404707)) (lf 9298023808194401632412) (lf 123709622493337)) (node (node (lf 1433735) (lf 17249018089) (lf 1433735) (lf 1433735)) (node (lf 97318121808009) (lf 16107315312) (lf 97318121808009) (lf 97318121808009)) (lf 55530505150531) (lf 9298167940976408625308)) (node (node (lf 118208171548823) (lf 141303956119745) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 12886425658) (lf 1450033) (lf 1450033)) (lf 128107132035269) (lf 141302345375905)) (node (node (lf 6241624093) (lf 3293509) (lf 6241624093) (lf 6241624093)) (node (lf 101717107974313) (lf 131956697071716) (lf 101717107974313) (lf 101717107974313)) (lf 53331750412365) (lf 136905372803303))) (node (node (node (lf 565253) (lf 16040911055) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 13422362631) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372703) (lf 122610379350219)) (node (node (lf 1543675923) (lf 2072701) (lf 1543675923) (lf 1543675923)) (node (lf 32438747488291) (lf 125354526933016) (lf 32438747488291) (lf 32438747488291)) (lf 125907840344261) (lf 105784551419033653416149022)) (node (node (lf 252219172996694024) (lf 3211529) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 8855301943827497320592) (lf 15033958496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 113813212455107) (lf 128108474179749)) (node (node (lf 6375612447) (lf 3178861) (lf 6375612447) (lf 6375612447)) (lf 136901614182553) (lf 132505178579145) (lf 9150666052579048063144))) (node (node (node (lf 79790579942186610048679940) (lf 132507192107217) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 16644104312) (lf 56628540203047) (lf 56628540203047)) (lf 106115691421873) (lf 51133398294557)) (node (node (lf 83417800140907063963435012) (lf 2089087) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094009381) (lf 126455112319016) (lf 4094009381) (lf 4094009381)) (lf 56630687948871) (lf 140202699612319)) (node (node (lf 119309428007049) (lf 3227925) (lf 119309428007049) (lf 119309428007049)) (node (lf 103366442524820) (lf 139651399532616) (lf 103366442524820) (lf 103366442524820)) (lf 7315497029) (lf 15638257831)) (node (node (lf 1318945) (lf 1089553) (lf 1318945) (lf 1318945)) (lf 104466222637226) (lf 119311307415701) (lf 68727060930661))) (node (node (node (lf 1417361) (lf 8892402629997261095088) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 1573009) (lf 22542605918217) (lf 22542605918217)) (lf 9445602264933595545776) (lf 139103053766869)) (node (node (lf 1237015) (lf 141304359002361) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (lf 8486466157489772093574) (lf 53332488618016)) (node (node (lf 120407060603027) (lf 3309863) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292327) (lf 138552827412566) (lf 12819292327) (lf 12819292327)) (lf 6376005711) (lf 66527500754985)) (node (node (lf 7084274890716363292816) (lf 14228168788) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472891) (lf 14967038151) (lf 15906676909)))) (node (node (node (node (lf 1597573) (lf 13503584177088541343790) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 1187975) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148527) (lf 136904298930377)) (node (node (lf 1695919) (lf 16712016057) (lf 1695919) (lf 1695919)) (node (lf 128104447385737) (lf 16912621692) (lf 128104447385737) (lf 128104447385737)) (lf 55531042054213) (lf 69825498701915)) (node (node (lf 6715326495144419672198) (lf 9482770506747171569856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97318524526761) (lf 119859250413626) (lf 97318524526761) (lf 97318524526761)) (lf 128106595131529) (lf 9445746397716005126304)) (node (node (lf 14832345243) (lf 3227975) (lf 14832345243) (lf 14832345243)) (node (lf 106115288719513) (lf 131956831289446) (lf 106115288719513) (lf 106115288719513)) (lf 53331750395977) (lf 128108608430249))) (node (node (node (lf 1613957) (lf 9372026984762097385646) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 14362001415) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 105015911309487) (lf 122060556427466)) (node (node (lf 10403111059) (lf 68726792364093) (lf 10403111059) (lf 10403111059)) (node (lf 102815948431523) (lf 138548666662936) (lf 102815948431523) (lf 102815948431523)) (lf 8412634141899923931268) (lf 123710025195727)) (node (node (lf 119307280507029) (lf 3244301) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339638464533) (lf 16644571256) (lf 31339638464533) (lf 31339638464533)) (lf 13758980291) (lf 1062977070777794724)) (node (node (lf 3468267126628559306774) (lf 3309935) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 9150418326558640242840) (lf 8855378520966094717072) (lf 9150666052578913616040))) (node (node (node (lf 6198790635083801870468) (lf 132507192074417) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 17046757502) (lf 100616656707747) (lf 100616656707747)) (lf 106115691389089) (lf 68725987057741)) (node (node (lf 117108257235091) (lf 69826438225983) (lf 117108257235091) (lf 117108257235091)) (node (lf 11611234469) (lf 139649252048936) (lf 11611234469) (lf 11611234469)) (lf 118210990497987) (lf 9371954918371161129118)) (node (node (lf 7969822186296669536392) (lf 3277079) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1499191) (lf 125358553464916) (lf 1499191) (lf 1499191)) (lf 13758980293) (lf 131407143297191)) (node (node (lf 10625473221738958618640) (lf 11275378728) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 104466155389082) (lf 120960776315028) (lf 68727060930605))) (node (node (node (lf 1417373) (lf 2089209) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750325256) (lf 14228267092) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9445602263833815416992) (lf 123709890928845)) (node (node (lf 47830836387863) (lf 141304358969537) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 12886392886) (lf 7449600047) (lf 7449600047)) (lf 468418346611163204) (lf 123710025179345)) (node (node (lf 120409073901723) (lf 3244337) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 126458467762266) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 62129454227497)) (node (node (lf 1335331) (lf 14630821978) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 999917878962077846) (lf 132507057823949)))) (node (node (node (node (lf 1335443) (lf 16175194319) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 12080021511) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672799) (lf 9150593986187843240136)) (node (node (lf 270353) (lf 1153058409375531192) (lf 270353) (lf 270353)) (node (lf 128105521160329) (lf 98966247473176) (lf 128105521160329) (lf 128105521160329)) (lf 97926681115943859833552900) (lf 53332690001951)) (node (node (lf 7896026205551422750854) (lf 3187075) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849705) (lf 131953878499386) (lf 132503030849705) (lf 132503030849705)) (lf 7969930299079227113608) (lf 59930162274341)) (node (node (lf 12684861589) (lf 3178833) (lf 12684861589) (lf 12684861589)) (node (lf 106115288703129) (lf 136355548954736) (lf 106115288703129) (lf 106115288703129)) (lf 101553310987325458780586000) (lf 136904835899593))) (node (node (node (lf 319495) (lf 62129856716849) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 15033491552) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866527) (lf 122060489179290)) (node (node (lf 46730922074131) (lf 141304224522429) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452195) (lf 102265856147496) (lf 11745452195) (lf 11745452195)) (lf 1630279) (lf 140202833862871)) (node (node (lf 119309428007063) (lf 3162383) (lf 119309428007063) (lf 119309428007063)) (node (lf 30789882642452) (lf 117661166649416) (lf 30789882642452) (lf 30789882642452)) (lf 14698537163) (lf 1892455)) (node (node (lf 14966595743) (lf 3187075) (lf 14966595743) (lf 14966595743)) (lf 4228358203) (lf 1744981) (lf 16040681643))) (node (node (node (lf 368657) (lf 132507057856721) (lf 368657) (lf 368657)) (node (lf 127005875314855) (lf 11275477032) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744801) (lf 105180088500219139439820828)) (node (node (lf 99516339658901) (lf 17249067199) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685025453) (lf 109963242962996) (lf 12685025453) (lf 12685025453)) (lf 127008023060679) (lf 53332690051153)) (node (node (lf 32437539397651) (lf 3211553) (lf 32437539397651) (lf 32437539397651)) (node (lf 34088619008038) (lf 138552693194836) (lf 34088619008038) (lf 34088619008038)) (lf 14832771277) (lf 62129454243941)) (node (node (lf 123705863954589) (lf 12214902838) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 1761367) (lf 13429788193594314162220))) (node (node (node (lf 253969) (lf 2089191) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 14630920282) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 139103322218653)) (node (node (lf 47832446984211) (lf 141304224751857) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 119858981978166) (lf 16040468655) (lf 16040468655)) (lf 114912455614661) (lf 141302345490593)) (node (node (lf 981886983952629915) (lf 3309885) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339772715033) (lf 139652607492186) (lf 31339772715033) (lf 31339772715033)) (lf 13893198023) (lf 66528037642313)) (node (node (lf 11476967587) (lf 15435874309) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 119311441764505) (lf 139104127590605)))) (node (node (node (node (lf 1089541) (lf 132507192058031) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 12482723847) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405487) (lf 9150593986187708924056)) (node (node (lf 1319057) (lf 1040475) (lf 1319057) (lf 1319057)) (node (lf 8560118005452542083208) (lf 116558433779736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747289283) (lf 69825364451415)) (node (node (lf 18143619768329) (lf 3260675) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607917) (lf 13423345736) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443753096) (lf 59380406452260)) (node (node (lf 1302559) (lf 3342685) (lf 1302559) (lf 1302559)) (node (lf 136901614280857) (lf 139654620758136) (lf 136901614280857) (lf 136901614280857)) (lf 123709085573321) (lf 136905372803241))) (node (node (node (lf 1368199) (lf 508967238012370992) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 15436144742) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751483038) (lf 68725987057755)) (node (node (lf 29139004497941) (lf 140754468700348) (lf 29139004497941) (lf 29139004497941)) (node (lf 1417261) (lf 117659019165736) (lf 1417261) (lf 1417261)) (lf 56630151028807) (lf 122610245099727)) (node (node (lf 101715094446217) (lf 3293455) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973625493) (lf 126457259802696) (lf 101716973625493) (lf 101716973625493)) (lf 5436448837) (lf 57181517430822)) (node (node (lf 12819095703) (lf 1105925) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 5704810516) (lf 130857723052202))) (node (node (node (lf 630813) (lf 141303419314353) (lf 630813) (lf 630813)) (node (lf 8486322024707362447494) (lf 12215001142) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197728417) (lf 123709890977997)) (node (node (lf 6641530511650192507012) (lf 17114718399) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906349229) (lf 123157382692916) (lf 15906349229) (lf 15906349229)) (lf 127008023109831) (lf 53332622934096)) (node (node (lf 87421711769747) (lf 3227941) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091735) (lf 125358687682646) (lf 105015777091735) (lf 105015777091735)) (lf 15906611405) (lf 66528037642343)) (node (node (lf 106113677893785) (lf 1572997) (lf 106113677893785) (lf 106113677893785)) (lf 11658900734477227884572) (lf 5839044630) (lf 16175177933))) (node (node (node (lf 1302673) (lf 1892535) (lf 1302673) (lf 1302673)) (node (lf 101716168335497) (lf 15302008932) (lf 101716168335497) (lf 101716168335497)) (lf 1613893) (lf 8265136760400524181660)) (node (node (lf 87421443301523) (lf 141304224686273) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 131953610063926) (lf 12819226791) (lf 12819226791)) (lf 128107132035271) (lf 123709890896033)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119913) (lf 136354475212896) (lf 66524279119913) (lf 66524279119913)) (lf 16040714439) (lf 132506789404901)) (node (node (lf 24741763391523) (lf 16643981317) (lf 24741763391523) (lf 24741763391523)) (lf 139100905971869) (lf 136903762043081) (lf 69826572574823))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 69826438291535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 17046741118) (lf 55528894275619) (lf 55528894275619)) (lf 9298010295745849426076) (lf 136903762026697)) (node (node (lf 1695879) (lf 17249018073) (lf 1695879) (lf 1695879)) (node (lf 128104984289445) (lf 16643981329) (lf 128104984289445) (lf 128104984289445)) (lf 55531042021443) (lf 1826911)) (node (node (lf 118209782161559) (lf 141303419248833) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695688745) (lf 109963645616186) (lf 62125695688745) (lf 62125695688745)) (lf 114912455598217) (lf 9445746397716005191888)) (node (node (lf 10805813403) (lf 3342661) (lf 10805813403) (lf 10805813403)) (node (lf 101717107974297) (lf 136354743648356) (lf 101717107974297) (lf 101717107974297)) (lf 53331750412361) (lf 132506789404873))) (node (node (node (lf 1122437) (lf 16040911023) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 13422878792) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117047) (lf 122610379350171)) (node (node (lf 14295127719955) (lf 8389501021) (lf 14295127719955) (lf 14295127719955)) (node (lf 1342104577880981547) (lf 126454038577176) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 125908377215173) (lf 105785658228184424664121374)) (node (node (lf 252219172996677640) (lf 3227913) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 8855301943827497287824) (lf 15302393956) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 120410416455883) (lf 130307497435301)) (node (node (lf 4228112407) (lf 3309933) (lf 4228112407) (lf 4228112407)) (lf 7084382990303170461848) (lf 132506252353741) (lf 8855486620552901755048))) (node (node (node (lf 79791760533807327459983364) (lf 132507192107185) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88858040197222780681601030) (lf 16912449543) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691421857) (lf 53332555767885)) (node (node (lf 83418980732527781374738436) (lf 8523735135) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234853) (lf 131952670539816) (lf 7315234853) (lf 7315234853)) (lf 98530627489893313900199942) (lf 140202699579599)) (node (node (lf 6789122479188201341064) (lf 3277077) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101167217803412) (lf 117661971955796) (lf 101167217803412) (lf 101167217803412)) (lf 7315628109) (lf 128108608413863)) (node (node (lf 53328528793629) (lf 1187973) (lf 53328528793629) (lf 53328528793629)) (lf 104466222637210) (lf 121510330671253) (lf 62129722662989))) (node (node (node (lf 1679505) (lf 9445818464107209818288) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 13422362641) (lf 26940786647049) (lf 26940786647049)) (lf 9445602264933595545760) (lf 121510733455517)) (node (node (lf 30238247673875) (lf 141304359002353) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449485359) (lf 138550545711156) (lf 7449485359) (lf 7449485359)) (lf 8486466157489704943750) (lf 123710025212121)) (node (node (lf 120409073885339) (lf 3309867) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292311) (lf 139652339056726) (lf 12819292311) (lf 12819292311)) (lf 6375989319) (lf 57731273269289)) (node (node (lf 8264866511433774596240) (lf 14362001413) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665325) (lf 122609976533143) (lf 16980484301)))) (node (node (node (node (lf 1204359) (lf 13503584176538181550126) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 10201653272) (lf 55528894341157) (lf 55528894341157)) (lf 34638576148511) (lf 123709622395033)) (node (node (lf 927837191354318982) (lf 141303956185305) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101716705222793) (lf 17046683665) (lf 101716705222793) (lf 101716705222793)) (lf 55531042086981) (lf 53332690034719)) (node (node (lf 7895918115861830975622) (lf 9482770504547611443392) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 123157785346106) (lf 106114751783085) (lf 106114751783085)) (lf 128107668971721) (lf 9445746397715736690848)) (node (node (lf 10805813397) (lf 3342663) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184567) (lf 136354877866086) (lf 136902151184567) (lf 136902151184567)) (lf 62127843418185) (lf 136905372803301))) (node (node (node (lf 1105927) (lf 1974385) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 14362402902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309471) (lf 122060556427418)) (node (node (lf 84672462880915) (lf 68726725247036) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234467) (lf 139648178307096) (lf 11611234467) (lf 11611234467)) (lf 8412670170696942895236) (lf 140202833862875)) (node (node (lf 88520954929289) (lf 3260685) (lf 88520954929289) (lf 88520954929289)) (node (lf 33538661720085) (lf 16913006716) (lf 33538661720085) (lf 33538661720085)) (lf 14698520779) (lf 127558718357668)) (node (node (lf 10805829787) (lf 3342703) (lf 10805829787) (lf 10805829787)) (lf 9150449853405433495704) (lf 8855446076609906966672) (lf 16040960203))) (node (node (node (lf 7379382255801213173892) (lf 141303419363537) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 10200743953) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744825) (lf 68725987057693)) (node (node (lf 99516339626131) (lf 69826371108926) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992683) (lf 100067638165556) (lf 12684992683) (lf 12684992683)) (lf 127007083520195) (lf 9371954918370892693662)) (node (node (lf 7969822190145161576584) (lf 3162395) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638441930791) (lf 126458065109076) (lf 34638441930791) (lf 34638441930791)) (lf 14832738507) (lf 15503777959)) (node (node (lf 10625756950164884652048) (lf 12080021509) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1548349) (lf 118761551593620) (lf 68726792429645))) (node (node (node (lf 1679517) (lf 2040039) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750308872) (lf 14362001425) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1597507) (lf 139103322218709)) (node (node (lf 47832447000599) (lf 141304358904033) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702699) (lf 109963377180726) (lf 11879702699) (lf 11879702699)) (lf 468414498119122952) (lf 141302345490649)) (node (node (lf 120409073868947) (lf 3309873) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813353) (lf 131956025983066) (lf 31339772813353) (lf 31339772813353)) (lf 14027448519) (lf 66527500738633)) (node (node (lf 2617548835) (lf 15033475168) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 123709622509781) (lf 132507057823917)))) (node (node (node (node (lf 1597587) (lf 16175194287) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 12080701492) (lf 99517145063587) (lf 99517145063587)) (lf 11732412989545260630046) (lf 9150593986187843240088)) (node (node (lf 401425) (lf 1040509) (lf 401425) (lf 401425)) (node (lf 6789194545579406164104) (lf 100065759117336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 112713432342723) (lf 69825498701903)) (node (node (lf 1253401) (lf 3195139) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 136351925076026) (lf 132504104607919) (lf 132504104607919)) (lf 8560226109437932765320) (lf 59380608049220)) (node (node (lf 14832345237) (lf 3342673) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184565) (lf 138554572243056) (lf 136902151184565) (lf 136902151184565)) (lf 101553901283135817486237712) (lf 136904835899561))) (node (node (node (lf 581639) (lf 62129722499121) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 15301640199) (lf 56627600613411) (lf 56627600613411)) (lf 7084410014100092207262) (lf 1810525)) (node (node (lf 29139004465171) (lf 139104127525053) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550791339) (lf 12886278184) (lf 12550791339) (lf 12550791339)) (lf 47833655337027) (lf 123710025162911)) (node (node (lf 88520954912905) (lf 3211535) (lf 88520954912905) (lf 88520954912905)) (node (lf 270246767524872212) (lf 119860189937736) (lf 270246767524872212) (lf 270246767524872212)) (lf 14698504387) (lf 61029808136231)) (node (node (lf 10671579287) (lf 3219847) (lf 10671579287) (lf 10671579287)) (lf 4094124075) (lf 51132995510293) (lf 15973843146))) (node (node (node (lf 630801) (lf 132507057856689) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 12080021521) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728441) (lf 105181121531399715726983196)) (node (node (lf 117108525703317) (lf 141304358887647) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906250925) (lf 116560312827956) (lf 15906250925) (lf 15906250925)) (lf 118211393151171) (lf 53332690051105)) (node (node (lf 32437673615379) (lf 3244321) (lf 32437673615379) (lf 32437673615379)) (node (lf 34088619008022) (lf 139652204838996) (lf 34088619008022) (lf 34088619008022)) (lf 15906513101) (lf 66527500755045)) (node (node (lf 106113677910169) (lf 12482723845) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810925) (lf 52232641372183) (lf 13429788191944442740780))) (node (node (node (lf 385041) (lf 2089175) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 15033171985) (lf 128104447402149) (lf 128104447402149)) (lf 13624713411) (lf 139103053717709)) (node (node (lf 47832447049751) (lf 141304224751841) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745452199) (lf 123157516910646) (lf 11745452199) (lf 11745452199)) (lf 119310502125765) (lf 123709890961617)) (node (node (lf 981886983818403986) (lf 3211583) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279136297) (lf 125359358771296) (lf 66524279136297) (lf 66524279136297)) (lf 14966972619) (lf 66528037642281)) (node (node (lf 11476983971) (lf 15436128358) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 123709622509769) (lf 139104127590573)))) (node (node (node (node (lf 73733) (lf 140203907735759) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 12483354682) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405471) (lf 1794139)) (node (node (lf 1450129) (lf 1040443) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123400) (lf 117657945423896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840311491) (lf 52232909938719)) (node (node (lf 18143619751945) (lf 3326211) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607913) (lf 14228652116) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 486445941139210276)) (node (node (lf 2214846491) (lf 3211615) (lf 2214846491) (lf 2214846491)) (node (lf 106115288604825) (lf 139654889193596) (lf 106115288604825) (lf 106115288604825)) (lf 132505178595529) (lf 132506789159081))) (node (node (node (lf 1630343) (lf 508966138500743216) (lf 1630343) (lf 1630343)) (node (lf 30239724199971) (lf 16107044871) (lf 30239724199971) (lf 30239724199971)) (lf 9371810785588483047582) (lf 53332555816989)) (node (node (lf 46731190542357) (lf 1153060608667254972) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 119858042454056) (lf 3288703013) (lf 3288703013)) (lf 56630687899719) (lf 140202699612375)) (node (node (lf 119307280490633) (lf 3326223) (lf 119307280490633) (lf 119307280490633)) (node (lf 103915996881045) (lf 131954818023496) (lf 103915996881045) (lf 103915996881045)) (lf 6241787981) (lf 495453140528185382)) (node (node (lf 14966579351) (lf 1089543) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 50583239688212) (lf 15839346858))) (node (node (node (lf 630829) (lf 132506789224625) (lf 630829) (lf 630829)) (node (lf 8486322024707295297670) (lf 12482723857) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197695665) (lf 139103322218715)) (node (node (lf 7822122132367603810436) (lf 17114587327) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8707709976289488486564) (lf 125356405981236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7896134315035445444742) (lf 53332622934048)) (node (node (lf 102815008792731) (lf 3162407) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819308727) (lf 126458199326806) (lf 12819308727) (lf 12819308727)) (lf 8707854109071898132676) (lf 62129454243913)) (node (node (lf 123705863938201) (lf 13422362629) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187765) (lf 51682885550102) (lf 16175177901))) (node (node (node (lf 1433745) (lf 1761463) (lf 1433745) (lf 1433745)) (node (lf 128105521160359) (lf 15435874321) (lf 128105521160359) (lf 128105521160359)) (lf 46734143692867) (lf 9298167940976811344028)) (node (node (lf 100615582834835) (lf 141304224555201) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452263) (lf 136351656640566) (lf 16040452263) (lf 16040452263)) (lf 114912455614601) (lf 141302345441489)) (node (node (lf 6241394717) (lf 3178821) (lf 6241394717) (lf 6241394717)) (node (lf 66524279119897) (lf 138553498501216) (lf 66524279119897) (lf 66524279119897)) (lf 16040845519) (lf 136904835916005)) (node (node (lf 29139809902627) (lf 16644087928) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 119311441666201) (lf 62129856897103))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1722635c1930aba31aa65bc31f08c932d643582f510c132ce125829c99631f0c3944caf8d121b7a63dc2d900e530fe33488c0986b0f14150829f03ea30ce17b825e93cf07140a7471d9386007408b8c7b13fa279c07789d30e3a0db41bf89cf13b621e45028c35113e225c44e89d7140227ac1f5816702de0d145e28ca701bd1c764f380ef13a630cc0118021113e225c44e89d7140227ac61f802500460fac62589e30cca23043e187e10e3a27c2656c07b082e32ae49d89ab12f132a6118873e98af1f6c45c4c47897e1ce24f3c9e718f627f44ed8025004221ec43b89f5140a311c44f8897113a27c44eb8a0113d61f841f288c10cca315a653c665118132963ec872a99470e4c62f4c4587263112650c3df0685322661b89f0927f268c490c07b124224fa63dcc7b1911327e2c986e2993b05bc31a4c9b8836119a64cc59309e5325e2c98c958d0e1b8a649c3eb118132460b783cc991f1fb40394c8d87ea22f2645c7d910c9322643889e6990f1a5c4674c8587ea0d0a641c4a70e5132063f8886a98ff1fb44354c7d8fe231aa63dc0ef10e6274a63cc7fd0e7131de25f873c98eb312c4f14c738ffa1d5439d4c7188620f1a637c2fd011d31b625a873898d71fcc0394c698cda319e25185c8929f26d44a74c65838210fa61acc35084e106c502889f13ad30d661a8a01112e30ca61acc51186a275a631c7c50eaa1c62630c52508f5317e18f846a98bb0fac1e34c5b903e16844334c59895201ca62bc5bd13c5315635e8c538a6a18d2628c3e5078d313e3fb8072989b19dc45c4c4b804a00842de4c4988422efa623c757186d311618f846c988714dc31a4c418cb618ba61fc335139d30f61fb8072987719bc2e44c39844a0d0a61bc02500461c6a4b1c9b112c530d644f8c3390f22812618c8eb117130be0118021066930b6253851c98571f8445d4c29898a17642b58738984f24e4612c9b11319308e34d84c50bb130861c18c1c983f23cc2fb86b50e1d30761fa846c98370f541984c1986de0cd260bc55900e53056246871a98271f2c3e6806097ff153c5ff4c118e5e1cac2ad87ef00e5303e397872b0ab612aa604c57d1811303615c87c0981720443e04c098602023a603c16702de05b4603801b055a0acc0398527011d301e0b3816d0a5614c403982a9011d301629b82b90035300e2a8863297ff154445c4bf18b7212d423e847a97b703dc07a8bb697b302c42dd4bb997722f645c04bd783f61cc25dccbf116fe2ee45ed82b705720ac453c8a3513de22745eb8b690a6e14d4297801b011e01cc0b7866b17f92f665f88b7f17b22fc45bf8bdb17721ecc5ff88c0980302c419a4bff97b62ee43d98bf116fe0ac453c89ef0a9e01cc0c68bfe97e32ee45ed82b705720ac453c8a3513de225c44c8b8116d214dc29a852f0036023c0398bf102de10d40cc83c697ff22ec46a83c697fb0f1c0e0862e97e32ee45ed82b7057229e451a89ef112e22645c08b690a6e2fc400d8bfb82de18ba5fcc41f078d2fde077835697eb12342dc4beb847a0d525f1c0ef0bb52ee65ed82b7056229e451a89ef17c62ee45c08897113a2dfc5b4816d02ce023c5e280730f6e19a42bf862c97732f8c5ed82b7056229e451a89ef17722dfc44c8b6902da059c5f88bd500e618b45f3c55d0f6d2ee65f58be7177222f25f3cbe317d629e44f7818d178a2f9c5f9c8d111752f9e53c89ef031a2f143db4be397ee2fac5f3863516d222745c0889916fe2fcc5fa88b117c6238a5facbeb17ce18d45b4889d170222645fa8b7e97ef2f6c5f58be70c6a2da444e8b8111322dfc3d88bf5977222ea5f9c3c711aa22f25f3cbeb17b60adc1588be716d222745c088df078d2f9e53c8a3513de18cc5f88b81112e2dfc5f3866b00e52fae5ed82b714f228d41e08beb17022f645bf889916d218d45f8c6c50d86023a5f7c0bb0b752fb639887290f2e08a25e5c007041e2f2a5f5cbdb07820ac453c89ef112e22745bf8b6907de01cc5f3c6690c652f76334807297b72f6c1e58a3514f22f745c08be717aa1f043dc8bdb13de2f945bf889916d214d40478be988660f325f3cbdd17022f6c21a83cc97cb0fbc5e24bdd97b629e44f7889716fe2f741e58bd7912e2dfc1f78bd697bb1efc5e283ef07952f6e53c8a3513de2f740c58bdb02da2f7c5ea8b81112e2f5c5bf8bc50f7d2f7e3dc87c105ba15440394bdb97b62f7653c8a3513de2f940b68167078a2f743dc87c1178a14d45bf808f112e2f7a5f2cb69113a2e041e28be388422c925f0c2fd03f12f7e2198b8097bb06e453c8a3513de0c0404788290af22e043df8897113a2dfc5b4816717892f6e5b4889916fe2f661f28b2497af29e44f78897113a2dfc5b483ed0a5e01ca5eac82b1052023a49bc93717a7018448cc91912552f464898006979f14dc3df4bcd800e2f2e0308913136a24a25e4c7690e312f1e49a89b513292f163f487e700e52f0e29a8bc18d8618b25dfc3df078d2ef62658bbb8a6211ea5dcc8eb16492ede1218245176b001c03d8917136e24da5d9c93700f52ec623b87b6975f0e440a74bad81b2173a5d4cba717522bb25d5cb4f0eba2d425d4cba906ee089455b4ba986da0d0c5d3caed174b0dcc5694ba397462e1c5c7875517292e8e5d18b830eba2e125d1c7570ed22e325d0c029015606240b8807d00e5) (ReplayFast.packedGroup 6 0x371e1b68cff1a93352452c4dc581ca051a6abcdbf0df218dc2ec8db30cde355c3078dc314d1355e5368a511aae29926d9cdb314e936fe53a806300ce29e433e8dbf0bea18245388a690d12227454885d91b8712fc6e0c875150134ee3fd8d3a9a8f028404f87531a8d36fe44e8a9114a229e46a68dbd90ee29c26a6c6891a9936ee03d893b135625640e64cef870233bc52a4db98d0236de2108a649b6b145453446818d0223b453246819b4e21dc43c8a0d0d020f1c4688875150236d40b7862914e2271c60687b700362a24458806500ce1fe42378a850eba297450489c30122018c53288f30d0a1284614847b096a1cf45ed85dc9b6b020403e806700c629d40b980170a721edc4588db391322a326d8c8f314c936ae07283568d0322d4033806500c636ac52c840911e223b44798457150a2a243428681116a2a341e78637013a026c03e8a0d138e21e4468887714ba0dcc1998331115e02c40fd87c30f8a29f43dc87b70e620f0460285c1015e05440894dab87be29926d1c2b90799366e3e287169b2f1f0c3954d899b562952373cd891b362a34373865b113229d26c4cd890c6e368c542868714f2359c534887914ba365c53886e70d0e028404e809b0bb617645f180e5096a29443048d879b0e05226d7c3731a9536b607285da9b57336c5404da991b61eda6d1cd891b46369e4788a649b47366c6c486371b4629926cec0a1013e36726d1c8df151a027c04e8469079e368a6d2c23d06b1368e050809f115e36863e18d9f9026219a6cec81310d1366e6cb86e7010201f4332866f0d95366641687b69b2f21dc6c4cd891b2b2a346c9c897152136462058d8f879e118a6c6c09d01360db41b9837914b229442fa8d8b81b205426c4c6e7010201f4332866f0d99361e2e385149b0b2994671c09f013a23ac6714d83873e29926c0c7c3117534e625a8d389abf02c46af4d7f81a60d226bec8e71a7935ee1d480d9075d357e23e85ce9227083438c46e780ce018c37389130d6a1afc33e491392261a1c5488d5f150a1f6c050809f1ae2219c3fd8d1d9a3a29926bcc20d0e35347604f809d119e102c44f8d1c9ae323f45324d5f9abe1b9c53c86371ae235de43f8a5c9ae32a4453686871ae235926bac7c30e2d35ce26a8a809ae3359c2ea8a09012216e436e858b10f62a043fe875d119e1cec39c82e9082a11c42638c27984e01ea6b7c8f914c935b606083349ad71d4c3d08a551ad308f439d4d678b261b726b2c8711511358e1d08a649ac308341984d5f95221b9c355889d14e93576050809f0fb621aa6adc107071a053a610c09d01360db41bf8c209aa31f6c45d4d49813e02741b68c1d14c930865288bf1820e053a48ac09f013a3082489c6e700ce018c34286ab0d051b9e040807d12261b9c367491394da29c43438637010201f450689c70dce29e43658d510c4a189c43688790c2e35245f885db0b7603940588913015e07b400d49138652045c50489c30bb617642dc85bb014a11c40038913122a25040628d5982f61b7a6a4c1170d0e18dc50689c717e2176c2dd80e5016202bc00d81ed1a912fc65f885d89a93297452c8a09138602442ed85d90b7216ec05280f708e2030c0038913122a254c0e686de826b050409a80ae9a7f08f452a46e78dce34fc5324d4790d221ac40c87eb15021d5c53e4d3f9a8e29b45388d3f0d0e18dc6a48a511aaf027c04e8be30b7629740608a59070611ac236841b07ea35565308d5391362a326a8ca6d14e234fc3438637010201f43678d491a9f29446a6cbe31a9721e452e4ce7813e02741b6837919cd352604e809b17b205226a3c08100fa019c03186e90d9e1a146a2c8eb14c9350e25a85149a831a1c2ed4d3f8d0e03942ed8a709a7b028404f88131a771f6c4334d398ff61ce269bc4b50a2d34d60778a5c9a670fd45324d31879e2302677c09f01360db41bc8cee9a5f197c45e4d2d91ce22ea695c8e7117134a604f809b0ea61dc41508a549a4f21cc52e4d25813e027403f807d08d621cc43684409a47164c41f4d21813e026c12a82969a3f102c2088d1d88d20f945304d1b870611b268cc7fb0e75345e24587169a2b0d64132c2650245344e47d88b89a2303641a34d0f88fa1742686c7c31181342e11e873c9a130db41ac4917936e245a49bc93700f5341e15f883e9a0b03bc2ee4d0381de0d62680c593107133fe04f809d06e6339c5324cfd817a0cca67dc0c10b7933e62e1834899ef08c439d49299252018267ac09f013a0db41b98cf388c6106c52e4cf1884211a2677c29f04aa2972676c76f19bd33ae23e851697a324545e84ce9897e1762673cce314b9339606085ba99c7109c2354ce181820cca66fc48d0e2d100e23b854d09611006201806d0801313647e8cdd187a1fc46264cdd917a22ec33c8c7c98ff169c63f4cdb8716095414f4c3d87f230f266cc5570aa61ca266bccd70ce61fd445c4cd7989e22e445d8675187933565ff853899a715642554ccd8ab212c2664ccc90fea1fdc6664cd18e5e27ca667ccc90fe61fc4666cbdd00e6332e1fc88bc999322e445d83f717b9331e1bd8043024d17ce5b385f316ad1dce6638b3d0ee62b12663c7590eb62ae2662c1b1037a11a25eec66b17b9330e2bc856d10d1330640f859f10d132fe1cf81e3029d32f6307870e99770fd41a24cb98cda)) (q (ReplayFast.packedGroup 6 0xadc29a808e9cf321e45ab887d169e1ff41c5887f168e393c3498e77969639d647f8e489ce711f42c185149ce320ec0fd8305052d39be1ef83e301c539b6299847a9cd7241c2d488689cd31a4c2ed4e5794da27943498e571696399e0f089070b523996647886a9cc7126c28c4e618716397e1ef8c389cbb05b408483cd180a18d272dc5290a6601cc00d83e31cb3058c1e34e5794da279434386930d3a2d2c5a4890708ce0f8c1f080730b4e19743864e55969e29b44f2875317561d5c3b28763169a2aec599831f08c60f8c1f08c8f1ca701cc728c4a50e51393e39d85db046203941b54e4d88d6392e47e8e49912e2d52723c3cd078a062c5ef4e4587be118a721c07b1c0e248a720c7c3107d323e3f78c8e9c7f1f1441c883b0e32162c15f8e3d861238ee03d8e0712d138e62638969131326d44c44e378ffa1cea71ac665117a10ee317862d05ba062c5ff8072887310ec04484389c6712fc2ef4e3181de177a717c6790cee01ca716c6730cea01ca144c28b05121472715c6910dc638a62b185d89c4f01bc03883fe9c4b1d5c39e4e23868e0d0c0ca80de981f303c016872e9c43155c2d54e1f891a2cda70ec2190e5531be01e8c6e9c370c5441088689c3300a401685ce9c2f288c0474e15948a023a709c18b0c65381e4da89349adf00a401685d09a7b2a0469d898d9b1a253653e894d1a3a351c32f8a811a92199453685d50142026c31b85b9131a11f4246861714d214543a1851c931b2a046a48d470cca29b432f8a790c6e16e424684870b7626343498d3b90ea2a424c6c117141202442ec85db0dba1b7c2b181a102f613244c689b112ae07324a6cd491a8e199453685d51a3a197c53c8a8914fa282404889c30c6e1d5c6b78617022e34ec2dc84870b761ce4614873d0bba17641758bdb014a1a5407cc07b01f224ec4d5894c9a7712d45328d470cca34746a485d50cbe18dc5448a791ade185430b873514da028404e809b1a7a2a4434985b90bb611f407285170b7602c40a3838d073e297469d87a49a7b2a2439a80a1013e027404d88eb1b8e16ec69e85b9016211f428b87a5073e11ac0a38ce3081603941ab8a5c9a7b23ac69e4dc791d6371a6b7ca7d14da35bc5488757141202444e185b908fa121c6da8c290e7a17745ed8d4a9adf1a4c2dc847d1b6a176268ec86d1a3935763aa848d09d934767038d6f10de2a046ae8a8515221ff46a38e070cbe29e46a486931a39357670388f51a7a351c70388f51a92197c53c886f15022a446ae86930f3638466748a689c1f1e6c6fb4e0d84621cf2705c47d0e2d36d6050809b096a12fc6da4e098eaa1c5a703ca8d1c0b225c6fa4c8b8142027c4088c8a9bdb181c6f64d658d26359a6a4ca711a92359260cc20d1831380e3ad8d789a9329c46a48db29c03102c6d54d8d912e2a326a4ca7110ee34fc542887b10fe29745328d3b9522351c32f8a790cca29b45408a090122270c31b88fd1a3e357469d8d490ea6233c34c86970e721cec2dd85b908e202945db4d4986ae0dcc6a44d718eae1d8c53e8a690be2363269fcd471a7e19946d94d3f9a7e20bc6a38a09013a026c048807f1386020431b8a6d1b66197c53c887f14ba21ec2f18877150220b4548875d0ffa35c446786990d2e1ce439d85b90b7611c40588bb7014a02d41ab8a5106da051a6b8cd47081610445308a651a3e0f944588d709bff089414b4dfd818216fa6eec39f08c534fe69f8db3951a361e43b8d929ae31edc6a6c629078d34fe6a686e710ee2a4469f85ed096a21ec63c8a809a7f21fc0728877152218dc6a3866514da027c04e8a5d10f62a046c38357081610445308a6507ca118c6b8839f1a7e0d626c3c09d01360db41bc8a511ae72f640a84d7180fa28340868d57815a0f1a6a6c7751ae629a26a3c6e70142027403180671a8e353433e8ddd0d0535366a38a750142027404d86371b6619bc53c8d71150a22745488d5714e21a246b38d4d14d229442ec85db096a03946c34d579aae29d26fdc877152137e643d8a709bef028404d8a0d0102146c28e849909cd35c66fb8d711b6537de6d98a75113a34f45484df590da2a4269dc0a1013e34ea68fc09f013a347a6f9c5390f6d37c60a48a509bd7010c1354d8d8ea61d8c6f54c219b1a308452e4def9b622a426f6c795185937ae6168a689ae7028404d87530eba35cc28d4c2d8142026c6164de98d1a359a6f3c5151bcb12d42ec4de38ebe378625f859309d9377e437882c9bbb1c3c6edc8ff14c937663c08c829baf1a246744dcf8f1e21aa6a3ca751a8e355c5384dc9844a1e0c3974dbf9a6629626abc8771b91351e6a38a8900ce018c6df86030d0618445288a6d0df218dc6728a5914ca307604f809d072e30726a3ca751b7e1be4373806300ce18dc6ab869d1522373c53686831a9629d434e8a910d3e1a6c2dd85b91a8e37026eac7830e51351e6e38d471baa102c47187fb1bae175c1a9873e9baf282404889c30bba12fc2618a690c1e294405a8bb706b137561ab8a090122270c2eb80ef14a2183c534847f17b61cf26a3cd470eba2a126e9c35717b60d5249cc93900f5373e53a8d570d3a2a446df86010c0a373c5284dd19026238a6e7ca6910f221d452e8a811b9b03bc6e5c4bf0bb934d669a85dc9aaf29d46ab8dc9913a2a4248ac37906fe299452e891514b1) (ReplayFast.packedGroup 6 0x176a727c5111d5e38fc0258e4f169630cc5ab86931cf62d2c53689e5105e24241f28463038a077436f8bc50c6e2302619ce4d145629b44f288f111d621d44688b5116aa1f1438c81fb052e391c15c8c329d5f21b447c8e9c9d5b3aac41e87390b0612d428d4eab9d2e1cdc0d585de9d5307dc1e24e639cc6006a753c04b0c26053a741c04100962a740778379024938fe28885d51c9a28ac71f8e831c9a1e645158a6d13ca355c752c3e307c23a8e03984a50fc61ca271fc5110baa39345158e831c7e2d5c5158e4d0a22175472483e51aaf118c6ab81b102293a8616683c49c7f2d3471f80e51c9a2bc447688f111d62d4c5a88b550f8a1c640fd8299194208c456b837306b13a7e5a889071d2538fe72685110baa28ac71f8e8388b6355c74181149d371f145aa4e3f8f422d4c3c68b4f0f3e2d440728e4d15e214442ea83b104c228ac5358a291d362d5c47588f316aa2d2c3e2871903f6328456b837306b20d5c1188245052e012c089819d1d2e38fa74dc0e50a2239d4749ce69169514465a38511186b21ec5a747bb84620d62288cb470f76144461a8e929d2b20ec3e1889711762d52743c2430e7530d653689e5186a0c1418f831908b62d4443b8b570ffa20ec3e18e871d3930d63cc8e5f15ae3934578887116a60dcc74a8e9b18691cb6252872c986b29b461a8e9d9c922d5a74dca9d0f3221c45a98e4d15e2397c56b8373076229ac5148a6d118a23c44798b51180a39fc118835906aa03ac74cc73b1d2f1ffc4008cab80f632ac20c4e958bfe012c0a6814f0162118419a81fb054114465a385111d2721dc5ab8d811d232d4418f8e8f88ca394e1f28e489b031ff444b8b5507ca11941828d81107525b673083c68a2325b43dd8b471ca6144443b8b571d1e39ea5e3c597178e01ea747cb4d14da27943fe8e3704623a3c182831908b620ec3e187c51d0e2d52747cb4d14da0a640fd87190f8a2d5461ac3e511fe3012288cb4d14da27943cf8b5110ee2d5c3fe8c79096a30d42fb85111212395c1f287c3180a0c64743c8c117ba39ba740ca2b14da3a0444e808f0d822d22742c2b907893a0635e8e6f913a2d2261acb570f3e2d445158a6d13ca225c5aa83e511fe30141e3830506260a4c41d883d0f86160c28a84030bda06ec3db857f011d30161e38e6108c525b65a687bb168e27942ff804b029e075c4b68c0516aa3a045a38e6f10ee2d5a4b6c5ff0096053c72687351456118422e896d0f3e30d24b6c5ff0096053c2308e4d15e229ac4f18b5110ee2d5c3fe84e904c2395c3e387c91c6e31e41188245096a0a5c0fd871b08fa11c424885151306160c4d8883d12da0c22731c0ab078d1eee7268af1168e28ac53689e501ca1eec72f8ad710ee2d5c4388b531d0e0dcc1ac82311cc63a12746c31f16a13a2e1e78e8983f60cc2731c799020a17fc0258101053e0a741898219011e006c2688e629d0f1e647268af11cbe2b5c0728e89153a0dc41ac82311cfe28ac7434e899cbe2b5c3cc85ff009621c45a9837306b208c414f829d08c207ec60081509d0f355c0868e83836e0f1a73fc3cf08b639fa3ddce4d1456399c5ab87bb1d063a1672483e508ce355c0d8810c9d071eec5a68e6716ae2d1c4f28105009630145aa8e6f1d032d4418f879f08ca0a8414f83df07c207cc1174c05809617fc5158a6d13ca0f94232846706260c640ee808f00e613442cc8515092e33342ad88be8f77399c5a387bb180939fe1988e7d83f60a62602cb571c920f947268d57113a2d24515810d0d8206dc60283c88f77393439a8b47145627942ff804b020239f45a8831f0f3e0a8414f81f30036097c26682f705fe146428d840310b21eea73ecb470202012c0828b4d1cce2d5c53689e51cfa2d541f283c5078e39fc3e188c1031a0ac45ee81729cff1ff472b4c05945629b44f2889d16920ac45ee8c050c5939f65ab8e6f8ffa1f1472b4e6790ee2d1a72bc71910761cec0fd83051cab08c414b4e5390e22d1a726ca6d13ca0e2c43e887f10e621e45a78b4716a62d5c726875317561d5c3b18e55063e2d345998e571ca6399c7374e798b5207847324e6f838a29b44f28b4b0dc6160c73083c707c611747324e61835e061c0f34e53863e012c0ee82a1191e088c7294e5d99ee0daa727c04b03c6183c0a74e4d8716393c1b5823110fe2d1c43e8b4f1c9a31dc5994e4d90fa2d3c1c58e4f06d608c443c8b5710fe2d1c53689e51c6e1cec5a887fb063e1e7c7358b4b1c8e1a4c1588e4d038a1b8c2c1886910ca11743ee83c7030e01ca727c38b10e62d4c43e8b4f01ca0da4727875317561d5c3b18e55063e2d3459981c5053e3984025804115ae2a741bf81249c9f0da41c58a6d13ca39e472e8e4f16a20c7c3c9846b08ca0a7c0d8819107c204bc0398c7f03cd397673c836901ca0e2c439887916ae21fc5a3887d169e28ac53689e51c9e2d4418f846b08ca06c40c883df07c201cc72e8b331c661a1c349869d16962d242d381e30cba18643834e5d8f3e0a7c14c804b045e00540874e4f90fa2d3c1c5887916ae21fc5a387fd1c9e39bc6238b329c9f1ff45a38a2b13ca393c343869d1cba2d22737ce79071621e45ab887f168e21f45a789e501fe012c72786931696078c30784671cde054273cc87916ae39e473dce4b16a1397672e8a2b14da043c05683cd0c6a))) (q (q (ReplayFast.packedGroup 6 0x2ccc5158a6d13ca23ac4798b55169621dc2c98b471d9e21d45a784bf09e213b4020847d1c8e0adc15c825f053e0c1469187c30f8a1ca45a64c05839e2ccc6028b571da62d541f288ff1696164c76b883d060a118c0e286e30d2638fc5a34ed7839e2ccc2c983e5186a2d1c3498ed59ace1b8c31b81c508c60c14686883e986b1ff461a4d579aae0f1a603ca2b14da279437186e50d0e1a3431b8b490c5a18bc6038e469da73014762493180c226844984ed18d3a176275bc0ef06f23ada6abc1690035301649a8b53105e393457881cf166628ac53689e511e62d2c2c98877168e18547678875169e1e8c25f8e5f09da13c456b847d0082391c1b982b70572097c6028305050e348c3e18730980b0a5c0fd8331066a0f3c0588d57029a3012767c7fb10463b366238b4e9d9705ec3724ec98c7a2d22763c86d1d8b225c5ab4ec38e0221aa75ec8630aae21a2751ce5f15ad24d64368b5713ca29b41d08eaf126a3922749c47d09d9399e0da846a9b2f03bc1b88358926b0f9445d88bd08ca119c16b855d032601ca142c0e506b1073e142839f153a0e4c56b8e4d15e23a4c13084e906da399c5ab8d9701de0d5c51489e314d6104c20a85db0d261a8403d893b126a26ac4da8959124601240918125017a073a6cbcb47186a2d1c1308e4d15e213a4142836d073e2a741c98ad71d26399c5ab8d9716a20c7c3cf8a6d1ca60f144b685a91cd61ec44354d979d7a09847268af109d20a141b6839f153a0e4c56b8e931cce2d5c5368e531d462d343cc8d9708d23b0c4b64d97860a0a0c6cb4ec394da27940f08ec199ae3922751cc791c6e3ad4122871708e23a8a75ec2611c9a2bc4274828506da0e7c54e839315ae3a4c7338b57186a1fec3fe8b51063e1e7c43187db1c91399e1d88a6b13c628a44628e9f1cce03bc1ac835705d221d45a78e870e7213142618ebd034632aa75ec125024201240598925122f245c003496d92da11a2751ca6b13c63ad438c8717041e20ec41c83090a7a25bc24889859342261274fc7fb11c621dc43a8687168e2d3c07783590e6e177a749ce4d15e20a141cf8a9d1d4603bc749828506da393457883a107262b5c1cf8a9d1d4603bc1ab835908ae0ec453589e3145223cc5a58e9f10ea0f1c5a781530e72130c26280ef0bb61a545db80b3014d3aae2c5883c9d4b0adc1814e9f846217547528b5711021e3474f4ea594d628a446288f110ea2d447558b4e9d470a1422b8b4710ee2d5c5a38e3f1d3924661848061123225aa740c061092224b44c1c9b11305144671b82450a2231e271fc89d169228ac53689e5078a0adc1588e8117ba18b4603862e9c730b9417183548a231c6438b883b1072083c23883090b1638e2142ce4d15e229b44f285110f32397c56b8e3f153a0dc47528319050a0f3c1f1833100e607ec252872e850b144414287991d4a0c6453689e508ce0f1c0c38ea29d4b14443cc828514da279475284649c7f393457885111cbe2b5c3cc828514da27940258e9916a60dcc71f83191d7a3a8a75fc3cf07893af61f181dd08cd3aee1e780b1066538fe2328c339d160a82288c285169a14447268af118662a740778ebb16a60de471f831f16a23ad418283b110763a0c5ab8eb78bb623341ab4e8390ea3adc5a74981936e260271fce4d15e2119423583cf07be071456b8e83066238fc1ac4ebb98660a14536886d0f4222545ab860d112e2d541f28eb992da119a619cb4d050a39340258c33060a0c7c1898b511d6a3ae472b883f0b061c640fd829d0e9e382c28b4e57969e28ac53689e51cae1fec7238719057207ec12f829c9d7314442ea82851d322d34619831f16a23ad41828b531c9a2bc41d8878d050e2d3c4408ca115ae0dcc41d8eb7918a29ac51487fb11c61a1c2ed85d901ee1cdc74b83549d6b1f0c3e28eb396aa3ac61f288ba98670a1474c8b53009639345788511076229ac5148465079e0f7c6198ad69d331e8472ac6131129393e1f28e2d117d38fe0fd8e5498670dcc19881fb05420a5c3c6879f04622d3c5a883591c6e0d5407b8e98850b393457885110762279471f8eaf16a630cc230845b078e393c72f8ad706e639fc7318a9d01de0d5c1ac82851d272d5c7498ead91fe3a7274fc7fb119a3a7a142c799063e2d4418285d514d628a446288f310ea185c5a78ead1d560a146cbcd97107539fe055818901c5393e619845b078a0c7c5a8846106320c147268af10a223abc5a985d51c7e0ec45358a2913ca2d34727834515ae0dcc7318a9d01de0d5c1ac82e9046239fc5ab8881082a1e3474d829d00823a0c09180bd1d261b4c47f81cf16aa254c3e289b5107624d4401807a9d3f177c25a87509d3707d41174e7f94d628a446288eb10ea2d545a787c51d5620ea731c04b028d393e619845b078e0c7c5a883191c9a144475785d5145629b44f280ab0312038c0398ca1042e07ec73184970a5a11ec26788810e3223ac74d4c339c9a2bc42888eaf16a638fc53689e518662d343cc8e5f15ae0dcc7278a9d01de0d64118829f1cfe3a0c0e284629c9f1e6402582a103f6088c19a80b1028e07747514c339c9a2bc42888eaf1c9e2a740778c3316ae3a7c5ab8a6d105e39d46028e7b87ca2422619ce4d15e214447278a9d01de3abc5a98a6d11e223ac4798c3316a22d545a58c051d061f141e788af0dae) (ReplayFast.packedGroup 6 0x2d3c0e7875314da27945ea8b5317561d5c18f8b4d08d239e44b6c465073e25b25eac3a108ca0c7c5ea4c359c9a2bc45a78279039e1d4c53689e51d5e2d4c5d5875710862d3461a8c6b079e0f7c1f183e115ae01cc2528ed498d7073c7578b5317562d3c3ab8b4d04f2210c3a98a2b14da2794144492b84460a82144c7290e5631ac252822300e509e60e78753125609e45998289169e21d45ab886f16a61dd43b78b51169a0c7c43187eb1c910a260e7875314da27943af87630eb22d445a98b4d063e218c1d08c8f07c6119213cc27907ca2d546ab831f0511355e13c83e516aa0f8453689e507c601cc49581cf0ea63af4144ce8f07ca2d540e78bab1d8e2d4a13cc92b039e1d4c5158a6d13ca0a2418f8b5117aa21bc5a9876904f22d3264ac08f02be01ca5eac1cf0ea629b45d58b5307423a6444a860d1d710a2649581cf0ea639345788a6d13ca119423483a1073e2d4c54e8e8316ae3a344b68e6b03c22d443b48b4d1aae01cc43d84a519b22d1c394872f01de15442ae82890de2176c3168e9e9257073c495831f16a22f547038b330eea3252703ce0716a624ac18f8b51039e1da45a68bd513ca28ac3a9845b06320c4c5368e569c0f21bc5eac92b063e2d445ea8b57039e2eac7038b529c971ecc3194c6b8e521cac24d82191cb2006a495c1cf1d5e2d4c4958b330eea39d261ac36d06e63a8a495c92b16ae394c4958b571c963abc5a98c351d2a073c5a88769169a2794515875314da31aa6abc3c505a2396a635c3c5078e0ae415b82b11aae1d441398d810e5e01cc24d8163003530d65a884631d2a27945158a6d18d61bd43828c349d3f1a745a44e5b84461caa61ac3c505720adc1588d57186a396c2c04e9592562d5c7578b53039e392c5d5492b91e224aa703c8f91c9109e672382b906320c4c6ab83c71c0e1d443f1827900e63a460c384669d1f21d47624e8d8ea62d3c5d5875710c61f645a64e8388d21d4c53683c710ea39847358baa986b30d40474e579c0e1f8c03983c7078a058c15c87b30036355c727c49b08f5381e1e282b91aae1d44138872a9aaf134c2678d569b031f8c3db854d0e5132564378b5298d72f5441781cf14da27944378b5312121da45a687e111820f143db854f056201cc0c683c6986b06bc1e34bd5905e24ae0e788ed16a621d45d547bb83760f1a2efc5a70e19073e0e78b51063e177c53689e50f762d541f284690b3722ec63588bc89bb1f743ef8072839f073c59984dd073e0e4c56b8e4d15e20db45ea85df04c229b44f2859b112e2d541f2892b1696301c0f0867508d222fc18287c31075301e5e288ba926b0ac41e2459b97aa24d45a984dd073e2a747268af11d6e30d45a344dd97aa177c7488c0716962f542ef8a6d13ca13742cd8305063220ec3e188971c9d166e5ea85df1d1d137626e8ad7180e2d2c2ef8a6d13ca166c18c87bb16aa0f947168467117e07845e247bb912e2f522cdcbd50ffa2d3c7268af1126a2d4c1b985df039e1eec43d8b4689bb301c5a5893516a62f542ef8e4d15e228ac53689e507be1194233830506260c640f081db03c6023c0398a9d1b023a545a7859b0ff63adc2948b470d6613742c04c0797aa177c6038e909827381c03d4c07839e2ccc5ea85df0b26301c41e83051d1d301e0e78b330b261b4c5ea85df14da27943fd8c07060a0c6441f87c30f6e225c5aa83e5117e119c0c9854f17ba19f2603c46b038a301a5eacb570bbe393457881cf16662f541b6839f153a3a7c43b8b4710ea3b32495ca9d14d6278c2c98839107a1f0c1618e39061225ac4db892b1d663b5c6094bd58bbe3934578893516a6073c72b8ad706e632545a58877168e1eec182831306323a3443b8b4714da2794741883d1076160c3e18bd51c9f393c5aa4bd58f8628ac53689e50f8a2d3476d81db011e2f5435c88e29db7119c1e783e3066201cc0fd8ee117aa1aec3868ecf8ab21cc2741c3b11d051eee5158a6d13ca119423583cf03c60cc454e804f03f603bc3dd8296992b177c0e78b331db60f945aa8c950f863b3c5a8831f08d6071440988e310ce1a1c771c5830dc53b3e0e78b33126a2d4c7268af10bbe3b6c1f28b55192a1f0c72b8ad706e60f3c19881fb07c229b44f283e300e621dc3e28b47169a3b3c770c7b70a9a1cc276dc46508ce0c1418f81c51db62d4264ac1cf1666177c53689e5192a2d4418f846507c60f84039889916923b7e4098edd8fba3ad629787b6992b164c6918839060a1fec23588e3038a325272bc9350bbe39340e78b33145629b44f283df1cbe11942338b4d060a0c7c18981c516a23b6c5a581e3009e21d475a87a31cad3b6e2c9883d0dc61fec34388e28bbf177c73acb5111e223f474e4e3f8e6e0d5224ac4f109e611c424a4c0585da0bac1aa45df9c9a2bc4602839f153a177c71f8b471cea2d2c76cc69317c538fe2ef8935180a115c73a8e3e9daf02f41ec83329c7f23144178e3f12113b4e1118cab85620b7a2efc1cf166630141cf8a9d1c9a2bc41b683b114d628a45ab88f31696164c43b8b4701de0d5c1ac82e90bbe1a543488caa8bbf1b8c2ef81c9097632aa602cc0516ae39d47694ed59d121cca769cc0516ae24d40e78b331da62d1c4178b4b1212164c34983e51da93b4e6028b571da62d541f28e3e9aaf355c0474ed39d8a30166028e4d039e)) (q (ReplayFast.packedGroup 6 0x26ca4d8c9d9136126ae4f689aa938f106c628408f938e023a4d0c9c7134125f64e2897c8073009c01c402f937e00ba4b8c01d12e127060158e6080a30bbc5d5404f804e0142026c02700990126013804e8063024c018404581260112023c093009100c60188046808b00c4022404980620122047c9c1011d004e009808e80230044047400f801e023a00dca410035288e517801a943f28ac00d4a1b9446006a50bca1b0035284e524801a941f28d400d4a0d948a006a505ca4d003526f6513801a9377285c00d49b9941e006a4dbca3d003526d651c801a9367284c00d49b1943e006a4d5ca3300352686506801a92fb282c00d4085810a006a041c083003500fe01f801a807b00f400d40398072006a017c02f003525c64de801a810f021c00d403b8076006a030c97d00c1001e4be800692bf25f44b8495192fa254203dc9a100f524be4d5892e923f26ac48f491d9356247248dc9b1123525764d8895c929726c44a5494593622512493c9b1124d250e4db8942914726d4451493d936a257a451c9b3114524ee4dd88a2926726e4451407b927a01ea497c93b00f501864998060925b24b4030491f925e0182003c91f000d247648e80069237246c0034e978ffa3a5a747c75919bd2f6e0198bda976f00d45db459b813a166a667c8fd199d383e3038e0e9d1b0e9474c4e83874a3a9a73fc75b122533fe1b68cfe9cef0dcc61740fb806603ea185c0970615073604a81cc818f00840634309812e0c22108c0230421084e0118212849300d41244247806a091a263c037098d132601b84c8892700942494491804a12422cac0990b29011e00f8046808b007c02245978132165a024c01f0091031601080c49cc30b3474d4e5f91f23ac272bc39719412eae04f8baa9ca70e4c72f4c1d91f23072710c0a11c41322e3be8c8a99a700b46694ccd805a33322d8c0a10b61139e01f84e689bf00fc26f44e3807e138a272c03f09c9138601f84e0895f00b42574051807201422d9c0a10b6516ae05085aa8b5f02842d745ad814216b206ec02901b9038601480e081bf00a406f40e38052038a191c09f06450c8604f8320864f027c19341e5813a07920f5c09d03d5013601c804c809f00e402741e7813a079a604c03f1811043601d810c821f00ec08741138076044a088c03b0221097601e825c84b300f412c411580760452255c02d09550c9604f832483d302740f4425f807a097a12dc03d04b512c601684b0895b00b425644b3805a12ca117c02b045d08ae015822a845b00ac1164229805608a2726c09d1cc132560148e7e880700b42014bab85960c92288c7e30e550a260cc868500e210220e7c1cf08422d5c53689e50a222eac227828916aa333c7374bab8a220c7c53689e505122d54514c8fd1d05278e025814e8a23395c5a981cf08362bc42108b57145629b420e841f011e102c2888e4d06da0e7c2218a9d05122d5445d87c313c621ec5fb8b4693c72d442b08a6b13c628a45a78bab192a1ff45a6871718f238dc467835708e23a32726c5111cae2d4c0e7842116ae28ac536841d083e023c1448b5507ca22f445d8e5314da3932729c7c316a22d3c5d587fd1ca514460e7842116ae144473b496d8a6a18b2288ce57039e10845ab8a2b14da107420f808f13ca1b4c484896d0a2139364f2896d904a3a3c7374511839e108472b86d312122d4c2248b5108362bc45ab8a2b14da107420f808f0ac2102c1308a6b14522d3c4408bab1c9a1ff42ea8b4d12da3abc56b85110f86227474f8b4905623ace29a87be9d5f28ac53681cf083a107c047842116ae113c65082211d3d3ab62cc85149d3f29b44f2889d169214d45ee86bd0c59395e0e7842116ae29b44f283a11cae0c7c4818e831c91395e0e7842116ae3a7c5a589051cad3a8e1f28d2e9d3f2d440e7842116ae102c4378b4f0ffa21c45a38e958d26233a747c5350f6e1f045e283c30cd618ca746c1a901ce2eda72bc8971cad3a0e1f2859b08d939e629a87b69ceb07742364e658afe15c44344e5990c615cc4354e5796aa0f9444e8d2f1691394e53689e510760c142368193178939360e7842116ae28ac536841d083e32540474e078f86355e29a88250f6d325653689e5112e22745aa8b490fc214d43df88c105622f72635c04b0a352f5629a858092db1ff43ab8593107a20e471b88cf0586091434c8e3c8513073c2108ec484f30dc45fb41cf85122ccc4b68b4f04f2073c4378b530eea355a4b6c1cf0ea629b44f2875f0ec61d645a88b53169a0c7c1d0890308ca0f8c1f08073191e3364435428985120f945aa8e071d890a260e7875304f22f544b6886f16a60c7c5a88769169a0c4c144496d94da073c5ea8c6b10de2d4c13c89e508d220445a8876912da2d340f088751d822d5a4b6cc6b14da25b2144ca2b14da27941444c6b97aa09e40e7875314da279464a83e507c60f840398c6b1c9a2d342528e531cae210c3944e53992a23cc7298b569caf208c4844e4d96a61da46abc81116a132565ea82791022355c4798eac85130a243f287b10fc6209464a83c89aaf31ac5a981cf16a21da45a68753145629b44f28d571c0f2f5441182789aaf24243f0828898d721bc5ea4c35809605425eac1cf0ea629b44f28b4f186a2f541f283e307c22d540398ec716a62eac3ab831f0b4a39945a64bd5986a) (ReplayFast.packedGroup 6 0x41362539044a0970df45488a07208619941e78c3d066612a4824c0b10ba1411e5eb8330a08b17c42e450138cca343c8094c0183f63002821c6651ff9410633285cca07f3ff45c5503d8162053281dc7cb107140e62a68632a06f1cac3988795095540d61bd8ce0a067026478947d3934e1f4a818cf3f1b761b8a817c14d029e063c0f4502d9316131a815c7b7116218b2814c4b508f5409e43e8b28a023404431650258fb21ca2811c2cf0f714086398901f945e1efa80eca2f0e55406e3259019818616ea4f3c4e90b26013c30a89e70dc5405e23e8f789e5f1b7c36e81a1039a164479750158b26359c0bf86e2a0270df46b087711f020f3c6865011837618ca807c6e30a7e1b7a806c5430db9402e29b8a12a0130f3c7fe5007831202ac06e500595da23f457e500390f62db2800c87f16413ffe31b8ffd8fc223027fdc87f14dd33f60ff833487a70f4c67e4ff9808a13c27fbc099012a1b927fac37d1f253d967898f649f670ec476d8fb29fe71f445134ff18a9616aa7c7ca59001e004c00889ba861719245d98c1300f63f045e98969135a000400287cb0a821514185880b0dca16fc3b28f631f1d3fbe7b1873a9d9319247644fed90e23c6a7f5cb4f0ffa2d424cdc75b0e35195632a891f13353fa600889b29fcf00445054fe590fe28b273bce7713a53f8e05285da9fc302c42e64fdf92aa2ecc0e685870dc53f764ac81cc8e3b008400f871d02453f6e29785aa9fb3129c3994fd7820e05327eac4a70b913f4e0ff8bcc9fa312842e44fcf83461b7a7e6c1cd1c553f2e4388a2c9f9315a42ec44839826120c5d94f3b8cca22e445e8f3b08753f1e57187fd15c13f1645e88bb0fee2f727e1cc1317663ddc2dd85b9091e121c49480b9122d3f066098bb31eee16ec05f80b5090724a424189169f673ecc7dfc89f173d3ef67bb8ce49f7707dc15d4fb39e6e227c7d94fb9806209aa7dbc7e10e553ed64378b929f672cc45488a071c693ec624685bc9f5f024c04b826e9f5b0b9c17582689f57304c5d989291eee123c2df4fa9982624e45d989291eee120c5f7891a8907120c2dc4f3386ae301479980fa9f4f11f43984fa5879e22f27d1c48d0e3d3e863fe8b289f3f21cc5764f9d90e227a27cdc7e113e53e663f088b89f2f20ec41c83071e253e5615787b89f270f4c06183329f23004c007803c9f1f047c1364f8d8fca1cc27c5c04309e53e263be872a9f0f1f845c54f858f8e164441c4f838fc229f275cc7c308fa156c38f87711d713e06106871e9e770fe461e8bff0ab618cc7c085d0887722f421d88b89c6b3cd4334866b1e75384e33288b90fc2199445e88b905ba35bc71a8e13032a01cc5ff86331f0302ac7784e1385ba19946b785cd0ba2181c2ad84ad00e611dc7094f7f8c823caa7bec47d0b793dee0fd8f798fc21cc27bbc64b0c8e2f4a7bac37d1ea93dce31c8ce49ee318dc6b3458d8c8e16327b7c63917e93db63e18d229ed71f5403089a89ed329fc51d89369ecf08346afc71b1abe0cd27b2c1cd0dc93d8e11d823717693d862c186dc9ebf304c4bf4f5d90fe2c027adc63b0b1b163436e4f598e5e1ca416d82289eaf33642d54f5587a208241984f53931225fa7a8c7e11ea238bc45c4f518fee22ec16c82cf0e621ee43df84a10af233527a7c7e1117222ec3948559033219f27a6c6391acd3d2e2088bea9e930e8c44a4f4797c62bf27a2c0c7123a251a7a1c7530e313d065038a911e7a2cc279fc099012a1b8a79ecf350cf219dc79dcbc5187a22ea53aca750026003c00889aa9e73124c00389869e6f227c4508b749e6b22e445e83f917893cce4a589389e630734797c91f12b13cb63238f2b891e16e2794cadb0d122b62793cb490d122d1a792c6390b753c8e1e783309e432adc1be8ad29e3f3c7c1bb837d159d3c7e558837315653c7644f889d16193c6e78d8f1d16d21a745ad4f1d8d1a1a4c5ac4f1b97022d9c3448b749e330aac3de4f178ae215ec28d4f158572391a789c5910b1624da788c5030a122192787c0db07e60d12786cf0d15660e0454b4f0d86f20ddc5494f0b8702010c1374f09970218f45ba4f0797161dc45664f05836a079a781cc8f00e612a43984f0185f60bfc0fc4eff857213743dc4efd89ba1eda77dc08d0aee1f0451982ba9df315ec2bb847a9def06fc0894ef58af6139a779c41115d93bc60dd81709ddf020403e86ce9ddb2b345c98d0b16053bae2bf882d1dd302243674ee7805600a41a34ee5810e020c3674ee19092214c3db4edb91363b5644b8b1a9d9b128c28a4ec7837e0452760c76d0eee2e1a027c09b009d3ae64ff8a8900e53ade00a82f7057601940074eaf954203bc57a4ea78b9e065c2e44a498dce198c5244e9f91323a6e44d8b0c9d330b2c3dc4e6181b2052a522c015148937ce037817099af1edc51987f898a31ee45d5c731145f07d45174a4d841a306a524c6250cce28cc0394a4581a629061a3834505b208aa51ec5370a5e189425685c89473128451ac53708f528ce3db82d10f8128be166822894572ec42548df2944f082c38c4a2391fe335a50fc75518f1006e4fd801a943727a45114a1793ca287a509c9dd1435283e4ea8a169407280c5094a0d93de283a505c9ff141927b65038a0a937b27844de49bb93a226ea4dcc9cb137126de4fb89b6936b27cc4da49b3939a)))) (q (q (q (ReplayFast.packedGroup 6 0x240db816d028e27641cf89b3047a1cfc1aa9139881a436a0bbc00b001a00244f7842b00d244d450188b9117a0f3c1f283330182272c0eb87af226e26ac0bb86890bb6039446d81c2a26f1b143165135801a002c004889b136244b4362913382da18ba871c86d033a1fec70c90e322373a1c88d89cb0c12311c4f0511b801600340048a0b0baa27bc1b989c5137e007408b80ef17c6186c85083590bba1a44274823d21b6304c0598923008e048a088c9d521e60034005800910da282c21587fb11e61aec43a89b7225e044450b8e190c0a18044dc8dcd13c104464ea83731d0e076c2ea819d138a26fc006800b003a0024899911b1372044407780c1038642842ee8153014e436a88dc029004e183c4f084bf0bba1cfc072823d2236051a899c373138a26fc0148027003a1c2c31b8ce517de272c0a4913181ca428486d85dca25f00b401587530eae3342896c009001a002c895c899135544a64e289bf21420d5c497897911361062879c82b21e5449e1f283c4a24b00a401583f50691448e1b683731dce2742890c3df0789447e17a8322a1ff039408390fea23b0dfc6704c879006321a88dc39f13994466014802703c6183c0a4511791fe34ba29fc53d0a7e16e288ac185030216ea889c6891acd4446128842306d5443e15b87b89adf003400580090c6e19246b78a16a21b19942e8510b866a1c542df510983961b92883c1e308d54406013802b220144163b88912a20707040dd83c8a2030c7c15050ff8bb627a287ec20d066943ee43c8a0689c3022c2704fd78052009c7eb488f8e1a223c38450f9913e276287bc7db0f6d43d611e89b2a1e720a404750f18f8a006a877cbef041e081c876c0c321d7123c2438bcca1d3226c4ec50e78aee18ca872c1b9086d438e41189f6a1c31f943f18072a1bf03641a250dd8f36147286dc4c3098a2ed286cc3fb07fa01ca60bc8bb11720fec1fe8c1698f722ec45c872b033231ea86bc3ed07de38bc039855b117143567098665117a22e41f683ef0ab601ca869c1670c6543464398b0310de2e4c4388b6706da2cc41d183a1155e2b34867c0ef1b4943362d4851aa19711d427350c98b521c42863c6911c6143160c683caa1870e8459850c1878e0f341678408a17f0f1c16783cca17b069c74b50bb835e1c2285cc2250e5528f683f865b200e18bc51e8632a16f06d40f250b59772228458750b3844a1f943f18343068e065403950b1913642be5dc8b0ea15b29e4008800f14192f2e1038bcaa14b00dc5e990a4a15717bc2e450a9872a3282853c1b7021942962b390a383562eca850c35705d20d6284fc0b3066531662e685cf0332316284ec7990096146284dc4a32089426600880130075425e0f181509ac30df46b05095805200b42e9509388fa1722848c099012613cc533508f81520372846c31d10cd3f861068fe0a11723ec45e48bf91f6197c3ed88be9fc33f8419a50898ed22b0a843c7610ffa41d2842c0bb123515262c78548a1071f1441c47d392621f4a840c4f908ea12b283fc65b0b991a9649f86a4a0fb1c2c38885710b59419e79a867520cd41ee23e9079816216f283bc20d04d541d604c8097107941ce04e80a11a921c32627c7f5189d41c67d7820d14f541be540906390fa2972511c71314463e6e015802d1f361cc2373c6e720c541b6014802d13ca19bc2e946e7813a02843738710a0d719bc2e6506983c617ec6ad50679e6a301c1fb8e2ca0cb00ac0168f78a0c70274050870ea0c300dc01985dca0bf197c355870a8b2b16544cbc061132d288e61583f9144541760ed8468a0b70df459650598c02196c7ea505788aa0daa405c9af10154146018901d913e2ba2809c2370e753fd680e87b89f6711dc7cbc54d09593dd63178f65a00e1742018c89b113e3ecc5cf8031077723e4598426f897e13b2119c927125900c644f8b9f159a2a3c5258a0517023ecc5ce837d20262d5c7ba8ff507762e2c783820d1ac20cd41db8b31018202ec60a87190e3623f42a284870b6e2e64496891f124e246c4ac803103e209bc11988371eca3b3e36e81a50dc90eee44f8b9f1f66413c1dd49e79d9e41421ddc89f173e404c4f3871317022b345ce8b571fea3dd41be8a91151e292c5028a071f66243c5cc8777077618dc4588f370b722f7423e8f8d03f628bc19887b9076a1fec8298931134e1f5c7cb869503522d9c1ab905590fe2c0a829c5910a8a20e21ddcacd17321ddc34387131fea3dd45cf8a91151e292c5028a071e6e1f847fe83cf187a14ec29789310f7e1edc31889a705461fec0a987d7077606ac7cb49e7913e3ecc82789e6a0a31cc439588490f222ec425549e797022b345ce8b5720a23fd47ba837d1522281c1d8890f1732279c82986370c723ff45ba88b307ee30f429787bf0f6e18b431982fb03761af400882baa0a72abc5478a051ace3cbc36f86dd168a07142c885ff123e25640e681a306ae2c0c1c6810717b2052a4f3c90f17322e045668b9d16ae41445578ff51eea0df45488a8f140a281c5b385db01ca3cbc31b87e11ffa0f3c61e84570662279c0fd8b45094a1cc2828d035079e3ffe7ff8ce4a027227c5cf8fb32026413e47e8b30896f12dc2ec504b90f62e4a809c89f173a2b341be8fb3121e2e7c8258b8b041a0cd405890131e6d3d167f18f44a097227c566904b1e6d) (ReplayFast.packedGroup 6 0x34005800900560dfc4e88a128c33007430c887d13ed18664ee88830b6a0db4014800d00160024015861913720dfc4e8c9d1224a0d0450183df21d1186600e802720d227943078618a27f18b489ec57f0f6d44ee1798324a27321cc00e512f90fa0072758c8eb1d61419600e800d001600248328dc59406325e43c8c968c332784014802713d2186430a84bf03c637142ee512d870a0d1a894c65f18ad448e1f58348a12f190c2dd401d803a2772836c59310793f4e05d80a69f3b0f3c1e34f9b8bea173a7b6c5e70a293b1e180843e97d30adc5f44e1981ee0d5a104c2091fa51a8635084bb0bb127560d88114937f0adc1e641118d122f8a00ec00d0016002401589bf003a27fc72b89bb1eda280c1f288f9117a18dc0888e191d8e33944dc41118012002c006801d13fe044450389d51f3a425c4dc89ef001a002c0048f9a9f3b27bc8368f9ca1c7030487e506d9db2272c30990e313c1365e11e8d969f373b648364ec78c223b1a60cc9030f362252034c0c1183100764df8029005600744e883df069100764ea8111140e26fc006800b001201a400e89c5912e280a00ec00d001600244d9801d1f3627ca00ec3b1001a002c004889714060f941068373220a0cd419881810012002c0068a03138a00743e182c907ba25d449887c713f6446e47e88baa23310540758356a1eb0e7c4f2406980d23db60888c97912e281a034c9d5137e0444503800d001600245018069192e26e26a8c8fd1aa1325e004800b001a280c1d88c97142e00b4670c89d135500b601680292219325e1b980c119c20cd416285fa8e8f1b940938593008d17ee06089c5003a33942de81850a86023e1ee806b923e25ca034c00d001600241cf91190036044450385fb13de26fc1f289d506e6220c4e280690052009c00e802b21ea051c0a681c503ae01ac1828451062611841e3808f185605cc2b0853513e61da43a3829d192e26dc3d187fd18e61ce42ff89e90d26130c5ed85da992f1e3441289e11eda1eda3a3c305005a009c006800b001209ec12f88250f6e1f0c41f85830b2626f4269851680d7003400580092232006c4f789bf07ca2754034802700d600ac14b82a104620d5420583c7078a05cc17b808f04be14d43c688250e8e27842d98c970b0144664df83e5004e002c015831f220232dc14b8789083a097a65bc8fd196d43d61cf85fb13de26fc1f289d506e601a40168027001a002c004802b01ca0d5c1ac840b04620f1c1e28297036e0bbc18f811502e6023c00d86bd0a6a18b431b90f5038a04c437285830b2626f42688514a1eb00a401385e302a117ee4df83e50052009c00488ff03c6279423381470bf6107c08a50e38d260034005800910de33a44db50978052009c00483a310e205440a681d7022941b64388a1a9d8f0e8c4f24e19801a002c0048a170c0641b24f2c029004e425a4dfc111088743e45034177868e110c1a441118012002c006811113aa05dc4368a0b10ee3b1c87a86c50d86023c170800b0012003443b89e910ea26dc4f2912321c626ec77a8687118a2f8c4e589bf1c3143d6004800b001a33468958a0282232754088912319a10446004800d001621b4505800b001200340bb887713d21a1c4ea811121e72f8c4dc4111801600240069125137627540bb86870222231470c887510ee27944db8ef513d23b1c87990f5011e0b844dfc9c5137e00b4013800d0016007403580090bb6176467480f701ea0d4c26289bd21b624bc03d91191d0e25e44d68419077220340f8882f03fe081c2d789cd13e61e6428b50f5801600240069125137623ac34389c5137e01a40148027003a01ac0ce81d70d761b140a481470bb61764674839f01ea26f44d986090cfa22f41e783e5066227640ff9138a1e723ac3438069005a009c006800b00d600242b886c30d7233a44de85150c1219f445e83e51df5386634389c5137e0034005801d001221d443b89b713d20d541ab8245048603dc07a90db0bb105de08889d50052009c006800b001200ac0bb88e3081610a4215886d10ee282c43a89e9022a448c4db825f06aa0d5c11e80ef139a272c1cf829708a2051a6b7c44d0e15334643689fe82ef002c004800d02ee26ec46289c5137e00a401388f311d623b447889ef1406282c00d912319a243cc44d89b110ea21dc4db89e91ade44bc15b912d1c3244a407280f701de272c30489e10b261b9488d81c51d2e051c1aa839f21e944a64e289bf06ae3f3c8948e97226b131439c4fcf8d2a3f3a896c00900160034501806900d61a1489a808f178644b2898c0f70bb544be1e287b9079e1f0c45750f3801a002c00488eb140610848744177805200ac1a3834902ee110c471411193aa04444e8800d001600244368a0b10ee27a4871c029001a002c004802b10ea448c1a389b707260e544d990cf13710f6e48f897307b505de014802b068e115c1a44111801a002c004811110ee286a088c00d001600244ea90f310da282c0448027005604440bb875319a227ec40c89b704be1d944e6831f053533463a9802d00561da466849e5801a002c0048875225e26da0bbc00b001a00244368a0b06e610ac0ce87fb138a26fc034801d00d6438c4f288d102ee18dc33e8ce517de1b144e581d710ea26dc743913b2262070a89dce8703ae06744e289bf0052009c006800b003a)) (q (ReplayFast.packedGroup 6 0x2a12722c09f013a39128cfc7e3093e1edc2be847aa33b106c8ce8189177d46761c18344a3370c7c431519987f22f128cbc3eb07893ee61ac80f501de0d540d3873b097e301486d8c130402248c7dc519591961a9a7cbcbb11f2d1f4e32485b917de030c3e988aea327065c669801701bd464615c87bea3130d1c1a181952311463e1a1918d87ce0fa4039518b868e0d0c395872f032a156c8c4c2dd00e5461e3a98a81230b42cc39549af924226ba5f0c7af05b62f847235183856e20ac3dc5181856e0f1418087b8a2ff0f1c1e68199059e01ca8bec39b073a01328bdc3e302ce066a8bcc6c102d618ba8bbc55d033201ca8bac18702e545ce8b786751c5a31f48b8c3ed117545be45e88b907de31f28b6cbc507fa22f28b5c5d10e4e0d2268bc7cf1a2d45a652e8011001e004c507516791fa0c7c43551658b52241c38847d3858e2f2c2a287d2a2c7034c06d8172a1cf439c317516194a20044009800f1371457e2c886471dc545760ca80dca2b745641aa8357047a03bc553515997d62d7a8abc50919a5009e1078026982f11c42ec40098012305a86ac00921a9435e00490d6a1b3002486c509980124262627c009189d438600490e0980f00246034f3d80123cf2859c009216531ee0048c7a98b3002462c443b801210ea7e2c0091f8938d60048e349f2300247c84f3b80123cea781c0091e053cd60048f349ea300247a84eff80123bfa78ac0091e29021600480849dcb00247724efd80123bf2524c0091491020e00480828077002401d40878012021a01ec009007900fe004803e8b3700242cd4a29801228a2717c0091c5d323e0048c8e9c5b00247164e478012391a26ec00909b9388e0048e2299bb002466e4c7d801231f2626c009189933260048cc8987b002461e4ccf8012333a5eec00917b930460048c1097db00245f64073801201ca5efc00917bd2f160048bc497cb00245f2515584062f4a8a9c199031a0f22877d0ef0b7545461b980ef1dae2f8c1ab90a10bba0d64852873720a5453e2ad84aca29b12b42e8514b8c1203728a4cf851251451e3048148a28b153429c5143831605c28a0c2cf0f7d44e63e28718a25f106c7b15125832e19f42e385c30a2943ee16682ba99c3338487d88eb13da0fd41a280b11e46230431b889d135619942dd8a1699c343ec47589ed07ea0e54227889f1362338479188c099c3002462e8083134233840c68173078a2f74880c2cd069133860cb80df0cca338287fc18f08d143ee1fa8f23117543e60c981e6a1eb06340b950e986e60cc26ffc3931bfd428e2b290a29e4700243f089b513422f141fe87e70fd21f6c01f8039010e3c8c31b86791c5a065c50b84b10b5e0d141a4822b051616e428b848d13793c8e00489a1178a0ff43e187e10fd21f6c00d88bd1e4623ac5095095832e419e1a28349073608aa791ca1307fa27b47918a0b072e23e4832c8bd1f5b065c1a24f23936a1da47918f63913e26c2791c3fd1e460e4c1158349032e062445e844f18b93c8e4da8ca11dcf07ec38c49f3801227ca771c6930db9371647488b89797123c2438bca940f20443a849e993de27a44fd8a06979b17742b385da93d31c6451389e8940f3d8c5d9826905862f4a4fdc23b1f5a1cea4fbc0ed0bb6069409049f391fe419a4f7c20b13d308045e649e5840e0cd24f0c42713bb0e2c1b549cd81de04822fdc7db10c100b63ce88948053209c887402787ae0cc200ec8450e19002600489dc801b1a242ec400b9dc61452004c009140e21e400e4009a0ca27cc006800b0012009c00e838f14160e0c4dd838b13664414106838d137200a4006800b0012225c44f889d0662280c4d582c90bf600b2013c01d13ba21e45038027083643e2013c00d0012002c00e8879140e277401389cd21d227ea4e6c027001a0024005801d10fa26dc43f89e910f2281c4ee889713ee280c07290f480573c6c2ed4027801a0024005801d10fa26dc83289f310e6282c3ab8ee7137621fc4f48879140e27740148027005627945018dc5139a278400d8c730ffa27dc11880e5052e27fc2ed830513561a4c41d89ef0f86197c45c4dc5a0ca27cc1068e7f0f863c8c45d49e1a0ca27cc013802b212a0c7c4f08297097e371287ac8ff1cd227ba874c8fd138942563cf9100805b00b450b506988ce118c42e89089f4b3e941994fd789021c6a6e2c2311c49325e2c1851693ff1a742ed49d98b4221824e8c8a70b71272e35f862e86831a242ed402993ba00340058009225e26dc006800b00120d0450b913914160db477389bb06fe272c1be89cd20ca27cc013802b0eae00a430485f513b227844f4831f097e383414b4029801200340058341142e44e4505836d1dce26ec1be89cd06fe272c4e889ef003a00a401381511fae42540e289e90c6e325c36f49d9801a002c0048a0b20ca27cc3ab8735004e00ac30485f513c21e8c4f484bf1c1a0a724e8c60521e90d0600e834110e627fa30cc57d11c5110e32485b88683277430c89ef13a2272c1b6801d005200340058009005627641a089bb06fa27346e284270836110a6e2c01d001a002c0048dc5001a0024005801d10fa26dc65b801b13ee041c87f89e9192f1a4c87d49f7a0ca27cc00e836b046221e46398a0693b30034005800913ca280c1f289d9003a227c87d49e5992e00724e8c36d0052) (ReplayFast.packedGroup 6 0x2f232bc01502e102f67c180bd151a028404e870d0cae1abc6c946578cae29b437385ef14e201f404080a1013a3e0c38686d10c0a474a7c1c65714da196c6a34e8f8836391232bc0bd151a195c6c94ddb90e221cc5d04db1813a026c0318d4f82a2053c05480e28caf36c432b81171412027404d809113861b9c83186110c1e2a245348ddb1a9e2a143ba85b908fa123423f8a7d0b7602c443a8a81097e33a42ee80e50352029443c814714ba3a3c3fd873f1d0e08f45db8bd10b12248c7fc4e8f86da2a24542868710f229745408a690eea282404889c311c6102c70887c30a92374a708c7290e620a2c3d54d4f9bb6195c373860f14d236746a78a810efa2fd453e4d4f8cae1b9c3078a691026353a6edc0bd151a028404e8637236a1c326a7c09f0142219c3e18e8f127f1f6453e4657922a028404e8d4f0d0e1c3468e89151bb62a446a78687014202743868d4710f2297432b8a510c3e1b4c5448379127d353e6ed8a911a9e195a6f7c8791521376e05e8d8c9b7f24844d186a69963027c04d87530eba1ddc6c449998ad63f2248ac0bd122a2a3249fca09012203bc5f190a117ee2f340d5893f2329264623e8cb08caf02f45468657122b225c6f74657817a2a348318d928a9315942b58838817b376c05e45238a6e18b205ec6e723a2424c54480bd122a2944307860514d229b43e18ced1f0502f68498a8923a21f0c37391d514fa02f453885ef0bee29b46768a68817b473c45e8dbf21262a2453e80a1013a473c3868e11010201f42ea86d1117a0f3c30f8a9123a21f0c34386e70da6476c53686050c022944534876f0e32427c25b87c3114a28244e18207041e1f6c48d8a8513221a842918333133229b404889c3016202f42e8892d0cae11f42a451dba1262a24050809d239e1c3434386e70bb622f41e791d10f8633b45048091138629a43078a5101d2030467285bd066e27942438bcb041a245c0bf892523b3011c0934e1190ea38428ebcdc714c947563f091d09c232a0483191cf0142027438686870dce47543078e10a3ab418c8e780a1013a1c348e9c6871a9d424e373860314da1844528860d14d247443f08a7d091a33ec84951d19172473e32f8d46a39b1dbc60a51cb858e3daa8e4c1c90dbd471e056862ea38b23f46464d859b0a2a428e1c8e9117947063e18d451171344e3ed8d12a37f19946a351bd8b7229b28ddc16f079537fe04f809d013601fc1b6814701fe297412f837706e629545328dff14b146e61ec8330a36f033430d499782f6265c2cb51b580fe01f404086490c8629e43578a74a35b1a1c34491aca127296460e8a64a0e71d7c680506f82de18ca6d0c0a1013e3682678c09f013a33c2831ca710d6a41ca7f7c46b0842101a67ec6370b752e8604e809b00fa46ba4c6c98d20de26345408ba120c61df4542878314aa424c0728c2d14d2282404e809b0122270c07780f701ea29440a78149016233f47f784b70d4246cc5da4fef9742263454090632126039404d809d01de29440a480b10efa2a146168a691fde18dc6b285bb14d933f61bb8cfca367104c40288ce99fb01fc03e808114ca0e5467e8f8ea0c72e843a99093185a29a44c68a8114fa34f483151b190fa2a025d0cc2d14d226345409093174229f469e876f20c7418c5368a7d00fe01f40408067113a225c44f8a75151a29842e4847d095a1c5c23b87c30c661efc1e088c0a0c7039404e809b091a418a5d0cba11b1937c623e872897431f844c68a81212603945d0807f00fa0204394872b08fa07ec8d98f8f1be229b48d880b10b8e34c419b4df1813a026c2de80b1018237c28d9c72b0e5211f4072809d0136087c8d98a6d20c716f4058814920c629428d9c4a11342034c8d8c5cd2082351a5d0c09d01362e828d7c151029e02a408a4c8b99162a128d1c7e11519424e03f807d0102176c4ff8e691fde29d48498a789acb18dc6a3865b1aca29e26f3c3811af3010c0914c2d931a30b469e8fef0bb6263461691a301ca2a043c68a550ea634f47f78a7d0142027404d91af14a205246bc847d1bcd35e6058807f00fa02042de8a6d01b235e47c751af9502418e0779062a34726346168d3d1fde028404d8de50a353fbe050809d0d0e1a4c3848a78985b263454080a101361e04616851b0a3a29b425a847d014202742ec86870d2629e43848db58c6e16e25d0c36d029e33bc528498d8baa2824050809b0122270c8d791a3131a33a453491b114da176c2ec84b5098613146da851b08fa1e643c885bd14aa2a147f187fd119e069c7f7498d931a2e828d8c7350baa37dc3c884a7150a36d463c51af8e6a028404d80810ea61d8c8d38a68a3471a4c53c807d00fe020434e8a75013a1a1c05087092127197c6c64ba1a12629e43498a7d212629e42ea88c5010201f436787570e6a027404d809100fe270c5d08a51235e173406c8f8f0bb603940a785d9098612fc2628db514d211f46fb871b041a29541c891a117b62972849d1a30dcd2e8653e88c50baa01f40408a790d9e46bc2e69093022e1d5c03f807d01021c5c3e1889d14ea36340328067118218bc5d083eb200d46be03f807d010229b42ec8db508fa100c2dc8639235b18b453a51ab81b217328d4c24f0535468e8d18a64a34f146c865851ca34b139c23c87b6a34723fc6c651a19c4a12fc5348c730f3e))) (q (q (ReplayFast.packedGroup 6 0x1fc03e8f8f135e08d454087550e2e11f4532803115221c4c4a688eb117a33be1e78914935f01fc03e808114da26bc3fd8d291f1e33bc3e18d3299df08d45408755017a29e439d8ced107220ec2c582e319dd34ce389894d1a624472694c9af0ff600c45488713129a0ca48e0823515021d5405e8a790e7212d439d8a6d1106045c050809b0e3233b438b8839107607bc534847d090e162c15f8263042214544ad86171312175426349af80622a44389894d135e342652c8cf59a66351445e49af94da03044d78fb114d126be05e8235150226bc441803115221d5408b80a10136342438b847d19e9342605e888300622a4438981170142026c3e187b7080633d628a88770c2d26be11a8713129a26bc4c24cef846a2a0405e8a79018227945048091138639fc38c820f1f7a3f0449281c923b126be0188dfa930b12d405e8a7900fe01f40408a7109ce176423c91ac901f412431741ef83de1c623a3c9af101d08d669d80318e26027c04d807f00fa02046b58a89130a3e3c01887530ee21d5c6c491c514aa2a0452e8a5119de1d1c19883cf046a0d5c1ac840b082208c4530829b13820f123a3c031238a29446c48a5d1ad62a243ab8a810ee229543a9809f013607ec694829b0462342411ac0ef1bf100c66c6871319ea34f46b58a89010201fc03e89851f1e02f446287470062298452a820d046a29441bf8a6500ca018c1f283351ada02c453688c11d72174267ac08100fe01f44c28f8f017a23143a3803114c2295453287131cfe1f0c44b8a8d129a0f944604747913e29846c68261010201fc03e89851f1e35ac544823514a20dfc5328713013e02744a683e519e6297467a8d5b08d223f45428747016203045368e311e253f8610782c106613c4e70585d08e8f020403f807d130a3e3c6b58a89046a29441bf9119017a29e4504809113860cd4199820f1c623d147f0883b107e3014789893902fa061449387469fc328240488e391c793d162c588031071356e389894d14ca113c45e4cf5810201fc03e8f8f07ca33cc52e894d013e027404d806500c6019c231840b17ee0d545388231052e07ec11789c1066a35b400a8019079602c45368173208217c48a64cf3813e02741c5841b08c508d6532809f013a225c44f8a8d14c20f9411a8a55073e356c6794235810201fc03e89851f1e35ac544889f14c2299444b8a8d07ca33d411a8a6d0122270c106910506620cd438d82c90186363e2a2808e9ab735ac544808100fe01f44c28f8f06e6299404f809d01363f7c0fd820d14aa0a5c118835506b2102c07284631d76051a11acd6b1512020403f807d130a3e3c11a837314ba02f453c8d5b0bea29c4349860914d233a48d84235817a29e46ad85f514e21a4c3048a69096e16d408b82351fc2297405e8a790d26020403f807d130a3e3c53288c50e26027c04e8f4523422954018820d14c20cc420d8d8e9e8b020403f807d1f1e282403289c303f608bc198833503da06047a251a19ad62a2404f809b1a420a8414b8a81046246827f0c235010201fc03e89851f1e35ac5448a65013e027404d8fdf03f6083452a829704620d541ac840b01ca118c0a383cf1f053f7e04f809d013643a419a83cf0162118c7008146846b02f453c8d5b0bea29c43498d6b1512182453484b70b6a045c040807f00fa26147c78a65141202444e1839f071a295452e820d21d20cd40c08fe3018e25044a18bd1046a0d5420984151fbd356e040807f00fa26147c78d6b1512299404e809b131a29c46a48d5b184229746c8839f1fc229526c8c09f013a026c0a7815101ca3e0c6c88356a38b26146b58a8914ca1c4c03287530ee229541cf91d11a5126164c28d8c9b1335ac5448a65013e026c3a987710eae3622747c3831d1d26165328713129a0fd4460898514ca0fd48e291e100c6476c1a480df01560f1c8f2c89f14c1478e3b487c30e31476e53287c31ad62a2404e83f5013e471423488fd23c62a128e2cd6b151229941fa8713129a476c3e18c8d238a113c542834323c71da477351db94ca0fd48ed51e194ca0fd4389894d1ad62a2404f809d072a11b447e8a850ed2477e1a181fb1a1a1c624c2ca6507ea26148eec39521bd26165288a6507ea38c4389894d238a2a148ee80bd14f235ac54485b50ed226148ef8a80930b1ff438c8a1f0e7620ec41c8f8508e20b8c15f82630612164c248898512dd477e05e8a7910f621f45388ed914b947766b58a8914ca1c4c4a691c5150a1da41fa8e310e2d476e389894d118138c6389894d1a1935ae4378d6b14d2476c53680bd14f22a044388a710d2612fc8ee860b14a221cc7188a5ca3bb35ac38991db14da21c405e88c5010201f43678d1d00fe019c2e484ad08ee18b4707c89d14e937de00b80dc9ad7476c536886f1502383c54287fd10e629744388a810c0e35ac6fb4e0f90e2383a8edca6500fe01f40408897151a30747c791dd06da0e841d191daa3bb299444b8a8d11f2027c04e8d2588da0f9469251db94aa438c52851d5a1ba432c28d51d3870e0d0a8e8d093045d473e0f9822aa36b02f482851958f9224a2849c09f01360a840f9829ea0c70a8414f81f3045d412603e80632092005415c8170a09301fc03289a102de0aea7fccf7712493f2612f82969f0702c419980d914b1245682483328dcf361c53840bd922a) (ReplayFast.packedGroup 6 0x358c1fa83e5105a29843c190509ae3005c0b84d6b817a29e42c985d51a921d4c3738839151a1fec5328d63806229f403f80650fc21ee47fe873103ea0f9415d4d45945e1ee269dc03114fa02f439487310f320a2c30a8db09a6723ac1f28cf09917039473449af806229f404f809b0f06336a373cd6b017a29e43738a6d0c92019c03188a50d0a01fc03e8081112e22645488a75115e29941e7842119e20f1c1e290490a6e234c316491381820dc419946e7806229f44d78a890dce01fc3cb8913013e026c6b1829f212621cc12f49af80fe01f40408d451f1e34cc528837f1916225c4d78a90991702f4699803114fa322c2e884a7110634ec2e64d338dce360c0188a7d1a661b9c6b882191342244c0668dff03f6020403f807d1a8a3e3c04e809b028e03fc52e8fdf14c935c6040807f00fa35147c78d3312262a0405e8a790dce00c453e8a09013e026c0488d71016203344d08d8305420a5c3a987930f3208c41268a8514d229742c9837310720ccc1ac835507aa42f26b8c6e71b06244c54080bd14f21b9c0188a7d013e027404d8151054217d430487530f2629c45348a85097e164c2768c8b1a1d3516373803114fa08946a28d5581b20e641a34d45806229f4373822512262a045288d550e5e1e646a24d55806229f44898a8114a2129c6a2ca69112e2a4443c887714ba37345384d3b9b0e186a699c913150202f453c86e7006229f40318017094234cc2ea8d711a9217242e890450bea29a406e82250e5e1e4c542859310721ff46fd4d33806229f425088830dce02f464585c90ba234cc11280d90e5e1e6430d4d33806229f42508c8b0ba2172400b891300fe01f4031808101ba18242728a391a43226453a4c8b8c6e225c44d88af1522299453083cf1b7233c2636c03114fa1e0c04f809b043246a2610c225128f0e4c1a146e7806229f452a86e7128e2a046108a890eee322a610ca550dce251c540803114fa37b453487791915251e0188a7d0eca1d9c5448ded14d11b9e52a8e051512244c540894714ba342c4a38a5d06ee08f437384b5006229f4050809b097e29a425385150c1225366818a50928f21e46c94913912e34ea340c9031e9100c66998030818f07d4115403180622a443408d45018d08d66368514818f1a0411a8a5100622a4405e807f00fa02045468913105e1f144888da71f1e031c1cf8a551cfe3702063c08100fe01f46d38f8f0d0202f4489882f12222a343e2894d151208d4528803115221c4c53c80a1013e027404d8091138635542108463079e22bc38c86370c92193432781fb041a083c38b8a6d123e295423e894705420a5c1188c21018e297469087a3130a36463048514818f0dcc1ac8333014a031a610c23514a221fc2fa8a5d184236426d3c681017a244c4178911151a08d4528803115220e546b58da188423912489c6810062244c5484d858c1217326bec48d03f616fc69ac0b10695342606c85d099ff36e42e84cf585721ee24a6c681151200c454887691227369c54246819512244c3a987690d01244e0188a91129a2a344898d3514c9244e53280311522020403f807d1f1e2a3411a8a5119ea0e7c4898a5499eb027c04e806500c63fbc23649139afa244a4a6ca891a1229a4040807f00fa33d47c78cff14aa1c4c4a688b90f86244a67fc23514a2360c0188a91010201fc03e8cf51f1e33fc389894d1b0a02c4040807f00fa3e947c74d9d802a038a6c2c08100fe01f405e8a790e26253411a8a51013a026c731815101ca17fc53885db06821a1c53a8d85238e04526c2c0311b0933d60188a910e26253467a4d118732182406c8c349a1300c45488713129a22e43e18d1114aa244c6844d1180622a44389894d151222f41e788b90f8608d4528807f00fa02046ce8a6d1a223e3c67f871708fa3e0c2e84d119b3a29b4389894d11721f0c11a8a5107323b9c6884d9d8e26253445c8d898f8633b2340c681150935f60188a910f8a368454248ed8f8a39fa11ac031152208d454288ed1b4e00c45488da11e861a02476c8ed151a08d4542803115222824048807f00fa270c0408a6511e2368434087530e2e35f47c7820d041e081c52a879d0f3e2a24534837f1a2e120476b889b125229845e88cf1079e427a6bec8ed151a00c45488a65046a2a144788d359a6a35ae44d8a609a6b0f7c6784ce79826131486349af91362984040807f00fa3e3c058900706660f3c6db83c691db08d454280311afa2a42340c0311b3a2a4211aca6519ce08d454089af151a1f143aa8717227200c454888ed1ad622bc44d83cf058a2984210868110ee027404f803115221084231823515022a243aa847d105e1c4c050809b14e226146c48a550f4a083428b8a5914d23a3c25f8d349b1302f453c809100fe01f44e18081072633cc7c7915114b935ae6738031152223b45448235150226bc54687c50eaa1c5c23e80bd14f218dc3248a6d0ba202c443b8d8906f2352a673c235150226bc54687c50eaa1c5c23e80bd14f200c45488d33151229946738d6b0c6e192453685d1016221dc6c4c0bd14f229c443c8a5d01de048436b8be29ad71f140188a91115e226c53083cf19e1356e123873c9a7b200418449af935e2a24699c0311be926be0188a9123ae00c45488713129a33d44d74d2991d632324d7c03115221c4c4a691c10102)) (q (ReplayFast.packedGroup 6 0x2994504809f013a026c04889c310f229741d6823d06b20d54072840b034e253454688eb1a6611a453083cf1eaa1034874833303fe02c40528149228e17fc5368a7101863ea486d89a18d2217624a6c03114fa203c5348791150a020403f807d06163e3c1be8781150221e452e823d06b20d540d387531412024444d894c867b129c2e8406594ca0cf46a58a65067a00c453e880f14d21e44542808100fe01f41858f8f06fa1e0454087531412027c04e809100ca018c11e835906aa102c0d3846308d623ac20383b1129b3a5c6b4433d806229f44078a690f222a141858781150202f43a9826111062a4482887fd14c20cf420d8d3a867b02f404f809d08c639ec235430b94ca0cf4544830b129a29541bb8a5d1d1e298443c889f15212536185836d101e29a40188a7d013e026c112879905410cf60188a7d101e0cf4534430b806229f44078a6906160cf65328c1d151a1e54684430b94ca00c453e880f14d2027404d8a8913421d4c3cc87910f0229545428a81185a0cf46d78d3f14da34a45468d1f14ba08f41858a510bfe0e54142814e861735a437387cd017a29e43248a090122270c3ff880110621b7437281a503960c2a19eca65134200c453e880f14d230b403f80651aa61fec6a387b9129a129c398821f057610841ef8e4519e20cf467f494d94e2354c3fd8a65134200c453e880f14d230b43c08a811a8e1ee43cc8a551a3e297411e8ba1072a25325d0c03114fa203c534807f00ca368415d821f18da1cc42848ba09aa729944d08753006229f44078a69185a1e04540879914aa347c69dcd6914b9347e747838314c2338c6a94c2d951200c453e880f14d21e043c8879914aa1d4c03f8081152220b46168d1f112e2a348df8d629a3f2a045428a910ffa2a2405e8a79013e027468f8a710d26263444b88cf0c2e2a34205839507ea118a68fca81150a2a443fe8d691aed30b64078a69152214246168d491b1926865448a65101e29a40188a7d017a36cc5388d1f1522263469d84a7093629b46db861713420e5410f8d949a3f00c453e8d1f14ca36e46948dbd9a122a326dcc03114fa203c53484a71b2711f405e806300ce364c3424db7951229c453280bd14f2027404d898d0c2e0e540658c8b028d36ce53285d51a9236dc6d94daf8baa35244078a690062413453e441188220d526cfc0b10689342637387c3101e29a40188a7d0e5234242538a6c9b2b00c453e872f20f60d1a684c03114fa02f453c86e70c921f0c6f885b898db005410f8e22901f203c5324a2b816216fa4e5c4bd1765203e6a389cb006229f4050809f101e1e3c481886a901f34244e58c6d1b2a019c27484ab010201fc6cf882d1a3a00c453e80bd010221c43dc8a2b1dde203a6cfc86f139536566a38d0918da272c03f80811b2a240c6cf4d9598da272c684807f010236546cfcddf176136560188a7d0142027c6e74c6d90da272a52ccd470e55272e684847d017a29e454489cb14b22a142c9877509da21dc6e18a7094b3296454686e70f86272c050809f1b3d29666d789cb9a8e2a444e58a5918da2a146ca83f5223531b605e8a79139629642c98c6d1b1b36346dbc03114fa0fd47fe4c6d817a29e431b8ee31a91272e544832913962a346d78d471b6e31b45424db7951a00c453e80bd0142027c47e886b0f26414453083e5185531b65468daf1522351c05e8d0909d201fc03280671b6e1fec3fe87b917622a0425591bf11820f9453082bb18da41426dbc0bd14f21dd4684847d0b2613cc5468daf1522351c5048091107a36dc34986a10bb6233c3719015023a0b940d38dba9b6f2a345488d4911820f948f24daf9a1211f46c98d471861364e31b91bf2379272e54480a1013e1b9c3e18d9313962a146cfc8f11b3d272e37387c3017a29e4684847d0102019c2c9877509da36bc3fd87b90f6e2ec429c904910ea2a0425f8a711a92272a6d7c0bd14f21b9c6d788a71acd36be37387750f9a1f2c05e8a790b2620f46db83d90c9e1b940bd8daf066536de3ba80bd14f2164c684847d09da159c5048091138624a46db8c130d2a36f26dbc77505c61cec6e04d8381660cd26b2ca2f078934266848d3b806229f468fcd470e5134260188a7d0ea6347c5388d0915121e3c3bf8a85150237d463cc4bf18f1342605e8d1f14e213a40188a7d110634ec3c1877d150a360c39188751522263430a861b1aca34245178da78e821ee26c1c0311b0629f269dc03114fa34ec6c1c7311a8f00c46c18a7c9a7702f453c8db7110613a43d58a811a3e29c40188a7d044a34ec6a38d6b1521351e040807f00fa36bc7c74d3b817a29e468f8a710ea62a0425f8db7150a164c0188a7d110613a43d5822509e20a2c39181fb1b4e2a446a5808100fe01f47c78883013e027487483cf066a34ec5468c1b14c2299421084629a7700c453e80bd14f23ff431b8d470cca1b9469d811f14a136de68f8a71150212fc3a9803114fa1e4c52a8db71a1629726dbcd1f14e22a046f78da7817a29e46b5c69319d1347e0188a7d1ad62a143c787931512295468f83771aed347e6b58d1f1aed361e00a80dc9a3f00c453e8a850efa2a043c98a55047a0d542ea8d4914ca36cc49f8c3111fa347c548493f806224fa6c1c7c30dce468a6b5ca651ad61f0c6d980bd105e17546a4803114fa01fc0408c311ffa) (ReplayFast.packedGroup 6 0x38043e187e10fb622dc5e287e9031a065c1c48def07960d2415c81fb0456419c1c98e31164e38dc5e48e45973222745b74e3796e222745ce4e318fb61f843e18e2310ea2e8a711c719164d385e018800f00263c8a1c4c0311bea38045e28197116e1f6c3f087c3071237e478e8b11163621b443a834917463b9a702c7bf0f6e0bec15d4e01871222ec1f583f5160937fe0188011001e004c4d843899bea37e4450838907ea2c8a6fdc8dd0f6d28c617c82ba871300c44508df51bf2301c33c8b49076222ec3ed8dfb032e05e46158b6b0f863cdc31b838915ea28c44368b70946322843b487190b7207ec243848f069616ec5188abf07262c8a518c36d114228c45398f3713de029405a8359154208f41ca8dfd90ea2ca21c4c349068a07ec1c28389157e2dc43bb87189bf72c544508b6e9bf300c4334866b21b2301a6fac03122da22e26f7c03107d641946034ddf806223e471a4ddb874221b4574886f15c221c456c8ddf15aa1e846ed88949bdb00c42538fd50e521cbc753855d05b601ca6efc86d15d200b457184bf0ffa1d7c39c4ddb91f2373e44b8ae69b8f08f43b3873c805b0e84481802c9b8715d423c85389b8300c429780730cc236f60b0862e81732f4c48b80b902aa029a6ddc2191e012f2e0db8bca9b7318d46dbc3c30f7d36ce18082f90f7136c60c3870c9b5f059c1e54da185621ee252cc79f14b136561bc8ace9b2708f412182108b1f163c24584ec9b1b078c3874d778096185a6b1c79f10d5354e21584291f1d352e18e846c9a9307043864d47837a02ba69fc7c30b06218269dd1d500620a3c0264d33874a30d2694c56d1fe1349e44b8ae89a4b0b2c19046f380621bcc0f084dd10cd347e127829c9a3b15ec03e4d0985b20f1267fc0310a6e14bc0b3816f00e62f840424cf380621e6c2d4860d18321c1c1d183a1009a437428d8cf188ea3332675c4bf0eb21ce2671c6890db932c658a8b11156a23b45894c6f9622083455a4c6d837a10da628c6350c5a06340b84c3380da1a12616cb150f8a2c4260ec89b16092f2e056817097431d643aa8b3e952300c400790988c873b245a5864316d12a3608080e302a12a2654086350c5a0634542c5550d092a062b6854b0b5d29f620186350c5a06342ac868494f306542044a7180620044009800f140529b62738a698a32146c2a984b094cb0bcc14f4a6183f6318a52ec04b05412966025829e8fa70bfc032c03100c9008619780208cff00c40c480728cf719ec037867e804300843e94a559e7e3cba4f7c02313dd29460118bca944f1d946b44a09806e436a4f3c7d913cd1496292919e938702546dd49af93ea3da24c6c75b144d26162bf8efa929b1dec785493f8eb63fca407c09921451b9e1c59110861717bc835428590da434205ec2f71f7502860fa90fa813f02b4853409d8a3215bc28e4091806200440078013136d02060188e1680ff0334057407d806231ba032c0111f21018e5cf8e6916c900c60318a89010201fc03e830b1f1e00c40328a5106e2349a032c03106da203c53480631512184c6ed4031810201fc03e830b1f1e00c453e880f14d2018c5448ded14da1e545328091074629440328a8d0dce1f0c39581fb1ad901960318a8914ca019468e88f901362984436894c81370f9445e409180c62a24532809f013a381454688f91a4901960318a8910e6018c5448a6507420192033c64919c90196437809080c7203c534803114fa019452a879900c629b46a3898c80c700c453e880f14d2019452a879914ca020403f807d06163e3c04f809b00c62a3449f8a8500ce0db41b98dc7053e2974548823104aa32c471b8a8080cf29940188a7d101e29a40328a550f32018c54680670c6e02840fd8a588143020403f807d06163e3c0188a7d20120cc2033c03114fa203c534879900c62a3449f8a85013e026c0338a5d135e0e2c6588a8119c60a7c54882311c6d019e0188a7d101e29a43cc808100fe01f41858f8f013e026c03381fb05421cbc1cf847d1bfa2942033c08100fe01f41858f8f101e29a404f809d13860cd41988a5101620f3c1cf8e631c02118a031c0bd14f200c453e880f14d21e64040807f00fa0c2c7c7809f013a026c37386490f86018c0338a5d014229441cf82a1053e07ec118833501620a1473140a1810201fc03e830b1f1e00c453e80c11ada16fc0fd847d0e6502460188a7d101e29a43cc809f013601fc14f909304bd019e040807f00fa0c2c7c7889b14c200c453e880f14d21e6404f809b071630cc6794063817a29e4324808100fe01f41858f8f00ce018c2da88a50d0a00c453e880f14d21e64050809f01360db41b9837f053e297452882551b6217fc4c28ceb0b71019603280911b79270e040807f00fa0c2c6b68f8e931b203c5348031190629f2048c06514ca24fc542809114c209844a68d47006229f43948db91861253618591b4927f028404f893f11fa21aa048ca651a660f940328091006229f44078a691a8e3ff43948dd91b250246417806504c20c2c0188a7d00fe02044168d471fe90196040807f06160984532880f14d200c453e80bd0f221e040328a91105a41445308897151a0f940488d491ff902460188a7d101e29a4185898d0a12351c628406580ca00c453e880f14d2020403f807d06163e3c1be8781150202f453c82611106))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23f443352bb83f60a5a95cc0ab25314ade282855309654ad610d82dea567070495552b1856607e2957c433086a0042956d13f1b6600440e08db300224aae0dc862ea5533b6c953c89f16314a9658b8b09223a2a62951cacd173a2ba41be8acd17262fac58152a186021eda94fc90710cd4a760e081b90c614a6e94d905116314a6e8288ed4a53306240b8513d8aee44f294bc21703f14a565b38b9318ee2d12949c71716214a460fc887904b944fe29a913ea51f05340a7818f01c549ce9398b66a51b30f4460528ba38a4a261c183428897113c2258866a50f49c45cf5285912e2e42941c71b17154a06190890d10cd0d960fc83651101468e1cd91a2a4ff0e6c1a1527d97122e445658e0315cd49ee5cf8b650d262dfa934d26916b949e65bc869316bd49de5668b8b172623b4574527597322d843498b7aa4e72d146748b92a4e32e042218b56a4df2d8c3498b7ca4db0c6416f526b918222e41f2890ea4d31a4c5bb526786860d241cc80dea4cb15348c8526387de01ca930c167032a0f2a92ed25d0026497e007889b136149760c6806f21b2225c900925b8842020292ccbb706a917a60b388710c5e1b042f485e1001e3e4492c88c124ad49660078039079e3d540c881951f1e17340a48a17223a458292bd20124ab225c538525380e614bc77e52518f721f7426e924f9eaa36ba926c1b7015a0452925c9071b1949263ab873aa48f10342078bb2a48b08941c9834aa487072436f81a90249490635b86b324030044900523f8aa61564388523d862648ee211846aa4730c7c3c4829ea46f2f741fb866b0cbe271c20d816d08ca11a41c681e69f730fec3f988ba984f08f439d85691f720d641aa8c05098e069c61352358cca3e62919c86710c20bbc1658793064148c677e84dd1f2d48be24b85170a9611ea916c073238a474268fc2171a3d48ae2ac91c4997b16a465e521b8c02486a607c7830432303a4c8c839132213b2914c5f52355489e110834aa44b0414548522392d20c22910c17b1385487e06c8f9aa43b0bf412c4cdd8806145a4d4c8e719b91f5e03089a90fad486e3c08deca43330c445e83f9189d485e0839215871a0daa909c5cf1d4e0372908c25106d51ba637786e90b91483e1898296a41b14dc3db5203a3fe480a905c41b078d482661e88c2a40f0bcc4335205831e079a901c1c10afe0c04900c00f002627b28ffc57f03820c0400851fd816a27ba8fdc86910c20b5c19051f992ba24b28fbc5371c0947d6007803ea3e7004c0078011143547c60cb80de864b0a7c14e82d3064947be03984a90b9137ae1c08deaa3db0b4c19151eb8ade137a8f4c6051d7217328f3c04f029d479626885ec9b831ac46e051e1873e078c0a551db85e20c8a8ebc55d11f2475c234819300e6476616883c4a3af157416b807322a60bbc3ed8322a3ab0e8423284670632064c03951d181aa0d128e3c85d10a60b7a8e2c3f307e201ca8e1c62f0c5a059c8e0c52f00e546fe1f68934a37b19bc8e151b5870a435a8cfca9b06f22bb285bc711216e1c1a66eccdd233e46c645d88b90cee41ea671c63919c546b610c872ea35315343df51a3842e0d0a8d0c8bd1172467e3f8907aa33323e479e518f809a145215ac2b5002146364758f3ca3170f2c0dc8172a3130f8c1f08072a30f23048c2c3ef22ff0fb4039517d917a22e41f78c4ea2ef239c8b98cdd07da38ba8b9c8e7214d45be1a18d7b069142ce47d90b2a2db0ae40fc5151855a0f128a6cbc51181446e40a8817001d44460668d84a1f743ec5618765170543ee3ab8771158943d65be863916e100c6018919897c300c45f050e1806245da86dc03122f94366018917ea1af00c48c450d58062463a85ec03122d942ce0189172a14f00c48b750a38062462a4f9c03113e500260188008a13300c486a50938062435a83dc03121b1313e0188c4ea0cb00c48704c078062301a79ec0311e79288e0188a22a09300c48594c7b806231ea62cc03118b110ee018843a9f8b00c47e24e138062384a71ac0311c693cee0188f3a9e0700c47814f3580623cd27a8c0311ea13bfe0188efe9e2b00c478a4efd80623bf2008c0310021003e018800e802700c40094a29806228a2717c0311c5d323e0188c8e9c5b00c47164e478062391a26ec03109b933760188cdc98fb00c463e4c4d80623132664c031199130f60188c3c999f00c46674bdd80622f72608c03118210136018804c809300c40244c0980623022039c03100e52f7e0188bde978b00c45e24be580622f92804c3cb078a06e487a4ff586620cd438d81810a8a24b27f9c757041e1c6416483309fdf22745cf4fe9806201940078013002200fc3a84fe78eae1c5a5f8c39117e13f7e01886670cc601ca7dec19121bd3eee16c822e9f4b0b6c1a44f918062004c7f34e1580621b0c3628e149f0700c411291849ed31c2c38785550b593d56018918c880b0b640cc84049e8703541ca83449e5f16ec36f8fe302f604640e680c512862552789c031178a1ee2421c03107de0fb41df807317ba14bc318401d90860072785c03100263fa277dc225230d1eee0e087ba8b0f12f42c384f09ddf005c00a84b100e208ba764c5cd0ba218042564eb9806219b433880729d1f198c3194e7b9c022e7c718c89916e9380644b889d16e537be5cb889717310e260188df51bf2) (ReplayFast.packedGroup 6 0x210e6d988810bda06f45484327885e106c19388430d0a0a240b38635079614d415c932da4ba29c26cbc559261643543428009089e243a6a9cbdd07da3f1221cc8d902ee11f421c484397ba210c655443988420d7631b8d8c82ef23642ac835d0e4a36cc6a9933f22ae4cb43bf87970f2a40dc027865b0b8e21cc21c8441037a06cc4388177029241445758ab515a22c4c5858d9715314cfe00c92ad130a0704009532d91b2354c6d9933f0cb64cb40e08a49088215fc43f86cea67f23646a9933d8c6e11f42dc9318a67718943db857f1059455e2e09156a65b354c1ae8db311b24cb433293349f7f226c7df533990f62c2a99ad33511364b7299acedb16314cb6392855908fa334c8ab84f90f021e643c8932d088206f4999c5ed11014cb631b92cd25164c2c487932c9aa723646a9862511c21eda6a9c35d0e4a23642ac863708fa21dc95693330cb6334c8ab85051b664cd443c8d53085636326a9cdb3081610dc6368dfb0a6a354c8b491f304f2458299ac879266a10dc8e2844d06854cd60d988d50e1d4cce46c8db3266a1994990842b266637ea99bc2cf06914cd61ae88d91b66156431b9331085636dc342818d0c6a4cce29a9322a66311f46c6532f86ee2faa996cdf90d094ab600b853725594ca647c8cc8a64b414458d531d8cc201ca97bc08525ed4c665849313913e2d5a987c34906860e1c06f530b832e06641a452ff81164c2a97dd1c524894b3682892a18b722c22226c44d089e1c3a94dc1f9010936de4758cc89b1b16e458f4c6d91e636321b2c387068d0d7646c836503821894950835d176210f62bf801286bb23641b28625254207046368fdf1d6619942e3865b0c4e4bfc2ac84ad0a1a36dc3678441087a3b942bf87bd015e0284165835d06c64b9414b929a9b6f23845244c6d999a00644c2801286cb4bfc46c8559210236dc284850d0a0a4c7432d86670b8e19947ef849918da0d949668fdf25f64c4a984c71b17114b3697d887325994bee045808926324c247ca52cd92124b34180843d1d664bec0078d570a6a1e9431a831907162f2c0a68e4d228211b2759c2af1d660042966cdb326490d967ef86650cb61e6c3c3879f11024ca440b881506ca10946ff8011259a41421b2d30f26320abc1b2821b26574144582532997aa3e5498c930f084642342258dff08920d148285319837a4c62636c8d91b6e4c7424c86650b8e14142ac908118da10ac2149327a64a20a4991532597aa4c8e97e8a7098db21e47ef88dd18d94c8660e8b2ea63f0f545694c6d9f2a37ec6d98629086e31b498b531d8806333400b92aca63723c4846531983724c5e0578082a62b2c045c88beb159536de2ac84b31f6612b43338635002e36da97fc87711b24bfc0e08625254221fc22052ff91b2156484092ff0a1221fc2f681bd262736cc22052ff8ab212cc7d986670b824bfa988d1c506894c3e21e890d240f0c04903530d92064232985c08d08814bfe2f68bcb0c694ab631a818d1b6f06e40b848d9a55a23646db87251b664c0c97f84a125664c1c98592e726094c2e9838db317f6470c317808705620efc3dc82df109a4c263a0882ca60f237c8e182b111ba1ee2981cffd07da0fbc1de91a900e54bfe6db8db311b24ab498192ff03824b9c983849b26094c1e97f81c11b664c0c96f87b70afe495490152ffa6062364956852320732fec9824df39eaa0d226dbc8d91b6e23041f683ef077e40e40394db7a60637cc95988d925fe36cc97392ad1b6e1264982c9c513d936de7d98db70c654c0e95988d925fe36cc21086c301014c0693b8b98a5ff4acc46c92ad0a462fec31783bf11824bfc4f68085010e495297fd2ad11b22fec2918421142537ce46c92ad08064a74837862d1be61edc47092030afe004c4e287bf077a2302955c79b0f1620b26f9c3011762021246cd2ad1be636cc95584a1256612a498088d91be64aac25092ad256636cc9808985001e4bfc6ff53019b6618bc4b681711362062c46092ff9136280a955cdf31b664ab495581c1130a004c97484a525fe29c446cc8b9251a236297fc1c125fb226c6ff52f7801e004c50b86af25ed4aae6f98db3255a11f429192e90a12141425292ab12da4bf49468a1292db25b400752fd942e280c04385b90c9242b4384870708aa284a974d2df25d212aa97cc523142e021c23e862d0c5e4b7c0b885090a0a061c38492f7888642b26f9d2ad1be64acc6d992f7118222e497a844911b3236421e52f79b664ab46f992b325ea4bdc00790e70afe4ae49798f96a5ef4ab46f992b325ee4be424c92fb9db6280a97ccfb30c6605c40368e04a5ef4ab46f992b311be4bd27cbcf970f6d4bd6316862f1f664ae4979c5090b994bc61998ad0a5df0ccc57452ed973a4bae44b8b9a9be7100c94e92a11be626143164df3880637cc31952e980e23812973c00f0aee41ba972d1c51afd04ce0998296a5c72c5c970c89f173935be2278d6ea5bf153423b84aaa5bb3efc58c5159a2b22af296dd1c506914b6644f8b0a9393033c057471d8e3a272296bcb0b17c62a6296ac08d086d4b4e48688670f454b466378ad0a59f2c0c1b98ae8a59b0e0c52052cb8dda1bbc43352c987320d12963c5050aa616aa962c22d05bd4b0e007801aa5832e9c59652bf86ae2c0a95ec8fd257a11144614df38026003c6f984b0a57b)) (q (ReplayFast.packedGroup 6 0x92c0fc53a388fa4e1c9cb53a195fa2b8c9cfc37306654e5e0079396a73b03449cb939b90564e669bc8084a72f29c40488011136a4e5600d93938f8a3f9a778cccd0962100c03780711de109ee662827b272311f43a9938b25b94e3e10a81f8a64f451c0a6839f03d1431e044882c84f7331488093710f4629f4251850509f2143423e875310ee09ec31b85c71fbe4e0c43c9387264e067486387fb271e4e2c5c48a0115162d945c88b0115ce1c6c92481fb040e08c412287391412028c04182af03f14e3e110834925b64e361e78b2f270322bc44d8c2ca18f06749c182bd0f723e549b982cf059a0b2c12f8083015e0d2414b80a301ca03f41b6938100464e2c58c8b89148e2a2c5cb8b6517222dfc5808ae7155a3f9c850820707a61f1c5048929218e304a9c5d3891136366c588538991362c529c3c82b05561ee29c2c16b01054e0e5c38b9b1b362e529c0d3090e364dfe44d8b1084f718bc316910126e233143d1850914fa128c0bb847d0ea6173497a935f0cfe02ac0d787fb0f6a020c10a88d103f208c413f827b08d64dfc39d8b8ea6ff4dfc5c4924917214dfe9bf8b2724921f145c6537f91364a4a9b8c78d1aae4db47d984ad26a61edc747806f104e06ec9a45101998a11f43d2936d26e2171c7ef88750f4a1d4c9bf87410f720b3c8805371998a1eb43d2850926da21ec251847d0ea64dc443a937f0b9a034c06d87411dca3e54039537fa5ba414458892d1185a1c7a9b8ccc50f5a1e94284936d094617343a0935ea6db355c66684b1080601c43df9011056a38129b5c22106854d8e1a2828b0691420635886ad00213316662934d1a5642043cf84af189a4cce59892b5913e2c12840d361198a4d346958c57199e230442488fb26da128c692d07b265533160bb847d1a4a4dac95a855922ae33347ef8327210212b46d3831d0f0e4d8c8e2937126fe21242348cc508ca06d41c19332a6ff4d8c7ca808325ca4dee16687b8a6e315648e28ccd1fbe0c74193817726e221242348465072a43e29b8c559199a3f7c2e387b9059a4b6a95ad36b1a4a11f49bd90110a5e100c7d98da70a121e1c9b8884d0f6a4dfc9b192b50b994dfe0ed9164a56b036c06991c500e64ad40415371a6f640447d987870a1214bc6d384031a4a11f49b9862f0b9a1ac49b180db01a64dc29bdd37b1b4e1e7c03780710a9a3bc49a9537d9db62e7a9bdcd2526f6205c40a92a924014dee9b087870a0a14249b58d2526da128c3dc85cd26ca14d49bc936705560b2c166800f240202446ff929f1366282c828928b2356283c7868f4aa6f30ad43dc5377837e02ba9bac2af0f7d4d7674c8866a5034044297808926e618bc0df86b1015e4d74940537382c205ac9b8d35d00e54dbe40a8080a6db100c3db536b9a4a4da69548b30a6c741449b1536780e60aec0688084a6cb18b49aa8632a6c33ecc3d488110f6d4c7e258840300de01c43168ef18c663bc498dc0151c0934964098d250ab233347ef84ad0a0a4c6c6928879165e156443a8813199a3f7c6d385c708fa1ee416682cf06924d845964f97801e3c2c6ff8f911f1e26d498f8d609a4b204c0bb8bc31f2e141469288f111c6423443386c5062e1ee400882baa6c33c7c9b0936396222ad4968899b16254d865938ab7149a2b4a692cf970f3e141428488130f6e1ee429784030b9a4d7c469886705de34929afc62f25ea19fc055935d9f2a020a9adc0d314254d6695c83489f2f204c7cb535796ca2e446748b42a6ab06ec95c4a4590fa1ea41c2912d04ee0daa4eac151148a27540a653539f6612b49a8c5590c594d3e1068ae6a69b1994666534b862e219a9a4c00f02e136e68e291dd1c9a11a2193c65b199905de0bb843d064d23666b38b1c8f170e5c1a24327864e05dc46c8559268e1e2c392877f206e3f7c4368d968f1723642ac8327268e05dc84084b1095a3f7c282878b1b2e10cc21084351b714d1e3c7879b09590c9e0bb8327087b11dc3df8db317620f0c31a81c108794d1657c837315bd4d0615887be89c316e45ab432782ee23642ac83271fbe4d042708da7268a1e0c6cb534591b20c9c9a0855909c2369c0bb84ad0f1a365c7ef534397162e646cd8b9ea58b225c5974da78f261e7c25644e189c223641938fdf02ee369c2538cab0f55369e46c8177064e3f7c27087a519570ac46d344e191b20c9c7ef8177258a1c9427083e1063a32aa270c8d9064e19940bb92c50efa129c32d93411fbe455c4869347268a21fc9a184e1087d4d1e04692c7240d4b1646c832726823f7c2e3915702ee156484084ad0f0e4d1c20e841f08360f8418e92c526922202962c2b11d664b129a4cfdf07c237cc8ee82cd0796189c04f85eca68f23642ac84ad0f0e14148409341064e3f7c332865b22ae05dc486920726864d16440842f05621efc29a8080a68721fc21f81bd038217b29a0c8d9064e196c0bb85590866108421a9341094e4d0c3c187930b6621dc2718db8a6870c9c9a084a7268621d43d5534391b20c9c0bb84391fbd4d0646c8177084210d42198559210212b42828db981022f56361882917a910e615888130f710c9e46c915702ee15646668cd30e4a13e43c087990f2210e4193866100e6365e6d982b10f721efc29a882c864f15646cb8326908716e450b43279b664cec19388430a6a36e299fc3c30c69) (ReplayFast.packedGroup 6 0xac433f413382664ba4966934d2627221445c410fa7b2043a774c08d1dd14be69b285cca5d304cc96692e9110a48d2966d2cd2669366617d913f1b314ba609987950efe1e3c9668cd325d14b364368132996332c45684f818f8a3e02950c35d169d236e98d8b6490872e5c3248b7a86bb4ecc5c8427b86920d0c1ce80de826709ec39281331086199466987990f220d7446d5157913e2c5a46dc65f0cca18dc23e92cd0cbe19942ac863708fa002448788db25410d7613d8133108611f46db866506b9210e99a887510864cd246dd2db016216fc989484382ee04cc42191571fbe236c990881311e242344718571258d236e0bb813304f6210c8ab84a710ee171c2ac847d0ea61eac31b88db25f61cfc9c493ef026a4be41ea939aa7df4fbc457883111362c1c589826f1615236e488873f27e2236c52453f191c61fec9f7c89b160e2c4c9f6cc471615455e23e86372542226c9f548438266455c32d8cd309f214142ac866100e6196c357863708fa4fb43878d8d03b64e1c5ea8eb3001e210a9f6c65b11e60d729f5c5b916a94f960418080a75b226c55a8b13144e2baa692c6ab0c5904ce692827b0efa04cc9d688b927ca243c946854d27cf1d043db53e5917223fc9994d2584f604cc9d688c127ce34943c992e909524f9446053e99642311c58e4d25917223049f387ab199e23ec770854d1a494f9e25293e5987a4cca9f1c85f08d54f8630291aaa7bf0194548836aa7bb47144a340ad815a00ea9edcb19161e192458453d9837e06dc31846ed8dde1bb4919d2330f7141a6834829108d14f169e2862ea7af035c2e653d581ae47a29e9c2ab061e0b7a7a5c3771e954f4615a929aa79f00ec01e89dca79b2c3c3498b0a9f433e8459553cb870a0d0a9e4c89b173d4e4636a883ca5d34b7c25592e90f6e1efc17d806f002a4e44045882ca78f0c2441e53c58d5622029e1ceeb0c594eb60999334a75714d4356862ca5371ee43e9929b105904ce09988b911a604cc46088b90c5e18b40c5854d00e60b3c4688f12a7372c1c5878de116254be656a8add1bc22b8289bc04907560a5a781cb5f17c62a9a6d8c83d058620e2286c16100e504d644d8b0a826704cc362827b026a21d4044808b0e4a11f43a991370c5e15340d7816b26e6020c3fd87b510ee23440fc929104621e642d6870d0a1a1cfe5cb8b7f17222d946f08b428a1b226c5838b13161612fc39f41358d8a44dc317854d10264dca099c27b02ee143425484a702661abc3178135178616b475b92f902e223cc6d84eb7801e0594149d38700e504d635788ef1ba104ce13d850d094e12a4392817717863c0c43a88771b521eac09a8293001e20ac9c393ad06261ee403985cd1d6e059409942938ea605dc13d87250a1a129c781887910ee36a443a87ab026a2f0c23e8115052618bc46d937926bf006c5068a1b137a37844db4293a57205c42e6818b030e0a4c30d41359786244497c800f10564e1c9d687b911c602f42e680510c5604ce30d8135026602ba97cd39b010130be61789ce9e0714345e192c704f61c9440993790f723c0c31788d310ce48cc18e831705753c0e40987b926f24e749d58f029d23062c7484293873e051c14984628a1b143435792f904f54c7e00890ad14e2110c50b52f7969e2d1c6748b328a1b09ec0bb847d10ee21d45e192f70a1214343cc84a510f236a497c868711a6236c31593790f724bc4007938705de01cc9af90ff015e039477b81dd235e0db498f93c18bb62d9287fc19521fd4c7e34380e5263e2d3c5788da515754efe06792daa5f32f0c97b84a50c5e4be446893790f724e7403993aba70e4d229cec06d02ca021415d53719e7e29da9afcb2f163e110c592531f8bb6110c5ad531b96b619245a352f9978605dc471882b001e004497c8a709b5336a431652f7a5be4ba417d8010a5e31b0c97b8a02a54b1194234839f1c9947e69528ad0a1771c6c38b87c9198b47e410841838b7a060c2dc427b84f64d3466292f1202214bc7d988c1187a142428288b92636243c35890bb0c5d4c6e13d934d25e240442018fb30a12410445c852f0d8a23449af52f184f64d34662931f273a4c6c46088b925ea0f3c37786ad20fe02c49b281950a5e3ecc039907b0a1a0b5416c82cf26e21e9478987d3052e0db4977889f25e14dc613d934d2636230498f92f511721bbc83f93650a5e41ec35683cf26e24eac00780111f1e3e447858d6113694c6e13d934d0962100c03780710c664c6c0b853bda5ae227c9ddcb6726db2c0c5f18aaea5af4b5c575531f84f64d34662936d0f464c7c25188b925ea4a34469890ea77302a401d531fa69a4c7a9b6c27b269a355c9b692f5276f21ec43a86cea76b0ebc52053b38c922de29d8c393068d4e460b882b50afe18c213dccc504f64e749c853af86d622029d6c2fb0a5e4de43dc82ab26cd0bee3db82fb0f7d4eae41393790f720aac9b385cca7530dcc1bf8a96a74f227c588539d864e1abc9a9862d0c5e142428284030e1206bc97a427b998a09ec9c8538b913e2c529c1c89f1625440644b92009de30aac9d2808484f7331423e87532706331488093710f461d4c13d84f90a0a2f5477886c508fa4e747ef862527464e2c53853a390563c629ceccc522024dc43d1850909f214145ea827b0d8a3bc4251847d0b9a4e749d18072a74b))) (q (q (ReplayFast.packedGroup 6 0x18bc8e1816d07820b64436854d268e14d409986f504ae4f4237ac54d268e14d404286f50f71235e2f493130dda04cc97888d702ee04cc087854d0c56100c7d991890a1217340ca90c091af05dc09985e9021e1e5497892df0a9a18ac1e691890562222c860819518b11bb6099817711821bb449a91c28deb20b4955877f1f651bb62f4886d02ee04cc7428ea08bd31bd409981771f0217a475486ed08fa4bc42a6918525024b1c94d93f68ddb1bd42f48ea902ee04cc7c0928108fa44fc376906f27361edc46b88c327ed1bb60bb81330dda3e02754c17702663e049408ea91dca369c2a6906f0c660f043de8813109227b445c89c49dcb3aa40bb81331f024a042f486f5021e1ea42828ee4a50346443158da29dcb11f4978854d230a3b9494d93169dcb4bc431583cd05620adc3da807307c6065498b928125cd3aa609981771d0a3e04099817711823a8440986ed0f6d17a67c086f5026605dc23e87530e4a44fc2f487930f323aa4978854d230a4bc43158da31dca4b1e978862b1b460f3415882b700e60654982937725cd3aa6754890b1dcb1afc357929b26bd17a63928f810dea04cc0bb85e91ffa3b943c892c71d530ae475481f8a58f44fc9638ea18dda3a82963c8130d8a1afc94d87b726f2286c4db89b3137a18ac25f8c711b8e283a772c5e91ffa44fc3928f810dea04cc0bb847d0f56129c966890ba7361bb631583c68bd33e04099817712161e4496392f10a9a18ac96f8da325e218ac1e685e9056206fc0418073032a02ba2f4d2f10c5644fc1e682b1056e1ed403992e707c617a40ca8ee50dda1732978d34d0c654b1e89f813310261abc3dc92c70562494c46983e32465242e3928f810dea04cc0bb847d0f56142428284a7094a461489f92cd273618ac6d1913f079a0ac415b807307c617a40c8819512161c4477293770d9d4b36362929b263e4bc294dc6c502de2fa49734f818dea04cc0bb847d0c5a18bc8e18f810a9a14d415892cd2696369c1e282b102da2fec16c929b02da460c9cb8f90a6974b34087813323860ac4317816d0c5a14d437a817708fa0f145fd82d9262e4c7e78a8f0100214c5e4dd89b5136e380c4d952cd8266470c1588177078a04cc31685350c5e05b48e182b10f721f4c3928bfb07c236e4509526584960c0a8a8c82111e24d2a6bdc62d0c5e15340b3807290bb00ec01e836d06e60dac50746f5826605dc6ab80290dea35ec42e82b9002243ce0b683cc9af71e1c6bd485d826605dc42e8741118246fc3db83ef0a9a01ca7c0c133238632ae1f688c090bb1bd442e878d1f664f9a42ec8750dea04cc087817708fa1d4c3d6850910ba1d0475087b90a9a100c31582b100e617340ca83c690bb2fec42e46f5826605dc37a87411e291bd6099802910fa21d43c08783009e1df46ab810f19563ff445c926b07ca0fb41d491c30d0e1bbc37a86ab0d624b9c8b491f3235e43ca655c133005221d46ab817719563a842a6862b078e0f34167807307c6065404081bf262d3a868379304995704cc65591c284af4ac412b80109b730ab40fc4a45a69e2b2a42ec9bb136a280c00d8f811365210e4218b50821f04cc0bb92cd021e15642e38fdf1eaa3a846f9410f821e222c96685cd01a62914099810f10ba05dca02935310da21c49328ee4948b4b34087860320fe034c06d817710da04cc42e8c93148a3ecc9fa4a4589463d5403991512609217639284a9111a4352087c133259a11f442e85090b8a36e47d9935320de043c98f8a44a6c30f7c8ee531fa022355c43a93f90d9d29163a987a9232226d438d81fb2762284a087d2cd10ba142409985c51b724d4c3438fb3202241bc0bb93e10bde043c3568a45263e35ec3d694091372283c5f18a1aa63f05dc966813310ba14242e28db90bde4f847d9906f021e29149a991910d0e26f44dc89b7141e286c0778e329b731c942548df29af71e249b0485da59a173406d885d02ee04cc649931f1af6034ca0093531f6640448c88087276d35ee06d872509521df43c1887d10ea43547aa80731af624241e283c7059636e298fd2cd0b9a034c06d8133192605dc98f93fb00e215348089265010a280c04393fda7de4402932c133259a05dc2e680db24ca4fea98fc47d27fa1e8c25193f71eaa4544039485da59a173406980db016246ac099817727fe500ca0387870f123ecc2569353202234942a9887d10ba282c4de89b91366286c50780ef1bcd2176356931f0022217418b90b6a80f05dc09992cd1926500c2e693ff01a6501c7d987ad26a6404435786ad260a502610b824f2561500e2e693ff01a646aca0194071f661ea402493532022349434386ad281226f404289b9136e286c71980ef141e0e149ef5409842e0044159824b062a0f1419d8296a80f1734a02c0db2801500e9ff80db0f46500625193faa7ff036c9fec4a927f73d5498dc93500e54b360998177263633349668cd2a7f3178431653f1869205041a1531f8022095c159874106054c6e0998c9302ee4c6c837847d27e246440428087263d4fde5058085010e020c9cb53f1826605dc98d8c9320de4fc49fad19126094fce0b686b10c614fc6357862ca5634ac400853ef9026494a9d9d191010e4e6e3db82fb10594c7e041931ea69b0f043df52cd8e4a12947aa92cca63715342018f550e4a4b361e283c71be6) (ReplayFast.packedGroup 6 0x502c5478a0514962e4c5cf8b4515d22c0c9678b99170248044578bef257e0d546b3856107ae06a41228243090550369628b30a817225c5c88b43172e2dfca04c7fd1a01501e1f091d8a80b1f6419c540388ca11a40ee83ac9f233f7c3174431886a10c4219800f1f2150069738bfaa7ff208418b83029f23102c219843522d202447c8932f1e154ff65a184bf16c94dde40f8866867304cc19c87311216354c6a293fb262e2f747fe83ef00e614bc83793b2a62f0b646cb93171ff935163c988491a89354e6a988b8a58f10bc21680109217324c1138bdc867304cc19c93fd258e4fec4f69377227a242c6d981c124014ff68c882b927f214bc29a87b9043a01cc41681671b66368a963c33927fa44f44858db303824952485d13d273614dc312852f258e242a9fec33902661d4c6f7889717221ff439d823127f64ddc9d98a030a5e14d415c81f9043a1ee48e18073105a36cc8a9537782de4ebc5fd86351b2e36cc297853500e64ddc00753fb8a6e11ec3db857d27354fe68c882b903f214d43dc82ff10594fd67ef85d0a7cf133423d452b8c5e18b40b3852b00e54ebe0b78bfb217e0f1c31a8fdf263a06642a78684a2ff4c745d54bbd977a021a5d5c70d0a1e1c2a19cc1330f261e449b4910f067248045c98b4517561a1c3608deb99d22d9a5d5d369221e48040b68bab0e62089c10f862f0c6a14bc29b807321b24ddc4f64baba6d2443c900816d1bd6368c5d54deb881610bc9514bab8e6228bc8bf8228867337ac887879302662eac398821f04b64f9c0e081bf0d821eec19c93aea7cf443c9b49254a76f059c1f483c6a45b0e549164baba21e4da45d587bf0c5649540e083cc9bd7443c9b48793026637ac9ac816d276e1cc4113821f0c5e18d46e08fdf0a5e14dc86c868514164dde0de9376a76f4da488793590e6205b451787bf276e14bc8e18a2f276e01cc9e8c19907954ede16c83caa6b3003c7c84deb8f221e4c099875326b21cc40fd8227043e37ac9db816d238618d4440852f085e43629dbd10f26d229c48e1925d27f937ae887936910fe470c44b8b9115962d0c5388b0102da08f431a8deb0a5e14dc5568073010604149bbc197015d4d663c8879302661d4c9bb8731145e1ee43fd889726b1443e40b910ea63b197498e5377a50a1e4c099936910fe1cc478f81fb145e225c3dc8acb15ce2c0440b823d21d229c41aa83cf02da102c1e44d099a1208a29b4c535102a1eda90ac41b24294d7e32d85c8a68f0e04556533d8b92174406c861aa66342fc7ef41ff83fe08dc0f852cd8a62004a619c07118654ade8468072a5570b642045281941e26dc505932f136545fe16c83c882ef004c0b686348267043c94081770265095e9a08fde82ef1d045d8410f821e05dc12b855909624adc5ee863708fa45fc5e782cf117623ac6c6517f821e05dc20182570ab212c48bf92b70c6a19ac00b92cd02e2022c9cd810f02ee100c12b855909624adc5ee8bcf059e4aaa966c10f02ee100c12b92b726822f7295bc10f02ee095c2ac84b1002e12cc28492b7080645fc31b847d14fa18d43309331259a05c40d7870f11e63632998c2570ab2043c0bb84b122fe29f433084030c6a005c2598509256e4b340b8808b035e1c3c770939a9ed3119c16a846a93cf222c4428f6882ef043c12b863708fa05dc4f38db71b194ba67798b3082ef4a049748477002e043c8bf82570ab218dc0bb8635031a05c40398685035e279c5e782cf05964cc4479846893cf4a04974847722fe18d400b8257031a05c4045939b25024ba423b917f0c6a005c12b818d02e206bc087855900e61c9431b817708fa279c5d88bcf109a0b3c2348d8ca59b043c12b855902ee4cf49668684a67b198498b8072a63f3d5413d528184ae15640bb928100e64b360b390d8a503095c0bb93169b4f2aec11e8af0821f043c436917f04ae369c33392810266005c23b863502e2022c9cd528184ae05dc9664da7821e1e3c3cd8fb322fe18d412b8559268e19947ef817717622f3c17d9341102a21341678013035e4a02087c2570ab205dc99e810f0f46126498f410f821e4d2c6d3535996ca2d0c6238b90a697204c5d8531f82664d2c7ef410f84ae05dc087933d0f46126498f534f84964e3a98bd31726814d2e9a59340a69b00fc01d85eca69718a486c410f84ae19947ef810f1b4e11dc9a093689b4f095c0bb931e821f095c99e865b1fbe45fc0bb810f08ee126431a87a9063a2f3c77082cf2549043e99e82571fbe15640bb8133021e369c8c482b11d0a08b4989533d84ae05dc250931f82664b369668fdf0f7e4c5e31490bea6270c748c482dea59b0ac47ef5287a3120f22940d36908d22244231517fa2fe095c312847d179e44f417d90c100261b14940928726794aae77088baa50f1b1431b82b117ba4a1c44b93eaa50345fc12b862505f644f400986c517624a043a0939aa50345fc12b862505f644f400986c50cca2f3c7ef82cb059e0ac40da81771dc211a49b4517f84ae15640bb862721b204ca8a1c6bd0d82004a860c6ad0d62004a7c0caf70c922bc2772c3df072e3aa61e282ef08c93a868a1935884af095c23b85e8953b2bc46818a9c926b0c4c231827f0605235e56b820d15751bd6460849d22fd1bb62b8857f10cd17a6808913f05f6004a12bc5e902661bb446b8bfb0c5a)) (q (ReplayFast.packedGroup 6 0x107c9ac423786721ea411b92991336514c3ed87df09ba2e247ef889b164e503c588545393360ce43d48237253251943328d1328ae5184a2954658672266ca1a54559fbe470a9a3c53727cd266e19c87a9046e4a644cd8665189a1f6c62b81331182515c2e888fb032a01cc1f6932a93370ce43d482372532266c3ef885310aa13747ef934706721ea497990511fbe1f0ca2a940f2589515656891051569503e0b3940ea5e73f7c9fa80db25e54d1e3008711031e41fa4cdd285046e04cc19c87a925324b14954889f112e28045458acb268e2b9c522837d220a266c7f98335066215140c0808ea68f2eb49a39454a8c74624a2052998fba14bc2d284a30cc6157a7fdc6931ff51f5604c80950dca29da161c62f0a4650842e89373253108de11b9013250908de11b83390f520b0c3ea943aa8c346143ed88c0932f18dc2dc86dd0a7a51844cb5453a0a22c423eac7d528a551460078f0a8fab344c3ed813328be13a43a99451215e1f6c4178c371e5a4dc43ea8637132e1b74a30c80728bb158c39c47d5914a20bca2b945d186e3c845698ff3041a1f5488249978c6e2f742dd86df0dba0af44cb545f8fb614bc2d286690abd517647e9208a8b714bc2d2855ea4c751048df9262a8af41ec46042c3867250d44d2823705864dc472482c306721ea43a992a9112e42bc5978d751e5a515c1b6837706fa2c04573919d08360f7c0388e8504563282a2bca47140213a4417945707be515403887dd0a5e16942af91910c6e08ac2dd85b90162121c1a58383160251666138d0aa8af28045738a451cfe3fcc3ea5455a87a46742058beb1601513e055834885870ce43d485a91eba0b0c1be9455112e16a47ae8b2f289e2b9a161c3390f5216a47ae82c328ab1ac43569454a56f137495b543da38a50f45df5455a552225c5978a71120e4624379c817062e107437984689feb225c54542c386721ea41618e490ea6510c61b85a91eba225c597944f288e2b9c3fd8ff4a8933d54a20c3c7287b0f140b39444858716a47ae87532892510211bc3390f5250f41619013046e514e6678ab6846f08dca28cccf163d08de11b8ccf14c508de3a9823b2886344c27482370416266c24394510d261a5c34c8939184a131c4638738846f1d4c68984e9046e51466678b24a15f227c85742c385864a127aec7dd026647e2161c2c3134b225c56542c3934a50f419c87a905860ddc44b898d9eba49ea161c75309d2225c545927b16aa2dfc11b898d04160b0c134823d1eb908de11d9443186e1a4c34b86991f8608dc49c49a586721ea42d4943d0d0e35d44d291f9112e2cbca27c753120e4714a2387fb109a205440b8d6914e22c040ed8d1a847708ec404873aa89b2d5424793eb2897151c38b5449812e024c3a98faf04da07ec11e8a5b2516298aa23c5a9120e4c6c3ef908ca63701cc0f0917ea33b471420d919d263551161588072a3f31f74297865d0abd26963a99443186e1a1c4179441112e2b9c5aa8a4506fa3fd488289fb0e361fec4038b2f0a8a47e44d286a316c9510e01b80350e79510652b837d20e150fe98e91c2a87b0ce4a1a943b999e2c9aa1ccbdd2385344e32f8d12a86f14bc2af5435912e2e220adc94f17a2056c7e94237984a08da8fcc9070b5217dc8fc87070fbe4c729afc60126bd35d63a9847d1aea043aa19c2cd018d3f0e34c8fc2846f001411b84c70e79421624787cf0e2d404e6678b28934f241c0f18cbc8fab0df43ea89a71262030c19a4ff5841a0df438d8487220a404c7f98ff4934b0df460989a51fe61f527facff5210a0cd2a18c8fb118550be0d7942d830e0792a11c987092147e648385a90bee1aac846931d0e0d33265618d6915f1120e266803e867347e424192a32846332447f87e106721cc49e29325044608645ee8e05285314bc9465423a3f22cc2a10c0d30ba14f16a14942ea3f34a8c24187e10e6250849fd9423285a089410c8223051a0a2c7028bdd0a5e3ff445c928d00e60f3c487819503224f142e8889f136247e407f8146a78b14bc039818b17ba4f12a16d2a309061f84398942128461d4c95a89f3286228bca1687bf0a5e4a3431b8bdd0cca0af49c5931920a2275c5688b0f10fe2c2c2dd8ce50d2639a40618a54a8630fd4a17c22717ba3ff2a16c9f30fc228bc3dc87fb20a22c4c575942b9ad22ad2a14c2d90fc2087c83d852f1c09509e113942597ba2302a11c4830fc20ce2a10c48325461fac19c94210e62089c10f8bdd1c0a3ff4297907aa843120c95187eb0e62351445c8fc505b22f72a09c89b1635120e241941326f9507e35585f70bd947063e187cd0f961cc45e98219044605e48e08e04a83b0e4c8244bad8c122eb2824c22520921cc2a0dc0ff007550660c68634a82f19fc2e84aef95aa0dcc577541595ae0dcc578437586ea0d629fac0db27e9504e24192a8a8230df41c08a94a7c3196c9f05405956a0ddc57552a38e42043a241c3390e461f8c83281672546120ca0692bfa312482a951c1671eaa4c2c95f4483867241943f287e3280a120c3cc92ed02ce4a8ca06940fa3124afa951c199263a2424a06940f2546102ca01915305de0c8aa07c89717222b2c5808b9728171ff45134483a5da059c3e1940d2312120c95fc63320d31ecc1e544838f5605e43a986370326199c98e81cf121241a4205841f083a) (ReplayFast.packedGroup 6 0x2e2c5ce92bd06fa2b343cf92f797ea2d1295ecb8b173a2ba45fa8b450f3e2b34882820d11520cc249fc10f28760ce45c583df127e4b9c6becb930ea6199c7ef8d75295613741588c9da5ee0f2a49fd43b07be043c973810f16ae50ec1ef8b9f06722e2c5ce8637257a2e046198c9d160624fc1b68377159a1e7c5a28d7d239924fe0878339171624fc3cf8b4528df1234221493fa8760ce408787530f5213a449f4c9d87be106c8ce920b1d0a15740b7947f13d924fe5c98b8b159a24fc31b908507be0ca45258a05151e327445784430f86121c2dd80b128d20d2c1c18b03184e3bb2a34c22b03ea51c264ec3b1140a2a3c1ed817909ba51fc0bc80730a9e271464e543b821e2cc297bc62902de4dd44f64c9d993a27b2973cbfb0a4627b415c8e85079606e40b384dd29254b2ea49920113da0adc8dd52bd8cc24c7426e92bd0562205440b920102da0f2a95ec2b128fe3e548dd89eca26f215489b8c7c9337059c319857713360f1a927c2f9078d472e1678bde9083149c2af88410b01450e15483c4a2370c7c7ae94a92922520403e81e1046e01ca76ec66518ad1bc623486f103c601346ba851490b7004c856458da312107423442378726088414b410fa8d24b2c08782370672163442d943a9a272f74312934090b7404c3cf8d130fb604cc76e88c11172174442d8849032a50dc81180729dbb22943cf882f1dba227c4eb924e9dbb1d4c68987db026651bc9b88edd25ee1b04a4992bd2396205c88d9143142d4af6037852f291e41bc50b51cb8f6e14dc50b92e7056e46148dd4edda8de42bc3a98c37114a20bc79691cb1dba233c20592bd1092315a95ed263237e51f276ec7fb1dba1f6c93187b70a6a16ac95e8b1ca3972fd46768c150c96472aa37c7db11f63d748bcd1851185344e3ed863717ba19943129341295d1636965810f046e0ce4a1d87530f3e52b4452882f1a2630dc9b8889f215e45e45838b09091a33b48e6858d28dd45e63cf94ad22f152be44f8b0717ea2c22965d2cb28d351a408752cb8672043c11b943b0d0e4b2ca56c7db02661994317862d1182148c45c85d10a5e212433f937307da4ae2965c7530f3e1f6c09992cb295a344c93c54ad8ea622943cf882f186e344c96990d3118e42bc6238b47091a47346768f2d28df060c8e552d3966a1a4c59c52cb8d0e1f6c96586650c5e18b42e485d10a5e17d4a2b9006a5971a1c452882f186e45e444f924f960e2c2452f848d239a2fd467681830a8e472a8bcc7db28fe50e41f6831b05625224a3791bb142d043e19c9435021e4aa277fc65b0b92174406d84dd00e60b0c18d92ca86bb196c6928fb32155043e927835d046e1e7c3a98897172235d4a559357021e519c5018f151b4621040b69492821f043c44b835d0ea608dc3cf924f172235d4a5593570816233c3fd92d31dfe280c5fd917925ce10745974eff8572303477f87b90a6a01b43e194550e321b040fd807d25614b4e5bf879f067218dc7ef86dd0fbe0c6c1588f950b06280c43392d3089246eaa55c537291e059c3338632821f493c1ae8339046e1e7c32d810f2156225c9ab50ab8cb642aa869c099012629bc25f84f0821f043c7d990d309b94bae20d9462a49f493c97554a99eba0c7c1c98907238a11927aec5a71eb9493e19c82370f3e20bc44b8a0115162e245a18b55249e12348e682c717ea060c2a38f6aa94f0f7c4a3435d86ba4baaa52c8550fbe527426e546d8fbe51b2a51c2b12376522450554a187ce4daa352c1ab0d49527e0c48fb30ba1527698e949b8e1a061c31754179fbe3e44316852f282d524e9b49493002152660cb930b05160d1269ac1fb1a6947de00c91f6a92f085c933549594260204a49c81726f152464838c4486bb0d74954548f8a6e11ec69c8efca91b45742e8548b91362c3aa44c215055e0b7aa43c04509e552161cf81e308d9520e29b8a32a903241c0ed8c44a8ef020c0438039007a0a5c1c9808086bb1a1c19c82370f3e0d743e187df28aa225ca3acb89249f2d0c6768b54a26f0644386435d86720d74a1a49c58a5e46421aec339046e1e7c1ae924f250a1a1ca2a82b128ea1a1ca2a946d06360ac4038947f138a05bc9d791bb0c6a0f8416c8535121a16ac43392072236351c21780cd04be44da927c68728fe196c62093ab17f6470c0b3816d28e6284c32d946d06360ac409991f9120e0f84989828b08da078c06e8ec886bb1d4c11b879f0d0e51dc1ae924f23854f4650b86491419493e343947f249e0ae415b93d10d0a14bc31a816f13894f460cb81670c6a14d46a38a03010649726a3d3af1a8e003a927d3d1249e1a129e8c16727a151fe29b9369221e05daa3ec06f24a551ee7d68072a8f3059c31a547199ee493e29787be99ef493c039435d98660c6c2918bfb19ee2cf45a7835d17e933de158807128e2284c7ca938f0ff633daa3bc1330d0e08dc3cf943f23f20ac418d8bcf28e24b12a3ac2151f2a07e43fd8231249151ce8878010a8e346240e7946f85be46ec0fd8215239a26f28fcc5a723f151b61f3831b0562088416f546b962e519644d8b9aa46f2f7418e9236846f08dc6679464a8d3333c5964237846e4baa906cf15241a282aa33c16f275e31541e686c1056e003aa32c237165951868c88e850a5e462289ac8072269514e12d836aa81f305c248499b883a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f143f4899f019e4d9429b8ce0933f059c7258cf691670e4c1fa936b17b9172e054810f133e0ce43a985cb021e1e943d180a91d12197c459806f28ae1f0c70b8ee707fa4f2c9de86870a4601bca2b83fd06860d2413f80cf03123c8c31887b303f1385e32f806f28ae01b49318cf723860be415c86ad0d62385a744cdf91167197c5e28133116623026fcc60f073203540ef8c349167197c6fa907b116634f62d1943693ef230496480d51789172e0548339021e1e8c3d285cb133f243c2fb498d8b5e14522fbcdf91be9172e32f86ab0c5e172c9f0935f09f2507c43f809e8b97197c69284030bee1aac32f862f1a4a4d1c297907b28ae1fa45e2867f02ca0d2410b934c8243088403940a98672043c3d187a50ea64bb40908b9317162e645cf87c501522e044c685cb15d21a945ab8bc9113607ec58d8d750d4e27745b3899f13da05bc4fb91890a5e3a3a4fbc16f23760f1c17c82b1083e3f7ca0049dda68e27b40b7946718aa107c20e9200933f14dc23d84b50bb21ce434387fb12bf28cca2a46a7857207e4118824d0e762c0c96787fb06aa102c72346a58f8a192489c85bb065e22ba2e5cb9917162e7c1c9913903f62772054c6d3021e04845cc833917162e7c3e28b93140a2a3c97687a504c21e8c3a9861f2686318c6ba86a516ce3a24574889b041e2c6c59880a9155e0dfc76b899f1852257c5ab865b0c02172c0589007066627dc1e786a724162f8c58140a9973e0e7c0f1860f009605440a780a91a7a4d7c5ab4d3d81622ba42da85bb192a038c455806f06664afc96746a5867204845c58d75173e043c97687a30f4a1aac2fb8e8915d2226c58d8b31268e3a94557899f16ae196c3528c40933f44744558ce492bf267c4d18bd312be14f441c8d3d107d3a9657485f7073e078c025887f02a2053c58192cf016203949dc835706660ae42058ebe9d130ce40878121173e2e2c5c98b9918c607ec3d2898d072627766508eda931b2cc4090c339024250d2491c07b206625bc9e341218672043c3d292c50242248c6f78897172249ec5b287fd18e6176c3e7c7cf119d248e0878121258a0ce497687a30f4a27743a989231bde263444b8b91155a2b9c3fe8c7306fe35d4467823125524d1c205946714063a1415c83cf1d1207e24c6d2850ffa225c5bf8aad15ce0dfc50f84b5131a392406085bd1ada339438a86d51071277619c810f0f4a1e8c97692c50242248c6f7875313ba225c5c887fd009617fc6ba8a1f119e12d4954840b0a2a4d1ca33858315024c1441c87c32321277643f88971402291c5458b9116fe2b9c58087fd0d2e0dcc924824504863fcc50f8fc3096a26345aa4923924627726a1d36b00e527766f792850ffa225c6ba88cf2552102c9a383df28ce3a14501492393ba248c94283930652175427482610ea61ff444b8a01148e2a2c5bf8aad0d2e1a646ba8f85143e31cc43f8b01113e350c58c8b550be252847ef85c89a873a1c1228fc11272016c61290bb090e131a4eec04b127e4a142ff8687124635d450f8a891a8524fe90f91ab24564772491c897172d048619c812128691a9680385ca82434a14962810f06721e8c3d2889702422e5c3fe8d7518e6233c11892a908161a9437885db0f9f102c11880e506a6277458046a58d564d1ca33930505723a14a30938f21c2470a090c10f06721e8c3e781208a0b1c24282935e82b7092c9074121821e392444b8b970ffa2a2c5238a01258a0ce497687a309d21e9413087530c3e35d450f8c73096a159c49f8ae70d4a1bc4a2686a30bae130c7528aad01820dfc6728121024627940bf8047113e056c4914ea58da60e7c0f1860f009605440a78515016202a407185830b7605e46d8899d80c219664ce86588d4b2a2c52386d30c3e1754a0f887f01ca2c046d582450d4924fe3438393113e2c6449f8ca09d03270414b4dab86e60d5a4c6c68724f6263446585f11b5617b26f5c18f03220d126bec7c31b2d24fe1108217263a14ac81c47d18cba168c38346f1912e2d92087d2e7127e0ce40878b8b0ea62e7c378879f0fa235d4a1d8edb17162e4c5cf8b45170251bc5ab86871bd61af43609201083a52ac40b94671e2a27b23e8c10f173e3b6c378810f127e1ab43589201062a1e7c3558753287610745a28b9316ce12fc39c92950ff608c475246f1821e2e7c3788eda8f9f35d49af46f186721ea4274810f159a2e7c49f868717162e4c5ce8a05151e1d4ca1d86f117024af42da8d7d15d208341be910525321f0c3e787d1231204cc38d94ab28fa2d9c60b91b91d0151f635e86c1259535f65c58b930ea60f7c3dd8d7d1aea508482286cf0aee15fca558c0d13d94af649f86870672043c5c58b93173a1d4c5ab86491aea1b7ca3e8ae906fa4af2a3ec3df0f7651f40b3816f09ba523ca4989eca8fb0f7c3dd83290d0e482c1e38b03081610741bb823d24020d6c35e81a11e5e2d9a378d43b021e0ce43d4893f0d5a1ac448385a924020c5ca3e8acd17162e4c3788e7f15d151f618b87c3102e4a7a378c6ad0d62480420e8b8b0ea60f7c75486f1070612d4776537d91fa230c23681dd18f924fe49f92e7999e50ea8d5c609235524fe087937d021e50ec49f8bfb25ce148c8c489ed193b1f744e2493f821e50ec49f8b571fbe0f843ef82b128fe327249fc637021e24fc5748b9f0672) (ReplayFast.packedGroup 6 0x1f0c5e2817913f22de47a28e71169e40343a9883b1aea3f0482282e51d1140360548595021e265c3a983390f46172c00589b915c22a9c5c689f90f862de47a28e71169e2f140bc88051f832b843a98b791e8a27d451d8bc91aea1c5c10790450ba249e4803862f21ce1b3c0ce9033201a26ba738cb790fd22f141bf8b8d13ea28ec53f80c113ca227c5898be502ce22f48e1890f0d0e482c57d91b3223244746b682c51f8127e64f98b288cb32f2438b820f0cb116563a98339021e1e943d184e90152172c4cb87c304c22f140bc926f13f21ff42ca8c370e323f9c83a883b1072414ca218a1f18e6081c10782e30b1601844988471130e263c4b28491098e39c412349f9a57a043c19c87a30f4a098405485cb0016265c3e18bc502f249bc3a989b91aea3f9c4fc85d1208a401c0ca862f21ce18cc36787b322064e2a4fcc7c315521c64107837f147e27e45418bc502f222945a8938b091e29441d88931213e25d41ee52bd821e0ce43d187a504c202a42e589970f862f140bc926f09d21d4c36992bd0b2b1ff461b87191fce41d441c8a1f041e14f42ca52bd8da622943a9861f150627e451f8d750e323f9c9af820f16a219662478a5100c219645f7526f8ea62b8c7e38a57139e49bc56e871910763e1463982bf03de3312937c9f315a516562b1859493731fa45ee499782660ce408787a3137249bc2978997286d49be19c810f0f4602a42e5800b026626e4946905f26be23041e78a9b24de2b4a942c52f1b31417e48788b89373002c2e580a90672043c3d286370cca19a45ee905f187a4a144dc889f15a2339454c49b985622f3c4dc505f8cca18dc54d905f15a549be88e8b1ea0bf339458f4f6d950216bc2b987b69d7f227c56849b98632522415881cf14360b7c4dc89bb03f60dfc6b64ea595a20dfc54c4a1b856246ea4dbc669230a22ea11ac2f703ee097a005c00b021e172c5728a8714860ce43d287a301523a9482f8b7d0ea608d45b189b70f861f9c5e28179143618245a9889f162e059c95f8aff0e2e39c638c8a5101ea39a250dcea50152002c11a89b7178a077433587e90f862d8c19c810f0f4a1e8c82f926f073e012c3a9814f113e176458b8717096a470c23e85150ae206fc36749b78672043c3d287a30152417c099889f162e49ac404c3e517ba0c649fd94a2846b0ce408787a50f4602a4752905f073e012c2ff8a1b0672043c3d185ff00161e940548ea5073e012c09989b7268e19a45ee8c3d0632528c8ab400b8672043c3d287a301523a942e5823515c2417c5bc8b8d073e045c3a9800b0a1e182428485ff169e49e45af85db1ce2039440487c30fce2f140bc81dd1cc602c40c485bd147629fc44f87191626294495f80f515f52026a1b928c8017417c5bc839f0096202493c8b5f1aea176c07285d9029e12d40e2800a9ce327d431b866517ba2d3c15e920e9013417c1cf804b1012286e3f38bc50cd607740a8814f01ae062462a8f6c90130e7c0258133268e20244dbc8c107ca30f41fc852f0c664d945e5814c90130e7c31b86650cd22f745a78c3d063252244db810117b2053211ac8090672043c3d287a301523a9482f839f0096172c3a982350a1e182428485ff18e608c473887c3143630f4334943694371d4c6398231186e286c4604e718ffa39c438c4a1b873e045c31b8bdd057a1fa418c9489052e27045e78a1b1d7e4a160e7922b913e2c2275fd20f1d7d286e50d91bb25b1483e3498e690b761b7c0bd8a549d7f28348dd8bc7913e2c3a11ac339021e1e8c0548ea5178e202419c810f0f4a1e8c02582350f863afa7b6c5af0c6618bc2018f6c846b08d48dcc8c1015108d64048339021e1e943d180a91d4a417c1cf804b0b9619a45ee87e9063231cc11a8231150216bc14b857313821ef25f8c16f010d202619c810f0f4a1e8c0548ea50b9620245e3cc3d006219a429781330abe265e2cc939a901327e4541905f0ea620244cb85ff24ea2d842ed87390986131444f80e5162a1cec1188bdb242a2bf24cbc80920be2dec1cf804b0ea6265c3f38bc503ba05440a7818901ca35d439c8e69096a2d8428a8c550b5d265e3a98133118219a45ee83190e761ce411884b5052e14544e08a810b5e15cc3de4809a0be2dec5718a3f13f22a0c2748753100e20245e386090bfe2d4493a8b61132e3cb473488c10f862f1438c8fe702f2083c5288bd301e62eca5e3c809100e1fec82f8b7b15c60e7c0258bc711822f140ee814f01ca39a45b08bf1119236ac57e4bc7947e2a0c27486370cca2f745a887e91f2a04cc5e380e51cd22d849a3810100352f1e0a6814f016207142df86df0dca123c34c8bc6a0bf0e7c025865f11fe078c3078cbf1756417c35686b1235e48f454850bb8c12172281cc66911713a9605490bb1d4a2f9495a4ea5821e40e44878ea5117202a281cd1b920720ce408787a321763a9405481331a7a461495a51b9821e2caa85dcea50152043c85d890f117942ee75280a9021e2cac46090398f862ca419c810f0f46183c3d2804b1d7d3f0e06b907e9d7f1ff43a988390b0608d63a987fd1aea08d2752c0a917ba3a941f692b49d4b043c054865f121e19ac6034e89a4f2233a70bc7e900a20c3478987bf0af220b22e5c0a90b960ce408787a511660e4c64282171c2e32ea725c47d0e3d385e1fa88c10fce)) (q (ReplayFast.packedGroup 6 0x31e42f881322321964806911b239e08ac06387c10a6a004421493fea2374b6c0c490ff11be18ba806c3f3032611b42348d1b06da102c98a889b16262ad4805cbeb15d5217e2109448821f002c32c810f10260f0c43b87dd0fbe137442a88570f86217c3cf911b237251d490783cf201600642718bd5042e0d2486b9365031209fc3d9900ca0174d8c067900b26c9477e06a92c8a3733f0426e511b87d2512446f949923853b3e8f9809119d226f242fc753001619640878813078621dc3ee87df09ba215442b87c30f5213a442f91b91d9e00642588b2f241e0f3c88d804d0c2e477a88dc0d522360d22907c8af2413226c9ed511ba39e031c3e085352236062c806c62f0d8a237c18180109d9f21dc115900d009a185c904853726ca18cc0c58ecea41312c48efc5151786139a806c0d5201a14dc319818b069146e632c81970332446e43c834506da31c2806c0d514260594057862f01ca0404343915698e32cbc5948b27186e3f9c44d944314be2c2455a8aeb090e516242fc7dd0fbe13741f4816719ee31c406390d7069203541d743c3821e002c40983c3201a23c488c949310be1e7c18f8867223601bc5e185aaa23310ac82bc6c511c5217e005900d02660f0c3d4945b10be446403691f7102608ac3dc82bb277e021242fd00d02660f0c3d4945b238a002c478810f0cb2204c95b80730b06217c2cf8f95237201cc8e288130f724e1c166905701be4b6a8dcc39508da11940e281d7085229c4009800f27a21b948565119884250f42978da8a01b0f0c0058813201a4464037806d23ee1ee48ef8a13019e46e28efd4930d8a4dcc31751b980da0aec9ce80850c5e1a1c35f80af01ca455e2ed8b20a2330f0c005911922374fbc4098f9504420c6c9b487b90f6e4e1c167853720ae51da88cc00b102604cc1e187a928b601cc7ca93690f721edc9c382cf059a14dc5099057a89e003c362862e8673237c43c83390c5d40361e1800b10264034037806d02ce512467b8be9086a1edc15c94012015403600593ef28da0f0c09987a928b601cc00588131f2a0ac41f38a1b179e284a1e1c00b0786196647385f68787043c00586590f520f0c7e0c19929313d16080803a9d9f0d2c43c83ae954f185c28a46598f3e043c0058c3310260f0c0cb81990f72031c1a443c398664fba1dbc6c50101043e00588130d5e23bc7ae88e3294a4da46d987b9021e10848e2944701421ea41a182952235043e47788130d5e21e44718dfb1b661ee429b83390c5e043c58f4339a6e60f0c21b410f8c6e4c7416782cd17b20d22054c3cf0665002e005865917020ce45c58b93021e2e645ce8a4b140a2a3c05488a50f4613a43d282610ea6187c5538ae9076e1f0c5e281790cd634c45ab8d5b0e32083c4048d75208a1744803862f21ce1b3c0ce9033107220fc3ff8e3c9ab7035c6c24d318e32081c1078fe70b2a123c2438bd300c225844b5898b12762024184883b107e1ffc81981571fa603cc07884c71ab527e6025839f0bfe4a3a404c8010e760b8c41d43b793f21964054810f026620240058aa715d22e740548b57076e2abc060837f1a622ba45578b570c6e33926a7c3d312510ede55389f90cb20ce40058b9d0152043c3d187a51c6a0edc1cf804b02664a34460806f286e11742878d4e9a6334c49774e89866a1c542de43b797322e4c3348bdd187a0af418c9489190a2c6c71a8b810ea62d5c574863717de045c5c58a4b140a2a3c1db92cf0b7216ec24380c310fe2d9c6148a551e5a16545e989290d2a34f45e88bb30483090439d4a5594aa176a69ec80110623b3c5d943b795d22d5c5f78b8b149628145478f930b2a1f1c885892901620edc38a85b8876f2ba41cf804b16ae2e2c5258a0525060cc424383b717a207c41188243052e2c0c4e08bcf13da03fc82b8e62990b0ac450d8bcf13d92a9e4fc800b06722e2c054810f0f4a1d4c1fa83931166477a4cdc0bb14a1196619c800b1716043c5cc8b9d1496281454780a90f46197c4fc88ff191a2ba46ba935f16ae1b4c45287530c3e266c3e18bc502f219624fcc00b16610b9633288bd11720fac83d855b0aa20b069b285d08017002c19c810f0f4a02a45c382e516ee2e0c5c287fd04c21d4c4fc8aa5190a2b7c5938d3d154e1f0c3f38bc50fd23d1416093a69ce30afc19842c182f21f0c41d837f146e29ec4f8816723864afc3438af9223246cc49182c1057e43a2553c339021e1e94054800b170a2e0c3fe82e513f232145538d3d954a2b7c31b866519ca2d32642c5f7121e0fd445988c10fce3214467889f081650f45884c8587ea23045e283930d0e148c642862f042e059467049f980160ce408780a917062e143fe89f90fd21f9c69e88cf113e102c9318b109a7b1a1ca1c93a693f30ce408787a50f4602a40058b8505ca2ddc59389f9154f227c9358b1093f3045c4f886370cca19a45ee8b4d187a0af43f48319291204cc9078b5d268e26d450d93a6933723fc32f81331a7a4822172c9f3164d002e00580a905ca2f143f48b2d0062455c335899b238526e65e2866b132f2f9445e48098cca1744935928d0b9714bc9b245958e32294438b42e58b2a0b94054810f23724a1461e4595801604cc08780a906721e94172880922ad0b96596800b8ea6172c2ca8ae100162a9c0878b8d06721e8c05489971372) (ReplayFast.packedGroup 6 0x270a6c8c22d1fbe28cc29b84e71b22226c6ba8b109b23198c2d78fdf063218dc9c083cf22f20b44991893506060a0687c82811b2145e6519853726f21ee49c380a1001e51dc8b95151922210a42158453089e004c0078065002226d401c801b257644e276fc0c7001620a429a8edf19ae446e2ae862c9dbf14d400588290f6d354e5aa8ce515cd217e4788b2c90a7208421488e2818f031c00588531aa63b7c34386c30d8a1afc3c887d9223651cc42f508d9d4e174406b861a9aa71fac6a94edf818e214c00588790f221e4c40987d9230651fc3dc9369057221dc6d391f3001e02448b489bd136637ee25f8dc69b4f10d49d780829aa7239c6a948538016369c35780c70f221b14361885310261f6476f8dfb0f724de4919908d22a20aea6d3c00b1b4e214c6e8505d85b241728b7c62f0e1a35160d78187269134ae1138fdf2679214e06392a30016214c398884911e221dc3c887b90f6e351405082cd03ea14dc9f78085273a033c05780e5163a34ac5904da7818e4a8c8b7800a953b2d3c6d38a9ca2e73e3c1ea8dfea2df204c3ec9128a2b718bc2e881b9257144a66d990578f72028439840c78016415c06388e722e642b65ee87f322e1031e82b80c7001642b470a911ba21e13740b38be8a15b031c0059057215a4ebc6e8885310924832856c0c70016415c219843526b241a629a902328322f0a4afc53512bd415e82b800b06731f6c19c5057818e51aa811c4dd26d13f6e34386dc9f2f29fc8698a6690af004400989b48873043c59d42898c4e4cc2087cb8319d22d72063c00b1026031c087885310ae21543ed84dd0fba0a246a684391e171084a314d4d8d5e19843d4c1e10e1910e6005911902f221dc3e1875308721a1c3618d4d264610a43d4887926e23c2c1e7920f148e2e245aa8ae716ca2c042ed80f50b293c2e23284692806061c13f86330f660c0a3d4c00b10ee43fc2e885cd0a12186c3d481dd1ac30e7c2354d4d832606647cb846888734464471842908722f0c9914439831a18d429a8a71076f004492e4289821e1f7c005843905121abca1f42898016043c21c84dd02ce2fa43ef87db018e353414486c3076d0a268e18635051241a26a6c10f09ba10e40b3800b10261f7c3339455178618cc362929b0a6e0204638c4331e2a021221cc10f0fb64c82116d2f518b5043e21c8c710016204c21c88f12232524c1168c4d0266031c76f810f0bd22f0c62d86af1a9a1e7c7858d6114e13c2e8a8850f0b9135860078dff1f1e3c2c4da83d51ac1353600588f110261ea46fd831f10cd316e6a6862e821f002c4788edf10264464a49865b0cce4adc6fd879f0b3e292488c887911c6102c21492ad021d10e61168c5b1dba10e2767cda128a9353695c85d098b7002c4738439a64208b40058ecf1fbe470c94d85e917861b14a4a422d8016204c116879f08723534478831f10ce3b7c6fd912918b537ee6fd86c30b5537ee40988e31bf64da47ed4c5b902623c488c86af18b6238c7cbc429264535360058f9706730ce46a64f9788724c8277fcce9172117a629b85e89a57372c5944439845a1e7c0058813087223c418f842110ce238c36186af1fb61eda21cc00b102610e44738eff11c6344c6954eff8672237ca1c4439818e002c4098eff08723c5447186c30d8a443c1e14439886610d4a49843911be4da49f7932d23853bfe40988ef0872235478a8eff0f720adc8e186c30d8a4a6c0098a129dff204c78a8289078a0adc77f86c30d8a0f0a77fc8131e2a51fc9d78a129b5310cc21a8080845b002c3d4822d18e2333c6d488f127de47dc4099119292621dc3dc8a3105764e744719151062e021434386af0b0643fc05780e527823bfc2ed88da9dff1b74a454da9902623c488c908d0b3e4e1c9914c718016204c2108ecf0f6e4fbc29783e3288108b6063800b045a31c46a6cbdd1a5531c60638753045a35343d48133001636a4a2d807309d231c435788ef0b52526a638cb2f241231c26d4c0c71a9a1d4c3d484e9001618dc638cf2110f22cbc6388d8d164e1c54454889b06622b426a6c0c7045a1ea4099800b1a9a239ca2f8bdd22f13536063822d001635349f78167102636a49b487b9221e18bc29b82b906421a1c36286af2536234c4338a71215a4f447b04d4d80164c74144881326d21edc2188d4c845b002c116833980da204c78982cf1a5908b600587a91dfe3b3c619822d06710f0e00983c28673204c7ca80711b524da43dc9387165e14dc19c90571f2d08b600587a91dfe30cc767840110263e541168071238e0aac40988d326d22cbc291862f26e63e5a77fc81311de16a49ae4ecf8872002a087c00f2501031e00580c7021e13743ef88770cce036c80692f30b9a3ecc3d486330c5a062c35791df0c35043e00580c7102604cc087900d1d9e23c488c93ef07264034038946d04420fc477f8c45069603640f3500d80da4fd2767c00b1d9e01c49f74ecf80e6204c8e582211f2a1edc1a4853726b5043e09980c70016204c3d4929926be2eb4767806d021e23c488c91c5063a423443b81e70b3e143c23684691a36173c1b6840b085245a4069915b1e153b3e9798072821f002c06388132046043a1e1c00f1425043e43c87b9059a45ba063c00b0786214c42b84dd0fbe1f7408783f3018e0e4c622818f0689217e00780131d9d))) (q (q (ReplayFast.packedGroup 6 0x2c05b92a3018e1eac4e5875303fa48cc49a8dbd147321e45804935a546002c414882b018e1eac3a987fb113624d40ce8dfe93970554a0b4935913642c44eb8a1d16262c5452f8b070b2620f441c87390e760b8c8e089ca83fb02dc95180c717ce1eac51c8935001621e45808be715960ddc5c8823d16322dfc5458a4714021d4c5aa923317d62d94207840d06b203d4614873d248e28241dc8dbf03e207f47bb4dbf847a0ddc1ac80f5081a103c68583b91412175c0ff8f2e947338ec51c8c5a97cf24d400580c710f22c0405b92a30ea61e648e785b1246613945f38dbd96862e445b284bf16fe2a2c5008b550bba03dc07a873f1dfe11fc3488bb70e792f9e71d8dbe926b002c05b80c710f22f9c49a8799246648249d6889b216236f450e8b13162a297c5858fcf1d2d36f644d8b13156a50148054935816e4a8c00580c7239e48cc2728a350ea62f9c6e98935085610a49074935801602dc95180c724661d4c5f38dd3126a022482b8e111b7a4192708cc33050201cc0c9818d0386039444d8b13160e372c5854935a546031c3d5800b239e48cc2728a35241e3844316862f0a5e497483287b3030e062c49a525da6f23adc0424e118f560c4c95182810d0a064c0c68199126a118c31a87b31c21483e008925e9ba73e5c43c8911163a2c84471840b22521f0c90783cf17522c7c5928c750c9216e45948ce920c211fc44d86911ba62baa919c8770015473e046853504fe1f043db82bb0fc600642d98bd510ee138a5f3c0b725462f9c8e78e3b18b5473e9518a389f83297c1ed4a399c763f54317850f0a0228e271dc6671fbe41949bd8f8c97cf002c5f38877016e031c95187ab0b6213946df81551fbd36fe3178c5b147305848328a39286e4dca5f3c0b72546022c62d8fdf04ff14d4519415584463e3205bc0c7001623143a9861f02aa02dc3698e3b1402291c5458b9104fe1fec43b8b6518521cec39c8829098621e4580824517b6176c4158a71033a36fa13fc8e304fe2f9a71dc00b018e1e8c0aa80b70f4a38ec4148c1d1f8220ac97e81db22fe2eac18c863708d20f3c9c04fc18602483271dc00b02aa238c71d8c1d223210a497e4e3b8016031c05b827f978619748dc40b782aa031c3d2800b0ea609fc5cb8a01148e2a2c5c88b8916322dfc05b8b551c761fec7c2873b0e7221e45808e87048a21dc5b284c509862f6c2ed8695017302e45d94e3b963221dc471887916023f045e18be6816f09fc58c80c7172e1e9413087a3001638ec3fd8879160216d45c88b8916fe2a2c5238a0109d21d4c6ba8f850e761ce443b8b65098a130c5ed8245016e103c6e98dab06f22b9c5d68aac816f2e245458a47016e304c3e4897f09223f9a71dc27f17120554063800b11c635d48ad866323722f9e8a88b2e84ff031c5f3800b018e473c919882b25fa067446e87fb02aa1e9460e8e3b0c6e148c317862d02d605840d7852f0f6a020c0398319271e09fc2354e3b84c21d4c9c0917911362c4450e8b1514be2c3c616880918c620ec41c82c50612162c71d52338016031c8e7815511c63074214920d88564bf28e7c08b045a198c41491b98a6a335a0aad1b9001605548e5c8f3165d46e6005815521f323cc60e50f1836606f40a74155801623440aa40b981721f2438c82bf10753b7e007801121e226d20aac0c71222055476f87a500161d4c8dc8b9117122c645aa915110ee2d9443c944d18522c047e085230c5e18b429791cb26e605840d7816b0f661fe40418bdf063243e49c751cb96322a2c5238a0114e24ae417091c715ce0dcc7f98f9312522f4c609924701ee36aa8e3c393262143be24390ee9f831d4c5aa8b6518522a2c5238a010c6e30cc14093eb00e6121c7e08ae721df43bc1b98331076a374a8dcc0c702aa2f9e3a98be69b230e4c1a24be791362c444eb8b1514be2c3c58493db22721a9484285bb2702248e162850583020f6a140c52f17cd055606387a302aa196c6208601050206bc28242818cb608b20aacedf018e1e8c3d2800b122236445c48d7502aa2344316852f0c5e148c11685d10b924dcc33f860905b64f748034155971221dc6ba8b970cc616bc4688280816f2d945bf8b890e72130c2628f850e762a2c5238a011d0e09145ed8bb71246304c0aa895b12fe029c24880b704224c22140cfdf06320af4331863722a22d945bf8b191722291c500875310f228cc580853709ce0a040ce91c70f860b7416882db10124f7457383732372118c0e281d70dca2ab41e99032a3732a2c500839f04fe2ab49c791b90146280a8e3c19d01123f7c51986290a6e198c5458a011f2a1ee450180a101464b94573837323722ab403fc0fd00fd46e607783592142090c50485dc85033f7c18c915114e24e1c155830305ba0a0449a5151885210ac5384d918016031c3d287a31dbe24443a991511b2245e644d8b129c7b0c642314d9190ee234443c8d911c7a148c3179011035e05ac0b0852f010601cc9b982af271e0c6416e90f984fe118a71ec7530c6e3f7c3318a330a6e0af40ce8261270243e43e182db27ba226c858938913ae287452f8b0b15a20f644049033185238f441f50f9a7020f3c18c82bd033a0224a4487b90106028405192e529164e2444d8b1113ae287452f8b0b15d630b456883d90e32081c4048a09206630a42ee86e501de) (ReplayFast.packedGroup 6 0x2e645c58b6717262e045d58b44a8b721ac72c85aaa8b31fd43f58c7aa89f513c3b3875f158d513e59f876115715136851822505420a74189825ea147087c851544b8ab21ca2a23c453053d50f644b8b669a67184c699543b920600b418f850310d5505e3089416a86b0e6c7c1542d8c220e7444a54198e1a50b4318501f8fb21ca439592df203d505e1d28894a807240430685a9112a1c3c3838d3b03be4c746088c8f05a621aa9ffc7c310714fd60658344a7d720044e15285a5be3d2617d9284997b24043068895197a34ea37dc9050c223d22193c6fb064e14729f4c62d0c5e100c926860d00963a0c382851ca7c721b495b53bf8806144c23c857509cd32f648085a9197a1c1c0a190dd064f146c23a83269a7724042d4870f0e0e064c98e81e5011634ec871c7df10d50dee1bd90e29d870c7c14f82a103e63eec117846d05b63b0a380c31f053e0a840f9825f05fe0bf4434870108d54ef66e68b02a68f21b499a532b96fe225c5c052dd85b201ca69fc48d0eb2311c13787170ff634fa06fc0ab0312037a947cbd906894a1605087bea02715748095137a0ee06640c9846ca0ef137434290138aaa21aa7d6cc95028d3e661f98fac9d2b02c474a4ef39722225c5c94e958b763a72713cb0b11362d926aed27b26ad2eae25f85931ab91e9e5938aed156e08f483b40b7a5ba02dc94787a7175623dc32f8f9897574a3c05b87a726521e5c9958885117f3f143fa907a8f4f02dc9478ef30f4e23dc32f8d2f117244dc16e88bf1c4e0ffc0c581910c621c3429a8bab0b5922fe697865f187a2ffc31647a7816e21c494780b70ea61e9c3d0879d277a4d1c6ef91c116611e9e942928f016e1e9c3cd8ddf1d291e9e94787a7117e404a6b5c65f087522fe94780b70f4e23d46b588bf0cbe44dc45c4d6b9de64c948288d6aa77b377c59453ada86e515a8e0c7fd27d13bce05b928f274a47042fb8ddf11ee21cc74acb05164a2cc45908fa11de63a529d2c8f51f722f748d0538f91362e429bdd17917214d8e1b7837b152d4d7625f8b1ca6b712fc50f5349801e26d2526c36f14994d1e9c58b98a6870bf412f5331972e1ff45cf532d93820aac0288fc8a18f022c863531b9686311c5b24c79972e2d0c5cf8c7916c9354e6a98aaca62b15743fc530996ae4bd66728aaea5e72e245228718a54f225c95352ef844e3e324c6c03f010e2632973c65b25cb180c2e452c380224b0a96ec86d016d4b562468b44a57b4e9c5c552bb8a5e197431652b7912e2cc294bcb43091a1cfa947d28f016e21b496e4857801e215a947c897016e226c4368b1aa50b21cc05b5283a4ea33a2940d3831725275606c839d0c162752937c89f160d497e1cb91c5241148ce480879b0f3a013c1d181e30c22053c38791af037a4f8a907c1e30c22053c8d781bd08cd48261a181fb1829473e0f9803c9ad72c2c5838d6b161d470643880b6a34b0b4c16c8468a073199421d47f58fea40e20fec1fd11c5463e1b78ae4a2ff03bc1ba515b8a464e14317499b8186266a05bc00b22b634c405b8b2ca2b702dca35512d8fee087439850f997ba22c41138730a1df0894896505d8cca316a805c5bb1611363604592d48a63022c00b853102e218d2116c33115a502de05b80c7045a1e943f092a30e624f1451787bf0a5e36346decffd0c5e0b640c580729b1b02dc063822d0f4a002c3f092a30e624f1451787b917ba0b645f9422d816e002c11692a30fc205546db873117ba08947fe83ff031618ba116c0b7001608b432f88e9087508b605b800b1a62002c11680b71b1a234421d4d8d801608b405b8d8d11a217da6c6c0b70cca18dc005875310ee21e458292c11b1908b605b800b045a34c64758e34954f3ad4a2b42958a86512a116c00b016e08b406387a304c2402c6988877052a18bc2918bc30c5a14bca2b8bc50f6605840b28f230022092c94b42958bee002c5ee86690cd622c445a822102663e546de808b0b5e469451a808306920d0c0658295154d36f6110938704fe003c9334d31801602dc11680c70f4613a44528753160a4b0443b905d205614d4297853721de18bc69881611b7934c65698c2f118a187c58f8b2b1f262c945938b291442298c0408d310f864972877d2c10c6e36365698c2f164e2ca45108a6315da363458f505d88762f743358c0720af0b3c7894d8d9642363461490eea01721e40054f2f84424f2a116c6650c5e08b4291862d02c214bc6decbc526e5272e2be857908f6021a0fec65b22b502de00581fd016e031c6de8f2f2546402c41589cb14e2374c39891ed11a22374708905d165d272e005900b0ff636f44e54dd3a0ca1ebc3308dd2a017002c0fe80b7018e36f43d58f2f2546415c87c900b165e1f8c3f288f32635415e951808920ae1f9470850f9801607f405b80c71b7a1eac79792a3201641943f286610c5e061c87c917ea0171cc43db87b920ae14bc29b82cd24ba4c743174f2f905214d413f8effa63a18b273cc8291cf1384698e8dc10c59374e0b086309b7b002c0fe80b7254605543cc931d0a46031c9d5862d0c5e14bc6e085ad00e652740b288f31b7936fe41580809b7b02040428219056a4e925f3c617231d24d6619862e83fb02dc49a879903fa002c3fd875317ce2e4456588791ad22c025f3c00b016e07f449a87990ff6272e43c93ac926b)) (q (ReplayFast.packedGroup 6 0x4bc4a79c6370b762c7aa00c16f087e003ca0083c721c24da21dec16f011651eca6d833f23761eec1de54db82de02bc77b8d46a8f7032c07e80ae9bcb220ca39823b07d24edc4398de514254ede40b82b724a1379629b823b07d2220ca3993b7011640440bb86870f763d542ac8de514694ede009843f276e408a1f4c86d07d151a699d94d901014cee6388011255e536a19dc16f1eaa0cec29780af1dee18d28d1d43304560b648dd43e9a9d6220ca39823b26760ae48d193f903f20fa4439825d05fa0bfc72343e9910651cc93f83e707d24384a3d8bdea347220ca39823b29d64cec8d182b9042e086ca348cf7262a1544606947b9dd6470a8d1c2b9002a0fac8cb91a30796059c5e2827b1b2e51a299dc88328e608ec43994f328f653d41a18349073a037c1e583c705620adc21f933b0116020c959882d019e53de1408072a9eb3d541f3852f26764c140b78c030c6a44f49cd547b910651cca3d822b28660b6c16c8d97078951ee44194730736088499d930502de300ca3883bd227a1b3c9cd87bb0a5e3d52601c7f9262a300a1dec16f23864ebc31a83bd0a5e51ea99dc53726761fe498a855b0a46404477c86cea67714dc6cc93fb05f64cec53e54f387d617dca798889068553cea79822b05b6365c8df54f384422f7464987e7133d369e3628da6a9e31fb472854eb90da53aaa77c06d044e3042a76d06f13d953ae11d888328e6242ca0654e98fc614bc17d939b1b324cec292863502de4ecaa1ac797286951667aa90d5068a089c06a80729cab1e5472a54258fc633da485c7e112164f8e39881330e5508ee11d8b20a62f18a41e4506d8ebe41b211dc23b1651385e60b84c8847708ec441947327c62c94a2c8e1716621a4ca5987e11c2e1e547db8729094a4c5c8c29424a9cf21b459854e189861ce28e0c1670799429e3c790249f8b11f48124e1791ca3f143fac7f5230908ee5698b27163e429ca708b2916422cc459289db1442298c5958fa10d26385c55b915f119e39fc3e4901b0d2617642628bd3238208ec5d951c1834e39a270bcb211652429c5958b2529c22cc434991c127c6385c54d8be31f3d539632594e383961b7a9dfc755291d33c63d0804b0c2633c49df4e178f4206d470b54e1a7c6220ca3988e5137326e44dbc9b71171537e53894dd886a536a9a4d34929b6215c638cc7102de2fa2a6dc16d1b4653629a4c433255e10d40099348a9b302243628da729af14dc0bb4c7190560adc63885370f8142b66199314a14f220ca3993e311ea42b485353e3a7c62cbaa6ac99b066151e629a94792045534e30687951129534623682f308cd533e44b8b00a99b18448d754cb920218342d4889521b6469aa64c3931f05531e3cc8f82a5471f849e2946725461cc2a62cbdd0c5d530e150829d05e2097aa60c62517ba22c49d154bf91362d52a5eca9b16422f8c576521187224842a5dc3a10f422252a5cc60d0f2a399aa5bc16503350a0e3ec860d12021e6c44a85a9196a21ac395801105a60a0c11443a7912a21cc1d354b58ebe311aa59cce91639432630690c8a96318342d4802d295f01348d34ec387423b0c0164e67850a225265ac9010f3616a465a4e6592060e8418f8e650d9e070473354ad8fc23edca55c0a10f7138864348e2110c552961d1861318313a0e0078013294906d6309804b0f423c5c36781bf036a3a0a4dec00f002600444de54a990f22bb2a52c011142d516647a878f28b116565f78594a947155c2d754a1a6e60584832549d8632088c52e549b8c1e07643855499894a01caa40c66120c931ae30785a918d544a63ec88ef1026238c43087b7225216a496f4cf18a3633c428e547797a2254c4bf94770a7a164c2495473a65a2c5ca409472990316946405481913652045cd54959e5a523c5e98f772031523e3e49397841e1c62613c75b184d4c9e3b18c46a3af012c8eb46f982d61be2981c7e1260522de45b8e5e9e870fcc7a14f51a46a3d4292cc35701ee03d492c49e98eb627a2919c013272d3b0e4838ec2a3831d548e0499f933e01ca6a3c16f1a8d475e3049326931b00e44c64eb780da50fa37cce791d6d0c9e37c832690131d544044fc193ae3f0287cd2330df53aa620e8ea8916f22dc8eb4cff8f6633fa679c90319e52f8615c8be09dbf004c76f4dd38d62374a834c6c320d122fe87c88be9dcb1074772423b8eb608ea989c0712625303e00c8c0ea2731da489c458f8ed6163a7a7cf511e9d3f0e3028fc29a9b23cc6a64d5b8cce356a638c82b18e108de18c8236a5374a6c5fd539d82ce4e72956d2ad0a4548f61c5923c90a723c442952418cca1722901c38319751ad635a9240a327171c8c94a2391fe288a470c8e1240545d60d79174a28b11dc8a250e185ba4382a40c89f1a622e72a3ecbd312522ecc1208bd094bb0e7c52e547799ca1b743728695039951d68298492a8e74cb4596424190020902290c7ff176511ce23985d90d221482a37c7d926d14d1e3ab8f2d1fe63dac2ca52858fc21ca4942872aa65b4cb49a38ddf2569519e3f093c50e554cb643693471bbe2cc270bce170fc21ca439584a504462f746de4e17874a184c439804b1d1a377c9df86690cd62f7445a88b11c2e52247b6932d0a3a100c3df53bf8c2618b454093be992f12d464b4f4796c22aa493a8f469e073c0c57d545f96ae) (ReplayFast.packedGroup 6 0x8ba978d0d90c5d4a7617988688dd712cc0da86eb0d621ab40408bed8fb2443a5d0c70d285e18ba375c1b509661bac48090a70fb24b7ca3f8cd30956169c383861128311bae0da90b3214e34bc93e92df19a64a72259d32d036a12cc35686b125e224145d086eb0cba197c98e9257061e16325d0c1b509664bc4482868701362fb45d0889724e54e9637d83a303c618448d78797009d4c5e1d181e329992fb60da92f1120a53a48c48bed1cae0e5c7298ee5044e47b41a28073031e11b25f6d2f1096653a48c481b50d621ab41de946325be18ac20e83cb00220ac45f6520f920a0e8c9075313856241943df52f1836a12cc34392cb258a49ca965c8f713711fd647b87f51179284e63c87291397154403949b78746078c308814a8967272c0da89b7259612cc317816d142512ce5d0865d231212cc20f841d24ae46e43fd889725e112ce98e8a1b1d0a12ca965c1b513962414a748be10a4612ac6d785350b5a1c3438381e1111631e40394daf8a462fec9d98daf0c612f86a748661263a41941588d97268218a494349cb836a26dc96588731396284c32e931d05622f84763843f1b2e4a8467f8cd697c3510486c90e10c521efa509cbfb0c5a4eac8e184b300222f848c082d927f1272e43992cb036a26dc0da89cb087e36cc3f2943e939753a40da93af288251244e58a131b46059c83292ab206d272e29b8523263a43849a044b3a60a14dc291865d0966335c51a89cb09c94bc65c98b67168a33ac5c54bed8f662fb2965c1b502da18bc32e931d21b24a866cb82b121c20f2a63cc72f05b61ca25d0cb9117122e8463c527fa99e2c0a63ccc79172149f6697816d275e368c0414d2f8112022ca6b49b791ee197c69789b701360fbc8c2855717fe1c3438393f30c22079292fc08b29b1373e6e78ae8a49f01bc03687f893e327c451b8a7b126d46ee6318b8aa3472b9c5808aad226f0dc46b648b791f222dc04d5077862a3bce128829e9ccb493c1e542f590d6218417a83209bcb19ac63e4d5d96aa2e245a1848d24f933c606081269673146c28c85530b5d2a76a278b8d158a1de459e4a0d9182157c8c247738cd62f746278e5a836b21c40da440985ba102221ec55b096510e616c9180877b36646d7863284774c5c9a041b590da06d45b3823b1bbe1bc219dd43d16c906d643683bd04760e5c441947307be0d1405881b5199e0cec6f28b4e867708ec0da8ccf1d3a10f419d8b77110651cc11d83bd1cae06d464e8439141a08ac3b98b3900e2497a21ec3bd0476220ca3981b506760e5c1ef83450162333c506843d17122a745a14a0d872e0f7c1a28e57294a037c1e58a0d28652a763ac9208877b21b411d81b5199e0ef47794a0d999e240c18f879d0742399489b9479238618bc038806d0fbe0f840b6910f10d611b403285ab14b2079a1dec1b510e608ec4419473077a073c56b8abb15e20dbc50694a5153928365788dfb16650ef64419473077a2ee221ccccf12060c7c3ce83a11cca44dc5fd8523141a470c15c82150fbe4c4a1dec1b510e60cec11d8ccf077a192421c8cf10d262ba497b8ce5294a2aba678cce919e2529444b936c99e3225c5a2443995f22e2c3498be3154a529421c43bda4f633c4a528d5c836b21b41de823b072e220ca3983df068a02c46ef906f10e606d2837ce9d1bcb4a842dd41b584760ef46ef8e9d26560e5c441947307be0d1405881b5087b19242dd41b584760ef46ef833b1d3a220ca3983df1cae2e245cf927b172e2c049988755252e10f40da94331bca0f12678cb01087b2f8c55643bd90da0cec11d8ddf26563a741de8649112e2ba4980945f036a4bd21dec33b17222e7c93d8b97266233a45a18873299e2f8c556906f159606d60da8a8919e10cee11d888328e64ca421e8e5707be0e5c83b8873120621b47728227043e51bc85387d90676468c44b89ed077a4b2a8d1ca03077a29c283bc86d047610f41cb888328e60f7c1a28e57044e4ca41ef94e9288201cc33f841f083a065c8739256887b08ec21e888328e61e3c994946f214e1f6423e910f0e5641dc80f8a2f29e2126c8c491bb24fe4bc42218e832346285a978c85b2346283293fca711406468e20f9460a0ef240c3c7831f28763d5c435443d90da08ec994843d1de536be0b39064887b10f44419473047621cc44b8b031b5e2b3411e889715d221cc5818acd06de53a48c494411cab102c1aa4daf8f2e08ec44194731caa0ae410c93f90a2241948c48dae9cab220ca39823b10e6225c581932929d24624a20841f083a480412f85351caa1a1c316863502ce1a1272ac3a10f2e49cc5f18aaf1caa012ca23443d84764ca44398b0126622e5c837843d159541be11e87610e7510f611d932924f62e7c44194730f2e10f483287e307c651046f2c40b119d10f6395822329d2462403994412302059c20f8a710a6a44f431a43e9a67653648f9423b84762c8219dc49f087a512211dc88328e608ec1f48c9d10da0cea64ec2b9276e494440a801102da0f2c64e8f54867708ec1f493a529d6220ca398873276e49fc6f2816f2802468c045947b29b6033c83788890676223450d83c7064241dc959506fa76e5004045816f28f6536c05890d50a5e53cc837527f910651cc11d83e9276e21cc9d2839b28da37940b79401011651ec1de94db24fe435405887dd0a5e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x257a4ddc00f002600e245bcc711b4e26ec7c7816f116d29966c6843700fa2992186c2ab061a0c0a50dc0cd0b9d0dd6077823d06e926de84c924085cb199417288bd2132523245bc6c318a5222e29b8c5090ab209c3e0484186aa2bf2298c6350c5a063429847f58aaa16ba3e8c5d915e51c165cc8b8b0ed62d12380cb6715d22c0c13c8aae8de30ac43ef87b88dd71d34432452b8a6a209460644b39cca351a226c4d917750ef6046808b259a18b211dc669230a2f743358bc5056208ea1bdc86f036721b40d9428f92021e74a0b428380e219748e141b390e2007699681b5003a183414181b3183252943cd85a9072e52c43568cf3089a0a3a0d9c1b50506241400e860d297606cc72b83df072e3b948f694d308da0d14a1981e301be0f2a0d9c1b505062414751801d0c1a52ec0d9841f083a0ef492b86ad0b3a1c1c226931d112a1d4c6be837a877b107420f89050c1a4ca4a6983bd0d5a495a1decbe11add0e96482860d29761beca5741b3850606d4482801d0c1a52ec45b887324fe06cc1d286870d5a495c15b8c91022a0f3464a89b727761bc45f183a7912e2ab21d2c1b5003a0a0c30689050fa2518a1bdc70125e50a3e30689050f2a52ec3e8918925e212cc1e28167093628bc0399407206d0a0e0da801d0c1a0dec480879b112a0a0ca65942d0d5a34ea141c1b5003a0dec3cd890110e616a41478283197a1ac4763929d087d0a0e3cd94030d620a0a147c1b5003a18341bd879b1202225485985a903660a0c65e86ad234e0a3c1d381432192197431390d8851f1e6c1478081102e21a2141d46f05050dee1bd8873074a06d4965852b077a1bac7aa87f900da286c42a46eb8cba14bc9f98ec7087e0be43e0452ba9d20ef43f2931d19ee0adc3d993f3087d0e961d2837b0a5634bc1f5940c8a570deca749448874b0dec0da801d0c1a1e84439839b112a50d447b83a5077a14ac18082f305fa0be414c87c1044214bc3fc452b887e1ac40b69133254238421decdb31b2e10fc98e86b123850e961bd801d036a18343d083a5289201c432e85a30a5e470c9d5939b0d0e156c28984b5112e17645b343a58f4218341cd889511ee4b145cf437b836a00741bd8873077a0e9429592cb0fe914ae0da86eb28190e96306804b074a43c421f808d0e090dee1bd83bd836a00741de940c86f714ac044808d10e60dec00e81b510821fd4382c60d0f42012ca0b83a5234e1c148d74841a59606d2295c1b5003a14ac1de81b324ae1ab429a93af10824c147428da311164642420c1b50d5a00741de85230c6e4adc6a9452b90e60dec00e81b5259614ac3facb2f0e03225c980452b836a1e840259417074a0c9c19293e92102097a1dec60d11ee197c45e83ef230a168c85b437b836a00743ca86eb077a14ac044837a877b06d400e852b056e1c041de8c9101090ef629b849b27f652041de47019b763c52295c1b50dd614aa1bdc08d056e327417f837b19221c021bdc37b1d091c067ac849b01090dee1bd92b08dd7197c3fa452b8366020435685351b5e1984989931c89673594397437b945e470495541b38d6249f200ed32d036a12cc48081b3003a395c1ef8397068a0dec20d852b0e02012406f83cb28661e7437547018df6483c3ce804e8a5724041cb837b0836107c72b93a5044e037c98e863325be429a1bdc3df177e119c0f180de803b06cc25981b512021c0420f841b083a007469f804f1eba0dec6ae88151d6e14ac447401d836a24043c793a500921bac42086ad111e15e46d08e590fde323c98e81e1003921064208e82911f16843568869063a114498e870c908345848f989bd1f1e45a4a2880ef01820dc46bc470189661c0440b84b317421c0625981b5216606cc42087011a7e013c4398f5d1aba49f44474da1863a3bfa420c4b3036a06cc7618da08a571684480930d02664c74295870d09c6078442080729ebb43e435893169d873d74a314da1836a1c0469f90b312021bec6ae927d06f6168475b88609abb1ab4358837a9a7f24043ce8ec3282e0122380c1b510e61e3c37d8049203e1bae48083a10e0200b20d9c4b30dd64edc0d94d2f878e0f140b3816f286609ea375cd3f096606d485986eb256e357264ec2b71c8d2e8615b87b923821372445c1670811215616d931e836706d42598c9d174224046978855109621cc21f81b311161c3a447c81506f5215669781b5096632745d08873087e05b40d98855111e476498e82d505960f2a42ac4b3036a32745d088731a5e10fc42a91331b424c728ecd1d9036934be0da84b3216632749b781b509661bac69f8c9d17421d4c69793f92565500616583c4a56706d495985830b42215c8f989bd1d060244246826ea56706d464e91d99202219c75bceb709b934be25981b5216649f464ec6ad0d6202025d0c6eb096606d45d0887323b210fc6978c9d095e4acc04191f9263a3d5450d51d9836a12cc4808ba11a7e42cc9fc91d926df49f49b751d99d7a51225d0cd3f096606d4859890128020e9c4398ba1087e05b43178635263a1bdc8fd90e30f6a0b541e54ba1a7f249f404085a11cb247645d0437ba2c2514442b8e8306f63e3aa00cd3f096606d485986eb1202184444a8d5d112e0a129fcc32105960b541e251d9a63a43848ec4d3f896606d4480879d0dd62c7c5908b29163a34fc59353b385b6) (ReplayFast.packedGroup 6 0x37fc7c791610e560dfc0fd8c1a86bb04d46d7865b0c5a084462081411ade2f0c29785ad0a460d7497e85ad24ba41946a68c1c86bb29c492e90651a9a2cba108cdaf026a050432d8bc3188221d4a2a8c7102da0ac43f28091137a1ee443b91330ff6311c8f94141826a196c5e18daf0c5a14bc2d685231ade310443a886d06ba2e8c0a08089033a5374708816b035e45bc15e80830e1223cc0f682af0c0a3e5c1e18329043621e446881f925222ca48cf87b9046209843e18b270e321cec39e9443042215a44ad8c1310020bb442044ed968631dc5b243c39b5e04d432d8bc30c5a14bc2d68c41028206bc38486050a464d4c7ba41419b5e04d432d862d0a5e2f0c0a0873f28920c562108da8828336bc09a865b0e7e21b443a87a3026a0d746d7865b0a462f0c6b7945518e2050494d933b116e4d2491a82b100ca02444de89bb23e63b7c4be897100360dcc4768bc928a207ec14d923319d60b5424087ff078a102c92c41359b5e21d443681351026031c2768315185a0f0c3ec946f204a53bc6c0872b0f724d2c7c8925d014130b60458a9d0cce3f7c33184dd1f2a16ac43282cb05aa0b4c5e78d7f010514c67ca808d0a6a14c404387bd01a6028499b4315826a204c43a886d018e13b418a8daf0786022c54e86671fbe198c26e85ab241e1ee254ec5230c5a18bc297816109ba4dca18ac7d928de3d5c39587b910ca028418a8a2e878704d4834813509da21d443680c71b5e204c39f86671fbe198c26e8f95270e16ac1e188f110c11cfe291935318b5163ea55872a89db36bc271c813061f1bc4a2a41419b5e51546388ba11956537a09ac87710ea05044368135153a2e8c8998efb07262ca209ac14110da36bc2768875016e0c3c271858f25fa21e40ce873f026a4a724c8c0ef06f242846734135932204d423e8d2b0e5d04d609a938893233e5c9c4889b06522c3c50e8b0b1c6630b45888aeb097e1a4469188090e321cf449c82bf12ba364a39fc87509da45e42c7c86d1b5e05042768875016e3574271830f172229c45008a8b148e2dfc5a18b65172e44cc0ce8593097e264439f84f10ff61ffc400847d10f224e4609933d1602249c31b8fdf1c761b9415e8b890b1e371c49481cb0089357633294670a464d4c99e44ed82820c3c6d7945507ce01c4a20843508422e84040414190ee0502204c5931b6241b49248f850e720b8c49484bd182505062048e0d10ea36bc05b81410ff613b48998991253a44cc44d8d5c96b72d6c6758b769abb1fec9f6499196fe2d0c5b28b97097e33ac2c98991171113b643a8daf081237f20a0c40909c621b47618e0d10ea36bc187887926f64c8c2158d5d253a226c8998f9709ca2c3c4eb8b0b162a2b4457584bf0b260dcc276847d146a050431b8fdf1c760af49c08cb1185a2c441ec82611a46202424589189abb4dec89993231f2e13945738a0116fe2d0c5b28b970e7e2c0425f847d06e628d40a086371c76359c5c4869109022f5639e8bdb1b950506316862f122a17442e48d5d0a5e35140b083cf0cfe03740a0937305ae118a271cdaf10ea2f0c29a85310cc6138c2d98bd49d8710249908e0d90ea36bc05b8665207218bc291862d1b7a14bc218c161178a23449b944099b5e5154038840908420f84a2044099b5e5154655830f081220a4a34440990da36bca2a8cab122201b443a8ecf11c6102483282d705b610d44af8ea30f4626ec032829b086132ae33287e919550c3e43b8c711b5e417479d830f253a2d0a187cdaf105641742148f3b10ea3b0c8998c711c1a4e24415842918e247047ef830f05560c0c44d823118ee2c2a8e0cc71011236bc62d847d026b522c2c984ed097e04d2706c08916ca1cfc25f847d18b63f7c18782ab1c1a0c0a82ec8751b5e31c405b8089264236f6332905d0a464d4c2548dbd1f6d3b0e43a8daf18e237f65898dfd1e764e3a6d7c86d1b5e38546388b1723824634a324dafa38221b435f86af10ea1b1436186871b5e031c76189bd012233a48f9503181b64b6a719d133161e2c2c58a84bf0b26359c276863708fa4cf26d7d25f2266470436286c3206236bc99182e123821afc357925f206236bc343811d1c664a7644d8b069c671a1c35f86af24be47048188daf05c2047444d8ce9161504765238b7f16862d945cb8c47097e38cc80a85930ffe13c437181a1023a270a818c6af0d8a1b0c35f868718e2314c42d800f137a00448f99235005e1d8c00d84bf1c6603bc2c980f70e721ffc40090152061497e8e088750d8a1b0c0488c711b5e4dea91ac87922d146de59491b71639483e16588649abb35742e851c1a382476699086c50d8631c404051c18cca234c91a88b9117a2f140c581950c663ecc88651b799d22c82899c75d0ec62cfa495c3191255429e18d82210541420610e872aa03f1d5c3b18b3a9ebb313c03988c105b21caa79dc8eb207134ee1888d3a9dff03641a54ec3904223c418b8e209d6f0c6c15082db10c93a8e00882b3255e0f126ddc3991f0536be4758f3a9b4f1dd459d476b8ed62e1a6d0cb970ed22e226bec31908c609cc16f4d798e4204ca6b7c8e9207135964738edc949b2e1c5cd8ac9162e2bfc5268ae4889b11340094d5da36e172269fc1d71bb934ee2d588649a5f170c0574cbda1962ce2629c6c30d8a004a5f0d25f18e23e3c5d0c6c31052)) (q (ReplayFast.packedGroup 6 0xb0c43a8ba3026a24446168665049634bc7ef82bd0c6e1fec4148dbd001e00dc0ce8e329d8721b40fe82c310ea04d44888c2d0cca092c6978fdf057a18dc751819d02d651ac71dc87917462f8471d80351c1a4dec05780e51d864e2444d8a5f1d2d3b0e39b85dd16c93a8e13f800e9c7738ec44d8ad116162a6413c8aea9c772d945568ae716020dfc5fb4d2f974253740074c2d8c12286a488c1fd058621d47ef8135185a484c2f88911016e31e416181fd185a484c09a85f1122231444368875049619947ef82bd0c6e2e8c991819d1a5e1fec6de80371c6721e4a358e0da6f637f66a7948b27124e0444d907513ae2b445858a9915d62c444c883d92291353e5cb8a0115162dfc5c48b1916ca2ab45738b0113223e141bf8d4e9b7b2e8c4c64daf9622365644d8b889a5f21b4161866503fa092c4888c51264621d433185af1fbe04d443c948309ce020c10882af042a07e4118946b17c32f8444d8b0b15322bac7528d0297c32d945568ae716020dfc681491190da07f4161887504963f7c15e86650c6e2e8499d94dd056245845f0935914e2216c0488013246a47cc1bf8971005e006c4be80ef0eba3b5c5fb83592142102c7e7823d1222264481987fb12d24f1a616c1fd0586092c43a86650cc63f7c09a886d0c120aac05b8ded18a221dc6164c51811614d46284c2d974602dc2d78513096a139c29b8a330ff6263639c937a855704d45d0933b29ba30b2125c8750cc63f7c09a808d011231c441585af016e21e471d898d0496005c43b8a330226139c3148d2f0a25092e046808918e2263405b82ab105604d4436888b242602142f8937909ce0b6c16b821124ca092c21483ab0531263605b81350c12173c28980cd111621dc27342c383fa04d44368bc30a4618b4317852f150226348069421208a01cc6738d9518b6020c43a821b055e02dc2738f8d252207e49ee8517046209f486b82c30ff636a65938b2d24922ca26cac16d1b27496ca244ce7811231c40b8498d83fa10cc09a484189ce144a0fecce703fa26344208d3b8d8a1b0c9914841905629220fec98d0d7e04d443a81fd23564034a1085d126ca14dc2978a81108201cc97786c50d8604d4436821112b6019400889bb046e02024adc08505564d3a46fcad111362b9a1e1c06f00da335c3fc8537273107f64c68ce70d8a1b0c09a886d0b9218240fe8e1514e23e3c8b0917312b507f64c685d126ca14bc29b8ce7026a21b4469887911be34ec0fe80d1078601ca0fec5d10b9218240fe915d010a063c6ae83ad08ce4c826aec799235934ee46f887911a620ac35f8875131a17449b28841150214bc29b81350b92182467386c50d861a1c43682111a7652f406883131e0a01cc23482dd270d35369d48d95152934ee2e486090ba2401c0fe808500da300c9bc498d99ce1b1436186bf0d0e04d463892352676314c00791f31a9a198c69d898c9a9b31c491a8d45826a172469dc6091a572f8c8b04ce78d7e04d49208609231a1a1c43c94bc98ef2c845f18a9a983b088c14c4bbd8f0231e24f1c39f13c510ce85d8f7487cf04d42538fdf0cc6089c1f38c1d08662ef46f98ea30026170c4c644338866450a616c01313192ef60468135094e2ef463c821d055a1e649484c1d886a05b485f491191c60f141f0891094172b9c8748b0092b70dfc48a48b7972e2b8c1ea8b1490bf0724819484188f23bd239fc5430a7a1b721aec4cf08f508463d2804d0a2d07f62e4914b0ba104d639f835d1026084409a8daf10da196c62092bb11de2f0c2918a9d03fa4d649a987d924b91cfe1ae881310ea36bc10880b70e7e1f64a378f570f721cac43282ef01411cfe43681351b5e0d74409821110ea02dc39f808b153a199c33184dd0b56217c430473f90da04d46d7835d1026084443a80b70e7e199c7ef866309ba41a469d93588e7f36bc108873e8b5b10a441588e286bb0d7432d88751b5e084405b813510da16b445b886d026a21d443b8b6316822e3c5c3884112b516b61ae8daf2576196c5e185ad10da04d4620852326b220ac4ad925d20ca3534596495b90da04d41ae865b1b5e148c108935303fa163e4798b2c86bb21b409a8211162e21d46d780b706ba163c45b86671fbe19948328b9b0e5607ec113822315ca2b2443c8c1b06de2bfa45bc5230c5a18bc297816102d601cc83290811415163e436813504222c5c2c7866528c9163e43a886d026a2e3c5c3835d168236bc291887726a62d8c2c788418ff633aa2c7c1351b5e148c436862f02d6282c316852f02c201cc1578875011621dc99e8089042235140dc937311c62f7c78982d705b624442318f75073e4a421e1d065270d0d7643a886d026a084458b8daf016e36f4a324211826a36bc436945518e22e846558141a9ba4d6209acdaf10ea21b409a865b18822f0c291862d0a5e050440980c7153a0c3c39f87d924ba163a0a0cdaf026a196c2918c4110ea0504108835d016e0f0c32d835d1b5e18b429785231786310462d88b71056210245bc65b178636bc316852f0b5a148c007801122de23cc9f24841a4ba419439381651d410d766d7862d0a5e5154a2487e5260d08460a08daf026a196c2918c4110ea084405b835d078738440b587e52102020a1aec8751b5e084405b8141026a196c3168bc31ade310495c907f0c0a0d7441587af14e2) (ReplayFast.packedGroup 6 0x466ca28421580fe23c409a929910260c5c214821510d2199c87f85d10a06173213ec4dd00e60c44788421589ba01cc1888862842321b459641fd80fe35948ec41eb89ba0a4a09cc469027211920d7c04b228d05c63c380c682d720643c3875082170e44025907681bb295c8388a5280ff01fc35781351882180406e80ab20fd037603f86af0cb618b4297886d026a41646b78c410a462f0c300810b26be3b2423e80dd035e21d438588d111e608449b940dd81ba364c95c410b80fe1abc620813520b235bc32d8bc30a4603744368601021611f40b58083035e21d4384850700fe1abc6b7865b1786537409a8601188206bc38588f308021c242c1886d20b226345d181b71c2218b429785231d9221e40589007029e0ea49bd84310ff61ebca448305107a22dc9d0416b802221d49fb410b80fe4d7c09a40dd811220ac1e18ce680ff04d40fe84a7094601fc0f5887502e2034c06e83ab016e085413e82ab011605ac286862f28f602bc31b85c1021632f4420804c8557003c4b688290a623f7a13ec13503fa129c251807f02e207ac06e850b042b08543fc40dd802a19948ad80dc82e321b409a81fd094e07ac43a807f09461264161827d0ff605c4041850d055e086c0fc929104624f746d4417183fa01fc0f582c310da04d4253849909460aac0b8887508fa0f9a13ec1fd00fe07ac16181350932128c155817110ea129c23e886d07ce5374041850d10ee02dc03682af04362f7c1a1834903f24a442e2827d19790f9e9199358858704d424c84a3055605c4253808918e220ac04293790ff20b7416d8ea10692171c31742ab826a21b43328f3b28ae41ec8d58bc51e46036c43c8349068a085c1d741eb80fe04d40fe84a30d7e1b0c36282c301a6003c415887903d6444477b80af0c5605940398f19042b0b7416d8d7e83d73f7c31285c31e31037606981350cca4634a2b907b222207aca5b8bc480ff21dc43c83e710da07f4155887508fa04d4253821501ba0eac4c680b71746128c03f87fb1052003c0ce816b0a1a18bc15e86370b8232f4522804b17c200d4706407f87ce08540fe82ab01ba01fc37c896d1d463f7a37cc86d03fa11f409a84a7055621d406e83ab131a128c0ce816b0a1a18bc15e86370b8e38ea03fc1350946356c8888073026a128c253827f19ae003c314807e87cf21b40fe847d026a129c10a82ab10ea03741d5898d09464dec1f3850b0f863f9c6ca450b8df24e1c7c843ab98e234ba181c771158d0aae43c81fd08fa04d425386c301ba1b140078c71042a21b435f83ab10ea2e8c4c6937b07ce20ac00a82ab085236547f383030f863f7c31293a2860711f425382ab26f635d423e8fe70e3607ec46f820d0a160c4c181823117c10c0e2518499061a0c0c14d93671961142e56587c5158d0f9e58a8b1927262c42155cb2b05562c9c3e28b2e875704d436180dd0d8a003c4158a492221085606e801503fa04d44368665231a444443a8879165a129c332847d174e0aac3e188c102660f3c10a8ad30a160ccc0589040842b0eac5968ba705561f0c46083cf1f76530c4ad8ad281bb0b0c06e81719742314206ec86d026a07f425382c310ea128c24c847d02e20f9ca6e808310f21434036898d149a037443b8214949b04d40fe83e702e25374161887510da21dc526498d972a2e1c5cd87c513190856251850d057a02dc0ce84a7174611f49bd84310ff61cec11880351a9e37f46168637042a32c628585cc985b226c6584215842a0a6c14e8319075514362868f90949b02dc2538ba308fa182465e804b148b36bc38d92d111362912218cf950f8630b21f3c3e702e221b409a81fd094e21d4251849908fa4fdc0088879056a20ac1e187b917be01cc0f387c305ae0b6c0fc898d05563bc403e83ad08c50f9e43b813503fa128c6ad80730c1221b42538171058621d424c847d07ce02dc52643e798e24cec9a4809107ce4d620b8c13503fa0b0c25184990cca40e4317843102e1256e1988b27041a2ada0b8c2c30cca3cec31781fd10ea04d425184a708fa21b40b8818b118208463e1821082e301cc6558170858721b40fe847d026a129c24c88750586256c36286c31a7620ac04293790f8633e44c64a4d997a00e4025801110f229349c387c319f34dec616cfe71b5d26365ca8b871c122e3a4adc6c50d8631c499d93491c2a02441f3d39514e10b0e436813503fa21d436286c3231a36fc24c84a708fa2cb4040808526f21f0c155cb2704973f9c5944211964e2ca47f38b2c83fb04d443681fd058618dc7ef86630cca21d41258bad0556005c06985cf0be20f9c05b8c790b86210410888290a6108462d784e7042121060698221238e4e346bf45c3a1c23e921f3cc711742351a155c877026a092c5d681fd058621d433286631fbe21b415580b718a231e42d783e7264621043fd898d0a26170c4ad498d974612d44c6495b98f228d428b821101060884157834704fa07e2488c739172121067ef86672906020c273821b055e144c5ef8cf887cf022444584e712b60842155c6650cc621b46388ba12676537415583e70026215c9ac8a710b86006c89c81fb1be5092e0fe82c3049621d43328fdf122234bc05b8c7910ee04d40fe82c310ea244400b8c2d0cca092c69780b7108236f476148418b86401c31a8535150221026dec86d03fa))) (q (q (ReplayFast.packedGroup 6 0x4d2476f91390d4a248c45746bf83fa19664dc943911aa46fa30bca5d0bef07cc12f45c395e60dcc56c453195fa0dcc5714503925a24a448d850301ea4282286d01b17de51dc2dc450b898a2682283c2450e75140e6098bd101ea2f3201bc037006617745164489891224da181c503172a0c0c5c245039d824224564430d861a2e545c2876f167d0c36186876b1681031e43680c689c721dc59040c789c631c406388771c4d138e43b8d31018e2c8221dc40315020ea46bb851287cf02244458084861b1da46d340c7818e31c4a3940c790ea01fc06381fd18e202dc1f38311061a214c5978b251f8a110a186c07f03fa031c43a8c7106220f9c05b937b105621e46c0830d27120b843ae90612162192422185bb113611f40588c2914be2bac63c872903d601cc3e1807b115e25ec1e7843b06da0dcc1a28ad0887722bc1e78aeb05c22314582841908522fdc9978a99156a07741898ddc861b20ac38985d505c22e5c5458a01148e2dfc58c8b010eba07ac597811d08521a445d9843b08620c34a708c47077110c61bb837306f22b2c5738dbb15590c363488b01148e280454582e108e6175c077873d1a162ab41188acb061a36ec0398ae7141605e421844738bba1cdc1ac443b83f61cbc395847d0f8616e436a8d071eed10c61da83d106aa090c7d443e783fa31c406383e710a64c821f3c3e710ea07f463880b700fe031c170861f17464dec43c8a8914fa0f0c8588649270244549bf93890803421463186a5058a226c7e043c38baa2e8c830937b18962e5c5458b7f17124a5c5808bab1e5a07ac6148921132604741e185dd096a130c28b85130c2e012c5658377184d0f9e03f8c711612031ca5f42059822088c03941eb8d2a44c2063c1fd10ea31c405b840110ea07f406381eb1a622caa0f5c5d510ea0a4c638947303fa031c5d19061189602dc1708089011a187c4158d3110f22ca45828b2514c62c9c5768bab1e5a30a458e820506520514205932f156e07ac34a892113260f0c1ab836d07ce467a1e1c6950bae03d439e83c3176d07ae8308c4b03d508165768a6318962b4c5d394951766491c70c40c79042031c10244018112023441587e11b024e1c8fb925d29890f9e0258a64828b01fc1d58a81080614dc29784e720f60ea42898617027e05141a243c3890e11ca1dcc69512422ecc4c394750b721b546d88f76852701fc149420591ce081417988631bca10ea1d5d02b11c50ea65408cdc852734c458f42059042239c47141fd80fe081436286c303fa0044629800f10b61afc8f9807f0d0e385443a829314e24f4491a809100fe3a0c008800f007e25f44b8802f007204d400d80c719d216e44de847d1ec2145a09ac75d1ace16e460b873f0b76176c2ec8be31fc61b7c07b84c502f6270c09a82411e710a4e0fe86c30d8a0044629800f0526006c6678080852707f436186c510b6385443a809105260044629800f007e00e454880650d7e47cc03f8687105e33a44de80811b6e109c4f093df0f4a0e3430b8b388527229403f86c30d8a3a0c35f91f30022314c007897d12e200bc34391690526006c32c8f8f06e6406c2ed80f5010236dc9a38856852701fc36186c51d061afc8f9801118a6003c4be8971005e1a1c2ed85d9010236dc67088571f1e406c09ac0f5098a130c07b8bb70eba3cb409a88010e75084601980f883fb07f403f820590ea06ca0fec87918e21afc0fe8d311c4e0a4c63886bf10ea51cc0fe8d3110560b8434383a9040a23c418b80c710d2160c2ec85db20c21b743248210840b0b8408e8649113628745898aeb0b7617642ed8be30dbe131407b9220823b2e5c5458b911402291c58c8b010eba047427485d90bb630a42618bdb01ea03dc1088a09182616441d5832903d708142ec84c30eba30a42ed813503d50eae5808a0115162b9c1b9901b06aa24a41da820314150ea60fe8d31072342c45bf431196aa0b0e44d8b08852701fc6388b0903fa34c4a5f41fd98e24c8419c8875105607f43a98ba31b021f844698c7a83fb0a4c43a887903f90aae3f08fb71af21cc20fec68718e21afca39937110560b8458281fd006e2c9459089db16562bb459485db17c603d407b84c5098628245ed82ab0bee4a8ca608b27154e3cb45e2817902690aae5d98aed13b62e9c569925920360ee44e181f1201e45520fec6870d7e07f2149c07f163d09f6232846b2312471416e8191080d08465c88b7f1602131436e86e317c603dc32589c2840b192c6ac85ba83fb176459041eb97c603dc07a8bb31286260406285bd0e7e124a09ac4c301ee03d4a3e8a090f92081438c407f80fe204c09a886d02e207ac3338fdf09ba07f447882aa83fb01fc0fe8d652642138c03f41eb978607ac0fe807f10262a746b28a71042223c4471821588424bf2108cbc303d607f403f8813153a02020f5c13500fe4a64108866703d5084610a81fd00fe214c1084215826a085403f81fd0c5e148c409887510a631c4253847d01124ae494c85cd04fa05940428b2729261f0c125421598e2022462d81fd90da04d403f817110261a1c35f86c30d8a07f447882151c2a47cc14986671fbe1374155c31d10c50a4e03f886d026a05c410a881310f245a41498f8f235634aa149c07f10f245a4436813502e23fa404888f11a8a11f425388570eae3f9c38d87c3041a) (ReplayFast.packedGroup 6 0x111c54880fd108200ea223c4d3104a1d421b4c39f068e085c1a283df238e32ec0258271088e34cc0a38c3506d2183c2f1887504a61d2c3a7922f1116214c220806508d6166448485170ab63c422f1c39f068e085c2f14447873e0d1c1388217068a0fcc1f883df238e3e0c02581e303ae111c22e8e8d0bd605348eb85ff11a62354046825105fe220403f86cb11c5235605e80650b32235428b857d17bd235620188b691a70e7c1a283f307e20f7c05e874b17bd17ae02581310bd6094c3a780650b32146a2f5c36904be023417f8ebd167217ac27380170229178e1cf834507e20f7c05e83f30096051c1b4825f05fe2f7a21dc39f10a60d141f883df1f06012c18f831308b611640078e8d1a22051c61a85990bc6183c28b843b116f156c702488b873e012c01d91cf1cc6116414f485381fa075c7314841899e48ba3d3c37f1b051dae4828b308df31e0439446c58b72003436e847d192d1b0e2b9857f0e1d1afe2538ea68d5f403406d806f213241ec44983448cb31e542d6c6071bd9163e06d839d0c163ef40a8454787ea23e445d450d8ce641ea283c87116cd140e1a290d501b60b6c03944c1849225844b2891700f61a4426085d888e7226c5754437a0ca1cc4113821f1c0a153c03943e78b8a06248038bc527590ee6332866f161a1a345874283825617b213fc39f1cc5085688a8332828b07ac5b34141834606841ab411d8f0636ea05cc04109e502de5ab92d5171501fe43680b90d5e02dc03f814104fe0474a39414180fe163c05c411d80fe31c40a0407f81721abc03f80b7811a20a4239811c80ff051414180b90d5e09fc03f85ad016e0ee44098293223208521dcc0b90d5e09fc05b85ad086253749c440b7972e4544149407f828a0a0c43c80b90d5e21d41dc80b700fe2cac40988e322521004708931d27de01f421b862f05f20bcc6d9816510d21f0c1f385a9165207e480f81fb1c4510063ef8e9910c50ee613f83b88507051414143e9844e1caa141c401113602e4357807f105e21d414180b704fe21dc43c93210b5a100458489d7143a297c5858b1315d61d746ff819d0856076c88c8e110ff60af4a708e870a0e0fa41b69405063211aa1f4c3e90a05141e329911503064e0423e8dd30e51100605c86af10ea21dc141827f00fe2d5443c8b9116322d945978b0122a2238c3fd882b257629c40ce81db1c2210041b68f6888030af43ae8e8729c2291c5008a8b07d2140c7c98ae7238a11a418c8d6915950a0e13f80b90d5e0ee41418f0a828b100423980b90d5e02340a244738a6a20a405c86af181a50fc31a948317e110c600992c287d314fc1f48838880302e447988e907724c821f4c5450a8e16e21e1c78321710ee66389468876f2a644898ad08757088c60843158a9238a441c427f81721abc6b5427b86e63fcc80d8f2d0a1607ac49b422d83ae358205cc86d017107f6985827a817321dc05c41d388fa16fa05cc315017251ca063d4d50b7102e618a80c703fa02e40a2c829023b14d413f87c118a2005415d40b990f202e418a8e27018e0c5405c822d028a0474906807f062a02e40a2822d023a07f4063887506224dec858889b0c920a4c43a80b700fe287452f8aeb1bfe2c540ce85b908fa402c05883ab0ff63a5c3948d8120ca4cbc0b081d3156a070c8e380e51b562b421d5c6490eba16e423e8a1d13ae1c4c74394e10a1a2b443978225285504760fe80c710ea02dc03f831126f61c4c5808a7122a20a4c21883ab0ff6360408e43ab96fe2e5c285875d1602280454594e10756496208ed37b16fe2e5c285875d16022804545880108e6047407280ef0bae2ab439e81d717b6070c23794a087572e5c3ae94e116fe142c5808b19148e2804545840d264e0ee408e422d81720c54990414590f202e418a80c72642051421592fd22a1051618a80b91c4e21d403f80b903fa0c54990829326f605141c8822d113601fc18a80b917464dec0fe80b70c3e2e5c580833914fa2a241e143399002141a116cb1927b608b42dd429391e23742116cb110eae4e0458a81810801051603f8310817302e441481fd062a34c429a83ab10f2363205cc0b91a622c8205cc87903fa0c5403f8145104602dc05c8db70fc24a8c7db8729174e07ec23e8b1f0b7218dc7fe83cf045902e66988339028a208c5d18315052600dc3fd8aed18962c940f58b0514c62cac5948b270a163a1ca70873b048a2f6c79680b8828b0c5406381fd028a4ab41498875016e139ca568d3115da01fc0fe8339062a02dc69880c721ca18d42058b2516562ca45938bab163a4cbc21d8ab6828b01fc18a81fd067234c443a83ab018e14dc05b84e7163e52b45d18b2908062a045928b2b164e2eac58e8517028a10ec0208ba70f4e2b4a18ac0c703fa01fc18a8659076e050218ac0c703fa01fc35f8879062a0fa41dbc8290a6a2f0431a8c3302ce53da18ac1fd076e237418a8535267e1f0218ac315076f0edc4148e79178643841409440876f1afc0fe93af24fa01fc06388751d0629c48b480130022216c04884e712e200bc9e8897d076e1fec4098a8900361d742dc847d0b76538474380b10d861c4c040850d28c63e3c3f1941d07be0d1439487ab072a2f9a361c07f1d061d742dc90530d8616ea1dbd27d14e2391c15891c3076e0a0434246c380fe3a0c3ae8a710762)) (q (ReplayFast.packedGroup 6 0x56e1b183a922361ef209cc11d0c2604e40ad807f02ee495c015804b073e051c1898841067e29720adc11d0bfe1824307836282430e7c02590a7024201ca09cc04b073e056c08e85ff0c12183c09d88df0bd604e41b1c39106ce222c79341398c1e17fc0db86090c26012c03f817702420ea498284970c5a155428b4121873e012c18f85a514b2145c24b803c823b00ac1cf804b029a32fc46e89e30162036406581c503ae04e4090848302b6149c30c811d06c606d40bb86ca823b1864241802b13c6075c025839f029a03643c6811d12ca004c53446cba34e146459c8553214e01ca30cc02b00960e7c0a680cb0242278c0eb848302b6149c09c81c501b202c446e8cbf007e133c23c8363036a05dc3168a85234d149e2f684cd2699120e090802b23ca1864090804b073e00ac0a680d911ba32fc24181b502ee1b2c18c80730b32149c9a8851c8d971864015804b197e0e7c0a680d9036a05dc06588dd053e29740f9803d0442132c91780728c332374025878d09a6146c2cc80730baf088418c8a5c890704e401589e3038a012c1cf814d01b202c465f836386c60e441b3888b168e2d242eb800c824304e401589e3038a012c1cf814d01b202c465f868702423c5c3c687a102ee0e441b3c88b0dbe190c5aa41218056278c0eb804b073e05340658cbf036e056c241804b073e00ac4f181d702b632fc0db88dd02420d9a0adc21702b600421b3c13900960e7c015814d01960364501887b10fe0d9c3d0817722550d9ea268a68824306dc00c80130dce21ec43b88710d9a002ca61922f024106de365807f0d9d04e60db802b11ba278c1fa813908aa301a09cc02b13c6012c1cf814d0196036446e85e319c2075c26580130dce0c4c26684cf07ea04e447588f9110106de025839f0056053406580d911ba178c67083f5197e06dc039822124cd06de24b85190a2a1e7c2cc812da9461554460402b873e06dc1b383f519760d0c09482870056118a080c55d0cf900ae0158105020218640db87a102ee04b446e8173020e0e7c025887712f60c4c17e8297046e085c039803b092e14b49f3497b9522110426883df07960ac415c80730076125c75648dd873e035427cc1dd18690d9e01581b70f4218640bb80fd90ee39ea015c1b7073e03f408180ff09f2237405880d502520d9c015898112f611f443c85bd1d3926062ce85a31522108c4b6497b80960e7c09681b701fa03fc27c88dd01aa04a41b380e50a2a12d443c898086cf0fd4987828706ce118a015c0fd0c3206dc3d0817701ca21e401548dd81fa13e430c81b70f4205dc09680e5073e012c61a9203038a078c1b144f9825a13e207ec12d01fa13e606c85cf235615648e340fd8c3206dc3d08177025a03941cf804b01fa46bc0e281e3025232ec1b1c39112f60e441b18b6509cf22645ac43638bba0d0425a8b730c86110c73986e4805700ac19d417780fe002a07ec1b7249a186409680e5073e012c045808901fa06f40eb81bf186a02c406a896d00e20d8c25a84f909fa139c23c88dd0aba05dc7168c6d1303177419d4177803238140bb8c5d0cf523760de896d037e493438493d90abe2f141c88bbf11160c421b1c1bd12da02c407283632772125c28a85a30aaa155c2a593d913020fd44604363837a25b40df87990f3e039400c85e311ba0d8c28a8a810aaa4f644c0c391111625ee5a383411691222e44585ba86c7178c00c80e5080633349ec8363292d23762d18515199a1c222f1c21707ea499a1b1c3cf07be23720dbc619025a0e7c02585e30116041408181d7289a34440db801914d906de096839f0bc6075c61a80d5020a1864081804b0116469c0db81bd27720d8ca61851904420cfc23c80730aae0f1c7a445e386d21864096839f0096036406580d50252178c9dc83630a32132c2668a91022a0c4c77945e38032085c8518cb30022178c2688a6886c74ee424b91c500e60c641b14619825a0e7c025878d12ca25ec54884d30c32032c43e887b022925ee3c6839f0096347c09680fd037a075c0418c35099e035428d85190aa625b68e28e3d00e525961298313053d256e26989438b32145a098d2fb094a3722096c1310f1a04b41b44131825a0e7c0988344926f1a2409a49238c721b1634486c491a723c4622413191a601fc025839f025a237c09885ff0c12183c07283cf07ea0f7c49188dd063e23c46608a59194610ac03e492380fe1e7c46ec8dd16ca2dfc1a08b7291bb190c9c048d3873e04b42ff860f01ca234c1a583f507be237246fd0ef0f32513246ed32b1db6018a46ac39f1975234e11281fb0bfe04b430780e5073e32ec469879f06d1234e19d932b0bb6018c734927523762e4a445c6430c722dca1b1c841053e118c1b1825e908302340448313053e01f42314619873e012c61a851b0a3207742a985eba38a489c03945e38076045421dc217049a0a721b4c39f00960d147c18cbb068e471c1ef821706d20a7c18f8313088a116c22c8e8d028e30d42ff85e30bd62a4421d888101fe00ec265922e8877012c1cf834506d20a7c22c814706263e0c65d91c707be0d1c10b831f088a116c7468c350bc617ac54885ff10f2045400b843b1dea18622f5cba30bfe040c07e81bf110200ec03f88e3245e1fec25a8e9f1221178e1cf834500960da414f8459028e0c4c1a38217238e) (ReplayFast.packedGroup 6 0x11f438b871b113e1f0c4d8925503f600444dd801300ca003c6898c931f1e08344d9829b053a02041f2845f118517de2fb82a0948b066434145538aa6156438640519382014414b4a1d96ae19245cf4a1b817e16ea4f3c55906924c2c2e3867c8e0f21c443986fb03c643e498b808b13cd07968d3808b1e2e1c1c387819303c9282e05880d90b762d5a4fbc9050c1a52ea4dcd0e1033226e24e4d0e103321cc44dcc55908ee450403949a18c1621c4a52886f005a2d9c5a28b931bf62b324c9c5e929d9263603f898190f22bd24bdca7300fe2a3a4b6c6930d12256e581807f15e9250e44e8b0291bf35e497348dd837e053a46ac60320fd214e7848b9e909f3e0458048439022218a3e7c3cb078a06e4763474fa5d22c123a6ceaf16b11bae2de86e7968612345c446d782ba2722367d0bf14f20f1a365c6ad0b3a1c1a321d185078d186658a8b11143e2c4a2f5ca351a72520a2f1c60b1435175e45d88bd0fd238ba284c7c7232914064f98b3089f722f425ec7e91c59120e25c84bd1769114e31f94e287531c6441d81ef057e098c66243919bea23041fa890e86d3190c5b98b7f0c722d521b3c8bb11720fb47164363a1c246c2117c1bf036d03e6490898f0bb6176407c8003099104eea4e9498807b012c1cf896502761824307803c8277146c87884cf23e900f609d804b073e2594015803d024201940eb822f0632297416c846c845f00ac01e804b073e25940908065083e0aec08e874f0e960ea43e04121853e0a7418c822e807b21d4a4e887d00960e7c4b2803d1fd2107c1b1403da93a21f402582c302760e7c4b283670a2e11f42528073007a0a7c22283631856107c0e78a710886216a01ec065024200f21b3c87d073e012c3a68c09053e107c18c836380960b0c1cf89650882075c0de81470106032403984a520ca1be209dc11d00960e7c4b2802b08a6115414f8a5d00ca43c40de841f0856184c3078609028e0284484813b045e09c409091cf0587133c24d851684e301cc6278e50827701b411180e31dde145c3a68f12823b012c1cf896500560c7c91c8a5d00ca075c08e806d05b60b3416c82231afa11b487881bd0c12051c0718eef02761d3427d8eb68277145c42787b8823b012c015831f073e48e452e824f023a075c039822f0242473c267849b0a2e04ec116846d037a06540a3413b90b21be2090c39f0192214a08ec06f00e2169411784a5191e1bac28b402b873e012c015861902761e344b28d1f04e201cc08e831f24722974161806503ae051c0658121099e473a161c5a512b6206c2ad8864823b0474304861904e201cc015813b00960e7c3c689650c1e0b0c0658853001e04c473184d312b60ea42ad8363053e0d9c1ef80bd0f7a012c09d878d073e259416180cb10a620940074367873e4fd4161436388b20d12161c2c30c3209c4039813b073e012c3c68d1f12ca0da44ad8363099e0d9a1b4c497010e0d9a1b1c2c30c3209c4039813b073e012c3c68d1f12ca256c1b183678106280c668807f22010d8e08e804b02761e34304860f1b920ea41ae42c38c3209c4039813b073e012c3c68d1f06d223540658ce1099e125c28b427182761e342eb413b8c320474304839f009604e41fa836304e2142428082c30bd601cc065813b044208dc2f1896d27964d0a161c39f19760fd41cf813b05860c4c231830105f23c4a161c0cb0bc6338409d83f5073e0b0c1b38391011620b45e2852d0f6d0d9e09d83f5073e4fc4143846301620fd41cf828708da23ac22081cf19fa27da161d30f050e118c2128c61002509c609c83f50c3204742ff86090c2600ac1cf804b06ce0c64189807311aa032c09d85e319c20b0c9f8827107222204212836a872323ac215846686cf04e41cf8cbb0c3229741108073042e0e7c025829f02720fd408e80cb0276473c420836705850da61fa85550aae23021b1c3f50c320474304860f073e0c7c3cf8ccf18fa4df48b385550cf904e61cf813901620474309860f005618242ff86191cc607140eb836902ee0e44241836302ea185e1ef834489072d545b28b730c7232ba1b1c6430dbe3c6c44c8c491d350b0e24b80130996250a09cc39f298e00ac025839f027207140a380cb023a18242ff860f06c612d416184831d3a4cac83785bb1086192436b8b89173e4cc403187cf18e5120e30c839f063e1e7c52c812114ba00648e742c3823a1824307807f07220b0c4458b5485870e4444581cf05850d8e09c811d0c1217fc307836300fe120c1c8452796a643d42dd448391162d1c0068b4886c717fc304860f1d3a0cec99585bb0dae176209cc11d0bfe18243078139096a0d8c03f8e9d06764cac2dd85d90c9249ea1b3c2710a4e097a09cc1390f3236ea09cc11d0d9604ec06586190c2e04e404685ff0c12183c309839f00960d9c241829f02b629740f98879067e04844848d1a8d9704742ff86090c1e184c1b383688c3300ac1cf80d503ba398a30bc39f298e00ac025839f03ae051c044811d0bfe1824307861306ce120c52e815b067e149e2128d3e89070d9c182831f06c62e8c03f8e9d265641bc2de847d0b76145c42186490b064cc441e415b873e012c30b829e827304742ff86090c1e184c1cf804b0272032c00788df0bd60c4c0ad836782ee0d8a0adc00f036e0a7c3e982f702b61694432855b0a2d)))) (q (q (q (ReplayFast.packedGroup 6 0x7f227dc89d0ffa2dba22cc5c90b9a156c33f41fd87d622f422c81fd08bf19941bd445987d622f401c8015180e01b484a41fd87d622ec45e855d007240241688e2f00e607f40cb81f520cd11461f58458807f23e401f8451164511668c59196807f0fac47c88f7164a239459888f5165600fc3328c9308b21abc5e244598cca324c82080db1789114647c844191ca0b9644e8b3081033c5c59c403f86f62c7c59186390d1a3d3458e86dd0b0616e42dd847d01620d1486d88911126147201cc3eb1855002e0059201007e2a72007c6050b91002e92a80130022003c7b1800f002600440408ce11f1e002ca288039136a083417293590ee20df4452897d12e20ec409042c9866a0cc40c082c9011d048619887190e360cd40c082c91b1d00e6007800b002600440408ce11f1e231401c8a91144641444d883e51ffa30ac31b889d135608ec332866b089e115450b80e3028e33948b040918e7e16e201fc081005f00bc900800b28a20b949ac876500260044007803f140633847c7837d012245a46b488c917d502460078011002600bc900889d135600fc501809113620f9409092ea812300bc44f9200807f4404017c07f14ea2e9c0098011001e00bc4da82e526b2002ca28803f1f1e0df41068e7f06621f0c1e788bb11d6020201fc0130022003c048402f80260044007803f140600bc048cce1010100be0088013001e00bc50b807f14ea002c048885b0c7216e423e803f14061f8421887310a7201c411444318fc24082048c0910022004c007803f140605ae474801a812301fc009800f002200fc501808111d633543f08c2b07ee3812017c02f14e200fe03f8d20805f4634040401b89f60d9a005c0810016003c009801119c224dc538400b85ca4d640098011001e3e3c0058373007e283a005c16b2402004c008800f113e26c400583e524a9002e009800f0022299442d816b2402114401f9169005e227c4d889ab0036002c43d8ed923e5002e172816b2402004c008800f001610c444b88cf14061a1ca1c831919560242218c16b2402004c008800f0816225c501926302431f9c61f4091950a285a00dc16b240200fc8b48013001e004422889ab1192004c008800f17ee47cc44b8a03199e293400d402f9f1e00fc8b4800f0022004c01c8a9100ca4584017839f079e0cc419981fb01620a5c22c8146807f05ac90080130022003c89793ce805f0044009800f126e280c8b0839f1f1e11444d58a6505ca05ac900803900ca00bc65b889f13620f141e3939d10ae2f740398ffd178a04840bb878d026616c4a1b402f801e00440098a6510b60b949ac816b2402102c01786990282233c36f87fb0c6e3ff422f402f869a05ac220840b001e004400984511356299442d9201005e233c343869323e650e443d89b3199e20b2017c16b24022994172935906aa45841cf800f0022004c22889ab007e25f401c802f00ca1fec4638431137a176439b80910ea21e0c22fc45f136910c60b5920100260044007803900ca201c4018091247210c24decc0506aa0d5c1308f33127200040528963066a09240fd873500160a7249bc16b2201215e18c82cd052d11460b5889d240105ae532885b05ca4d640088013001e00fc01c8a9100ca01fc4f08a7522d211443a98bb508620c7c0b5829f01220e4c1cf87630eae3e3c8b089bd10ae3dcc50b84a70a3217c408891f288a3114454e416b863e05ac478878910323882228c451178626f4548806513c245a403f8a7514ca216c5e68a9100fe29d4532885b00260044007803913c60e7c0a3860901623c9450b4451978626f4548806513c245a403f8a7514ca216c172935900260044007897d007225c45e0916100560e7c7c78373126e02c419a887703f647cc0db8297001a0d04611845108c2130c5ed8d1911c524de0098011001e2f0c4de802b1f1e0774548806513c245a4532885b05ca4d644be8971005e2f544da91d7126e27e450b879f23e609ec19c801a978345a403f8a751782216a5eaca9100ca27848b4807f14ea299442d8799126e2f368b08bc182222f0249bc735152201944f0916900fe29d4532885b05ca4d640098011001e25f44b8802f0056056c0ee91d713f20c7c50b91f3003618e449b4bc380fe29d4532885b1bae2f0643b91f2954f16a43cf851a94cb2a9c5329200976b0b949ac875d1539299603f8a7500260044007889914c92eae611875d097e2f525d3c89914e12e8618f879f1cd5281e3c48a06954f23144f99256950b004c008800f0072019414f829b06da0e4c1cf81fb1f1e35b48b044fb97ca13ea172c08110da21c4542885b120a00440078013007221cc4379317240200440078013154e22744d582e526092a9e0d98e0e953b21d40484a8590da21bc048887124021b4c0db8735002600440078897113a227c50189ab136206cc3328cab238529e63c78ca494d318345344a6d91f619bc62b4a698f3643324ddc5a31d99117e44188c5002600440078897113e227450189b1135626cc534887b0122002c22f49b380da0ac4789445f8022004c0078a0311061c4c01f89bb17ba50e42f0808108be26cc6678519142e49ac6c489bc94d3003c0098011036e225c44e8a03287226aa532c9f3140529363fe887b012126ce0db807f248221ec048800b08bf480436693590026004400789b50eae) (ReplayFast.packedGroup 6 0x2e2c44d8b1b28aa0f8471e87e51b2d285e3af87c5115e34040be93ea941f2d5c438804f168a229430583a30b261b4c5b391131ace1b945ba8687038a362c992945500e24bac8d78a03883e49f24f6c17d13851fd631c8b748cf719ec5ab87a10c0e0eec733467b8b6a0dec2da87a10fea2ba433d8b8116ea18e459888f91d1a4c223fac7a1073621c45b383bb10de3a344398895155e2c0c303860d03663c6c5f1467b91ee183473343a98eaa523c3e483a88a1b37d428686ae83730f2c1e281b9087d11063fa91a6821f0dec4f68b2306f627b408784410cf5043e08789ed1f3d043e5078a0313da0dec33d863710de285c7468871163a28c45fa810e942f21c450b4a318f2e201a50bca0313da31da507c9ed163d1b26364800a940721b45014a079052002a501c9ed16620dec4f68b230d1a2c924f6c37b0cf60e841f28e5f11f215748ea886f0cfa102c210819308da0c7c4f68a0316ea3fb40fe4a0386f619ec47c8e5f0aba0f948ea84211fda280c08b837b0c6e19ec01f88f910de397c2ae83e523aa102c21083a10cfa064c236831f13da07f49848ae894070dec33d88f91cbe15741f291d50842280c44e8aae94070dec33d88f910de397c2ae83e523aa102c21083a10cfa064c236831f13da3a344388f1b140633a40fe8b44940707f45b349ed96da22745c9490da1b2501c0c680728ff3180c29385cd1fa21ea606880828e8b17242e684a3200e46241e345238a462fec04141e79bd6079a375c2b907951b5e48387a8805f10ac214802e8adf129c6ae45279d7247ba26cd06506231cac3948227095201ca14dc0db0ce21732143c2db0455033e26c8b6a810b21bc0e783df010a00ac067828720ca1f0c14d83110ade1b5a188c7c306220c34058856f1686149c5c4456f80fe3b6a293cfa303f64ec221ecb4911322d5214dc3df00560c3474f8b8916aa1b9c38b41cf8726364406585270ade364405880850056033c1439065087a1f0c23c894705b64c543a4886f0f82073c8089365056e11320e7c1fb05361d1437581ce8e8b0a6c3758b490e87228458446eb8b7a425c375456f9b22032c042802b019e0a1c832843d072615bc1a146eb9c3e2daa36bc6eb16a915be16d82170ff2020c2a8847a8a4f0d0c10b808289ff107c1e244f7904e002a17cca3105f213d620f800a85372e6c5a18b8916aa36847d1428780de01b41f980d5248a1fe2067c0cf05362f1211bc28708d9033e1c980cf07ea0e4c1a28237010a47c485e40cf9976033c5e2423790f621f4475886f09fe1e340248783116223fc47e83f5010a0e4c3e18745068a1d0c1a182370162037c0fd821709ea18cc317855108063ba42bb8ef700e628d427b44ff916223fc47e88eb10de0fd404283930f8621f443d834529920d0c05880df03f60b6c10b84f50c6618bc2a88ee90aee3bdc039853709ef002c36b8f2289eb149c78d8f4717922d745528be315f113663b48b6e810b021c3f3808484a723fc0ed8d4908cd021604283df010e15742a8825310ea4d9473d4085810e156c2a88393068a0d0c0698217010611ec3a184d88107020c04244d9810e156c1c990df0aa20d742ae847b0092259426c800b10ea404473d408787263c3c8e28d42810b021c042800a84a70e4c1a291c721c2156c2e841d589ea1f6c5cf8edb09ea094c0ea8b310f12204418f88690b061f748c487db173e13745c0887d11322dd40b384f719861ecc694811d24a20f2443d840b0e0113de5cf889916ea13dc31b863289ef2e7c44c8b751fb618d227ac2530f1220448cd8b3084a7413c129429b80de41ec8ef425383aa2e045ce8b9f121a0a6c3e187d909ba1f7c43d84f50f120c7c1298b9f11322dd427b8b57143a16ec45780b11db60f3c8e3816707962ba44e08a5d261113de5b38789063e094c43e8b031fbe356c557837901de13fc24c856f0b9a13dc1ac8231140d15be06d80d1032a1c044f6889b08163a1458d44ffa01a137e380889b0816137a27acb8b173a2d143b7889916ea13d47ef871708fa423227ac0b724e10a6e0ea829b04620c7c408878910ca21f45818b9d10f61edc5b3856d1fe2047455783791a05137ea318b1a85370c7c408878910ca094c503856f0b561ee427f84f524720a6c81283931381094e40887dd10ca152c3db41d584a607520b0c1610c65094e4838b3083ab075418f8b30849f1f742d3886083ab1e24408886310d21f6c2d085a9173e094c00581d50fb61f7c40887c11b8239ea0eac789102221a42d0886309ba16a43ed8b9f04a6002c3ef8ebd14060754503887b23d507560ea824f09bd280e408878910c6137443485a10b521f6c5cf8253001607543ef8ebd0032137e15d8b3084a7094c503887b09be11e460582b71db50aee04482bb13f3462420f846893c3078c30789e28bef1e743058873009217dc14f49bd8f861f1472f8b9e903b207440d800a936b23fc61e84669363225c5ce49ab85960c8a45bc01900e222da4bec6011fa925c6307804b154d09660f98258926f0364472c60520d523267ef91aa918f227c45082c1966201fc59140359fbe0b02019c033006a0d6450c4893873e317a448c799190519d61b38c4f0cea0fbc45e485b872e215e4828894900f1f8445c87290ab231ea357c8bd0cea301a33fc55b0b9113ee046843e83fb13ec467403f807e)) (q (ReplayFast.packedGroup 6 0x20c87081970965096683281670fca13ec3d986350fca13ec3d8906502ce1f8c7aa8e6500fe1eec0058c5506be439c2bd8e53233a3e649858259072e1c8c3a8888089f75094a38435f80fe44f43f190651eaa51244cf8197068a0d7c27d4c7b8a4614d431a818d02de01cc292808298b7078c307870897cb036c8a64451832e38bc33280d3059a114259fc3f5191a22ec0cb8bc48827104c60288ce966717642dc86df0dba305c0e6856312a626242644a178dbe18dc8a648dd81aa480a383c2f323d906160ee917a82fb05f40c286de8bc72cfc5c686d30baa375c5b7807f2505163e06b86670b990e8e43883a303c64c5c46e8706868f2e5c44c8def00fe2dba08ac0d9073a013c2c7811510e2275425490df25ba0d1a08aca17073a182c6c581b10bc6487c08a475b86de1d6c7b34ab987be328477291ed08d9001e003942292db175c1f68be51c5e22e247ac42108cd1fd63ce83a1005a240c18f86070bee0234710478f95ee25b457942fda2fa38bc3fb917084bb0bf412e4489860e12247c54785900a36c21d3c3a7155d1a76414882b0015151e3fa8b56836b21cc0da8871164206d42a38b23036a23d434e94e6836b1e143c781b50f361e744388c4d16662aec5788dfb168d1e163c781b50f0a2d3c62681b50f0a21c455c81b50f0a151c62d88f4957321b45c9478f8f1e27cc436854710e23c6c55c46738ce630f255bcbff0f6d1e3e43681b50f362c743c7803f0a8e3c74598478f836a1e1459481b50f3a1e3c5938ab715a612347014c718fb61ee255cc1b50f0a1e6c2a3886d11ea2ae478e927295731f6c72f48f590e206d43c2879b236d151e0da878511ea3b740d941b58fb606d21dbc0af01050bd657583b71611042621584688077042401d42d5a28a1efa0dac86d11ea22e445d86370f1e06d403886730cd219dc2aa82d50a8e0bd455c867b1716318697b8b56957300fc47a88b90cd23c7216ac8f510e221b478d88730c6e1e3c16a8e5f1e3a2e2c5ab93bb294a4bda16ac19905ea043c1ff41b591ea22e445d819900e6461416a886b036a197c37b8ab898b72d7c34e8b6c836b23d4a2d81b50cfa181c55cc8951e3a0a120dac86f11ea3b740da478f8f1e23d440342f185fe0bc4431418987d6448c1e580ab031211424ffc1e3120e11b24d2c79129e1217618b842908d511167a18c7c81ff111478f80ff156a21e482840ff81fe2afc7908f1f0836217489388991595217678f887d056e0ae47908f1f083603fc1b68abf10fe2af412d836b10f203944ff8acc81ff1114558837f15263c8478f836d00fe414455a841b10ba005407f8c9106d60bdc630485d888a01fc78f8f211562414455a841b1572316c4d2920b02ce137442e49a5888a01fc5668f2120a22ad41f289a498b73c84222807f20a22ad478f8ab918b631c2486c55d1219316e47e923695731114558837f15263c8478f836d18b62ae403f9051156a31ec56583e5138e059c0b791bf17ba2f1442ece850bd2217263dc44506da3c7c7908ab106fe2a4c55c8c5f80fe317a55cc87f15822afc55e8c5b11322b2c43c9051156a0f9455f8689158e271c19181c522ea1b7c64f80ab0c6e18e455c8d8515751116558837f1e423c7c1b6844511fe23cc638cc5f15950c8e231940106460bbc1e244459526078c2228c5b08d6119c16a8323223e31c462d889f193a2ad262dc42708362b3444f8ab4888b2a4c0f184450dda316a638c87915991bb63768e2c98b72a4c0f18acb18b631c42334c7791362ad262dcacb1526111462d8c71884e317e44b8acc98b72b2c54981e308d60b5498e86b991322afa222c1e318b6111435c800b084a040c233836b18be183c302804f028e0654071801518c321f412d4c5f83c645948f346b983c6168438686ad0d7239ea222c1e318b6317c00585a10e1a15dc2bf8445136a1fc43db46ed87ee352a222c7db118611143764c5f83c610944da86730fe222e262dc3172475314e19685bc98a3078c3078710855719bca1840398fc23de4155803890bf1b7c42f86dc98830fd461fc8ff1185040645e810111752f8647c83f51e6a2f846034c2d95b23ca4349807f15d12f5647b9416979b2f345ea4c0b838206da604c7911f6d2fee5fd83fb07fa313c4f34bfb91d22fea21bc0d5086d279e7168dc4886f0e1c1a2403993ce2302004c0390fc237d46158009033210da5fdc8bb117a1fdc71643e98fee0fa235dc6b90d752fc606f834497d715fc0db4be788ce11b4179832297c30e5c7cc4bd58fc230ac45c819900e60b644e49036979b1f9c45c8bc397fe156421846bb8d76002a5e0c1d517252ed630189011ccd283e58d8a0f1cce0ca43b59050941f2c6c2da887316062f04394872b095212840fd8223043201cc04180d10b9a18dc33c8b9f1836283c5da4bc196361c4c7c393c8976b0dc45574ba7902a205c0054aa79b82404254ecbff0ab22a467a4873093cb03043e485bd01820dfc4f287150f4e0cdc0c290ea950b1d543ff945d107113ee04584fa94eb2e2c5c98e7f159929c648b848517a529963dc85790f7d29363dc87c10aa214e2518c1c1001526fe21689be942f182c1ce80d90299283e5ab860b0ce23a9c5c084a71cce2cc44818b9910de2d5c1d18117168a2e4c2c9882f1496283c4388b672226359c3728b750d0e1a5434881c5142e) (ReplayFast.packedGroup 6 0x21442d389f89a4315ec2ba862c84ab1e2412a87509a3f23c49bb4d19810e471c0cb86849a271b0435e800a93b3241c40e89d9103a002c18b88628847108c212800a9a231aec471410983b60422683c9290a12083c38f419f833e056267cc78302ed339e5688cd1162e4e7c575489383c6241c44948578b7616e45f790ec871f0e3c42b43118e560c44113821f0ff133860f9822899bb18e46f446818c161a02668c86d19a22c121b1c5d706c637d266acf1d1635334658d8ed5163222746ef8b0c9987078c1c6846a826704cc659cb19266a01fc74f43e7852a3caa10ac0c3042901ae44f92a700d62c3c099c9f3160901ae78e92a70cca227c58a89d714be231444b88830da6330c099910d248202c49b2852f15020f9c317868707221f0c0c28bc519aa2c440bc900d0ed21c645688ea50666083c1ee873f00d50e463328cb28267199458a888308fa33541c888c1117204cc6688ad11d4a0f3c4878331187a116c0fd84a30952012415092d099ab1f0c0c28b110ed21c5a661c6d31e3a4a9c3328b15118a220c66185d11b0a173423e8b070bea1dd42c98b0b0d26327c27985db038a0104072814719a21f0c0c2929299a3230445c8457121d330e33280d726ca2f142978cb3a51a417a2b5c56b196532f62c98d01107e1524659c2e7182532c65e990a11765194e3298a1a994b1a648e44a718e321c5c1038a70990b2be43b48afc82bb17c46f6403b807605741db44098eae1022611d44328f90ea602f83a897571d54a4a488b8b6a222a4eec07f13b90f9e33283e6932701fc4c946a58ed21a92523c07f190925f603f93fa8ce301fc6cc43398c9222ba0b7c8111df9034e3aa8338803b01fc00e408381a6020a0b1c163010505760ae808282d305a404140c98192020a066c0cd0105032e065808281c705bc04140ab8156020a051c0a30105005e00b80e282e7005c0b94015802a05ca086c0150219190626885ff0bd904d63f08135030a03f2310c8f31cf506be320853d0b7104d60d787e116ca17845cd8135155a06145b987d9172e2e44832889d173e1884580837917c603bc6e5868716862cbc4798bab148e19c44be4bab8ff6238c2058bf6948f07843ae87c31072289c2c18acb0e1a18dc8708197248a354a310c7e1030a2eac5b941af8fc2061464b8b65026a2ab473d8be3147104d63f08b650fb22e5c2f08b9b172206145b990650c422dfc64b8ca51962077409a8b6517222a2c500800d18460d049ab84c301ca2f6c0d7413596fe2a2c5238a0116aa0da409a41af8eba035c30484a7035e451c0a585d3159601041b68637144e09b441a86dc99631f845974ca58fc22c043f08185143b21e473d46218fc22d940c28b73172217845cd87d920ca1f8c3e18b2f194a2874302860f0c422c045d5c89d10f22e7a310cb55172e2d945c88b43151628045d5935708fe18842dc4a1d81ca077c5cb8a8b148e28744f08acb1962052c1b6838d160203dc11e8a2706aa228474b4cb1972e1d740cb889d173e23cc62885830b3a20fc017830521fd28760ef8cb123c2065c50e88f31fdd32c65a184bf1596013c0a7838d1b8e2c02652c7e116ca32c43078ca4996341940ef87e116ca06145b98cb1196622742ed8b9f0d0e23cc636870b0b3a4384017846699670db41c6839f160236945654cb196ca32966e58b42975f012c5d74ca3964622645974c9796e62dfc3448b6499232dd45b78b6d16d22cdc3fe9072991b225c5ba4c599536044459045ad8f2e16b2553c89f161928760f0907c941f02c4072814c936333a459b499f8c6e174a3fcc6710ff1178643685e08fcb20ac35d47078ffa35a22f0c7e1030a39ea1afc46d0e0e119a15aca1d1701059698e8aa681a30594041401181a2004212cc89f25ad06163f0808f01c301fc99a40af8fca4c7405780150ff20dea057d065015e21bc0d980db11a9034615a8854815f419443781b31f862354047807f0fc2038430188df254e283c574408f8fca41940b38259011e0dec7ef81851f8623543fc80d122ba1baa047c35f0d0e0964832816700fe1f9404786ab263a1ac4356800b056e18cc29b87af1cca391c4df9261079e01f42f08b9d15d22d9c581899f010636b4057499fa56207ec87445e186be023c35886ad20ca059c00587e31cca46243f092c4811f01fc04789b1030a023c03f87e10fb209641af90650fc61f0c2f0899f00fe31646468897259d32360b3807f191931660b3807f02f23164646d2bf256d31661e78f9d0382316463dd0e71cca002a62cc1c1079e1a1c03f86371cca002c62a8897185e00dc9b88b9917022c0c5b381451ace04d45f18b32933f225c4578a1d1771178603f8ec489f7368c8ff8c0c830b0d7c83281670fca0612047c2590fc21f641af906502ce1f943f18b9716fe2e6c0478b55030b3f7c31990e70f660f341e59261038231642f081b6811f291c03f8b9f15ce2804343817909f6267c5808373236631ec31b8647151628041d88179165e0614162808e830b2b9c580837323460cd4058818498f71b7c36e81410b1640cc16291371385267e0b3899e89f71a1c0b384fb1602267e95f8b2e89f7291c03f8b9f02f20dcc88e8b2f155a0ccc8d980b1030a18dc36f86dd0282162c4e144b3a3122cba1afd06502ce0d7c37581990c5d0d7e832816718861f943f0852318f6))) (q (q (ReplayFast.packedGroup 6 0x2dd452587170d4e22bc197832b10a614f47c2873f107e1a542b582e72445214e0fd826109d216d45478a05149624b415f89271306011c2488c170d0e1a5436c94552066049c18c8809155e2ed452e46a78c9a24b415f89830daa503a183cb9f17321f145ce87690e322e7c3e2889b163622645ba876903f61c5c23e89dd0d4e412a021cb8b060e010c45687c310a6320a4e8cf45076d257e394847d24e1253639c8b92915b0c1c5cf804317161f0c938847d0e52214e6358e7a8c1b107417d84e18a5e518a24ac91f034a3f72021c307173e22a4021411f8c1a4f8a021cb9916620c1c5cf849508fa2e2c3e18e7b27c6010c4e88b56808707ec5cf830717022e645ce8b451cf62e2c59884951af2164c3ba847d09e61f343e587c3151e281425084a9008613844928bd30c9e047a021c1fb00862b3485c822304322ba4039837f183643a40688b1b257e2c0a270cb31173a2abc022826109c22ba499290e925d62c0a270c39509b20fcc86f449597022e745a285930eea2e2c5cf87cd0f961f0c5478a0509c218dc4568853056a1924327892d0e521cc42e8898302ee33e40fd849510fa2b34581804321d22abc06c8ae889c32e045ce8b450b262e2c08fcd670dca1a1c5cf8edb1cf6047c5ab945527c60b64244c21d148d047e0d28775151e281452585bb016205ec48f8959039a030408f8ae909e20f7c92283490ace2b340fd848912990c1e5cf8e311716257c0c284e1173a2e645c08a8f1496356c5a287750b26359c41f872902ee33e439a8acd1a9e15243728307034a1d1a6adcc6b0e51257e15a8b8b10a6257c5a28d5998d633ce0c28c82996b40440db862c92bf2e2c4298b8112122cc45ce8b990eea353c3fd895f030a3ad24afcb99173a2e2c31b81850bd2257a270c90916622e745cc8b8109c2214c15a84a10952129c5a287751a9e1fec4afc7751a460c1431b818527c61ee489f81f5059a0be403990ff01a218bc3438c9f038a45ec99a44e188fa13845cf8b99173a2cc45c0889916ea061445783cf1db612a42539441168a460420f87751ace353c00586870ff6257a635c78102ed30060c293e297c313247a9849093931f8461588071ef222e44e4879919a52ed63c68b9294eb16dc1994997932e22e20b0c199032a058429b83b6937b196c0b689a18d6218ba476cacd022a2c6c57492e306fa306a42dc019136d1e5616c819500e5183610c822300e603447c843bb912e2dca1bac60d10b50a162d184a50a3902867db87e11e921ca48a284a50936023405089b6822b04541ba8795050a0eec4034285850a04541ba865916ae1e544768729056a240e23e85b891db17841bac375166113fe4df842f00150dd627f837523322e7a1bac11506ea2ba427f860712062e644378b93159a23b45c549038f36240c73344ff90de0a141ba84ff173e4c9459881b5173221bc1ba8ae9171626f453a44ff836638c21bac86f166221c41ba8be1173e3b6c9b08d5286eb2d9c5c98acd155e21cc1ba8b02822b21c408a8aaf09fe2d123bcd199166104564398b03176a04544d08b308deb1a045984115822a2cc21b7c5cd0b92035c5e286f484af095c4c94115850a21cc5818bb5022a2ba4566836f10e246645cf8b81168a2e642c987790c162d9c4378b9324ee178425f8e930b9e30043984bb590e22d141428ab9970221bc482cb67172606cc6eb8b748df7414466844ff90de2e4c43984fe871f4604416428590e221cc1428b45071e1ad65578fb509ff4ef45b3438f850a013c308887307462cc2142c76b0d6a0a143cd838f15d2143459893350c1a0e5c72b8ee507be2ae4a19878b079613fc0f180df22c6002c32d86ca8a032f7c375438f96620a143cd89f310de2412142c86f17261834142885b0df60e3c5748aaf16062b3439a850118d624143cd8901176a52e45ab8069171524165cf832926021ad63b594b88a031ad42808b9e8d6b2cc46688acd065224146ac94b9171639fc47687c3173232d43cd8bb50d6a33ca6accb03047a352a482c90520a126de3dc87bf0af214e2423cf950da33c0441646c390da2cc444e8b22850b183444a8285258a31ac0a1442d936e06ca0f2c3c5085e10b40054143913e334209ec13d036a21b46a9413d83ca18343cd8901112a16a40a185cf027a43720a1c9010f3621c443781e50c1a22542d4886d0932128c6ac8a69027a050c46a91e90e1e1b0c04680890da11b0e8fd86c30a72438c42382cb0f7d3566865808d0afa47ea0f2c5a912021e6c306804d10de21c40f24d5386f639ea6a7cb991a022e026a5cb6722fe2c0a63dd33117211866776889f0c312f0638988831e0e1d5c5e04bfd98f605b45fe4d4987ea0d7c1a14d47872a398215fc839107e0afc173891885831a2434982c09a8b01fc59844f79b463c54295816d09ed34ee69d8d339c5e0fec6994d3b9a76313c06d83fd22d534ee6a28d3b0e620cfc4604d458ba234ee25494569a6738bc1138d33069134e625087309a6738bc1138679189e171c3984d318f922f222c2c68b0c76161436e4d2f973e2e2c05b8d9a98d723dc00d4521900214825e6c00917991a7e4808603112903b634f80ed0bb510ee025843b0b52183c635851d08ea032ca0d814c85d71cf417587389a570e1c86f46c986f2049a363c6c70d9127e6483831f0b52358a428c1db120e) (ReplayFast.packedGroup 6 0x192c7bb8aaf1316041c5b385db0d22177436a86951f561324400873b05c620f208cc47d16ae2a3c5028a4b17de04640f68157a03643aa08cc0f328364c22079c53706ba25f2078cae9151e281458192cf21d236ac1da82c8817f2d5c0728ae9151e28145ba85471ee60d042dc8aaf16ce1c5408392cf1e6e048202ec0431732001c598805d017d039e79b8b1a817f2d5c3e183f5118218dc05f8bd9240502fe5ab87c307ea230431b87c70f922e745c08a0514962c0c05f86df01ce53941bc885f214204642dd40e796ae2a3c5028aaf00562b341bb81411e6205ec2dd40bf8f860fd44608637017e2abc1ca8a0b068902fe58187c307ea230431b87c70f922e745c0837901ce2dd44598acd017e05140d481ab10f60d6c11e8b92817f2c0c5ab87c70f922e743b48b81151e281452580bf16ce21ec5c98eed01a6159c49089a30d5102fe1bc85bb0d2203bc05f8cb081cf2d5c5ce876917022a3c502861f0d161a3c78d85b90b76121c05f80b51846412a02ec0431732001c3e18b3107ea23045ce87691702329c33b805d0be224fc55780e70d0e21ec5c98087159a0e0407885ed096a21fc77640f181ca369482a40e7927e2abc3e183f5194e2dd45cc88c10c6e1f245028a4b08a6217c43d8b9301a6415202ecb750cee18dc5c08b671e3600341a086df0dba12d407281c50b0601749b69203010e0134892405d8c12351a003cb9d17321da4389804316622e045e4871703f611f4073817901e2160c2c9858b168a001c02e8ae907ea055c55781cb0dbe071c0d68f1b0cca03ca0d6c5f10359071e598804307ea055c5578a1b16ad06b61a18393009a145428e84d50f49055e1ca834280bb07ec5ce8a8f1496083402e899b0b7501765668329168a11f43b48b81151e292c5ab81570c3e01742f890450b9e38bc33b80b1063206b455781cb08a60dfc43d868f024e2e4c02388091c8506b6183804b096a449202ec61f00ba2e045478a4b16ce3c6c0068c170dbe2f8424881c710123d7a0abcb750cca490421986090d0e538c55740079732164c5a2817900ba11f45028a4b0c6e1b5431f864b16ea2d5c886924101e641143048ae91bee2d9c6c38207182e028c00340f182f2016c5ce8b990ed21c5c23e8bc9151e292c41f883905ce03c431b817f0c7e192c3718b7516ae1a1c92080f315d23dd410685f506122d9c4b486950ad503ce1fa914c81e31da441c883f05ce016c5e481fb151e292c37286dd0396071c2a48aaf00f625bc184910515d20fd41ca8a0b0695039e5cc8b9d0ed22f240fd871716622e045478a05149603c402f853b0a86121429e8f850e7e1b9441f8549034a0b9c4e1893900f625bc184910504020e041318ae912364a2c58180e706b103c65ce8b990ed21c5c23e8bc903f6010c4528b3117022a3c5028a4b04ba0834103820f159a0afc494892d17a6160c2c9858b1312249c5a2804703922d5c243899b14a216ec31c86d50db603cc5b384c701e22e4c3c684d50a2e012c557837f024d03c649e88090e7a304c451824702ae491c07881ac81e717642ed80f3099220247d542678bfe145428e84d502ed07262c98b45140a2a3c496898308fa1da42da849108e2099c05881c9155e0c1c30483191c5e1722183c39f0096297414b878d04621cf45c941c986fe0722133d10d16ea00345b385f10b9d07265028a4b024e072436c9033182e20248258b6684bb2e645ce8769179207ec38b804316622e0457483f504ba4a24581826708e247741a18aaf07263bb443d8d0516cd099e0fd83f525122c0c2da8769151e2814525826706da0e4c1ca8acd155e082c4f7892d01ce260c1ac849104c6348a133c1fb07ea4a2458185b50ed22a3c5028a4b069602c406c8267155e24b44c184910b260afc4f780e71bcd099e1fa81fb057a082c7178acd07262f941a5425d80862ba459883f517322e745e481fb04ba082c4a38acc84bb1da438b8b57090e33b438980b715d22f245478a05125a249c1fa8b5704ba07ec3b48b81151e28142dd834904ce2b3415f804700564f2c36d8aaf0d922c0a133c3f516ae09742dd863711822a3c52589ef04ce2abc7a18bc484cf151c31b81fb022e0e0406f86330aa24a2c58180e71a2909760fd8a8f149602c41a58393072a2b348fe8aae80872e745cc8b81151e28145cf80430ed21f1412e8b57056a0ce438c889b07ce0b142dd86a50a0909765cc8043173e1f145ce876917022a3c502825d168a164c1338ae910a644e48828d17057d099e5cf8b9900861f145988b9d0ed209745a28b811a460c1c5cc8b9f0f8a1da489c87171a2e11f4240921f155e504c0fd8a8f14960f7c650834906da0e4c1c180b1159a2c0c1338de7024e039c0e589ee860f2e7c5cc80430f8a2cc45ce876904ba2d146a78b811a460b9c2c98a4b16ce44e438b847d267a18dc6b388af0dca09942a4869513d909765cf8b9900862cc444c8b75173a0c1c12e87c50ed244e438b847d175a2abc132c1fb16ce3b6c1ef8ca106920db41c9838301622b345818d4b01de099212ecb9f0f8a1da42f891390e2e07ec23e85c90cc63f7c9458edb05622774a24887b03f24f7412e43079662010c5c08b9f17321f145748853173a1da438c820d159a0c1c3538b6690a70f6432788ae8d4f281454787690f8a16d42748719041e098444d8b1b1132)) (q (ReplayFast.packedGroup 6 0x25ec59883190a0e2cc45c98b811732045413086371496175411f8b450b26080211fc7a10096056c0468440840701fc1bd8665173e196c331811510e62cc44388d1909bd080636e8839107e1a54400856b244507261bd886f00fe04540e4860703e300b459841c980fe05245c58b93022a3f7c18d879d168a21c43ac90d10dea012414f8231252905260a48873039201fc5cf81490c6e07c40218edb17da51bc900842f02da49f46d186870c4a0a24689822f16ae2d9c93885bb0bb211f405884b508f60eda0f8c07f03924cd40a48661263a4c4c15886290a6a13fc1e641c9829208fc43e81f0829301fc0a481f1039208fc5cf41f180fe05dc1528114839307240a481f1040206cc1da8fde840301fc45283bc83e301fc452811500864c740c293e3210207ec11382d9148e23b20e4c07f03922ba4a77931d040107266a2832900fe09240f88b57039210cc99241f180fe35141248b81160622940a48b930e2618dc5028a4b0c3e25ec2da889b17de2c6c80d818517da51bc005819d083e49f434386251a261b7436f93bb0f7e2d9c938853f022e0a8c2858ce9182e3ce47988bb7040607c2124c07f263a1974483831d0fde218c4358e590dfa504c428858d0015052603f8149166107267ef8667075505260a4824910de0722124c249117d072603f81c9173e010c3be94ef04033f7c0c2895e83934c741138c00829308043be81c900fe2ba40a48aaf0c6e09fc100877d1fbe199c608822304c5080603f8149155e2ba422982010cca3f7c0218659022a1e5c1d080491255080603f8ae902922abc229848517ba19ac1248c4f07ee377c8968c7919f20802242c07f06f6010a229c6370cb601fc13fcce516ad072698e8907063a1fbc421414980fe09fc08a81490392010c9928bdd0cd6092462783f7225a291a0e4c07f263a197c5cf941307c2061424493e2829301fc13f81150392098c98e865b0cc2241c0f18c79063a1fbc60891a510d627640de85a90dee013c66980170291098e667826308a606147c4445380fe4c9457481fb06620f3c08c44339fbe199c63c87ef07c230442509081059a0c1e07183ca84ff01fc3c183070cca3f7c333865b10de09fa183c07f0f061dcc1bd8307077b010c98e83b584463002183c37b00fe0752152c79702ed098e0c2807f054a2ba418393e304462f747ef837b173a33e41318728860f0454566837d17390a961b6807f077a0ed4113822517ba4c7408a804303920a9418390e128950ed61da834a877b01fc1de8b9d286a04521dec19700fe220c1de822717ba01cc98e855d0ab2010c202c1c90e510ef61b68343076b43849f14307854a3d5487091c5080a4f8a152c36d0689098e6bc888300fe0df4566826316ae3f7c333865b04ff088c608804284c711f46da425da0f628ac1a442499af208fe5ee87f7210201fc32f93e30ee60fa416c8201948e4c920e4c77d02ed071e61983bc835b05b45fc4119a8de2fb4005841f0f7649f2078c58b0d161b7205fc043166218dc05f83f511821f0c00340bf973a2e645ab8ae901e204645478a051496001c05f89e5155d04665ab8713016e16f2078cae916ae2e045ce8b990ed22a3c50280c10b6e2abc003871b0f9208347bb8925008a02fc64c8b44817f04640038043114a2cc45ce80bf1731017608c8b57000e2e745cc8043114a2cc402e8ae9259e442c0608aaf18c202fe27480bf01e101765ab871300ba02dc2dc411996ae010c00387c30e262cc408c83f500ba480c46080b7016218dc2df411996ae001c5ce8b99151e28145258ae902322abc4f2837f0182442a08ccae916ae2e6400387c9173a1da43898b81151e281408b8119168a02dc2c991cd09e608340228ff90b710466598811715d22d5c0218b99000e1f1c3e487c3173a2e0427480bf10fe2d9c0e3811917022d9c80d8a8f140a295424a81ac838f28145cc87c9151e1f1c5ab901b00c214241c681170f862294525842306d608c40e385b914aa215c38a86890d2a1a440f88c13054a24ea0e3c6370a8e21f4a14939a835b1da45c08b671c56406c5478a0517de16e436f84871e361a546ab8c231725046631b913f0a8d03c65ab8ae90f8e2a3c50292cf01e217fc0d682c9041a046456641ad95d2414408cc39f009640f474440f195d22c0c967811716ae1f1c3e487c317022a3c5028a4b16ce051480d850912623a247988975016238ac60982e101a62e4c07885470c72355c499800b20a2075c13f40f18b72031c42b871507ba08fc15281f081d3114c0748c22817f2d1402e8043000e1f0c5ce88a516622e0407280bf01e20464460926b07f230f45e584a3208a2d9c1a08b750a5e18ca08cc0e50cca2dd41a0810790fe2d9a078cb311732001c0218f4100ba2ba43e18b9d0ed22e0496780f116ea0d045b385f11abe07ec1068acd020e38bc45a831905be0ac4073410791823aec2e640f18cca329c1c883cf0946245205fc0e515d22d145cc87c70f921f0c3b48a8f140a292c5ab80bf0c3e03c438d81fb041a081c56685b90c6e27943258f770bd22abc284893112c20e7c2de80bb065a2f44499810716060d646d590a10492491c20789190a423aaa083c04b01ca041ca0d8b67049a17742618bb5053903c65cc87690f9202fc5ab80e515d22d143e387c3151e28145258715090e03c408c85b713ca) (ReplayFast.packedGroup 6 0x218420082ef0a960c841dfcc3d1aa10b8604b809914c60fd41d58a8a85a3015402b807500ee01e402982d113e21d4c1308097013221bc43e874110f62a1c52d8a6f06ee0efc5338787150620fc06e8faf0f861f1438a81fb151610141a488c10c6e02c417085bf14d510161fa8a62877f0ddc02a805700ea01dc03c805313e20984049809901ba3ebc27981fb08fa123453582e106921744870930b0f6e1ee42a782cf00e50b8604a80b101b2273452742d18ea61dfc3be8781150e299c43e8a5b06ee2a0c04b809301323ebc27981fb08fa3904398428197821da45cc426583f644e20f8d385134105be1ca89fe80bb107c87940278a6a443c005400f914a3b6c73d800f004e0174170919103e2099498e405d914a3b6c00780271cf605bc1408115173a06145c584dd17321da41df8e850836107458192010a6a4eac2958c0d172601743fd82d0877f0ae43e190e117be4eac3e98ee725610a0608a8b9d114a39ec0c28b8b1db6003c01384dd17321da40b7828123120f84870852f0ab6300c9d583bf0782038c0058a35193a215425a87fb12990a064528e7b030a3b6c007802709ba05bc1408405287e4304225c2b7083a0f12202c537022a2e740389483280e4bac3fd841d11c22c0c900862d104a01745c982d1944e2b32137c18504dd0ad615883ca8503038c137c3cb05a2300a013ce7b0cc2009a132c3e1148d05be3588a02823314dc2f493412639003e0078b57114a3efc73d8edb022a2e0402182b504ca04642dc847d0b7602c408a8043173a39ec1378b8b17820b848c8816f03e22e4c34282810ff62e9c39c841f02da49f40df82f9896a28d41db42e18a5e4624039860d035a3acc523426f829251bc5f681f1240214bc20f94628233229473d811500863b6c5ce83e304de2f0408c8b8a84df229473d8fbf001e2d5c5c0811500860ad413285b908fa101400788a5056a2d5c08a8b9d170216ec05885b91db639ec03792eb16060f8c0b386eb00da3efc0218265105e292c5478b8b016e09bc5748cf7289206b417c8ba70b3e112c1a2426f80421c6445490e884cb04545ce8a0514962a3c3e1818509ba2e2c0bc8bc10e3216e419c848f058a0f6c1038156801f229473d8edb022a095c007804309ba199c013c16707c62ff2007cedb114a39ec4de865b2756002c20e82b705c21b4c1328acd04de2d1408a8b9d04ae06145c5876f0f8616d45028a4b151e1c6438b8d1703f611f4a538ae9001e2abc0138b9923f213740b39286801f196c00740278ede22641bf8ed7004e19545e982bf115e1624275832f1766048c0d0812684cb09bc5a28115173a229473d8edb04ae06145c5876f0f864414574936107be2abc38c81fb06921c5c13280db08fa1374855804284df3b6c4528e7b04ae1f0c08a8b9d04de2b346ac8b8b1e0e4414574871708fa4d7c80684dd0085095e30682570a5e14d48c481ad0015095e8c8825684df229473d826f17161e64679426f914a39ec76d8115173a09bc021879f17820c7c94c81d523124bac27f841f083a2e9c005859f0a6a21944348c0d0f86113c9a18e7d0e3113fe94c944084df229473d8edb0cb626f49d59201083a09bca3143bd863201ca137c60118d107260b38bfc822b04540e4826f13ee2cc2137c1c90ed609bc08a8797168a072427f941710e617e435a426f877a02dc5c58b57168a0454438886f16ce2e4c3ac85050f3a2e641378c471062337a282cb8b168a21bc5c98759077a21c45b388731606072408a8505051e2f546978b988a0b2d1425f8d05155d1256394872b0952086411187f900e50ef60e4876b03920ef424a8b990c062d1408a887310e221bc8688b0316ce2e4c44a84bf0ebe1e5c62387fb0f6e1ee46828fb3155e172475c82cf059614121dec1c90c06045448083bc89ff434444a449590de2d1424a87130e0a21c45b38495172612fc3e181c9022a13fc4398b030e2e11f49728d051d72438455782d70a0b521459844ff8ed6072224ac5e1171507c68c88992839321bc27f81f117322e0408a8b9310e22d9c0e48b8b0f2e17842d68729168a11f46f141c989fe1de45cf8e3103e22e645cf87c517261d5427f84950392382c2e444ff90e221bc08a8b81120a2d1433d8d5283e3045424a81f0899325b4709449590de125430588730991137e316852f010d125624a86130bfa2abc5b38b8110de21cc0d98b0302222dd2264cb93155e2c0c2da86070be637345a2449590e22ae45a24489991e1fbc9ea448586520df407f837315ee2bb444993a888a70c7c4838cc28883208435d881f00161cac39888ef03b6154c03f884d10960424386870f0b822912219c79323350ef63ce90c311290ed64368a8e87571f1441f437b8d261b8a18ec87f14b50c6e3fe883c854b0df41b9837f14a6296c527831f084e330a144c87d14fd09fe47f8f3c84c70c5c48381e313fe11ac8709206849301c403686828407124c7a984c8840312d42ee415797de055c2dc405d80fe05245c581c90c6e017403f8b9304c22e6498e865f0cb62e7c03f814917161f145ab82bd03922e743ab8637140a292c30f897b22723b6c2dc82b1210a16ec457847d0bd6266c1e78181079633140f680e280bb010c332805c839301fc0a48b8b03922e6408a837b040621bc5c987550c1619945cf87c50cb63f7c15e88730c3e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c1428a82824f03745298093012a114c527812701823134535413181ba294c03c807700ea015c0298055070a04c4531802b14ce0a244f881cf14d6437c9b083f514be226c54542898126037452983850262298c0158a6701320a24279847d20910a2606e8a530262298c0158a670ec60a22098c13107d1095653782219e7e0806344869312f5073e0498099091a1dbc2794131949e03745298085012602540988a7b21de02c40934131949e03745298385010a024c03c807700ea015c04a805300aa21f44d7812701620d143ab82e115060884531408594c6021453b80dd14a6025404c820115060a94545813111d62a3c1428a5b06e60de452b8a4f07ea09543fe8a7f039e230431b86e4850b0d9414243ab844a14ea152c2011506021453b83ab14ae0dcc52d8365054a0a144bd43ab81ba294c1008a83010a29dc1ba8a7b044a0db41a191c506ea29ec44180dd14a60a945398cf90a210dd63b483aa8263021453b813107ea0ed2098c0dd14a60dd418c82011506025c04c88bb117a1f0c2ae8073032e20fc3ba87690eba0d945338a7b14fe296c098837314ad0dd61b6837514b60dcc1bc8a57149e0fd423681dd180d0fa61bd8a76850b0a1483a43b594ae0dcc52d837b9e7e21e47fd8a8e8403080452b837314b60dd60428a7710f22a3c7fd808526e108060428a7701ba294c10088c512f60dd41528a8a86eb23c41fa859b11a50a9631e8ff684030374529836d010a0804527837914b60a945458a77012a02641ba86370c7a19245398a6b0dc61a1c26f4375810a1f52152c31f24060fd447e8cb708da10949024201951e0c7406e8a530056299c03c807700ea015c02980551ca64d844f8837514d505be44e8a72810b0db406e8a530402296c1b9837914ae293c53181e3010a0c7c449816f238a0fd454584010b4e241c42e842b0d76002c386855d1a3d021606e8a5300562a0c0428a8f14ce1dd443a88771f2d021606e8a530056299c541877500f201dc03a805700a6015412a87fd14fe27cc0428a8b07860eac4f8425581ba294c0158a670eea41d2100c36d0402293c1bf8a5714c609541108a8306ca41d4541422181ba294c43c8a8f04423fd212ac0dd14a61fec1528a83063e2e84533804904aa1d4c3b18cdb14fd095606e8a53054a2a0c3fd8ba114ce024c03c807700ea015c029809900aa4244278847d096a09547cb904913e2123453585ef1972021a110c907063e14ec1fa82211a3638b40f08c7d18810a9643c8285151d080606e8a5314c6078c1008a8306ca41d43fd8285151e23cc213923d1a210a163fe828884030db41008a5714c60374529890711260a9420d831d151d080606e8a5310fe09b4100837b14f63e0c06e8a530ea61e0c7cb420181ba294c1368201016229ac03c807700ea015c0298055076a16f423e85bb0c6e0a143cf878d150626bc83a87fd10f22a3a142c05500ae01d403b807900a60374529860f00960a144f88097013210ec28e8a830b4620fc1d587c328ae2a2a142c799050a08948da8732876b0374529875308762a0c1b2c75d0511080606e8a5310fe29bc03c807700ea015c029805521de27c41bd820106c90dee5358a6706eb1dbc24690908403088410b860f009637e40a6807301ca506c2d1849704021452136c0d91aaa08848f440dd84da29bc2838095013203741bd8a7685a31bb48b240dd86ea2a1c06e8a630702293c0f1837714b60df452b836d05a22a0c48383b507be326a1dac507063b227c52f42d18a0e01d403b805500f2014c02b82d1210e26ba136c375150e03741bb831c81bb141c13680dd1fe909b6283807500ee015403c805300ae0b441da89ae81bb037452b840500ea01dc02a807900a6015c16889af012e024c1ba8a870eca09b411e8a5b1f5e07ec04a834306920e1c05883e88a770fd494440dd80ea01dc02a807900a6015c16889af06ea2a1c3b2826106523ebc06e81fb0fd601d403b805500f2014c02b82d1135e0dd4543876518123e9c8484507951e0dd4543853b151e01d403b805500f2014c02b82d1135e0dd45438765012e024c136823d0a0d14ee1bb850790f2296a282ca731bbe298a1dad08715050dd61ba8a8300ea01dc02a807900a6015c16889af0ec2025c04c883d0ffa0ed227fc0c1198d0dd6531807500ee015403c805300ae0b444d7837514ae13fc533876710e23e5a27fc07500ee015403c805300ae0b444d794a510e221cc527936314de433c52d437594c60dd4533807500ee015403c805300ae0b444d7876709fd0dd604a80990f360dd4438886d14ee29bc1bd8a8e89ff21c486944eb89321722168c2d1151621d4200c897151d0fa60938a4e8757025c04c83aa824b03bc0924321878a0adc742944101c605b4226800b0ab6355a168c2d1064229ec7db87e1100e07ec394847d14c623e447e8a8715061ddc1f48a5706fa3eba1f4c3f51ffa18dc69985b914d502867db840107d21f843948f490142153496f8e2f28ad100648593c486430c844378a8686430c84541876d0e26098404b809914c61004275883f01ba1f0c20288ba89d70e041bb837d149e296c52b88dd07ea301a200c40106ee21f452d440194c623fc53b832115061db43898261012e026441f80dd0f86101446086371fed0c861688261064223f4531432190221f6c3dc87b710c6) (ReplayFast.packedGroup 6 0x8ce01583f515960f7c63b42218c1203648ee91c50403128c2e741db87ea34cc7fe40378eea3402019c033147621ec01b41cf8d6e526a019c033288506ce1c98c390f2608941f98c10806728840198a150366290c3a9875d0ec61d943ab8a3f144a284451b8225072630e48e287ed0e5900ce0d98a4300660dcc50c90611fc900ce8308a2d10fe00ca0d9d0611f95063e7ec82231c5d04e60d9860311ee10b2098c9010366196c46a86030b524324365818f074a42da093c0d1076d049658c88991619037609980999d3e22845b9409791321ce45b64093886a0f141e3815f00ee2f145f987b6810b30b456e40798ea61ca45d1407785720ac40b4815f0a5a01ca03ac7db11fa22ec0da83e5162e4b8461e88fd0fb6204c55b40578f3e466a02ac78f0fa1014e3288f2a803f009c00f8233008d009e0138a8b00a6225c4bd4027804e2a1c2828053804e2a1c436889d151d009e0498a7700aa015c03a807700f2014c01389f1010a1d5c1428a7e8127015402b807500ee01e4029802713e202143b48a830ede299c06e8a5301262a2c5318907039e1002049c05500ae01d403b807900a6009c4f880850ede299c3b48a830b521d4c47d85fb00aa015c03a807700f2014c01389f1010a1da45418757102229fa042c085026208c40938a5b0126297c2088200812702140988231024e296c72a805500ae01d403b807900a6009c4f881310462024c4d792490ff6049c78a8c9d04bd02561f28d508127024c541881101ba294c3c481310462049c52d808510ea21ec5478a6f082208845318a5f14ee0c7c483824f2312521409c409380aa015c03a807700f2014c01389f1012e026441f87c30f8a2a2c0498a7f14c621ec4f9825514ed024e02a805700ea01dc03c8053004e27c40ed87fb0262049c39a8094804f04c4093807900ee01d402b805300aa009c5418125012626bc3ae90750ff6025611a87b88127009c541809314ce1dd406e8a53024a1e0c6f890908127037452981250786295c0428093012a37645358375024e296c06e8a53026208c4042887b14de088453b835901ca0bc2092c027150604c4118812714b6021406e8a53054a29fc155877514ce0d64072887b14de08840928a77149e0bc64f08a6285571f0c0138a83012e026441f42a58f86009c541809701320a92013ca63063a29ac01380dd14a61e4c0988127063e241c63f82ab06f62a3c1da919b05e2206412f81f308810ed6013837b151e0c745358489149e21dc0928a6e86f7009c18e8a6b01ba294c3c98907063e31fc7fa82ab8fd630f4155431d804e03745298793026208c40938a5b010a024c04a8a63063e241c63f831d0822297c729918914ae52141baccf1149d0c760138a6312f6288c1bd402794c629dc18e88f1151e04c4118812714b6021404a80991e7e1a1c3468a730dca18dc2088a5f0c5e0dd40b6862d191e009a18ec7d906390dd60b3862e864317c435f431d81ba294c3c98131024e466c178874b0e56086412f431b9c7e233a170cd330ba212a483d8348850b088443d8a6e83b71da483a41cf8f3e16a470d86bb174227e418f881f0016076c08490e10e1905be18f81ce826304c40b7820192f6228452f416f82620c7209cc125149d04c606e8a530262298c20e841f0842002c547816f14ce0804541813914fe1e3422342018262298c2108a8f112e2a2c8598ccf14ee29cc3468f3e82df298c2108a8f083a107c005812711060374529816f1102227453982e11506333c1428a8b040229da170c09701321dd4703883e850b1e2440e8907111d05be53180dd14a6024c03c807700ea015c029809900aa21ec4d7876302722a0c18f84f1096a2e9c378816f0d66168494f8581050a13743d99189218a1b5a0b7ca7726e2080444e868702de2a2a0e7c39f14b104c60e7831b026104e604b8099076904c609c8a6f10ee2a3c5318897151604c48df9371113a1a1c0b7d43914e504e60b7812714b6220c06e8a530baa2204462897b14c60b840988125149e012c09c860f197e295c0728daa863721d4547889d14c629cca31852f050a0bec6ab800b035a225c1f28a8a82df298c1ba8a7714ce080454583e5078e0fa447e88eb15062a3c18d8a7f064205ba18dc09701321d8c18d43e987ca026c48688ba84033cfc10083e886eb299c0938a5b010a03745298097012601e403b807500ae014c04c805514c604c45458405149e224c54183750eea20fc83a8a7b09e613c43e1847d0e520d543c18737135d101609283e994de21dc20043b58ffa1d7441e43658f3237b2144c16300e5073e03c807700ea015c0298055039e2a3c4bd887710ea29bc4d7828905c20d941bdc89915150d96474836685c329dc344937085131f0c04b8099051229ec3ec8a83054b1d7441f42898f86025c04c8757107e2a0c44c87db151504960938a5b010a024c04a8124850b01bc03c807700ea015c029805520ca1f9c3ee89f115160dd454141cf910601e403b807500ae0254029809900aa298c0e78a770dc63fdc34382010d1a233431b8a6f14e621ec0bb862f02ce18b44d78285280e272a142c62d0c5e059c0b680dd14a60a1453d93e31426088c6bd4285812e02643ab883d004e2a0a0e7ca631fea04c647f83e506ce243445e412794c621e4547837b14ee049c20d831c824f3fd40988a57010a)) (q (ReplayFast.packedGroup 6 0xd0c095835f0a320c9c2018d2481bb0e540318081020208cc06e83df01c104060f185ff04aa4592070c6210466078c2ff893f00560e5412481ce81bb020411980dc81ab075c082814a8103018c43b80d5010239ea06ac06311060dec1ca80d501c2471403185ff010204940fa8137025e05c400582ab127e071c080831708c60c04a4191d100e5071e0fa91c5072a0d1491692b9126905c649f86bd038e48b209bc0630bfe020406a80e1238a04940fa893f072a006485184b10a2605c409b41f5820a1b042f641718b3e15cc8dc41378b5e002ca49831710b211b2092c07f00c64cd40d6812481c30354040888300fe00ac1ca807101c224245f383df266904be0658f450295038603880630bfe0e5444181710b4a03841ef81ad0556049468985130ab235ea06ac0811106018c1ca81dd03ae035409784cd03ea04dc06582010b4a099c2ad949284034714039821b068507d61ca931103ae018c441817103ea0774015839509a2002c18b83450bca2694520845d0cae404c317412f82e207d40eb85ff072a04bc18b82010b4a146c28981370ab621ac22e83448403077449f8395238a1a1403983450bfe04dc28c94ef08064d920fac1d7024a0bc4097cd130016167c097412587be1334268800b083a39941e282b301c503560eb806300fe020449f8395110624240808a89025e134409280d5001504be2ff887b0bda05dc097851a824b0204070410180c6344c03f8081110624241ca80e101ab0f7c754408180c617fc015839511060fd4080807f199e03540ee8cbb026e04a443d8177010217b41a184b5167e0e9422a943321f60f1430c40818bfe179404040d5872a32ec1f983f5072a0d0c01580d5074a50cc6678d4917ba22c410d8bcf019504061fa8063127e0dd410083f500c617fc0158395110632ec1a181370252040426886411e2e15c428a8725044104061008395197604a41fa834303ae07740158063127e04942ff86cd0bda040425a84d5099a1154065821f03ea43ec8cb8618840308041ca802b1a9222c41f942018056018c49f812507ea0e5444188c119760d0c06a867d0aaa15642a7820110f64e6a100c5ff09a2144c28a812b0c820804110c87b0f49080610f8ef9019504961fa83950509018e015839500c601fc110812507ea08cc142412580c6088403f802b072a080409280bf013105ce11c8245158902fe478807f072a0f7c6248421017e3a440eb8173002a032c1a2412580fe0da4152831d024a0f7c21083c505de118c0e286df216a2da2177c2ef13550c7603f8c9709ce01fc1b4831d0b7602c430b8cb2863b2d243448b4a854b0ec404cc0990249080603f839503c623cc06e80bf87be23d2031c20100c623241f891dc80c7080418e82a5027e00ac1ca8117017e100403183df254d018e7248033004e13a4194928f11b6312c44b90af254e49ec56580630c8e192c0f5841301ea104406285bd182e109c60989c312fe265449486e30926082c6988596884f06b42b08e2b0016071415544118066009c4a089451826255c7e6440582f62cca200c31d040202fc08b83f5199e38d41f9863711622f7415e8401113e42bc4eb8b0b16121a4c2dd86df02f6295458a4401a1520ac410d8bcf060d0fce1fa8f43229902fe44183f3199e0fd41ca80bf141632ea05fc637017e40fa1f9c00f173d0dd647e8f430201080618e820107e247741ba4201863a08041bac3951cf60fd465d80b101aa0dd48a683c38c6e16ec73743759702151c50540e79e3a039a1a5c8a11635080630480d9040248b218ec2331cf6183c0f1831d05ae471488b933503c60c74307837500564f8416b91c5222e0f0c005859d0e1218dc1ca94591d2a0d2c0a59433249a0f2a1e1d1c5035a4cd21bac60f03c60c7416b91c5222e0e540f1860f05ae47141559334863b1ab4358800b063a27cc5cf889f16320bc61ef844a855710741e282ef08c50a9615282ab16010a961fa8395054a2bd465d91dd01622bc47928af70467183c119428591d6040445d81dd088a0a12152c02b07ea0dd209fc02b027e0ddc17882a515ea01fc581889716020dd61ca8cbb068603541d29433229a2f145e78bdd0436032a152c13f06ee0a9457b91dd15e20e5431c85bb06ea2c041dac0b119750e96627942686f721ec0bb43759b3e425a18ec897001d0aae44c8af500fe0aaa178c13f06ee0fd4580802b07be226ca0242d78b46197438442d18c1e078c1ca8343068a089c10f80cb245a125c26685a308f6153c38442a5827e0ddc307823316020a94155c89716050a9609f83770c1e08cc580807f11322bd2142c46d05ae2f9a124c24917cd073e0f183950e16073c62886b30b46002c8e294d084c7089c1a142558b52492c131824f8d661adc005423383c600ac1ca88ff05a2352209fc02b04420e54119813f050a2b2c65d83431e8602c410d8073049e2f748a6424f8056095412785570aba2b0447f8c50850b00ac62f86b8827f08cc1ca8345019602c4015813f046608841ca834328660a1c5e78255957e2aec12790970b762b0456586371881093e55d8f25157d04fe015823304422aec1ca888306860d1410f822701620354065922d049e501409f825502ee1c8c55f90970b762b2c31b8c9284ab126c8328728827f126c3c084cf19b2144c09f8516849f0ec43f1852d1e91) (ReplayFast.packedGroup 6 0x71c39c401d90da007473d886d003a045444e803323322c8a019c01d10da045444e8f1d007e2b6c4378b6d00662c8c47c809b1cbe0c9c08787c316d639fc55f433b93622db2193cf4f0f2e2f3218ec6771c5e30f43fb88ba80670c744f98032863b00743614139827203720abceb90cfe01ca019c86d003a39ea013c033004e055a074c02701d10c5e0138f30857f009c15f4311804e341a187c0270066215a183c033004e1482178c033004e32f216cc027006629c216bc033004e32b216ac02707510b46019802713c90b2e0138508859300cc0138594858300cc42f4209804e00cc10442b38066009c2414121804e0482155c02700661d1a07cc033004e03e2152c033004e43aa14dc033004e1302147c02705910a160138033132109ee0138033081109e60138cc4818f009c01980c684df00cc013827a84cf009c92c4211804e084212ac027175509260138c22847f009c48c4239804e3daa119c0270fad08a601980271a790886013899c843b009c1ed42018066009c61340218066009c01041f58066009c52841f1804e00cc4f441cf8066203a0e3c027141106fe01390a4836b009c7bb41ad8066009c7d441718066270a0b2c0332065050e019891c827b00cc48b413980662f4209bc033004e2eca098c033004e24e2097c0270066304a095c033004e2482092c033004e24ba03dc033004e01ea08fc027123d0406013893080c3009c03040f3804e24b2070c02717a503760138928815f00cc0138e9680bb009c5ed402d804e2eda00ec02d00ba21bc438812b2756007430192e711aa04e443680af053603742f48671010614bc039821b108d0376436855b00e60b7416d8343072e5032057c0af005a0174437887102564eac00e92e711aa04e44368115113e33444de800b056e498406e855b00e60b74137944119fe0c0466b40dd90de21c409593ab003a26f400582b700ba235409c886d0bd219c46d991810c1a1ee429786cf0f2a1b4405540af805a0174437887102564eac00e92e711aa21b408a80af11be12a424a93e3062228bc3ca87b9105a46040a1405d90e221bc00e860325ce04ac02e80af11be3f442548a79092a0c44080405d90e221bc00e860300ba0a3c3ce869f02620e6c51e405d90e221bc00e860325ce01742c780e101ba48c202ec87110de0074973812b2756432c301804d14d228f47d9829b202200d65d38efc805b21c4437801d006a181c079886d022a0174436802d258a045202ec14310e221bc00e8171027900b6438886f003a00d430380f30cb221b46ef805d005a41446689189023e17340df8bfd200e1e6c340411f90e221bc00e80350c0e03cc02e8ddf0cb221b4016905119a246240d69441083a002c29a81151fbe4d046e787c3112e2e445c48e7f159500b602e8ddf10e221bc00e80350c0e03cc09b886d022a21cc0168ddb0676047c7ef8319047e0e9c44f8cd1231251042058278823f21b46ef886f10e2007401a8659005a06fc99a405d90e221bc00e80350c0e03cc043805c81e7198c633405d90da377c01a933510e221bc00e8607072e30646ef865907be395c0df878b28663f7c2e383cb05b6086c07980e2809f2c941608b20806b00d4438886f003a06149f1804f1fbe17a489f8cb50a5e01cc02e80db043e049c068822f1f210176438886f003a00d40c2804f1fbe44fc65a852f0bd24f8c08f807310da08a437d945502ce302c6d1404f806a06149f1886d0446089c166821d05b22f3c18386fa806b21c4437801d10da21cc0da8035102a139409280710fbe16ac02e8cb526821efc9ba8cd11e9208d416782cb025e013c82889d50692464c51a8082825f1e744358889053101760da8035174e059443681150f6a04bc02e92c4825f21b40a18114824b06d401a8ba710e221bc00e886d022a3f7c808852f0f6a04bc0399261028500d60da887110de00740e381cf1fbe07c465a862d0f6e00d4092898483e306d40e7925310e221bc00e886d022a071c66881651f664034828802d2589073e3ef8a330f7234a41658867110a21920e3c87110de007418786f11492494c0b3863317fa065409741b582ca21b49958871067604540da92c5255206fe438886f003a21b40df80710a5e3a3c8e18671196a3bac2bd855b181a17445dd80aa837f21b4438886f28c6107420f800b237214d49e141b590da0454349887110de0074331889f19a24b14a31840b119e225c63d416590e221bc00e81b50cca132444392411f6619c431987e908b104de4368115028621cc09b8b0110da04540b28171113a2bd20b8c3ef08be07220b2c873026e2c045e28e5f15d904f66558072826f21b444b8114805b1fd401683a1063e205c30385f6825f17442e686071f65049600c914e823f047c1118219045e18ac03987a9076d0406517887110de26dc3dc812b174e07c4840816481bb21cc43780dd174d038614794a502790376308804f0746240443881b510da022c0ec80e101ba2234080870f0e162114095812514f21ca451782d48257196c00e4125964e21c45908b1d0ff633ac59441018d6239ea06ec1d9120218440a780dd112903860ec89010c220e74a16814f01bb212c0df870e810346442a7885a800f001c5c5406380c621ec1ca80630102040411981e30bfe24fc015888301ba1aac0bb82d7238a0b44092941f068a))) (q (q (ReplayFast.packedGroup 6 0xc560318b2285df266418a42c380fe2fec15dc89b16e5042621088f31ca60f7c89082b705de34440848a0684eb2e4c03f8b6c83572dac03f8b8a832706ac2ed415d8b7a060c0624113883204944bc404d82ba1e04641804d20ca1f8443a811282bb1e0464187d9094e0d743d7815c822715bc3d48113067905760268781094e1cbc26782c304ea1d42089c6671cf501363c08c830fb21e0464187e10f0237b4304804d0586181c90d815d094e2ef43978c830892087c43a84d90fc6242406d85d121c2064c0c68345076e0d84222887d05de0ebc15d811286c30d8490e91db08d20eba161d21b094e1e0464182c306ba15b4a5144498f0237b4304804d094e2ef43978ce11eb228bc00c84458f0237b4303921b094e320c6ac84450ea2134c5264445904a528c3a48516888317242e684a30f5201ca215cdb101c1104643a8afa880317342e480d709523d72183c735060e04dc41c8563012d0ff64528e7b11de204c1fe42e783c60e1c1ef841b08ce241c191405f80be16147c287c70b2218ec41f86dd05ce1a3c18483b980f625ba1c8c39f1ce907660ec8103029d0e3e00b8f4484ff249c079414b838a052a13dc169078d0936126916c84ef07cc12d41398176030c09c4257885608b20fbcf3d020a07dc45887e1178a1f9c06d90310ba212b400c8087050d07de082818907ea463465380e683930e5477f418987ea463413f8f3d233231340e481f724d638bc15891bf0312113c2288cba83ef3cf43f08bc50fce3c3c06d8087089e448ca199196820b46348cc827707ca072471b825704fe42bc626919904fe46340828f3d03ee095c13b83e503920e4431b8e2f1c8a0ac4458889d166e2db455089eb071e164c3fe8ca5107a09ec1828b6b05be110411187aa8723313413f825704ee0f940e4918d233249ac3e1889d1921072633281c9229909de12b8f1d04ae4664082827f189a199413b88c10f8601ac5be8b95168250245c742779e7a22d40188c3d189a09da1c7c3e524d6329c31b8b69166e2a842c9910885070fdc22d845720c5095e0fb8049231a09fc8cc8c4d15d22abc12b8b7502ea0a0c3e187e1000d0a0e8cc918d173a2e4c5a28c4d173209fc5c08593140a041493586371c5e19dc6b380f10dca0af4158868f03960a0c3d58acd08823e2c5c58007091609ec190c0e104510a0e15e8b9d17262e6450283a103f6088c3d38b8b000e3f5c3e3824884af46648c68f3d04fe31340bb8441000e1f0c653825707ee116c22b9063264907de082918d04fe466462680d5050607dc5c08b4517262d9c6f08dd708fa2dd4886866501ae2f1412b85cb07210a0e5b085e316f507de62680d503ee2b545708fc7296a2b620fbcc4d01aa045c8cc828303ee0c8459d889d088205dc59b4321a33231341908b87113a11040bb8b7086431ff462694b500d622745ae83e520862d620fbd18d04fe46646268b79171e2cf493c8b831ace1f8431b926b03ed0a0e082827f050627d45bc8b3d24f22d7c2c98d67193e05fc3508321100a05c40d085da8643176c6d88f8508210a0e082827f0ffa0a0c9698b3513be176c44f8c2918e65384467805d05330ba40d382d685071ff4389827f16b61ff48c6919904fe31349ad8b63113a2d6433280370f860e4413bc52f0ce107de79e9199189a1f842208ffd0f560f3c1fc844908ae30f42548f7903f63d2410c82770a5a174405880cd211e0dac6a6833682eb46340734105a33231343a984410619035679e918d04fe17d41cd8175020a38bc33b8665116a07dc06a9325271618dc8288b07161e0ee46b341f785624d044d989b70a6621ec1c741759e7a17d41cd918d04fe46640fb926b07ca38bc33b8665055e0ac40ba80cd1e8a0f1422a844f029505d62fa8499099a05d47cd8f6d06420a0c28a41f78bea112c8c6844519a9041679e839b231a09fc8cc88c10b9a49ac1e780b101aa21fc8288ce681ab0e7c79e919901aa23042e485cd08b630f424e84a90a9a03343df8f4903ee0a6443d87a281ab0e7c222918d04fe3cf48cc86791c5e19dc15788b5063203542e380cd02ea041400586cd1b660bec71e8dc3025217b2082c1051a7e07042f6887b080105d626b8e6c81ab0c641cf8f9b01aa05d44e884a108ee21fc3df8f4910f61e8c11a829888970ec4222827f08960e7c0258447178a114c8a6909b1879114e33b82af1eda114c7cd814d09323d12229c0cd099a4492225d18d04fe4142223c0d708591116332858f25f245342978c3c8883463413f91990fc23edc39484a9094230f41c889b71ffa0b3471742af8cee38bc33282af10b510ee1be90fc885b0e7c27c4427853a0b4c14f43fd9cf60ff464e8d108823068418b440188f21002204ca2f1a11100626b939a87fb229473d8e9f11320fc62108b2287d33a7c1e383cf115d0f6e0468089036d0ea647588bd180e06341d48421078d0ea658b807f11422dc21c4c8eb07110e9e0cb83fd06890e960988963048d0e8e61e8c3e874330f4936439d83823472190d1030d99063e3cc904d0642313c0c7439b91624f5c5e242df91820b7c7174397987a3ff2155cc0505550dee0438393095241221bacc31117619dc61e434381ae066a0b0c16d078e42fc2978da302c201ca193c231005a45b4051410f81c618ca04dcf1f1592463c57f403f91d610841f440339d0e) (ReplayFast.packedGroup 6 0x21fc084815707060e245ba808116de006c5ac8f1b089207263fe81fd0bb6102c0728e5c821304241c48b7503920fcc43d801b16d22d643a68e6883930e245ba86370392062455341c981022dbc1c48af502121cd443d8b4900362da45ac8f1b0b7607ac5f18d67080a1b7a084caf507122dd40408b6f16da04243fe81c91ad22afa0e4c38916ea07245b58e531e3907260e480b107260e245ba81091e3a062465081fb0e321f0c1e18c9283930e4c65d415790fa0422086c3df114a006c1ca9361068a2d241b48bd882132db400e8b7102121d745b74109803a2dc45b687570eca055c5b5408187ea354200ac08103ce020400a83f10131020673d801d0036005407382b912da043457a810901022daa086c41b085e243c5d38c70821300740848b6d01ce25b45ba80150816006c44081ed16de07f44878a1f0d0e107c0fb818901aa12d42f8810d0bd902060e480150fc20aec15788c115b64c0c6774015802a39ec00e8b7101022dac0848b6d0eae00545b9801913d621dc43c8b5915ea087478a87fb0d3a204c39d873929c206745b784c514c20c9a10ec099002b079c084801503da2dba00acb75105e3c7478a8e851b46431c1f7801481030bf4040821d16190aee3f082e6843b2c8c8c682ba81030bf400c801d16e20ae47428da3079e062c8328301010212a410e873115b607ec874898085fb042400c8b751e6e2c3478a8e851b46062c00a90650602431c254902510920bf41dd42e7855e087ca2b84a91ef107b66268b2283cf4634591410990ea39ec084801d00362da45ba82e70816079c43e8af50e6a07b44f5889f0d2607ac5868bf7119e0ae44b68aa10ff617642ed8c0506aa1ee425a80f5053608c43f0839b0fb61d4413086090f59079e0f381c9803a2dc41bc837706e62c8c5508abf15b60fd410b81c885cf2dd444b8b73003a006c5538f15057225b44089127121d006e00d8b2284ef3df43984193834e064a136c5b90e36083c110421d9eaa12a4398833f0ba106c6037860501ae174c1b784ac825713ac22040dd8256202a066c36f0199006e06e8b75003623fc700401b81ba039c00d8e7a81bb03743f2827681bb037456d801d16e20b9c5ba81b106e626020d8c2e716ea09dc18a8b6b003a2dc406e8adb04da2dbc10e8b6d11e61fec43c8af501a6289c0d88abf003a2dc49df875d0ff627ac3e290831076382429e882910560c1411f800b04ae3b5c5504315803a2dc41368b6f043a2db43ae82e716ea09dc3fd89eb14462dcc44d887710f22d6457a94e1105220ac005819d012e1cec26282450226099a10ec21d05cf0b9c7004301a88a26da173c8ff05ce0d9c55342e7912e2dcc17387c3112e2dcc47f826d16de00745b882770ff612f438685831072288c06741c1860207042bf800a85b3241c2ef83a2852b01dc3db4289920e238c3798d1084ef06c44528e7b04ee0a5203bc2b7056201dc00585290a660a2214ac8f31a22226c64e8b0c83c323fc61e89b508ca07841de427784ee39ec13b82d905290b9e0f08bc485b30f9407342c3883a13d214ac8ff0d5d09de2108b0d13e60aea06ec0dd16de09b61fe81b0843b21d45ba41e790fa2bd20d9c01d16e21dec3b28771166e2db40268b6a81bb06c445280dd1cf5042643d8b5881bb03745b5882f0586042458640dd836221d45b68c6303f63a7c1ef90a901b906c64f98b7282af06cc55f41238706108c23181e7036202241b5887d04ed02b6336807102ae46a42e4402b824602b40158b49191a00745b8887915ea0de41bb8aa104da2afa015c8a5013202b4091829500562dac7298b22805700745b8802b15420de4075402b824602b414a802b15ea08745918b3703c60f7ca48836116dd00ae591801d16e2048c05682950056078c1ef887d166e52445b6848d27262dba14ac01d16e22afc1c0837715422c8c1738af4815b2c8c09180ad07be3a7a056c123003a2dc40568abf06ee2bd41c08aa116d20db445283451a5602c44458b48815b048c0568b6b1646394c74f40ad824600745b880ad0ede2cdc10e844b15e9087600e8b7106f22c8c0158aa0815b2da410e8b49114a0da4091832916460a5419c87190b720b14056429582460db445287c516de0c7c74f8e7b07be10844788464843b00740918b71114a111457a837916462a849b08098830307ec72585d082472b6c00e8b7106e603ae2228af4815703d40e3401f912e2dd400e8b71079e2c8c00f8adb227207ec0558e9b01bb2a8400e8b7116464a2457a8379294e2afc6d288770e9902b645289eb16920da4247889b0b76060410e40ab83f60f3c18a81c91691007e00e8b710eba1c6444b8b7516460f545868421003a2dc45b486a51692441455f83d707b20f3c3ae89eb0656081c1978809150a114c7428295107e348c29e8165166e007c06e80f3033a22ac49e898307d212442378471015a058c055873d23ae091c55080eb02450a568828309047e20d44b4896b052a04bc16c83e902a6029c0d081a90dc1114e41d9053047d11463e280b1065e3f9c457847d133d050e0a18958889700745b88757089321f45b643fd87fa3a7a222c8a514390c5600e8b7106c22cdc18a83cf03f6474a029c05315b60cbc45585ba80a72c8c162801d16e20d8459b834d13d60ca40318aa10ca6014c44d821c86c31f1400e8ced16e1)) (q (ReplayFast.packedGroup 6 0x5e408481650dc620e44018be302e104261078bc8820b0dcc20981eb1dc61b7c2c5812f020a05941659396820b05f40bd83328203019c0028b6d00362da40268ffd1ee22cda079c067003a2dc40298adb000a2db41b9887516ea104c0168b5900362da40f5889f161a0f9445289eb1692457c5f1901b017e03cc5b58ffd0c6e359c59940f386e6227c3b4820f024102fe0b283170dc5025e0028b6d10ea2dd444f80951619019e0028b6d003621d478d802da006001600e8b7100a62b6c00d8b6913d600145b9806707ca025c5a480bf0baa00b4205842108360b0c5ba8af50ac20dcc6d583550486091407986990262406c4a581ad1fe62dac7fe863717de339407d40f388160f946a881fc805b00145b980bf003a2dc400d8b69012e2d2403383e50e6a014c56d89eb10fe21dc04a83c7078a2bd45ba8b6f02a61ff43ae8e8701e6233c8d984151d0a46fc39c873b1ad201dc1a98abf1fa60acc59b802d0ac2162c9ff939a805b006c5b489eb026e00b412a846f16d6058c07340f3803a2dc43ae8b750ffa006c5b48e87078e27ac34c8697237e1cec6b48245157e04dc80d8255035a2dac6d88ffd0b26063459b80e78f3209c205fc00516e6019c04a801b16de019c0028b73017e00fc5ba8f1b03f902fe00e8b71012e2d245ac801b16d2142c3ae800516e6019c1f283b100a62b6c4f58193015e02fc5ba88eb18562dac39d825505d204da05fcb5900362da400e8b710eba064c03383b1015e538428589eb1cd21cec174805d05ad025e0028b7300ce31345b7918d16ea1ff400e8b710eba0ec400d89eb0e761ce425a809716b23c6c26191350bb6017414c81fc812f00145b9873503ee019c8c68b75189a014c56d80d50be2025c0fe840b237e38bc3a24097803a2dc434388cb0bda21fc0728dab15e9019e0028b730e6a014c04b84e900ce04145a4406780ce2dac04b848d00362da400e8b710eae014c56d89eb182a083c05f8925036a16e205fc757182a083424680bf19f6011205fc757182a081c1078ced091a13cc2778541097204e42de409780ce2dac00e8b7100a62b6c00d8b6913d6025c5a480bf16b23c745ba80e7130203ae069826e81cf00145b9801d16e2014c56d8b0d00ce2dac00d8b69012e2d2405f8f1d16ea23ac5ac8b370e6a27ac5b7898d0fb6204c1b9826f00ae10340b98354817f21dc0734097800a05d45b94067800a2dcc07388eb002a1f846158047953a30f2015c8eb0fc230ac61e8bff094a2a42010cdb10611007e475831d002b23ac90c40059d36229473d8005131a0d345b7887716b2108400f8b490e6a008431b80150526204c343833b0bb61bc43a686090255008600d802b000a2dbc43b8b590842007c5a4873500a62b6c5b489eb002a0a4c409898d0d0e0f6c43c8be303d60cec36e85d90bb6391c12f8aa102de158c26180f505462afc13381b303fe35a417681c6803f00145b7801b005622940298adb16d227ac324901b003e39ec03385bb131a21dc210829300422d64343833103d61b7c1eb8316803f006c5b48649000a2dbc4528e7b0b72108414986870e7d001600e801b114a2dc40298adb16d21d7400f8b4906d2406c002859102ae1b7437287ff100206940338170800b00745b8801b16d2014c56d875d003e2d2405f802b114a0da480d83b10e6a27ac0028101157e259c02385bb0b720cbc4fd82a703fe04e423880971a160422023c9eb003a2dc400d8b690eba02fc015901b01c22fbc39a844306720cc4023820908e2025a05fc3d70f9a0ce2002c01d16e2014c56d802b00362da400f8b490d4a2dac4528e7b08420da42dc85bb00ce098480d875d0e6a27ac079892712ba01140028139042611bc2388331012e0f3c1e383c50ff63a1403b816320ca1eda002c0f3130603840028241092608fc2c3906d0452348a023c7ff0451007e0298adb003a2dc43ae801b017e0984075810d10021ffc5b481e707ae22a4455801f16d6011c2c8883f0dca1b7418481a50771011e130801d16e21d7400d802b16d227ac07980e1047e249c1838d23008e2cdc92183650c122a8200fc01b003d079e0298adb003a2dc43ae802b003602fc13080eb021a16d45b489eb06660cc405881e7115e18dc32682bf0b261b5459b833d16d64efc704845101e617c44c1940f16b1079e3ff801b16d227ac3e587cd114e0c82086c01b00562da4429864f07b220c40f640eb817e098400e8b7100a62b6c015801b0eba2da4075815703ce0434429864f07b220dc0f6cecb0665079e1eb8e7082af164481d410d803a2dc43ae89eb047e0b8c39d40eb803a2dc43ae801b16d220ec83687c30f8a2cdc4488b6a817f0ec455f80bf01d5042657a87fd10f22dd205fc01d16e200ac11e835506b2069c0578a2680a704245b9802b02ae07b45b682bb00a64d8405f8abf01fa2bd411e8aa11a062d6205fc053017e2dbc15d81ed16da04245b9837b055e529a029c0bf16de0aec1d881ed16da04245b9801d16e200ac0ab8af500362da45a4805316d6394c55f823d1cf621dc5ac810d144e3abc0f580af06b502fe15d815715ea079c43b842116b20a4c05f868717c62a8215dc1090131007e00f8e0880a7006c5b487c518c6014c19c42af83f6318c5b5421d87be0d241a28393045507b643a81e7821239ea0abc1091cf60d344c641098212) (ReplayFast.packedGroup 6 0x4e00e800f0132010c3dc80350f6e01dc0098e7b078e0f3c0028899173601745c4887517221d5c43b8b65056e21e412f88e31602023c5978c49052623cc22d8ae7068e325c87480d3021e176a047c0051132280473d835506ae090c12280f7015600348e590b480bb003c0028899165e00740078005113239ec04c80430f6e1ee401a807710f22c046248ae708422e6c1e383cf231243a42a68bd68087003c00288991cf6010c43a81348087003c73d8879003a003c00288991736010c6d0834717121f0c04c8b01029203f40ab800b023201741b6837306f22b9c5569361027e0f7c21e92091685017638b800f000a22640ce8e7b02a60074002889916ca2e6c50088a11c022024542812512f210641aa835717ee4cbc04780e500ba2ab456589e11685055e0078013193a026207ec00f01f905260078e7b10ee00743e18043001e001444c8b9b068e2e245e4808d0086003c0098e7b023205244798d108293003c002889916ca2c041a38b89013239ec5dc8111001a07ac1a08aad0292054e43a8b90829300745b28b011736280406993fd0156018c1038ae68233003c651410f803a07ec5b28b891736280407b80ef155a0d4c71284ed098612fc0558201040e2b2c573804b07320a5a009c00f000a226404c80131cf5023e7f3848104cd010e0078e7b10f2003c73d8875003a003c0028899160220bc5c48b9b1c022e44047804306ee08f471292490ad20bb440689ad06b2069c03d4043801e001444c84dd0132010c73d408f803a003c002889917362e4458084dd013239ec99780439596010c597405d800a22645b28c97182e28045b28c2900b9010e478842107c60c7c14492a5078d00d600780051132026473d8f1500271084597400f80fe4cd4087816d0026038c15c800f0f82391c67a8cff0a6a0b0c963843e801f003c00e807f266a043c0b68ba7068e00d430f801301c6225c0478153008604649d5800b04ca3c02047c16d02ce05240474035821e01fc99a801301c605b40b38035030a023e0478156830b043c01a807f266a05b45d381190026038c0b3861f02a636840ab87c30f5e18b48ff857f09ee3b9c3684157938a44fc039800b08723c0208cc01d25d9003e03f810f001e00d2009c01d00fe4cd4087816d02ce187c29b81b902a6004c0848b9f0502061431681ad0ff62e9c1a3804302321f140ab871704ea11f4413844c835b520ca7b4185803a01fc00981090c3e4cd408781b902a60a0429b81670c4e17a426e804321820adc42a87c117261fec0abc7c30a6e06b403987390ab640a2009c01d0c3e01fc99a810f0372054c29b801902da059c44b8b9b006a148c2f487c309ba0d1c6d0871708fa11ec77c84b50026287c15b88551721054e5c488970355043e03f810f001e079a087c07f266a043c0a98bfd001e055a0a9c07f001e2cbc087807f266a46242978c0d02a5043e03f9335021e14d43da83cd058601fca06410f8c6a01fc99a81850afe13ec0878637263a3f7c0e083cd056e344c1178e95076d003e44b800f1661061615883cb05ba1efa01ac07f266a059c3148185006a038a0d6c71708fa17aa0c2c62900fe4cd40b68167173e0ae460687bf174e15748708185172e01cca208b8905b636e4118807d0a5631cc5c8415782ae01fc99a81ad01c618a460641ad80fe4cd40ab81b30332065c3758127035a2cba0d9c07f266a06cc15c850082af01fc99a853703ce059c01ac16d006a007403f933503ce06e431381570a6e18dc5cd8da103da4c7432d8b550b7211f437385eb06ba2e420f6c07f172e2d945bf927b1ace17645a184b5146a126453e41e7803206ce0a98b2e82af14dc00c807f266a06cc0a98c430d82344c15b89bf05f61f048708157079106ce29b807f266a059c0b681b9006a06ca0dcc16d02ce14dc047931305f601cc292800a836700745cb807f0a6e4cd45cf8b9b171236840d98a3508fa156438b80730f864d020d9c4b509b6287c5c8415380fe4cd40a981ad21ce18cc16184e0835b039403f9335035a0b0c29a8c550c6a35045b241ad80fe4cd407283cd28c60adc2a786350d0e344c9e0415380fe4cd40dc8153035a02c431b85bb16a906b61db807f266a06e40d682c3188606cc1e682b71a2506ce0dc8b6500fe4cd41db8c43035a0b0c1e389b9036506b6621807f035a1ab489e8185215906e603f93350c6614bc2598bfc83671a1c17c85d8835b20545cf8e7b266a02340d685350c6a1ab45bf8b6521ce29246458b551cf6439c81181970a6a18d431b83b712063be20d6cd1328f106963048dec831b01fc002417d846e0d7a08ac115163d05d63d887ce82e725b445a8e2f05620f220abc69d1d8d054e3318fdf23120ad209ccf550a0504ae15b825a822b18e4592410d99a22c5a084c11517390416717812a819b03342e64101a3021efc3dc81b90af20792079c76f20363cb4676848d239a2fd41638cfb041a06d411c89250b26521a067c5d105c212a43939456800b00145914097a0f610dc6a1406781b24b22029ccef1181006e40988e70fb634b48c283ef17fe3bf2002c01b000a2db443a8e7a803700145b6887d003500b6106812080372bd404b805315b600745b88373000a2db4033887516ea104c0168b5900362da40f5889f161a0f944f58b6f01e604045b580cf020a18dc460914d0f86)))) (q (q (q (ReplayFast.packedGroup 6 0x720b0c01d1e422b4c1bf8a9b10fe2c84128804b02160db443c8b3102c20dac07285dc82c30bcc14f81770411042e43e801c80370074813801d2002042c00d94b28217007443f804e820718b4002407f8c620012032c593039a25544ab8927008a161c27981710e7e2004215401b8e6a3c8400e836d10fe2c84027801b0ea605dc3cf8b2b0392049a00dc01d10fe0584081823115a63c8400e837f153621fc590804b164a0db400d808b205e182458f806502162cc403f8005022a1b12032c01b15a63c8400e859f06fe2a6c43f8b210096013c1b6808b205e182458f85d9096a145c23e85b90b7a18dc08a80b1000a051c0f4818721cd006e0818f21003a094403282310036042c093c8791661042e595875d0e6a3e8439d401b95a6006c007410395a63c8400e837f15360db4081810b04260dac093800b003610bc990412786da00747908ad306fe2a6c10981030096109c14e887f009e2c84045859f205e18241148219163e176425a851708fa126c25285b90b7a01cc08a80b1024e0012114cad306fe2a6c1b6801d1e42012c081859f053a07ec2138b270eae21e45988897113a1c6c597800508fa2f746908516842721fc0b0c0e5009e455a081c04b084e0a7c43f804f16420c9489d8dad2421022631a80048037006c00e837f1536040c0448b31113a001444f81611609082644e800482c31f6c9b4800b085e05b40b0823b0c6508063ae873a803b0074960409b803a026a0ffc01d060507f600e83a883f300749da4007803a001a03cc01d00f1075600e81d483db00741864177803a05da0f3c01d2679074600e92e2838f007493541c1803a416a0dcc01d0c2906ce00e83ae835b0074564419d803a2df20c2c01d13f905a600e890e82bf00741d64157803a2bfa0a9c01d1729052600e8b9a827f00745a04135803a186a092c01d16c5046600e861c822700745a9410f803a2b9207ec01d1555026600e8880810700743d5405d803a2e1a01ac01d174500ce007801b9026239c3ed8d2d00362adc61e401b91ce315c019801b1026066482b83fe80671f6c473881311762adc83d4013803a2cb2007c00f1cf621e400e8035001e001444c8e7b0026208c04c869d086a00cc5c4813517221fec5cd8b0100ba020c1e383c502be0ac4039849f0e6208945138aca810701740078005113200d473d80131046026434e8033171204d44148ae7010611f48a284a1093e4d0421e807319f6057c55681d10b7216f431b80b10335020e007800511322c0473d8013104600cc5c4813510ee1cc4007800511322b9c01a80191cf6004c04c869d086a10240fd801d001e001444c8b6517360dcc73d801310461a740198b89026a2e4440983470eba06743fd8a01066a1ce402193fd017622445aa405d801e026400288991602043c02e801d079e00d400780051132004c73d80331712208c5c88b9b10260d1c3ae87fb10ee020c24d931a8107003c00288991cf62b9c009882300662e2409a904680bb003c002889901320f7c59740438e761ce47438245038d00d600e800f013239ec009869d086a00d46d180a3078e001444c882317222e6c40983470eba06743fd8a0110ee21e45b28b01021e010c07287391d0e42840e34043801e026400288991cf6004c34e8435006a0f1c43c8b01021e0f3c6d1882300662e2409a83b701620ccc5738083067e09dc21e4035801e026400288991cf6004c411869d086a00cc5c48135105205a47429191079e451443c8731160207ec10f810f00b900ce0078005113239ec00980990d3a10d401987b1078a0f341e788791602043c01a80fd02d100d600780991cf6004c34e843500661ec41e288130e26493c16e80730f5e00d443b8042806700d4019410f803a043c5cd4035803a003c73d8013000a22644118b911736204c1a3875d0ff612d44884033801e39ec04c80130d3a10d401a80331d0a09ea019c01d001e026400288991cf62e6c01988791602043e1b98b2f07be2b9a019c3cf006a003c04c8e7b00261a74087803302d20f0407ec01d001e39ec00980051132208c5c887fb1736289c9248acb046207e40fd821700bb0cc45734033801e026473d80130d3a10d46d180a310ee00740078005113239ec009882317222e6c40983470eba1a740ce87fb14022d940698032806b003c04c80350f7e4d0407e83c100ba043c0078e7b10ee0074007800511322d9473d801310462e445cd8813068e1d7434e819d0ff628044508e0124920914019891101ea13140898356821f003c73d8005113228e202ec00f000a226473d80991472007402e8b9a81fb003c73d801301321a7421a83c702be21dc0398043801e001444c8e7b0026208c5c8804327fa125c23d4043803a003c00288991cf6004c4118b911736204c1a3875d0ff6244201ac00f1cf6004c04c869d086a1ed41e2852d001e001444c84b30131004e0078e7b0132004c02180350f720adc36386bb0f6e15dc0db800511320ac429680730f760f8c597403580861edc0078e7b0132004c07e8be90d8e1aec34380350aee451429c822f0a9e001444c8e7b10f221d458083b70162001444c8b6501322ee4445935717c62d5485d8aac81fb003c02180350132023e14a87b8802700740078005113239ec04c88791602010c01a8b9b0f721edc03b801300bb0dcc5978c4915cd) (ReplayFast.packedGroup 6 0x3eec4e093b300b501f60b7879f063e0bfc0ad881b0239016e02d816f00960c7c3cf82a103e63adc2cf811d26862c041e2847280b705bc025831f0f3e0a840f9882f200a32dc23680572686075c40e402f82ae353404d804b003a0db4017831f0f3e05bc478825719820a843e98ebd00fa07cc8cd827d0fd64eca017c00f003a055c6a6802f038a14c400b8af70136016c10482370186463457840c3831a055c31c8caf00c2104202dc1dd04a2039a017c01715ee063401780b100b63c940f4405b801e463400e402f802e2bdc04d836d186a398c2ff80e5068208a200bc09b0096055c00e836d03c6183c061802f02a2005c2d181e102c22c0c479805b08ce0c640ca9189080d0586462809b003a055c017836d0186005c2d181e124fd00be6a680c3002e026c00e860f06da058401781c882c3353400e81610d7631b2017c60f03c600bc18c94cf11fe38b4388402f88d623fca6740178c1e0db404d804b003a078c0a88cbf037a46bc43d8afb02ee00bc60f8515002e0724359824f299e01f418988ff247e05f2017c09b003a0db42d1859d001600bc18981c900fa05f614f82970f2a533c47f817c802f183c0258c5b0a3614540cb85c70f32005c66641778136012c307836d003a078c65f81bd235e21ec57d84d10bce002c03e802f0626072414f84fd299e23fc38740c39a9a026c00e8177134e25c41ce816e80c3353411485ff0136012c27489d3159e0db49df830105fa1b942b285910b76030c19682c900c21c6c418898f090e131c39c42fd9a9a0db417e43018dbe0bf60e28d7285f323f418f91670fe231f461e839085ef353404d86d30036045c29881e90372084c02585d9096a225c0a587fd1332201407c889f03d62bec575878d0a2e11f42dc8b0107ca18dc31c914d1ffa100c179c167000903e62ec85db01f204c41b980f5128a309470b815c8373457c34987750b26405464f8c750d42176c0d083170f0a05c20a5c1e90136353436985831502052c04585af0b62155402581b90376338c00241b99a9a175417c80e5249a0d0403f414b8da62a042c181e90a6235341b685d505e60bdc2b882fd0372084c2d9855519c6063403f81c9192a1a4c0a58c9e85fb0bdc2b885830da62a04179809b1a9a012c17cc1e906da338c0c681c90d263b8c3718637038a3eb403f42f783d2160c3698a8105e6026c6a6801b06da17542d785b1001606dc038855500960c4c17b90630a1e053464a8ce300fd0bde369801b0136002c1898d4d0b62012ca518a8106da1e6414f82ff05ee1ef2179c5d50da6039417983730f1e176a179c5d501ca30b42ed40e98d1203a2176c32906fa03fa175c2a302050a9607182d6853b0a74152807285670a8c64940fd86e203f2149c345069208940d9426da2fa22ec15d9184849b1e0c72d424385aa0aec039421985660a4c0054211917622e415d8c3c83bf192c50d41d982064d5400241c18c12319a012c0b5004906a639487310f3228ba085cad30216003a0bbcd4d1126026a0b0c09b11e610a4189805a805700fc015410b821600fc568412784620802085c8a10319016e1b691071a9901462dd863728ad000600e900100360074790810b16522b4c1bf8a9b00a217540008b1d0f3e012c30785a9234e2a6c4b885750afa2a6c307805b0bba03945d781df1df9000600d8ad306fe2a6c028801d174a07040858b291e42016c0198b310ec633a46e586a103521cf417583a50002084202dc4b510fe25c49ae8b2080a300740858b2900a22c74595875d10fe2c8462387fd024d0146569837f15363c8400e810b00360db402881612002183c02581d9001605dc23e805b094e2c7c2ee8a0f0b7907961538187852a040a0bbc59d0a3a1e6402dc12716522c9c50f8b2a80a3006c569837f1536183c028818702ee016a0c3c051094e2c9c23e8ad306fe2a6c790804b003612d41218b2b02162ca400d8fe70f861f14597866f118e23048c28b0480a32cac00e801b15a60dfc54d860f06da3c84025810b16521d7425a8b1f030e003c4638b0510f22cc47d0873b0462014423e85bd01620cb40a6871b28362c9c10c824c80a3183c0258515213a168c2ce8051230a07920c3c01b003a3c840858b2915a60dfc54d8b2b0c1e12d43ae8187164e0bb458f86d313b6003c1f388a510f22cc444e828908f611f40c1826c85db126443c805b966230ec962405980b6016207bc41b01ed023e67a808e85cf23ac1ba42e180da4c4a16ec61f0cf90b6e30f8538800b18cc00242d78c5e0012071c0e300090346068800485ab19ac00242c78c5200120b3c167000905b60b68004857f199400242bb8cd20012159c6c100090abe3588004854f1ab400242a58cc20012151c65f00090a7632e8004852b14d400242938d7a0012144c53700090a06297800484f72294007405980b20b52063c0c7066503de1c68322807b1e3401e40ab81ee02aa102c7930409033e69980ce84f31d5c38c427780e20e82132c77b1f1504ee3cc813a823b1e3408e4025804a0a92011c02304f1025e1c3809684bf1824223425b8a9a22da128c7992939090e30089ba80ef0ae403b41859cee061211dc677213508de642815683ab00cc0ea42298b860492109caef027d08269a2805c83d3505408941c9a59e04220d6cf07021103fe07f81ac830f126c84e417790f2)) (q (ReplayFast.packedGroup 6 0x8483640458ea6026c00b8373139e019408b82610f061e341048213091a3cb4676859309e6060c3e4827f008904b600b8373139e026c0858ae900ca045c00e836d069e080457087830f1a08240968212823b005c1b980e715ce042c57480fd0062007456c889f113a2b441f2810f15ba021473482f706a2233a087c8ff0546230a07ec09b002e0dcc00e836d001e0c7c0858ae914523afa073c01706e6042c693403180620192030c31f18fa23f40304065802e353407e810e8063039c1b6801d023a063403288eb178a00c40ee846708420526450810c80cb039c032811c8277227c086411d803a039c0e4800f113e22740868bc500620774064c2d50191039e007801706e600745e2803103ba039c08e82d501922b4208ec10b2039039e085889d15d103260b386eb033603241448004811717fc4f14065829222640c6406187f20e4200bc06515fa047400788c5013601840328afd0f26007418f801702ae2b3c6a6836d200a1fac17c8e5901ce2bdc24281e3011627fa073c6d31ead01960308017042620bc0738af70276072444b8b010fc201946b3889f0c6e071c575406580c20074567815706fe005c109806501ce2bdc417813b0392225c580889d0b261c4c6a689d301361a1c3c780d503d2054431b82d505761b940a5807302f6074c0aa41519ffa040c1408c3c82971a6464385930eea1b940e6817112a620141788db1046615142dc413b801e005c10980e715ee018400e80150c6e359c43b878e81cf039c007412982ce0b5a073c01d14460182032c061003a003c5118061001e005c10981570eea2b3c1bf89d30136098457b859301ce359c64f817f03460734032895715f6249c3c1804509e61f846f840e78f1e232c43b8b02811b0a740f2406182ae353400e80e703c6023429881290392018400b821304121dbc04d836d001e23fca42830506320c4c71688c30f8620fc2c182530e1a002c44e82a681cf039c007412d881604b2073c8a502ae005c109808d0a622b3c57b8129039201841048d4d13a60074073878f01aa03cc0f440e782ae227445289d31ace327c44f8637038a03cc5758af101ce4532096c5930ede232c6b38c9f038a05fc0d18463060a20fc41e87c90f8e201405f412980c2005c1098209003a063413d8b0111d604a457b8f6f0bae2bc2094c01d04f62c04475815700c235341b681e308ce108402d408d811a04760198b02811b055c6a6836d00c2007404d831f011a4df400740e782ce0d0a04ec2810205023610481571a9a0db4030801d01360c7c4ff8af70c6e02340e286df0d1a18dc00b8213001e0afc5fa81e8811b0db4030801d01360c7c23688fd001d022e4838c3d07f20f9463e86730b4e4bfc9038a3105b10186007801d07ca016e57588a1113e256a02ac9f3003900be1fc8270802f005c01781c9003a227c44b8aeb07ca2c0200bc15700b614c46a68017005e072404d804b011621ec2ff8afb0eba1ff493f806100aa11f439c84b5011a145202ac05b005e055c6a6808b003a49fc02a80d515e101560ab8d4d011621ec57d805b0a62007402a81d703ba00bc0e487fd013a08243ae8acf18a61c6a046c12d0b5d018602d802f02ae353404d808b10f6005c57b8531003a01540eb81dd15f607243fe809d04121d742ff85d5009613440468515150215c42f681291f3607a444e80610c6e040a046c05b005e055c6a6808b003a49fc06a801d02ae353402a81dd002e2bdc01781c9011621ec57d805b0a62075c3fe809d011a01cc15e856104121d742ea84e913a607a42588061036a11bc8168738811b13440468d4d0bfe026c02585991d9a14542018559113a0864081409d8eba35342ff809b009600741b687990276427404e84b500160c4c654829e811700740ab8d4d00aa077404d80e70276022a073c1571a9a005c3c78229003a01540ee81d7038a016c2988af7005e072404d804b06da082436f86e30c6e160c2c580e715f61e344b2800b09a6453428d8609109d039e3fe8c73113e052c2ed405582ae016c2988d4d002e00bc0e4805515f61d743fe811d0412039c114878f0bb6227c639913502970a6446740e7805e49fc07381571a9a026c025801d06da17fc4f18151029636741c7414b82ae016c6a680d50039047607381571a9a026c025801d06da1e6409d8841011617fc4f1809d2449022e04d879902ae016c6a6801715ee012c114878f034a052c69b85d880ab055c6a6801710f6022c25a80548117055c6a6809b10f61e3402d801700960db408e8609235e022c59c411d805e055c6a68017013621ec02d8af7039208a43c6804b06da07a40a5815b1cd1039e0ab805b1a9a005c57b802f0392026c025801d06da097c0f480e7023a1e3443d822900aa052c73484b502b7145c072847d20f2398a08ec02f02ae353400b8af7003a026c12f805b0a620724104823702f2012c567837f13a60db457d927f12861ff49df8a1f18e60b547c284b5023a08a43c785db119e069c17480be823b17fc0a88c95000a100c540851481cf00bc0e4889d112e2c0416a8ffc81870a543db405b82ae353404d805b06da007406187eb001d030e128807d0f3e05bc025831f054207cc219886511fa167c2d28b01023a01cc9a181dd08c60f8c239405b803a026c0ab8d4d00fa0db43cf816f00960c7c15081f320c6) (ReplayFast.packedGroup 6 0x1814337801911ca172406b809b178a45341ff82cf0199026e33780ad003b2cc404d8b21003a3b440678b1d097e2ca2067c87d015100763378019003a03641ff8bc5059e22e406685d10dd2033a06cc195031617447d98004803b19bc2eb81031f66007406c410383b2040c37785cc823b25b433787030dfe1bbc46083ef230a401c2e2908f137e2834294800b085e070a04dc01905ca25b4337809b023a4532054c0130cde02a46e287c3237a21d45e287e1032a2ca45938d0f1fcd041645081328153041400c8003026219bc47280b101ae02a48a6413992da07041cd91868263006456940cd9f661efa056c1b10cde45348c28605019a0ae4056412d8b9210042548721230d0416337812d0c02041447d85a9216e1c440c8908a820b004c598889d026101b6803806d032a0fb46c3810480db4534375806d020904c609686010cde00648359007000a0b5c14a82af0016049c04d8e64825b29b400982e5003219bc09681311ff904b600c812d0263026c093412d8cde22f48a6811d024f01ac598411d85e6059c7d980d98dd20b5a04dc66f230a026c5ff90931eca0012067d00705ad02664508b0480cf22745a28b6709761a6c2ec401980320fac06440198032049c06c8609019e0d2403381fb023a26a404c8e2f0b9e11f40ff818d023e228438d8b10824f049c43c811c824f026433782bf023a21dc092cb2518b22bb208fc0930d3a26ca08ec11d0133047c8a680db11821f6c3e18ffd0ba211f41a4887503f600d404c411fa29a036c46087db06c600640b4860120d5026638f8b268033006443b80988033006408ec2e5057d026600c89a90cde18dc5958b25009e2362037c6890d1a2d9a00cc01900de00648de922903ce3ff446087c3002600648de9229031a11f443a812504962cec5ae8dd7170501be8de914d01b621dc08e40199ffa23043ed914d01b601bc1b1816901320d241a28385050e006476440999ffa23041b187db02d224dc8a680db06161f0c037811f0ba23b2423a812d024e0262096c47d03da1c5c95e4127827237cc0fc8273051605d43a8412596ee3f9c5bc411fa29a036c1a48345042e06ca08ec1350b9903f61fd8f2e8193231c582409b8136401c00282d70a9a1ba204dc5cd0ba21bbc2a6810280eb375412684a91c5e4a32032c73103f60cda008c07100de45345e283e5002101561fa91dc808f30f433b81c0807b0afc460914d0fce059c17985770586190a00ec2bf229a3ff4a4f401585021efa001c003003a005403a800e80630a243db4015801e00c400e8055187a230402a801d000600f400a81c8807b30f40fe4015913a007404d805505aa01cc18c88c5019230f40328031002a011c025800306da522401e81d101fa044e532810c807b012c3c6896501863db4005803d1a7d032600e8055187a000c04d806500620054023819d06da094403981dd1ffa0b540cb8c351cc617fc07283410249015600180c9003a0154032809b002a00c44758047038e074207ec2351d01022e2ff804b151a022a064c01d00aa23ac03e81c880ab015415d806f0006052400e83e5180d015679a801c808f23fc064867318a2168c61e40158006003c00a80550339004606182811c0a001408181bb0021005600a81c900061b4c0078031008e071c09d4047801e000c023811302a604fc2c980150392019400e863701aa3b8c0924047802a07240018153008e003c09f8cdd01fa000c00e8031027e337415d82d500e6030c09d810d85624d0416182c7250d03f60238015001e00c404d801d0b6a1b4c0e380c30b62230461e83f70502157c702825b181e12ba023c0150392003c001813f02a600c400e804711fe067444f810d023a07a40e380310136007431b8d670d1a0b5415d807301fa2fd4104411d83ee0072087c64b0c8e0f7408f897280bb191c82985be808f000c00a81c9001e007402383e50275011e01888bb001d00560078031003a3ac40c68003001e00c400e82e703d2043c0ce8639027e23ac5fa805d002a011c0fe410f80620074032809b01920fdc4f340fd86320f8476940e785f6002c1578102811b0a54170808c818720940614017802e1eda064c8ff290a230c18c8e2c80fb227415d407b8f6e1bc400bc28100e5000e001801706e6042c5748031003a227c56880e715ce0f94460889d057d01160b68ba7011d008603e80568007005c1b980fd02162ba40018fc710f60472001c07b002e0dcc0738ae7003a042c57480fd0a62227c56883e503d20084001803100ca047444e810f0192007400b83730136042c574889f15a20f94018836d024e0114039410f8216043a022c209003a005c1b9809b02162ba444f8ad107ca00c4032836d0632011410988c10c6e2fd2093c8c11c3a0aec03983191c7a09349a18c1c80f7005c1b980fd01ce2b9c010810b15d2227c568800300f60472087c2bb038d01ee00e836d01360194018801706e62b741f288bb08c207140858531008a084c2c986e50c6e071a022c04b10f60a7c0938ae08043007400b837301ce27cc5734003802e0dcc0738ae701fa07a408e85d50a62005c1b9810b15d200c400e889f113a2b441f2810f15ba01147e3801706e6011457087530136042c5748065022e09840968c87119e1a641008739048a04c403d8945184a25bc01084c7000611c40ae40218b26))) (q (q (ReplayFast.packedGroup 6 0x4a48a640298b9217347d981d88037504407f40198002004e1fa8c20801327cc000c013001200cc00494a9003200a4004810b0002006c369818d163e045459580f117de00ec594806d0086026203dc13d0089010e0c683b113b6138c3ae800d0986099c05780428037002400d818d164a23a433a810480db1a3c0a086de808b252409b80fb2141006e0098029008a006c004810b031a0064452806d011a312c0678b25022a2c9c5948f2d17de16e43ab82c903ea01ea036c87d005201140048019114a01b203dc8c7051d01b600d8033025a042c0c68b1f019e228485a863917de16e45938b2b03ea1da4090404f8c7203c42dc8689001a444c60b809104050116004818d02d60412014c013001221e400488770012063404680290fc221d45fd80330e2601140508b250c723c942dc847d15223de428f822501062c84274800d0682338c3448caf08e2068405281af0c4605ec24988a102b225444c340458012063404680290fc221d45fd832907620fac6499183023e024c5d480390c6e1a74005821f044a16ec3db808f0a6614a405180b10a3e31740398293081605e408b80c51282253c85a80450dbe067c31140458d1245643c74029801221e4014403191422c52014cb27001221dc0468029164a0024019818d16563c9401880f115da04940278b210076045c36f81eb165205ec0698170807721d40044031801200a40c68019022900a600488e90a1900260048b30803b248c5b34009913a01fc00e8019005200c404d800900764144022403b90fe026c3ed87931c3a4a147db8729134a3d24111849b040a0a5416a80d1118201ec3ca803b036d011603f803101362c12018c045266500263ed800901421e44770828125be515c9778030805300a4009404580fe1f6c036807f0fb6011406480dd1b66319206ed18507920ac401888c081931f6c0229185056a01ea014c02900fe4ccc04dc7db008a026c036c2bb00d9026e4df9185078e0f2c21782b1001601cc14a82d505e501ee04e82d700630b540394029966203240148019003a037400d812d00fe20bc45283b1163e2c945938ad316521d5c7f9812107ce406c1038239004e3f9c0878a748053007406e801b00fe00a43a7882f215e227c575809b267100a603f87db10221edc1408031008a00a467a807b230a0f1c63282d50549037603f92b50fb601141f58c9307960b5415d94448123191c048409b8d26026c46785d91332301418d80dc8207090c46040258c6e0b5415d85b90b7601cc15e802481cf46847dc824280ff01fc009409d8576027203fc01d02d22cc403f889d01ce4ad2080c7e1117230ac0cc87b90f6e0b3c5ff807280ff01fc00e816916620064452803513b62c7c5928b2b164e3e84594889d023a006c5698c73277e03e444f88cf02420ba480d8255040e08344b0896b0612091c41e841502c903e69df8c730d2e1a6444f81212036081c06c802705c64e4203fc01d02d22cc403f8009100e1e0c828889d01ce2c1207ac7e10f721edc51792df1ef101fe43e8103003a006458f8b2b164e05a459888a515da03d444e889f023a2c1400d8ad3024e03e44138825001608640b6807f01120aec3d787b5230a0402093c7691f0a276c0278b2123662f8c0f5901b0242083c05f40f595da21ec07a40f99366005c16a899681eb2cac00e8b31100a200c0818019163e2c9c3b489db0e6a05a4452804f1642227c0f58be31cd2457c09781b901ea049c07c8ad3203604840fa8310825b06144e74127913a04766fa82d5057641ec6034103803a2c92073d17d04da0b5462740cf8c8a406200ec0cf21660072067c0cf1661023600c8b1e803b2cc40678b31003a2cc4067808d0025036609b812f01c20b2c2478e08811b0ec43698019114a276c58f8b2b164e1da444e80d9011a2ca40008ad3277e048410a83e7040e0884187408d87d60a8c159914d0fd2059c0468e650f760a9c00540d98546036407382af054e26cc00b800b07de059c732401d913a0072073c827104a01fc157800a81b30a8c03f89b3011901fe4138825001605b403f82810f5e461a067c89f026502a696c809b8d4644c200bcbc5002d023615182eb05020a248c28073054a059c375401d8fc20234151801d01ce0a048c2401d8546230200cc0a90032026c00e84a70fc23d440d488d10f71007600e8b250136063458e81031652375c27140ad936638bc055c7e111820f3c8c284a90ba202c403240a98192026c43b801316422c9c04d8879013645dc08180350032007400d8c2f01b2063405685d9021602a4066834107622294067812115da081c06980aa819f25b42ec84b5068203947818609073604e47b38d5f0c6e38bc45a80cf1589040e43a809a81b3026c8bb8b2a819f07ec65786dd0562012c0e2858305be053c148851a819b42d40c640a98026007404d917703da0ec400c810b031a229400d90b5185e02b45938b21163a2cac090834119d212dc64f9015040e02a2056c01d009d02a6594887d03422c844ed812515da045c07a81430399026e59892b51662227400e82bf12da05a43ed88c1230a01b6140804500090076054887914da02a443f801300320074093866f0c0241ac09c806c803b004c598806b003a19bc04d86050259026e054801d0cde00643f08ffd07da46141f784a90a4e04742e8401d803a) (ReplayFast.packedGroup 6 0x1f8410892850f0649bc5e38593008200547fe824304460c64a4493d31f9101063a98041051a405c279403b913a008c00cc2bf000201d47fe8c3d09520a0421840058046000400c803b07ea14ec11380050037090c7fe4005800a000400c803b240602c40048b7b1e4a006a01dc0050032008c004803b00d64e2c032805c80d701ac01d80190092008a01dc009000a2dec5548ae31ee6006e01d8b50800b00640118009000201ac00d83ab240614ec1c180df043e089c048824310fa21fc00282d70aee08bc1ed842328a5024600c800100d6006c90180df138e008c29d8227043e0e0c004800107ea1f847fe8e05074e153c16e40658002271c04c816702da313c0e38243058e0aa4156800b01c6132c727405d8002271c04c8167145e313c395887d0105006e004806b0032008c3f0889d00e6012400d905126322b445878a99018201747ff8001079e30f4252806480bb2ad43bb8ad10182275c38988a501ea2c1c3fd84ff0b2600dc02e81cb1b6208ca024c07300020e2c43e80490f323edc111802f848600ba024c7e10002084402480151ffa01f612182d50576055496f84ab0f6e4e6c863857f1ae2022200ac001187a0fdc22d8015050202f47a4829680d7006401180010fc201d469d803d145e227400a82bf072d00f60008f79094e21f40fb401980d600f40048afd15523d1c5a8802300ee2b8c00c8ac7113a032443d8b151e962e3203bc0c1122644dc1e7807680d700f401dc03b271500f6000803d07ea00240118ffd113a00e61218227007100f601e806b0012414401180010fc2227403e82430576023404d806b007a0024828800100461f8444e807d04860aec0468ab515d621ec047d40b27050236086829505c101f67fe807f079e0bd203bcffd03f618dc0e98f7880d7008c00c800900d6024a017c02f1ff901d63f08001112201d40fb406b804621ec035807703f6088c03e406b913e01aa03ec00300460cc41e78ffd113a090a03bc02300ee1f840048f791f6e1e6408c92df27361edc2bf857d113a02342f640778002063c0fb406b913a021c5684051a0a20bb4016402380a2008c44f807716290146011800100d614ec03e8051011e50cc04c93a6811f01ac03e80510046000429d8217011e4e9a03ec023000214ec90183f5001210dc6958bc5229a01f4a19807104361efc2a7922c80e350cc065822b00e21efc16e828880fb00041fa8023086e453403e809680a3227c028408580020fd406d82bf22990146011800100d614ec0fd920301620fd404894330132021458982790f86227446082bf0576014458440998002106c8934091800214ec0fd83f51e5e085c43e808f1626227413c87c30205023e000841b03120242035c06b274e01dc011406b913e01ac004802300b601dc5688b0913ae0d3443e8b130ffa31cc12a897710fe4f3458588cf03260ba420b406b804601dc035408b987a453203bc89d00e7000420d89c7237e449c15b807702da059c0058bc500e61edc2bf809c810b21f401140278002271c8038001138e106c1f28e85237e38bc43e914d0ba207dc24c81628047027c9c58023013e4e9a011c0010046009c1ca806307ea027c02a889f16122c1c8e68d351f61015602a800080b700248574027813e016c004809f00061da461b88a5004e414405040278012027c0018023022e1da461b90af007a0004452839f113e2b4458480f302420f9c80d8b07040e083c02580270c6e043c79a8a750e2e1f0c460809907f211743c6808b014a02a420980be804702149c5808500b6008c0048085011e07fc44f8ab510f61c1c94040a195a231bc09040858076021444e80c8810b008c01d80d9015e0024011803b01461a4c050808524d22d1c55e8069153d028600480230076028c786871d0762229406e80c5154a2b7c5619035014235b2062c02303fe3c3438e83b1114a034406e8009004600ec0518f0d0e3a0ec443d80c481bb008c01d8abb10f63fac5138b4e815f008c01d889d019202bc5c28afd158e2d4457180691551032600083e5023a01fc16a82bb00e60ac48df83cb089e2fc2057c03b00463c340ff871d0762229406c80af019203740688aa481bb2f8c55e8ad900d22d7206ccaf915e22b3c54b8ab3018210ea064c009004600ec0ff80a31e1a1c741d888a5015e21ec06480c501a32a540168a9281932e0c3fe8cc8818b03140348fc7144e2b82062c8a5158a2ac47f98913021e3392057c71d114a2d3456b88d70241028e5bb8af716962a8c56e8069158102460008bbf237e037c10e4059857e01fa012c87b03ed008e04f938b013e00240478009013e008c01e887b178e1a5c34c80352456227c6448b1115d62a6458987fd01a61cec02c81df01b1008e04f938b0012027c047809f001200f45e380a300020fd444e922b0652098444f809116222bac54c876929ca21ec94087fd1d0e080401280591182008c8f140a5806a22945888b1515a22c4c3fe80f88147027c01e8009000604b44528bc7113e2c4458a8ad116122a6417a87690242028667282c5021d027e44e808681374f3496b409980023cd414188c081272274043808f84b2227c9e6408d813e0222043c07f00020b5415d8bc500e60ac4089407f80020f94460914d05e60a543d982c3224d010e000823b010d00f6035803b80020f9444e82bf007a)) (q (ReplayFast.packedGroup 6 0x3dbc31c8f251efe2d142dc80f100c6121c55781df016a00345c9800701a607c43e4868f058100560028b8b17321da4000800b07ea005415f88c10f8602140c08348802b0014005800103120d2a008c0050002002c1fa800900220054000839307ea4dac121401591821f0c0034011801600041c9800500122e040088b57076a3c92008c0051606002c0048b8100020044557800d022207dc0218b6680230154005400d96062abc088802480170014004800d00224c940398011001a00140049325013228bc574800107ca002c5c0801516ae18e47b985b9155e11f407b873103ba313a00ac011001a00140049325013228bc01e800a8023003400580090002004400c807d002e002c006801100320122008c00500122e04574800b001a00445a2879900ea2d5c31c8ce5155e012c43f801c802300140048b81001a21f45c98dd7020d00360058005001200043f08011264a01740e38637001a2d5c2dc847d1ef210c4517854f14ca0b741619152801b00145cc800900062ba40088acd00164c9402e8777001a045c5818b8100020354056802f0ff601345138b928023003408b800b0fc200145748b03000600245c0800100ea0e7c5ab8011002a0944046801a802b1f84000821100ba0024002807517022e645a292850b261e0c02080151ffa18dc12182d51ace055434392df19a62ec404490c71ae100465cc8a05019e3c9431c85b9017603c4036847d1baa1ca45c980790f322d142c9847f1bae1b9403d824102e1003600587e1000600145818ae900120004557807716ae006403a932502be0f940558e2f0cee0ac41708a6505860b6c0b98d391c9a0b4c231400b800a2e645c5876900122ba450288a500160144566400b800a2e645c58009170200445ab800b001a045c5748a050046009c5a2804b10fe21f45b38b93000e1f0c014863700e600041c68211002a2302014c7690a164efc796901b17de16e452a84870d2a0922013ca05114a03ca012c87b16cd008e08b8a05019e18e443f887d16ce01bc5c993bf14a90046006800b000a00240008011057e01cc992887d004607da008c0050012000400680d516ce002c5c0834101ca004499283e50836026490a8e8510fa04aa008c009000a2e04000887d03ee097c3048047229a2ebc31b81c5195d0036004800515d22abc0068b5706fe2e645c58a05006d00360028ae9155e0dfc0048b8100162e2c5cc8001004e4c9443f800d057e004400387c31182014c2518c3c80230afc09a8028801b2ba4557837f0ed22814130887f00be2d9c076800d068221f45c98ff31852130c074400b800a2e645c5876915d200240018a05114a002c56690510059002e0048005171600940088b570076045c5cc876915d22c0c0018b81140a0004452839f010e2c6c7c980f3168a012c02c8b67028a03ac7968b930f1a259402d80650f861f2416580c3062e3a240058e2b0162075c0978e6301ca4282032c2ef055620ea02dc261060a38e483182bd047d01660258b1b1f260e7c5cc8b8b170228142ff887b1726001c7f980d30f8e038474480b1186a053402c81c501ca18dc6d586df039e1b9202cc04b073e045c0a6842d01ca2f2c6d582d7081e1a1c05f4011807600145cc8ae90012000c5c0800101aa016415f932504c20e7c008802384be07040454011857e2c0c3b48a0500022d140fb8593002230f4460914d0f8605e40ee80d70336008c926848b0172051a01dc009000a2ba401d8acd00062e643b4820d20a228144528120807700145cc876915d200240018b81140a229401d8b57019e3c9431c80bb0b7207d44508120807700041cf8117000a0024581800317022e647a080d516ce01bc1a080e5005e097c304804b029e071422e8a16805f2d9c0f5806f140a2d1403385931bae405464f8f5b055636c418b4025800a2e2c574800916062abc012802f159a4c94034805916ad00be0048005155e2e645c58ae9000628140178b57006f001c06082d1221500be0028ae917322e2c3b4800900062abc012808716360f4c1308b811606281415f802f006e2d9c38080ef081e10341ac803b00b62e4c00382850595016e000873500220a6c61e8d0d03dd00ee059909f0766029a01bc0010476001c61e8d0c805f0afc043800103ee00a443d8134804b00145578b8b15d200240018b03170204447b98b6716ae00bc56680250be221ec3ad8b92805f00140048b8117322e2c3b48a0504c2017c003802f069500960128000805f1f0c00088a507620f9414788c103f638bc15882768047164c3b48037107e30147f0823e800b0014000802f072a0fd40118ffd113a098c121402f80462274017805d271500be02d802f113a00140118009000200ec032806b20a20244047887d2705024643f93cc811f1ff41c688cf08160804118921706d6322c585406b8012008c017889d00760014000801784a2090c00b403b80762274011806b00760024017889d004601f63f0805d10fa01f400bc0010fc221f47fe887f187a0fdc1fc8281002e4e6c8638beb030d00be44e802300ba4e2c011889d00ba1f84001803b000a0024017905126322ad45688aeb00d602347fe8637011e240c37c408d80020f3c61e8331094a3dea035c05d01ea4a143a0808280bb1f84000807f04860aec046402f80020e7c02e82510f3200ba02ec0870002) (q (ReplayFast.packedGroup 5 0x2274084400d90f20032004c0010026007c00480170026004400e803316cd00760098017003a008c00088fd00223134040803303aa1f6c5ab8ae917022e4c31c806f261233a40108b448047007400b8001002623f40c680e703562c0c001818d0002004c6268b5711fa039c5748b81140a04240ea808704ea2c6c1378245081a0d5200ec0170026008c000831f11fa31340408033003a2d5c5748b81174e18e4212822d25e9008e0098015800223f400a40178026005c000401d80121f6c000831f11fa219c02b8d2921ed006e002800107ea07f2009c0050002004c0848019831a00fc0a44013918a001400940118002004447e801b003a006200fc8fd003b1e4c403401b800223f41fa859b18890066008800111fa3cf400c8009002221dc00d801d003e2e045c58b451ede2d5a00fc0110032227400ec00100c223f410840198022006400dc001063e1e7c47e8c81077d006643b801915d22d5c05b8cfb155d00660008011002f23f43ed889d0421005610887f318fa090c6654013913a021c0e8401190ee0036002800b82122274043813a800b001c00083890009001e00280070016003400088eb100e00ac041400d800a001c43c80030002007c08588eb18563a2c4e4400b800a001c00088eb10460402003c00510f2001c0028001031a00fc0184007800e002c0048035000a003464480030002042c0c68877007e1d0c00888a1162100467b986391efe031c0088af300522bea008c63901e22fbc7b9901b00da00446578b5f04aa0112008c171062e034c1e88b12801b0334002400b90ea0012003c005231a0002002c001001200145c0800b07ea001c0068b570022480c29d80b1044e3c9400d40118012001c000800b07ea004401c8ffc802300140088acd16060ddc006800917321ddc5ab80070e26002c5c080010c723c942dc847d00262e4c11e8f871ef21ca40fd808304d6018c557811b06b1004e5c08b570e261cd402780248023001c000801300150036003800103b6002a003c00100160fd40048005001a480c058801116ae001c3e18cfd11810046000853b24060fd469580db178a453471780fd059a0b4c5328122801b00145cc8b8b0ed2000400583f500122c0c0088acd06ee00545ab800d002e2e4c003823d0f86289c46088330c6e0aec13481fb0e2a097200bc0050002002c00b8063155e002400a8b5717162c0c0088acd06ee2e645c08a0510f62d9c5f180ef17ee3cb40ef85dd214206fc1058d30802f0024002801516ae00445668b9900162e0400080b7168a164c1328aaf1b6a0fca006c009000a00545ab8b8b1606004456683771732002c5c08a050002) (ReplayFast.packedGroup 3 0x1e00044f98003000e00240008c4d000a04240c4813a80130004626801a800f000400183f5000e3ff40058038800f001c000800307ea07f4084813b00060024000800b023a01fc06488b104860b541ca90a9043601c465d400b8006001c00083f503fa0042003c0010006020400240038006000400c800b0007001c0098001000e31340038015000e00cc85a800d00060024452889d171628145748acd035a2d5c10686390b72007424783b1051e1c62009c00111fa0024615801318ad00360068001012a21e400b801d913a0d2a00bc0150019004e5e18c3c8023))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h64 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2813,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3935,Z849,Z849⟩,Z1529,Z2260⟩,⟨⟨(R u71 Z303 71),(R u123 Z3050 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z987,Z4004,Z987,Z987⟩,Z1696,Z2379⟩,⟨⟨Z504,Z3307,Z504,Z504⟩,⟨(R u71 Z1156 71),Z4075,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1833,Z2479⟩,⟨⟨(R u6 Z650 6),Z3633,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1395,Z4146,Z1395,Z1395⟩,Z2005,Z2676⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2841,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,(R Z3953 u32 32),Z882,Z882⟩,Z1564,(R u61 Z2279 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u61 (R u57 Z3124 57) 61),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1003,Z4023,Z1003,Z1003⟩,Z1727,Z2399⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3328,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1210,(R Z4092 u32 32),Z1210,Z1210⟩,(R (R Z1876 u5 5) u53 53),Z2579⟩,⟨⟨(R u7 Z691 7),Z3756,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1419,Z2045,Z2693⟩⟩,⟨⟨⟨Z141,Z2886,Z141,Z141⟩,⟨Z911,Z3972,Z911,Z911⟩,Z1586,Z2334⟩,⟨⟨Z437,(R (R Z3209 u122 122) u125 125),Z437,Z437⟩,⟨(R u6 Z1071 6),Z4040,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1757,Z2421⟩,⟨⟨Z569,Z3412,Z569,Z569⟩,⟨(R Z1316 u89 89),Z4110,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1921 6),(R u123 Z2625 123)⟩,⟨⟨(R u71 Z732 71),Z3898,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,Z2154,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2906,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3988,Z951,Z951⟩,Z1633,Z2359⟩,⟨⟨Z471,Z3257,Z471,Z471⟩,⟨Z1110,Z4057,Z1110,Z1110⟩,Z1795,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z610,Z3500,Z610,Z610⟩,⟨Z1356,Z4128,Z1356,Z1356⟩,Z1958,Z2654⟩,⟨⟨Z781,Z3916,Z781,Z781⟩,Z1509,(R u123 Z2202 123),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3940,Z856,Z856⟩,Z1533,Z2264⟩,⟨⟨(R u71 Z311 71),(R u123 Z3085 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z991,Z4010,Z991,Z991⟩,Z1704,Z2383⟩,⟨⟨Z512,Z3311,Z512,Z512⟩,⟨(R Z1184 u32 32),Z4079,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1839,Z2483⟩,⟨⟨(R u70 Z664 70),Z3642,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1405,Z4151,Z1405,Z1405⟩,Z2017,Z2680⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u117 Z2846 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z3957,Z892,Z892⟩,Z1569,Z2311⟩,⟨⟨(R u65 Z396 65),(R u61 Z3167 61),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1032,Z4028,Z1032,Z1032⟩,Z1736,Z2408⟩,⟨⟨Z554,Z3372,Z554,Z554⟩,⟨Z1269,(R Z4096 u32 32),Z1269,Z1269⟩,(R u117 Z1881 117),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3817,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1423,Z2054,Z2697⟩⟩,⟨⟨⟨Z164,Z2890,Z164,Z164⟩,⟨Z921,Z3976,Z921,Z921⟩,Z1617,Z2341⟩,⟨⟨Z448,(R u61 Z3226 61),Z448,Z448⟩,⟨(R u6 Z1077 6),Z4045,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1769,Z2427⟩,⟨⟨Z575,Z3424,Z575,Z575⟩,⟨(R (R Z1320 u89 89) u122 122),Z4114,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1926 u166 166),(R u123 Z2637 123)⟩,⟨⟨Z746,Z3903,Z746,Z746⟩,(R Z1478 u125 125),(R (R Z2164 u105 105) u122 122),Z2766⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2910,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z973 u148 148),Z3992,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1637,Z2363⟩,⟨⟨Z478,Z3293,Z478,Z478⟩,⟨(R u7 Z1127 7),Z4062,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,Z2464⟩,⟨⟨Z618,Z3545,Z618,Z618⟩,⟨(R u123 Z1368 123),Z4132,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u7 Z1977 7),Z2658⟩,⟨⟨Z789,Z3920,Z789,Z789⟩,Z1513,(R u123 Z2215 123),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u117 Z2833 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3945,Z866,Z866⟩,Z1547,Z2268⟩,⟨⟨Z315,Z3096,Z315,Z315⟩,⟨Z995,Z4014,Z995,Z995⟩,Z1715,Z2387⟩,⟨⟨Z524,Z3316,Z524,Z524⟩,⟨Z1193,Z4083,Z1193,Z1193⟩,Z1845,Z2487⟩,⟨⟨(R u70 Z673 70),Z3665,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1409,Z4156,Z1409,Z1409⟩,Z2025,Z2685⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3961,Z898,Z898⟩,Z1573,(R Z2326 u125 125)⟩,⟨⟨Z421,Z3198,Z421,Z421⟩,⟨(R u117 Z1039 117),Z4032,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1744,Z2412⟩,⟨⟨Z560,Z3378,Z560,Z560⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),(R Z4101 u32 32),(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,Z1889,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3854,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,Z2062,(R u117 Z2730 117)⟩⟩,⟨⟨⟨Z190,Z2895,Z190,Z190⟩,⟨Z929,Z3980,Z929,Z929⟩,Z1621,Z2346⟩,⟨⟨Z454,(R u123 Z3242 123),Z454,Z454⟩,⟨(R u70 Z1093 70),Z4049,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1777,Z2434⟩,⟨⟨Z579,Z3449,Z579,Z579⟩,⟨Z1328,Z4119,Z1328,Z1328⟩,(R u70 Z1941 70),(R Z2643 u113 113)⟩,⟨⟨Z766,Z3908,Z766,Z766⟩,Z1486,(R (R Z2168 u105 105) u122 122),Z2771⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u123 (R u121 Z3028 121) 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z3996,Z978,Z978⟩,(R u1 Z1644 1),Z2368⟩,⟨⟨Z486,Z3299,Z486,Z486⟩,⟨(R u71 Z1142 71),Z4066,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1824 u44 44) u164 164),Z2468⟩,⟨⟨(R Z627 u69 69),Z3551,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1378,Z4137,Z1378,Z1378⟩,(R u71 Z1993 71),Z2662⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3925,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1518,Z2251,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3949,Z875,Z875⟩,(R Z1558 u32 32),Z2273⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u61 (R u57 Z3111 57) 61),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z999,Z4018,Z999,Z999⟩,Z1721,Z2392⟩,⟨⟨Z528,Z3320,Z528,Z528⟩,⟨Z1200,Z4088,Z1200,Z1200⟩,Z1849,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨(R u70 Z679 70),Z3745,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1415,Z4164,Z1415,Z1415⟩,Z2038,Z2689⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2880 u64 64) u184 184),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z903,Z3966,Z903,Z903⟩,Z1582,Z2330⟩,⟨⟨Z428,(R (R Z3205 u122 122) u125 125),Z428,Z428⟩,⟨(R u117 Z1048 117),Z4036,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1749,Z2416⟩,⟨⟨Z565,Z3385,Z565,Z565⟩,⟨Z1306,Z4105,Z1306,Z1306⟩,(R Z1900 u69 69),(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u71 Z726 71),Z3871,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u61 Z1443 61),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2899,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z945,Z3984,Z945,Z945⟩,Z1627,Z2353⟩,⟨⟨Z463,Z3247,Z463,Z463⟩,⟨(R u70 Z1100 70),Z4053,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,Z2444⟩,⟨⟨(R Z601 u5 5),Z3472,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),Z4123,(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R Z1346 u25 25) u59 59) u155 155)⟩,(R u70 Z1949 70),Z2650⟩,⟨⟨Z772,Z3912,Z772,Z772⟩,Z1500,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u123 (R u121 Z3038 121) 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z982,Z4000,Z982,Z982⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨Z495,Z3303,Z495,Z495⟩,⟨(R u71 Z1150 71),Z4070,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1828,Z2473⟩,⟨⟨Z633,Z3610,Z633,Z633⟩,⟨Z1385,Z4141,Z1385,Z1385⟩,(R u71 Z2000 71),Z2666⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3931,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1523,Z2255,Z2805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2814,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z850,Z3936,Z850,Z850⟩,Z1530,Z2261⟩,⟨⟨(R u71 Z308 71),Z3052,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z988,Z4007,Z988,Z988⟩,Z1698,Z2380⟩,⟨⟨Z506,Z3308,Z506,Z506⟩,⟨Z1158,Z4076,Z1158,Z1158⟩,Z1836,Z2480⟩,⟨⟨(R u6 Z651 6),Z3635,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1402,Z4147,Z1402,Z1402⟩,Z2011,Z2677⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u117 Z2843 117),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,(R Z3954 u32 32),Z884,Z884⟩,Z1565,(R (R Z2298 u41 41) u173 173)⟩,⟨⟨Z368,(R u61 (R Z3129 u53 53) 61),Z368,Z368⟩,⟨Z1004,Z4024,Z1004,Z1004⟩,Z1730,Z2401⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3351,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1212,(R Z4093 u32 32),Z1212,Z1212⟩,(R (R Z1878 u5 5) u53 53),Z2580⟩,⟨⟨(R u7 Z694 7),Z3757,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1420,Z2048,Z2694⟩⟩,⟨⟨⟨Z161,Z2887,Z161,Z161⟩,⟨Z913,Z3973,Z913,Z913⟩,Z1614,Z2335⟩,⟨⟨Z440,(R Z3210 u122 122),Z440,Z440⟩,⟨(R u6 Z1073 6),Z4041,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1760,Z2422⟩,⟨⟨Z570,Z3413,Z570,Z570⟩,⟨(R (R Z1317 u89 89) u122 122),Z4111,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1923 6),(R u123 Z2628 123)⟩,⟨⟨Z735,Z3900,Z735,Z735⟩,Z1468,Z2156,Z2753⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2907,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,(R Z3989 u32 32),Z952,Z952⟩,Z1634,Z2360⟩,⟨⟨Z472,(R Z3261 u125 125),Z472,Z472⟩,⟨(R u7 Z1116 7),Z4059,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1796,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z612,Z3501,Z612,Z612⟩,⟨Z1365,Z4129,Z1365,Z1365⟩,(R u7 Z1965 7),Z2655⟩,⟨⟨Z784,Z3917,Z784,Z784⟩,Z1510,(R u123 Z2206 123),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2829 u53 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3941,Z858,Z858⟩,Z1534,Z2265⟩,⟨⟨(R u71 Z312 71),(R u123 Z3086 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z4011,Z992,Z992⟩,Z1705,Z2384⟩,⟨⟨Z513,Z3312,Z513,Z513⟩,⟨(R Z1187 u32 32),Z4080,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1840,Z2484⟩,⟨⟨(R u70 Z667 70),Z3644,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1406,Z4152,Z1406,Z1406⟩,Z2019,Z2681⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u117 Z2847 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z3958,Z894,Z894⟩,Z1570,Z2317⟩,⟨⟨(R u65 Z399 65),(R u61 Z3168 61),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u117 Z1034 117),Z4029,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1741,Z2409⟩,⟨⟨Z555,Z3373,Z555,Z555⟩,⟨Z1280,(R Z4098 u32 32),Z1280,Z1280⟩,Z1883,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3823,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1424,Z2059,Z2698⟩⟩,⟨⟨⟨Z187,Z2891,Z187,Z187⟩,⟨Z925,Z3977,Z925,Z925⟩,Z1618,Z2342⟩,⟨⟨Z450,(R u61 Z3227 61),Z450,Z450⟩,⟨(R u70 Z1086 70),Z4046,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1773,Z2430⟩,⟨⟨Z576,Z3425,Z576,Z576⟩,⟨(R Z1321 u122 122),Z4115,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1935 70),(R u123 Z2638 123)⟩,⟨⟨Z752,Z3904,Z752,Z752⟩,(R (R Z1479 u89 89) u125 125),(R Z2165 u105 105),Z2767⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2911,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z975 u148 148),Z3993,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1638,Z2365⟩,⟨⟨Z480,Z3294,Z480,Z480⟩,⟨(R u7 Z1129 7),Z4063,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1812,Z2465⟩,⟨⟨Z619,Z3546,Z619,Z619⟩,⟨(R Z1369 u89 89),Z4133,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u7 Z1978 7),Z2659⟩,⟨⟨Z790,Z3921,Z790,Z790⟩,Z1514,(R u123 Z2216 123),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u117 Z2834 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3946,Z868,Z868⟩,Z1552,Z2269⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3097,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z996,Z4015,Z996,Z996⟩,Z1716,Z2388⟩,⟨⟨Z525,Z3317,Z525,Z525⟩,⟨Z1194,Z4084,Z1194,Z1194⟩,Z1846,Z2541⟩,⟨⟨(R u70 Z674 70),Z3670,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1412,Z4157,Z1412,Z1412⟩,Z2028,Z2686⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2863,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z3962,Z899,Z899⟩,Z1575,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z424,Z3199,Z424,Z424⟩,⟨Z1041,Z4033,Z1041,Z1041⟩,Z1745,Z2413⟩,⟨⟨Z562,Z3380,Z562,Z562⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z4102,(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,(R u117 Z1890 117),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3865,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1431,Z2063,(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2896,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3981,Z931,Z931⟩,Z1622,Z2348⟩,⟨⟨Z457,(R u123 Z3243 123),Z457,Z457⟩,⟨(R u70 Z1095 70),(R Z4050 u32 32),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1778,Z2435⟩,⟨⟨Z580,Z3469,Z580,Z580⟩,⟨Z1339,Z4120,Z1339,Z1339⟩,(R u70 Z1944 70),Z2647⟩,⟨⟨Z768,Z3909,Z768,Z768⟩,Z1487,(R Z2169 u122 122),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u123 (R u121 Z3029 121) 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z3997,Z979,Z979⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2369⟩,⟨⟨Z487,Z3300,Z487,Z487⟩,⟨(R u71 Z1144 71),Z4067,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1825 u44 44) u164 164),Z2470⟩,⟨⟨(R Z628 u69 69),Z3602,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1379,Z4138,Z1379,Z1379⟩,(R u71 Z1994 71),Z2663⟩,⟨⟨(R u65 Z821 65),Z3926,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,Z2252,Z2794⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2838,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3950,Z876,Z876⟩,Z1561,Z2274⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u61 (R u57 Z3112 57) 61),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1000,(R Z4019 u32 32),Z1000,Z1000⟩,Z1722,Z2393⟩,⟨⟨Z529,Z3321,Z529,Z529⟩,⟨Z1202,Z4089,Z1202,Z1202⟩,Z1850,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z682,Z3746,Z682,Z682⟩,⟨Z1416,Z4165,Z1416,Z1416⟩,Z2039,Z2690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2881 u64 64) u184 184),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3967,Z905,Z905⟩,Z1583,Z2331⟩,⟨⟨Z431,(R (R Z3206 u122 122) u125 125),Z431,Z431⟩,⟨(R Z1051 u69 69),Z4037,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1751,Z2418⟩,⟨⟨Z566,Z3386,Z566,Z566⟩,⟨Z1307,Z4106,Z1307,Z1307⟩,Z1905,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z3872,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1449 u25 25) u157 157),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u117 (R Z2749 u113 113) 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2902,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z947,Z3985,Z947,Z947⟩,Z1628,Z2356⟩,⟨⟨Z466,(R u123 Z3254 123),Z466,Z466⟩,⟨(R u70 Z1102 70),Z4054,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1786,Z2450⟩,⟨⟨(R Z604 u5 5),Z3488,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4124,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u70 Z1950 70),Z2651⟩,⟨⟨Z775,(R Z3913 u32 32),Z775,Z775⟩,(R Z1502 u32 32),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u123 (R u121 Z3039 121) 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,Z4001,Z984,Z984⟩,(R (R Z1687 u105 105) u113 113),Z2376⟩,⟨⟨Z496,Z3304,Z496,Z496⟩,⟨(R u71 Z1152 71),Z4071,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1830,Z2475⟩,⟨⟨(R u6 Z644 6),Z3611,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1389,Z4143,Z1389,Z1389⟩,(R u71 Z2002 71),Z2667⟩,⟨⟨Z845,Z3932,Z845,Z845⟩,Z1525,Z2256,Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2815,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z852,Z3937,Z852,Z852⟩,Z1531,Z2262⟩,⟨⟨(R u71 Z309 71),(R u123 Z3083 123),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z989,Z4008,Z989,Z989⟩,Z1699,Z2381⟩,⟨⟨Z507,Z3309,Z507,Z507⟩,⟨Z1163,(R Z4077 u32 32),Z1163,Z1163⟩,Z1837,Z2481⟩,⟨⟨(R u6 Z653 6),Z3639,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1403,Z4149,Z1403,Z1403⟩,Z2013,Z2678⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u117 Z2844 117),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3955,Z886,Z886⟩,Z1566,Z2304⟩,⟨⟨(R u1 Z370 1),Z3158,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1015,Z4025,Z1015,Z1015⟩,Z1731,Z2404⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3352,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1213,(R Z4094 u32 32),Z1213,Z1213⟩,Z1879,Z2583⟩,⟨⟨(R u7 Z695 7),Z3810,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1421,Z2049,Z2695⟩⟩,⟨⟨⟨Z162,Z2888,Z162,Z162⟩,⟨Z916,Z3974,Z916,Z916⟩,Z1615,Z2336⟩,⟨⟨Z442,Z3211,Z442,Z442⟩,⟨(R u6 Z1074 6),Z4042,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1763,Z2424⟩,⟨⟨Z573,Z3415,Z573,Z573⟩,⟨(R (R Z1318 u89 89) u122 122),Z4112,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1924 6),(R u123 Z2629 123)⟩,⟨⟨Z739,Z3901,Z739,Z739⟩,(R (R Z1476 u89 89) u125 125),Z2158,Z2764⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2908,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,(R Z3990 u32 32),Z954,Z954⟩,Z1635,Z2361⟩,⟨⟨Z474,Z3291,Z474,Z474⟩,⟨(R u7 Z1118 7),Z4060,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1797,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z613,Z3505,Z613,Z613⟩,⟨(R u123 Z1366 123),Z4130,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u7 Z1967 7),Z2656⟩,⟨⟨Z786,Z3918,Z786,Z786⟩,Z1511,(R u123 Z2213 123),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2830 u53 53),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3942,Z860,Z860⟩,Z1545,Z2266⟩,⟨⟨(R u71 Z313 71),(R u123 Z3087 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z993,Z4012,Z993,Z993⟩,Z1707,Z2385⟩,⟨⟨Z521,Z3313,Z521,Z521⟩,⟨Z1190,Z4081,Z1190,Z1190⟩,Z1841,Z2485⟩,⟨⟨(R u70 Z668 70),Z3645,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1407,Z4154,Z1407,Z1407⟩,Z2022,Z2683⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2857,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z3959,Z895,Z895⟩,Z1571,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3178,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1035,Z4030,Z1035,Z1035⟩,Z1742,Z2410⟩,⟨⟨Z557,Z3375,Z557,Z557⟩,⟨Z1283,(R Z4099 u32 32),Z1283,Z1283⟩,(R u117 Z1884 117),(R Z2590 u113 113)⟩,⟨⟨(R Z709 u143 143),Z3824,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1425,Z2060,Z2699⟩⟩,⟨⟨⟨Z188,Z2892,Z188,Z188⟩,⟨Z926,Z3978,Z926,Z926⟩,Z1619,Z2343⟩,⟨⟨Z451,Z3231,Z451,Z451⟩,⟨(R u70 Z1089 70),Z4047,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1774,Z2432⟩,⟨⟨Z577,Z3427,Z577,Z577⟩,⟨Z1322,Z4116,Z1322,Z1322⟩,(R u70 Z1938 70),Z2639⟩,⟨⟨(R Z760 u32 32),Z3906,(R Z760 u32 32),(R Z760 u32 32)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2166 u105 105) u122 122),Z2768⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 (R u121 Z3026 121) 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z976 u148 148),Z3994,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1639,Z2366⟩,⟨⟨Z481,Z3297,Z481,Z481⟩,⟨(R u7 Z1130 7),(R Z4064 u32 32),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1820 u44 44) u164 164),Z2466⟩,⟨⟨Z622,Z3547,Z622,Z622⟩,⟨Z1375,Z4134,Z1375,Z1375⟩,(R u71 Z1988 71),Z2660⟩,⟨⟨Z792,Z3922,Z792,Z792⟩,Z1516,(R Z2218 u105 105),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u117 Z2835 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z3947,Z872,Z872⟩,Z1553,Z2270⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3104 u122 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z997,Z4016,Z997,Z997⟩,Z1718,Z2389⟩,⟨⟨Z526,Z3318,Z526,Z526⟩,⟨Z1196,Z4086,Z1196,Z1196⟩,Z1847,Z2560⟩,⟨⟨(R u70 Z676 70),Z3689,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1413,Z4162,Z1413,Z1413⟩,Z2033,Z2687⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2869,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z900,Z3964,Z900,Z900⟩,Z1576,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z425,Z3200,Z425,Z425⟩,⟨(R u117 Z1043 117),Z4034,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1746,Z2414⟩,⟨⟨Z563,Z3382,Z563,Z563⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),Z4103,(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩,(R u117 Z1892 117),Z2594⟩,⟨⟨(R u71 Z721 71),Z3866,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u61 Z1432 61),Z2117,(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2897,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z933,Z3982,Z933,Z933⟩,Z1623,Z2351⟩,⟨⟨Z459,(R u123 Z3244 123),Z459,Z459⟩,⟨(R u70 Z1097 70),Z4051,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1780,Z2437⟩,⟨⟨Z586,Z3470,Z586,Z586⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z4121,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z1344 u25 25) u59 59) u155 155)⟩,(R u70 Z1946 70),Z2648⟩,⟨⟨Z769,Z3910,Z769,Z769⟩,Z1488,Z2170,(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u123 (R u121 Z3036 121) 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z980,Z3998,Z980,Z980⟩,(R u65 Z1670 65),Z2371⟩,⟨⟨Z490,Z3301,Z490,Z490⟩,⟨(R u71 Z1146 71),Z4068,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1826,Z2471⟩,⟨⟨(R Z630 u69 69),Z3603,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1383,Z4139,Z1383,Z1383⟩,(R u71 Z1997 71),Z2664⟩,⟨⟨(R u65 Z824 65),Z3927,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,Z2253,Z2796⟩⟩⟩,⟨⟨⟨⟨Z35,Z2839,Z35,Z35⟩,⟨Z878,Z3951,Z878,Z878⟩,Z1562,Z2275⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u61 (R u57 Z3117 57) 61),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1001,Z4021,Z1001,Z1001⟩,Z1724,Z2394⟩,⟨⟨Z532,Z3323,Z532,Z532⟩,⟨Z1204,(R Z4090 u32 32),Z1204,Z1204⟩,Z1851,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z686,Z3749,Z686,Z686⟩,⟨Z1417,Z4166,Z1417,Z1417⟩,Z2042,Z2691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2884 u64 64) u184 184),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,Z3968,Z907,Z907⟩,Z1584,Z2332⟩,⟨⟨Z433,(R (R Z3207 u122 122) u125 125),Z433,Z433⟩,⟨Z1057,Z4038,Z1057,Z1057⟩,Z1752,Z2419⟩,⟨⟨Z567,Z3388,Z567,Z567⟩,⟨Z1309,Z4107,Z1309,Z1309⟩,(R u6 Z1918 6),(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),Z3896,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2903,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z949,Z3986,Z949,Z949⟩,Z1629,Z2357⟩,⟨⟨Z468,(R u123 Z3255 123),Z468,Z468⟩,⟨(R u70 Z1103 70),Z4055,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1789,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z607,Z3491,Z607,Z607⟩,⟨Z1354,Z4125,Z1354,Z1354⟩,(R u70 Z1951 70),Z2652⟩,⟨⟨Z777,(R Z3914 u32 32),Z777,Z777⟩,(R Z1505 u32 32),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u123 (R u121 Z3040 121) 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z985,Z4002,Z985,Z985⟩,Z1693,Z2377⟩,⟨⟨Z501,Z3305,Z501,Z501⟩,⟨(R u71 Z1153 71),Z4073,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1831,Z2476⟩,⟨⟨(R u6 Z647 6),Z3613,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1390,Z4144,Z1390,Z1390⟩,(R u71 Z2003 71),Z2674⟩,⟨⟨Z846,Z3933,Z846,Z846⟩,Z1526,Z2257,Z2811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3938,Z854,Z854⟩,Z1532,Z2263⟩,⟨⟨(R u71 Z310 71),(R u123 Z3084 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z990,Z4009,Z990,Z990⟩,Z1701,Z2382⟩,⟨⟨Z510,Z3310,Z510,Z510⟩,⟨Z1170,Z4078,Z1170,Z1170⟩,Z1838,Z2482⟩,⟨⟨(R u70 Z661 70),Z3641,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1404,Z4150,Z1404,Z1404⟩,Z2016,Z2679⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u117 Z2845 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3956,Z889,Z889⟩,Z1567,Z2306⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R u61 Z3166 61),(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4026,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1733,Z2406⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3353,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1214,(R Z4095 u32 32),Z1214,Z1214⟩,Z1880,Z2586⟩,⟨⟨(R u7 Z703 7),Z3816,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1422,Z2051,Z2696⟩⟩,⟨⟨⟨Z163,Z2889,Z163,Z163⟩,⟨Z919,Z3975,Z919,Z919⟩,Z1616,Z2340⟩,⟨⟨Z443,(R u61 Z3225 61),Z443,Z443⟩,⟨(R u6 Z1076 6),Z4044,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1768,Z2425⟩,⟨⟨Z574,Z3417,Z574,Z574⟩,⟨(R (R Z1319 u89 89) u122 122),Z4113,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1925 6),Z2630⟩,⟨⟨Z743,Z3902,Z743,Z743⟩,(R (R Z1477 u89 89) u125 125),Z2161,Z2765⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2909,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z3991,Z963,Z963⟩,Z1636,Z2362⟩,⟨⟨Z477,Z3292,Z477,Z477⟩,⟨(R u7 Z1120 7),Z4061,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1798,Z2462⟩,⟨⟨Z616,Z3524,Z616,Z616⟩,⟨(R u123 Z1367 123),Z4131,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u7 Z1976 7),Z2657⟩,⟨⟨Z787,Z3919,Z787,Z787⟩,Z1512,Z2214,(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2832 u53 53),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3944,Z863,Z863⟩,Z1546,Z2267⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3095,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z994,Z4013,Z994,Z994⟩,Z1710,Z2386⟩,⟨⟨Z522,Z3315,Z522,Z522⟩,⟨Z1191,Z4082,Z1191,Z1191⟩,Z1842,Z2486⟩,⟨⟨(R u70 Z670 70),Z3651,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1408,Z4155,Z1408,Z1408⟩,Z2023,Z2684⟩⟩,⟨⟨⟨Z88,Z2859,Z88,Z88⟩,⟨Z896,Z3960,Z896,Z896⟩,Z1572,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u117 Z1037 117),Z4031,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1743,Z2411⟩,⟨⟨Z558,Z3376,Z558,Z558⟩,⟨Z1286,(R Z4100 u32 32),Z1286,Z1286⟩,(R u117 Z1886 117),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3825,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1426,Z2061,(R u117 Z2729 117)⟩⟩,⟨⟨⟨Z189,Z2893,Z189,Z189⟩,⟨Z928,Z3979,Z928,Z928⟩,Z1620,Z2345⟩,⟨⟨Z453,(R (R (R Z3236 u59 59) u64 64) u191 191),Z453,Z453⟩,⟨(R u70 Z1091 70),Z4048,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1775,Z2433⟩,⟨⟨Z578,Z3441,Z578,Z578⟩,⟨Z1327,Z4117,Z1327,Z1327⟩,(R u70 Z1940 70),(R u123 Z2640 123)⟩,⟨⟨(R Z763 u32 32),Z3907,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1481,(R (R Z2167 u105 105) u122 122),Z2770⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u123 (R u121 Z3027 121) 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z977 u148 148),Z3995,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1640,Z2367⟩,⟨⟨Z484,Z3298,Z484,Z484⟩,⟨(R u71 Z1139 71),Z4065,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1823 u44 44) u164 164),Z2467⟩,⟨⟨Z625,Z3550,Z625,Z625⟩,⟨Z1377,Z4136,Z1377,Z1377⟩,(R u71 Z1991 71),Z2661⟩,⟨⟨(R u1 Z795 1),Z3924,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,Z2250,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u117 Z2836 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3948,Z873,Z873⟩,(R Z1555 u32 32),Z2272⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u61 (R u57 Z3106 57) 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z998,Z4017,Z998,Z998⟩,Z1720,Z2390⟩,⟨⟨Z527,Z3319,Z527,Z527⟩,⟨Z1198,Z4087,Z1198,Z1198⟩,Z1848,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨(R u70 Z677 70),Z3696,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1414,Z4163,Z1414,Z1414⟩,Z2034,Z2688⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z3965,Z902,Z902⟩,Z1581,Z2329⟩,⟨⟨Z427,Z3204,Z427,Z427⟩,⟨(R u117 Z1045 117),(R Z4035 u32 32),(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1748,Z2415⟩,⟨⟨Z564,Z3384,Z564,Z564⟩,⟨(R (R Z1295 u58 58) u154 154),Z4104,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u117 Z1895 117),Z2613⟩,⟨⟨(R u71 Z723 71),Z3868,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u61 Z1437 61),Z2135,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2898,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,Z3983,Z937,Z937⟩,Z1626,Z2352⟩,⟨⟨Z460,Z3245,Z460,Z460⟩,⟨(R u70 Z1099 70),Z4052,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1783,Z2439⟩,⟨⟨Z592,Z3471,Z592,Z592⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),Z4122,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R Z1345 u25 25) u59 59) u155 155)⟩,(R u70 Z1947 70),Z2649⟩,⟨⟨Z771,Z3911,Z771,Z771⟩,Z1499,Z2188,(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u123 (R u121 Z3037 121) 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z3999,Z981,Z981⟩,(R u65 Z1673 65),Z2372⟩,⟨⟨Z493,Z3302,Z493,Z493⟩,⟨(R u71 Z1148 71),Z4069,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1827,Z2472⟩,⟨⟨(R Z631 u69 69),Z3608,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1384,Z4140,Z1384,Z1384⟩,(R u71 Z1999 71),Z2665⟩,⟨⟨(R u65 Z830 65),Z3928,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,Z2254,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2840,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3952,Z880,Z880⟩,Z1563,Z2276⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u61 (R u57 Z3118 57) 61),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1002,Z4022,Z1002,Z1002⟩,Z1725,Z2395⟩,⟨⟨Z538,Z3327,Z538,Z538⟩,⟨Z1207,(R Z4091 u32 32),Z1207,Z1207⟩,Z1852,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z688 7),Z3752,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1418,Z4167,Z1418,Z1418⟩,Z2043,Z2692⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2885 u64 64) u184 184),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,Z3971,Z909,Z909⟩,Z1585,Z2333⟩,⟨⟨Z434,(R Z3208 u125 125),Z434,Z434⟩,⟨(R u6 Z1069 6),Z4039,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1754,Z2420⟩,⟨⟨Z568,Z3390,Z568,Z568⟩,⟨Z1312,Z4109,Z1312,Z1312⟩,(R u6 Z1920 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z730 71),Z3897,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2904,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z950,Z3987,Z950,Z950⟩,Z1631,Z2358⟩,⟨⟨Z469,(R u123 Z3256 123),Z469,Z469⟩,⟨Z1105,Z4056,Z1105,Z1105⟩,Z1794,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z609,Z3498,Z609,Z609⟩,⟨(R u123 Z1355 123),Z4126,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z1952,Z2653⟩,⟨⟨Z778,Z3915,Z778,Z778⟩,Z1508,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u123 (R u121 Z3041 121) 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z986,Z4003,Z986,Z986⟩,Z1695,Z2378⟩,⟨⟨Z503,Z3306,Z503,Z503⟩,⟨(R u71 Z1155 71),Z4074,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1832,Z2478⟩,⟨⟨(R u6 Z648 6),Z3632,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1391,Z4145,Z1391,Z1391⟩,(R u71 Z2004 71),Z2675⟩,⟨⟨Z847,Z3934,Z847,Z847⟩,Z1528,Z2258,Z2812⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
