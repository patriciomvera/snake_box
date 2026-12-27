import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2469668 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3293449) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 15302008932) (lf 30239724216359) (lf 30239724216359)) (lf 4094042145) (lf 129757943210148)) (node (node (lf 1695889) (lf 3473719) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 117660227125306) (lf 11879686315) (lf 11879686315)) (lf 1044949476249731208) (lf 59930565173291)) (node (node (lf 1253401) (lf 3178861) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 114912858317001) (lf 69826572574767)) (node (node (lf 4228112407) (lf 15301640197) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 14832853149) (lf 8121032761))) (node (node (node (lf 565253) (lf 3162391) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 102264782405656) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 131407143297191)) (node (node (lf 1712273) (lf 3195205) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 138551887888456) (lf 3154468903) (lf 3154468903)) (lf 129207314768067) (lf 1941613)) (node (node (lf 828750302635262088) (lf 3391859) (lf 828750302635262088) (lf 828750302635262088)) (lf 12819308727) (lf 1802388) (lf 140203773485287)) (node (node (lf 2214846489) (lf 1187975) (lf 2214846489) (lf 2214846489)) (lf 4094074925) (lf 69825364451359) (lf 68727731888189))) (node (node (node (lf 79791760533807327459983364) (lf 3309861) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521225897) (lf 119858042454056) (lf 128105521225897) (lf 128105521225897)) (lf 56629748359235) (lf 66527500738633)) (node (node (lf 29139004465171) (lf 3359063) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 139652607492186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432133) (lf 110016382146554406048989228)) (node (node (lf 120407194820755) (lf 3441021) (lf 120407194820755) (lf 120407194820755)) (lf 8120639541) (lf 5839069209) (lf 13577312605488510795824)) (node (node (lf 11476983971) (lf 14630838362) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913260) (lf 140202699612319) (lf 1720444884026638398))) (node (node (node (lf 1679505) (lf 3178801) (lf 1679505) (lf 1679505)) (node (lf 129204361715875) (lf 131953475846196) (lf 129204361715875) (lf 129204361715875)) (lf 8486466157489704943750) (lf 128108608430249)) (node (node (lf 47830836387863) (lf 3375461) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 136355548954736) (lf 3691421747) (lf 3691421747)) (lf 7449862223) (lf 139104127590605)) (node (node (lf 10805813403) (lf 10200743941) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 122610379350171) (lf 811091)) (node (node (lf 125905424130211) (lf 10201735192) (lf 125905424130211) (lf 125905424130211)) (lf 69823216672815) (lf 6913024035) (lf 139654890193136)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260685) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137507) (lf 15704662122) (lf 56628540137507) (lf 56628540137507)) (lf 1441184869865881632) (lf 1892455)) (node (node (lf 1433759) (lf 3440955) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 128655343566906) (lf 11879686309) (lf 11879686309)) (lf 58829979639883) (lf 109412288176133265261609002)) (node (node (lf 2214797335) (lf 3162479) (lf 2214797335) (lf 2214797335)) (lf 103366442524836) (lf 16174948557) (lf 69826438324303)) (node (node (lf 10805829787) (lf 15704342533) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 1810637) (lf 16712016057))) (node (node (node (lf 1613957) (lf 3195163) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 125354526933016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11953832472922519257092) (lf 66527500755045)) (node (node (lf 3422724115) (lf 3211591) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 126458199326806) (lf 7449468967) (lf 7449468967)) (lf 5436448843) (lf 62129722712109)) (node (node (lf 50031738724379) (lf 3252619) (lf 50031738724379) (lf 50031738724379)) (lf 3825655861) (lf 1761367) (lf 140203773485231)) (node (node (lf 10805813401) (lf 11275395112) (lf 10805813401) (lf 10805813401)) (lf 8389107741) (lf 14967070935) (lf 1711436586065559612))) (node (node (node (lf 7379454313395251101828) (lf 3309863) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118005452542083208) (lf 131952670539816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687948871) (lf 66528037642281)) (node (node (lf 99516071190675) (lf 3490135) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703017) (lf 136354743648356) (lf 3288703017) (lf 3288703017)) (lf 15906611405) (lf 132507057873101)) (node (node (lf 981871590655615122) (lf 3383707) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825541145) (lf 1794139) (lf 132507192074417)) (node (node (lf 55528088969251) (lf 15436144742) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 1827025) (lf 17114718431))) (node (node (node (lf 918828892453732484) (lf 3162419) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 102266795671606) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5436416069) (lf 136904835899593)) (node (node (lf 47832447049751) (lf 3539301) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959873587) (lf 139654620758136) (lf 3959873587) (lf 3959873587)) (lf 16040730831) (lf 8855504637150434525356)) (node (node (lf 12684894365) (lf 12080021509) (lf 12684894365) (lf 12684894365)) (lf 1116994424628641944) (lf 999920078253801626) (lf 2089209)) (node (node (lf 99517413531813) (lf 12080783412) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309471) (lf 59930430972003) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 3211535) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 16644186232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5570601027) (lf 13208364209916567371846)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 15906218149) (lf 139650460008506) (lf 15906218149) (lf 15906218149)) (lf 113813212455107) (lf 131407546245323)) (node (node (lf 3825410069) (lf 3342703) (lf 3825410069) (lf 3825410069)) (lf 846777897163456660) (lf 5839151171) (lf 110620845065368920025317422)) (node (node (lf 12819095707) (lf 16643981317) (lf 12819095707) (lf 12819095707)) (lf 4094124085) (lf 16980353181) (lf 8389615675))) (node (node (node (lf 319495) (lf 3522847) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 136349643374616) (lf 57727649128485) (lf 57727649128485)) (lf 125907840311491) (lf 62129454243913)) (node (node (lf 3422773267) (lf 3162443) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 138552827412566) (lf 12819243183) (lf 12819243183)) (lf 5436448837) (lf 68726792478765)) (node (node (lf 10404224882845128286226) (lf 3449251) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825655849) (lf 52232641470535) (lf 9372022478413690945710)) (node (node (lf 2885984291) (lf 12214919222) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 14967038159) (lf 16980484285))) (node (node (node (lf 368645) (lf 3457321) (lf 368645) (lf 368645)) (node (lf 10994520702001000833058) (lf 100067638165556) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118210990497987) (lf 132506789404901)) (node (node (lf 99516339658901) (lf 3490139) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494582086001678942224) (lf 131956831289446) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436465223) (lf 130307900350637)) (node (node (lf 1946378261) (lf 3506559) (lf 1946378261) (lf 1946378261)) (lf 101717107974313) (lf 51133398278219) (lf 16175177937)) (node (node (lf 55528357437477) (lf 16107233392) (lf 55528357437477) (lf 55528357437477)) (lf 4228309039) (lf 1712289) (lf 17114833145))) (node (node (node (lf 253959) (lf 3375413) (lf 253959) (lf 253959)) (node (lf 4094009387) (lf 125356540198966) (lf 4094009387) (lf 4094009387)) (lf 128107132035269) (lf 132506789159081)) (node (node (lf 100615582834835) (lf 3457383) (lf 100615582834835) (lf 100615582834835)) (lf 92484965266054652776169490) (lf 14966972615) (lf 62129856929895)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94902964506261946789871642) (lf 1810525) (lf 2089191)) (node (node (lf 6641602578041397330052) (lf 12483436602) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551833759) (lf 13134568226422340206628) (lf 3326211)))) (node (node (node (node (lf 1089541) (lf 3326223) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 17046839422) (lf 100617059377319) (lf 100617059377319)) (lf 13356277955) (lf 13208364209366475784230)) (node (node (lf 663569) (lf 3473729) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 126457259802696) (lf 3288719403) (lf 3288719403)) (lf 129206375243971) (lf 130857723322538)) (node (node (lf 720660063086346376) (lf 3457393) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579666835947558) (lf 12470404365078690807826) (lf 132507192090831)) (node (node (lf 14966841503) (lf 17046683653) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 52232909938767) (lf 8255266907))) (node (node (node (lf 1368199) (lf 3293473) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 100066832859176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15369576645) (lf 57731273269289)) (node (node (lf 10403111059) (lf 3178833) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (lf 7315628109) (lf 68727060930637)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136297) (lf 12617996332616565440534) (lf 62129856946225)) (node (node (lf 3422871587) (lf 13422878792) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 17114587295) (lf 69826438225983))) (node (node (node (lf 630829) (lf 3244331) (lf 630829) (lf 630829)) (node (lf 102815948431523) (lf 119858847760436) (lf 102815948431523) (lf 102815948431523)) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 6641530511650192507012) (lf 3277151) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030833321) (lf 131957099724906) (lf 132503030833321) (lf 132503030833321)) (lf 6375989323) (lf 132507057823949)) (node (node (lf 6241394717) (lf 1089543) (lf 6241394717) (lf 6241394717)) (lf 136901614297257) (lf 104576584825608357357961290) (lf 16174948529)) (node (node (lf 88255274378863047984037892) (lf 16912539772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341855) (lf 6778806339) (lf 2089201))) (node (node (node (lf 647199) (lf 3522869) (lf 647199) (lf 647199)) (node (lf 7315267629) (lf 136351656640566) (lf 7315267629) (lf 7315267629)) (lf 936859236700815496) (lf 9150634525732254580904)) (node (node (lf 6715326495144419672198) (lf 3359083) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33538930286629) (lf 62127843434573) (lf 69826572574823)) (node (node (lf 4228128799) (lf 14362001413) (lf 4228128799) (lf 4228128799)) (lf 94905178115550791936065562) (lf 1567320846287601692) (lf 1892535)) (node (node (lf 8412526040113757855876) (lf 14362484822) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1144019321196232862) (lf 130307766132933) (lf 3482023))))) (node (node (node (node (node (lf 286739) (lf 3178765) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 15435874321) (lf 56628003282983) (lf 56628003282983)) (lf 1441185969646010416) (lf 127558718357668)) (node (node (lf 1302663) (lf 3522871) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 119859250413626) (lf 11611234469) (lf 11611234469)) (lf 1663051) (lf 61030076801099)) (node (node (lf 18143619768341) (lf 3195245) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608667668) (lf 14027448521) (lf 69826438324327)) (node (node (lf 6375596055) (lf 15301910628) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 14832853197) (lf 206716307046456))) (node (node (node (lf 1122437) (lf 3211543) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 109961363914776) (lf 127005875298467) (lf 127005875298467)) (lf 55530236715075) (lf 1071984270166769830)) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 139651399532616) (lf 4228243499) (lf 4228243499)) (lf 981897982156300482) (lf 62129722712165)) (node (node (lf 1269787) (lf 3424627) (lf 1269787) (lf 1269787)) (lf 12819292327) (lf 1605780) (lf 131407411994831)) (node (node (lf 2214830105) (lf 10200743943) (lf 2214830105) (lf 2214830105)) (lf 4094074909) (lf 69825364418639) (lf 68726792364093))) (node (node (node (lf 110512261243017) (lf 3162407) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 125355600674856) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630151028807) (lf 66527500738601)) (node (node (lf 29139004497941) (lf 3408215) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (lf 15906513101) (lf 110016824881924623630434348)) (node (node (lf 120409073901723) (lf 3473789) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 8120885273) (lf 13577312605488242360368)) (node (node (lf 93469629776035) (lf 15301640199) (lf 93469629776035) (lf 93469629776035)) (lf 1135011022429913244) (lf 9371950412022486253726) (lf 2089199))) (node (node (node (lf 1417373) (lf 3211569) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 136351522422836) (lf 129205167055019) (lf 129205167055019)) (lf 1646665) (lf 136905372803301)) (node (node (lf 47832447000599) (lf 3391845) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 138554572243056) (lf 3959857203) (lf 3959857203)) (lf 14027448523) (lf 139104127590573)) (node (node (lf 10537361557) (lf 10201636888) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 121510733373595) (lf 811059)) (node (node (lf 99517413499043) (lf 11274616849) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672799) (lf 7181459523) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 16107044881) (lf 56628540203047) (lf 56628540203047)) (lf 1597507) (lf 61029942616103)) (node (node (lf 1695903) (lf 3522875) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 131953878499386) (lf 12685025453) (lf 12685025453)) (lf 58829979607107) (lf 109412288176133265261412394)) (node (node (lf 3825410071) (lf 3211631) (lf 3825410071) (lf 3825410071)) (lf 103366442524820) (lf 16174948553) (lf 69826438324271)) (node (node (lf 10805829783) (lf 15704563818) (lf 10805829783) (lf 10805829783)) (lf 103366643761306) (lf 2072797) (lf 8523849851))) (node (node (node (lf 1105927) (lf 3244315) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 126454038577176) (lf 1384489) (lf 1384489)) (lf 13490495683) (lf 57731273498697)) (node (node (lf 5570207763) (lf 3227975) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 128657222615126) (lf 7449600047) (lf 7449600047)) (lf 5167996997) (lf 68726792478821)) (node (node (lf 50029859659795) (lf 3375481) (lf 50029859659795) (lf 50029859659795)) (lf 31339772813353) (lf 6376054855) (lf 9372026984762366017742)) (node (node (lf 725166411895472272) (lf 12080021511) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570810925) (lf 14967070927) (lf 14020088513050138345532))) (node (node (node (lf 237585) (lf 3326247) (lf 237585) (lf 237585)) (node (lf 8560118009301034123400) (lf 136350717116456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98530627489893313900199942) (lf 62129453998121)) (node (node (lf 10268876947) (lf 3178841) (lf 10268876947) (lf 10268876947)) (node (lf 62125695672361) (lf 138553766936676) (lf 62125695672361) (lf 62125695672361)) (lf 8707854109071898132676) (lf 132507057873069)) (node (node (lf 981886983818403986) (lf 3408255) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120639529) (lf 52233044189267) (lf 16175194321)) (node (node (lf 55528357404707) (lf 15704342535) (lf 55528357404707) (lf 55528357404707)) (lf 4228341815) (lf 1826977) (lf 17114718399))) (node (node (node (lf 253969) (lf 3227955) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (lf 44535120437257) (lf 136904835899561)) (node (node (lf 84022336846697872777953286) (lf 3359079) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405347) (lf 139654889193596) (lf 3691405347) (lf 3691405347)) (lf 13893198023) (lf 9298226494919463764140)) (node (node (lf 12684861589) (lf 12080685108) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 122060556427418) (lf 2040039)) (node (node (lf 125905692598437) (lf 12214255633) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866551) (lf 59930162520101) (lf 3227907)))) (node (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 16912449553) (lf 96218610196643) (lf 96218610196643)) (lf 6644342851) (lf 13208364209916567371814)) (node (node (lf 139273) (lf 3375425) (lf 139273) (lf 139273)) (node (lf 15906349229) (lf 117661166649416) (lf 15906349229) (lf 15906349229)) (lf 120410416455883) (lf 130307900137643)) (node (node (lf 88520954929301) (lf 3375473) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 5839151123) (lf 110621361574202983892762670)) (node (node (lf 14966579355) (lf 16644087928) (lf 14966579355) (lf 14966579355)) (lf 4094124061) (lf 16980353229) (lf 8523833451))) (node (node (node (lf 581639) (lf 3178785) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 138548666662936) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15369543875) (lf 62129454243881)) (node (node (lf 5570256915) (lf 3195211) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 139652339056726) (lf 16040468655) (lf 16040468655)) (lf 6241787981) (lf 68727060930661)) (node (node (lf 10404368998033204142098) (lf 3473785) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655833) (lf 52232641470487) (lf 1974385)) (node (node (lf 3422855203) (lf 12482723847) (lf 3422855203) (lf 3422855203)) (lf 103916399665309) (lf 17114587351) (lf 16980353213))) (node (node (node (lf 630789) (lf 3522857) (lf 630789) (lf 630789)) (node (lf 10994736874783114616866) (lf 102266661453876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007083520195) (lf 136904835916005)) (node (node (lf 10537345173) (lf 3195229) (lf 10537345173) (lf 10537345173)) (node (lf 97318524526761) (lf 136354877866086) (lf 97318524526761) (lf 97318524526761)) (lf 6376005711) (lf 139104127639757)) (node (node (lf 6241361947) (lf 3539327) (lf 6241361947) (lf 6241361947)) (lf 101717107974297) (lf 51133398278171) (lf 16175177905)) (node (node (lf 55528894308389) (lf 16643981319) (lf 55528894308389) (lf 55528894308389)) (lf 4228309023) (lf 122060556337312) (lf 17114833137))) (node (node (node (lf 385031) (lf 3391797) (lf 385031) (lf 385031)) (node (lf 7315234859) (lf 126456051843126) (lf 7315234859) (lf 7315234859)) (lf 114912455598217) (lf 136904835670185)) (node (node (lf 118207768879251) (lf 3506535) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 16040714439) (lf 69826572574827)) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (lf 94905178124558541550665770) (lf 68725718605901) (lf 2089175)) (node (node (lf 8412490009117514285188) (lf 13422362641) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 860289795624386718) (lf 13134550210374361710628) (lf 3350935)))) (node (node (node (node (lf 73733) (lf 3195157) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 92369177608216) (lf 127005338443943) (lf 127005338443943)) (lf 13624713411) (lf 16040927463)) (node (node (lf 1187977) (lf 3522881) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 128656283091016) (lf 3288719399) (lf 3288719399)) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 828750302635278484) (lf 3482023) (lf 828750302635278484) (lf 828750302635278484)) (lf 11437260579666835947542) (lf 14832672917) (lf 132507192090799)) (node (node (lf 8191210140627843104918) (lf 17046741118) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 69825364451415) (lf 8255266875))) (node (node (node (lf 1630343) (lf 3178789) (lf 1630343) (lf 1630343)) (node (lf 97318121824393) (lf 102265856147496) (lf 97318121824393) (lf 97318121824393)) (lf 15369609413) (lf 66528037642341)) (node (node (lf 84672462880915) (lf 3211601) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226791) (lf 131956025983066) (lf 12819226791) (lf 12819226791)) (lf 13758980293) (lf 68727060930605)) (node (node (lf 120407060603027) (lf 3375485) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136281) (lf 14967038151) (lf 62129856716849)) (node (node (lf 3422904355) (lf 14362001415) (lf 3422904355) (lf 3422904355)) (lf 139100905971885) (lf 122610245099727) (lf 1720444884832075870))) (node (node (node (lf 9887797121271134814212) (lf 3260715) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204227498147) (lf 125356405981236) (lf 129204227498147) (lf 129204227498147)) (lf 127008023109831) (lf 132506789404841)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (node (lf 797232803100295312) (lf 136355146301546) (lf 797232803100295312) (lf 797232803100295312)) (lf 7449731147) (lf 132507057823917)) (node (node (lf 4093878293) (lf 1187845) (lf 4093878293) (lf 4093878293)) (lf 136901614297241) (lf 104576584825608357357961242) (lf 8892402629997261095088)) (node (node (lf 88255274414894044026257412) (lf 17046683655) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216705591) (lf 6778806307) (lf 2072825))) (node (node (node (lf 9961593105864873607174) (lf 3359031) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 138550679928886) (lf 4094009381) (lf 4094009381)) (lf 8560226109437932765320) (lf 9150666052579047833768)) (node (node (lf 7895918115861830975622) (lf 3391851) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363464596172608782372) (lf 62127843434569) (lf 62129856897103)) (node (node (lf 6375612447) (lf 14362386518) (lf 6375612447) (lf 6375612447)) (lf 94905178124557991190806554) (lf 1810651) (lf 1761463)) (node (node (lf 1368103) (lf 14630469649) (lf 1368103) (lf 1368103)) (lf 1144019320927797406) (lf 128108474179749) (lf 3547567))))) (node (node (node (node (node (lf 548883) (lf 3195149) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 15436226662) (lf 56628540153895) (lf 56628540153895)) (lf 1441185969646010400) (lf 129757741613220)) (node (node (lf 1433735) (lf 3359035) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 125356808634426) (lf 12684992683) (lf 12684992683)) (lf 58829979623499) (lf 61030076801067)) (node (node (lf 1677910037) (lf 3309933) (lf 1677910037) (lf 1677910037)) (lf 103916265447573) (lf 132505178595529) (lf 61030076833871)) (node (node (lf 6375858207) (lf 15435874309) (lf 6375858207) (lf 6375858207)) (lf 104466222637226) (lf 16980353243) (lf 2040041))) (node (node (node (lf 1220741) (lf 3227927) (lf 1220741) (lf 1220741)) (node (lf 8486322021408760414342) (lf 117657945423896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 55530505150531) (lf 1908841)) (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 119861129461846) (lf 7449468971) (lf 7449468971)) (lf 1053955576194228418) (lf 68727060930667)) (node (node (lf 32437673631771) (lf 3473779) (lf 32437673631771) (lf 32437673631771)) (lf 855785096552431766) (lf 14765555860) (lf 131407411994799)) (node (node (lf 10625473221738958618640) (lf 10201653272) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8389107765) (lf 69825364418591) (lf 1711436586065690716))) (node (node (node (lf 6198790635083801870468) (lf 3211559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123428) (lf 126455112319016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687899719) (lf 57731139051561)) (node (node (lf 10182728842672787832836) (lf 3424599) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3288719401) (lf 128658162139236) (lf 3288719401) (lf 3288719401)) (lf 14832738501) (lf 110016824868412175078228012)) (node (node (lf 120409073868947) (lf 3539325) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119913) (lf 8120770585) (lf 13577312604388730732592)) (node (node (lf 1351717) (lf 15301927012) (lf 1351717) (lf 1351717)) (lf 1135011022429847708) (lf 1827037) (lf 2089183))) (node (node (node (lf 1679517) (lf 3244337) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 138550545711156) (lf 129205167022243) (lf 129205167022243)) (lf 44535120453701) (lf 132506789388489)) (node (node (lf 47830836371475) (lf 3424613) (lf 47830836371475) (lf 47830836371475)) (node (lf 3557187619) (lf 139654083887216) (lf 3557187619) (lf 3557187619)) (lf 14027448519) (lf 9298240007368016167116)) (node (node (lf 12684861595) (lf 11274616837) (lf 12684861595) (lf 12684861595)) (lf 1116994424628740264) (lf 122610245001371) (lf 679987)) (node (node (lf 125905692565667) (lf 11275477032) (lf 125905692565667) (lf 125905692565667)) (lf 96114251522628260181950494) (lf 7181459491) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 16107315312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4765294659) (lf 61029808365607)) (node (node (lf 1695919) (lf 3277117) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 136351925076026) (lf 15906250925) (lf 15906250925)) (lf 12175256455500821782594) (lf 109412288167125515646877738)) (node (node (lf 18143619751945) (lf 3285391) (lf 18143619751945) (lf 18143619751945)) (lf 101167217803412) (lf 8855378520966094717072) (lf 69826438291535)) (node (node (lf 12819112095) (lf 16107044869) (lf 12819112095) (lf 12819112095)) (lf 104466155389082) (lf 1810589) (lf 8389615723))) (node (node (node (lf 73735) (lf 3277083) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 128653061865496) (lf 26940786663461) (lf 26940786663461)) (lf 125907571876035) (lf 57731273498665)) (node (node (lf 1812127763) (lf 3342663) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 131955757547606) (lf 11879702699) (lf 11879702699)) (lf 6241755211) (lf 59930565189677)) (node (node (lf 50031738740763) (lf 3408249) (lf 50031738740763) (lf 50031738740763)) (lf 31339772813337) (lf 6376054807) (lf 9372026984762366017710)) (node (node (lf 1335331) (lf 12080701492) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 17114587355) (lf 1711436585126035516))) (node (node (node (lf 368657) (lf 3408169) (lf 368657) (lf 368657)) (node (lf 8560118009301034107016) (lf 138549740404776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98531217785703672605851654) (lf 66527500509225)) (node (node (lf 10537312403) (lf 3359067) (lf 10537312403) (lf 10537312403)) (node (lf 7583703085) (lf 139653278580836) (lf 7583703085) (lf 7583703085)) (lf 1695823) (lf 139104127639781)) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (lf 8120639513) (lf 52233044189259) (lf 16175194289)) (node (node (lf 55528894275619) (lf 15704580202) (lf 55528894275619) (lf 55528894275619)) (lf 4228341791) (lf 1810641) (lf 17114587327))) (node (node (node (lf 385041) (lf 3277107) (lf 385041) (lf 385041)) (node (lf 3288703019) (lf 117659958689846) (lf 3288703019) (lf 3288703019)) (lf 99135754491495030974873608) (lf 128108474212521)) (node (node (lf 84023517438318590189256710) (lf 3408231) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405331) (lf 14966972619) (lf 9298240007367613317292)) (node (node (lf 14832345237) (lf 12214255621) (lf 14832345237) (lf 14832345237)) (lf 34638710399019) (lf 120960977551514) (lf 2040023)) (node (node (lf 125906229469349) (lf 12215001142) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866543) (lf 59930430971941) (lf 3260675)))) (node (node (node (node (lf 1597603) (lf 3260687) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 16912621692) (lf 100616656707747) (lf 100616656707747)) (lf 5033746499) (lf 13208337187768711561254)) (node (node (lf 270353) (lf 3408193) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 119860189937736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206509478091) (lf 131407411765419)) (node (node (lf 88520954912905) (lf 3408241) (lf 88520954912905) (lf 88520954912905)) (lf 34638441930791) (lf 6107586627) (lf 132507192090855)) (node (node (lf 12819095703) (lf 16912449541) (lf 12819095703) (lf 12819095703)) (lf 8389107771) (lf 16980353181) (lf 8523833435))) (node (node (node (lf 1122439) (lf 3211553) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 139648178307096) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13758963909) (lf 66527500755017)) (node (node (lf 10134659219) (lf 3293515) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 6241755205) (lf 62129722662989)) (node (node (lf 102815008792731) (lf 3539321) (lf 102815008792731) (lf 102815008792731)) (lf 8120639543) (lf 47834326425623) (lf 62129856946281)) (node (node (lf 6644080675) (lf 12483354682) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 14967038111) (lf 139104060407996))) (node (node (node (lf 368669) (lf 3162411) (lf 368669) (lf 368669)) (node (lf 102816082665643) (lf 109963242962996) (lf 102816082665643) (lf 102816082665643)) (lf 118211393167559) (lf 128108608659657)) (node (node (lf 12147957909) (lf 3277149) (lf 12147957909) (lf 12147957909)) (node (lf 132503030849709) (lf 138553901154406) (lf 132503030849709) (lf 132503030849709)) (lf 7449747535) (lf 139104127639725)) (node (node (lf 2214830101) (lf 57349) (lf 2214830101) (lf 2214830101)) (lf 136901614297269) (lf 52232909905995) (lf 16175145169)) (node (node (lf 55528894341157) (lf 16644104312) (lf 55528894341157) (lf 55528894341157)) (lf 8523341879) (lf 6913040483) (lf 2089213))) (node (node (node (lf 647175) (lf 3424565) (lf 647175) (lf 647175)) (node (lf 3288703013) (lf 128655075131446) (lf 3288703013) (lf 3288703013)) (lf 128106595131529) (lf 9150666052579048063176)) (node (node (lf 100615985504407) (lf 3539303) (lf 100615985504407) (lf 100615985504407)) (lf 33538930286643) (lf 16040845519) (lf 62129856929871)) (node (node (lf 2214846491) (lf 13422362629) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550665754) (lf 68725718605853) (lf 2089143)) (node (node (lf 8412526037914533249156) (lf 13422960712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019321196298414) (lf 13134568224772871192612) (lf 3416479)))) (node (node (node (node (lf 172037) (lf 3227925) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 98966247473176) (lf 127005875314855) (lf 127005875314855)) (lf 13624729795) (lf 15638257831)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 131954818023496) (lf 4228259887) (lf 4228259887)) (lf 129206509461699) (lf 129758144315562)) (node (node (lf 828746454143238280) (lf 3539313) (lf 828746454143238280) (lf 828746454143238280)) (lf 11437233557518980268054) (lf 1802436) (lf 132507192058063)) (node (node (lf 1318945) (lf 1187847) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 52232909938719) (lf 8255135803))) (node (node (node (lf 40134926082057) (lf 3195173) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289445) (lf 109962437656616) (lf 128104984289445) (lf 128104984289445)) (lf 8412634141899923931268) (lf 62129454227529)) (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (lf 14832738507) (lf 68726792429645)) (node (node (lf 120409073885339) (lf 3391869) (lf 120409073885339) (lf 120409073885339)) (lf 3825639465) (lf 122060220711062) (lf 13577312605488510992464)) (node (node (lf 6644129827) (lf 14362402902) (lf 6644129827) (lf 6644129827)) (lf 139100905971869) (lf 122610245099679) (lf 1720444884832075838))) (node (node (node (lf 1286289) (lf 3309867) (lf 1286289) (lf 1286289)) (node (lf 129205167038635) (lf 126455917625396) (lf 129205167038635) (lf 129205167038635)) (lf 7896134315035445444742) (lf 136904835915977)) (node (node (lf 30238247673875) (lf 3342687) (lf 30238247673875) (lf 30238247673875)) (node (lf 1080961229026328720) (lf 138554169589866) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6375989319) (lf 139104396091597)) (node (node (lf 6241361941) (lf 1089553) (lf 6241361941) (lf 6241361941)) (lf 101716973658265) (lf 104576584816600607743361050) (lf 1007715)) (node (node (lf 95119098552483) (lf 17046757502) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705583) (lf 7181492323) (lf 2072817))) (node (node (node (lf 1302673) (lf 3408183) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 139650191573046) (lf 7315234853) (lf 7315234853)) (lf 1044945627757707400) (lf 9150666052578913616040)) (node (node (lf 7896026202252887867526) (lf 3441003) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11363464596172608782356) (lf 62127843418185) (lf 62129856897071)) (node (node (lf 4228112411) (lf 14630469637) (lf 4228112411) (lf 4228112411)) (lf 105016045559979) (lf 14832853197) (lf 1144050660230742198)) (node (node (lf 30239321546787) (lf 14630920282) (lf 30239321546787) (lf 30239321546787)) (lf 4228358193) (lf 130307497435301) (lf 3383707))))) (node (node (node (node (node (lf 548899) (lf 3244301) (lf 548899) (lf 548899)) (node (lf 56628003266595) (lf 15704342545) (lf 56628003266595) (lf 56628003266595)) (lf 1441185969377509408) (lf 1062977070777794724)) (node (node (lf 1695879) (lf 3391803) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 126456320278586) (lf 15906218155) (lf 15906218155)) (lf 50033081278531) (lf 109412288176133265261609034)) (node (node (lf 18143619768329) (lf 3342701) (lf 18143619768329) (lf 18143619768329)) (lf 103915996881045) (lf 14027432137) (lf 61030076833839)) (node (node (lf 86441664369572614550798358) (lf 15436128358) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 104466222637210) (lf 14832853149) (lf 2039993))) (node (node (node (lf 1351813) (lf 3162395) (lf 1351813) (lf 1351813)) (node (lf 8486322024707362447494) (lf 119856968712216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55530505183301) (lf 62129454243941)) (node (node (lf 1812111379) (lf 3162439) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (lf 1679437) (lf 62129722712141)) (node (node (lf 50029725442067) (lf 3539315) (lf 50029725442067) (lf 50029725442067)) (lf 1515577) (lf 14765555860) (lf 140203773485263)) (node (node (lf 10805829785) (lf 11274616839) (lf 10805829785) (lf 10805829785)) (lf 8389107757) (lf 12913148743045081579550) (lf 1711436586065690684))) (node (node (node (lf 7379382255801213173892) (lf 3227943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560081976655523119240) (lf 128654135607336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687883331) (lf 66528037642313)) (node (node (lf 86321931657363) (lf 3473751) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583703087) (lf 131956697071716) (lf 7583703087) (lf 7583703087)) (lf 15906480325) (lf 132507057873125)) (node (node (lf 837756402579759250) (lf 3359103) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 189121771929624) (lf 16175194345)) (node (node (lf 29139809902627) (lf 15435874311) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022027194524) (lf 14967087265) (lf 2089151))) (node (node (node (lf 1679533) (lf 3309873) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 139650057355316) (lf 837765199746654370) (lf 837765199746654370)) (lf 5436416071) (lf 132506789388457)) (node (node (lf 47832446984211) (lf 3457381) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557187603) (lf 138555109113976) (lf 3557187603) (lf 3557187603)) (lf 14966989007) (lf 9298240007368016167084)) (node (node (lf 10805813397) (lf 11275378728) (lf 10805813397) (lf 10805813397)) (lf 1116994424628740248) (lf 122060556427466) (lf 1666398938913718322)) (node (node (lf 125906229436579) (lf 12080021521) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309487) (lf 1876069) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 16643981329) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5033730115) (lf 56631493189671)) (node (node (lf 927837191354318982) (lf 3162431) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 138550948364346) (lf 12684992677) (lf 12684992677)) (lf 12175328513094859710530) (lf 109412288176132714901618730)) (node (node (lf 2214797333) (lf 3309935) (lf 2214797333) (lf 2214797333)) (lf 103366241058964) (lf 6107619411) (lf 69826438291503)) (node (node (lf 10671579287) (lf 16107217008) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 16980353229) (lf 8389615707))) (node (node (node (lf 188423) (lf 3490079) (lf 188423) (lf 188423)) (node (lf 31339370061863) (lf 131951596797976) (lf 31339370061863) (lf 31339370061863)) (lf 13758931139) (lf 66528037642343)) (node (node (lf 5570224147) (lf 3424585) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 136353804124246) (lf 11879702695) (lf 11879702695)) (lf 7315497035) (lf 68726792478797)) (node (node (lf 50031738707987) (lf 3424633) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136309) (lf 5839052823) (lf 9372026984762097385646)) (node (node (lf 2617548835) (lf 12214255623) (lf 2617548835) (lf 2617548835)) (lf 95509714816837451367415836) (lf 14967070879) (lf 16980484317))) (node (node (node (lf 630801) (lf 3424553) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 139649252048936) (lf 1400875) (lf 1400875)) (lf 113812943986883) (lf 108807456308923179341512744)) (node (node (lf 12147925139) (lf 3391835) (lf 12147925139) (lf 12147925139)) (node (lf 7583703081) (lf 128658296356966) (lf 7583703081) (lf 7583703081)) (lf 5436465227) (lf 130307900350669)) (node (node (lf 2214830107) (lf 3473791) (lf 2214830107) (lf 2214830107)) (lf 66524279021593) (lf 52233044189211) (lf 16175177961)) (node (node (lf 29140078370853) (lf 16107044871) (lf 29140078370853) (lf 29140078370853)) (lf 8523341883) (lf 1810593) (lf 17114587327))) (node (node (node (lf 647185) (lf 3309875) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 119858981978166) (lf 3020251173) (lf 3020251173)) (lf 110514274869385) (lf 136905372803273)) (node (node (lf 87421443301523) (lf 3424615) (lf 87421443301523) (lf 87421443301523)) (lf 3959840787) (lf 16040714443) (lf 1957999)) (node (node (lf 14832607389) (lf 12214902838) (lf 14832607389) (lf 14832607389)) (lf 34638576115739) (lf 122060489179290) (lf 2039991)) (node (node (lf 125906229502117) (lf 12482723857) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866527) (lf 13134568226422340206660) (lf 3293443)))) (node (node (node (node (lf 873787397950718084) (lf 3293455) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 17046683665) (lf 127004935774371) (lf 127004935774371)) (lf 5570617411) (lf 13208364209916567142438)) (node (node (lf 401425) (lf 3440961) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 125357748158536) (lf 1433647) (lf 1433647)) (lf 120410282221763) (lf 130857723322570)) (node (node (lf 101715631349909) (lf 3441009) (lf 101715631349909) (lf 101715631349909)) (lf 30239992635415) (lf 6107586579) (lf 140203907735787)) (node (node (lf 14966579351) (lf 16912523388) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 1826911) (lf 8523833403))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 98967321215016) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125907840344261) (lf 66527500754985)) (node (node (lf 10403094675) (lf 3342667) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (lf 7315497029) (lf 62129722662957)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 31339772715033) (lf 52232641372183) (lf 62129856946257)) (node (node (lf 2886000675) (lf 13422362631) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 17114587343) (lf 2089087))) (node (node (node (lf 630813) (lf 3195179) (lf 630813) (lf 630813)) (node (lf 129204361732267) (lf 117659824472116) (lf 129204361732267) (lf 129204361732267)) (lf 127007486189767) (lf 128108608659625)) (node (node (lf 12147990677) (lf 3342685) (lf 12147990677) (lf 12147990677)) (node (lf 132503030849705) (lf 139653412798566) (lf 132503030849705) (lf 132503030849705)) (lf 5302214727) (lf 139104396091621)) (node (node (lf 4093911069) (lf 1105925) (lf 4093911069) (lf 4093911069)) (lf 101717107875993) (lf 52232909905947) (lf 16175145137)) (node (node (lf 88253503491431971867082756) (lf 16912449543) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341871) (lf 7181475939) (lf 2089209))) (node (node (node (lf 385055) (lf 3473717) (lf 385055) (lf 385055)) (node (lf 4094042157) (lf 131953610063926) (lf 4094042157) (lf 4094042157)) (lf 1044949476249747652) (lf 9150666052579048063144)) (node (node (lf 118209782161559) (lf 3211625) (lf 118209782161559) (lf 118209782161559)) (lf 33538661834789) (lf 1712209) (lf 62129856929839)) (node (node (lf 2214846487) (lf 13422862408) (lf 2214846487) (lf 2214846487)) (lf 94905178124558541550600218) (lf 1567303803656044572) (lf 1892567)) (node (node (lf 8412526040113556504708) (lf 14362001425) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019321196298398) (lf 13134568226422339960868) (lf 3449251)))) (node (node (node (node (lf 303109) (lf 3277077) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 100065759117336) (lf 100617059360931) (lf 100617059360931)) (lf 111063963566275) (lf 16040911047)) (node (node (lf 1450129) (lf 3178821) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 136352864600136) (lf 7449485359) (lf 7449485359)) (lf 129207314800843) (lf 130857655943338)) (node (node (lf 828750302635278472) (lf 3359091) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437260579666835849238) (lf 14765555860) (lf 132507192058031)) (node (node (lf 2214846493) (lf 1105937) (lf 2214846493) (lf 2214846493)) (lf 68723570860061) (lf 69825364451407) (lf 2072701))) (node (node (node (lf 79790579942186610048679940) (lf 3227941) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 117659019165736) (lf 128104447385737) (lf 128104447385737)) (lf 1630279) (lf 62129454227497)) (node (node (lf 29138736029715) (lf 3277139) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 138553095848026) (lf 16040583343) (lf 16040583343)) (lf 15906480331) (lf 68726792429613)) (node (node (lf 102815008776339) (lf 3416479) (lf 102815008776339) (lf 102815008776339)) (lf 3825639449) (lf 8120885321) (lf 13577312605488510992432)) (node (node (lf 11476967587) (lf 14630469639) (lf 11476967587) (lf 11476967587)) (lf 851282596235411612) (lf 140202699612367) (lf 1720444884831944766))) (node (node (node (lf 1417361) (lf 3326251) (lf 1417361) (lf 1417361)) (node (lf 102816082649251) (lf 128654940913716) (lf 102816082649251) (lf 102816082649251)) (lf 8486430125394151096454) (lf 136904835915945)) (node (node (lf 30238650343447) (lf 3514795) (lf 30238650343447) (lf 30238650343447)) (node (lf 1080961229026295952) (lf 139653681234026) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 7449731143) (lf 139104396091565)) (node (node (lf 6241624093) (lf 1187973) (lf 6241624093) (lf 6241624093)) (lf 136901614280873) (lf 104576584825607806998102042) (lf 1007667)) (node (node (lf 99517145063587) (lf 10200743953) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705567) (lf 6913024067) (lf 2040049))) (node (node (node (lf 1433745) (lf 3424567) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 109963645616186) (lf 7315365933) (lf 7315365933)) (lf 1044949476249747592) (lf 1925227)) (node (node (lf 7896026205551422750854) (lf 3457387) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363446580124630417428) (lf 12396576851988690042896) (lf 69826572574799)) (node (node (lf 6375596059) (lf 14630821978) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 16980353243) (lf 2039929)) (node (node (lf 56627600613411) (lf 15301640209) (lf 56627600613411) (lf 56627600613411)) (lf 4094107697) (lf 129757943210180) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p2469668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2caa614c09d01360c9c19a834d185227b2622c36501aa0da2621c1d316b931061c389f0987f08b439f4c1b8f26306a61ec6a10bdd30ee22c8a049873028404d84590cba11fa61bc2050c2530d618c894d10ff24c443f4c33929a30c649888ee985f027404d8327068e30a2341c795119a247c4a385590ece1eec2418683185b1bbc615c697141130a64f080f7023d309e04e809b064e0d3408f89e0984b074c1814c23890227d2610c09d013601f44d080fb01fe0d4c0904c1f859e1cfa60ec6ef0c2123e604f809b06b223e260dc6f30f7530665a185f0982f254c44dc4050ff71fec44d4c158e061842609c2e906352c1e58388e498230d541844c0f813e026c10e8242981b1c0c3094c0b884e17ba604c5110fc9301e07183cb06353016210852498071e3435587a69803175c351863b0bdd2ffe00488450fcf24e43f34805900a01ea5fec2e106352fee3478689095e12325d1c7930e062e8a061c0c305f92fe61c8840497ef0d04171839105f52fd6401805a964f28643798a0c96132c2449747e58fca2c9a5f9c3a50f5122c603d8711102e236c48743c3926e22c21e0c3c300c60f0247cc21d0495191647c8a990c8a291247cc62b0c5a28f23d5c7ab12761ff447c891f0d0e15543b348dd83ce005a43cc87911ba1e0a5f8c7950f7d2fbe109824897db162c5f5c4390a4d2fa64c486ab13012e8e1ea87bc96df10e4291410b96de2e8c4c8810b0ede0ca44b64be18f4a2d7e5be893a82172e8c193810b12c22d7c4b44bd581aa04725d1c99117c225a43ed87df0fae26544c6899917460f545ea4be787aa1efa5f2c01f0036081431c823497c724c446248c1929223025f0c10b12c20d845afc95b003203545af830b051e0c325efc2cf04712f765b088e097b726145b9898097a711143084bc58a162da25dfc1ed0cce1b1c3004bb189a62efa46ec7fb1269206646e87f380f61fcc40c4b9b87360dd25c7c41908bd2e0e38687ba95f30b8417f410b978a04044ad801912f2042c3b9899917361e5c3c587950f2625c44ca897d131216140a2813d0a42036458c88e3876a1ed23fbc6d900d1042e5e989790ee6266408581090fee25e41ea88e290a71fec42947f793221dcc4cc854512ea2ec44ca87e10fee238e3bd896c8fef142c3bb89850fee2be44b48b8f074a182c5c147f78f0624ac496892f0ffa1fd43fb894711c6225c3de8b73080e1bbc3818981058626243328bd98d8e1d6a427c931109d2f5e5be88e097ab1dbc4b64bd38eda25e25e8cbcf0f512dbe5b7899096e7008400f8b728dbf10e42ff46dd8dba1b7a5e7cb0710e92f3637c8bcb8baa18425e4c5d50c292f1e2ea86f90c4e184a5e2c0e312da150c3b78990909b2ef44264bc38576023a5e0c87311292efe26a87ba90e724fc4394bbd927e238a36fc6df00d12e0658186f917012be631286290c6e260457c896497771c0c30c4bb98b122ede21a851c90f721ec4a48892976b1fdc4974bb390c2209e49b882697631f544cc854512ea008400f87dd0b16263428e8439130218ec580892b125a24bc3fe87f50fee251c47188970f7a17dc39c8406975f1efc27087bc905324e44144bad8d66189c5ae4bab96fe1efa5d4c6ff0f752e9e3fe89470f7d2e961da83869747007c00e83a5060621c443988750ffa1fd43fb8947112a25043de84030e721e9a5d0c9331676184a5cfc43b00d12e761ca87a88ff31fe44284b9b8f161e544ca897d0afe2e662d4856a972f1b8c0344b958f522e4e4968b91927e24f25c7c01f003a0b8417f8319163e21c25b8cb7110a12e36250856e971715ec2b54b898ff621e25c3c92d127e21cc17f4b8591ce21da5c1cb5b0f792e063de8b7f92562df64a4894696f72d844954b798e862dde4978931122d2dd6221861096e717542f94b71923624ca5b7c7d70fb626643c58994908f24a44234b6d86e622163fe888496d7007c00e82fe96d310e424048ab925222aa5b3c43f0c212d065a0887296cb11242ee87050c21216e416890d10b52d8e171839b05f52d864a488ea96bf1484291830b02de13140344b5d8baa17c25adc2e1128e25343fe87f710e2224c43f82fd080a040c18d489f916224dc44f4b598c06180426386db00d12d2e2798b4a96af099434f4b558bae1a8c3444b53838a0c3a5a8c5d70d561a1a5a7c5d70d562c443438b4d9276252447c4b4b857e023a5a4c5d70d1d2d1e25f828700d12d1625f856c9687238c5a0c93f12592cfe07480e7161d2cf618c861311022cee48d88f0967307143024b37870e06642b54b35828a15aa473c7f911cd2cce071831a9663081418c4b2f87722c62596c6990d3e0a4c25f80689657108429148118576070a402c8110fd3016c3f4880496531bc43094b278fc60022592c00900b61f8c49b880296470c64590c92b163f252443d4b1d8c7617c258dc42f0a392c6636a86d300d12c5e24f85bf0acd2c561ed87bc96271acc588c3a50f4d2c3e104820b161b002403d87e712722042585c81100f52c263d28b078fee2502582c41b0d2d2c0e3178782960318ec3c14aff819e148a57ec1df06192bee06a852295f310e40f6860295e32bbc578833503da2bde1a58a3895eb0ccc4f64af394d614fc5364af1864e0c24577c33506822942576caed15922b4c3138ae095db2bb4561862f158d2bb6314863b15a1) (ReplayFast.packedGroup 6 0x33860c9838699bf1b24365806899bb09741c2480f901e01ea66dc4950d2d33661438268989311146244cd7875a1ea266ac2ab05520c62669c15d05f9202e02d88db101533465da8782999f1e34666c6a50f4d332e3c587a68fcf1f9c00448a39252228a664c0bd05f9228649c88a0998f06fc0fb4cc583820e12661cc5f0e7d3306021811e997f0a0c1c24cbd841217843094cbb8a0e174a65cc7030f7532de132838498bb10842f948eb98ba23aa65ac73f0f4e2e4448a4437886e17fa659c38d070a059459647f78d421d12373c6db0fed1b9637280670dcd229e49b88a6996317c42fb85d9085123be49888ef0c2532be31f8c1e995b0ba41ed837487ef019403186e887eb0fdc04483f499570f8c634c5a50f7d23c647788f11262246c4a6888118d21ef22c8cb4105f5163e2c7859100d132a60328067077d329e314878316f61852652c3951511328e1988ca185d20f2c18c492192421d9a59ec5dd1679327e0f08600978700e45e14c9d804a00a42914c9b85160efa64bc2e305c229a2621c1d3192e310a64cc5d50bae2b3a407c937101d325e5c282fa992b106c2524bdd8c222f742f74909926e2422649c2e305f532461708b32991f1e3435587a4991b1e2c3d24c8b859e1d12644c57117392d36050809b087e11145a64c858c4e17ba472c93111c9315e62b894e915f24c44574c818bba1c0c61b4bd997b22802633c94110fe0c6a441c89d1105315e59d8610984f18a46138a0098731e4c3de4c2f8af603ca616c57f01e5308e18d875f0f7903ce2c580f29843146c08c4b8f96fe1eea4adcc830f7d251e3138bcd18661efa1b7cc330f7503ce07989fd0ae20dbc50889470eda27e21b7c36f12b630a44fc495b813a0dbc193809b0a86278409080d5068227a249ec7df142223161a08c2918410dbe07989fd0ae20dbc49e88c5142124f650087df128e28344fc863d0c4e30e2462c36f0c4a028404e89fd142a1e3c0798a01013615c46118641161218a428d89f5141a281423f87d9087e116450c89f90b36143c40187a5128224c446285390a86036c08c89e09007028404f86a10d561d6c38a8a0886df27f450a878f01e628042b8880313f2251c5088783161224b4506893f0fb224f450c87a50f521a841c7836e928f143c50a878f1402017c03087df0fae28343768a190d66166c3d2893b129223344a385590f76306c2418c2c9007200c497c76d1421200e0798a01142a15c44fe878f133a02444ad8783161224b44978a0d127e24c43ec893d129a28643d287a90d7e1af41d4805b100624dc640880f0f7a1efc27085a100f61c3c46ec777140921465ce87f597261e0a079c58b13fa28543c787f50ae21db45088777140a309c07989e9171e1e0c49687fd927e24f45f940f3942215c43bb8a05184e2854050809b12be26843bd89ed18ae1e0c4968933127e246c49e88510f4a1ea4350838f01e627d421c84790a46181422880cf11b903ce50285c501e61ff428d80d50c0a27840e281ed13ca081401e82348ffb148c2fd830e81e728144af89a10ffa17fc300853d086607140f681e713ca005c10280f3046a00f44f04c278c4a18d46134b8f98ae30bc4f647fd934202045b48b8f0bfd1fd62c58a150ae21ff450c87d70fb21fd45088a0d13e232145ce8941126224bc3c1834118411ff64fe858b0ae21ff46334c878cd22da23fec38f13f2166c3db850f142a1e3c3d4893b129223344a3855b0f76048c64389f50a7e28443b787fc990f2da432a8665140a1be45064c858c4a191c6134c6793f227f42cd87b70a1e162c50a878f0ae232144a6894b126224fc49788cf0ab6048c3fe876f14221f846338b690a7e27d2620c3c9079e3102642c7b713fa28543c7807f00fa017c02e808100c21efc3dd8be707920f3c37789ed13e20e141c381490022004c13484a30d2e1b1c3b787e099072dfc3c14c3b8142026c312862f187611fa1b7c59b0a1e24b4497892b127e24c44a488cf129a0dba640c3d50d071dec4f6436f8f2a1a0c2ad87bf02460f241b78c4098ff253c3a189199236246263ec46b0471308661089e898f70f3c3de4c798d4631de2eb85f0967f0c6c59f83189027204c03d4c758ca217fa3fac7c70fe931ce3c686a50f492d3623c89f48feb1f5c3ec87f495e32d3434447f58eea1fd41c38a110f860e145068771140a18bc2bd8571010201fc03e806100be01744fe81490022004c13484a30d2e1a843d78a150dda1e3c5788c4e8feb1ecc50a838f0ae21f5c3ec8a11141a1dd43b889ed140a0cd4581892d0fea24f43d4878f0af627f2638c09d01360d8462a4c6f838a17c2636c6a10c0131ae3c8839b0f51309e5b489f498430cd41a68c2713da278407880d518412e763c88b9c96d3028404d8b6898cf18943c1853f0696319a634c75f0631319e4fa867113c93196102831c98c719643328a050baa2802584cb010d662c22630cb611275317e4a38c5d9292244a62dc72f0d2d1ff64f68a190f1601fc03e83fb17ce251c3fe893b0f520e3c1ca8c409873281461c89f498b3028404d86250c86120421c8a0098af027404d8327065e0cec4f489e118ab03540904c5396be1ea2628cb5f0f75308e050809b0c4a19046114c4f96121e0a626c09d013603dc1ad811e98971bc4624c5dd0c21311e17082fa983b10fc60e4b2b817a)) (q (ReplayFast.packedGroup 6 0x1bcc5624d5b8bc621aa6acc25b0d31355e007800b0071355636886049aa71944300487983a6190c43c8c929aa32ef46a7c1d30bed353617e8d4b817a14826a4c4ed1929351e44589529a8b0d141cbc2e3072d350e37c84fe9a8334cc4648d3f8a2e1faa69ec3cf0696256a69dc6c300b6241a69cc78316fe26e269bca03138e2012595c1d3165534d63268a9696572ef443985f316560bfa699c5e31a6314544644d2f840607fc5864d2d8e062e3e5c787829a572fdc11884029a53180c2ff829103e1349e5258d1d15c134961678402872f0e5c691c1cf05f5348628b8515025a2c3268fc7fb12a53476167833d0805346e1ed831a9a33177438188c912961eea68bc3df07ba201268ac12f1649344e056855e93fb27f4007800b001a23424aec2cf12b9343e68781309a231e5c3ce8ac0904b209440948ad93721136464894a801300cc26b844d001222b2687c829161534361a58341146d342e6858339068a2942685ca37065e28e24b7c39112dd34263cb87951505341e17483189a0b095c34d4d0389ce13c423f4d0187960e542014cff84ca32ca67eccfd14720d3c50f4cfd86760ce450d4cfb94ea1aac5384cf98326052267bcacd0c86293a67ac6e700d210ec3024cf385720af40e14cf184ca337c34c4c4399be1a5a606c7910f1a2a225e6c4f109da107a5a5c78f0f1a2ae24eec5dd181927064e089d9879e1efa4e6c9cd13ab2b7c3558acc93a31bc434349cd95be26f456649c99932271635585ee93832f9c53449bd8bae17ba4d0c9a115b21aac56349b987b61efa4dac7910f162a424d8c42b08f126b60cb80fe935318fc3248ac88093026c02449a5934a28e41998a1a934b0d241988a1e93431a943598ac4933f289c0718a6e9337148c0b6851c932f1e3c3c88a829327106c2178986931f0e6c3c886b312f62f3c3d3498b8baa081446486150a6a0c724c3c69712c61bb24c1c60512bf06fc4af497f8c921e0a4bdc1d316c525de3138a4492e70c34185828f03e525be171833d03a60bea4b5c3cb0662100a4b3c4a1083d258e34b82870d3d257e14181f092bb0ba41e58331040a0c644acc87b0805255e582843b09461a5a4a4c1d116b924fe1708cf0927318b462149378c4e2f3200bc98f002d24c64bd893e925325bc49c4927932e24da492c9931261248e4cd89289243262c493491f92ee2492486c96b1245240e4b1892091f3261c48f48df9306243246dc9671205234e4b988de91a325fc46d489192be234a01ac95d11a1008e011803480572564015401980322242013c0271695023e15688f88093008c024404580460112023c023008d006e049801a807f024c01f401b805a006a01fc02d007d003e007808e801b0034047400b8016023a00bc9d1002d24fe4de8016927326c400b493793b2005a498c9d5002d24a64ee8016924f273400b49259372005a491c9ad002d24864d28016923f272400b490d938a005a481c9a9002d237e4da801691b7270400b48d39342005a468c99f002d021604280168107020c00b403b8076005a01cc039002d00d601a8016805700ac00b489192ae005a043c087002d00de01b801680b7224402d40099122002242fc89110bd212e448884a80f7236c03d47ef91b61fba45ac8db116920e646d88389003236c4004809921a20223f8c90d0fe11fb648687ec902f24a440b47eb92521faa41fc929107d20964948824903b24a440e48cf9272240a466c93911a522ce49c88b290af24e442b483d927220f240dc939103520be49b882e911f24dc4474855926e2152421c9371085208649b882090d724c443548c9927e248245fc93f119d221e49f888690d32524434489d929223320c3c89d030d222e44e888a901b237c406486f91be2342436c8df11911d9e493876690d7248c3b34869923e1d9a418c9250ecd146645f851885e321b4178482f90d20bc240bc86b05e1205643782f0830f20c40c3480d905e061a03dc81700f5202640a807a80b7203402d4807900e016a3f8c80900b500263f880088fdf1fbc00447ed8fda00223f5c7eb0011330631786250c6e29240f68635153a10e430147ab8f1a1eaa5adc32d16b52f762ea8bdc961f00c45874b4f8f1a2d3a3f1c01f0fc5329e2ea8ca6977717745dd4b1586c63302076c02f01d90b4604b82d0834b02540d240c5803a031227fc7971629076e00f81da83af007c0eb41d9803e0762075c02f01d5083e018820e841b00c4106421180620842225c03308951136019844c885300842144041813213fa00dc01b008100fe00d803e99df1e2c5884cc78f161ef25a8c78d16a12d2e1418cc691f3027c677450d8cbe23e2230c03b08c1117601d845c88bf00ec22f4049806a012206cc0a10a19009601280d885b7027c16d42df813e0b7a0d5c09d0355011601a8044808f00d4023443d80762d2a07cc03701f103ee01b80fa81fb00dc07e42278072089a07fc03701fd0b7604f82dc83f3009c0fc422580720892114c039045100a6014843c83ef009c0fb41f3804e07ca0fac02703e907c601381f0992b12ec64a47e38baa177c2f0800903b21f8c49b883a99e31d8c17581d70be133be14082dc99db019c1e34c5f98be1ef2675c4650e7933a624f87230d2d246e021847e91ff246c47f4ce78b2e174a672c0430241338e17d8875926221d247dc93f11f5) (q (ReplayFast.packedGroup 6 0x278c3cb897b149606f4445894b0f7a1be43b58a4496db06c41378252837b25944f1839b0f2e0b8c3df894d129621d45c8888718d61e9c6f0837306ea054c35c86b31afe1fc44058553103e210443581bd03b22d8c18081111a3d25ee4d3896513c60e6c3cb82e312f61efc6f687bd175e222c37c892d148a2db44a0893b10ea22141b9837502fe204c41f8c6d0ef2342a636cb0105f606c413781d896db0e6c3cb87a70e6a263e686878292f70e6c171894d129621d45c8888718d61e9c6f0837306ea1ae435981530fe2202c6bf881f1082154c43581bd03b20bec18083471a3d25be31d8a42836b06d40ec4397904a25bc4bd8397079e0cf44c7488b87361e5c1718b91110e31ac3d38de111160dd435c81531afd263e636898f16d931b61718b6b10e62254695498f931e0e6c3cb89ff18f2280c3298d2b112e225443a8b9116c61e9c0e28c6c98f318cc37c8c5f1bdd2db65b68deb12890e5e4bd83cf067a282c4c689cf07361e5c1718c79128224ec43a888516fa2d8c17e839706e60dd43de8baf038e02f4053817f054a204c03d87eb1b2e217455d82530aae356a63cca0b131a2db61cd879718d6360c5b6497b98f20e6c3cb82e3139e263450583cf0f7e25344a58b91110e31ac3d3827306e60dd419e81530972202c482880710ea0b8c4bd8b630d82071c3408d411afd222e2d0859f07361e5c1718c6b1bc2153c2b9857506ea1fa44458b0b12a637b26fcc2fd017a365a6fbc6b30e7937d62b985751a2d37ce49d889d0ab136c644589449b2b19244bf8b71046d347e0978129018920964128d1f0fb6293268fc8250f2e0b8c68f87db13ae284c57183cf07220cf46ca4d978af6148241cc63f1071206640c85a69a3f20943ed8c7915c5117620e84eb08b931e619e8d1e9073074c63c48258f2e0b8c4b78a4d13c6269c5258a491a1a0f3c1c888390f7e37b43de8baf0dde1bcc37c8a47148a365c52186cd1b621a6451e824f0c8e0dcc41287829b2f0e441718b01125a21cc4438bf706e60dd40e681d502fe365a41cc39105c625344a5895310ea2ed444387fb17ee0bf4580837306ea10140d8826f02a205d408781d9034a20e44204de998022f5c60d4d959b2a37a26f8c8e7106137be04c80970e8537b63cb83dd172f1c043de46e18dc22e5a693cd6303a627fa3ffc58b0a41006e3ff801a917b010402d88bc97db1a8c2f7496f8f2e0b8c4b7833d17da349c6f789d3141e0f3c6f64def92fe24d46f5c7fb1a570f3c6f44d27867a1e5c1718ae1139e26345058a9d079e0e443268783125a24ac439888716fa0e5c5fb82fd06ea0dcc5d787bd038e05fc0538151054a01ec4048b0b0fce217441682531a6604ca5f6c33d17da347e3cb83cf1bd2347c3df4bed8f2e2b8454e864d1a7925be69587e117da0f3c19e896f171221cc49a88951a4d25be5f683cf0f2e37bc37786f30df237ac4b74def8f7a25344a98bb50ff6349e4bf8d2692df25fc56d8ad312de36c45644ded9a4e0e446cac897112a224c43a888716fa0e5c64983751b2a0dca6f5c9350ff637a61c88d249bcf162c6ba4bed8f2e0b8c57089cf14160d141e7839117da379c3c1892d125624d4439888716fa1fec17e837506e62ebc3de840502aa05fc1528da49bcf2b841a2839110f22b1c31b8ad11bce166c6f18aba97db2b841a2839110f22b1c1718de90f0624b443982fd017a2fb26f4cae10c6e2b442a18de78eee2ab26f2c7771561378e2bd8d749a571e5c1e787bf129a254c43a8bb50ff6349c1a28783068a19246954d278722349a695cd2b15c137861ce8ddf8d761e9a61fcbc70d6630fc5ae4ddd853e0aa411b4ddb8ca618026ecc5e103fe184a6d8c6cd0caa36c434c4dd78a3a375620d8dd3897600a2658c8a10fd207446584dd1817a14926e7c29d046d37362c285209b9716146ba4dc981a614826d2cda50349360e17185710a9e14841ba80bd1b05371e43a82fc9b2b2ebc3de81c702fe0a9458586f31b29371625d856c9b872f3c6354dc1979e0bf262bc70d0886315c5c14dbf8ed61dbc5394d8b817a362a68ec3911a3936f621f841e9b770e3c17e4db989d612926d3cda70acd36de21c86651b6b1b1c2ff4db3903a03126d8c95f0c0136be42a82529b5b194436b86009b572b6c2eb8ac89a570e446954da98ab612b42af4da7832615b26d2c809106d368e0b180b70049368644388949b3f18dc10287831642341a6cdc2e31b35367636687b49b370e646694d9989721fa26cbcb0b1b2b215c1294d938d9a1812061c2e30732030a139c39d0f4e09cc1b94d918d7e252268dc2e91a35363e1b9837705de04ca6c6c9e90016003c006890c9b1715c42904c6581b631926c4c5d50c5a17ca6c3c2e31a993616414813296db0b8c1cd8c6b0f4e12e45b68d7f02a605741ba8d8385fa360643a88889aff15dc3f888d49afb003446d4d7b801a24925b6c2e316d935e63818ad29aef10e43034d75887214726b9c1c7164935c6219851c8a33000c003851896db0e5c1398b6d10e11a1634282529adf2cec4184d6d8bae297a6b5ca610df229726b4ca5f0de629826b3c5db0bb21f9a0e0c1c104cd35961e58a7c9ac7024c04b82389ac30a7c15482328827104c4644d5f82460dd2412cbb5111103b618d8cd5104a03b2626c9ed13c231344fc485b8266216c1294d5d958e) (ReplayFast.packedGroup 6 0x1f742e98a0d0cee165c37c8bc7126e08ac3e08ecb08920f5c78ac07b10920832789c6291e23027404d807f00fa02043c183270a86278409080d51e1f0d046c64f0d8d9e10c434b84f3083d3c2e1da83849ba71a8c3434da1960a374a4b5c3cb05d225ac6d083729e13099434e4f01861a0c240b58f009e0f0c24782c3b1076601a2781c30d06121804301816b098e3c0614980689dff1fcc48848118d220a444088cb29dfb098c39486989df33be42b3856b093e050c7758efb84c60e1415f86989df33bdc1318ef90aca127c1c381991dd53be634b856d09ea050c7754ef78716159434e4b97853a2e5a77ac7a50f521ae41cf8bf49de70e1c1c6816f050a01a2437c86f12a13bc6167897f16ee1cfa777c4c902de01a269fc5151a7d343e2af855902fa054c6874eed91ca21d470885f298171af46054eeb93da0034005800f12513ba63de8baf02f60a7c5854ee78042007c2fb4ee580b6241c3604ee38bd63842770cb011686300276fc0cf01ae0522723ce470ad53b764f0800d001e002c4814edb85c20ca418c4ed98de2297a71bc2cd1009327664e8e369bd732746f546e1993a1b82721cc9d1c852e7e64e8b9e9aaf32746ab4cf5993a33d2678cc9d19e133fe64e8cfe810b32740424c43993a310a041cc9d010500de64e8036810f32740434039993a00e201dcc9d00751b9e64e86e68b1f32742c74cb3993a32ca66fcc9d19bd1b7664e86dc968f32745a34b59993a2d62034cc9d00d12cb664e8b2c9633327458c4b2f993a2cba713c32b1c4d3b5e26380289dab14fc48f4ed38f2a166c3dd4ed18976128a767c28b05b93b3614182668b230cbc17085910f0538062698e009d9716941ec87c08f5b0e943d64ec98e2a188a763c1cd05ca0bfa6e1cdc316c53b163928e5a9d871e742cd8d3c9d831e9c3ae85f09d7f166c60d4ebd874207541814ebb825a0f340c34eb9875215d43d44eb78b421efa75ac5a317053ace45480169d631c0c61c4eaf85861d6a756c6ef0d313aae3ca859b0f7d3aa62b384f50d2d05ee0bc817b0f7d3a9e16783a519693a963d38ea397222252750c6f10e7d3a761538e9c9d3f06e40d782fa9d3b0a6c2014e9b814a2c9274cc3b5061d3a5e071831e9a470e846914e9587420bec13ac27508053a4e3c78bf29d23098c1c64e8f907e0762746c4dd0c211ff63fe88949d17211c1074e89857e0fea743c26307da0e32742c3a507aa0b84194894d12a621d443f87fb05f60c641168e83874a100a740c2e106520f4c074831a9ae7073c6b94bf986520f2c5fc4e7f8de630e273ec7bf175e206273dc6b30f5939e66e087a69cef1c2440743e387c60c6c0c187be9ceb1af46a784b50f4939ce05381309bbf0eac6ef4e7187c6037c18d488d8fe22232737c5710a3d39b6207848c9cd717042b34e698f06399e434892a9743081419c8ba112fd119e39e84670c21399637f85a30f81055e20381570805398e37787c09cc30b1c66a873e9cbf07541d082fa9cbb0f8466a87bc9cb7098c34c4e5987aa0c6263dc79718f5395e3c58bf29cab142c2404e538c86074c60ccc190f0539460cc81930711393e41d81d69c9b06742e94e4b859e25aa724c4451895391e276856c9c8b1afc1d387ac98ef075463b4e438da21b3c0344e41840a177c18e80e70fd538fe1b08e3d81aa0c2a71dc06500c61baa71cc44708922c3271bc3bb077a01a271ac8830ecd38b61478e2c9c67142c23f4e3188321182717c50f10d538b60b283c69c570a1c1c54e29870e0a141c64e2785c20e9449c495d872a2572712c73d16ee1e0a711c1890ba5388615081b704a1387e0f686009c3b0e9419e81d31c25386e69585ee98cf0f541708c6719dd386631f85d70de617bc6578e17977a2452658c041196222ea6ffc31b1bfe0f4c4074e158f4e1e941d483a7096622f2709c8e510ea17c4708c76305f5383e1f583849c1712ac2144df19be217ba703c5db05ca21aa675c3ab0d7e1e9a61fc5db05ca2322454c78b0d66175431386f9187e1ef4454861111da30c45c889170f4e0ff439f48a98df21e2c61f87bb0c4e17543598ceb09ba381c48b891511ca2e442f787a5081a382c454852b0895382e25a88a1085138260198e0a9c0f1e2c37c8c3f0f76137467580330f7a381c0c286270baa1acc6f7873d101e22e470485ef11ce250c3d28e0d89660102704c4dd0962010261fc6f90c4e17543c586b3129a252c4a788e518622e4448c8b5d0bde2dcc5e38c3f0f4a1e9c6f7827b035e12d40af880b108233bc0eb4ceb8df2189c2ea878b0d6638243dd894d129e239448c8ceb0bdd382637c878b1c121be431386b31c1a119c39e4e0d80661be431385d50f161acc48b8915122623945c88b7d16ba17bc5b987a50f4e1ef413d842702be381c705c7e91c05382631385d50d6637bc48b891511ca2e442f787a5084215c428e4e078df2189c35982a7053a2f1c475873e9c0b063c07c4e0389ba38060c28b0a9bff0c6c153831c9bfb02fc17382fc973f1484291816f173d2ca62ee8b289bf7190c3c14deb801a003c01b4d838b3e2e0a43cc34510f1356e32687829a8315142a08aae9a57108428e4c75887631d268fc59f0f7531e62cd8aa698db1f744eb4b418fba2afa412c58b0af62afa0dec825072e29241e781bc92f72db41b9488b96820bf20dec9a712ca)))) (q (q (ReplayFast.packedGroup 6 0x1754309409f8d56175c60185f1071e0714184409d869637ea04dc6b717e9020619883d50baa18b410288f10c2501fe3798c5f195d01f610288ee80c3107422f405d8d06285402e89f500c228443eb87df190e28645068a0111523cf2030c09d185e02842e9807d010201fc50c8f230b8630a4617809d0142174c03f808100fa286479185c30a76027c506805d13ea30bc050807f010228647918d7514021a0c50a809b00c211e44d8847f0842128c3128c630e9e1d1c3c1892d177a17bc3558c2a813f01744fa8c2f013a02842e9807f010201f450c8f230b8635d45008683142a22a446e407f8d06285404e8c2f014201744fa85d30b2e026c03f807d01021f6479885ad141a27f4462878f0a1e143421f809f090218943c1892d12562e4443988c10a72150c06d89e1023202f406a8d8d074a2c4c588830314021fb63508b38813f23143ec8a0d013a30bc050805d13ea174c2d687c90d0602040308421087210ac04f450d918a1f64506809d185e028402e89f50ba616b43e486830136020403084791362108421c809f894628044c38ee1141102460ac840480bf0424202405d80ba28443b687870fda27e42a089e080bb3d0c50c8683142a01744f88791185e028404e88c500be27e43bb877b0ba628144f68597184e34e202fcf431e3501767a28683142a024450887df141a0174193805f0fda278202fc50d15e901760488a11013e01747888091125d017604e8c2f0142174c2cb8683142a1e2c3dd8683142a020403f807d13c231c46c683a500ba017c1e387df141a027461780a10ba61e2c3db894d129621d45c88b1319de280435086a5141227a429485c31b2e147406584331122099477b49e9810201fc03e89e118e236346178c4d13cb14841708cc881231a0c50a878b013e30bc050809d00fe01f4040809113f230a42e985970f76253443a8bb50f06356c2a286250c6a27944f08a051e2627b429080bd01aa36344abc3a5127b0b8417e409f813e282449e8a110fae1f7c593493d813e282429f89f91e62286438188dc813f3cfc49e86ef1e7e1f7c508809f0d0628543ec8a190f1630bc03f807d0f0624b45c889570d4233bc3d389e9071e3d1c4fc877b0a420fec7918edf070d255e377895708c61a5c6d08c2f0a39255e79f87df14221f6450c86ef185e02043638f2312ae147204fc0a1013e18943208bd89e8f3cfc3ec8a190fbe02445084f3f9e7e3d1650c8f438fae284429f8f309e8305746bf4f3f941a1a0c3db86f90fc23cf63b58a049e7715d42b987e8932710cc4c94f398ff610223f6c76d0ede1fb279bce8517cd3cd619a831e9c6f0b1c71b4f338d760b3439f4f31814202744fc8c2f0b66174a286c09f01360c9c1a4833f13ca27a42868a05115228040f6866b04993cbe38083e1198d2f7e325803d06922f7a796c78b0f753cae3c883950f4d339e1d38402985b134c270873c8d07028404e8c2d0fb61f743ea8a1119ce1a0a794c6f318f53c9e1ea8b329e4b12842b34c3b859e1022607cb7f18711a0e50c8c2d141a1a0c5008c0f07920f541e789ed13e230ec79387bb0df23c92793c07f00fa02043ca89fd1e47028404e8f230ba530ee50c8c2d141a01fc03e8081129a2ed47938d9d076a36341a08c3a9e4f253c48c894d176a2864506807f00fa017c02e8a090de63c9c4f483b51e162e94134801103ce0524184857f06a21ed44f286a10c92307a793c34116063c963bc8a04981f28643418a01141a027c04d807f00be0204792894d18622ed461d8327066a0d2c1a089ed13ca27a40f6824d181e0c241218625140a1cbc3d883b503f607044ee869914113c9603f807d0102306c3df87c114121e5c3ca86ef0d9a27c44fe86990afe36741c0856b1e4716a47914c3b98763c8e04889f898773c8c4fa8c3b0f053c8e32387829e432df458f87bf0ebe2cca341ca0d185a18ec050809d00fe01f404085d3012227e42d489fd0f2a30a43c1892b16fa2f9c3414f1f84f2100a78ec6a10e721ed41c784029e37024450c4f198342101278bc6ab0be13c462a089f898b33a8c20249ad828a15b24cecc330f79200e287844d1d551fb604e809b00fa03ca048c5290142027403e80810f6e024450285430a7e27844fa87ed140230bc4ce85d30c4a18ec3c08c590b8628344f287dd142a1e2c4018f111e2626b405a8d969e27027c04d821d06ae092a788c09d013601fc03e8081023e04641ae8357017a36344f682e116d30e9473c47ed8caa2da2178c7ed05e103ce090811f016a03fa048c7b70a52028404e807d010214fc4fa80911402378c2e180f30ba526762948f110a8614fc4f089f5133a27a4765c0d50a4126763db808100fa027405085d30b8624b44398bbd013e026c1a0899d142a373428e80bd019610842158891169a07140e989e50cc238c610b8246969b17cc3b182fe81233c4c617877f0c5202445a689e8988311fc7188480969b148406a854313c102464958b7d12662cec4968bbd0baa14a4050809d0136267450a8c2d0fba174c50685970df224dc3e0843f088a2d341ea89f5084211fc2f981cd01212676179892b16fa24b45c887b70142027403e805f00ba02043cf878b074a33bc72b8c03078e1a842b88a090ba6165c2e187bb0f7e1bbc62085650d2d02464958b7d12662cec30485e7133a028404e8091185a) (q (ReplayFast.packedGroup 6 0x3c005800d12613ee63248a4485bb092c124828905b93ede0348fb5887614727d9c06502ce3ec606c85d29f5f19843114fad9ede14827d5c1ef1e02181222ac4550a793d5e2d78f569f531c6c16b875a9cef1c2c73b42df811a022c0348149093e3ea416f86e505293ea63ab874f05293e9e290851d02d6131c0344f4b8ad6159c09e849b00d13a6e1d28e9d08060bec74a822d041e3d2c0ec4d998f160f5430685df1d3509e61d2878b112e25044a68e83080a33bc5f982791dd205646cc4fa588062f0417d4cdd876e33727d1c3511e013cee1a68335143d3bd63cd879915053a6e1d2832905c21ef44a6894b12a621d443f8b910ff60c6418d8bf316223a5417e8e9f02ba12e474d43f1834e0fc407a819a86df1c0c1b789dc9beb093c34c4ded83be0c226abc79d125a24ac5c88b7d1bda3cec6ab86ff1a3d355e1ef8d570f3a37d44078ef49e7724ac5be8ded125a2e446ab879d0f7e2ebc2d0880f16163cec77a4daf879636ba130c26100193e860ce84049f3f24b43c14e678bba399a7cec223042a19ea3aac7550ba53e6e1c5819102913e660d585d29f2f0ee47cac3b700d13c7e2428804988b0c24622830e95e3175c60186ab15e122c63de8baf116109fe13f8f1e84eb09ec13a4f9386620bac0fe8e589f2305240348191076e3e3e12c83849f1b1c6438d800a9f171a5c34e82b90e3203e27c4c0cb0a413e1e7c38a430c6e2b0a7c3c6290c862912408cacb0c86293202ec05d10213bbe02e8eee9de701747794f0180ba3c02783c05d1e0d3c0e02e8f02993b017464e46e180ba1b82721c05d1c852e7e02e8b9e99eb017467a4cf180ba33c267fc05d19fd310e02e8c42801b0174006400b80ba002a007c05d001d1b9e02e86e68b1f01742c74cb380ba32ca66fc05d19bd1b7602e86dc968f01745a34b5980ba2d62022c05d0089011e02e8046887b017421e406980ba01a2596c05d16592c6602e8b18965f01745974f858c6e0814591cb230f053e0e32c871d08ae188a7c0cabf1d562baa2c3c5d50c5217ba2c1c05d0b0e160c0344f7f86822c0a733ce6716053dce06a8f729e2f175c78b4f7d851e07da7bdc33f1bf93de6148830e9af701740078d7a9eef01740f68e1f0c06131c7804f7587aa2b926d7c3351b5e1e0a782c05d1e093dce71e830d1ee30a3c0b783c486230a4c14883109d473a8c795481b903620d26bec3cb1b5d338602e8b190d3103e602e800f1af902d605a80f891d3066467048538656081431685d503a617cc47088e9163e214c5c4831904660ff417d4f6f80ba16242c680689edb1f047b5cc3301413da62c1856c9ecf0f543e04f659ec62bac3c78ac09ec71e2c3ca8abe9ec32b8c3c58ae4983318ec60c4f5f80ba0034005800f11a52cfe19a8b3e9ebb017421c8d750bfe180c4cd84c9052201a27adc4eb083a128a7acc015093a09a27abc05d093601a42c081370ad503ee00980fa9ca7063c72947518ea2174a7aac1c505293d4e12e86989ea31c0c52f4e058ce238127a7c50b0ba53d365be8eaa9e97210c41d4f459e8a29527a4c2050412075a7a3cbf5100e203c41f893f1cc13d1629f8a569e871fbc4204daf926a1fec4958b1f125a221c5c88791072a0ba45ce8f2b1aae341c1ba83730972054c3528bf51d3a06dc6d74e738aba15640bf8e729e7f065405d4f3d86c63392798c94b09fd03be07780829e4f1e2c6468b5f17cd3c8e4548a609e370a0416d4f1398f62d7c7954f11842e0922628c78d18a2323a786c05d0942126c09e814500d220440424eff9e563bde5af89d89dbf2df444e87bf0f76156415584db116127162eb89c49db311143158bdc9d9b294c1748a509d832a2c3598a849ca702e40a34deb80ba002c6f54e398baa38e2642c5d5190939265308ed914b938e6308862d0c4e2922713c16b078d386602e800d001e002c4934e0b8d421a5c4d04e058086092a701c2bd185f0174617498b8c5a262a700c6b31c4d0e5e11583969bc31a8c70c41bd8f6e06f2648c3331e4d272633f89c8865b0cb46484c778d5a31da396c05d02c601a2395c72b011a1cb2658c09919610e5e3db83969ba71acc65a4ba18c6e2e826d0c0331c7106f617981bc84e71e441394d198f263462697c0311a5d12462488f0c98cf0ca46334d91868a394a69bc9851a6d360e2eb8dd293b31e5c4ec4d23867a348a63ac6d918e9355e3c88de0929318b44a44009882a0022699c7991a6530562ee8c14942b1e4450a4d398c5a3642664c6311c9132b604c8e00990f1e546c14c718066380a4dcc7971371318e3cb8cac856b103c70541c1856a0702030c4eb00c1317e0df8ecc989b02e470244e588fa13942404c4780ba0034005800f11f12f0e02e8bc2985f00346ab4c2b87b6341a614c3a5184f0ca46234c1387aa081476d4bff8cce387a5ecc03d069208e2012c01100492d9e3e28566964f1e441cd8e7895eb035450cc35d061928561cd87a694230f5476d488d837e07ca1d7c88d075d28365b384789413099434c4a058eba17ba500c0d5061d27e61d281d31c3a250476089f591ce24cc3c149f18796304a4f6c40508120a7416849e985c20c724f0c5db035e17c24d8ceff0e2524be5ff820c91e31c3c66382a7014123765de85ee918b004c012489198a61ef2341c873060514ee13c827f0811143613b82d08143) (ReplayFast.packedGroup 6 0x3341e09089852a01a2839c1bd14c940f65748adb153e2abc5698eb1088a30cc60a503995be1a9457243f38f9a1dd41f9502f950240b62a18a20a017022c64a903c974f0b8c1c8837487e715ac2b38191192a02341f941f5a0e60b7c7d78145210e159c1bf87b5027a0e0c83183c9084218948058b6707f60ac4042842b085e01a414a85a90f0a07142cb8625174e07d433e81e91ff240fc4e241f58b2e189432d81f4974f40ac81c902e83eb07140fa8ecb174e40b4573500b8b2e0f2421083e707d640ac2d58fc1001e3864490900b11bd421e64a841b010d42167238dcca1072acc551853f15d140d64728c310bde40d27a8cf5114b9420653e832f14cd402e2eb86ab201541fe7d7907d9c8e365a83dd0710ad141e656e870315a941de5448a85151a3b84545507586ba0c2a839cfaf032241c67238520a0df002c00b506d8b56003a824c205165140fe1a0832914f12716815903f20921efc4a68bb50f062712729c1651ca541a683487970f262a22834ca910f362b7a600cacd15be2b946008ae89c8f02dc7234bed95962b745f68ae2a0b726843d3505991522b82824c9cd15d52f5e032806707890b7e16f9063001a416c824904117ad41262fd905697af1e145eb5027874a296a806cacd14ce2b944e68b0716253d560f1829497af416c7d7837f0f6a0b7c64a85670b2e04f4831800d07ce0fb415882b7079210843128bd7205e2e9c7658f55209219d421a806903ba0a527aac625201a189421084350ce201a47aa9026a01b1084817902b0b2e16a482f87bf129a2bcc705cbb517570cd43c14ba7a0562e9c5d58aea974f3cec827903f12562e9c4e64bd7a0b60b7c831800d07da3ebc1bf87b5205632542b38597027a0f9c15b83c90842189482b81c51c1610d432c866100d2413480690590f7e2f5c4a68bb52061382e82d82df20c6003482b83ed1f5e0dfc3da8c950ace165c1f382bf002a0f24210802900ce41a4815867d209a077c82c87bf1ff2382c4a5906b972233ba834c1c50b2e0f24312865b03f216a429080d5205a4194573502da0562f5c8168bab9756413a5ebcac915d22b6c3df8bd71e2d416e16f906320b60032833ca9f155e15045185065954214fc5585063833206442b5505ba082416a830c6a5142940e6809905f0f7e40e44a6505f9546417629f8ab2a0b7022400885211c8e3eba828c9a120a22b2a82ccae715962b746f48ae2a0af0aec82ac25f0385414e1f683ef0019412681590132092412c3df894d11ca17bc4d0905195ba1a8c571504f9e761e0a826cae91fef2b3456f8ae51fee29f2816caeb159a40b4822504b94862b0c5628a711d6230cc6404de195a237845675049949e2bac56b8adf15ca29f44e6820511c22d84594502ba02240aa823c09d147d411604e8a4ea08726d43cb8a8ea0830afc15b8698a05740ac575502fa05e2ba281fc8e111ce2df449987bf0f062ba281ec199032215a2723c163028d0b7e16f8e47011602341fc4e4785be022c00885bf0ace391c271814702c2174a5cdc2e3173540ee52e8a5714be332452a4ff583861dd411343238a82288216fc08d1fea391c1c182df0bf6199c32881c30646089a16fcff5002a0b7c33780290976401a81cc8e5186217cc81a5037a02640ca81acac5154e2b0c54b8445182940ce2f989c914be074c52342df8b560b7a818cd0b0f05271656d8ac9138a2b9a815c78b0f262b7216fcff51c8e0dfc3da87d9027a0e0c00a80110792108431285670926127c01480690cb219c416f81c503c6409e8099023205e34348138acb15ba40ac56a5027a0261e0c496892b177a2df42f99029204d40be56d8ac915a62b9c7588bd7139140b65a189cca05717cc5eb8eb09af335e456d5029958a1c0c5615027a0221ef2811d02315d540960e183230ef9408e5748a4f159a27546c88a66a0430d7c6f6501f86be0c2280ecacb15aa293453d8a6510a70b844295019a0322aca80dcaa11562150451950199546150451a5017958a2b0c80ac79306dd404e64c8ac50bba2b0a808c78b0f1a2b7a7fac7c71c8e401c2b28ff4a01f2b645248ac715c229842eb8d90a01b078c30e81c2a0171efc804cbd70bdd401e2d58566a00b2b8c5758ae715ba37a45655003955e2a9c5568c01155540067cb87b49fff14fc52a4ffd86820b847c24ff99ff2298a7fdcae315ba2b2c1a08ee09ff329445308a5f14b63fde19a8ee09feb15ac1bf87b50f0a1f827f9c3b900d13fc621c847c9fdf021404180871af61ddc7f6c53f12613fae2598d7e8d17093c2a480350032021c0428cd904d224841358067050a1e4c37984a50f6a159c70c85970d4a1eec4a58b9111f61a2c3d38c8d02be12b46bf4fe9827a05ac1c54fe7961e0c625ccc13d17313ace75988de9fcb132434b4fe380d2126c6214fe185760fea7efc18f017203fa7eec62901423f6e5bd87829fb3199436f4fd791f623b27eac2030e0f1c1c3094fd38b6a16c47e0c00d1f813ebe7238c950ad937e62c28ae9065e0e3c28e84391546191c3c1892d10e637e23fac63b06821fd45894d1582523452692c34b1a49116622c8fae9fa319547ae4fcf873628547e6cdb106e93f2e10c83249f93171428e4fc781ea0c927e2c3a508093f0e1ab804902313f06005800f12453efe27a8199057e00327dec83f100d32d61678cb49f77))) (q (ReplayFast.packedGroup 6 0x369a6b2cd651521426e1e78a869f1b2a4457590391e55378688587ba84cf34f4735910d0cce19942fd91231d52378434c90dd04ce15ac29090df0016426c48f426784ce33d412b90b29bc31bbc38d8f8d001a3d7c7e080f91af6247c63d834b1bc1448e69e843b221a16bc2b58747026d44860698fac9d53127c754511f8682299a88ec3510611445e197888aa223366c6bf4e538b5215ac729853ca1f7401c2d790fb0ad5401e24f90068f9f1a6470187cf0e5d443673587e0a1ef15ac2b685bf192905f61b9817d02653ce61678f39126930ee61d8a44a1c30de41ba82a304a53ec63c890e09cd743dc2e0856b1cd612ec69e910d0312022c21c8fb0a21b17040458e6b0ad612ec64a8717026d43de2d690708277002c09d90f700d142665b5896884cf018c09d808504cd41667de81d6a0170b3c5214f6985d229e269ed1170b0a34f46d38dd508e216bc711856a9117222c3c14d3da22e161469e8625223a44343da9071071e165c2d58d97017a436c0b5849b1baa01a464e847505160a3c1428f690cee33843778e0304860c9c84c900b0f062e3c496875f0f2e21cc82c4f69a22e16143da911d20e2365c86d849b193a16ac1c78f692222002c0068f5f1b1a35ec07c887911bd447688b85852163433c858511b86d225ca88cca7114ea29e46f48a76a22f34f488687e0a22b150c50e50dfa226126c86e869904ae437a889c69705721a72888c72521ba1a6412b90df0a41443e54284ff14e144362bd85ad217615ac23885d3031241c2885d10b0df229dc4dc8a8aa2172a1c4dc8a729d67002c70c8c47001a3acc7e0510984ae0214883c2130385440e538910314b5441653b8a6122070cbc17e50ff801643fa880d0dd010943fe70c8c47001a237c00b86b30b0d43f60ee81c2a1f702243978136a1f3022439750f78e52095c34c50f58d6628527b4c66119d2375401490bb0d2e3da40328725032642ca879cb07142943c60f48308a1df14fc55150ed94e222a453b50eba07e3fe2864d0c9216143a62778c94a1cf0a1418750e58b56003269ec7dd1a79438e1ea8a68a1c30e6c1bc50dd84c21a6269ec57b1a7a429c25d90d5a1b61482869cda7093604dc85fc5af0ad504de09b814121a601a269ed0bf21b210d42908d3d0e8e16bc86a50d79686362269ed0bf21b21f6429090db093e10d431290710b2e435c38d8f8d1f8203e47af8d3d1af5435e34c90dd04c2437c12b90d71c31437e0348267019a021286ec0d7019e01a46ac892311b6234c4928d3da08634f286dc567219a15b286ccdd50cf21c5434b50d7801603e47af8d7b1b1a237c1ca8878a1ab15ac838872d016e434e6ac80829d9b325c76650d183a628e2867cfaf1b9a43360c98e46a17f42fc2bd90c8a197289429f8a22a19316ac64a85af20fa15b2863c335207e2942862ca8f07b629ea861c533119143065388a7519f626f285fc57b216115a62b485d3031241ea85ec3cf150942ee6ea8029098a159a85cc3cf151d42de1e78a88a16b074c53250b38016051a1c1ca8f15ce293453d833907960e0a858c56720e2022c64a437f86fe1ea46478ca4a15f2a745568541145d42b685686f90de62b3a856cad10e062b62855d0131282250c47288ff0bde2b145638ac30f1a2742854c25d0d39429e33386710051429604283faa13f313429e509d8d3a1a6424f86ef198e3f02831cab114ca29ec1968a3291bb41447fd87830f1a24b446e8ac48e931e441ca874918d53e1619c8f84a0770d441864de196fe356a6d8d03b14c1367e56e8aa115622b546648ae28f9f070c04247cb86a60c323a4cdb106e50fe605d808287072a3c53d8ad515ce367c526437f973a2a120fac57b03e90b7e5228de1158507d616f81f507f20e0c2fd90410866418c21c837f212a021c48f878521350dfe3e59041166a3d2c2b5808704ba0dfc34c82950e92186c39747cb8f9e1f2a787c4bb0d393716782830e87070fe41c187b5076e0ee41bf8dc500d10e0e852906307f2427c84e909503ea0b7c1e48625070610ac46f80871246249c85389311e1e19bc32e80171152311a787c923124e1e2c04385971af61efc4a68bb50f06150c4818ecb1e1d429e3bd83fa870737542b683830d3942963e6909e9e6f1e2c79b50a3956642862a18a34a13f0fe40fa82df1e4a2cd47a5856b0ace09741bf8dd50f6a428434c8085010e427c3a387e0a14307d41fc87cb9e9609743e58698a13f19bc32e872ea137002c84d43f9a13a418c1fc90630f9a41c6838856aa13b41040fa5099951a2ba453189d905c642266e3894ca0b30bf4529500b95222b5c5728a6716060b8c44543f395922ba4573905915a507d616f81f50bf60fcc844900b0792189421984391f5e421c0a2891f0f9e426c33186530cd61dbc84c509b810e249429f85a91f75426649489231242005c46d88f92092425e6198eb0a10f2cd48438566a113023415b82b1192a26b42b6808506fe04f42189088a12b002c27689ac9dab3b5449850939d3e3a6a830ca8d15b62b9c570906114c5424656e8a7b15aa32045264fcf85c63f3a847c9311daa2492839d073151d35a66b48a66a1172a1c37c8a8aa10b2a3457481bd14c50fce80583f307f2023464a908b210a15b2846ca8d14c60b8c1ba508ba0160fcc1fc82df05620adc0fa85fb086610ec0428521019e) (q (ReplayFast.packedGroup 6 0x35247fa85ab043d3fd63f1877c86df40ac0d6836b0ace43642418c9504d644ec04684cd03f6089c3bd912920be3fd41b79135955614fc54d436f86de44c2894c9d3141e2b6c5748ad3207a17741ec83d713ba1c0c03d88ed10ba23ec128868e9feb34343c18933176a2cec82f8ff514be281c4e58acf13122aac56e8a9b088a09e43dc86169feb34343c189331676277489847c584ae1f142b390d9192a09640468ff493cb095c68585fb047a27943f087b5076e43642d585a90b5e087c3be50f78b56415286cc5670ad612ec09e80689fdf3fbc53c4b6787aa29d24f2c2571a1608f433c81f516ce43dc09e87730eea17ec31284bb192a01a4046825922763fd41c281fb0cda0e3c1db91231fde431c3c1892d126621cc59d89e51b613fbe56d8ae122522b9a685c23d04ae19e40fa8625210e165c6a489ad124a243447c892107f216b449187030c371e4c5c743f9806e00e4193832f064a24a211ec25703ea08f46748ec507f2342c30d8265001a050c1c64d0b8cb2196c86c461b847a095c0fa8d0b0c361ed466e8697077212ec0344d5184ae44fc7a54d0b847a0fe468586611baa186c34b4d0b847a1dc41fc82570cf207d421086251aa2165c3bc861b1a161a6425d856504ba01a4290816b070d3cde3c58345171d354659a8925121a005c46d88df124e0d146a8897e87f308f412b81f507f2186c67f43f9847a095c1fc8d9d076e0ee433ec43b00d10fe611e82571d8a1de43b8865719d219e40fa86250cfa165c68584bb0aca0e1c1c6828500d205ac79b819707f13cde2cb90951b1a3f047758e191e6e03e2685c9ad0d2e249449189270dde342c899467d84ae195459a8fee847b44d412b823d0cb242ec6ea8da70c4a19e432d89ad0cfa00a403381f9228544e656d8ac514be291c53a81d30b2119f62108925121a237c49088db0bae074c1a289f50be508f689a825703ea3ebc0a181450ee237a433e8661047a42ea661cc1b0de6330a11ec2170b5600348a0825f047a44e233ecfaf027a19f421a8069228b09641c283b70fc137a621090870b2e37a28a1c5ab22834154110800c9bd3249446f8017124237a4491513584ae19e42fd86510cae3ebc21d8143028a04f403487710c3a44ec89a913f876e1ed289dc259038544d604390870b2e40ac3bc86250c3a415489a8925002e2484685910b8de62e3a85ad0b5149935463598d511259423e57186f315d53dd67ba8a76a0970f545394f8f91f61a22666c3a5199934b6132838c8cf3095c0fa8679098a146c2c18cbf9e0a32fc6e2490394e20f5482546798f0a19e2345cf8f00d119e629080cf1d96095c47181f50d1619e448186591baa42ec6d387e31a5a432c4924d2d8b561d5c89d490383ea095c47186790a421a2c06789031baa19f485d8da70b5634b47f7cfef123d34b60ef821720a9240e33c8521019e035c76584351e0a01a41c282590eee24944818543126119e6290868b019e3b2c8858d2d1baa19e402390bb1b4e1f8c2d5908f03be003412f821305ae0e1418282429a5b148488580cf01ae3b2c31284350ce21f647828069070a097412c902b124a2484843890311f2236c4918597069e34b2885c68b019e035c33a84351e0a01a41c2825d04b2442c2d690868d17033c06b86250bf610ec7838f0500d20c9c1c2838704ba09640a18925124e2484843878d0b2e16b4491868b171e005c381865111f144f60e285f6a2770034110825f2273186c16049c993922c1c601512f9592290c814912e843f003410f9054a26f2b6c04e8a46a0ab41540065135924641547e051338f162e3a898ca990a7e2aa2897c34b171d44b638b8fe2a2571a5c889872ea2531e34666894118622ed45948bab15a5448e5798a7890a72a1451d8a8710a629a2885c085010e020c75950fb95aa2b2c5718a4d14f6437e37c8080a16322a4542495d92ba2baa83dca37186e294277bd0db1f5e3254735c08b1c8d139e06c808b09ce41ea62dd1131d52316a12bc78504ad25765488ad715ca293c4ae8a7c9ca73bdc5ce4df9936a1ea269ecb9d16be31ea651c205194525ae1ca83a514a5095e2bd825684cf1ea43d28ca50d4a2e74545425784ae42c413347e38b52159a12bcd3d1cd6099c12b86510cae1f8c5258ae115d22a343cb87b5071e0b3c3bc896b14f11f8e12b8d3d0cae194473582670c4a1ed41c7843b193a37e43bc87e292d7392c4b58893049e2df489486988fc734348858783126a1fec72987e31475394e0de8a37079e34926fcca9115ca299c1718df90ef229f23f1ca6907aa349212bcd3d1cd6099c3da8439071e17ec0fa862521be08ac333843b1d52327422f8e5304ae274c5468a9f15a62ba45708a63155e1e5c37c82e3079e111463d894d129621d45f18c31110e2f4c84683730ec2048c2b585970a72373405680bd060209bc3f142578f6a3aa422f8e5320be095c859ca7f0a7e2a0212bc7b521f63aa422f8e530efa3aa412b878321960c9c6e680d30196448c884806884af3aa44958b7d13b2165c2b58165216601a412b8ce122531bbc63d50df8f6a10e42fd867b0e8e1a641428cf502d6373283fc0e31a35099e86f826720fd432e8658d410a862a4a893c3cf14fd44960ac84089dab002c76a5123985e37ac192510d8d4a1cfa885ca8b037a298205cc0b9006d437e133808b192a) (ReplayFast.packedGroup 6 0x27e5de8b91013d105e26e8531082e112a884c18902c206aa87bce210d1d43ae0e98f169f57019c7d54fa39f462f5c88e50e586960d3450d50d7950e1c0c54450d398f6294a65ac8ff129d03c61ca8cb4806f03c401b50c98bbe1842616cc2d09ba245c6188c148fdb21cc5c88a150fda2d8a756c2e91f092226444894d06e61ef41278eaca1770e6c17183729c83178472050ab8a8a28826e7c2031b9d42762bd8ecaa12b1514519506d894e01a281bc5f903e940d625c8d7ea067408c7b0878b15aa29ec37c8f66a0471efc3dd8f750df2412a80ed0ad0f79403647d8686a00b3cb42fc8efc9b3f25344a58c311722367c5888db09ffb2e4458847c58f8a2ba27fdc3e907ce00327facf05070d2f865f087bc9fdf15ac2b3813d092e01a2662c145166a38a42c141f192be33140f84d7b801635ea76ac00d001e3b5272dc71b1cb53e5624f87190d2d3e2e0f78dc49e6f0a3c2c14f2d83ea3bf62bd851c9c3b0e1c1c582b704d1354650389cb131209e456e4d0b95aa29345738a7b1ffa2992662c28f071131fe5698c1515b52bde00781430add27161d28a6292630f3c6b2490d8baa2f4a46ec03b006e14f2395ca7f147a2a646518a6a83eb15ec0fa47179c3a25020fac78503e918768099034886316ac2d7800e843f087c4de8a5e843f26f46a78a4683eb087c20d81f50acd10b625c87a686df0f2c54241f5843e07d420d8257219107d60fa821f083615b409e82d38f6a10bc7ca41f58b5a087c20d82570ada369c1b781f5086610bc2108597200a414481586250e2e0e3c78287a7201a24ec5be877904ab1efc1fc8c1b1ee907d61b7821f03ea10ac33a41f5843e106c12b836f0e5615b409e8da703ea10b4218867b0b5601a400782d304aa0b0410c8ff486df087c20d82571b4e15b40fa836f0e2e1d5c3a3841b0ada0e046d385ab001e18741604717827a1c5a3e2c3d514f114ae5f38a7086df04f438b838108660dbc2178f0486df1894210838f0eae1d1c0fa836f0f8a40ac2cb90330a5616ac00787cf84320b0238bc1f5070a10bc034825520d919e619a8af68a570dbc3e2902b218e1e0c4e28b8f1256412c3818b7d07f32f9c53a42579b4e3aa4889800e847b31fc3dd421f8f0a087c11e82570cf207d4312852b07f2237410f8ea9047a0fe40fa8257198a14aa1fcc257043e0fe438b90a7097615b41c087470d351c5e1fc81f504ae087c29587cf126208f433c86250e2d1f3e78485651a591c5e2108d0b0aca0e3413186950e2e434c84a43f98a56165c10f82570cf207d43128cb70f9e429c0328067097626b46d387b5124a24340428927010e0fe43c1892b16fa44b47f18fc10dde3cb23e7c23d126214ac10f82570cf207d431287b508423bf43e78716926314ac10f823d0cf2095c0fa86251d5224c43338cc511bb342c25d8f970b5a342c2b28d2d0b2e0e3412e826300d205ac6a888dd21293546492890d11f2005c491892707f21be48994cc58b5a3cdc89549318bf614ac10f82570cf207d43128d511b3a24c47c58265198a070a7c5c5ad1dfb165c77e8f378aca0e1a77ec9ad1b4e1a5c7c58925121a248c49386ef1e6d3546295821f04ae07d468584bb1a1615941c6825d00d205ac2904d0b8ada0e0434e4931847a10e433d48dd832e02ea3e7c5c1028a3a1c84a452b843e08f412b867903ea10842b3856b1e96354425d849f04ba14ac46e90a7070a09740a18b35051e1f3c0a18efd001a35ec6238d8d002e0d0487f8b43160523762958679043e095c7a5825d0ad6050c2b3849f047a07d42108625070a2cd4147871719fe33cc0064717924a243446f88f911b6263c0e990d68a57087c12b823d0bf614ac333866d0ace127c2b581431e96097434c8e03166a442487e87cf1af6247c3b98fec8a57087c12b8567093e15ac0a18f4b04ba1a6470185fb0cf235441358b35047a189489d8925124e263c496892b17222df429586650f861f3a295c8f9010a00d40158679121a1a6437785e70cfe19ec3998717124642741eb878b1cae33bc3dd818507aa12e4360892912021dec4078eb51261087e10f87dd11b9087e12b852b1a92369c68581f51ff6237410f90a700ce19e412b852b1a9215b409e83c686df2b3456f89c915d5087e1b7821f0cf2095c2958d491b4e08f468581f50c4a3fbc1c28cc512be43da7f7d013204640ac2cb8421071e44bc8198adb13922b9a295c8dd047a0dbc12b8d0b043e404c33c81f50842189485d856721b219c42418259070a0e3c1db828f2056408c7f7901d131e40cc3bd852b03f644ea819c98f125a2ef4809912f206642d42f9501d94c62b6c5738ac915a61c0c5a7452ba026408c4968933177a2cec80e89dd0c2a14ac555501d95aa40dc5614fef920640744e4913891bb08f410f836f04ae342c0fa862511ba35246d38fef0f6a095c0fa823d043e342c1b788dd1a9215b409e86750c4a369c7f783b7086a01a27f7c597084240ac8028fef20b60e3c7fdc38504be43927f7c941127623945be89cd13cb42b43dd48dda28a43621b7c7d904ae342c10f823d0cf207d431286770b5a0dba3e2cadb15ce2724564436fa02610842b390d909061dd412c81dd22760e140fd838f076e41447fc90eb1fde23747fd90ab20b5087e4f287dd047a17ec68589e50cce1f1433282570cf218941b78d491b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x28414d873e82e340140b88acd15ae17543a78ae515d2276c50b91850cea118c33b822b0c4a08fc56f86a30de2105c533911f1efe30647708fdd1c4a24cc49581cd0962246459d8b1f0e7e312c163840d054d105e56f857f15ca2b345748efd1d96108451a834d1dc10a9e26880411172210c453880f041a3a04225423f82e240145668ad70baa1d3c5728ae92322299c8978f7e837305dc0d24171a30a40143a786750cee08fc5648ac3158e1be44e189ff045618942a4817120262b143c981b91452105c52d83470f062e3c496893312562cec5be8c1516523ac426e8185054e20642988a0d1ccd105e2bf834d0f0624ac5be8eb1079242f45d288e3027a105a0dcc7930df2270c4ff822b0c4a152484e8a5b1efe0d04496893312562e3c59d8b7d182a2ca47588ba309ba06141eb81b90a62206220bccb91d62165c1e490bd1e162d1c2b341718c4a463452d847514520d1c3c18933125624645be8a29068e15fc5618ac70df2189463d8a85082e1a8458c86d5165e1cfc09e8f4b0b2e172c3dd87c102e21d7c1fe917888eb2b1c561918d14b615fc37c80431efe24ac5be8c7b150a105c3698b190daa2cbc0d48f4b0b2e16a42d585af1ece45bc1ab8a70882f15fc0fa9133200108fe23a8417047e46142bf8b7289a7305c7584475917a2b4c3a78ae10df208fc20b9185200a19d479686a11632365c77e8da3019a11d42158b8b124a134c2cb8c7b0f822a341e48d2c917b105c11f874f200a18942a48f2d0d4222f44e38ad114ba28ac1a38783125a24cc4958bbd11f624645be88f9202642b456785ef1c4a1cfc3c98d83183630e42588bb1172e39b44598cac91f3461445e874f1e5a18948028675047e105c2bf8b1914ba28ac1a38783125a2ef43508d971dfa368c0b58167019a10842158b8b0ada357c2fb88f90b521a4c0e290251a5922f68c2823f082e15fc45e8b739b2e3bf46d18fae917b1d3c8028675230a08fc20b8f2d0d422c640a68c3d08c618946f48f7f0df224b44998bbd12322cec5b98b5d0b0e37bc39e893703aa12c445e4de98baa1894517834722d930f65308a1d0c4a3bf423a8c3d069a1e0a45ec4d11179283617081b888c3093c5aa44178e9e105c570919315b61a8c56990ad200a19d433b8043047e4614312857f09a631ec7588a8d07921f143bd8357141a0e147cb85070f6207d4265846108f128363c9824f011e009c5aa824311fa07ec61889dc89a7189450644178c4a1d3c8028677045619d4231823f2326404c20b90ad0a9237a452e8acf06821e4c35184d29bd337a479644d39dc21e0c7128b8f125a12c426988fb00821a1c45c83c31cd937a635090050e9e19d48c2857f0c4a19dc1158463047e464c8098417008630f46cb8f891dfa1e0c21a842b1dee0c9c86386e91bd20a441469195842a090a20bd0ad1416273c5688a6115b20d0420b4a0d929a253c4728c31123228328c9d1851e5a463c58c4d5f94ba426c543834107220b8c3cb8783111624b405e88871abe05c28c7c0d31b2d30f637c8625125a24cc5de89191676283639e84f70c4a175437c8c3d141945be08f80f31bd60f9c8a5515b96321ed263fc0d302e122263cb83cf07220b8c444423fa00a1d3c33b85490c4a08ac179918f15c24274518919118fe46142bf8ad30df2175411f83b5151a45bc63d423fa00a1d3c33b823f223931fe56d86a30f262b4c37c85d514f21f141998eb1129a252c4a7895311ca30c447d89190ff617bc2f88c7f197a1a1c39e84b104ea13440eb8e6d116a210211fc74f200a46143da83f715c22b6c35186750cee189411f915aa3231d3c8c290050cea46368c6915780c6455a8adcad30baa07140f485f100d2238428384c716c2456c23c518fa30a40143a786750cee189484e8d971dfa035c0fa8435231a1ec4374901303d230f488e88e71266413a230c493092e11828c6c57f163207d43da857f193a1ec4899c507226503463da907501a22c6220bc793082e2e3a8acc1e900d1258e4b19158a31728ac2a18aa89e2b174c2388efc83731ef446482a703723c528c4c32f17f9461e13281c2a30b1d3c3f05183868228728c0caad11522ac28bfc545154545f60fd8fdca2f7108477e42b7856e0e1a682ccdf0e36341265cc793197145e605e888aa2ef0e441a08402a2eb2a041718a56a2e705644f6516fa2de25328b8c57b0fc6375477e516f91ca44b28b6d12f0f0545ae05082a70f794576365915ca2d3069c7235167876243c21cec6bf073a332a8b2c1dd04b60a528b1c4a112c545865ce8a86a2bf126c7844f3f998a3cfc005515d87620b6412e81e90529456e21f8c7e88931c342248610960f34e45839148a2b3160c7a54f5584b63d523a7c74f1e59455e2c1915581ae14828a9cf052295454604a8097080d03e600580f8a29f13443084ff3a29633747f9514d993a1ed28a5c387070a04f48a151498d7e0e9c665514784061c3c0505145897217ba8a1c25d00d1024649a87fb125a2e441d480910f5144fe5c88bbd0d7a161c25a8c8ca27300cc0188614a267126c2654ce78592339a897c92d177a44b677e8c3d8c4a108461e81f4911b0a0c446512b887e036c29e51298fba2b52455c4d91cd9105e38187930f063f74496893312562cec5be8c151d622e8c26e83d7030a01ec40988491156083420b81b91191) (ReplayFast.packedGroup 6 0x474a91ac0cb0a4548ce6ea869ea4630d7c8b3522f863621ec7e2522d8e4a1a7a915c87f17f9314e3c58c530f7548a61ea8a7aa44f2b94566863d154548963d486b3204d488e5538a71065a28a2910cab314ce29f41968a34a43f2b945278caf1599487612e86cb0d314826575920914f535766ae8acca4130f549044ced80ca33b290cc49f2431486e2eb86f3196948663918b56a42f09641c54cb58f2632d290ac6f30f261a8c2eb8cb58d0e32d461c521394b60b84538521187aa30d2907d1f7146548362ee8688a41718cc60f520995d62b2c5718a4d00fe2b72609d19314c1256656b8ae514fa299c52783a5059e08144ac4b2f95aa2bac5718a7b14ca304c526917923b60b844408633040a2cec309875d18691136170844c8c8b191454b8b2f1585481e3c587bf16be332a902c2631965480e1ea8cfa91231e2c448520185b60a04145838483ef0a440fb4fef8b063fba8ffcef30ad547f63638e5aa3f72a145438a91151622a454751f984ba390c34e4fd79fae1a1a5f0c78b17c146068c08aa8a3ef28ac51788a9145147d63189096a3e705ec20251f194fa43b453951ef85c20ca46e051ed95ca1acc5664f2394ba299c5328f2314b547ae03280630dd947a64c489cb140e20128f3c981138627fc40251e585ae086412542b7856e0e2a609cad514ca29346098a7aa3c71aac52f51e1a3c2412c3df51e199720fe27f2cfe51515477e61782dca33f467c5688a450c962a6284bd097182947763518caea3b70ca41988a368ad315a45304bfd86522ff28ecca7114ea1a8c53b51d787f60e128e5d1cb2096472c65c8b66a3ab1e7c3c58c532065474e159824aa3a30a4c1e351cf851e3bea61acc350f7937066e087a8a39b0bb43f55039a0722b5a481cac3158e2b3452186331205472e85687c0a3930d7c33982dc968b1bb48b68b44a38f1b6421b48eb8de223aa8e2c1e7230d470e03181ef16b147067828069027a38728dfc9ad124540e65758ae515be29f452790391f6223ae319904911d6307a8dec66b23770d7c7bb51a38c0a07d430050c9888e4322743c2e10652468c8c94af78ff6101a4b1c2e107aa0ca47f345c187de170220bc417028a3a1a2e0c1431a5a02242e0896309422bda20bc72904c6105c250869ea37330c443f82e11d0221ac28885131b421fac30886fb102546de3df87bb07921bbc67f51938f160b841ea8329232546d62508265010546068c08aa6a1db43b453d51b38fbe42c28d8c7910f2e2baa456c79705d222b2157c24d04920abc11451af8c4e32bc4758c369f970d5c7e551ad959a1b3456f51a39b3239628a3c94b13b1247e005800f001a247a48dc50b123545161e68ba6a1ff1f6457049f9867a27e203fc6a300fd3e460088f909de30d2c77848038f2a200a865c58521952436315890ca09318cc8244fb18e663ec2498ceef12613f9e18d80e901ce3f9a7a3cee71e8d3b7e3ca8ede99633b9c6584e158132385279fc00f21fd09563db82549dd3051479f4d99806236624fcc64313f1303604b8ee880ff1e4c03f495986522562078c79101e11d26171874884cf3034133437f981a0dfa7c8cf9102953bc631f8ef0927f3b9c49f50cf8f2e468a6e9c6271ba508fe313823e999b1e3466650cba19e3bf2759c00f1d653ece0b68fb29e1b1a4c786405d84ca0172478c62911e10e5e17983969fab18b48a34cbf80ce32fa77bc51b1ded3f0e2ee8fd495e31e34578411b9f86046a593c2e3164d34160318d04882f1ca420b4fb18c1245127d3c2e31f612e6e3c88b9a87e316e41f8493185263e9a455c36b126112ae25588aaa0871dfc8654fd38b663f4a7acc08d1eb139b62558e6c9da31edc821441b88363b42777c2931ddd46ae04a8097081146a63668600a34f1bec5854f958d8e3e528d2c0a721c1468e1e78c7b1a8e2e9a8d0c4eb08fd467e8cf86390c6229228cfca9d0c6628f28cec1ed223930262898c08a337111c536519986520ccc50e5197a226317c34e4c0785d20ccc6034e3585d238d4651519390d609e28c8cdc704f146361478068a30b0d0c51a4b2f8c72290a2b4ca5b0d46297a273c39116b5112e802844b0af63bf45978dd503ea131c273856892b3256476d4d6f9ade2f4a8bccae30df22baa8b7cac70df22b3287cc08b21f145b626486eca21f443c5665145a15a1bc456f506f801a41ba899c28905160c3a897c49b0afa159a858d0b115211ab600586aca16342c4545444b8fbe112a86ec9411995431e8148acca17715ec2b35071866e0c7260bcc17130d3f361748791072a3cac1e58fcc9ba70b1c37e8dd2a04b07bc3024fe595a229dc6518a489f9f0cd453a485b8806101414c817510b53d7e25a91449e97296c2ea8a5c889740142254f15906a0692760c5831eae159a733c1a90ba504ee86e813b010927462ee89d098c331840504de997563baa6afcb2d050a0f12662c98113fe2b1c5428daf14e130f63d287a9072a3b0260bc49b1fc92ece3728f2c8897112c597867496e7239c4998f7e965f2e2c2bd8b2903123c52594c57b20e128363c88fce8e9f1d3c569496387de331404148f99b1a0e6c7af48bd8f2242ea453c49f12c51d3e6518a788d5b003400788de88eb1ab44a443178c2a0c5c434444b8fb205c220bc3ed19fe0212153c13317660b4212bc4a104ad08fe59d89190dfa)) (q (ReplayFast.packedGroup 6 0x2a7a42fc1370f8a16a46f1903c89530e4c4d68597026e12a45728ad115c629dc8e5894d176a2eac6e58f4089530e4c4d684a90c5e191c6f18a988953165c25491cb129a2ed48278783213a2bba254c5a9026e378c82f4393935a165c09b854915da28144c889d3141e2b6c5748a7915c21f145648ad30de21e4c35191cb212e3db4661921b1296253c10582cd09ae105444388fb12322d5439e84a9091a22dc42f87f300b63884092839318c528164d68aed0b2e04dc7058a052099382e5728ad914ee42b47054a05826e15fc57685971dfa108450249ad935a40247c48ae2a01326b42cb813720122bac573902b14f6095419a894d176a1e0c31286471eba2a82804c9ad1f1316147e490cb08763ebc81b813d168d382e3c98e0a9e873d0c49f4e0b866a2e3a4d6c597026e26b483490cb15c62bac8048ae6935b165c09b857b0b5216ac2d789ad15ca2b8456c8ae314ee2b1c556879317ce25345da8bab0c82150c54e8d970a3a28bc7d78f891c1526b62cb8137135a41365758ae72056402656e8a7b24920cd488549ad8b5e16ac2bd8597026e3f242108d491f5e365c4d68e0b0c7a2812705c42b086a3e5c39687b5050e0a441c29141214928168269119140a402460d8fcf129a382c564500995b62dfe5d58b7f1ecd3f3e2eb86a32012306a502d04d2232357437983d515b63f3c5d5892d125624d45de8b7d0ff62f9c78e8a04a4cb0ccc518526383de1802837c00f20dd387e32b8e1e9b4b05d40a78da4a4c313dc645525f8d5e1ac44034921801e002c0068920a49b3854645524b834a101a91dc1e70c012dee3088b7b1755488e36d875aa3cb2cec61b5171850609a2891c6470c9228f24d4c96f15c2448c563496f935225bc52551658c7a2b845638641153918f68b2863d153d459631d924aa26b2d640f58068a20b20f40eb51038dfa0282879c38f1a4941f636691a9206e18127f6c3a723cd3cfe92b8a991d8319045614e23872221e21e3c5130eca0cd41e38fe69bd3198491d4c6b9e822d0e54c864715a104de3ec8136962f1d4c1568698913f3e1c3c147cf808604622e0c21b0b7f010c12345ad86ae010c8f24189a426440a0a3c9e71a4e278a09dc2d70f9d04de2d68b8b026e02dc6cb41379c4616b42bd856709361f5c09d8de30faa2e2c0918f25162e062484e8efd0a4210840a385c10eea1dc43e18aed026e1a847f6924d07d7413c4968bbd0b0e44d20a3c1470d5a35ec0068e47002e454c31d877107d63cfc5a18de88313388c2d68b8b0276378c3ea857b162e3c940a387d71dfa108483e808303121dc42e984730b5a1f54711857b162e170409d8b8b03120f042e984f70fae378c8798aed031e3b042b385210eea02f46d18ecd15de047c3c18365125a24cc5de8b9110e624642df8c6b0dde1a448b282c30e86227c882507d9b1a35ec00680170ee2311c5b98f3e828f0224394907d028d44d66628acaa25f010c62051238c862922880cacb1b122932879cae115922b9c35990f298d73564350858714b62a146358aca86df0dbc52d50f395c2298c5468ac915ce2b4c8798c849ef33bbc7bc50f595962f2c56a441786ce09120a3c089082e051a873d03f15de298a83ec06500c6261c37684a12201388e09d857b0b5a2e2c6f187d50ace1b9477e8c9503ea022c28184eb0ba611fc0b081ab022a365a5c3cb870f05227e5718a6107362a2a15ac2b5113e39b2594cadd0bae2b2a2dfd0e715a9112e229841e86df29c41b7922284bf298431d8a5a82831984122413b8fb216b412f912f0af62c5c06c8b8b1c46097c2d6844b225e15ec58b87d702821f545738b8b02463c945468d7b0e521dd453c813b0d423f32225c14104be1f5c20b85bf0b8235ea0a0c7d920fa097c2d6857b1e4a2e2c3b890f508962ca476081410da249640414b298b5a2ca487ac5ad04be15ec58b8b8b082e050c3b98ed4a0fb097c2bd8b170b5a159c24d80d91716388c83e50e795a2297454390f5158541f62d68b8b20fa45c412f857b162e105c76a4c5f98be439a6aac1ef1aa931ae50a8c6b0d4215c434b8f250ad6126c09b50ffa4ae18d431b86c71c3e28f27f6cad5150e3f345394fd782d62d1a12fc77304bd3d0631786351539097e2d6857b0ace120c3ea87710fae097c54f8adb15a62b9c55790ff0bba1e3437886a51fae332212fc25f0af6365c77b851c84bf1f6412f909d20850f1e1e98b0e84bf44d492f87712262097c54e8a551efe2e4c666425f8fae16b42bd8b8b0ace050c3ba925f0faa04f40a287710a92097c135878d15de448c89886350f0624b44998935172221cc59d87fb1b622c445f983a5199a0b8435791ab220a26347a0425f9fde0f1c034849304be3fb292fc7d520c9497616c81e90499496e1a08a54a487490c532525983ca180292bc6290c6a2a5a928c62f24a12d1e37080690f6a0a3c300438187022d1c3da5255868248f2829c2d9049a0a443ad425f801a097c8298384a4a70d747bb52518c8e2a62927cacb14ca3644526524d95ce2a347e68a78a497191c54b463d8c7a2b22924cae30c762b2a923cd0d111549165718c1f1499490e5d38a8ea4832b6c56486ab15cd440e5659027220548fe3208643147948f61d2888aa477086c31152399b8a0ec4141838aa46f0cf450d48a7874a47ba2dfc5bf0e4e229a8e9d1df1c06) (q (ReplayFast.packedGroup 6 0xc640c085df0c2e37643fc853f01c6039c6d087e50036373a01ac1cd1a7e2322015c34104f1008e14082468033142c338847e802f196c764400d840a1ef461a894d0ec601f2005c017023e005c3b68fbb01f2247c14185411dba1f5c3ed8fc11c321dbc775800f001a002c01a8023003200ac6f5811d01aa02f46c6847d87aa0ca417090a481f303e4141c787002d03e6007800d0016005c15888df0ed6311c399847d01f21dbc3b482831dd511f6007800d0016008c33991de8507437c7e041718cde38ca08fc7df20dd00ee06981a90231005e6bd85c7001a002c0078283002e1ab401d88dd0eee165c62387731f821cbc37c800f001a002c3c18b8f12561e5c3ca879316fa234c468892102e21f0201dcd7b0b8e0034005800f0506005c7dd8ed50a863b7408f803b1b19047e007800d00163b2c84e80d50ae2162c4fe85231c321e3c21c8b0911bd00ee01d8eeb1af63eec2a18edd001a003c0058ed50b8e0a0c00b86ad004637ac1708783125a24d45c887fb11b6237c08f8119033a1ffc70c8fc516260f543c78fc1026e234208fc0bd01a6222c91e838f0722249c469858b0faa1ed41fd8b1919b20e1201dcd7b1f76150c76e800d001e002c76a85c705061ab401d8023023e0d5c1a980f91b1a1e0c4968bbd1722236c46f81d30e0611f42108d890ef2311a46dcde71aea378c70c85711d2627f2381c7790ced047e6bd8fbb0a863b74006800f00163b542e38283002e1ab40118deb185e047c08e8325033a06a406a83c91b1a1e0c49a87fb080a3f14203838f124e0b0c1678de70b16236c28e87b5048610d458c82910dd1171e006800f0016008c6f5832706820d346c68bd51db90a0e6bd82830eee3aca141c2831af63e244fe8c470d5a0034007800b0076008c2e38479123e3b542a288dd0ef63b742cb8fd31dd62bec3ca851d0a4636347b7858b017a0b841978e1911162e3c47c86ef0e06487449044798a1611e22e3c9fd188e1ab4006800f0016108420d85c71dba150c2a28fbb123e23743bd86650ce2165c7e98eeb11be03e467e8795040a1e0c5c79015125a1bbc4908bbd0d2e1a842c345c793fa311c49284210d5a0034007800b0076008c6f585710b12162c28d85c7214e386408e853d01f21e3c1938ed50cca237c3c18b95125a0e3c1d28bbd1b1a2d4c6c44925883610844fe800f001a002c7658d8d124a3b54332867111be03e41a281d31b12239c4998ff2924b3b2c6c686ad001a003c00588dd0ef6165c7e98eeb0f2a148419780d3171e1bbc3818c4312410a0e6bd86ad001a003c00580231bd6249448f8ed50a8a23743bb8edd188e1dec7758fc91ea610ec2e385211d9602f40698d8d168e01a467c8b59065e0b8470c8283051e222c1c588f88b8f171c6104f53801e0034005891f1daa23747e985a913fa1e542a28edd0ef63bac2cb86ad083600a476b85891d9636341978b8f0dde1c0c34b8920924b0034007800b007647fa356c00d001e002c01d80230c4a249462386ad1af618d43178f528d5b24946238625001a003c005803b00461f7c00b86270c621ab47f8891ea3ff008c7194925801a003c00591ff0ed624928ffc00b001a003c01d86250eee008c76a8eb308fa005c31d84390d593fce3c18625001a003c005803b00462c0c31a8f53a0de38cc48f4eb3801a003c005803b00463b54285865908fd08f63ca859b0df208f25ccc06304ba3382494c6d11ea5178e28885e3119105c609b8fc1079232cc12e81711fc601a424d86971c861b4c759877907aa3baa0b8c1371f820f246f5800f001a30bc0058065027a3fcc77991ff1c32165c1ea878b173224a419287790ede0c9c62381711af62e3c3148ed51eba1ab2942c38f0f69308e1ea8c230f7a1f0406d875d0b2e2dec941c43f0a79023e013808f048532ee2c48cba9d473a8c680528197ea37fc1e882e105d60c7c1009058a4ff12243828686972b2e543c151bf84ae46fa86ec9fb026e285a709ce1321b949f65be8be6a4f72f9c536527987160e140c88e88a1c70f241c288aa9acb1bbc90d48ab9aca22ac8714cfb99f629ea4eac9d515d549de55a8abf0d562ae293ac99f154949ce1ea8a6ea4e3266c034526f9156341a221c20508861bec30b4e279c52389c1c34cf98b5233e2936cf05086a2bea935cbe707aa48ac4a6526994ce29f44ab8aeaa4cf3e5c1c3521b98f6438c3de51d78f261e5455c51cb92ce30748b14e2f95823d94717409b8d6a026a8c0cc31074a21d461381c506520b8417e80bd230146ee51a91918a821db455951818cd61db43b58ab30a42180456b87df15ca33247b786d115bd450692c8068a217074c31f86b31c2511062208443161911562d88454a197179446450a5874a4642826cc9d207b10d429350099aba443a7c4c13702e13db68c08ab29c17077c10a824881ff004c07f4c8f977a3c5c0e68c771722175c6478c031ebe0bdc1d688c91987201c69f8d7e981f035c334c0631f590ac63348f5c855b0b6c15682b107092bbe33991ba940b0c2c78380d7052201a23fec3a5059e1ff420149ad90fe09e21c9c13707262bac56e8a7b15c64924379885f87aa303c5d54393872616142b585670b0a04dc77e8dcd192a12ec77b8163011602347cb838123ad05de0bc8177063512a6128868c872726b41c984a915c22b4c42f86311bc6) (ReplayFast.packedGroup 6 0x49b471e4f3786620b8479b4b258ab615640a8840f1649465e06a87ca9fcb3f948c2c7d715c93f965ee8a8b072a1e443b581010ede2a2c1e78a4915a2282c4e78a771fca0ba41988205186a21f443f870d0e1e221c44b83751b4a101286cc52d240d01e603b80790e2141d63b78a769e6f074c6714c5580920d8476585cf18a92f465e882fa99c709e41d28ce297bb1f6c5714b158b0614742908faf086a1cb2298c7df03e90d661af80d51d9641d479b830c83eb1f6c3728f2d0fb641443b581371e3e07d4193835f06b23c8c8f882e11b2e3bf43b680bd08423db45b485308b97077412641f583ea365c77e857b0ede3bdc7d780b70b9643c481091c1085e020a2e5c76d1dfa15ec7d78fdf0fb61dac09b91f11eda10846cb90511e3e3c8c6d182e10a622f742b385970b962c545f78adf15ca2b5c5668aa30de23b625f7c3d5074a481a5eecdd5192a138c02191a08a6341448098aeb15ba2b2c571907915aa189c7e78bdd0a6237c20fac1370fb61dac77e876d1eda108482890131e3e07d45758add15962b8c83c8ad50c4e2fbc7918fcf17ba14c46f8876f23092fbe3ed8efd0eda365c84e8ef71e0a10d480d41f58fb61b9477e81f51b2e15ec77b8faf028602dc8cb909d06be0c1c8b38f0521b210d421785ab008e020c5f7800aa32f1f6c6cb8f1f026e1dac828838f017a1dbc8f88f2305c20ca473c518585c247c28c0d199143e0cfc528514f87aa299a8a0c06507ee453257ec35f15f9442e0b5828f060e0efa78fcf1f026e1f6c81550ef94be1e4c5334f1fa1d61f445a5cb4b1e3e2b72875d1d715be1e6456050df8576089a853c7df14ed41be37c9210801b182451b8a671ad60f5400650438fae2b5a7f9c33d16260e9488589409fe3483c51a4fe39fc648dc50e4fe3867e0d2451b4f1f8f322afa474c7270e52002a0cac13511d20e1c0ca853c8913122478f4fd79566143c5604fd3811602243984fc7879e2a0a7e0ceab14ad02ee05d80829adb35b452d4fbb95220b8c5334ef59dea2a243ce8ab89d332aa42cd8ab698f331e455a44dd876a3a641c580b702c6137245ac4d904a2217445a807b0b4212aa7dbc665238d3e6e52386ab148528662cd89d88b73032450c45b78b6e16e40054f9589e2065c0054f8186ae3f1a491c80f0cd321844f6434395220b8c2f3867f0cd2293c1a186a1235a390c3688aeb073628544a088751f5a02f4069918505f90d0e33482f30bfe10ec1a18aeb1f0216146e68fd71b390d0e30081c50cd2293c5488343146a0cf46e185710a42034c065892286872a441cd8601038a19a45278f5d15460b8c1a182fb10ee1fe43ef8bdf15c919a67ca80cd8bfe180421d843303d607840348083019a19a27cacf5d15462a442f3867f0d4246b45758a1512822bac3b7918114f93e062ff8601232e257c38dc41b09de1a6238cc7190e36002a7adcdf30f493d5e31386fb229e1cf27a9c5d50bb6083a792c5e70e66487c52784d50c7e322a2e3c08b0b8d267e4cf8c6714dd1f9e3f384250fd13bae34c84ef0d393ba634c869f097e128a226c44d17cd3a461f38e9082df034c0b785209dcf0b3c31f8232924714746b8843b1c8645044914edd953a2a8454b88a915313b561c5838503220fea764c6f91da53ace67e85211ae23a4e0668082966b3c9459a80829c332b5c53e8a4f19462a426f5c265071505b67ca86c723fa487434b869900163f8c8da8b3502da3ba21eec70f07ba1ef2698c5df1a610b7616e808923a5008e0ee802321f9114e2298dcf885611da69ecae715d234f454642c1945e150c556422180160884130872505812bfe0148aff0105363682190669af7303c0344cf999f228c47e88a9f0eee350267ecf6f1f6d062e0c585d299f33f44674c777208519f630085ff03de19f266cca350de628b2623c6571eed1d663ac8ab4985f3b9c4c04c21842e070a5eac7230e4a002a43dca77067628ba3acc63b15751d4e3798ae0897b131c264851c84773d94496892b17222df43d28f81156100e65748777156600e428590ee80731ddc5598ae90072196c38a875b19be1b2c2a19121146900e63ee87590ea60b6401c85cf047601a40d48a350eee11ee2a18ab284771c5411d869680730b6438a803900d21a5c25e823b8976147201cc2d90cb61c54032803901161a5c43d823b17aa1ddc7ab8ab3083611ec877487b97aa005a01cc2d705861de453e833515d6002c3bb8ab300722a4443d81fb1f0643ba01cc2d7001633a43bc83fb00ca1c5467f86971eb613b424e8017007204e477985d290f7340443d926e97ab3d5c7ad471d8e3e1c740054b859562150c5194b538f162e443218b0b0fe61fa448886bd227e1c443d289278966322a2dfcae718a62ba220bc5bf082d249628e8521086a248606b8068923f34ac77048f98ae235d246fc5b500150066021801891bb2bd40f48fac91b703543ff48d38cda494a468c02f006227a44d747c18f760aac3df46df8cda1b7a381ca7d1da629b2356c739081119be5c28c848b8f02341fd40878f821efc3ca86f91575021628e8521098e1cb2041c087010a020c00544dd876a3e6c7854283898e1472140ca970d462a6a0c0c64321d5047e5c1870d09ba185a07cc76305ca0b9c3f58d2f10261c3c309407d8de2482a00dc92b163e081419c8933167618dc3098763063a)))) (q (q (ReplayFast.packedGroup 6 0x33ec5f48073055226b48f18777250e150c755818f2553427493b52a78a7e4a963bb9286a5472a243558a84a5374a6c92052a18d7a1abc562529f89e213ac2b348df8b62237a94ec65b043a188a94dc53f250d4a6638e8bc30c451416282847e9d83495c760529795861aac56752958f3e33ec4ff89811386480c4d65293a4824a463ef89a0a1970bac865528f8e3a1d6a946d28b158a1afc8f4528b8d621aac8f352898d561afc5038805159d4a1e55586ab154d49fe54d86ab152d49be828927f24de2932923d247248149fe7cd905124df0d2c936c7df2481491e3ef9050a3c7478c52d418f945a1aac51440b98172063c84a40b98172063c0094e8d97061c3474652378cc23e2288bca5306462a345348ecd222d48be3868b7499a70b8419783ad19a62e528ffc3d5005547963c18763125a2ef44398d4f05fe46ce2108dd0a2f716841ec87be85ef17545de8b9111922eb417b87a68a4f3dbc29350db8c0219f40f781e722ad42c61e9907d8342101a191c76b06453b463258c8a9753168c5d449b396621d8c61b43238ede0c8c4d9907d056229fc62a8a210a821db454049b3950e0c8c51d8a690fbe2a2c52987d715221be43198ed0864741f43b68a81056229fc4d98322a0fb2a1c3eb91b3245d41a63358600936741a45418a87245e1e7c3ef8a8f151637344b889ef13661f5c54890b10df21dbc90d8a690eda46f44a68a8114a621fc2878e86a0d325c44f789b3026e0d645488a530fb62a3c6cb80bd0ede11f4534460f8ec6183c18e4ed1867a0b841ea8205166230d4440875d23c91c5e38b8b109b9b37347684ef5a3fe3bd2768ca8f136a04dc4cb4dcd9b9a1f6c54687dd0b0937363ea8a9098471be461145858f2e2a2c3db90691a123b443af875d0b0a45ec3da8dcd20fa442c3ff4dcd8b0a1ed41c78a850c76373486d924709360d0491b5247817a436c445849b246f4534529517b8d423b6c58c8a85231e18ec510834d160224b45de917b0bdd48d6270829f101d48be3ed8a8ea45307ac2c7466982b219a2908c70f2415201689f88f110092c7635b83a103aa384458e4c6987b231a2907c70124170f5c3de51ff826e41a28fec849041d1f9e6b385f10bde07343f351ef94e218ec53b51df9c8619f28eacf6f0a39474e3ff858b2393034c6b886e119fa496406551c783d6032c7d651c18a4235c406551bf8cda3d72592c01d164926b619489ac878f14441e351b585c248ba811c7b7204539063b18e409eaf17547ab51b1826e46fa8d7c2f3248d43fe2ea91ae98b704dc62d47fd867a1ff258bc31324dd0f763cb83dc8567177493f414b85662c5a0a4d0ff1e81033e38a8c428107033c04141398272020a09fc13f0105031e06380828197032c04140c98192020a0a2c145010502de05b80828147028c041401380260522008c01102954256008814881fb004407e501b96061e0c31b8a489e7b1dcc8bc4beb8d9a0d0c5738e430b1a14846ba80d3212a2a824cfc0d30b1a2faa1a1c76d0da2390c8908931211619ac7b08edb0da2390c36686c70d4216348ab8521010a1dbc3eb816b1bd63d9480d8343133e295c5368aad07aa3cf24cfd1b10b36267c52c51b1a046252c5c891b10a822c4452a51b196222872845c66b1eb93f8e3dd89d9211505a60b481611bd525660b78a2e92631dbc36687d70d421b1c76d8f610562467c4ac88ab0792390c2c686d1126232dc75949599eca2cbc4ac91b1131a273c5058ad102de29845248a771fc608144d651b192b246c45288a3914e61be475351b1a3b63cf40068a5c9e7b33bc1d2893b240e2df43de876d1e7946b69148aeaa343453c52851818a82289a8abc58d1d65418e0f381c29fcb166c1ea8a6c9ec3303c7214f3d8df23a6276dce43192e3b6c6f1918f1b1926d68d889b5151d3b6e36885830d9e16a42b5872d0a4137860f09106992f390c6f09157192d378636886cf0e5a365a64bc6d10b06390c2b585970b521dbc8c78d97017a1a4c09b86cd0d8e1a84802876b06862da45328eff14a52da67688de1192e22ac8c0894d16d221fc83143438686299a6d4cd2d1f7e2d5a349ce43027a1b442c1856d0d260e2c7f48b9e9827157c6d4848e82df1dbc53b816f14c2304c55d8bdd826e2b9450589cf131a365c05e847d17b9304e0b78a610ede29dc3b58ad11416273c4c687d715ca1e543b68aad0a1e166c811894d10fe1f6c7438ae295ff1bbc76c4afd871e456a2dccae30f1e3d8409b8aba82df03542918c1318aa16e406a836115ea38f457e81e9010610bc0b780688b73004400992350b723b2c0f684c515fd2cae6ea89931dae1a5a195c2e10baa0cac3168b2a982741d41588fe515760c4c76d804317ba1dac5688ac70baa304c79e8a610eda2ab43b48ae51eea200c2cd82e91e4e475485886a113420e3c77d90210452472279ecc130ed62b4456385d517ba3f9455d878f1db608ac4e7898d074a0b841948bf323de2f444a08945017a07540e6886b0ff63cf469f819d10ca27b27f2cbdd1416273c4c681371fca2b92609cbdd1416273c4c687d715ca304c55d8fe5a13a365c53080bd08f9304e5ee87d715ca15c43b58ad1158e175450589cf131a1db4556850f1d96304a76dc7d705623f924d6c9ad1db53f963b78f7517ba2b945248a771fca282c4e7898d158e3cdc53083612333) (q (ReplayFast.packedGroup 6 0x413c4968933125624d448c8b3b16fa2c7c3fd8ca314a616d452c813714ce4684244878b1902003408f92111ea20244673831f0dde2f9c06f859716a605b452d45b594c616d43c7892b16fa218c2cb85b317ce299a431ca6312662cec4958b1f1136036c31b820510c60c643b192830c29226e102831f10c71dcc8a74781943a05c453185430e631dcc52b45b58a86295a2d8c17114c628742a185b482e31dac51b8a5114ba08140228a1d23b61cc452d862d0b621da43b68a672342295c071831f11022cec5e480a1087e05c46b545b18b622872398ca1d056216c652a85410eda295a244c7b7234229442448a5d0b621ef44a68bb5013a296c5288bab0c9a19a67e88a548b6329443db91a10912297450e875f0f161e545328a590b6224ac58f8b330b6b1ddc52b45b194a202745d58a5b0c9a372c52a44898c6e12243af8f8489131ef41bfc94d176a413a006ca5d146e1edc530863300190b164548ff314890ae65758acd15ca3fcc527400d94ba29448ed800c855b46b4597418f8dfa469a0b9c6b31e5501d64d0879f24da1e7c15680718efe01c493f82c500e6404c4d0879f0f1601d4496893312562e4459d8b7d02e618947c486711d1a49dc7cd917b1d7212220b9c07124fe26842858075126a1fec4958b7d12662cec496878b058a01cc80986a10f3e05cc7cd926f1f0e063c746848907b205ec66384070dde3aba0c7c07302e63e1c3cf926f00e249fc4d0850b00ea24d43fd8933167624b45c8878b058a404c35083a90f5215c42ba815924ee1024161875b0dde2e3c3088597087e159c874847682e70ae41a68173031d0ae6162878b00ea24ac5be921112662cec49688fb00e6404c5f492a1057218a456289ff20521ac47588cb918f60f641bf8bf5251a382442a84d921ee2eea1bfc07124fe268416282b90c522b143c5807512562df44968b911972142c2cb879f07521ea42b885750ba649dc5c5873122110ae611582c50f1601d44958b7d242224d43fd8933167601cc80992a113421ccc89c8e8d06fe0f6415c928d031e015402583a90346248a1bfc2c50f1601d44958b7d242224d43fd8be9254226843999151012209fc3f4928d10c605ec95542b9857208ac1bf91e300e249fc4d080c924050dfe03a892b16fa24cc59d878b00e6404c1628e8d2272484449a87fb125a2e445da8be92542268439983a517e646ac01583d9251a203c02a8668857301d44958b7d176a0b143cf835706ba33ec90191e3174635420b9c07124fe26843cf8327066a0d0467d91e30193010c705850b1236120420c80c9006e047203ac1730f020b143148ac500e63e1c31287b700e249fc4d086a10f3e142c398818f0a864a1c44d8c0f0ef633ec9018ba312a61fec03a8fd30b6a1d6c16182d9080e3dbc7264075858a18a4562879f19f62e8c4a58b9100e249fc4d0850b031e150c94387b7035601d41fd800b0b6211542e98cbb189a15c47fa837e80eb2fa4162862913fe4a8456286b100e640a43c0920300ea1fa4431879f19f62e8c4a987fb0c6e3e1c31287b713421ccc350829705ae0b443ad84031a020ae41c792792545226e398818f0a864a1c3bd8c5888a311446e7473180e249fc4d0850b158a010c240842b086a226c8138c5906ae1cc406980cb00d2085416c8e0498b3409c8f18ac50d6201cc81489ff13860b148098be925421e7c67d9203252a464c44880750412330a398c9a100e249fc48d80430a161edc162807319ca06740d484d300d2480c82985ad09e61cc244dc0d506ba49747d6417380e249fc4d0879f0f060c9c937834d068219c40c791e3008649747b78eca80e301cc3cf846325224904760889b00e22eac3bd8cfa80e31e7c94892410a8a063c0b9901113aa2fa44958bb518b22df4035807107b200ac3df91e30b424aa262cc2c50f3e4a449208173202227544958b7d2422118c0398ec1202624cc59d922f227224b45c8889b0a524a84946804b07521ea42ba88190ef64782154c61505521842604c3d923e5226e3cf92912535210e1a98e3c8f4731643d4462181960472244c07320260b1489c8be925424a349448fc315890b562ba8cd6858b4a5c039c79f25261e7c03982ad93aa05ce3ec89a080e71e7c3bc8cfb066a2684350878b240601cc0488bab254e189493f850b055a063c3bb928700ea1bbc3ad82c302ae225c449887f16fa2f9c755852d24ee2ff484e91e280eb0ea4663889112a6056444d40738ef2480c3cf8cfb00e625344a98bb50ff62eac31292a724fe01d40b982ad8a864a920b9c0771342142c5f4879f0ef233ec19a9151254209fc3f488350d42063c0d284071f8a0b0c16291e30eb63e6c1ae891b0c42381203ac9a100ea05cc38e8be90ef2480c3cf8cfb066a01cc4a987fb22a24a8413f87e9106a2fd4421894d176a2eac312887f0c121a84285875b058642c42038d01080606e40bb92a3071e3cd417581fb041e3e0c115800b05aa0ab203acbe90ef2480c3cf8cfb066a01cc4a987fb22a24a8413f87e910c620d45fa894d176a252c45f887f0f162684399928d00ea1ddc94385430b46063c0d28407080a3f1416887a323c637ec7c9909d158a302493b84890ab14aae168840680e71de4901878b25422ebc039806b00da4a32039c77924061e2c5d792a100e64a3463492a480e71de49018cc70f3e) (ReplayFast.packedGroup 6 0x29f267dc76f127221cc5c8876904a629f43358a150d4218040e28c2886ef093c1bb4ce79722395c44383cf1736054c67784b90f220b8c46485530aed24e63ef8b9119de395c25c8887079e2e6c0a982e304e631e41cd879110e622f46c582fd06020cf419f801f036225644058b13127131e64398b910f220e6c1718c79141e335c6778e5719ce1a842b88a0b162627fc29080bd05fa0c0419e81c520d2278a673cc7919b31f7c5074cd78fae285a668ccd1112d332605e8301038a468a661cb910f220e6c3d4857110e6361a63cc87317221e441cd82e306822fcc6c582fc98b314fc4fb41b58bd606d25bbce6f17e5104e208841295ff15d45ca4a2f9d8a002a4cec253149e0d14574495d96ee1d1249cc84103b124c635989f8917715ec0a190be914f0a3c0b5806890c70f5475546f38f761bcc3de47fd9faa1c3c1eb899c8f133db463c8e990b3622a455f471b945e29dc6038aac8de73f9493943778e361a721adc1e500d10ae6290851d01a62c64169425381e204863ef8ae481e31ccc04f8253159a1f6c09080f10ed624c415c895f06b61dbc4ae435b9e121a64277872f057e3bec7168d2c8573094c49c8acc824303c41298acd0242079c49c40f184a62b340788121181e436c67e878903de16c40f8c6050866020a090c733013e094c7b08acc81e31ccc04f8253159a03c472186d122ad03c61298acd05720ddc45d8733013e094c56687db149e0b3c533833d05721bcc078876d15d6012409080bd03e23d94453886283e315ec12b80ca824304846cb8f6482430e9419e82cf0ffa2fcc1e489450ff610240ce812102321e241ad8fdf03e21802379caeb14ce0e947dd86f312731e1430048bb8ae210cc37ec0cb0a411bce0e28fa50ede22aa1bbc253159a1e1469442b9946a03c48c88aa284a7094c379426f8842179c04f8aa30ed62cac57f8ad684a7179c3b5879f0e662b5c3b682530572299a129c0f118aa4062092c4210bce2a8c13192330dde1c9476c8ad681e3293c50b899913b6118c3b58ad705622b343ed87df15d60ae4572809f14ce19fc07881251eca365c6078efd0ede10d4215806922a6020c12e90df03c6070a092c7df15ca0ac456687db15d61acc3b58ad7149e18b42318999024a239c5de8943122a3c9492641258ed62b5c15887df0fb60ae45338a4f08c62b345758ae50d6618b42ea8bad1a7217bc0e281250f4e0e3c0cfc787061104965278ae5059e2bac3598ad70c5a285c4cc89db1286251448c87fb04de1d1479286fd0962010445c88bb101e1fa40cf83a908120c9c1a4830d01aa28d2078c2cf0d6618b42ea8323136a0e5479580f11ba625044a1893b0df6239448c8885175a34e42f78745039212c402088b91176215440787e904a60f3409283768573293c19e8ae5159a2bac15c86b3074a1d7c49c4bdd8d321a7427784a297671f5c3ed8f6495df33cc3974a078b36314a1aac38507d20f9c00541f5811a02242e1409f8fb61db455981f514ce2bac56f8ae50d4a027c4a08f1f06aa2a8c1d2876f14fa0b841948e79017a365c5b78e2f0bae2b321aac76d15662b9456f809f128230c4664876b15ad09be60f8ae483eb027c4a188ff128230c4472899913b62b7c572865f1e3e1dac3b7876d15ae29f455985dd199241245518a4f0fb62bbc5759051159a07d45a8920d175a189c5608e2f091609bc0d882ed1e85027e04f8bb3181e281c3ed8aeb15be2b9456686a31e3e3e343d28ccf246215c41c780690a3a1484810842f0105027e3ed8aeb15ca281c56f8ccf074e3c7c56686a30f4a057c5d985d7142e26644ed865f149e487c31f8917122a239447d809f1e2e3d7c5a8835503922fd46bf848b0aa229f43f282ed10d52ece3ed8aeb15be2ecc5724a078fb62b7c5728aeb140e2ece6668a66940f1dac3b791bd207126266cb8e2e90c71dbc53e46f38fb62baa32fc76b17b919761ec81a11f8913f655d86f3157107460708eba824f1f6c5ee865317662f74329865f0cba18943eb8127211e19740e88a9d10c625620e8cbdd0ca61f5c6ae86250cba197c09390511e3e1bcc52782b91ad207443eb8c59154507463eb8aa318060e3c71f91ba824f1f5c6ae90511e3e2b6456e8a4715722b7c7f982cf0dfe1c0452f8127191a332c8a485750ae60e3c3b691e915560f6471f8c6919b2254c1a481a115ed049e56c8f1f0fae2b7c54d8941128624ec472891916fa227464584fd198617bc2fb81d1024e15d48bd91e8824f17643b08a071312272c8bd91e90fe62c2c45b8d67091e049c2ae4cc388d22a6a62cc5d71282250c47289190bde11a46454be982aa34da5eecbdd17d242b48214be98fae3ec25eed0ad2309197632e90ad230a19748568bdd0fae2b7a5eec65d215a1bc48214b9fa2f22b5259bc0d30a3d2cbe53b8a75189629ca4d0c5e70efe33dc314803915ad13b64d082b70ad615b4276800a9343050c59b4213811a084c82a49238f261bcc6c1489ba2f6203c73b8d1e90c71db42a08aac8f032f7483a45b59b46389a2d8c30d03de2e7c1854595818a000c8d244898f2a1bfc2cf8b8e82db163c1dd858f03de05b41874171886618120b6c58f03de1654370851b0c09047e52891db146e05c453185b1023e29943c08a6709121f746b5411f946e05c453185b114ba18dc5288205143a476c4f389691356))) (q (ReplayFast.packedGroup 6 0x192435287268b2b1ca450786d713ce0d1432986250f0a282c026806f009e01b4025806b028e47a43a086550b29194e3298a0b0f0b0d14026806f009e01b4025806b1b5a479c0e986430cdd194e1a2804d00de013c036804b00d6051c8f486490ca61d06037806d00d6013c025804d23ce349c42688388e53172c36b89e7009a01bc027806d009601ac0a391e90e523c7c1d2833d1d4a46aa394c06f00da01ac027804b0d42376c94546d7828e1b5c5078741061a0c3c193838f2356226448c87df0e52282a3a0c6d7141e03544ef81470fbe282c394891d0ff60d248d59151071e30444f583d519ad1ca6026806f009e01b4025806b23d21ccc32f809701321d046f786a10d46189430089fe8daf0d2c36b85eb0eee27da36bc77f012e1ca431286490c86193450589ff13e633e478186011f6e0d4c35086d71b8a27ac5098ea313dd1ca6187838f19a246aa0a3c1470ed6283c1a5872913fe194c50586c71aa60714337864d1fb227ca329c09701321924329897f038a24cc30089190fed1ca63b58a0f0c86189e3138771142d1c9e4ae897e8d03025c04983451b2919ce3b58a0e8ca71924329897e8cdf1e0c329cb711ac5189e1a58097012a1e0c49a87fb080e0f543bc89ea8bcb1f6c50745cb8fb6284a0a3c5cb0c4a08ac04b80990ed61de43bb8a0f13d627dc19c853f13e619645058783126624d448c87f90ff637bc3a281471ac607142f2830f0bd7150c06a89de8bcb02541c786ac8b97194c32a8a0f0b2b27cc3bb8c5887e326fc76989ba86f32bac83c90f486c7268431d8ae4862300d41a28f9e8603020c290426f8b0613b2129cedb168a05f612e838a824b04942ba8573101504963d487a507521af4405409f84a6027c3ed8aeb0fbe2b948458acd0d6604943b78a7d06520bcc3b58ad702fa3d946cb8efd017a1084337926882fb027c12987df21162b343b58ad70baa1db455987db15d62b9435981250ede29f419482e1074a2c4473c8941017a2622092c253013e1f6c5758a6706be1dbc3b5876d237a29f456b8ab30fbe2b342ea8ae50d66189c607812122ce07a454889b515ea0d8c51a8b1f180d04867b78bb700d1027e551825302421f7c572809f17661f6c575876d0ed61e145598fd715ae18c40668acd02fa1acc0928a6682fb1dac56b8acd0baa1f7c5728aa30c621db455981211fae1dbc53e8bb304a61f6c57586b3060209bc174851d152248c47b7409f82422ecc3b5825315460484572809f0bce489c3b68ab31fae05f4533835f0a8228d406a83111f590d8e470893b0be21e9c0e2838f203d0c066f884210a822bec51a417d813e2b5c35081258baa1114129822b1332276c3ed8aeb05ee2c441d288ed1282374c5e488e51c5e381c2f782e105ce108c497409f959a1f7c04f876b068504860908acd024a325c0be412584a615ec09291a282fb1f7c04f412583c207ac75941219dfa15ec12985e70a62375480390d51b4e1f8c0058ab3024a1a8478491b0822319cc1b1918f0086032c2e5806881671b9c36d9120806b00d409080b315d20bcc88f8cc281672e4450a879107361ea425c811104fa007c0598c79110e0f3c45e8b9b02a6202c3f8890511aa339c13e85eb0d021b02088c87305c60e6c1808b910f22362c3d440b398f2221c4398b910f220e6c1718a150f52333c6ef84b9016615d40be8c93060200743f8880b103e2174088859482fb02cc4438b91073600d43998ccf0f22377c3d48a15097231e42ba801f101621742f28553108215c443982e3119206d41158397133a3532059cb910f220e6c3d48a150972377c63c887302fa0de400f80b3068a4442059c17d06f22e4450a86b30f220e6c3d48ddf199e221c059417d9722048450a86a10d661e441cd87a90ae221cc1718abd1592332429040b38166054c7d385e503623a3c42c40b3803e2e4450a86b30f220e6c3d484b91bbe333c63c888705c61fc44058939105a210442e88c903b2179405981b102f90de65c8879107361ea450a84b91bbe333c63c888710e60b8c6498301068e00740ae87f11016207c42e8594806b21cc1718b910fb20fc41a08b6b0f220e6c3d48d9b18f2285425c8b6304fa016c48388071afe1c9c4e78379006a1b02393cb910f220e6c3d4887307e20d046cd8c7905c62dac50a84b916c609f46bf880b10ba21043f8881f05fa221c66785950bca154c464810f036a3ce44bf45e58f220e6c17183751f4e0a8c5b643f1998604841f883cb14f22e443c8839b0fb21ea409b8abd0aea285425c8c7913222b846ef880b10ba1fc440f8ccd110e21cc171833d067e16543bd83011a5224e446443f197221f643cf8121026e285457086b315920bcc1b590610d42221c45e8b9b049e048c34c869d0e4e1ca420d800b0fda0cfc81f83f114610de663c8b910f220e6c50a87a90aea497c25c8c79110e1e441cd82e306f2347c46443798f22179435883789a5304dc0908d2917221e441cd87a9142a12e463c888710e60b8c1a08bf716d6366c13e8d7f100e143c4dd8d1e9a532af42878aae961b274c4c88b0c86f3221c699868106f1347e2a98d3f03623e9a1bccd1506f100d6439879107360b8c1a08bf71dc600d2090c7d7024124e613e8fbd0369048667d893917222b3450a86b30241340649c81370af621cc1cd82e30a4202f417e876f0652) (q (ReplayFast.packedGroup 6 0xcd407842f5812a274c3c186250c6a3d744db423d805a1dec4dd4235965a09946af40f18ef626ba04ac02d0eda26ea016c09513b61f5c04a89db005a274c31781468133266c67e4095805a02544df850f006200bc019859b0a72231c59d8bbb139602644e9862f0c6a18a44e789b71b6e270a04cc033012a26fc287802f0b3614e45f1894d0a5203c41f8402d812a26fc2878031005e00cc01689d3013214e44638b3b0c2e1f5c4ed80f18df21f7c4e7402d812a26fc287802f006614fc2a189b7134603c447688f3167621b449985390b36276c01689c30baa08d43ea89d70f1e2e443c183270f4e23241c782f51c7a26aa11ac2350faa275a11ac9c30d66051e3ec89ce805b00b47ae40f1805a00c40198bc91eba270a04ac57b012a274c01880330a7e26dc6f189c3194e150c4d18ecb068226aa04ac13713b615ec3ef89cf012a268c3ed89d71152270c6ba8541136d025637c803100663b2c3b789ab135e0ca446882e120de22043ae8b3b0c3100b601880330c4a02544e185d5179223b45de802d225a26fa016c02d13a600cc0188625012a270c5e488f310da00bc28785390133166c3eb809e812b00b44e98663139e19ac3128031005e00cc3eb80f10df2185c479886d200a26fc287859b0a7100b63128031006602644d5853f136e00b44e18bc9167624cc04a8671131d02567bf89ce805b150c4d1853f136e02644d586650cda10e401680948133189401880330a86268c04c89c317922cec499866f013a269a04cc543134614fc4db809788722bea04ac0950cda14fc4db4095939e18243bf8625134e19ec1a284390a86268c4cf86050066390c4e58fdb189500b631281c5005a2bec4d5402d934e00c401683450caa08d2049c2eb239901be6e689970f3a2afa036c75d0f1e184455b406b84ca097409f8135093201a2027c08901160d5476a404da44a3232013c02703ee1a62025c04d0096013c035806d00de19cc69b85e5142602544fd90dd012627cc6f180970e4d024e04987290a8227da04bc14719b102560a38a0f0c4e051c50787d7012a285a049c9df028e283c66b8093028e283c31380958bca284c035806d009a01bc025804f0ce634dc0a38a0f1152025c4ff8631056227ca049c147141e024c4f189fb06b2279c86e86530bca284c1d2878b012a0ca41ea80991b161e8a04cc5e514260e9419491ab1782255a04bc72913ee01ac036804d00de012c02786731a6e025c04c823c8e53051c3b68a0e8e4f479c4548a0a8ce7051c33946d7865246d22f2c1470bc917ae21c899a846f05b4292843b193a0c3a0edc63b0d4638920a3c5eb012e01bc036806b009e0254025804d0e52051c69b81db112e101a0edc1db0126278c36b8237141619c42f58bb50f0618a47ae89fe846f17ac04b80990e4d051e39481db046e282c2f5809313c6025c037806d00d6013c04a804b009a46fc8f38147160108de3bb89f70ee2285c394823713d617ac04989e3012a150c4ef87dd0cde284c4f38fc5236a1e2c449852d24f9076e4f9823713d617ac037806d00d6013c025804d0a7e27dc3bb8d370c6a076c5d54729846e27ac1ea86d68e4f1be43178b7916051b5e11b89eb0bd6024c4f1806f00da01ac027804b009a285c86e87730ee227dc69b85430a7e143c4ef89f30cde279c17091bf23ce18a42ea87d514261e3c73445cb827201a22cacfad01a633f211bc23713ce17ac04b80950b9624d43fd91ab080e16541c783910792284c4f7858b0f6a0e141c38681850e02122e5c5eb0f06172c3bc8a028b97189404989e30ef627dc2a189df0a7e27cc021823713ce18a47bf89ff178a282a11bc5cb13be150c11b45cb8126172c4f1466f81aa23722f5c09313c60d3419a834113be27ac4f385cb8ef627dc2f588dc8127172c507834b012508de3bd89f683b7025404b814795ee24d2049c06b00da0134037804b009e051c69b80970126172c507863703b61f74509878312661fe411b820513d624d43fd866f038a1a044ef91ab0b2a0e3c4f3835306111a062e58a0f0a8627dc035806d009a01bc025804f028e34dc04b80930b96283c31b878312661fe411b82050ef627aa0edc1db00d601b4026806f0096013c0a38d370b96283c31b822b14161be46f78917176a406a1f2c6370f05076e0ed8a0b0fb2285a0edca1700d601b4026806f0096013c0a38d370b96283c0ed89e70d0208143ba89ea83b70bcc2e58a0f0dae284c035806d009a01bc025804f028e34dc31b80970126025404c834b160619bc499893512321fe43fd8c8b046e46ac20386b303fe08141ca81db07ca223c41d46d78faa285a32ac7f91266406a2e5c5cb0fbe282c035806d009a01bc025804f028e34dc31987d7142e1e2c37c8def12262df43de83d50ca71dbc4f54595874a46aa0c0c42b0a39051e2ca876b141e051c0e2804d009e01ac036806f0096479c32181808c4f1f7c50545958ce63f444f9864d0c4d06061a5866e828f0134037804f00da012c035814723d21b5c4f38729141e165450981810ca627fa0c0c34503a6190c0c0884d1ac5194e026806f009e01b4025806b028e47a43948a0f0dae279c1a285951426194c50586511aa6180c026806f009e01b4025806b028e47a43948a0f0dae279c1a285951426194c5058655087227ca32ac5450166277a329c0970132) (ReplayFast.packedGroup 6 0x303c62a85b119fa26940338fab03de10cc2f28f070612020c33e832311560a1483182e917ba07ec0938c348c1f412c5228ab71d0a3aaa297ca3f1436150451e43378b36460454a412585620dec3b4809f0eda049437c90ae824b08143dd894d10fe30c43098cbd0c2e1d8c09289791526289419b8c351ce2183c1f080dd088104961028445144614bc83840939eda166c3c48aba805b00b4049404b809604924c9c04b161924e602589389313012c7724963805a012c8ff495f80963faa4aec02d009639f244dc02d0096226a0c7c02d0096063a3f3c04b005a1f9a4aac04b005a48d2402c04b005a2012497c02d00962c92492c04b005a3cda490c02d009626b248ec04b005a338a45ac02d009622d204dc04b0135244e025802d1ae51106016804b0881240e016804b16a5006e016804b003503e6025802d01f123ce025802d136100ae025802d00552376016804b250111f6016804b08f92356016804b21492346025802d191d231e016804b1b4922f60259058878f012c1e348b18096497a456c04b1fcd22660258d3a911f012c4b14889805a012c8dc4883809600b48c94881805a012c743486d805a012c71b4819805a012c59f4813809600b440c480f80963662405c04b005a22c2404c02d0096345213cc04b005a09e2403c02d009639da3fbc04b1b5d1fce025802d1aad1fc60258d7c8fdf012c0168f468fdb00b40258ede875f012c1d747eb805a012c68747e9805a34fa3f2c02d18191f5e0168cac8f2300b47204785809600b46ff4781809631c23a0c04b1b411ca60168d668e4f012c0168d168ddb012c6bf40ed805a012c07646d7805a1fba342c02d00963482339c02d0fd5198e01687e48cab00b40258b0a8ca700b402588128c8b012c016880e8c4f00b402587f28c3b00b4025880880f700b4025807a8c33012c3f845318096202a02dc04b00b513b6025880687e3012c3f4435f80962fd216fc04b1a5d0b160258b0e84a70a4478041118eda1dac3b4876f0af6365c77e81111f5e3bdc0a182530d4202141498291050e0e141628d71016e3f840e142c59e3e3bf4210809f0a62437c89d8145210e10ac2cb864523c218744a642539dfa15ec0888faf1b2e3cb416287df04a50b160b18d7119fa496405b42538222197c3b6876b1dfa10842bd87db0ed2027c3b78f6d0a6241449048903058a0b7c79188a91db20fc454e41118ed6365c05e87db06f61da404f87df0c32094c1af8f2305c204443138323065222241c88dc6822318643ef876b0af6401c77e87db0ed2131c376829302221cbc34882bf22964352088c7df0ed61f6c30c876d1dfa131c376828d05261a843b4825306be3c8c6cb80bd0af6027c3b78b2b132604446d18b8b09da165c5b4435f9dfa303c1af8653098e4564780465386be1dac60787df0af6401c6cb87db0ed2095c62d80830936077c8108f0715de357a129c7df0ed615ec8038efd1b2e1da41298c0f033e095c62d8083093601a40f18aef1ab1067e263806905260a440cf42538c321f7c3b5857b200e3bf46cb87db0ed2027c79181bd064622ec00582631fd2189c26380690526094c8a58f0d057e261a313c76b0af6401c45d800b04c61f7c6cb87db0ed2095c62d90411df61a6424d8e27114e2bbc05b46198fbe1dac2bd90071dfa365c3ed8769013e1dbc64b9005087603348d190db12be229c34c872f1df60c8c4da81bd00190b163c582c50f0117f65228a43115229221f8cb1500ce14742908faf08563bdc05b8f0504b2078c1f845e5887617f4780437b8ede0dec3ed8a7a86f71dbc853879f0ede1db45368dbf0ed2027c39990ed056229ac1bd8a51237a31542a08a1e87e31da43b78ed520ae0e121bdc76f0ed2027c6df879f0e6643b437c878b05e60dec537857b1b2e3bf48028d7108760fc43de87bb0b2e15ac05b872d02c622ac12c925923a2438a1f8c76f0f3e36fc3b4809f0e6643b43b68a6d056229ac1bd8a6f1dfa10ec6cb876b0af618c4222894d129630c46808b2f0646325c8d188a71df10dee3b78769013e1db45368dbf0f3e1ccc87682b114d618c4222878b0ed615242cd850f1d9215044a6894b143e30c445f8cfb0b2a2cbc19180670da242a412e848317ba15642b88d7086b318e45e942f589ea170a178c02d05e108f691f8d35148503c65648ad30baa03c45694201924214820a3cf6f124903c65468a4b1c6a29e2057cf69151902b65748a8d15a62b2453c85d51159025631b8ad08063012c016888705d213fc4dc83db1a3639741f184e101da01ec05780ad10ba2324631837b04e21a12017c20104162912016c03105ea26bc04a89d3005a271c0178883126a02745d589c30c9a08f2018c0f1134d00be04a89d305ea26bc01689c7006200bc1ac40f181e2051a1accf3507aa1dc44ed4147812a274c4d1802d138e150c3bb89ba81e30d6401689c707e2273c0a389db0eee0bd44d7809513a60cd44688b1f01e231b20a3c14707e302544e982f5135e0cd44688883126a00b44e38b011756270c323823c86b319bc4d542f5805a1de44e3423d9fa226da078c04b07aa1e2c4dd8893127600bc4aa926b1cae33bc19486d70b36056413f9034812b00b43b589c680670d34581402d812a274c01689bb006200bc01980f1194e270c17a892b163e08f44d78f3507aa1dcc4ed40f193a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ac6bb48b983420f6426948b7874a1e2c4a0894d1cae1e9c44085750505223e6a5847c91130f544904881a2f6321c3224227814a0c6a112c225044e437c15e8cfe8fbf029c0a881308fb704cc41486548f5f231476b4789a2f61f0432a4787842a461a3bfc1a50c3a20da093c2e1024e2cc23b7cb7d1da51b7642b86548173059405c46d78c263ccc7a444f79e563f344a0855710d511c636b91fc8727073417d42b19a22342454840fd8c42162c3bf82b101fa3634069915b0dba45943c1892d177a34ac3bf90030a7e2a6c54b8ee115390ac62c587b484c30e448444163959a2b7c7708ae481fb162c28e87dd0d4218843ea858b084210ac1588b19181e034c749816302ce146c1608deb0c762c04496892b177a2df458f85ef190a1d748c5877911560fd407e92211382486c2cb86ef0ba62e2c0cd850304c23ba2158c42b098e10843ee86a10c421f543bf83f70ede1ba446d80cb051a0a441438471056241dc1c9862504be2bb43bc8ff7037a11ce0218e3087271dfc83b8783125a24ac5de8b7d18021e1c0e142b18196162c3cf877f242e3e441c98355253e0ac408a87791f1211fa238c4210fba1f542c584f708e2140c23985c9192a159c3c48f91242d1e263bf90770f12097c57687791fee30840de47898efe41dc3c1892d126624ac5de891916fa30043c38247201e087c80587448f0f1e1c2f7821f042e32623c3ca5b201208540de476f8a360b047708aab0a8628b2310c7d5017a162c3bf8621071e05ac6f3851d19fa36341dd83b723a6189481b878312562df43b7853f152a2a8c50c8a7e8edf45d44458a568c43162c3bf8de70a3a36348e985f90f690d165558aad1e522a020b0c3450c41046608c816101751db629888668a0b115c28246218c86074c5c34501874a0c0c70882fb017a17cc3af842116ed13961a08ee1155500de02183570a0201a4272842b0eda085401b86208edb0924144824a8a0310d428084808ed70d5c67240c98ce203223b4cf5f06851d4e37f86548de7322c70b8d4e8db33dac3de466b8f8e3d9232fc653108e083231fc1a701de046230bc1df2075183e1a890f08c0f1ebc6e48b188bcb0dcc127869c8a5f14bc31f89768a5f29243168ad0861b03541ae81ed0619135e21d852e891b01ec43382d088cf2a4c31c8aa887ff018c911828916b10c5606a83530b610a6e33383511eed09c64638404833f035c8128068808318dc51e40018c5e067c2ee86f9008209c460d800111fa23ec618891508cd09c6317894d129e30c448c8466833f17743c986f9185a1eec4a6894b186223ec30884d713a101063c9862f0df20ffc0208c1b000223fc47d8943122a1e94706873c800318bc0cf829b030a194c4238627116e19543c986f913a248340008941128630c45da891913ba1e0c39f8315036e08bc106400199961e940af8271095a15341f8800109190106317894b129e2e4447d89190f4a274439e84ad00810ffe14d862f033e22e41ec8644853718bc3c986f90f7a2e044a5894f1722246466583ff0e7d067e2ee87930df20a6c4a78e7f172e0a8c0cf910c85371be448c8b3b0e7e0a6c4ee432b8cbe0caa11bc0d7046d14be36c86068a3728a42a18aa689c73c1415b437b896a0d0a1b0c27b0687057c37643399f0e313a19bc0750f490cce5748acd1fba2b5a195c75315b50ac62d5856709c6174a156c1450ad90a0e35886af06bd067e7c7891482df1d8c4958b1f0672006c3c88cd50ca5049e195887c824b19cc329411196c22c7c4d9410b865209e443f8880819b198c1af40938c8a0d7a006c7df02220dec3b4809f0eda1dbc3b5877f001a1f6c7b28f6d012640cc1ea894b17220334791812705c249ac19485710216148405e88d5024903360b787690fb61dac04f876f0eda044400680932066253443f837b07aa3db460780cd0a423b2c7f880e3180e0ccc18f83230a8207ec76e81210856020c0f1913a819b05bc06687690fb61dac04f876f0eda044400680932066252c5c8894d10fe3db47b2837b0ae23dbc28d82831fe2301c191819f246243ea141c66f06c231548cc8f72833f04441bd8769013e1dbc61e8f27197e01d42e3841b215105be06687690fb61dac04f876f0eda044400680932066252c5c8894d10fe3db41bd851d0a4615c47b7812701aa3fc4603832324620ec487d8f2700ea097477d8ed4824f0f5479182e11cae049656a8acb157e175440140cd8ed21f6c3b5809f0ede1db4088800d012640cc4a78919129a30c443f894b06f60f547b68f650d4247ac0178291052604942b881271e460334170832d17de0084209895915aa2b2c7ab888e824f027c80f8f2721f5049600687db23d61a843b5876d0ed2027c08880931eda0dec3b7851d0842067c066c09f2066253443f88e507aa3c8c1968bef12b22b546428aca805f3dbc1418068801b1f6c15881110ed2027c3b6876f0ed63d94006866b237a033435083430cbe367c379400d8ed204447b282b106f6027c3b6876f0ed6467c0068aa9155a28fc37c83d5066208143798c35129a1d8c477400d85621dac8cf876902223d941bd809f0eda1dbc3c38127001a0ab4307812502de1be4379894d10fe30c465e8a11005e08144b2880f11110496158876b233e1da40888f65013e1db429783370249049e3b481111eca0ac41bd809f0ede) (ReplayFast.packedGroup 6 0x169e0068abd160224b45de827b0c7625f43af87630ed22c2227cc92b163e24cc48c892d17221acc60187a719961d7c730892711e5109e0e2800d071e19bc62243778c5e308a1b8c77315490b1e55282a58a7e2a5214cc5d503b746fc55a40bf86d60a944968035157e02fc7e381338faa2b0205fc00d157a0a94496887317ee071401a8abf06820b8c1c882fd126a1fec4958b1f12662cec4438bbd0b4e0dac74a84050806347452081db058e1d743cd8ef5017e2ad48d486cd1b26189432b866d156e2a54099837706e104ce0aa8175014e04cc41688290c3a063c5ba40bf833a05541c882e3001a2af44be81cd0c7602fc5b6837102ea029c099882b105a209c3398619013610942f740bf801a2af431d80bd068225f442e885910aa14c404d85ef084a109c3398a95014a02fc4f88a270ed629ba0edc391001a2af41a082a5126a1fec20282e3125a21cc17e81550b4e34742018e9517ee221c4be8373174e06c40ba80a70532216c099882b105a20fc30c861d03b213e437a81da854b169c0068abd06822c047bf8783156a2adc32382a48b4f0e441b5800d157a0d0455d89cb15820ac47e382a718f627645d7817f080a100c0bd829f0c3a23644e787d30b4d273e0068abd13962b041b582b11f8e0a9c63d8391068227645d7817f080a1e0c4e788790c6e19344ebcab50fb72adc152cfd1152905fe1c882e3112e225443a888705fa0dcc5d382a502fe029c0a887da939f003455e89cb15820dac7e382b1054e2ebc4ec8c7b07220d040bd89cf112a100c4aa829f106621844ae82d10a8601540d249cf87220b8c439888705fa0dcc5d3810f054a231a153c39105c60d044a6894b12a621d45da88870ff62fdc17e878306e62e9c2028e95080608c40aa829902ea029c15349cb8fb22aea3e9ca83125a00d455f89cb0fa6273a4e9c86105a1273e0068abd06822a0c1718391125a21cc17e89350ff624ac5be888715820ac47e385a5080610145d381550fca029c6c249cb950624b4495803516fa2afc4ec87d31581271e2f0867293871ddc55b49bf8ef629ba4dbc00d136e2af24ddc137001a2af44be87f70eea29ba4dbc78306820d3452c89b38cde289a4d8c543144d026609b800d157a25f43db89310a7e006c54a86ef087224a404c49af956a04dc56649ad8d3a1a6487c84ef1c0526ae0f086571e21269e38a875a832f065c0c549a58a16196438a8453243a1a6413289a38a3a148421a8e9300d1170602182470b82085c00589a1819618fa4cec6351891265e2ea8bc90552197a4bcd1c90a4123f63ca8bf3179e0e945e88dc306061d94172855b0ab2314c0a884db11f924c65208137149d134610583d1063101b6304818f0caa1cf4268806c924f24d43fd892b163e0f4c0bb8404920b1ce40c78179880605e420448779e66184c3ebc4ed035e3a3a3e8c79f0e871f647b24737869618dc102878316423cd2379c3a922491b1635c89268a5f0fc478a42ff8e6e13543d38645074e0d7a155c1a5081108465138a83067641fc1ed82e91ce225720e3c57904563e1c0e38ac322520cf46fd892d10e62ef40e98571074a384418191b30be5071e56181d3067a08ac4c28ad10a5e0b3c0e382ab096600345698783125a24cc49a8bbd10e61fe43fd8b1d1dce08e4108815f00b6229417f8d911a9e1764235842885ff08ac19e81d309661e0c4968873126a1fec5de8b1d12661fe4773821112621a8456a857125090aae56882cf158608ac29781d3067a15c436282ab10ee21cc48c87f9125a1d0c6458b011ac21a8435984b90d6e2b4c56a87b51e3a1f441c78ad718761bfc1ec81591a6d0aae36281c715a20b3c561822b0a5e074c19e857105561d143798917084223942f887631ba20bfa155c1d3067a08ac2b886a10d6612e435b8ad50556245c4278ee70f6a0e3c108ce9d04210aae16781d3067a08ac2b8874319161a8425c86b705562b4c3c189330ff23b9c6b092850423261461d83031d3e0554108884709d90aae35087b51e3a1f441c782ab15ae30ec18186ff07b22fa2362cad115860cf444b8bb5160215e60068ad2838f0034170831305e615c4568822b130a2b4c3249031125a24cc43989191a46071c56181d3126205846138ad5071e15e464586a10f6915e60ae84b3099f016c46b8578838f0bcc5688ad30c920c4c1159031126a1fec4998919125a21cc2b885e7099e265c6928c2707aa0f441e981c50d8a12cc0e346c595ae04dc33f82cf0e86322c37788f30d42133434b841b0c09133e1798ad10c920c4c1159031125a24cc48c8b91059e2b3c6668ad5099e1b143a144cf85e62b443248313045640c44968b91159e333456a89331232133c60f86c5a15a1f5456b44cf8e6e1f5442f8ad6838f2b0c56982e105e62b443248313045640c449688731a4624d43fd892b16fa24cc48c88bf067a261433f89971a4a30ec7258c27235e0f441e98155038e14c4276861907e234dc482882d09aa133c3ef8c1f0d8a1f5c4c28979026e2adc3f4878f0abd265e1c783a51b3a2b524bccad106262b5c81983d521e636720f5c6650872142c4bb848103d601124bbcf6f1ae916b601b85ad001525667cb8d9d245246a20fec92b163e2df44968c2b03fa00c247ece57127622743c587bf07b21f041d287890ca620a43f4855b0fbe3704173813091df)) (q (ReplayFast.packedGroup 6 0xb0c22cc5c90eb502e61aa80b907190bd62d98ac1010e08fc2cb84370ef649ca043c7dd010d0aee3cd8782810f26fc2d98ac107aa165c3cd82bb12562df404342bb801a2eac55e41998b2e003455e83c903320bd404682bb0f9a2b042e1879b0ef629bc19a8c83010f021c4e142bb8f9a0bd415d808d033201cc2cb85c3095a116455a86d70ef60fd222cc00d157a190c314864114822adc22c8a948daf003455e8ac10b2e0bd40cc808d0b8612b43ee8abf07ce29bc1e48f630f7e25344a987fb10ea18942db8a950c9a18d410eca41043a2ada2dbc5c51ae912b60068abd15820f243bd8a6f066a1f7421bc00d157a3d8c4ad42f583320f240398597001a2af42db88df13fa2b041fd84f105ea2aec0c78ab5086e1b5c520834b095a37ea36bcac10b2e26dc256c92b16fa1efc3ee8f64886f003455e86430c52290494e8ab685eb003455e8597047e0bd431782bc884f109c52c42f58e66003455e8ac10f0624ac5be8087057b1de455b407389ea1e8403942b194b202fc541421d801a2af4304833512fa179c0688a5924a633e2068c3a512420b848494073801a2af43e485c5158201cc1588f6523ae08741a58341069a290452c8a27076a034210ec7c900e63d943ee8ac123ae0ac43778597043a24ac5be8f6714de1dec3bc90f905e9087655d800d157a1e0c4bf86250c8e1d645208959152a1b3421b40738f922b043778597001a2af44be87bb129a252c5da8b9111f608743ee8abf047e1e0c15e8ab50c52452455b871500e62ae419b87a716a212b41a142bd801a2af411f87830b8a063c46f871f156e18d436b421d8dde003455e87c91582165c2e284f5057a2a940fa82f50a7e1cbc54a821d171e35d43ac421d801a2af419a834b069a087215ec6ef001a2af43e48ac10b2e1eec4a68bb511be0af43cd8bab171e29bc193834d064a03dc51347a1857e0664005421d94de290410e8a268f372aec0068abd0c5e270a289c51311911dae033806519f91cee8a18bdc843b08747c047138fb61d6237fc2bf0def066427a800a81bb346c73880dd05891bd61708e5c8b972ae40068abd123e2ad2035c26304ba01ac00584951eb2172a36bcd751529195e0068abd0c9a18dc32189d68b5b320455b45a78d7a0fc2108ca83163e2df40068abd04220ba472e44f98b12019c0178f0f0a3908fe213823e89672c6c1804465860e1482213c00d157a0d2c1a683fd9366290217fc5d51d1a201211fc23f14b10be633885ac847f00341a08abc839717c417c87a6831f003455e8aa5039614fc36d818e8397003455e8aa50a7e25dc54a418f9fb22a52036c7d9158100ce0068abd066a25f431d86b305fe05dc0368b0111ce246459d85d5000e0824175892d1256161c5ae8cbd17922e4458f81cb06320f4c0c788a1047e39ec7af803308ca10a211fc3a907fa0fc4258874480671acc0068abd0c760bfc48c8c8b1482239c5ae81b313c2175411f8a59038a22a4560803312562c7c3ba8a6f066a0c7457a877324e900ce0068abd00662bd451342ff801a2af431d8933013a26dc52042cd9d96289a11fc6b30682073460c406d801a2af431d86b3175624b45de817716ba24cc48c8b3b1eae08fc45485d512562c7c5c88335062625f427c85a70966322c3a282cd00da3d7c73d87ad07fa29640eb8427063620ec51380df0c8901b631d86b3175624b45de8b5d126608fc59d891917220cd432b87a1124e01b417f91048caf1acc73d87ad075222f2259c4f9001a2af431d86b3175624b45de817716ba24cc48c8b3b1eae161c11f892b163e2e4419a897d096212cc73d8e450f5a0ea445e83f116620f4c32a44b38d66003455e863b175624b45de81770b0e12c445485a709f22d74499823f0baa24d43fd8b3b12320cd43d0892700da20f446682ff0dae1cec379857685ff18ec5d5893312321acc59d8f5712562c7c4968873177a0cd47008b1d247a05743f7417782ee1d7437a4177801a2af431d86b3156e2eac499891902ee195c6fb8335161212cc17f46f5801a2af431d86b3156e2eac499891902ee195c6fb892d177a1e7c2f784b105fe1dc47b24657801a2af45d5892b163e24b45de833513c20bac72c865682ef2adc0bb86ff0caf1dc456045a7801a2af431d8ac1175624b45de833516120bfc7af85d50ee22ada17fc97d001a2af431d8bab125a2e443598b1114b21e9c1d3838f066a2c240af8933123224ac58f84f91cc22ef418983f1108a1bd45ae85a7041e0c641fe83d30e7e0bfc3a245a7801a2af431d8bab126624643598caf191613540bb44f9801a2af431d8bab125a2e445de83350d661d7c3b185a70f4d05de0068abd0c762eac4958b1f16fa24cc48c892d11f62e445de897d0fee0cd418986b309f20e941d483a714b2195c0bb878b241e49cc36286f70ec6169e2d385f08def1e2c19a831907c6240c74586528d8b278417583188caf1acc639878d1e2e26f42eb86f7096a0d7c42a83c31cda1a340d8825082ef18ec5d589350ff624ac58f8933123224b45de83350d661b14584875f1cc21c4c479891102ee0f4c425840706320b3c32b46c58c760cd45d584f9074e0ea41d2838f12562c7c4998919125a2ef418986b30d8a1d8c17585f11ebe1bd645e81c504563112362c6b31cc21c4c479890b12220f4c1f8884b06321b1432bc9e1041d) (q (ReplayFast.packedGroup 6 0x7bc52c8de716de3dfc55f80bd125a0e9434140a18cda23ba036c027156e142c0508ab50cca10e4240806d0cae29046ba80431ede07ac36d8d7680db199421c8db51572142c23b843f047e003455e878312662cec60a806c81431f7455f87d1047e003455e87330626009c55b846312fa18a42ea8783125a24cc495893517222cec5be87fb013a03243d38b950d7e1af42b886ed0122056437987d9053a2b0474683d91f8e0f3c329807b1146219c4f6810703a608b452c80a10b661ee48db410790e62e445de85010be610a40028007102a104a064c00d0fba2afc3e88abd004e2adc31485d5013a08fc3c1892d177a0c4c231897d071e0e541d483a7074a2a0c52c8769189e1a8435e835f00b6229406485f308520014003882f082503264218a270cfe003455e87dd157e08fc3148783126a1fec4958b7d12662cec48c892d0baa1f444be81c5223a0c3c520804501ae032423c8775087e2b045e5861505523a34116890307b241f2064c42b086a1cea04ec00d157a08fc3c1892d17222ef42f3897d15720cdc78b8c031ebe0d82038c23f001a2af455a8783125a2ef45c89149001a2af455a897d157201c419b8c0306f626f2013c779004d021e3ba8ac0804f3f4455a860914de009c32c8661157629040bb809d157d009e0138087157603240068abd1fa22ad45378335160224ac5be860902ee2afc41283c900e61f5456083f51cfe2ae43da8ec51f2e0fec0c68cba8193003455e8fd1156a29bc19a8abb160224ac58f8b7d0c1205dc55f83c90eee2a940648e7f15722c64607860714b20cb451340c98c123f4455a817702662afa043c0270fba2afc043800d0fba2afc1e48abd14de0cd47e88ab50eee29043ec8dfb15820fd44958b7d0192331c35080750dde2694067d21d1edd009e0068abd14de0cd47e88ab50eee2a94304897d004e290432b809d157e00cc6fd8abb125a24cc49589350a161f445c887f916fa2c7c3fd87d9158249cc65587bd229202445d786ef01921a8435e86ab0eb6186440582c3106e35846ee8407034a041c46e40c9801a2af45208a6f066a2afc6fd8bb512fa2b044b18a59125a2e448a49273177a195c11d8ccb06860e3c25a913d188902760068abd14de0cd47e88ab50fba2aec5808933126a24643fd8133059e003455e858b0cae29bc19a807324e63494203838f033a1ed42e986a124c1009e0068abd14de0cd47e88ab50eee182404e850b157605dc5808abf12562c7c3ea8ac124e6009c06d8fdf13e22ff45418ba514b1009e0068abd013a142c55d92731fa22ad45378335160224ac5be8e7f157218240bb8abf126a1fec4968887104a141c28180730eee174406484030586033c4fe822104361c942d98027082d033e0cd812318c62a0c7cb813522b503261c7800d157a0cd407e87fe813b003455e8a6f066a3f4455a8073013a2afc41287dd0ba62aec0ce87d516022b04495893524e62df43fd8e7f080a2ae41c7915b02ce1ffa04eca6f1fa22ad40198abb010f01b45379273010e003455e8777154a25f42a1852d144e19bc52c922b12c5021e7e88ab500662aec3e8800d0f3e2af419a8777154a25f45f3843712962e442a18a270cde2964170891d0bda33ba039c00d157a165c0438aa5054a0aec56081f5057a0b1c2858073156e19647e88ab50192150c04e8a27148219bc48d804314b213c47ca8481074a1de401d841b24e6033c03892068193165c15282bb15820af43e88073156e24ac5be8be7095901ce16382a5057a1f4415d8ac1010e07d4552819900e6165c2bb818f12562df44ec8c6919722e0c54187c11572032411592010b862ad433286c708b1170e0068abd0b2e0a9415e87d105762b04043818f12562df45c18aa518d215dc3e080c90c6e27645418073033232e455c8cff0f7624cc48c892d10e62e445de82c7047e25f48a4890307521ea42b885b314b216de0e985008b670604180418f847e003455e818f0f0515de11f879f001a2af49398437031f18a40c740c98c4e235c03d88670aee296416382a51482003455e8087154a0d4406489b08aef0a9415e87d1047e003455e82bb15821ccc04383a50aee063e0c78ab48aef18a43c18b95125a24d45c8913f0ff645242bb82d10de50b1e0068abd010e0b1a15ecb4105490aee3ec82a585762b043ba800d157a021c55282a5157629bc15e8abf006616dc55a42bd82660aee0068abd057a2adc0438aa515761be429f8a950c5e0aec55f800d157a06640398597104a35d428e8ab5084210ac7e78ab90b662a0c68480bf084e2e3a2d9ccff19ba268a15ec5b305762afc15e8aba8b67003455e8335095b1de453742bd810e165c15e892b16fa306c55c859716fa276454180731732163c0cc8cff010e2a943bc8a6f24e61ffc7908a2705eb0ae406542bd801a2af45808ab50c421ffa15dc00d157a2aec0438aa5047e0aec29f878316061c4a15dc78b1576165c15e40878b2e16cc56080871ec60bd455d82bb057b24ac5be87bf0f7649cc37c82bc857708fc00682bb15790bd60438abf047e16cc5608f6311be01cc2cb82f50c4a1dec537927317ce25344a5895311ca2e443fd84ad07520e9c2e18a950cae29042e486d785ae1a8422c45c9801a2af44be87a50ae21bb46ba8777096a2ad42c38ab68b87003455e8635138512b63d384030d42) (ReplayFast.packedGroup 6 0x147405e80d30842222c57e8162850300343f0426d801a350211fc035228d08ee1408a9c845b04dc0134227912e25340ab8407175e45ec3bf41bf837e45c2110c6dd04a108762338a3e842313d427485d284031a5c582849924e107e64748e8883eb3c1450241eb99b601a20edcc870f11066600e801f0605063e1918a8c813f027c57440cd89161214066418d8b1e06020bbc2f50a4105a677d869d0d323b542778354826b0d0472f413383a636440b082fb02b6026a083c74105ce144a081c4b71131032610681b7000e2fea05fc0a9044d00c61e787e5080220a41f8826d1b1d000e5d782e90062000c07640a18c9208e2043c2e70ce501ce377917c806713ec37d873c804f003455e8027152a00cc5608773019101c6782843b0c0a0c1c2924033801a2af40198a6f004e2a543bd80c880db0b3c6a781d318fa3b42019c00d157a25f419a83d500da01c455a8b01006624b44958935157e20944438b7d163e1fec73f8ab900e629640438b1922b6238c8a6838f1506342425384050806318c1748baf07c6053c436408780e629640368071156a00cc55f80d70ffd01ce0068abd07aa01b419a8071156a2c044958b7d1cfe2ae40198abf163e24b44398bbd104a1ccc189802700e625f405f8b1d17fa2a0c06d808722b6027493a83770a4214f455b845b1f65027603280d30a3e0ae4014409992562c7c5fe82e1126a1fec4968873177a101417e8927020602940d287e71069021e4958b1f17fa0b8449a87fb125a21cc1c78f97080a0bf449384a7020605542974071804e2a540068abd00da191c1ea833512fa01c452c80bf05c21e0c541892d12562ed44398b7d005639fc55f882515721b346ce838f1f2e0bec21d8b3880e3009c54a800d157a01b4323873307aa0cd4189897d00e21fdc3c5878315062e04043893312562adc1c787f916fa331c37784fd1ec2009c54a800d157a191c70f86991482311412e82cf038a3dbc5ec82cc80e3009c54a800d157a2afc46d8545144d01b655d8b4115760f540068abd066a009c54a897d0fa20264050892d176a2e440158a59010e041c64686a100da190431a809d156a354c55b406d801a2af40138a95066a2aec04c8f6f0fa201b4050892d17220f54048893312562df44be8bb50056296466386ef010e041c64686a1074e2cec09980710a423dbc06b806919e214240418499160a132a099c6a1157625f42f38fad01ae01a45ff84a718ea29042d68988820f0e9c7b7897d0686129c10040c98a7e2a9204ec00d157a190432b8ab503da2902043c00d157a0f5419a8027152a25f404e80868143003455e87830c6a14fc55b877715490276496893501922e443fd827f0f4d01b60068abd07aa0cd40138a9512fa2a0c03680bf05d20e5452c809d0f0624b40648b91110e09ca04ec00d157a190432b8635156a290455b830d19f1026604e839501322a0a04ec09d0ae2018c13587d1001a2af41ea8335004e2a544be80a1156a1b9c06487830c4a151429092591ae2032c51340c9925a02445c8842d0dd902863208783125a02445c886ed0d7a1e9a04cc7d1001a2af418987b7004e026454a409d8fa2003455e83130f6e009c54a806d010e02661c783a514b2026455a864100e2487412e92788133018c37381ef17fe3112043c00d157a0f5419a87a9172a25044a286250c82195c31a88750ff6087455a406d801a2af419a8027152a2a0c05f8395173a29645ca893b0c82195c1088ab5061a2902013c00d157a25f40138ab700da29bc19a808715761f7455f87d9158249cc04c892d125624d45da8b9116fa1fec0158ba3198e296455c86ef013a15c47b78b9d243a2a0a04ec0730fba2afc28585b30ba606742028395150605a46784099801a2af43c186290cae2ad45208d750bd61b9c0508f6e810f003455e8a6f066a2c0c4958b1f010e2b0404e8773154a026454180bf180e328c1fe8a588133003455e833516061bc455c8773154a1f5455f8033156a46fc04c40b999fe32cc12e8f6f03010276560800d157a0cd4581897d013a0a64520801b06e102760068abd0c5e0cd45818933167630dc5208ac10faa2afc01981da810f003455e8a6f066a2c0c4958b1f16fa18bc93986f917022dfc3ae875f16f60c6c1bb8537154901b60138ab7001a2af40368abb0c5e032455a85d5020e021c04e858b0faa2b04099800d157a2a0c4718a590682172a04ecabf16960272043cab5156e2aec0c68ab715762ad408380871ede1f540c08ac10f6a04cc54188e31f2e0ee41328f09086a2cb44d684ef0a3e070c7fd872f004a07e405c8fca8267003455e8797079e04d2043c06700c6021c55f882522b645341db82b0820f2ad40068abd157618bc09981770daa0a4c1438abf1152041a0bbc133156a2aec0bb818d957e021e454808682ef3dbc350800d157a1b4c58c87d515821be40c081771de229020c0c181134505de0068abd02ee147c30b842114b22dcc64241778e5a05ac06b8deb056104ce55d86e50b1604cc5db86e88267003455e8293050e0a443ea8ac121d604cc5418fc7026b02fc2138b808267003455e838509ba0f2452c8341170103260138ab7001a2af40368abb0c5e032435089770dc61b441498287157e2ae40008107958226ec7078a82819325dc21c8ab7001a2af40508a41069618140068abd038a)))) (q (q (ReplayFast.packedGroup 6 0xb3227ed249064513d6898857889df447c04f44e990220c8a26eccf7013d132e579832c89931dd424a44c79fb210e44cd86e6898b42b415290171fba186c56744ad8f2e1efa006c00d1af1125600690e6892300344d44479801a446a057c00d015d11de0068992815b00340564469801a36aa233c00d1a7900e6006803888b700342df443d801a459221bc00d1b1910c60068cf8885b003431e4427801a25ba212c00d0e9d106e0068d0a882f00343e24413801a27121f9c00d07e5102e006908c870700341c14401801a44621fec00d20ed0fee006906687eb003489b43ed801a31121f3c00d21090e36006908287130034801437d801a3fe21bdc00d1f390da6006836886e300345254367801a26421b2c00d15b50d860068366866700341b2432d801a29e2192c00d15c10c8e0068ae685eb003454f42dd801a2aba166c00d14c50b1e0068a30857f00343be42bd801a19ea15dc00d0ce90ac60068ac8855b003433b42a5801a2bb214ec51d0842161a137c1df220d08be7c3898e844700345738a8f1596388c52640f1801a03c209bc8c91a622cc428b86631c9d03fe338912e81f7003479d926514f1031e0068ae715b62b244e289c88173404c44f892d11f61a245238ac51b22297a037c00d15ce2b6c5788ac8801f003c5a581372055003e0078f650f8601ba042c77514f501ae34c806b0d2d01be006800f004e1e3c7b280850ee601bc5588ae70a7e02e45504085801a003c07d869700de1a641318f6507de002c24a849d0e76009c3c7877514f62b9c19a83c901fe01ac0428acb0ebe1dcc558822312562c7c18d8b3301b628cc06380ba84470034013878f15ce3d9458087d90b7102160078f650ee6003400780270f1e2b9c03780fb0d3203fc34b806b04ba2ac411184bb010a3bcc29f81811541088e007866b001a003c013878f15ce3d94037877514f60cd407d869901fe1a5c035875f0ee22b5430285ff070e0714312838f0b222eac532892b1e0a07b41838b1f0932293463280ba81f7003c7b280270f1e03ec0078f650eea003400780270f1e1a841178a7b04462b9c9248acb00de1d745d5892d19662ef412e85ef22da34aa111c00d001e009c3c78ae7249216e456580ff00de3d947b1867f0ebe1d741e483ed07de002c2668335175630641118933125606bc48c8b1f1cc20c6c14e8ab101d209bc03d88f310923bc4107429d8ee63d92137c00d0ebe2b9c7c28a4d066a2eac4958b1f0636036c3ae8c19126a1fec13a8933123239844968bbd0bde088c4ca8b33103203a429f8a33081610943228aa10fde20ec0658f490f9e0e8c7d042578c4e2442117c00f0e85088e3af8335164503fe007806f010a33fa07dc77117d50216335800f826e26d41378143001e051413280850d3e32cc5048f0d093e3fec1fd4085826e26d4137800f028a0994042856301f61a72042c137136a09bc0a1800f028a04f407f86910ace3efc65b8293010903fe8af8ea900d2002c8e78cf281f7003476d8137136a09bc0a187190dde003c0a28549045e3bbc8b6878b196e0a4404f81f9230e1e1c0fd822312620d2c199400f855a04dc007809f0a9226d413780ff05620d8c250813d0ac2095c3508cdf0b7210c4131922d0d3e2b5c3778ef1126203ec3c18bab053a447c53e82930c1d03ee35084a10eba24cc1528b3b00d218442638dbc801f00342a48137136a09bc07f82b1094200540a1813d0eba1e2c573822f166a095c3508cdf0b72492407d892d12662ef459d85ef0842107c5e6843f001e24dc131922d15a903ee0068137136a09bc07f8ae7027a08bc12b8cdf2492005459a80fb0942050c3c1829d064e019c12e916309ea1bfc0078e0322a648b41928f23065e47c2158cacb0f1626ba156c4a121750a7609b89b51fde04dc4da826f027a15840348257098e3bf2137c29d026e26d4156838b04ba09ba156c137056226d415d83b11e0a0ecc24d823505590aee1588137136a365c0b58e2723a20df434c42b1826e26d4158849f0d2a1a441c690411176002a158c56f026e26d41588da9055b160c15642b19c520afc37b856e853b04dc4da84a1171a15b42c1916309ea097485482930712394415f800e845f04dc4da813d0ac60a740a280ff045e310c60b422f826e26d414e81450ac6050c117800f057e444c2648eef22950a963ae892d12662ef459d85ef0842472a117c00d026e26d414e814501fe2b9c0a1871924922b8c3778acb0ac604f43ae872309e62b547c489670842131403490a9051a0a4435085ef11c2239c5de8b611266245430987830e7e07ec193822f048a293214ec00d0ac604dc4da8143027a2bac3ae8ae704ca2d5c34e86ef0e321a842648eef1db62b8c034914b15964924148913b087a07ec5e1921909d22b547c48bc711da30c45de89170bde1cf4210846908ee2a8207fc143027a128434991f9222601a4248800a81f7003409b89b5027a051412b8cdf1db61a8459a84a102861d74573829d156203fc07d853f1d96401c2188aa1249e098c91b821900860d5c16e869e853b12843f1413b84c60f9c09d4129801a26445468adb025e04a4066429995d60a643ee8ae4853328d4575809f0ef629f446d8a6705c2420414c8acd0ffe474c2c580bd01a6189444586e125090a66533809f0c76179c3998a3515d60b842c5809f0a42) (q (ReplayFast.packedGroup 6 0x90c1228671008d1d4e6f680828db304f41f08cf102890f86250869684170f84387820b0db11d3e01a8f308e471ddc15241e183c2085c8c347018e021d4a319c7230c651c7e2cb85668db7448403446a78d2e487424d806888ef17bc2fb85db04f615da074c0e901ce11da060c3670c8a11dc060835e8d1f0b844648869106237c448a894b11c223fc39f8c1b09fe17c463b868912462e5c0e688b483972ef45c881ca8987130c06c468b893e159a319c49f0d2d125e24f85ab0acd124e24d856688bf04f4013440b8c6618bc1b843b98af635d21a3c2dd068e28921c0d0010b09062e46f845f01b2002c0c5853c82cb1a8420581650db61a94191858b0faa027c3da87790d161dec2bc832b06ca1e4c2c5832505ba379c17a86311892111459d91f5129e0f3c4f28ed3031e165c7cb83b90ace15ac249849702860e040a28de100151a2e350840b02ca1b6c352832306ca1de42c587b5071e1f5404f832b0ef60b741928371059e15e431987d5013e1e4c1b38de705ea0af4624844523a623d459d91f5058e1fec4a783d707b20d242048ba90c8a068c38f416588161dec350874f0ed21d640b286a705ba15e426382f50b2e0d942ee800d19722534618835918920dc4312868e82cb1da41b286a10e9e1d643ee83230d62003c2bc87d9013e00343c583710efa063c16e84c705ea111431c909702ca0f2421b851d0a4235c421d80d30d16032a3bec2dd0af2177463d894d18620d643be478b8d42131c333868f993e10cc128c6fd086d05c60a2856a82cb063c2ee8611212e23b459d83d707b223ec4a78eb51da619542b3856b10ae120c0b2868f04a206b40a28497231a05c23c4c2dd1da630cc1ac477d898e0bd23b4c77908151d663ee92468e9f15c4205857b0b16491c3bd84c706460b743a78437062a104c50386a68e9f1de400686a68e8715f42c0806889e711fc2798c408e7b050c2d7856a8e6316ac2e9472f8afe238a20ec41d1b711aa62cb856a89a716a4091856a88171a84398840b09a61aa43288d530866470c0f380831f591aa6269840b0e621a8435480af0e5e07bc0f38f6f1ae20c02397cbff07da0ec41d98cf48d53134c350873108161cbc2bc82f5065a2ffc1b883310c7208143ec8579065a0d9404f8417001a2cf2269c3650e62102c3ee8323059a104c24a84d30d4f1f6404f44d3865a0b8435885e706ce1a841ea888908fa247413c81c5035e21fc6a9857909a62cc40aa81d9107e22c2205c7310d421a94191858b0a3a10ec8a687310d421a94191858b06ca1f5404f8325082e39fc4a68875065a21fc28e843b12a61fec4a588870f261a9c35485e7059a125450887ff017a1ed41668367071e3e5c202840308160c0c167814f0fad1cee14788a70a4d1cbe3978731a48e1f7436d472f898e1a946f383228e5b0e440c745ff86160c3c0f68368840f17743c989dd197a112410380c884430a8c1104433886617fa392cfb519391c7e35486a706bd16f631286510b791c4e2418566837f0e2c15b81be8b7b32042bc4415811206fc02740078caa22cc3c985d716922fec0038415182a2eec316865e8b7716f42dd800a8e0b1c1c382851c8e0f159c86680268e0b352464a8e6b0ad51bfe166832d092a24f237bc7e909d91bd618a84368dc7448c524864d15391b6e1b283250d460ac2352c3650d4a0c92334c6470cd118fe3bc849489931dc422b41378632082413a813688af1f5426489690c7e0b3452e8a5b0c521f64530800f14ca1acc7a58c19045a19ac2b98575160224b45c8893312322ef42f78b3b1eae1e9c1d3845709da228c9268429000e15da36ac0cd0abd1b462ee8e9d0e0d1a562ee870516e918fe3ec863f059a298452e8775092a29445818731059a25a400d853f146e46fc52a463f8e6218fc72486ef059a1a54721899f22291a5634c8439237e260a31fca55059a115e29f873082df03a40b743318cf20cb4198837083bb006422b80430a16114c16c85c1052207743ad80cb0c7e1c72349c0370d2315ec7334683926e30cc764404b8f1e012a33dc4ef24d106260c482b08c2713f430941d183420742035ca0900d5000635280008a93018c8fc40118a9200422b6c5492129004e2a480128947152425140278ada009a2b3c567004d15ae2b58026828b051401345658aca009a09ec13d004d050e0a18026892f125c01345bd8b7a009a2d7c5af004d16ae2d580268b5316a401345818b02009a2bfc57f004d15f62be80268af715ec013449f893e009a2ddc5bb004d124e249802689431284013449b8936009a33bc79f001e2c4a33ac79f001e1ea2335c79f001e2c22330c79f001e2fca32ec7330549195e00f88768c7b1e34468410b87aa042a18bcb61062d0cbe19786f48c371e543c446178f26226a30ac78f1eb5184e5948bec83b71e540ed459d8f2a22020e8c59d03a117ae19f865c8ba30d0458e45cb801e490a2e4d24f0645170e66282b08b7f3fdc04f45b9901e22222d6c667226900ce31880328b231e548bd4583803e244a221c633088515de00f88bc8adf019c91c4563a08e0b722b0d045013d141632c850486530ca44ab4537803e24e2109c08904250ace3cc82b2829318940a4451b8a360ac2297c593176d144e8c58578836b09f40da45098da2498a1b1c363013d141e8f7832c80731f6401c425f84be) (ReplayFast.packedGroup 6 0x105c04f84370ffe05b46d1851d0f2a00546b8843b008e049c6ce86cd016a1d62093c2cd058e0cb45ad84bc808f0234166838f0722062c0c740158a3a1e5405e808d059a0c94163832d06ce0d8424a80150f6a0e3c0b58b5b0dfe23142c88baf10e600a444a84a71951005615882cd065a011c24a8ed7002a07dc3bb85790576049c1578370832b0ac43ca832506ca05941958469242a3f3c2aa868e80db162c1dd837f086e1ffc28e806d1b3a1b346b8843b02d601a405ac2850d3a3bac251406d817a011c0468361092a10f4827892d126624ac5de887312321fe45be806d071e05ac0128f7d0eee0aec157811f235e0c0c17090d1242501b621e808d0a3a10840238361092a456c3da86a11dae005420c81f70eee0aec157811f016a2b345518ae500da293a05ac795204606f42cb88530a7a065405a437f811a12542c583bd086e1ffc05e851d08760dfc1c7816b1f2e3b3477a88ab168e1894827888b1256299c5be84bc86ff162c1de8437011a1ffc6d1818b0f6a22ac77a808d1d9a162c1de84371ae21ffc05e804706c212543708e9309820dfc25e8a6707ee2a42260cf410dc626ac5a144bd8eee40720c5c58b0a3a10ec6b892670b8e1ddc15b818a877b023424a858b087a413c4968bbd0ffe02f428e83bd08420df43da838f11160b849098a7523b226f21fbc39111150ef61fb87ae877702340b68436876b162c3be8f9682db162c3ff85a91b4615aa046c8db011a0ef41dd8121086e1dec0b641ab944a3aac51a416d8faa02341de83bb024202340b687dd193a1b4c2c98725077a0ed421b87ff221606aa10cca35043229f2232c7050a4105b604684650fba05b210cca91180e2aca0b6c08d076a3bd44558c9d0b261c941c7816d043210f411b851d084213042df84bd203a165c4a985d30ff63e8211bc777086d02362c58237011913164fa85f6811b1f5446d808d0ffd130e3148acc848f009c6a4856a811b035c04684c50a5e01a40b682190b161f746f3851d0b6610840b182470f2a11543bd87dd043205b40468de70b16147421081630eee22ac152837f2039115612c9217009e15b2123c58b0a3a14bc03485a90e0a130c90b8567189a115464a4229848e08a2262c16d043203f2261c259242e013c1aa91090ada140c398408d8b16023225fc75f0eca15721f7c3ef0025023611b87d5011912f61fe8c8313b10236046877b011a210c21b4345868a166c75589d9216e3afc545408d811a15fa20ac71b1515091e3ca859b04a908a65558a6d155a08461ea8e7e811b05b410c87dd0a3a1084108816302da3b2c108851d0ffe035c3ee804704321ed425e8ed70dd20054148828d0eee0fb415d824703f608a4262808d0112165c2618f9884231ffc06b8210830f24b45de8e1a82db05b40c387b308ca1052230c0d5207910563bd8ecb086d061e0c3858b046f45548ad41878b163b2c0b682c70fba061c1dd83bd024205b416387dd030e1c9415883b5031e0bd43bd87d505ba027c1958c7b129a30c43bc878c830f0c941b287d5013e08dc15881870b6610540c783cf00fe0dc40ef911c830f11a415887d5013e0cac192816506ca10f420a818f079e31ec03f894d030e0dc220ac2b10faa027c19583650f260c948a0841506e2477403f8915079223ec2308f0a882b1f541a8860f223a077c18587531c3a105400984be846f1f5404f832b064a05948ce8de706e20bd43258c1f122e213c5ef81c5046e084637087b4830f2394637911c82db236c0c3858b02da16cc108846587760ef40904211a2b6035c187830b03be0da20b6c2c7030e1f542c587dd02da0bd43ff80d722b62c641da8c9d221609b40d5c51d0966375434b877715de43e40d58210830f061c3ea809e830f0d940b682b1065a08641ea87930fba0c941958e7f242a25344a5895311ca21fc5f188fb16aa236c2c5824f09060cb41ea82c708ca0b7464880e30eca02bc17682eb063e0ed41c582a10246061c2cb859b0acd061e16e80e306ce14e413680090e8206840c34465864a0594158851d08423214126c7770af105b60b687ff01ae1474370843b229909261a68a228433236c397858b08ca1e6c0328067064e1e3c2c790e502421cbc3ee877919fa011c15d824d04920864767472f8b161e6c2c7878f064e210c184872f21c91e6e2c7878f064e3274421830b0612035c03481e921c91cbe0ef84b2849b011c15d824c8b1f1e3c397879b06e20d24163919701aa210c1478c9d0b1e40f23cdc3270f1e1cbc307858f0f36035c090479ba09a0c2a397c78f0e5e1dec16e460f8776183a3ccc4b300d11cbe294857f91b610da25fc0d70afe0ed48b3872f0ea601a425f842f1f92159a3c7c8db01f51e36006890d0af11e2e4ea8b1115d5129e1c78f970806101425381a310d91df62908da3004e15ac25d8fc88e73162c35087b50e722b142c58165071e1f7456c877d0c8e192454d91bf148d1df63c1888b125624d43af8b7d0ff63c743de47398fba059456c8b010c761adc35a892b126a2df43fd877d0f2a12242c887bd241e1ce40ab91e88efb059456c8b01126a1fec4958b7d125a21cc2f3858b0d421ed478e838f18f61ef4544875f0e5e0bf42b44769817e031211dca99152e08ec2c346e98dd21d66034858f0a4205ac3da444b8856112a122c01519e22d5c03284a28487))) (q (ReplayFast.packedGroup 6 0x59434187b505a605ac7cb4015802a00442c584371ae21ffc4bc851d0196034c2fc85fb06f633f40e182850f6901fe05a8436802b10dc2c5808d0ffe147406984211baa0054383807f1632456c1df8285037101fe03f894d068a13bc0b1407f887a23945da83890f0614fc92d40158b1610dc28e8dd508421ffc008808d00fe1de400a86070572049a00ac38d215a00544a688e5071214fc11d4015802a3b4c55684e5154d01fe2c584370a3a00446ea87ff017a02340fb80270b2e16ac036838f1f2e1ec4217877902d610f41c690ad00fe27945c7894d18620d046d8407f8ebe43bc1a0888a80db1ed43408354805345d452b834707ee2a0200aca5714ce297c75f8a6080231f543ee8029002a162c046807f0a4214bc28e8d7501a6108421580cb00da0df42df8099002222ac232832d0e460652036c58b0a42147421580cb01a614bc034818b1632096c34e86991dd6128c2d487770ad643e47234011802a162c03f85210052147421580cb01a602f4297809908ca0044036409980d23e5c12c8455070a16a42e384a50acd01fe03f8099011a0b3404f8029002a162c3ff818b017a034c0c7915b02421e5c1c882850dfe338406c887080ff023404c82cd065a0b8416e8325013e105c01484950b160d9419587931cfe30d44a6887f17fa039c6ba83650f2639fc4a585e311f625341b382b108d201fc5aa886b054206dc29a8533128e11c204cc029002a023424a858b01fa299c53e82e11bce02646f3858b0316063207ec029002a023424a858b1bce03f40bb818b1d9a06362c5808d0ffe2edc28e80bd01a601a4215915b051e032c1c78c9b1116189415284730921062e5db8607200105de00a80291bce03f4080808d092a162c52d8a6104be468452b8b01125a24ac49a888716fa1fec73287ff176e02f4069915b16320e3c7cb8381080a445c766920f118e0dd207ec08d092a162c09481771d9a11941a2894d10ea148405e8dbb01f905de0468029092a162c3ff8bb71f2e03f2094ca5f1ad2294412f885e80531f7401440d996fa3592023cd6d1006295a014c015011a12542c58047065a105c04f82cd01b200a40c7812905ba148428e80d322b62c641df8ca9050a06e46b886991dd61a7437784a309a6433a094c08d008e0b3400a8417013e162c24a832d01b200a40c78129011a162c6ce8ca90d9a35c41c8879705c212543ff8759017a032c12d86990dde422490d4129859a063c1c882e10b161ffc28e80bd1baa0bf43838f4d10e100a62c582b90a42147405a80d30196062c01440d985c20c941b3836502ca0cac3c98e7f186a25344a5895310ea23ec3fd8e9501b211940c78d330722433c1cb8e9f1d3a04a409789d108e1036619283651cfe253447281650a3a02d4210843d137a0ac2023c0150b16023402385210a3a034c0c6915b163205dc65483bf050a06e46b8869d1dd6128c06c85a90ba645a42b541b99baa1a720c6c58b0a4202f40468495031a3b340dc8a6715462b94548864707ed06e600a858b031a22ac04680470a3a108429080bd092a06e44bc862519063bd425e41b99d9a125421e837d07ee0ff20c6c58b002a011c28e84210202023424a879f016a0a6421e878312562df404e87950eee40745b38f7507aa3b84538409d8b5207da023c58b002a011c04e80b5011a162c6ce8ecd071e12543ff8979017a18944458f44813b011c00a8101011a125421e8783125624d458f87fb031a299c53e82e1013a22ac5488bfd07222fe444581550372206c3b4409d8b1602748ad838f1a96222a0c6c43d011a12543c1892b163e2df44968047002a04042c5818d115616144e087bd0b2e07dc75585a114da000c54041f79bae159a0c6c58b013a05de2c5915b1f2e05dc0c5c26509f105b68d08fc082d7126c29081279e12032a023c0150b16011c82f808d092a25e405a862508ca320c11440b58a3a25e421d85f92001011e04684950b1610f43c1892d12562ef45be8047013334ac2df4047887a023424a858b04521ffc28e80bd084237541be85670b2e100412a875d0f260f5456287390bdd00563ee8015011a12542c58047065a105c04f82c7064a0b3404c82dd0ffe05b46d18795016a00940c7839116b6350c12640b5811a35d428e84210a5e125403184bd09ce0ff204cc2cd05c20b1c2c58c9110fa21fc439894d1cfe0d943ff80bd004a1cb417e4047802a023424a858b008e1ffc6ba816d017a368c03680251d9a02d44a6809914ce2b3454880c386c60fda04cc795013102d65da8723209d0266766849524361ddc1528d6b209e222c4958391163e29a45438377151501b60468d750a3a1084297849502c60df43ca80631d9a22ac1fe82610979018e7cb86e91c561ed2023c0151bce011c00a808d0b1601b44958b1f0132018c10c4099811a01b449580b5126a1fec58f8b7d125a21cc5de8047002a12542c5879500c63b34455841506de486c84c81ab1d5618ec52b8a6d1502174478e839101860262031c521004b368c031816b076e00940c64063a2b637ac031818c816b2c7c5be80470b1602343ff8da3004e15ac24f85970b5e002c05a82190b0a270205ac3b5056d011e00a808d092a162c02380b50872188428f40b580da24ac5be8229214501b6827851b0c760b02023c58b0a3a1ffc6d18246802b1f742c5808d00da) (q (ReplayFast.packedGroup 6 0x3c02b84b7097212bc2f98b4d0ec2176c2ec8e730aba20ac053867281530044007878312562df42c889350ff624b445f8873177a2654065812907463b8c61282fb0be602a40a881550eca0b9425f84050ab6103c1eb859f024904a6008800f0b22265444c835f100e482c30b40cb8022265402e84ce8143196472a405d82ba057c18140478022003c532896914b6299c3bc8a51014208ac02387330d6619ac5808571125a24ac5c88b7d0f4e032c1ea8be7025225ac3de85970dde159c2b581430936128409e814500d6017403440cb801e19ac3598b01125a2e443d3815f12562df47978933123218ec24485730756003c3358573160224ac5be8f2f163e24cc48c892d117e2ef4359863b04f609dc78b8c190e7e1d843b185d907c60e2432988b30e52211c2478f5306320c743dc8d12808f0284115877914ce296c53080472342032c3208a550eee295c88a81198a16196c02181dd090210d436d40cb8022003c5308a5114b625a45328783125a24ac0488bbd17222df458f914917ce1ef45d785970dde0a5c62786c51e5615c4529856b027a0efc7af85770be1011e008800f14c202843bc8a5114ce296c4b48a6523420b2c3208a55076e0eec4a6894b12a621fc5f18b91117e23ec3fd914900963cac42e886714a6032c02387a48197196c28584530e2a1ddc90e8a570a1e166c2a18a1d008600642828481087e091421a8539019601a406d8118808f00440078a650aea25a42b984ed06be08ac52f8d6d005a201c38587770b4204cc52b804702ea143c17682eb0da900b600786890d0e3884245802d1cb10ede0088a5b0c8229543bc91a10142196c5338a650d4201d42f487150eee295c40185431d9a28745048ec500861414005850b08a62682165ca670f0624ac5be83b6841f1b1410740a18022003c5338a5b12d2299451b86431bf624b44998b9112320ef4359866b01421e9c0af82ca877b00440078a5b146e37ec4958b7d125a2e445de86430ef22944533896914ca29841de91a122922f9c3de8baf0122165c3778297189e1e9c2b8896b0ad604f41cb83bf9ada337c0354297801e1bbc58f8b7d0c121a8403a86ab0d7a0d7c4848711052e397476686a70b02050a1deca5b146e37ec4958b7d0ef20eee53383b78eee05b21dac0cb0a3d0eae2c883f107110b2e8a4895f19150286007866b0d662c044968b910f4e057c4958b7d0c7612242b980a106be483c2c8864481432c0449987f9123224b45de863b04f60b2c2fb8745014211ac658439782be17c47af827b0dd90e360078c088713003c32a8701176237da17fc00f05fd0cfe19f82c687030eac0ea8e1286ff003c387916a855f003c0a682d5075a337c2d48b9500da0aba1bec00f075a2e540ae888a86f715ac1bbc13d19be01b21b7c5a90a160d8e2e991090ad50d5e0078a51092a142c2948a670b521a448d08cdf0f7a257437783e30d4e3b321aac011065a027c1918367082e24921a3c96314d90d162b3832b894205c2169c011001e2b2c03a8b10801f004400742bb8ca61fa440942b98b76050a157c5710ad5050e345856b0286002a156c5670ad6018484f42a18b362a4a14cc1310abd0a160b28ea106c9098669889c71191097e475857884af2e8c53840218042007400f8b4d12d1095620b8c38849b0b8c1c8897b17ed091e1a583e484772a9c8638ed284532df458f85910423397440541b78ac62a9a0cac7bd07aa1c0a0c6c1a50a7504ce203850d080902c63a08655016222cc6094099960224b44398bbd0c8a04cc32f89e101323a7a0c5c2e50cbd05de19a8ca082d708ac15e41639d22002a096c5af0015049e409895d13b2373208bc2570e210456016865281fb2b145668ac7042229c206cc3cf07220b8c17d8fa510e20b0c5be8e630eb5021e172808681872b5c8258bf0816b1e74096914481373a7423840998746026a047c4a10895023624c869680ff126c013806d8db2050c38c40638cb6085c31140159b460e2a008c7d50fba00443bd801480530d348c14025838a317200ac58b002200540468de70ffe147421580250052063c1f3809f059a0b74171879707220f3c03180d30196010c1ab8121042a023c87e4063859a02f41638da3067e0bf44388b7d1d561aa43df4029811a004400a80250b16147421584210ffe02f46f380630052034c065812100da1de48ad8b1904b6442c4d681c280db00542c5851d0ffe00446f3808d004a02f4210806308ca0d144a688e5176a01fc3bc82a506821e0a031ca6709de2b347dd8a910186058a014c7ff017a0234008858500da1de415280290b36018c7f1407f94b6297c2b4825f137901b62c287ff011a368c05e80110b1615ac3bc8597054a3f8c0148063929a2ed416085430a263dfc50e40258b16147421584350ffe379c7cb87b5004a062c06980cb0ef2018c374806d08aa0a4414685030b56159c2e9841d022e045423f91950559009628e8435004a368c0314015811a0054166809f0022162c03f818f05c61e5c1c883cf013210dc6b887ff12f2147406580d306f617ec67e81c3049e096c1b984651a8e0d1204cc18f079e023416683910f2e0b8c16e858b086e1ffc28e80d31baa1c1c7558803129611a44438b190bc901fe2c5807f05ba0c9404f82f50b160ac421b87ff0a3a034c3bc84210af21be476c84450d42) (ReplayFast.packedGroup 6 0x43c3bc8715115605c42cb85af0b56481c36b800a821f003c03a87a7128224ec4a28bb516fa1fec3c1864114fe449c54d8b27141a31ec7e28baf0e16043c46341298cb604642858779115603642cb85af0b56481c00586a11f5201d206cc57b06c5016600880470042045c02c8aa10c821e0c496892b16fa2c7c0ca8011001e1824558877901b231a453d91ad0bae0cbc4054059802204643bb8b84806300440078995151e42e41718391054e31ec4ec8baf02fe45dc1c68405053e255443082d100aa016474a8d8100610366008800f01b22ac208bc011001e00840238609022e26045658ac702522c444a0894510ea1fec0ba81dd87aa0342094c011159601d43508a430af604e4053823d06222a1208bc011008e045c2488ae30252292208bc021022d06d62c082b8822f1ddc08b41958b5205c62bd81f68227044c3aa4117808e045c0a581610c8628fc3bc83a514720f5486c8c6682c31e0c835892c82a339d41a1414b801e15ec35080750d7e1af4053896b0ef23b3409c823d172a46bc1be801d0dd904e638a86990cb2142c3ad814b1e35045e008857b008e13a452690b51562045c8f285c8825b1d8c0b041178022003c274878312562df458f8047044624b42bd86a1014e2ca406cc77914f646b41708be721864622053c7150c660f847628a09025a05c2051c05d0dd9008602380a700422b343bb80111596409c553850f0b36028c3c180d90a7e2a5a06cc01115962604115860908c6193c47b8779107a29c490983d51106481c0da891c8147003c4958b7d0ef214aa010c011001e029c023802115ca00e43bc8adf14fa175c170878b128221ac287877715650086010878301b2011c0518777001e0e94556850f0b361de47ba8a77240e17a422640a38eee028a02bc0571282239443a8276814700843c1864101b2011c0518a9312ea143c2cd83a5022e481c1ea87790995045e2f487791106132a051c00f00421e0c320862501b2029c11580470a16114c1d281dd1622250449d894511ca21d45be87fb04ee164402b81510ef21c5405186cb19be3dbc0ca800f0c12045c741829f1015045e30483c911560f5c67f8139022e32cc74980bb099a098c0cb800a82a3003c555859b0ef20fe202bc00f162224ec5be8591074a250443a8199128a1fec44e894311fe175c09e883310c205444f68057090a06945a8868d021e1c2c3848b271d8e0b441108e8283bb003c06c804700421e0c31283a508a61a8403a86ab0d7e1af42f687790e2a269c16180a31276224c43882d50812066417d830309da0b9c0878db28147003c3048b7d163e16440518eab10160cbc53640a3802218241e488ab07aa0f5c0358703022e0e1c34b84cd19da128a010c0d9014e011c496892b176a00844c682790ef23dd2010c777006a22fc4398b910042190405189750ef203aa051c00f16221aac3bc80a3003a0ca44b64021806a22fc4398b91177a008431e80a30ef203ac29f834681d7258c53540a3801e196c67582d516fa142c2298b110c1201d435e87790a621864487882d0146166c1a340a3801e1eec3e089c124f646dc03c87110a1e028c26d829881b30044053804715c603643c1864115420044007865b0eee2ac42cd854314661de402181dd14f60284935843501b600ec03440d98022032e4958de500222df40658eaa814f004402380a715962b3452180d9204e33bc4a08bb50f0608f40088acb19de25045da87830c4a24ec5be8591128a1fec44e8be310ea2b1c304850b08a6053c287859b0a8606dc07585730c2a12143f641b780aa073c1648d230606102417381a5103603120a7c777154d03ae008800f0f062b2c4c0850f0b363aac2a190bd01d615d447e855b0462053c20440eb8022003c76986ef0b361f045f3850f0b222b2c4c083f106be479c411813d099a137c562824501d50366008800f158e2b2c4c086090d4201d433f81b70c4a08f43bb8aa70a1e166c285902701b20a5c25c84af1be6198206cc9a7148609ac0e782db01b23b145424297801e166c28789890d820b542ba89011276281c48480790fd906de0088acb13021e0c5da896302eb1de453840a7808e029c26e817482c310846e8816082eb00445758a4f025337ec496812597222ef443985b6814f011c05381250252189424886430c8208f44b2850b08a60e94677894112762514472887517c62ed45be889d0ff616440ba883310c209dc4f6815100ae06942a18777036d09de13581d51d7a3dbc70880bd180a17d20bac00f0b2218244108909027a0fd438a8777147e143c2cd8ed31d56150c77f8be70f821c441e48a3b09be33fc075c539014603aa0a8c00f10c2232c1af89ed0aea068c0a785470a1e166c2ad413d8b22185c40383d7198d04a600787831ffa24b2092c011014e011c57184e9149a42d42e484c50ec62ca421081610e2a02f4111921d0a4d029e02380a7024a190c2f489650eee28fc28788830ef228e2092c00f0d7a1afc3c1892d125624d45da8bbd172221cc45f803516fa1fec16a80210a620fc41af8867106a209c1d282790b22258c1eb86550b3e2e3c26d8125147227b40d28dfd02621dec2af850f147d049600781d3184a0bec3ef87650abd029e0088047132a13a452690b50f06088c496893506d62ef443988bf0ff6029c054801104fe032e3bc91ac814f))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c04380790bda0c0c2a180c480f3003c3c18b8f125601e45be81310c36121c2af408f801e1afc3d3827b0be101b600786290f0624ac5be8933167624b4036839f15fd01b60078b91073a18a42ea8e8d227e20143938eb680630044007801515aa17543148aeb14ca2654010822b0f0624cc4958b3b16fa0dfc746806d00622b8c5cf8b81178e2e3c0c283d503160262018c0110cfe18a43c1892b16fa24cc59d892d10e62ef453289950e66028c0478ab1014e15ec2d4837b0061029e00780110baa18a4746837f14ca26542c886530fd22324170877b14f5023e00785d50c521e0c4958b7d12662cec746837f18d2023a051c0110baa18a44ca82e5039a3b1c09a82fb16ba17cc0ad8102811f003c314878312562c7c4998b3b125a17540838ca7132e0b841e388c880db00440078ad515d61e0c4958b7d12662cec746892d132a41e456e8379171e1ef40c287810ca622cc0368ab110261dec53d82e1197a029a036c00f1d1a194c42388fb1da6081c083402180da008400a8f87113e24b45de8b9110e6023c2db8a4e811f003c010806d002a227c4968b9119d63e1c5de8bdb12562df44998b3b10e6023c054805911520dfc89f8a4903a6395c07c80a280b3016456840a9801e005444f892d172233ac7c38bbd17b624d43fd892b16fa24cc59d80350152032c0928a3b055e0e941c682fe8197003c2ea8e8d06fe1ccc092800f172233ac51f8c691cae201432289d30de502a652281c71cad01b6008808f004200547c38f2312d2299c7a58a5d146e1e0c496893312562ef489f8b3b16fa34e447880a900da295c065819501f3003c3c1892b16fa16741af83a915fd032e0078a670f0624cc59d892b16fa3a344788a37125a2ef469c8b1f123225a433f877b14a2468408f907b17ce02441ab85a1120501b60078a5314ce1e0c4998b3b12562df47468a37125a2ef469c896918d220140a683a90122337c5ca83c90ae215d4036807f1c5201a2054c00f0042299c00a8f4b1f0e29743c18933167624ac5be8e8d11e228dc4968bbd1a7224d43fd891912d2023c33f836b12d6434c1e7838d0122240a047c021002a02a404740b9801e0d7c0668855095102a603a90131f0e227c6c8892d12ca18f4523408f801e01d400a8f8714ce297452f8a371ea21e0c7ee8b8f017224b4495820303fe2ef45c888fb16fa161c4a48ccb16a230e41b688b480430044007801515aa175457590b5149a29944ca8f87113e17244968933125624d45de88730ff22cec5be87fb1b120dfc746808f00422b8c5cf8e3917022f1c5d08b8f081a061407c80988043003c008867f15aa293485a8d89096e1754746837f0d4229943998021151e02a46348591156215ec2d4806d0ad502a631389070d860e84164853b1d7a06dc0868238804300444ca80211a8a2262047c011001e2b545de8d89096e17545758e8d06fe265483c837915ba2e3c3de8dd908ea1a8c0c281070152204a042c01120c900be0078011005d00563b88014805f24b446482e1010900861cc8878802b004400780470042005457587f51599005608c811701960084399804701fa043c0968625085a00545428035029e252c0a540158022023c2bd873d02fe2f548f58bb9005e14844c3829304ba0a341488015093e17020a7c0210e6604b40878981022e011c3048035142a22544a0877910ea0774283414b801e15ec35087350f7a05fc85e412d801e043c07e80cb0af6045c0238783125a2e4401a814a821f003c08b810f004103f608b8021008e016407e894b17220b4a07ec0470042045c02c80210e661de407e4119822e032c01080470af6046400784270f0624b45c88733037a04b40a5ca850e7a05d43508b10825b109c35981608233004400784270f0624b45c88ddf177a1ccc828905b066e30bc1d6834312be12d4712821f1ab9045e065811708c614fc008857b013a2ac208bc00f0022045c11580cb0af600845658b0112562c7c5be892d11f6221c4398bbd0e6613f402386090eee2ac45d481190cfe483c634807b10922174094873d0ef205d453d91ad0d42083c50841298022003c54790b9049904660088acb0e662b7430982b51245045e00880cb0af600845658b01125a2ef439984fd008e293483988390e7a2b740ba86a10022293456585c9025a353a087c7f5008d034600786b90ae6313a065c021008e032c02c8777001e26040238609154e166c3bc8a710a56258c1ea895310ea1fec06840cb8022008456580cb1601029e3f488c880b3003c3fa40218022003c02c8999159a2b945758021008e15ec0878aa30c821e0c4968bbd172200d431e8ceb15222b7c05380390d42293c3d38151189d043e02c8ae50eee2acc08781192141043e008802100b22b345728aeb008e293c0a589f880b3008408b8059158e00445659027021e2a5c29f814e821f05c4094405980b2043a0bfc73d02eb18cc517410f802200842bd898d15c6011c3bc888f14ed016608b802100b2196c023857b021e1cf438e81710ef205d4053877719be117c24f845d00164a64902417580ea0654052c00f099610dc1708101074a2c446338e79128224ec052887f01db2df400783d517ce1ef45d781830a5a03b20b8c57b0e7a1c7432d81190a1603642d5800b04360b5c6f4877906c2092c2378fc8821f196c023896b0252) (ReplayFast.packedGroup 6 0x1e8a1e3c00f12b90f160078e8c8783003c3fe43bf80223dc21dec00f24210eee0078bd0876f003c63443ad801e483a1d5c01116550e8e007892e8743003c38b439f80223fc21ccc0111e790e4600891ac8707003c698437d8022119a1bdc01108b50dd60078b9486e70044713436d802219ea18bc00f062d0d8e0088f6c86c3003c90d435780222ca21a3c01107d50d0e0089100865f003c6e04323801e483218cc0110b950c46007901c85f3004492242f7801e30d216dc01109f90b5e00891f085a7003c6b742cb801e46da15ac00f1ba50abe0078c3c855700446af42a9801e14aa048c00f01210a9e008841a853300447d14297801e2792146c01120f10a0600883f284f70044848424d80224142125c011070509160078b8e847700448624231801e4382117c00f20b5088e00890b8843f00445eb4213801e202a108c01109d1083e00787ea841b003c7534207801e0f8a0bdc00f02f5080e0078dde83ff003c75a41f7801e381a0eec00f1c29071e0078b10837b004471d41b7801e315a0cec00f175d0656007898a8317003c4354189801e1d9a0c1c00f10d105d600788c882e3003c4e04161801e2f9a0aec0111329056e00787ba82a3003c3de414f80220a020a5c00f0ab5050e00785588277003c1ba413580222b72099c00f0f7d04c60088a7a825b0044191412980222992092c0111465047e0088ae28233004456a411780222baa087c011154104360088ab0820f003c1b9410380220f0207ec0110789036e00886ea8197004456540c380221b92054c00f0f490266007868880ff003c343405d801e1e9a026c011149900ee0088a8e8043003c65c9015129638847c740198d7e169a00ac011001e005401089811596296c5618019158e0a94581892d126624d45c8887316761fec6ef803b045a034416a84ed0c320fc441b9027162224140268aa70a1e43240438e6905f6098429b8f7b059e05e4155404d8ee600ee008800f00422b2c52d8015158600645638b03125a00d45428b911bbe24d43fd892b16fa21cc1528981159a45bc00087bb158a165c026920f19de15c435c80f901461bb40a1856b09421bcc02e81452016071410940198fb20044007801500422b0c52d8acb159a01fc00c90c720262b1403a82d3128624ec47f8b7d0d0e08ec65c84830af61c7a00cc00f004201fc5538acd002a2b0c04c88c3125a252c3c1822f24ae146c2858019008603fc21f808b09e213ac051859b0a1e14ac29c82f901b600ea051c57b0acd0266008867f004201fc5538acb159a1ccc00a8ac314b62e4401a866119de2a142b886a100aa1e0c117862524ae146c2858019008603fc279844f14121bf202ac00f1722198467784b9125624d45be87fb1d6a31a490886550c8a233c41986c100aa14ec2a181a480ff004400780211596409c56680151586296c4c0852900fe431c8098ac500ea0b4c4a1893b128a23fc5be87fb0d0e484465c838d09b2194c409848b0aaa021c434407f8022003c0108acb159a00545618a5b130201fc496894b0f061dec53883d51112182c3de407f802219fc0108acd0e66296c5658981172221cc3308cef09721dec53881891852057413e898880b3003c3c18b8f189e24b42a6900c80af004485c8eb1025100c62be86c900fd00860078015004208b426480310c52015c3c1892d177a2e444398bdb00b20b540548ceb00962c4442486bd09da026405187731559026631485b680b3005401084c900621dcc00886290f0617541168ab10a1e00ba02bc7d9004100c6008800f15aa1f6404c402180220054010822b0062015c1528f230f0624b45de8bdb00b202a403c8ae48153003c2ea8783125a2e446758bbd0d6619ac17b8bad0f4e3d7c0e6815f0dee0d0a04cc7f515a1015e008800f0062008400a80570c5217543c1892d177a2e444398bdb011e026453380350f162c443308a910d7a15c405483770dda1cf42b58cd30e3216ac53e813b001502a600786290f0624b45c88b110d7a17545de808f10e608ac16a804b09da21240518ab30a0207343f488c905c21dec53e40a78e3204ea051c00f0c521e0c4998b3b125a17542878c3f11920b840438447194e0aa410640998e6608ac03cc00f0c521e0c4958b7d12662cec1bf892d227e17545de8b91011e24d43fd807902f60f64048876d026501e600786290baa3a341bf82ff00f60ea443391731729015e0188021002a297456b8079112a24b43c186251e7e142c02b857b013216a42e9819d1f8a1dec82540998af6142c28980ff0b561a4c2e9904b033a3f1202bc00f002a00c456b8079125a1e0c79f86410c4a225452e83a512960e3443e8733004208ac04c80570cfe1dec539904b05c2084202bc3a500ea2b3c02b8cee8133142c56b8aa90a26166c02180ff018600dc681858d1ccd01e6007801514ba0e944c28b91006a300c6758cef1cae2a1c56786a10d7a15c403c86ed0e7a053438c86a680f3005452e8b9119de21cc4c2873301322aa403c85ed0ef630a45394079801e2e44675898519de1af416a8619105a012c48784ed07e221cc1d28ee3180600d445f8bbd0f0614044958935176a07345be87fb00561fa41c683d7119234dc17380870b3e01e204cc00f172233ac67786bd05aa186440f882d0096243c27683f110e60e947718c03006a22fc2cd850f1192)) (q (ReplayFast.packedGroup 6 0x1e0c496892b10e6221c5be83dd190e015c2c886dc801f07540078571025e29745298a550c6a21420c4c58d0c4a2d62097c1d5001e15c4037896b06ea189405a8dc3038a16345ac40b5950e18d453f400f80aa07540078f4520be02d404240c58a7e043a05ad0b3006a13d4496894b0f06276431a82a0801f075402a806f0bce1ccc007896914ce04a452e8a5314aa18d41e7878310a224b44958935012215cc5c88b7d0ff60314795400f83aa003c56b811715222a8c01a86351f3d003e0ea80550312057408c803b0446043c17186350f0624b4495888716fa0c6405a8c8707ba27642ab812f001e194a0c4c96b00aa148405e877b1d9a22ac17e832f10e22e245be888502e2153c2a58b9b03122a1c4b885b914d10756263806e82b7150c092405582b6015403781d5086e3f4403741d598ea15ec05985211aa64704069835a82b71ddc02a40ff972223ec054807f0ae21c4a063c50b01fd031613f8eb11311018654382471475015603784c700aa04b4166809f0af20bd420980c500c2031c16e836502ca003422285dd00ba250449d894510ea30c45be87fb17760d641c6815103fe3a7474f83d50cbd031609682cd06ce15ec0c782e3079e352c46a405580de131c02a8aa300c2417202ac06f098e03140ea8061008224cc59d80c702b6015452e8a5714aa3d444ce8a5e82b70464087810d051a267409a4055818e131c0ea80610af6015421b41138c6e18d451e4055898e01042f38733016647042ca925903ca189489d81fb00a9042655489dd155501564998b3b125a13d44ee80551555031e0308163057d01862bd84c70ef614842d4815b018e159c084859500c24964089853c83ab15ec263816703a710dc0adc57b0ef616a415640c580de131c2f3873302b6074c0208f45010a031433f81d483b714fc08641d5925a00d454380551501074e2bd806f098e073621b8167816605348e0415b8af601bc26385210b5202f43bd8ecd1156031c084814d02b6297451b8f8514a1056e125896b1d9a222c17e862510e221cc92c8b1f125a16543958d5b0a8a286a0a6c667193d042637381670ea1031e2bd85a923820ab2020c783043a13d429f8040818b24b4499803516762a1c53f8a8121ae267454440bb85060d7c2b980a881570e44153409b840a2222015ca5f16ce00aa037c7d900de0054166812d08261de41b3812d0562027c399840f031e0cb420b82e1018e09e40b284690316319c90385330eee0b72037c0150af2026c04f82cd056204b41b3806f065a0b8420b8889123a182c2f6815116be071a037c01501360ac42bc862b05ea18b404f82cd025a02ac20980bb02ca0d94006806f038e2d3c4a0893b128a239443a8b7d0ff609dc1c6815b1d62136411082e5072502ee0968413059a027c1b880ab031e15e42ea873306ce1dec0b182dd0a1e166c0cb8043058e02ec0e39207128224ec4a283d707b2239443a8be303ee2df43fd859d04ee3dec430874113da042429c40ab8e6604b41b3839b081d026e0a78015025a104c04f82cd05620d9c399840f031e02ac30480c5065a105c1aa82e1111211f413c891d11ca21fc0e680bf018e05941b284690bde18f444188950822026a063c367025a11f405e8715243a3eb2062c7790157005404f82cd056204b41b385790baa02ac16e80c5065a105c170810b04f2144443f8c31089222b2062c015013e0d9c09682b1059a104c399840f018e02ac16e85790baa063c0b1859b0a1e065c0a6837103a60e841e08b070d7a07542ba801909da076c40e894d12a621d4618818b0ff6309422482e7018a17ac32a4197831e027c09685711ede19d41bd86cb04ba250449d86ef0e1a1c3c34d818b16fa227424182e7041e04ca0a6c01505ba0d9c09682b1059a104c399840f031e031c0b1859b0af217540a68197017610da0cbc1c7240e25041e488e507ee30142f740bb8a16058c35081eb01160fa40cb83f70a3e10ac21a84a31e1204fc05d41eb8ce2142c350871914121d6c16c8180829b00541b3812d05620b342098733081e063c06381630af2175402182f5014e1a8466f81c7070205341308940814f029c1f480f5034e046c1b9819300d61d2c2e940a78e32029c005869703d6375459b41eba43a07aa021c50b0ce2010c07f80371a06399a0eac6750776250449d82e505ce21d4776889d07460c0a0b1c57b02c5031e00a8579025a104c16682b106ce05941b2800d018e0e04709863d169e01bc0e6889511da252c368840482c71cf41bb849702c502ae00a8579025a0ac416684130e661dec04f812d06ce0cb420b835505c2082c444847d0216247410480ab03aa105428a87e90cc621941688e83112a2e4402e82d50d7a0d7a20ac57b111d103e1718035079e22544a584ad1d06054448e838d12aa0a7c0e981d513a510362d084ac880b22d465c426191ca302c2f885ef09da073421187e9010e062a007c00f04c108a600782288417003c10541cb801e072a058c00f016104de007813685ab003c16a4011802247ea078c00f01e1031e00880c680df00440374227801e089a064c00f0191000e00780028803003c86541fd801e07f21fcc00f17510fde00885b4846b004411a4339801e0ce21fac00f09ed0cde007833687e7003c627437980220de21f5c00f17010f9e0078e5c87cb003c92643e3801e) (q (ReplayFast.packedGroup 6 0x76a00ec01b0ee200740858341002a006c7e8905e803b042c1a0801500363f44063806f003a18943238a6b12ea0b841ea891d038a180435080a4803b007403780c7074a0d0400d878306ea00fc4968bb50ae22e4443981c7199a007c350817f00550076037810b0682005400d8fd1018e00743238a6b14fe029439a874e80df1edc06383a5068200542f3801b0c12003c4c68f7514ee09e4170847d111221d443f8e9f1d362ff405f8893020a03b200ec0c71d9a1edc45583a506821e0c4458bb5003a09e201fc3a506821e0c1ba892d125624d42ba8b9110e62df43fd820303320e341d6806e8067003c3db814e805f08b40a7401b803615e4007832501e602cc22b80c700360cb41708579001e0c941b3812d092a08b408582dd0a1e00bc15880871282250c43a887f115e30c40c5891918520ca42688e810bbe17840e280bd05ea11142a0803f0066194c074883f0f2227a40ec860d1e6500fe17a81c5056215e4192812d0d421ae435d860501a203042108841088613ec400803f08d902f674082e109a20d9c09684390c06181433686a106e208343c886fb0ca5021e00d80b308ae031c096800f064a15e419682e1045a042c16e850f005e0ac42098367092a080c0e3866105aa1a8435c84ed06be20fc04382f5088a02f42ef85e10ce6039c0688c2710e22c7c46087850b3214e2068c1c503b205ac30040bd83160b4c44b80bc810f006c059822d025a115c0078661018e0c942bc832d05c20b74287802f11f20ac2017c5d501a619da00dc0c7092a00540598457045a003c043815d0232047c0988f7f05c2042c086802f0a1e14fc5f5801b021e1b7c0264087818e125400a8103010e03449288649237e2912068c0b308ae031c04380f514e5021e08180b308ae0e940638495002a179c116862f1efe03441ba892d126624d42ba8b9110e6246459d87fb0406071c00f83f109da02f441a810b010e0e0c17d811b059e160c20481791ef6069208dc5370cad021e3b182e1010e466c308410b8ee602ca081c0c7092a00540078ad1020631ac31b91bf1491040e0598457001e031c53b80f585c20e9424a83751b164952079c63105ea102c8df82a4814f15cc2ba835f1012029a075c5d502e6034e0c1893a818f1dd405940bd8d5a24140ac83f08167003c0a740a790aa08c204dc59701fd024e2a082c681170f7c206406f89120344049401b840a24b4495801b02ea2c7c37d816f0639010e2a1810c806f1514087401f803a007c57c896c806b25fc5818a4480171cf424b800a805316941ef84ac801f003c24a87790fb2003c01482cd067e00a404f82cd025a003c19e841306e200d401b80bd0af6059a01bc6670d8e10cc0a691c70c0100d601482cd001e0cf41b8806f05ba15e404f8367025a1254158803705ea18ac01a83650f1a18f44764035805215e403782dd001e1254166833d06e200dc17a8445056218ac2ea812d0826027c1898035031e058c287859b032e06dc05386a119de072c903894111da0f5c1ec81f70cbe2f2201ac5d5079e0b8c01a823f100623b42cb85a50b4615ec05189971baa12840d683b48053003c014800f1a1a022c0378a57092a3ffc01bc0c70ce200dc2c6804281170d04007406f801e1dec24a400f8fb2003a017c22d021a04d408c850f0bba00ba035c67f1311015600481428083088c755810c801f01ac037800f1fa201040458049066610dc02a8c750ca21c7407981a90dce01a492c83ff0b9a4702045c06f001e3f4463a80410b5a16340e6406b8ef2003a02acfd10ca201240598595086649644d040418eee003e02a806f001e010409682cd013e15e420980bd01360d9c09682cd013e0b74287810b065a166c36384c701d610dc1f4808b025a104c0d380f50236034c1b9806b0ed61bbc034837b0a9215c46b884a281d7131c3638e5b02061c640058f6f14121a5c24e8250813715e41b3812d0ef60cb404d888f025e0dc205ec57906ce04b41b28165001a17740e38943127623fc5be8323056601fc2c88cb91d620a8c245854d0ca6021c3d540ab8bba24b44958b9111f62df4646807f0a9a32e2020c05500de02ac0ea80851e8a417c27a84370202055402083a5125a24ac49a8b9110e62df43fd82d50cc2071c0cc8591077a16742b98833031a0d7a055c06f01562b5c08b8a67074a131c0f540ab83aa003c037877b015604a452e8a55234218d43c1892b16fa3ac46638a5f0dde1b1c504921d03c902ae3bd806f0156261408c904b14e609e4170847d176a247405e8783038a062429040ab8ef601bc0ea80550bce1ccc075811301561e0c496892b176a2e444398b7d05aa0e9433081c7077a06642b88573116e258c2908989147202f40e7830283ff1a841f941eb954618d43c18375125a15c4439877b0a4202f41b641e59f5a33f41008e9282071c6490e40eb83aa01bc075810f02aa151409240eb83ca1dec081854512ea29ac1ea83a501d62ed444788890f0615c4305889082070e945118961143e18d4081888e83cb01bc0aac167025f16242c685ac820715c41ba40578ef61092007c05500de003c0968367059a027c0c782e3006a0e6c44a894b02060f3c4ec859118f6235448e8fc5080609d400680bd038a0554161895506be1b1c7d682950ae6093c3a4400f80aa075400781170252046408786350076) (ReplayFast.packedGroup 6 0x92a008c003006a00443b984368023003c029830d005200d46358783125a2e4476580110ae2099a01ac053005246fc21c8061006a24b45c88d75001e15c47b78d5504cd0186007805300522b445458cc111f22142029c02900060a943c1892d12562e4458f82af0ae2014c2e1805100c21acc0b98029054a2a1c695834680c32a2c3b9871a80a71dd400140519d96003a01fc783172608ba01ec097001d00de1748d070636037c16240298fb2000e0148119022e088c00183eb023d000e0078029022e0464001803d001e0c5409284c7006d00f6098824b177e199c146813510be18d47ae810e8053053c0078087000600a456b8a91007a29f445582e91f0a293c1868a35098e45fa01ec00f072a266439985e70536293c31b824710a224b449989350ae615d45c887f916761fec7958315098e28d4551803d014600fc4c483f10da21a5432a403f859209f411c4029800601440148a8714e6003c2638a990a7e1514515830d148a07f46ad4029801e014445580870006014c014803f0f06189404a893b1e562e743508571086648ec1804029801e179c3638bbf1fb2017c3c18029126625b44ba89650ff22f92029c051000629a403090d71512014c42f86671eba02d2030c00f00a229a44b888ab010e000c3638bbf1fb2018451d805f14fe24ac7c2873702222df43b1876505d60bb418b870f0b221102028c08700060144543800f0536131c522805f1d861dec5544051801e014404380030536014c01f8783098e044a01fc3cf125a24ac49a803f17222df43fd8f2b173a321c758808b07ba09fc25c91e880a7021c4b890d71512018451d8933015618dc59d86b10d5e3f0c07c4051801e000c363867f0e66021c2f38fd902921e0c496892b17222df46438591077a189c48380a500de3cac02880530d81029600786c71fb229fc18a90aa81470f3478c409596fa2c7c1b08eb10c16435c0bb8a74810f003c00183b90af63b2c0e9406f879e00a2008c00f181e477c0368011057901b621d80670d9e0484007867d0c0a07b415e406b812a292202fc113153219345224011801e10e46ba8b6f033e15c40ff40038006004408c803b022e032c111862907d61e0c08f892b16fa276463d80410b2e1bbc1468025801e15ec05184a1093635ec29086cb1ab2020a008c011159a2b5c3148783125a2ef4548885112562c7c2b880030049011e17786628067003c00d850b02423d546208747055500960078ad70c5217545598543146a19bc06a8e190a3e00943e54011801e000c0088ac3150a260485e80291f0e19bc28d402987d61e0c428892d125624d401f8b9116fa1fec7958eb104fe007e25c89888023000c00f8985150e426c55480291f0e004400740298f062144496892b007e2e445be839d1e563aac35e86ec803f18a43c1892b16fa17544998b3b078a23c44968bbd1722023c5ed89350ff6007c036803300520bfc01fc3cf012100ce1ca83cf071a049a00fc00f0c521e0c4958b7d0baa24cc59d892d177a2e440478bdb00062a041db82ff07520dd42b88ecb2059006e2d9800e802319bc28940038022000c08c803b022e01343bd813104763ab2001c0111f0e1e0c4958b1f0ef638643bd80111f0e1e0c4968bbd17b624ac58f8b7d12662cec4438b910a5222ac0b8801b003e000c5399161072a153c631401b801e0d8437781710b2e3e1c60785290af63b2c28e84210066006c05184931baa35ec2d9823503c60fb2019c19d150e28ec5428a69144223c439b80df024d007e7c3892d177a2f6c4958b7d12662cec5438a3b150a44fc4788d3901f100460088119022e032c2ea8629007605742948783125a24cc4958b3b16fa2c7c1ee83c5003e04c417489b91856081c0ba82090575007e00780cb0c521e0c4998b3b0baa24ac5be83c500760f7449a87fb181e0074115911d071e088c07e838d07d6100c135848c803b003c0f481df1ede1e62008c00f0ef6004400e8c0f003e3cfc090826b0cde22ac01984c315ad00ce32e8033158629c401f8941127621fc5be8c2b0c160d8201fc981173a3cac2ba857300d601d2019c3950c5229cc51582e9006621f444a805f1a3500ce1ca8b91110e2e74795813b0bd2154c0ba401f802a1dec008801d0f0624b44958935177a2e444438b1f0ff62f6c00f8ad714fa2b3417485d50706023c4558b17026e08241ca8b9d1e2e029a015c66b0d6615c414e401f8f0624b45de8bdb12562c7c5be8b910ef6004400e85290fe6000c5618a7305d20f6c1ca8c030451000e045806d190e29c488782e907b630ac001838301b900461158010803b003c115857b1d96004400e82a506de3cfa00ec00f0af614742108ecb0b521e0c496892b126a2ef45be87fb003a2b5c4d785870d66028c572836f1ba90076294839513b20e3463d83cf0806138414f8812803701d480990c10bde40a427f401180222a1c4b88a91150a1ccc03c401585e6003e007801b00661dc404f400f803618fc00a84c9001e298400d80470cd2005400784c914ce29840948783125624d45be87fb075a007451b82cf0216295c1db83f90c3a20dc06391a10a860244925401d801e005453084c914ce1e0c4958b7d0036011c09489690216031c8d08a5102da331c09987f10dde35a42cb8a53125207840518f6f065500561a0801d002a006c7e8810f0216)))) (q (q (ReplayFast.packedGroup 6 0x65e37a800e832709bc007418d977e003a038c071001d0626259800e82ff234c00741798602003a0bbcc47001d05be18a800e82db0c34007416b88f2003a0b3c01505e1058e284800e82b3210c00741558b62003a0a6d1df001d020e041800e8293465c00741478cfa003a0a2c1f5001d050e00a8576827f3de400741398ade003a09bd1c5001d04ce8ae800e825f459c0074129997e003a093cdc5001d04761f6800e82370c240074113802a0eba088cf05001d043e783800e8217005440b410592e6003a06bc0d7001d035606a800e82070c1400740fd802a075a07cc30f001d03de185800e81eb0ec400740f38766003a077c307001d03b60f7800e81d3078c00740e783ce003a06fc1ed001d03760ef800e81b70d4400740d986a6003a04ac35d001d004600180110093003c06a8afb0b2a10ec7c5400b8e86002a008c00f0022032c05f803b009a37ec4958b7d125a2ef408b82110006035404a8049021e03641c881510a421bbc57d8fad0b1210846e281c5243a0d5c2f940d9801e0d4c08e80f703b5025600780d50022032c05f803b009a37ec4958b7d12662cec08b82110006036405283911d56054408686ef0eee3eb490e827a8023003c05f8011047a02cc33c8783125a2e4400180d51d96003c2b88f6f066e0ec47bc804f84ba05a2017c02f001d004600780bf01ba036c06a804f001e035405f80dd0cf2142c0018659012a114c0288f6f0b123de46e281390eb6078c03a871d0b9e1714008813f01de0f240cd404f801e19e4001889f125a2e4429085711ede16342c48337076209741c28ed5009e0e2c2e38d050026128a06ec003014b003c8cb8843051e0ecc052400b8016003a06dc0d90005002e1bb800a81b3003c06a8ecb0a4616042be842b00d237140f181450add009e007915d06ee1d0c005c0270016126c27140d3801e077c3c3406f83e2003a001c00301a603ec3ba806e81a7003c05f80030cf2465c42183bf00a101be037814e81a30d341cf40c78c5e3ee2062c0c523ee0d3c2fe40c185ae0cec1cf406f800603043bc806e818b01341a7812480df000c03780c18cf203ec05fc66f001d02f619a813080df000c03790e50167003c06a8843232e0a3c7d6406f801e000c037834d0cde0492037c00f000619bc14d806f016618a405dc34d145102ce00780030cde01bc0078003064e1dec14d866f086e146c05a8047003a19c428581210ae20c2414c82d9071e090c3ad8df903f61bbc630406f869a28aa020c00f0cde0102023c00f0cde10dc020c0b50b66048400e821505b2090a01dc34b0099005e527834f1469000e059814f002e00ec087801700061ddc0ed403b80063f4400b8117019600ec08786410f0624ac5be8003008e1ddc020403b8176005c08b82230076000c3bc813105d21ddc086880306ae00f403740bb80061de4029c0530115005e0018771029e000c00b806198ea19440308096816b303c00740639bea041a014c00f1aaa475200bc01700ea018c014843d0f0624b45c883f30ae23cac69583fc80c71f640078029016a018c11e866f086d018e031801700ea1e0c1f9892d125615d45de8b9116fa30bc02e8ca51e562a4409e83a70175018e0148047816a00e60078437005f15ec7654017805e000c3908017005210f43c1892d17220abc2b883ab0a3900be00b814e804b15d42b9835f008e029a00bc029002e02d4012823d216621442b88051086d009600787d90e6619fc01480030ef200e44558025127610dc8598c891d950096001860916fa2c7c7558a81017a29b200bc02f001e00a400b823d0f0624ac58f8b7d00061c5411687770ef215ec0128ecb0b2e05c410c4017800600a4007871500c6337c36580d70b02149476b92330832070400b4063801e1ddc38a86970d320f8422e8063002e020c10d8c5f038102f617483db07ce081c10940b58eee000a059c771000500a600187710052053a055c2c10d66146a043c49107e500a63ec802880c3470c0074029801e00a40018fd100c201bc04381bd015601141b480a1086a094c06d40ab801e02941488293140102960078f6f08c201a2043c003005201840378fd100ea142c32c88ab002201140508e33086a021c30f875a810f003c04380979af6003a008c50b0cb23f4404a875b0dde1c740d380a5012e15c40084097801e006c2e981e30b2e025c50040a5801e069c7b784610ba601a42cb819318fe025e1c7805d240e25045668bb50ac1025600780d522663eb2045c00f0a1619642bd8c0f00363b2c28e812103c60da406c843507da3c042d7828b251d01be007850b0cb201bc4d38147010f0a2c14483ec80df003c6078cde80c3003c001850b0cb2114c7e88029115619bc3bb803d00ea014c03081ab00de1bbc0118f6f03d20b643ad82871ef230840414023801e196400d821700c62ee428e8d7b08de008a037c36108f501864a58b911e5640ba029c00f0a161964337857b01b2303c00d85af003a048410b871d03860b641438458807b003c285865908a600f400d80831ede44cc7bc89a6807b003c10b81df1772070c12d8d7a80531de4001401187e62f8426e4003802200a40928003008500d6223874105be440a014c01100060434062800f0022046401e866f0052227c8cb8843125a071410f8bbd0686108439d40038ee6000a014c00f0cde) (q (ReplayFast.packedGroup 6 0x5c03a8001002233a400880030ef203ec82783f3125a15c45c8801b00ba037410b838f004f03e489d80d70241005e00180010e2a487400880170ef20da4027801106d2000c34b8a0902d607cc0418499021d005e0008777002200f421b40158006009c01840058eea0472000c015000a000400890e5113e24b44998bbd172224645ed8017005628a45218ac3158e151409c8c1e805700443b982c10056144a00bc0110ee602aa002c7d90003005400280752026011c0008017007e0ce444f815f125a24cc4958bbd172223ec48c8b3b16fa2f6c04785ef1ebe0fc41af83c300e642b414b831100b212ac1ec83d716a20e2456c4073949e2b5c572807d15bd005e00880c5002d0166039813d159d011e0238005202601d400a801121ca023402c4065813632e2023c005202601d400a801121ca02342bd851b00770dbc04e4005829e000c0088015008a011c0028369007615c403c8065009f1b240a240058006011c00a801121ca0114002833906ea1a841c7807900ca013c7b74079802210da002c3130006011c00a80310022439444f8091125a2ef45ed800480e7164417f40658a16006c504874709e500162ba85730ae22e445de801100060dac21b851b08c6006c2ea81ad011e13b445187e902ea042c00284290b0e17cc35081c5141201cc8c3403180620ddc088838b070e223408e83210235011e0018015016a337c3bd8225007615c4290851d006a461c1328e5b01de3b5201dc01500224394001833906ea1a841c78efb1daa223408e40358312006c034825d0371005601a8015007600443ba851b002203ec04685d50a2500d600a803b045600440238065006a0e7c2a1836280cb404c00880fb209e0fcc496893312562ef45c88b3b16fa2f6c02e815f00ca3d7c04785f1028606bc0d98183072e143c0848ab280cb2b0c03c8acc806b005400180db025e00d2023c14f002a00ec11580110e66009c02380fb209e0fcc496892b0ae615d45de8b9116fa02445ed805d012a0e9c5668ab314fa13b42ea850f107e24fc0ba4047800604cc00a80db006b3dbc02340158ee600ec0088035002a404c068808d00032b1c5618acd00022b1200ac03500221dec16b80c1002a2b1c56181291599005601d8011006a1dec06083f30ae21e0c4968b9100ba057c5de822b00ca15cc00a4065972201741c7857100060ae415b826324f21a7c0c98565068900d601d8011006a404c03280590ef603ec0464059a02600445668ac5205202ec02c408d87e61e0c2b8818680cb404c294803b045600443bd904f01f624b449583f3177a2df45ed8065158626bc03cc257158901965c8805d02be2ef42f8808f1ebe050c30c8519036605d201ac03b04560044001877b006a413c07d892d12560fcc5de8b9116fa15cc2ba805d00ca2b0c5668c870b220ef47f6406587e615d42b98571002b34ac00a403b802200ec39980ab00761acc561873300221dec3b982d7018204a48f6403b802200ec3ec8773058100ee008803b15a22b1c8f682c1131a0044115877b10f601e201dc0750022000c099803b064e019407d834d144a14fc043824880cb00443bd80fa807700ec11580110f0624b44958bbd16fa2f6c0328091011a428c04ac079027d02460088512811b1e0c032892d177a2f6c03a80030266004485180db045601e4553853f152e021e7b7804080cb1e0c4968bbd17b624ac5be8075000604cc350877b00ca29cc56b83d5198e1bbc7b78a09040205e2032c00300ea1dec3c18933167604cc350822b011a2b342ea8097010e019403a86a10ae204840c4851d1baa3c22046c9350ff601d433f807914e20f54048827f131202d4836408786ea0e3c7d6800302d20994041842f0932023460e841e807701d41158011004e2b4456391ed01a2263403c4027804e000a01ac13300620ddc0888069056e06d2008c011010e047c01a82db018e192404a804c806b00d40248002806b0044043811f017e013401d80bd0f0624d43fd892b1266246406c82f9191613540808b7d059e2ed4082810d022600d43b88118806b021c01d8011017a1e0c5da892d177a24ac5be89350ff602fc02680d9023e24cc48c8c8b05f21354082810d163e2cec065813102ba08145ae80d5032a2f240e483d305da00d2089c11707220eb41db81570efe101a082c0870022047c16780bd020214a40828773022503560088087023e252464284b101a9044e08b8391075a089a082c131045a045c1c883ad02c2101c0bd881281b3021c05f804d002200ec05e8783126a1fec4958b1f12662cec49680cb0262047c0ae86b50d6e03541c883d107a61dc408c85d5040a036461b8bc9021a1bec2238115032903662ea8399186d03560438011023e0b3c0ae800306d634940ab8112807705bc00880870196036408f814901aa02fc0e283570076306206cc16f0022093406ac00301b2021c06a815901e600bc3ba8117017e00ec0828783046a1dec49586ef0ede043209fcaa70b360aa209cc6fb07c9031e00880c7054904a61ea83ea818f31ac0bf806a810f000c024808680d7031c03540878022000c06a80bf0a423eb42b8858901ea04fc0938159111a021c1268139025206440fc8698812b02540bb4087802219e4043419b8afa160409380ed00d100463ec8010802b005423b400f97fe003a0ccc5ff001d) (ReplayFast.packedGroup 6 0xcc40578425040a0bdc43e86ef110e018a010c5bd0c723d7417a401991fe093c04c40118002000c002802505ba027c013859b0a1e00641b5857905621754015836502ca00340088cb91a3215d42b9894d129623946188b9111f61e348a4804b013201fc02d884110ba06ec24588a5004210a431680fd0be900ae002800105ba027c2cd850f06d60ac42ea867f00620dc431683c100563b4c040894d129625441968c31031622fc1ac8dd92192184422482f502ce02c4052812b01ca0f6416381a1101900ae00082b105ba027c2cd850f0dde00cc01585711ede03d412e838b070a048c1e4814b10de3aaa019c0cf00a100c600082dd013e04cc05f8f6f058e00ac769894d10fe30c448682f50036034c06e9187065a03ec20b81fb1d2d00ae001802b22921bbc386870f006600c40544033800600142ba857300620fc4019402b80020b742cd893b16fa0b2c01540338002000c16382dd0b36195430d83d9034203844a89207101a10dc1c781231bd6006a018c6a1141200ae00d8436804f000c00080050032009416e836b0af20ac42ea809f005e0b1c0158371006218b458383c106920d940b2800d0066165c65c8027129a22e44728397002100ce00180010af600340b283650af2175407f856b11da44243c68f4f05e9009e65c8021129a21746188b6500f5009600082b1013e15e4012837100321dec19680810dde003490e8026804b00040018005004a00642bc82b10baa027c3bd832d082e00cc1b28165001a3ac45f08cb5129a252c2ba855103162e4420082ed22920332019c133004f3dbc05a851d19be01a425d8f090069009600080190af20ac42ea809f004a1dec20b40258002000c2bc85a9000e0d940b2800d1d6203fc4a540198002000c00285790562175404f818f079e00641b8862d160e0f0401282c7006e0b74013859b1d563bfc729894d12a61af42ba8c3103a20fc42248654804f000401b8019004a01140c780130af6009c24b850b188202d466f8757006500de000800300320dc401282c706920ac404f85790782063c1e783950a521dec196842501e221f443f8b91110e225c4a68b9d18c6028c2a983c6804b000400c818f0562027c08080b3000600042bc837107820f3c1ca832d06621094040887d10fe1c34443889704e2318a00cc0030002063c04f80bf0056006416e850f0b36394c056857101b6010421b401980020014001802b031e004c05f82c70cfe027c1e783950af20ac42ea80b519be1dec19680af01f6009417a862b041600dc1fa85a10b3e195400c857503460f8a01bc001000a15e4158862b065a027c0c783cf0baa05c405681b7129a145c28a887f006d00960008005000602bc196809f031e0f3c1ca850b0ce2048413582d90eb61bbc1be836105ee252c104888707060092015c0bf0af6008c01382bf01b60102013c437004715ec01d40138002000c04f8165001a3c4a008c0010006027c1b2800d18a100160008366800704b4000c005002210c40098001047a12440088045000a1894001802306d2142c0508453086a044408780f701ae020c074812080471de4002401380261dc40024013829e00140088237000a000431280030a16114c00980230b1a3dbc00e80f90106085c89d402380260014001801b01ba085c0134013800a000c08880f501e610d42c4801d0a3e06040118103042e1d340a04005800a00040098c6b237e01aa009c0050002000c0078012802f035c37381468027131c02f400580020a943ec80050002004428d86290a2500160008f3f1f0e0a943128003000a142c05a84510242007403381270106000c12c80f503263b52002c00301b604bc0434001802200042188005007e004c3b9810c802700ac002c005000600fc3ba804300020044827892d1722005c00991bf086d005e1c7811100ba162435080708027000c000803f0eea00441b48017045a066408e80d701ce004c0df83ef016d004e1168385070e09a405b80890025010e3b9803e800b00fc000801100061f6402187750332035c036814d1c8601a4076825d002e0a54120800480870444079806c807f00040088431029e00fc15f8001007e131c0cb403f80020044001877b001e0da400b803d816a33f200bc06701da043a007c0df0cce003c26b86e701ae049a00ac77b06d2089409b815501ae01bc0768cfc8017066c2924007801603d41bb817d001500060008007029e004409287730085001e0088001024a010c3bb8015000e1f6400b402b8022056a00bc011000204941a68135022e0a34122885f0b3604c43bd810c800f000408c801506ae04d40658011024a000c1b5822d022e0a341a6885f0f0609147ee892d126624ac5de88fb16762df41bf8379078a3ac40c2878100f6001c42b88b31092388423a80c8802b00440008125002a1ddc021401580021f64008812502320d343c1892b16fa00540268043002204941a6811701961dec098839102c2081439b85972256329a00ac7d9002a045c00181331ede005c08680850b360b2c00d4017800604cc7b787d9022e1dec1c8851d016a054466f86ef141200d2000c0010ee2053c00b8075002200ac87283f3007a15cc3c1892d172201740af838f177a30bc4958b7d0ae2000428e8421139a1de408e81c5074e17dc1af813d158900f601580010ef21ddc04580788057))) (q (ReplayFast.packedGroup 5 0x4e00380010012000c002801301ea0ac43598579002e0d9437880c30baa0a9447689151eae0a146fb82c303ba0a5400c8942802f001c0048001002615e415885d5054a0044196801505ba005c1b88331059e081400d81c5023a044407a80f30b120484028809305e9006e00180090d6617c44268232802f005405f8437000e00040098281016a048412e80f50f8e0e1200ac001000e1dcc1404013800e00040018009000a0a0411682b10d660a94008832d0af2063c0578173072a0f2c7e680eb1282250c49d82b511ca30c448c888516ba3d5c08381b10d0900463ba800f800e053a006c2bd02c600f2005c4390051002600380010649001e0048061000d00263ec80050006000400582c70562001c304809f0022003419680fb082e004c0d6800f05ba166c28780e310c625344a5843704da21fc5f188fb0cb2324418f853905da07ec21f80090c461bbc38a8b5106c9004e0008005001a0cb4008809f00160b1c0038609001e0b742cd850f01c6218c4a6894b086e09b443f8be3117e006c64885390ae20bb417580548023002c00387790046014c21b400b8fb2000400180050562027c05f8371005e002c1b5800d065a105c198800f05ba218c4a6894b10fe2e4447d8f932292012c42e801106ca05942348337100615d42b982ed09da0d7c05c802d00ee201a008c00b000e1c54019400f8eee001a006c779000d002e0008003000a00bc04f82b1000e063c1ca83cf01660cb4057877705ba166c40188631ca63bfc2eb85d90bb6252c35f8887014d001e3ec80010016001c008809f0af2003c1b8801306ca00342ee84c705ea1e24008800b001e00f407a80ed0ef60472009c001001600443638fd905ea004c16e854100920b1a009c00b0022003c36380490029002e000818f0022027c2bc800b079e31ec4a6894b10fe30c45c888870026007c16e80010022063402b8370801700040c780070022027c00686c7031a3f641b883cf00160b74755894d086e21fc0b784248017000404f800d00220634377803d016a03b43bd82ab0239001e0008003004e008416e8011013e15e40078371004a001c1b281650bba002c17a835911da2cec4a780648017199421c80170015001e00380278002027c0c783cf00420b740088579004a31ec4a6894b18622e444438013003f00040018005072a179c399867f0d8e06347ec837105ea0d643b18b9d1e5609cc09d8153003d0096000809f0042004400686c71fb200e2010c001013e00440128007001a0d942bc800f06e21dec12a832d129a30c40108c80804b00040c780130006000404f818f079e0e5400885790d8e06343bd8371065a) (q (ReplayFast.packedGroup 2 0x1200ac001000a004e0b682c7237e0bd400787730a820b72002c0010012000c15886b300220cb42bc801706ca1bc487f8371002a02fc1fd800700120004001800505621acc008832d0af2005c1b286f121fe0dc400a8463050208b416e850f0baa0a9405a801d024209ac0098bbd172205d449f804b1081) (ReplayFast.packedGroup 1 0x10ee2003a000c001000a002c001801306e1000e0018007000200241b286a50022097c196400b800e001400a800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469668 : (runProg 6 (evenMask 217) (s2469668,get4 s2469668 0) p2469668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h105 h106 h112 h122 h123 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2469668 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3357,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z903,Z4002,Z903,Z903⟩,(R u32 Z1601 32),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z303 71),Z3577,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z4080,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1851 u108 108),Z2707⟩,⟨⟨Z527,Z3810,Z527,Z527⟩,(R Z1294 u58 58),Z2038,Z2815⟩,⟨⟨(R u7 Z703 7),Z3925,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R u112 Z2359 112),(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3422,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z4018,Z937,Z937⟩,Z1693,Z2639⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3633,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z4111,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1895,Z2753⟩,⟨⟨(R Z579 u108 108),Z3835,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u123 Z1355 123),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z2843⟩,⟨⟨(R u32 Z745 32),Z3942,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1492 32),Z2398,Z3168⟩⟩,⟨⟨⟨Z163,Z3495,Z163,Z163⟩,⟨Z995,Z4039,Z995,Z995⟩,Z1749,Z2661⟩,⟨⟨Z427,Z3716,Z427,Z427⟩,⟨Z1158,Z4139,Z1158,Z1158⟩,(R u70 Z1944 70),Z2776⟩,⟨⟨Z619,Z3876,Z619,Z619⟩,(R u32 Z1388 32),(R u44 Z2232 44),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z830 65),Z3962,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1529 u96 96),Z2424,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3545,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1043,Z4059,Z1043,Z1043⟩,Z1798,Z2683⟩,⟨⟨Z481,Z3775,Z481,Z481⟩,⟨(R u57 Z1220 57),Z4162,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1978 7),Z2796⟩,⟨⟨(R u70 Z661 70),Z3903,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,Z2306,(R u57 Z2926 57)⟩,⟨⟨Z875,Z3980,Z875,Z875⟩,Z1552,(R u57 Z2503 57),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3376,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z4006,Z913,Z913⟩,(R (R u32 Z1613 32) u64 64),Z2594⟩,⟨⟨(R u71 Z311 71),Z3593,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z4085,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1866,Z2722⟩,⟨⟨(R u44 Z534 44),Z3818,(R u44 Z534 44),(R u44 Z534 44)⟩,(R (R Z1317 u89 89) u122 122),(R u112 Z2051 112),Z2820⟩,⟨⟨(R u71 Z714 71),Z3929,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),(R u112 (R u106 Z2366 106) 112),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3443,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z950,Z4025,Z950,Z950⟩,(R Z1715 u42 42),Z2649⟩,⟨⟨(R u1 Z376 1),Z3644,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z4126,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1909 6),Z2757⟩,⟨⟨Z590,Z3854,Z590,Z590⟩,(R u32 Z1376 32),Z2170,Z2847⟩,⟨⟨(R u112 Z778 112),Z3946,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 Z1497 32),(R u112 Z2409 112),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z190,Z3505,Z190,Z190⟩,⟨Z1001,Z4044,Z1001,Z1001⟩,Z1763,Z2665⟩,⟨⟨Z450,Z3722,Z450,Z450⟩,⟨(R u32 Z1174 32),Z4150,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1951 70),Z2782⟩,⟨⟨(R Z628 u69 69),Z3881,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1392 32),Z2276,Z2892⟩,⟨⟨Z849,Z3968,Z849,Z849⟩,Z1534,(R u128 (R u112 Z2469 112) 128),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3553,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z4063,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u44 Z1810 44),Z2687⟩,⟨⟨Z493,Z3783,Z493,Z493⟩,⟨(R u57 Z1229 57),Z4166,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1994 71),Z2802⟩,⟨⟨(R u70 Z673 70),Z3907,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1426 u96 96),(R Z2324 u105 105),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z882,Z3984,Z882,Z882⟩,Z1572,Z2542,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z4010,Z924,Z924⟩,(R u1 Z1649 1),(R Z2615 u59 59)⟩,⟨⟨Z315,Z3613,Z315,Z315⟩,⟨(R u70 Z1102 70),Z4089,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1879,Z2729⟩,⟨⟨(R u44 Z543 44),Z3825,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1321 u122 122),(R u57 Z2078 57),Z2829⟩,⟨⟨(R u71 Z726 71),Z3933,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1482 32),(R u112 Z2371 112),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3467,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z964,Z4029,Z964,Z964⟩,Z1725,Z2653⟩,⟨⟨(R u1 Z385 1),Z3661,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1144 71),Z4130,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1918 6),Z2762⟩,⟨⟨(R Z601 u5 5),Z3861,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1380 32),Z2181,Z2858⟩,⟨⟨(R u1 Z798 1),Z3950,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,(R u112 Z2413 112),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3512,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1025 u5 5),Z4048,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1774,Z2674⟩,⟨⟨Z459,Z3739,Z459,Z459⟩,⟨Z1186,Z4154,Z1186,Z1186⟩,(R u7 Z1965 7),Z2786⟩,⟨⟨(R u6 Z638 6),Z3885,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1403,Z2281,(R u128 Z2899 128)⟩,⟨⟨Z858,Z3972,Z858,Z858⟩,(R u32 Z1539 32),(R u128 (R u112 Z2481 112) 128),(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3563,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1065 6),Z4070,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1837,Z2692⟩,⟨⟨Z503,Z3789,Z503,Z503⟩,Z1237,(R u71 Z2002 71),Z2807⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,Z1449,Z2329,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z892,Z3988,Z892,Z892⟩,Z1579,(R Z2563 u58 58),Z3327⟩⟩⟩,⟨⟨⟨⟨Z35,Z3390,Z35,Z35⟩,⟨Z929,Z4014,Z929,Z929⟩,(R u65 Z1670 65),(R Z2620 u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3617,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),Z4107,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1884,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z575 u108 108),Z3829,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1344 u59 59),(R Z2086 u42 42),Z2835⟩,⟨⟨(R u71 Z732 71),Z3937,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2393,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3473,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z4033,Z977,Z977⟩,(R u106 Z1733 106),Z2657⟩,⟨⟨(R u65 Z405 65),Z3689,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z4135,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1925 6),Z2767⟩,⟨⟨Z612,Z3868,Z612,Z612⟩,Z1384,(R Z2196 u59 59),Z2863⟩,⟨⟨(R u1 Z806 1),Z3956,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,(R u112 Z2418 112),Z3231⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3521,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1035,Z4054,Z1035,Z1035⟩,Z1780,Z2679⟩,⟨⟨Z468,Z3754,Z468,Z468⟩,⟨Z1202,Z4158,Z1202,Z1202⟩,(R u7 Z1973 7),Z2791⟩,⟨⟨(R u6 Z648 6),Z3897,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1410,Z2297,(R u128 Z2905 128)⟩,⟨⟨Z868,Z3976,Z868,Z868⟩,(R u32 Z1544 32),(R u57 Z2496 57),(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3570,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1073 6),Z4074,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1847 u108 108),Z2697⟩,⟨⟨Z521,Z3801,Z521,Z521⟩,Z1280,Z2014,Z2811⟩,⟨⟨(R u7 Z694 7),Z3919,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1453,(R (R Z2355 u42 42) u48 48),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z897,Z3996,Z897,Z897⟩,(R Z1584 u96 96),Z2579,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z4003,Z905,Z905⟩,(R (R u32 Z1609 32) u64 64),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z308 71),Z3579,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4081,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1852,Z2712⟩,⟨⟨Z528,Z3811,Z528,Z528⟩,(R Z1295 u58 58),(R u112 Z2042 112),Z2817⟩,⟨⟨(R u7 Z704 7),Z3926,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,(R u106 Z2360 106),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3424,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,Z4020,Z939,Z939⟩,Z1696,(R Z2643 u113 113)⟩,⟨⟨Z368,Z3635,Z368,Z368⟩,⟨(R u7 Z1124 7),Z4112,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1900 u69 69),Z2754⟩,⟨⟨Z580,Z3837,Z580,Z580⟩,(R u123 Z1366 123),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z2844⟩,⟨⟨(R u32 Z751 32),Z3943,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1493 32),Z2399,Z3178⟩⟩,⟨⟨⟨Z187,Z3498,Z187,Z187⟩,⟨Z998,Z4041,Z998,Z998⟩,Z1752,Z2662⟩,⟨⟨Z433,Z3718,Z433,Z433⟩,⟨Z1163,Z4147,Z1163,Z1163⟩,(R u70 Z1947 70),Z2777⟩,⟨⟨Z622,Z3877,Z622,Z622⟩,Z1389,(R u44 Z2233 44),(R Z2884 u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3965,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1530 u96 96),Z2434,(R u128 (R u123 Z3242 123) 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3546,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z4060,Z1045,Z1045⟩,Z1799,Z2684⟩,⟨⟨Z484,Z3776,Z484,Z484⟩,⟨(R u57 Z1223 57),Z4163,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1988 71),Z2797⟩,⟨⟨(R u70 Z664 70),Z3904,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,Z2311,(R u57 Z2927 57)⟩,⟨⟨Z876,Z3981,Z876,Z876⟩,Z1553,(R u57 Z2505 57),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z4007,Z916,Z916⟩,Z1640,Z2601⟩,⟨⟨(R u71 Z312 71),Z3596,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),Z4086,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1869,Z2724⟩,⟨⟨(R u44 Z537 44),Z3820,(R u44 Z537 44),(R u44 Z537 44)⟩,(R (R Z1318 u89 89) u122 122),(R u112 Z2054 112),Z2821⟩,⟨⟨(R u71 Z717 71),Z3930,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1479 u89 89) u125 125),(R u112 (R u106 Z2367 106) 112),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z88,Z3445,Z88,Z88⟩,⟨Z951,Z4026,Z951,Z951⟩,(R u106 Z1721 106),Z2650⟩,⟨⟨(R u1 Z377 1),Z3645,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),Z4127,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1912 6),Z2758⟩,⟨⟨Z593,Z3858,Z593,Z593⟩,Z1377,(R u44 Z2175 44),Z2853⟩,⟨⟨(R Z786 u96 96),Z3947,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1499,(R u112 Z2410 112),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3506,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1002,Z4045,Z1002,Z1002⟩,Z1768,Z2666⟩,⟨⟨(R u106 Z451 106),Z3725,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨Z1176,Z4151,Z1176,Z1176⟩,Z1952,Z2783⟩,⟨⟨(R Z631 u69 69),Z3882,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1393 32),Z2277,(R u128 Z2893 128)⟩,⟨⟨Z852,Z3969,Z852,Z852⟩,(R u32 Z1535 32),(R u128 (R u112 Z2471 112) 128),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3557,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1057,Z4065,Z1057,Z1057⟩,Z1812,Z2688⟩,⟨⟨Z495,Z3784,Z495,Z495⟩,⟨(R u57 Z1231 57),Z4167,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z1997 71),Z2804⟩,⟨⟨(R u70 Z676 70),Z3908,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,(R (R Z2325 u105 105) u125 125),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z884,Z3985,Z884,Z884⟩,Z1573,Z2548,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z4011,Z925,Z925⟩,(R u1 Z1650 1),(R Z2616 u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3614,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1103 70),Z4103,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1880,Z2736⟩,⟨⟨Z554,Z3826,Z554,Z554⟩,Z1322,(R u57 Z2080 57),Z2832⟩,⟨⟨(R u71 Z727 71),Z3934,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1484 32),(R u106 Z2372 106),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3469,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z4030,Z973,Z973⟩,(R u106 Z1727 106),Z2654⟩,⟨⟨(R u1 Z386 1),Z3663,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z4131,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1920 6),Z2764⟩,⟨⟨(R Z602 u5 5),Z3862,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1381 32),Z2183,Z2859⟩,⟨⟨(R u1 Z800 1),Z3951,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1513,(R u112 Z2414 112),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3515,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1027 u5 5),Z4049,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1775,Z2675⟩,⟨⟨(R u106 Z460 106),Z3743,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1190,Z4155,Z1190,Z1190⟩,(R u7 Z1967 7),Z2787⟩,⟨⟨(R u6 Z642 6),Z3886,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1404,Z2283,(R u128 Z2900 128)⟩,⟨⟨Z860,Z3973,Z860,Z860⟩,(R u32 Z1540 32),(R u112 (R Z2483 u108 108) 112),(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3564,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1067 6),Z4071,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1838,Z2693⟩,⟨⟨Z504,Z3791,Z504,Z504⟩,Z1269,(R u71 Z2003 71),Z2808⟩,⟨⟨Z686,Z3912,Z686,Z686⟩,Z1450,Z2337,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z894,Z3991,Z894,Z894⟩,(R Z1581 u96 96),(R Z2565 u58 58),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3413,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z4015,Z931,Z931⟩,(R u65 Z1673 65),(R u123 Z2625 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3619,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4108,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1886,(R Z2750 u125 125)⟩,⟨⟨(R Z576 u108 108),Z3830,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1345 u59 59),(R u106 Z2161 106),Z2836⟩,⟨⟨Z735,Z3938,Z735,Z735⟩,Z1488,Z2394,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3488,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,Z4034,Z983,Z983⟩,(R u106 Z1736 106),Z2658⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3690,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1153 71),Z4136,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1938 70),Z2768⟩,⟨⟨Z613,Z3873,Z613,Z613⟩,Z1385,(R u123 Z2213 123),Z2869⟩,⟨⟨(R u1 Z809 1),Z3959,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1525,Z2419,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3522,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1037,Z4056,Z1037,Z1037⟩,Z1789,Z2680⟩,⟨⟨Z474,Z3756,Z474,Z474⟩,⟨(R Z1210 u96 96),Z4159,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1974 7),Z2792⟩,⟨⟨(R u6 Z650 6),Z3900,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1411,Z2299,Z2908⟩,⟨⟨Z870,Z3977,Z870,Z870⟩,Z1547,(R u57 Z2497 57),(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3572,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),Z4075,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1848,Z2698⟩,⟨⟨Z522,Z3803,Z522,Z522⟩,(R Z1291 u58 58),Z2017,Z2812⟩,⟨⟨(R u7 Z695 7),Z3920,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1454,(R u112 (R u106 Z2356 106) 112),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z898,Z3997,Z898,Z898⟩,(R Z1585 u96 96),Z2583,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3373,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z4004,Z907,Z907⟩,(R (R u32 Z1610 32) u64 64),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z309 71),Z3589,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z4083,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1860,Z2713⟩,⟨⟨(R u44 Z531 44),Z3816,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1307,Z2043,Z2818⟩,⟨⟨(R u7 Z706 7),Z3927,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1476 u89 89) u125 125),(R u106 Z2361 106),(R u128 (R u123 Z3083 123) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3425,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z948,Z4022,Z948,Z948⟩,Z1699,Z2647⟩,⟨⟨(R u1 Z370 1),Z3641,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),Z4123,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1901 u69 69),Z2755⟩,⟨⟨Z583,Z3839,Z583,Z583⟩,(R Z1369 u89 89),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2845⟩,⟨⟨(R Z761 u48 48),Z3944,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1494 32),Z2401,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z188,Z3500,Z188,Z188⟩,⟨Z999,Z4042,Z999,Z999⟩,Z1754,Z2663⟩,⟨⟨(R Z443 u42 42),Z3719,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u32 Z1168 32),Z4148,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1949 70),Z2778⟩,⟨⟨Z625,Z3879,Z625,Z625⟩,Z1390,(R u44 Z2243 44),(R Z2885 u64 64)⟩,⟨⟨Z845,Z3966,Z845,Z845⟩,(R Z1531 u96 96),(R u128 (R u112 Z2464 112) 128),(R u128 (R u123 Z3243 123) 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3547,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z4061,Z1048,Z1048⟩,Z1800,Z2685⟩,⟨⟨Z487,Z3778,Z487,Z487⟩,⟨(R u57 Z1225 57),Z4164,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1991 71),Z2800⟩,⟨⟨(R u70 Z667 70),Z3905,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1423 u96 96),Z2317,(R u57 Z2928 57)⟩,⟨⟨Z878,Z3982,Z878,Z878⟩,Z1560,(R u57 Z2506 57),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,Z4008,Z919,Z919⟩,(R u1 Z1644 1),Z2607⟩,⟨⟨(R u71 Z313 71),Z3602,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),Z4087,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1874 u5 5),Z2725⟩,⟨⟨Z538,Z3823,Z538,Z538⟩,(R (R Z1319 u89 89) u122 122),Z2060,Z2823⟩,⟨⟨(R u71 Z720 71),Z3931,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1480 u89 89) u125 125),(R u112 (R u106 Z2368 106) 112),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3446,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z4027,Z952,Z952⟩,Z1722,Z2651⟩,⟨⟨(R u1 Z379 1),Z3651,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z4128,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1914 6),Z2760⟩,⟨⟨Z596,Z3859,Z596,Z596⟩,Z1378,(R u44 Z2177 44),Z2854⟩,⟨⟨Z792,Z3948,Z792,Z792⟩,Z1500,(R u112 Z2411 112),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3509,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1003,Z4046,Z1003,Z1003⟩,Z1769,Z2667⟩,⟨⟨(R u106 Z454 106),Z3733,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u32 Z1178 32),Z4152,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1958,Z2784⟩,⟨⟨Z633,Z3883,Z633,Z633⟩,(R u32 Z1394 32),Z2278,(R u128 Z2894 128)⟩,⟨⟨Z854,Z3970,Z854,Z854⟩,(R u32 Z1537 32),(R u128 (R u112 Z2475 112) 128),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3559,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1060 6),Z4067,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1822,Z2689⟩,⟨⟨Z496,Z3786,Z496,Z496⟩,(R u57 Z1232 57),(R u71 Z1999 71),Z2805⟩,⟨⟨(R u70 Z677 70),Z3909,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1430,(R (R Z2327 u105 105) u125 125),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z886,Z3986,Z886,Z886⟩,Z1575,Z2554,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z4012,Z926,Z926⟩,(R u1 Z1653 1),(R Z2618 u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3615,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,Z4104,Z1105,Z1105⟩,Z1881,Z2742⟩,⟨⟨Z564,Z3827,Z564,Z564⟩,Z1327,(R u57 Z2081 57),Z2833⟩,⟨⟨(R u71 Z729 71),Z3935,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1485 32),(R u106 Z2374 106),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3470,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,Z4031,Z975,Z975⟩,(R u106 Z1730 106),Z2655⟩,⟨⟨(R u65 Z396 65),Z3668,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1923 6),Z2765⟩,⟨⟨Z609,Z3864,Z609,Z609⟩,(R u32 Z1382 32),Z2185,Z2860⟩,⟨⟨(R u1 Z802 1),Z3952,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,(R u112 Z2415 112),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3517,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1032,Z4051,Z1032,Z1032⟩,Z1777,Z2676⟩,⟨⟨(R u106 Z463 106),Z3746,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨Z1193,Z4156,Z1193,Z1193⟩,(R u7 Z1968 7),Z2788⟩,⟨⟨(R u6 Z644 6),Z3895,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1405,Z2287,(R u128 Z2902 128)⟩,⟨⟨Z863,Z3974,Z863,Z863⟩,(R u32 Z1541 32),(R u57 Z2490 57),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3566,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1069 6),Z4072,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1841,Z2694⟩,⟨⟨Z506,Z3792,Z506,Z506⟩,Z1270,(R u71 Z2004 71),Z2809⟩,⟨⟨(R u7 Z688 7),Z3915,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1451,Z2339,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z895,Z3992,Z895,Z895⟩,(R Z1582 u96 96),(R Z2566 u58 58),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3415,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,Z4016,Z933,Z933⟩,(R u65 Z1679 65),(R u123 Z2629 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3620,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4109,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1890,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z577 u108 108),Z3832,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1346 u59 59),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z2838⟩,⟨⟨Z739,Z3940,Z739,Z739⟩,Z1490,Z2395,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z161,Z3489,Z161,Z161⟩,⟨Z990,Z4036,Z990,Z990⟩,Z1742,Z2659⟩,⟨⟨Z421,Z3696,Z421,Z421⟩,⟨(R u71 Z1155 71),Z4137,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1940 70),Z2770⟩,⟨⟨Z616,Z3874,Z616,Z616⟩,(R u32 Z1386 32),(R (R Z2218 u105 105) u108 108),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z811 1),Z3960,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1526,Z2421,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3524,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1039,Z4057,Z1039,Z1039⟩,Z1794,Z2681⟩,⟨⟨Z477,Z3757,Z477,Z477⟩,⟨(R Z1213 u96 96),Z4160,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1976 7),Z2793⟩,⟨⟨(R u6 Z651 6),Z3901,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1415,Z2301,(R u57 Z2923 57)⟩,⟨⟨Z872,Z3978,Z872,Z872⟩,Z1549,(R u57 Z2499 57),(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3574,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z4076,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1849 u108 108),Z2699⟩,⟨⟨Z524,Z3805,Z524,Z524⟩,(R Z1292 u58 58),Z2023,Z2813⟩,⟨⟨(R u7 Z700 7),Z3921,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1456,(R u112 Z2357 112),(R u123 Z3050 123)⟩,⟨⟨Z900,Z3998,Z900,Z900⟩,(R u32 Z1589 32),Z2586,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3375,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z911,Z4005,Z911,Z911⟩,(R (R u32 Z1612 32) u64 64),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z310 71),Z3591,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1093 70),Z4084,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1863,Z2721⟩,⟨⟨Z532,Z3817,Z532,Z532⟩,Z1312,(R u112 Z2048 112),Z2819⟩,⟨⟨Z709,Z3928,Z709,Z709⟩,(R (R Z1477 u89 89) u125 125),(R u106 Z2362 106),(R u128 (R u123 Z3085 123) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3441,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z949,Z4023,Z949,Z949⟩,Z1705,Z2648⟩,⟨⟨(R u1 Z373 1),Z3642,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z4125,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1905,Z2756⟩,⟨⟨Z587,Z3841,Z587,Z587⟩,Z1375,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2846⟩,⟨⟨(R u112 Z772 112),Z3945,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1496 32),(R Z2404 u48 48),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z189,Z3501,Z189,Z189⟩,⟨Z1000,Z4043,Z1000,Z1000⟩,Z1760,Z2664⟩,⟨⟨Z448,Z3721,Z448,Z448⟩,⟨(R u32 Z1172 32),Z4149,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1950 70),Z2780⟩,⟨⟨(R Z627 u69 69),Z3880,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,(R (R u44 (R Z2245 u42 42) 44) u48 48),(R u128 Z2890 128)⟩,⟨⟨Z847,Z3967,Z847,Z847⟩,(R Z1533 u96 96),(R u112 Z2465 112),(R u128 (R u123 Z3244 123) 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3550,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z4062,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u44 Z1804 44),Z2686⟩,⟨⟨Z490,Z3780,Z490,Z490⟩,⟨(R u57 Z1226 57),Z4165,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1993 71),Z2801⟩,⟨⟨(R u70 Z670 70),Z3906,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1424 u96 96),(R (R Z2323 u105 105) u125 125),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z880,Z3983,Z880,Z880⟩,Z1571,Z2541,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z4009,Z921,Z921⟩,(R u1 Z1647 1),Z2610⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3606,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),Z4088,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1875 u5 5),Z2726⟩,⟨⟨(R u44 Z540 44),Z3824,(R u44 Z540 44),(R u44 Z540 44)⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2076 57),Z2824⟩,⟨⟨(R u71 Z723 71),Z3932,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,(R u112 Z2369 112),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3465,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z956,Z4028,Z956,Z956⟩,(R u106 Z1724 106),Z2652⟩,⟨⟨(R u1 Z383 1),Z3654,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1142 71),Z4129,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1915 6),Z2761⟩,⟨⟨Z599,Z3860,Z599,Z599⟩,Z1379,(R u44 Z2179 44),Z2857⟩,⟨⟨(R u1 Z795 1),Z3949,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1506,(R u112 Z2412 112),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3510,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4047,Z1004,Z1004⟩,Z1773,Z2670⟩,⟨⟨(R u106 Z457 106),Z3735,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u32 Z1181 32),Z4153,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u7 Z1962 7),Z2785⟩,⟨⟨(R u6 Z635 6),Z3884,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1395,Z2280,(R u128 Z2896 128)⟩,⟨⟨Z856,Z3971,Z856,Z856⟩,(R u32 Z1538 32),(R u128 (R u112 Z2477 112) 128),(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3560,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),Z4068,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1829,Z2690⟩,⟨⟨Z501,Z3787,Z501,Z501⟩,(R u57 Z1235 57),(R u71 Z2000 71),Z2806⟩,⟨⟨(R u70 Z679 70),Z3910,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1440,(R (R Z2328 u105 105) u125 125),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z889,Z3987,Z889,Z889⟩,Z1576,(R Z2562 u58 58),Z3325⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3388,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z4013,Z928,Z928⟩,(R u1 Z1655 1),(R Z2619 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3616,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z4106,Z1110,Z1110⟩,Z1883,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z565,Z3828,Z565,Z565⟩,Z1336,(R u57 Z2083 57),Z2834⟩,⟨⟨(R u71 Z730 71),Z3936,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,Z2382,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z4032,Z976,Z976⟩,Z1731,Z2656⟩,⟨⟨(R u65 Z399 65),Z3670,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1150 71),Z4134,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1924 6),Z2766⟩,⟨⟨Z610,Z3866,Z610,Z610⟩,Z1383,Z2188,Z2862⟩,⟨⟨(R u1 Z804 1),Z3955,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,(R u112 Z2416 112),Z3211⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3519,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1034,Z4053,Z1034,Z1034⟩,Z1778,Z2677⟩,⟨⟨(R u106 Z466 106),Z3749,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨Z1196,Z4157,Z1196,Z1196⟩,(R u7 Z1971 7),Z2790⟩,⟨⟨(R u6 Z647 6),Z3896,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1409,Z2289,(R u128 Z2903 128)⟩,⟨⟨Z866,Z3975,Z866,Z866⟩,(R u32 Z1543 32),(R u57 Z2493 57),(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3568,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1071 6),Z4073,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1846 u108 108),Z2695⟩,⟨⟨Z510,Z3794,Z510,Z510⟩,Z1274,Z2011,Z2810⟩,⟨⟨(R u7 Z691 7),Z3916,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1452,(R (R Z2351 u42 42) u48 48),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z896,Z3995,Z896,Z896⟩,(R Z1583 u96 96),(R Z2567 u58 58),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3417,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z4017,Z935,Z935⟩,(R (R Z1687 u105 105) u113 113),(R u123 Z2637 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3632,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4110,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1892,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z578 u108 108),Z3833,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1347 u59 59),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z2839⟩,⟨⟨(R u32 Z742 32),Z3941,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1491,Z2396,Z3158⟩⟩,⟨⟨⟨Z162,Z3491,Z162,Z162⟩,⟨Z993,Z4038,Z993,Z993⟩,Z1746,Z2660⟩,⟨⟨Z424,Z3703,Z424,Z424⟩,⟨(R u71 Z1156 71),Z4138,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1941 70),Z2771⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,(R u32 Z1387 32),(R u44 Z2231 44),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z824 65),Z3961,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1528 u96 96),Z2422,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3525,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1041,Z4058,Z1041,Z1041⟩,Z1795,Z2682⟩,⟨⟨Z480,Z3763,Z480,Z480⟩,⟨(R Z1214 u96 96),Z4161,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u7 Z1977 7),Z2794⟩,⟨⟨(R u6 Z653 6),Z3902,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1416,Z2302,(R u57 Z2925 57)⟩,⟨⟨Z873,Z3979,Z873,Z873⟩,Z1550,(R u57 Z2502 57),(R u128 (R u112 Z3307 112) 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3575,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z4078,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1850 u108 108),Z2700⟩,⟨⟨Z526,Z3806,Z526,Z526⟩,(R Z1293 u58 58),(R Z2033 u48 48),Z2814⟩,⟨⟨(R u7 Z701 7),Z3922,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,(R u112 Z2358 112),Z3052⟩,⟨⟨Z902,Z4001,Z902,Z902⟩,(R u32 Z1598 32),(R (R Z2588 u113 113) u122 122),Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469668 ok2469668)
