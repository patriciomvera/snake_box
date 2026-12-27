import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2457789 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1728691) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 57349) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 119311441748167)) (node (node (lf 385041) (lf 3326223) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 15704342535) (lf 97318121824421) (lf 97318121824421)) (lf 97926090784102505085681668) (lf 121510733455517)) (node (node (lf 117110136283283) (lf 3309881) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 11275321384) (lf 11745452199) (lf 11745452199)) (lf 128107668971721) (lf 130307766132963)) (node (node (lf 120409073901723) (lf 3318163) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416508055) (lf 126459138850916) (lf 12416508055) (lf 12416508055)) (lf 16040714443) (lf 129207851638955))) (node (node (node (lf 1597587) (lf 8523833403) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 13422362629) (lf 55528894275619) (lf 55528894275619)) (lf 1564859) (lf 119311441764505)) (node (node (lf 1695903) (lf 3195163) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 13422362641) (lf 58827831861283) (lf 58827831861283)) (lf 8412670172895966150788) (lf 69825364418591)) (node (node (lf 10671562903) (lf 3457347) (lf 10671562903) (lf 10671562903)) (node (lf 1450157) (lf 119859250413626) (lf 1450157) (lf 1450157)) (lf 129206509478091) (lf 1612349146651181126)) (node (node (lf 10805813403) (lf 3408231) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 5839167571) (lf 15906726117))) (node (node (node (lf 581639) (lf 1720444884026638398) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 983045) (lf 125906229469349) (lf 125906229469349)) (lf 1515697) (lf 122610379350227)) (node (node (lf 5570207763) (lf 3195173) (lf 5570207763) (lf 5570207763)) (node (lf 1053944578930204834) (lf 983057) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118210990497987) (lf 1585320401323032608)) (node (node (lf 10330428900450345598996) (lf 3195211) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550824099) (lf 13422788680) (lf 12550824099) (lf 12550824099)) (lf 5436448837) (lf 9076870067985174806694)) (node (node (lf 2080595991) (lf 3285391) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 14430134419) (lf 13503516619794991923246))) (node (node (node (lf 630801) (lf 3547567) (lf 630801) (lf 630801)) (node (lf 11745435815) (lf 12482723847) (lf 11745435815) (lf 11745435815)) (lf 14161584323) (lf 68725987057755)) (node (node (lf 29138736029715) (lf 3178801) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 128653061865496) (lf 12684992677) (lf 12684992677)) (lf 44535120453641) (lf 15772475619)) (node (node (lf 7969822190145161576584) (lf 3391829) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464594523139899412) (lf 14362280022) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8707854109071898132676) (lf 59930565173323)) (node (node (lf 1318945) (lf 3539321) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 119311307415701) (lf 15906513073)))) (node (node (node (node (lf 548871) (lf 2023639) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 139269) (lf 11476967587) (lf 11476967587)) (lf 12685107381) (lf 135804250415303)) (node (node (lf 647175) (lf 3195157) (lf 647175) (lf 647175)) (node (lf 97318121808009) (lf 1015815) (lf 97318121808009) (lf 97318121808009)) (lf 117111478853827) (lf 53332690034775)) (node (node (lf 117110136348821) (lf 3522875) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 117659824472116) (lf 16040452263) (lf 16040452263)) (lf 8560262138234951729288) (lf 125909316706469)) (node (node (lf 1286173) (lf 3440993) (lf 1286173) (lf 1286173)) (node (lf 12013854871) (lf 15301853284) (lf 12013854871) (lf 12013854871)) (lf 8781650092566125297862) (lf 1062978719843958954))) (node (node (node (lf 73733) (lf 68727732019293) (lf 73733) (lf 73733)) (node (lf 55528894341157) (lf 14362001413) (lf 55528894341157) (lf 55528894341157)) (lf 1564831) (lf 119311374647448)) (node (node (lf 139273) (lf 3490077) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 14362001425) (lf 102816082665643) (lf 102816082665643)) (lf 47833655337027) (lf 122610177982670)) (node (node (lf 118208171532435) (lf 3260741) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187619) (lf 128655343566906) (lf 3557187619) (lf 3557187619)) (lf 120410416439491) (lf 13208364209366475784230)) (node (node (lf 10805813397) (lf 3539303) (lf 10805813397) (lf 10805813397)) (lf 1405154423310975000) (lf 6107619411) (lf 130307900350637))) (node (node (node (lf 1630343) (lf 3195139) (lf 1630343) (lf 1630343)) (node (lf 8412526037914533249156) (lf 1032197) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4765294659) (lf 121510733373595)) (node (node (lf 3422773267) (lf 3211559) (lf 3422773267) (lf 3422773267)) (node (lf 4094009387) (lf 1032209) (lf 4094009387) (lf 4094009387)) (lf 127008023060679) (lf 6778806339)) (node (node (lf 88520954929301) (lf 3342667) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638579237) (lf 14227865684) (lf 31339638579237) (lf 31339638579237)) (lf 7315497029) (lf 15638257865)) (node (node (lf 6375596055) (lf 3359091) (lf 6375596055) (lf 6375596055)) (lf 33539064487979) (lf 51132995625029) (lf 16040943791))) (node (node (node (lf 630813) (lf 3227913) (lf 630813) (lf 630813)) (node (lf 127005338427555) (lf 14227767303) (lf 127005338427555) (lf 127005338427555)) (lf 15235342531) (lf 68725718605901)) (node (node (lf 29139004497941) (lf 3195187) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 98967321215016) (lf 1433647) (lf 1433647)) (lf 12101424440460528091144) (lf 15772442787)) (node (node (lf 50031738724379) (lf 3539285) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916265447589) (lf 125358956118106) (lf 103916265447589) (lf 103916265447589)) (lf 7449747535) (lf 109412288176133265261609034)) (node (node (lf 10625473221738958618640) (lf 3391869) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 102816351084699) (lf 990910679573217428) (lf 1007715)))) (node (node (node (node (lf 9518817198302440767492) (lf 25233924152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 10200743941) (lf 12013854883) (lf 12013854883)) (lf 103916399665309) (lf 135804116066455)) (node (node (lf 9961593105864873607174) (lf 3211543) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 10200743953) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377182403) (lf 69825498701911)) (node (node (lf 7822230220957885309060) (lf 3162431) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1369121227842879504) (lf 126455917625396) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 58829040083011) (lf 1062977070778040516)) (node (node (lf 6241361947) (lf 3309923) (lf 6241361947) (lf 6241361947)) (node (lf 16577257623) (lf 15436071014) (lf 16577257623) (lf 16577257623)) (lf 53331750395977) (lf 59930565189709))) (node (node (node (lf 1122437) (lf 1711436586065690684) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 786437) (lf 95119098552483) (lf 95119098552483)) (lf 1564861) (lf 1794139)) (node (node (lf 1187977) (lf 3244321) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 786449) (lf 129205167038635) (lf 129205167038635)) (lf 56630687899719) (lf 53332690051153)) (node (node (lf 1253401) (lf 3227975) (lf 1253401) (lf 1253401)) (node (lf 11289668610479358230546) (lf 116561655005256) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 981897982156300482) (lf 128108608413863)) (node (node (lf 14832345237) (lf 3457387) (lf 14832345237) (lf 14832345237)) (lf 12416622745) (lf 6107586579) (lf 1957999))) (node (node (node (lf 79791760533807327459983364) (lf 3260675) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56627600613411) (lf 1105937) (lf 56627600613411) (lf 56627600613411)) (lf 5033746499) (lf 999920078253867210)) (node (node (lf 10403094675) (lf 3424553) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 102264782405656) (lf 7315267629) (lf 7315267629)) (lf 127008023109831) (lf 6913024035)) (node (node (lf 119307817394327) (lf 3293521) (lf 119307817394327) (lf 119307817394327)) (node (lf 29140480991253) (lf 14228062292) (lf 29140480991253) (lf 29140480991253)) (lf 14832738507) (lf 15638241449)) (node (node (lf 14966595743) (lf 3506547) (lf 14966595743) (lf 14966595743)) (lf 94905178124558541550665770) (lf 1531274456545771540) (lf 131407411994799))) (node (node (node (lf 1417361) (lf 3260685) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 14630469639) (lf 1384489) (lf 1384489)) (lf 55530236715075) (lf 53332555767837)) (node (node (lf 83417800140907063963435012) (lf 3424565) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 117659019165736) (lf 3154468903) (lf 3154468903)) (lf 114912455614661) (lf 59930162520101)) (node (node (lf 87421711769747) (lf 3473751) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163571364) (lf 14630748250) (lf 846777897163571364) (lf 846777897163571364)) (lf 6375989319) (lf 109412288167125515646877738)) (node (node (lf 10805813401) (lf 3506557) (lf 10805813401) (lf 10805813401)) (lf 846779546229620890) (lf 1761367) (lf 811059)))) (node (node (node (node (lf 1204359) (lf 8389615707) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 12080021509) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1564735) (lf 9076770979996205891734)) (node (node (lf 1302663) (lf 3408153) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 12080021521) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 69825364451415)) (node (node (lf 10256524826167014998022) (lf 3350935) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702697) (lf 12080627764) (lf 11879702697) (lf 11879702697)) (lf 12175328513094859710530) (lf 1062977070777794724)) (node (node (lf 4093878293) (lf 3457381) (lf 4093878293) (lf 4093878293)) (node (lf 1107986675349635222) (lf 1015928) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 14027448521) (lf 68726792429645))) (node (node (node (lf 1105927) (lf 69826438225983) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 15435874309) (lf 125905692565667) (lf 125905692565667)) (lf 1548473) (lf 104576584825608357357961242)) (node (node (lf 1204243) (lf 3391779) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 15435874321) (lf 129205167022243) (lf 129205167022243)) (lf 98530627489893313900199942) (lf 1585320401457348688)) (node (node (lf 31338296188951) (lf 3424585) (lf 31338296188951) (lf 31338296188951)) (node (lf 12148170899) (lf 125357748158536) (lf 12148170899) (lf 12148170899)) (lf 5436448843) (lf 9076870068535266394278)) (node (node (lf 2214846491) (lf 3309933) (lf 2214846491) (lf 2214846491)) (lf 12416622761) (lf 14295916739) (lf 69826438324303))) (node (node (node (lf 7379382255801213173892) (lf 3416479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10847144907794593103878) (lf 11274616839) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6644392003) (lf 999919527894007962)) (node (node (lf 14161207443) (lf 3195179) (lf 14161207443) (lf 14161207443)) (node (lf 11611234469) (lf 119856968712216) (lf 11611234469) (lf 11611234469)) (lf 8486466157489704943750) (lf 15504023779)) (node (node (lf 6789122479188201341064) (lf 3227987) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661720085) (lf 14362083414) (lf 33538661720085) (lf 33538661720085)) (lf 15906513101) (lf 1925227)) (node (node (lf 12819095703) (lf 3424633) (lf 12819095703) (lf 12819095703)) (lf 94905178124557991190806554) (lf 121510330785989) (lf 1958121))) (node (node (node (lf 1679517) (lf 3211535) (lf 1679517) (lf 1679517)) (node (lf 10920688686960707141640) (lf 15301640199) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 46734412161093) (lf 68725718556701)) (node (node (lf 99516071190675) (lf 3178809) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 126455112319016) (lf 7449468967) (lf 7449468967)) (lf 128107668906183) (lf 1603340847750594596)) (node (node (lf 120407060603027) (lf 3440987) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 15704342624) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448519) (lf 130307900334251)) (node (node (lf 2885984291) (lf 3408255) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 1540282755446358086) (lf 2023635))))) (node (node (node (node (node (lf 286725) (lf 135255098540210) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 1105925) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 122610110881991)) (node (node (lf 647185) (lf 3358995) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 15704580202) (lf 92919941079177) (lf 92919941079177)) (lf 97926681079912863791333380) (lf 121510666272924)) (node (node (lf 99516339658901) (lf 3359035) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 102266661453876) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769540) (lf 128108474425541)) (node (node (lf 120409073868947) (lf 3342687) (lf 120409073868947) (lf 120409073868947)) (node (lf 16577405095) (lf 128658162139236) (lf 16577405095) (lf 16577405095)) (lf 14966972615) (lf 1071986469458690250))) (node (node (node (lf 1597603) (lf 8255266907) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 13422862408) (lf 29140078370853) (lf 29140078370853)) (lf 12819325103) (lf 119311441666201)) (node (node (lf 1695919) (lf 3244315) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 13422960712) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412670172896167501956) (lf 105784551419033653416149022)) (node (node (lf 118208171548823) (lf 3178821) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450153) (lf 12483035194) (lf 1450153) (lf 1450153)) (lf 120410282221763) (lf 1612349146651181094)) (node (node (lf 10537361557) (lf 3424615) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 6107603027) (lf 15906726093))) (node (node (node (lf 1122439) (lf 14093884496544365527102) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 1089656) (lf 125906229502117) (lf 125906229502117)) (lf 1515681) (lf 122610379350219)) (node (node (lf 1812127763) (lf 3227941) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 1187960) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007083520195) (lf 1859683)) (node (node (lf 10330428896601853558792) (lf 3244363) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824083) (lf 13422805064) (lf 12550824083) (lf 12550824083)) (lf 6241787981) (lf 15638257893)) (node (node (lf 4228112411) (lf 3309935) (lf 4228112411) (lf 4228112411)) (lf 34638710399027) (lf 14698569923) (lf 13503584176538449985582))) (node (node (node (lf 237573) (lf 3383707) (lf 237573) (lf 237573)) (node (lf 127005338443943) (lf 12483354682) (lf 127005338443943) (lf 127005338443943)) (lf 15235326147) (lf 53332555816989)) (node (node (lf 46730922074131) (lf 3211569) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 10201530392) (lf 15906218149) (lf 15906218149)) (lf 44535120437257) (lf 15504007363)) (node (node (lf 7969822190145161560200) (lf 3424597) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608667668) (lf 14362312790) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1695823) (lf 59930565173291)) (node (node (lf 53328528793629) (lf 3187075) (lf 53328528793629) (lf 53328528793629)) (lf 103916399583387) (lf 121510330671253) (lf 1908945)))) (node (node (node (node (lf 286739) (lf 3080313) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 1187845) (lf 12013838499) (lf 12013838499)) (lf 12685107373) (lf 118211661586583)) (node (node (lf 385055) (lf 3227925) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 1106044) (lf 128105521160357) (lf 128105521160357)) (lf 125907571876035) (lf 53332690034767)) (node (node (lf 6641530511650192507012) (lf 3178813) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 119858847760436) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443769480) (lf 130307766132933)) (node (node (lf 2214830107) (lf 3490145) (lf 2214830107) (lf 2214830107)) (node (lf 12819161239) (lf 128658296356966) (lf 12819161239) (lf 12819161239)) (lf 1712209) (lf 1071985919098699946))) (node (node (node (lf 172037) (lf 68727732019261) (lf 172037) (lf 172037)) (node (lf 88253503491431971867082756) (lf 14362386518) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819325103) (lf 977398781112287384)) (node (node (lf 270353) (lf 3522845) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 14362484822) (lf 129204361732267) (lf 129204361732267)) (lf 56629748359235) (lf 122610177982622)) (node (node (lf 14429642899) (lf 3342661) (lf 14429642899) (lf 14429642899)) (node (lf 3557187603) (lf 12483231802) (lf 3557187603) (lf 3557187603)) (lf 129206509461699) (lf 128108608643271)) (node (node (lf 12684894365) (lf 3359083) (lf 12684894365) (lf 12684894365)) (lf 1405189058262794264) (lf 5839151171) (lf 15906676941))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 1089662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5033730115) (lf 122610245066907)) (node (node (lf 5570256915) (lf 3227943) (lf 5570256915) (lf 5570256915)) (node (lf 7315234859) (lf 1187966) (lf 7315234859) (lf 7315234859)) (lf 118211393151171) (lf 6778806307)) (node (node (lf 84122774184073) (lf 3178833) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638579221) (lf 125358553464916) (lf 31339638579221) (lf 31339638579221)) (lf 7315628109) (lf 15638257833)) (node (node (lf 6375858207) (lf 3391859) (lf 6375858207) (lf 6375858207)) (lf 33539064487963) (lf 51132995624981) (lf 16040911055))) (node (node (node (lf 630829) (lf 3178765) (lf 630829) (lf 630829)) (node (lf 15503515811) (lf 14228185172) (lf 15503515811) (lf 15503515811)) (lf 8338874188302428700867) (lf 68725718605853)) (node (node (lf 46731190542357) (lf 3277107) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 102265856147496) (lf 3288719399) (lf 3288719399)) (lf 1477220814650114056) (lf 8634112179769926238370)) (node (node (lf 50031738707987) (lf 3359063) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447573) (lf 126458467762266) (lf 103916265447573) (lf 103916265447573)) (lf 5302214727) (lf 109412288176133265261609002)) (node (node (lf 10625756950164884652048) (lf 3416479) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 855787295844221098) (lf 972894631594852500) (lf 1007699)))) (node (node (node (node (lf 1204357) (lf 25233924152) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 10201636888) (lf 15235080355) (lf 15235080355)) (lf 12685058221) (lf 9076798002144061571270)) (node (node (lf 1302673) (lf 3227927) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 10201735192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747322053) (lf 53332690001951)) (node (node (lf 1237015) (lf 3244351) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 128654940913716) (lf 11879702701) (lf 11879702701)) (lf 58829979623499) (lf 1062977070778040484)) (node (node (lf 2214830101) (lf 3375461) (lf 2214830101) (lf 2214830101)) (node (lf 855785096216887446) (lf 15704457322) (lf 855785096216887446) (lf 855785096216887446)) (lf 12396576851988690042896) (lf 59930565189677))) (node (node (node (lf 1220741) (lf 1711436586065559612) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 1089632) (lf 99517145063587) (lf 99517145063587)) (lf 1564857) (lf 52233044189211)) (node (node (lf 1319057) (lf 3277089) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 1187936) (lf 102816082649251) (lf 102816082649251)) (lf 56630151012419) (lf 53332690051105)) (node (node (lf 18143619768341) (lf 3260743) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482931) (lf 117661166649416) (lf 1482931) (lf 1482931)) (lf 1053955576194228418) (lf 127008828350631)) (node (node (lf 14832607389) (lf 3178861) (lf 14832607389) (lf 14832607389)) (lf 1515689) (lf 102157552558725185994768402) (lf 69826438324327))) (node (node (node (lf 79791760605864921497911300) (lf 3293443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 1187975) (lf 56628003282983) (lf 56628003282983)) (lf 5570617411) (lf 999920078253867162)) (node (node (lf 12013707411) (lf 3457321) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 109961363914776) (lf 4094009381) (lf 4094009381)) (lf 7896134315035445444742) (lf 7181459523)) (node (node (lf 119307817394325) (lf 3342673) (lf 119307817394325) (lf 119307817394325)) (node (lf 33538930286629) (lf 14228095060) (lf 33538930286629) (lf 33538930286629)) (lf 15906480331) (lf 128108474212521)) (node (node (lf 10671579287) (lf 3252619) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665754) (lf 1531270608053633044) (lf 1076488969238724782))) (node (node (node (lf 1679505) (lf 3293453) (lf 1679505) (lf 1679505)) (node (lf 31338833158153) (lf 14630838362) (lf 31338833158153) (lf 31338833158153)) (lf 46734412128323) (lf 68725987057741)) (node (node (lf 83418980732527781374738436) (lf 3473717) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 119858042454056) (lf 4228243499) (lf 4228243499)) (lf 128106595147973) (lf 55531981545509)) (node (node (lf 102815008792731) (lf 3490135) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163571348) (lf 14630764634) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449731143) (lf 109412288176132714901618730)) (node (node (lf 725166411895472272) (lf 3539325) (lf 725166411895472272) (lf 725166411895472272)) (lf 855786745484361882) (lf 52232641470535) (lf 679987)))) (node (node (node (node (lf 1335431) (lf 8389615675) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 12080685108) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 9076798002144061472918)) (node (node (lf 1433735) (lf 3424537) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 12080783412) (lf 58827831877675) (lf 58827831877675)) (lf 7822338331541218279556) (lf 69825364451407)) (node (node (lf 10256777031044682629126) (lf 3547567) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1450159) (lf 109963645616186) (lf 1450159) (lf 1450159)) (lf 12175328519692063703115) (lf 1892455)) (node (node (lf 6241361941) (lf 3506533) (lf 6241361941) (lf 6241361941)) (node (lf 1107989974287171734) (lf 1032312) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 14027432137) (lf 68726792429613))) (node (node (node (lf 73735) (lf 1720444884832075870) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 15436128358) (lf 125906229436579) (lf 125906229436579)) (lf 12685025441) (lf 104576584825608357357895706)) (node (node (lf 1543675923) (lf 3457315) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 15436226662) (lf 837765199746654370) (lf 837765199746654370)) (lf 98531217785703672605851654) (lf 1585320401457348640)) (node (node (lf 18143619751945) (lf 3457353) (lf 18143619751945) (lf 18143619751945)) (node (lf 1532083) (lf 126457259802696) (lf 1532083) (lf 1532083)) (lf 5167996997) (lf 8781695141208057757862)) (node (node (lf 2214846487) (lf 3342701) (lf 2214846487) (lf 2214846487)) (lf 12416622745) (lf 14295916691) (lf 69826438324271))) (node (node (node (lf 7379454313395251101828) (lf 3449251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218610196643) (lf 11275395112) (lf 96218610196643) (lf 96218610196643)) (lf 97322144410151951708749891) (lf 1810525)) (node (node (lf 12013756563) (lf 3244331) (lf 12013756563) (lf 12013756563)) (node (lf 12684992683) (lf 10201333784) (lf 12684992683) (lf 12684992683)) (lf 1646665) (lf 15772459235)) (node (node (lf 7969714099905612644488) (lf 3277139) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608782372) (lf 125358687682646) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738501) (lf 61030211084387)) (node (node (lf 14966579351) (lf 3449251) (lf 14966579351) (lf 14966579351)) (lf 105016045559987) (lf 117112149942421) (lf 16040927409))) (node (node (node (lf 1679533) (lf 3244303) (lf 1679533) (lf 1679533)) (node (lf 10920724715757726105608) (lf 15301927012) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55530505183301) (lf 105180088500219139439820828)) (node (node (lf 117108257235091) (lf 3211577) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 128654135607336) (lf 7449600047) (lf 7449600047)) (lf 119310502125705) (lf 1603336999258325028)) (node (node (lf 120409073885339) (lf 3490139) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416606375) (lf 983136) (lf 12416606375) (lf 12416606375)) (lf 14966989007) (lf 130307900137643)) (node (node (lf 3422855203) (lf 3441023) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 1540282755446358038) (lf 2023603))))) (node (node (node (node (node (lf 155655) (lf 16577781975) (lf 155655) (lf 155655)) (node (lf 87650737709102135901454371) (lf 1089543) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11658617006051033448476) (lf 135804653084887)) (node (node (lf 253959) (lf 3391763) (lf 253959) (lf 253959)) (node (lf 128104447402149) (lf 983047) (lf 128104447402149) (lf 128104447402149)) (lf 97926681115943859833552900) (lf 121510263619740)) (node (node (lf 117108525703317) (lf 3391803) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 109963242962996) (lf 16040452267) (lf 16040452267)) (lf 7969930299079227113608) (lf 128108474425509)) (node (node (lf 837756402579759250) (lf 3375457) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16577405079) (lf 15301804132) (lf 16577405079) (lf 16577405079)) (lf 16040714439) (lf 1071986469458690218))) (node (node (node (lf 873787397950718084) (lf 8255266875) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 14227767301) (lf 55528357437477) (lf 55528357437477)) (lf 12819325087) (lf 119311307448473)) (node (node (lf 927837191354318982) (lf 3277083) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736874783114616866) (lf 14227767313) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1630279) (lf 122610245099727)) (node (node (lf 14429659287) (lf 3195205) (lf 14429659287) (lf 14429659287)) (node (lf 1466419) (lf 125356808634426) (lf 1466419) (lf 1466419)) (lf 129206375243971) (lf 1612345298024710182)) (node (node (lf 12684861595) (lf 3457383) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 5704933443) (lf 15906726061))) (node (node (node (lf 1237127) (lf 3162371) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 1015813) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 855787295642878112) (lf 122610379350171)) (node (node (lf 3422740499) (lf 3309861) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 1015825) (lf 1417261) (lf 1417261)) (lf 118211393167559) (lf 6913040483)) (node (node (lf 10330428900450345598984) (lf 3260747) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482805) (lf 117661971955796) (lf 1482805) (lf 1482805)) (lf 7315529805) (lf 128108608659657)) (node (node (lf 6375596059) (lf 3342703) (lf 6375596059) (lf 6375596059)) (lf 34638710399019) (lf 14698569875) (lf 16040943847))) (node (node (node (lf 368645) (lf 3178761) (lf 368645) (lf 368645)) (node (lf 15503532199) (lf 13422362631) (lf 15503532199) (lf 15503532199)) (lf 13624729795) (lf 68725718605909)) (node (node (lf 46731190509587) (lf 3244337) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906349229) (lf 10201563160) (lf 15906349229) (lf 15906349229)) (lf 1477224663142154308) (lf 15504007331)) (node (node (lf 1269787) (lf 3473749) (lf 1269787) (lf 1269787)) (node (lf 103915996995749) (lf 14362329174) (lf 103915996995749) (lf 103915996995749)) (lf 5436465223) (lf 61030076801099)) (node (node (lf 53328528793625) (lf 3219847) (lf 53328528793625) (lf 53328528793625)) (lf 105015911276715) (lf 990910679573217476) (lf 1908913)))) (node (node (node (node (lf 548883) (lf 25233924152) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 1089553) (lf 15235063971) (lf 15235063971)) (lf 12685107357) (lf 122609976533143)) (node (node (lf 647199) (lf 3277077) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 1032199) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747289283) (lf 69825498701915)) (node (node (lf 7822122132367603810436) (lf 3277117) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8781505959783715651750) (lf 12080382004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443753096) (lf 128108474179749)) (node (node (lf 1946378261) (lf 3514795) (lf 1946378261) (lf 1946378261)) (node (lf 16577454247) (lf 15436021862) (lf 16577454247) (lf 16577454247)) (lf 53331750412365) (lf 1941613))) (node (node (node (lf 303109) (lf 68726792364093) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 14630469637) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819325087) (lf 119311374549144)) (node (node (lf 401425) (lf 3178785) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 14630469649) (lf 102815948431523) (lf 102815948431523)) (lf 47834058006599) (lf 122610177917086)) (node (node (lf 14429708439) (lf 3162439) (lf 14429708439) (lf 14429708439)) (node (lf 3959840803) (lf 12483264570) (lf 3959840803) (lf 3959840803)) (lf 129207314800843) (lf 128108608643239)) (node (node (lf 14832378013) (lf 3391851) (lf 14832378013) (lf 14832378013)) (lf 1515701) (lf 5839151123) (lf 15906676909))) (node (node (node (lf 40134926082057) (lf 3227907) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113757855876) (lf 139271) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5570601027) (lf 122610245001371)) (node (node (lf 82814444134824463330082835) (lf 3309863) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703013) (lf 92369177608216) (lf 3288703013) (lf 3288703013)) (lf 127007486173379) (lf 7181492323)) (node (node (lf 101715094462613) (lf 3211601) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538661834789) (lf 126458065109076) (lf 33538661834789) (lf 33538661834789)) (lf 14027432139) (lf 128108608430249)) (node (node (lf 10805829787) (lf 3424627) (lf 10805829787) (lf 10805829787)) (lf 34638576115755) (lf 46734814781461) (lf 16040911023))) (node (node (node (lf 9887797121271134814212) (lf 3195149) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15503581351) (lf 14362001415) (lf 15503581351) (lf 15503581351)) (lf 1613893) (lf 53332555767885)) (node (node (lf 46732801155093) (lf 3375413) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 109962437656616) (lf 4228259887) (lf 4228259887)) (lf 1477224663142154248) (lf 1876069)) (node (node (lf 10404224882845128286226) (lf 3408215) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996881045) (lf 128657491050586) (lf 103915996881045) (lf 103915996881045)) (lf 6375989323) (lf 109411845445267746617638954)) (node (node (lf 10805829789) (lf 3441021) (lf 10805829789) (lf 10805829789)) (lf 855787295844221082) (lf 990909030104334484) (lf 1007667)))) (node (node (node (node (lf 1335429) (lf 8523849851) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 11274616837) (lf 12013887651) (lf 12013887651)) (lf 12685058205) (lf 8191327264458147414166)) (node (node (lf 1433745) (lf 3277079) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 11274616849) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840344261) (lf 69825498701903)) (node (node (lf 47830433718291) (lf 3277119) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702701) (lf 12080578612) (lf 11879702701) (lf 11879702701)) (lf 58829979607107) (lf 1044961022799544484)) (node (node (lf 4093911069) (lf 3391845) (lf 4093911069) (lf 4093911069)) (node (lf 1107989974287270054) (lf 15704490090) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 12396644407632502292496) (lf 68726792478797))) (node (node (node (lf 1351813) (lf 14020088513050138345532) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 15301640197) (lf 125905424130211) (lf 125905424130211)) (lf 1564849) (lf 51133398278171)) (node (node (lf 1450129) (lf 3293473) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 15301640209) (lf 129204361715875) (lf 129204361715875)) (lf 56630687883331) (lf 53332689952801)) (node (node (lf 13745439023113) (lf 3342663) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550840499) (lf 119860189937736) (lf 12550840499) (lf 12550840499)) (lf 1053962173398221003) (lf 131407143297191)) (node (node (lf 8117414157133615939732) (lf 3195245) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1515673) (lf 14430150867) (lf 61030076833871))) (node (node (node (lf 110512261243017) (lf 3326211) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003266595) (lf 10200743943) (lf 56628003266595) (lf 56628003266595)) (lf 6644359235) (lf 999920078253801626)) (node (node (lf 14161191059) (lf 3522857) (lf 14161191059) (lf 14161191059)) (node (lf 7315234853) (lf 116558433779736) (lf 7315234853) (lf 7315234853)) (lf 8486430125394151096454) (lf 7181459491)) (node (node (lf 119307280490633) (lf 3162451) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538930286613) (lf 14228111444) (lf 33538930286613) (lf 33538930286613)) (lf 14027432133) (lf 15638012073)) (node (node (lf 12819095707) (lf 3375481) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550600218) (lf 12544200348022960848916) (lf 16040960233))) (node (node (node (lf 1286277) (lf 3326221) (lf 1286277) (lf 1286277)) (node (lf 89462576903014139050622984) (lf 786439) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55530505150531) (lf 68725987057693)) (node (node (lf 83418980840616371454885892) (lf 3506485) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468971) (lf 11275075624) (lf 7449468971) (lf 7449468971)) (lf 119311039013063) (lf 59930162274341)) (node (node (lf 120407194837147) (lf 3359067) (lf 120407194837147) (lf 120407194837147)) (node (lf 828761849185206420) (lf 15301640288) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449862223) (lf 131407546245323)) (node (node (lf 1335331) (lf 3359103) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 47834326425623) (lf 1666398938913718322)))) (node (node (node (node (lf 1597575) (lf 8523833451) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 12482723845) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 9076798001593970114710)) (node (node (lf 1695879) (lf 3490073) (lf 1695879) (lf 1695879)) (node (lf 58827026554915) (lf 12482723857) (lf 58827026554915) (lf 58827026554915)) (lf 8412634141899923931268) (lf 69825364451359)) (node (node (lf 10268893331) (lf 3359043) (lf 10268893331) (lf 10268893331)) (node (lf 11879686313) (lf 116560715481146) (lf 11879686313) (lf 11879686313)) (lf 113813212455107) (lf 61029808365639)) (node (node (lf 6241624093) (lf 3539301) (lf 6241624093) (lf 6241624093)) (node (lf 1107989973884518550) (lf 1032316) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 941365585509941392) (lf 13429720636300764741676))) (node (node (node (lf 188423) (lf 1720444884832075838) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 15704342533) (lf 99517413531813) (lf 99517413531813)) (lf 1548465) (lf 104576584816600607743361050)) (node (node (lf 1812111379) (lf 3522851) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 15704342545) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98531217821735768159698950) (lf 12986944728738600452128)) (node (node (lf 31338296188949) (lf 3490121) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466531) (lf 128656283091016) (lf 1466531) (lf 1466531)) (lf 6241755211) (lf 9076843046387410583718)) (node (node (lf 4228128799) (lf 3162479) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 14698602707) (lf 69826438291535))) (node (node (node (lf 237585) (lf 3482023) (lf 237585) (lf 237585)) (node (lf 11342766243) (lf 12080021511) (lf 11342766243) (lf 11342766243)) (lf 13356277955) (lf 53332555817045)) (node (node (lf 7748434236364146507923) (lf 3260715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218155) (lf 125354526933016) (lf 15906218155) (lf 15906218155)) (lf 44535120453701) (lf 15369789635)) (node (node (lf 7969822190145161576596) (lf 3342675) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608782356) (lf 126458199326806) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480325) (lf 61030211084363)) (node (node (lf 14966841503) (lf 3473785) (lf 14966841503) (lf 14966841503)) (lf 105016045559979) (lf 121510599237829) (lf 1941737))) (node (node (node (lf 918828892453732484) (lf 3260687) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920724719606218145800) (lf 15435874311) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 55531042054213) (lf 105181121517887267174711324)) (node (node (lf 99516339626131) (lf 3227961) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 11275272232) (lf 11879702695) (lf 11879702695)) (lf 128107132035269) (lf 13134568224772871192612)) (node (node (lf 102815008776339) (lf 3277149) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416606359) (lf 1015904) (lf 12416606359) (lf 12416606359)) (lf 13893198023) (lf 131407411962059)) (node (node (lf 6644080675) (lf 3473791) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 1540278906820018198) (lf 1859795))))) (node (node (node (node (node (lf 286727) (lf 2023655) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 1106053) (lf 11208532131) (lf 11208532131)) (lf 11658900734477227884572) (lf 122610110881943)) (node (node (lf 385031) (lf 3178773) (lf 385031) (lf 385031)) (node (lf 128105521160359) (lf 1106040) (lf 128105521160359) (lf 128105521160359)) (lf 112713432342723) (lf 1826911)) (node (node (lf 117110136316053) (lf 3440955) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (lf 8560226109437932765320) (lf 130307497681093)) (node (node (lf 981871590655615122) (lf 3408225) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819259559) (lf 15301836900) (lf 12819259559) (lf 12819259559)) (lf 16040845519) (lf 1071986469458493610))) (node (node (node (lf 1089541) (lf 8255135803) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 14228168788) (lf 55528894308389) (lf 55528894308389)) (lf 1564847) (lf 119311374647496)) (node (node (lf 1187857) (lf 3440925) (lf 1187857) (lf 1187857)) (node (lf 10994736881380318609451) (lf 14228267092) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 43435608825923) (lf 122610245099679)) (node (node (lf 10671546515) (lf 3227973) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 126456320278586) (lf 3959857203) (lf 3959857203)) (lf 129207314784459) (lf 1612349146650951718)) (node (node (lf 14832345243) (lf 3506535) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 5704933395) (lf 130307900350669))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 1089660) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1597507) (lf 121510733439131)) (node (node (lf 5570224147) (lf 3162407) (lf 5570224147) (lf 5570224147)) (node (lf 3020251173) (lf 1187964) (lf 3020251173) (lf 3020251173)) (lf 127007486189767) (lf 7181475939)) (node (node (lf 10330428900450345582600) (lf 3293515) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538930286643) (lf 119860995244116) (lf 33538930286643) (lf 33538930286643)) (lf 6241755205) (lf 128108608659625)) (node (node (lf 4228112407) (lf 3482023) (lf 4228112407) (lf 4228112407)) (lf 34638710399003) (lf 1744981) (lf 16040943823))) (node (node (node (lf 368669) (lf 3211529) (lf 368669) (lf 368669)) (node (lf 11745419427) (lf 13422878792) (lf 11745419427) (lf 11745419427)) (lf 14161600707) (lf 51133398294557)) (node (node (lf 46732801122323) (lf 3309873) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 10201579544) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12101424440460528091144) (lf 15772442819)) (node (node (lf 50029859676187) (lf 3490133) (lf 50029859676187) (lf 50029859676187)) (node (lf 99517816152213) (lf 14630518874) (lf 99517816152213) (lf 99517816152213)) (lf 6376005711) (lf 61030076801067)) (node (node (lf 53328528777241) (lf 3375485) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 8117540287063797563540) (lf 1071986469257216176)))) (node (node (node (node (lf 548899) (lf 25233924152) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1187973) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 135804653068439)) (node (node (lf 647215) (lf 3162391) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 1106046) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840311491) (lf 53332690001999)) (node (node (lf 7822230220957683957892) (lf 3309885) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 130307497435301)) (node (node (lf 4093878299) (lf 3228003) (lf 4093878299) (lf 4093878299)) (node (lf 16577454231) (lf 15436054630) (lf 16577454231) (lf 16577454231)) (lf 53331750412361) (lf 68726792478821))) (node (node (node (lf 565253) (lf 1711436586065690716) (lf 565253) (lf 565253)) (node (lf 88255274414894044026257412) (lf 14630821978) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12819341473) (lf 119311240331416)) (node (node (lf 663569) (lf 3211553) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 14630920282) (lf 129204227498147) (lf 129204227498147)) (lf 56630151028807) (lf 122609909481630)) (node (node (lf 7895918115861830975622) (lf 3211591) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959840787) (lf 12483280954) (lf 3959840787) (lf 3959840787)) (lf 129207314768067) (lf 131407277777063)) (node (node (lf 12684861589) (lf 3441003) (lf 12684861589) (lf 12684861589)) (lf 12416622761) (lf 6107586627) (lf 1067481769849749676))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 1187847) (lf 1368103) (lf 1368103)) (lf 6644342851) (lf 120410684874907)) (node (node (lf 10134659219) (lf 3408169) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 98966247473176) (lf 4094042157) (lf 4094042157)) (lf 127008023044291) (lf 6913024067)) (node (node (lf 119307280507029) (lf 3244369) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661834773) (lf 128657088397396) (lf 33538661834773) (lf 33538661834773)) (lf 13758980293) (lf 15638241481)) (node (node (lf 10805829783) (lf 3473779) (lf 10805829783) (lf 10805829783)) (lf 34638576115739) (lf 1531274456545771588) (lf 131407411994831))) (node (node (node (lf 1286289) (lf 3244301) (lf 1286289) (lf 1286289)) (node (lf 8486285992611741450374) (lf 14362402902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734143692867) (lf 68725987057749)) (node (node (lf 46732801187861) (lf 3391797) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 116559507521576) (lf 7449485359) (lf 7449485359)) (lf 1477224663142137864) (lf 59930162520133)) (node (node (lf 10404368998033204142098) (lf 3424599) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 6936804533563976614036) (lf 14630715482) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7449731147) (lf 109412288176133265261412394)) (node (node (lf 10805829785) (lf 3473789) (lf 10805829785) (lf 10805829785)) (lf 855787295844155546) (lf 990910679573102740) (lf 811091)))) (node (node (node (node (lf 1597573) (lf 8389615723) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 11275378728) (lf 15235113123) (lf 15235113123)) (lf 851282596235411612) (lf 9076798002144061571222)) (node (node (lf 1695889) (lf 3293463) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 11275477032) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377215173) (lf 69825498701855)) (node (node (lf 47830836387863) (lf 3309887) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702697) (lf 12080611380) (lf 11879702697) (lf 11879702697)) (lf 12175256455500821782594) (lf 1062975421309026468)) (node (node (lf 6241394717) (lf 3424613) (lf 6241394717) (lf 6241394717)) (node (lf 1107989974287270038) (lf 15704506474) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 114912858317001) (lf 68726792478765))) (node (node (node (lf 1613957) (lf 1711436585126035516) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 15301910628) (lf 99517413499043) (lf 99517413499043)) (lf 1564833) (lf 104576584825608357357961290)) (node (node (lf 1712273) (lf 3359011) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 15302008932) (lf 129205167055019) (lf 129205167055019)) (lf 56630687948871) (lf 53332555735073)) (node (node (lf 18143619768329) (lf 3375433) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 13422559304) (lf 12148170915) (lf 12148170915)) (lf 1679437) (lf 9076870068535266394310)) (node (node (lf 1302559) (lf 3244397) (lf 1302559) (lf 1302559)) (lf 12416524441) (lf 14698586323) (lf 61030076833839))) (node (node (node (lf 6198790635083801870468) (lf 3350935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10846892702916925472774) (lf 10201653272) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5570650179) (lf 990912328639266970)) (node (node (lf 10403111059) (lf 3162411) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 117657945423896) (lf 7315365933) (lf 7315365933)) (lf 8486466157489772093574) (lf 106993846205060452603936802)) (node (node (lf 119309428007061) (lf 3195219) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339638464533) (lf 119861129461846) (lf 31339638464533) (lf 31339638464533)) (lf 14832771277) (lf 1049465172316979368)) (node (node (lf 14966579355) (lf 3408249) (lf 14966579355) (lf 14966579355)) (lf 94905178115550791936065562) (lf 1531274456545656852) (lf 1958125))) (node (node (node (lf 1417373) (lf 3162383) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218145828) (lf 1106016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042021443) (lf 68725718556749)) (node (node (lf 86321931657363) (lf 3522869) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 125355600674856) (lf 4228243495) (lf 4228243495)) (lf 114912455614601) (lf 1603340847750594628)) (node (node (lf 102814874558611) (lf 3391835) (lf 102814874558611) (lf 102814874558611)) (node (lf 846776247694688404) (lf 15435874400) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027448523) (lf 130307900334283)) (node (node (lf 2617548835) (lf 3383707) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 52232641372183) (lf 2023651)))) (node (node (node (node (lf 1335443) (lf 8523833435) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 12483338298) (lf 55528088969251) (lf 55528088969251)) (lf 1432179320012783646) (lf 119311441764553)) (node (node (lf 1433759) (lf 3162395) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 12483436602) (lf 58827831894059) (lf 58827831894059)) (lf 8412670170696942895236) (lf 69825364418639)) (node (node (lf 118207768879251) (lf 3391811) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879686313) (lf 117660227125306) (lf 11879686313) (lf 11879686313)) (lf 120410416455883) (lf 61029808136231)) (node (node (lf 85837127663781805736280084) (lf 3359079) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1515577) (lf 1728595) (lf 13429788191944845393964))) (node (node (node (lf 319495) (lf 1720444884831944766) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 15704563818) (lf 125905692598437) (lf 125905692598437)) (lf 1548449) (lf 104576584825607806998102042)) (node (node (lf 3422724115) (lf 3178789) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064430763) (lf 15704662122) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 113812943986883) (lf 1585320401457250336)) (node (node (lf 31338296188937) (lf 3162443) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466515) (lf 13422755912) (lf 1466515) (lf 1466515)) (lf 7315497035) (lf 9076870068535266164902)) (node (node (lf 6375612447) (lf 3211631) (lf 6375612447) (lf 6375612447)) (lf 12416524441) (lf 14430134467) (lf 69826438291503))) (node (node (node (lf 368657) (lf 3514795) (lf 368657) (lf 368657)) (node (lf 127004935774371) (lf 12080701492) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 53332555817037)) (node (node (lf 1220629) (lf 3309867) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 126454038577176) (lf 11879686309) (lf 11879686309)) (lf 40136939708425) (lf 15369789603)) (node (node (lf 7969822186296669536392) (lf 3375445) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363446580124630417428) (lf 128657222615126) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906611405) (lf 61030211084331)) (node (node (lf 8191210140627843104918) (lf 3506553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 121510599237781) (lf 1941681))) (node (node (node (lf 253969) (lf 3293455) (lf 253969) (lf 253969)) (node (lf 10920724719606218129416) (lf 15436144742) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55531042086981) (lf 121510733455565)) (node (node (lf 117108525670547) (lf 3277113) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 11275305000) (lf 12819243183) (lf 12819243183)) (lf 128107668906181) (lf 1603340847750348836)) (node (node (lf 120407194820755) (lf 3342685) (lf 120407194820755) (lf 120407194820755)) (node (lf 16577454265) (lf 1032288) (lf 16577454265) (lf 16577454265)) (lf 14966972619) (lf 131407411765419)) (node (node (lf 2886000675) (lf 3506559) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 1540282755446259734) (lf 1859763))))))
set_option maxRecDepth 524288 in
private def p2457789 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x203c4ea89d713be218c42c885f133e27d4477889d06be30fc0a387f1122a07ac456884710ee244463c841f05ee0bec39485f7107524565048a010d22338441d8d030f7e234e048841f10fa270448a485d800232144038a391482044c40789d513ba218c42e89f511a631746578a3499e7093c3934caf900e28e45248a310d22338441d84190f6633cc51e8a150f421fdc645c2410ea21c4a642c0011482045c0898a49005a00ac014880f13ae277c42c885f11de22740a38c8b190a2862645c80f13ba217446989d510c627d40318a09005a00a45008333191a0eb420c8399107e20f4670824f0d3e07ac456884710ee322c0488a3905de09946574d1789621c82644c6db1005000665b8113148228a400083a518fe2024016802b11de321661f835f143a0c94656842107660e7450a824f191100065208113143228a44048c8d06660eb41cc8001074e28541328c851471265640589d513ae218c42c89f5132a20f467b87b3146a28f412087511a2b1b6c3d08712990b10c440586b593ae21644ca8cf7190900065208113143228a44048c8d149210640318a09005600a40008a01101e27544eb89dd13be218c42c885d10be27d44b0893b113a20fc0a381c90d6a046c0f5888f13c622b2666c5671999322e1998c7908320e741cb824f075e322a64ec02f0056327266ec33508120dc264cc3b919311ad6017802b00521a1c35a86b30d1a175c5168a250b7a185c30e861f094a3372440c98310af024442b88809a270fec1e94d118b521a2431c4d0f8ffe1e12686c1830cb1342e4b089eb130d342666989389a0f1fcc2e94d0588ba1352681c7bd107534060c183f291ab1eac03e486190c2235267fc7a10fcd23464ed88d099fb31944c94cfb99d620ca67cc39f1016275c42c8961132a27a450580271956289467b8a3504820dc4209841500fa126452287170f1a20c267bc02f005a314a679c02d00520ccc1d68cf3072533d624b871099e7093c13d4cf1913a33be42f89df102133b621083ec99d72eb44784c37986e269a674cbad12c5339e362872099cb1b143924cad884232b2671c2650e713386348883e99bf33244674cdd89ce288266dc4c90e6d33664fa886313aa202a66bcc6513092266016802b0052051c1b18ccb1131335618380a499a7216c4c4496792ce20cc42f89f097b72f6c4fa4cd18cc21aea667c6950d7e33362b4883a999727ac4774cc993d62652663c147198b277c661c98d1139330622e85e4997f1ecc3944cbd90b6276244fc9e3113d32ee41f8575107932e6048816f10f222864f288a0996f291440a8a48996b20ec17d841e9967203c633883e996317e42b9883a995f09d450a4cad86760e5a655c02f0056329a654c49900f9329e2d085d2994b21744694ca38d4a14b432c4ca186760fb264fc48d0bc9327633785d69937133c30e4c998646111264bc833192b275c649c9eb13d130a6017802b185132462da8618991f1a3441f4c8d86660eb41cb4c8b942a32260168029184b309413d4c4f989e234a643c6a70c3931e65048a01101e275443189f5107e20f42ba8c78990b28d4641c24106e132061278c8108321fec1d98392990310641d9839a98ff216463ec9d7101d31ee297865898f31efc04848f790c223da63bc9d713d623bc1af4c7586660ebc1cc4c7390be259a638c6fb18df174c4ccc999138e2592636c967131a23d2635c9eb12c131a65f288f298cf2754632c9f713e931763628c5c98c70c8c1474c618e42317e60a89d498bb00bc01686fb18b72fe44084c598cc220ca62bc32305293156257872098a71b1437d4c519276313e4e389dc989b10a41ce4c4b907a312661089f4988f280c0138c45867e0cf40124c4393a6232a620c3d11207218c4814c3f864e30f6016802b06bd30ee2648c26984b30944694c39892e143261bc4eb127b217c49e4c35896e17e42ba8720986725bc4ed89fa9863132439e4c2f90f624c64e98930985b1b343fa4c2b894a1c82614c5a30ba5309e2da861f0c31309642e8c2393ba2042610c863183f27544084c1d90222fde5fb88ee9837024443b884711c20c4246ec9c111b9306619383fb06b5305e4768c1593ee267a609c47d0df5304636286f8981f104c03e4c0d8e2a1c4c2ae87ad00f9302e38a87130aba126a601c5851805302615c878a980f1b1c3c78768980b279c4d5c9f71355300e18580a498031b940124bff8d8e1dca5fec46d08d52fee36f880297f326545fbc9eb13ad2fd656d80ed16192fce4e389a497672ecc0084bf181be17425f7c0df06bd2fb61f681dd0ca52fae0c1865297d310941f64be7894a16225f2c85d13312f8e3f58be188fa173a5efcbdb12d52f762af878297b7218c4af4bc5802208a45e24bd98b8a170c0124bd786820d0c0124bd58f0a1e2c172855300f92f4e5bf881516f92f4643c8bcf80da212e425886c908b21140084bcd8dce14bc3c44bcb8dce1ba40124bc981de2f1e0088bc580da21144f1886a978721dc4f1894a97831c945bb4bbf866a10241f64bbd8ffe1fec5d14bbb8b0618343574bb98992184a5dbc47d166d2ed6294846a9767024442489e510f12ec643c8090975f20bc5d6c85b13d92eae4e489f713a92ea6231845f0f052e9e2df85c100492e9612f873c9747099439e4ba1820e17aa5cfc03301a2068c0c2809300f9) (ReplayFast.packedGroup 6 0x27ac4f4883307ea20bc3c689df131a22744ec89db13f6202470785bd10b202dc05a80b317ae2a7c6f68a9b06660eb422283730832037c2ef8107107a185c5dc8a930f62044c55181430fce0134734c74b152d2f5e3c68e0f067610845eb83ed156e19240c1878f1c7a300455f87d90f05399e6a3882e97af283c52986d90e86200c388849117ad39960ca86ba9cc704041b94e2d90061e0c3c2852f042a38b2730cbcb1005397e40e883c9cbb1e041f84e5b8f020fca72cc21717960af272bc09300de3952622ca0f14a6311272ac33f0309394e19988029ca3093c6994e4f8f621e12726ca0f14a635cc4014e4b877e111271ac9eb1c692ee64028bb89c93089c1af4e4797e625c2722c0b70162294c04b850b0a1a122426c4c218e42267e610899e9c872aec3d98abe9c83370c41d4e3f82b62a4a71ec0b7016a1e343c787e70f8a2afa71dc3f5192d38e620c83949c6f201c39b4e3593d220ba719c7a10f0538c61208a9a987302dc0588c389c5f12942fc4e2d97ae0aea715c163152538a64058e27990a173a712c09700e6008c10485310f11388e3a78cf49c431a3440f8e1f99b220ea70ec5b50c25386e36c82410e8e1c5270cc4b119cd21ee43d8090975f2ebc4054e17896217f2630cc611015385664a880a9c271d0c3884e1182260562707c06f00e61a0a706cc491075382e2588e098bf225c4703c9c7134a1c82702c751152d380e048887d138222cc0f44e01875a11126ffc9890d8136761d38d9d152d262e4c6898a977316d45dc4d8f8042060c6c74dfd8a0a2a8a602cc050ed537ee64a883687d320042978bcd07d219626fcc1130bfd37de2cf88029beb1fac2fd4df39bd21aea6f8c81b106537be1fa88329bdb206c6f5c3fb106537a635a89849bcf1d5454b4de5866a0fb26f1c3f50889216656188591015378648a883293eb20bc431c915107521665638acb102a1a1c32d80b50166025c04989d513ae218c42c89f513d220fc419841907ea1ab42228645075a2a6c1fd8ca1153d377e2108a9e9bbb1aec4198ddb9926261a6ecc6cd0e41375e669880a9bab0cec1f54da3894a368a6e6c0df1b99374e0a181130c31374608083769b9f04946484dcd88da17aa6e5c227182137263d8883a9b8f1e3437b4c2f985e02426e2c0ed06bd370e4fd89a393b6268a6e0c0b3016236fe09283b502c136f60768dbb9a9220426dcc6e10f0536de039806f0d0936d60388a0f041609126d9c3b502b136c64b689eb13952f7e2d084b108fa17e45ef85ce9803294c50786e3180131fe19986d91005258606f8da118fe2582669ccd313b1217642e8da09b5f089c1b14dad844e314a6d5c3a7102136a635a89d499df33bc4b94da78f621f9a6d2c5a10b9d368e3d887209b4316842e84d9f83ca1afa6cec0b501620e7c69b4d9b8d8e366669086f89b2f2fe437c4bab8fea2eac4084d9584d61d026c9c26b0e79364636386f89b1f14cc32c4d8d8f661c826c5c691107536266748834909f213c5614bad975a265a427c84f10b235426c3c4b10e49361605a80b104ca0a326bcc7b30e4535de32d85ec909f213c54b8d77044e35e26c1c47b0ded35fe2d588449aef213c54b82271536086c6bb83f513d235fa6c0c33306e935fe55f8d7b158d35f619983769af7205c3c788309af30eb454d4d7786660dc26bac5a50b4e2f1a6b9c337067200926b8c6c70f2211fc37b4d6f81be0dd26b5ca4f1416029c07180eb178d2f461fa83709093279442448cb97a20242427c21b109e2aec05a80b10e960994148484f84362afc3638ac310162754431899f13ea35ac54d822115961ecc40e8271149e02d405880a70e461c8412782910eaa2a8c257883b107a0bdc0e5809110f6213c46582569adb1dcc3b5853f0a2d35ae55f83b90d8e02d4058828d049e2b0c40589d510c6267c39187b3159535a6074835c994f03b46534d6785221ec412787229acb12c43aa8aa29ac721ac0364d61816a02cc1cf8d5f884211126aec3a5101d1f4e3e987e6975f2ebc4ec4d5b8b42356607685d09aaf0e9c54b4d5588fa1bda6a9c47d1a421bda6a8c9d71015353e19588449a9b31bc37b484788da141a422c8471089352e25885f89a93277c63985d09a8f27b442dc85b13b2203a6a2c47d0dee26642e74ca38b7a328a6a1c0910f8221fc4c089c29a83032c0b7493f93c624fa69fc45f0a9e128269ec20707020dd269dc5b70ca534e61d98d3784ca0a522acc5590aaa1c4269ac7cd04d21ce2699c3b3072934662688d189a63156c24d4d2f900a16fc26787370c3a1f343e5812d014934b62ad84a09a571b6438a4d298742349e02681469a4b1a345b744f58c2e13d430e4d23898e1cda648c621192130a66148a249a432fe44054d1f847a0c7414b4d1d84ba0e6268dccbd101524ee4e3893a9a331f2c39b4cf98f1a1c4265bc24f0e8132be51e878f1469321663589d6986f30dc3904c79995628a262ec24f07312656431896b0bf125be417891598ca279a477cc330bf1217e4ed896e90bb2f7c2fc46b593ee25aa2fbcc151325018e42e8a388003044c520800100c60e9c1d28a15143232dc35a85f714911ad6199839f0fee201c51c8cf910160fd435a485d99ee28d22fbcc75191a099420c89951471018e65b8a4110ba28640008117190a201c51c8a4900c62824016802b0052)) (q (ReplayFast.packedGroup 6 0x275a782c1d707d93c0e2d48b449e0303840a04eff8f461e9403e4efd85620faa77dc19b106521de43b80909df30b7415e4bcb89622f2a77bc4e10bfd37662588dd89deb13b4277844909093bce33a8ef1880620ca777c831105e100c200867300d93bb634b883e9dd703a4201835c9dd3066c1ae487380da26044394ee78d323b962d485f89dc71fbc37b4ee18cc22d1a76fc46d09c93b76649896c9db72054418484990920042425c06d1096238a4d2c9dd138e26944eb89eb13961b1439087f508a612e2687cd0f07d53b66036848110de249e4e989269daf0fd41f5492593ca2492768c7b110723b4276ac4a50bfd3b4e06881a3021d3b462ff84a50e753b3e104824a9d9b01540ac4ecb8422083c1f54ec98ffe1b6c36f82bd07d53b1e25287369d8b2064330882e9d87196c35d49e993d627a44184ec185b20faa75ec30107e53ae610d82969d6b1ecc41d4bc38b262f0c0484eb185720faa30ac7f90c292766127829492d707340d081f2913b0ecc75e8393049e22745a88b5510122d144038b4d13b22cc4258880b13ba27544e389f7134a25ac39287ef1d7217e24eccec116960ecc44e8b5116aa20245a28807169a1fdc19d8aa7144e1d4c40589d713b227ac4ed89e913123ad43d887b3169e0c8c75c87a11d5e2d243f382b10b163ac40f086be9d6b3ae475a4ec187663af41c9824f113a2d444048b45100e2d343628ec1166212c475f87249d8322744038b4d0d8a0ecc75e8393049e2d445aa8809168a1fdc19d8aa7144e202c4eb89dd13b227ac4e389db13d226944c487230f621ecc1918755169e2d24757869105623ac40f086bf0b161f9c21f87a307da068403e4ebf98be202a75ec89d0722044c1d98b5116aa20245a28807169a0cec553832316a62d2440a869110163ad475389d70f622cc44f5875513d20a5475e8055039e10fc0f981a107d92f2e5e587209cc3162c282489d913a2d425d3c4cb0c25227644e8b45101627744e389a507660cec1ca824f04ca2d345358b55144e09745d38e610e461b143668b4b19122d3a75dc52b08d5398653583b306760e54656812b144e09745d38265169a1ecc7308b4e913b22745aa4bd98b522d1a44ec3b306760e541328b4d049e32b4089880b13ba27544e389f7134a25ac44e8b3109621c945e5c7ef0bf922765138aa714d60cec1d98cad072a098412e8bd90f6209945a687b3169e0c8c75d8b070be2044c3aa8bcb15aa2d2431483a513be263444e89d513ee25ac4ec89db1312275c4f589e90d2217ec2ff87eb094a3af40f081450d7e012c2c5850a9d7b2a9c513844507ea10342058b53106201f43c6859b0fcd2f2e3aa833b076632b41ca826104ba0c8c75d811d00aa3a3c0128bcb052e029425f8eaf0b32141c158848b04953aee2048bbf088a0fac06b81d303420ac45e580a51d7601f43d1878297b30ecc19d839504ca2d3412e8bd89beb27544fb896b13b2276c4fd8df51075320e1d9833b0812320a5ecc33b072a093c5358a2710163ad44ee8699138e2d1c4d287230d862f6275dc5210a5601f4012840d02ee0fb275cc69116913ade24a87109d6b202c4ee89d913aa271c4ed89f7134a27ec4b5883b0fd21fac39185fb1d67093c08983929d632a9c513844507ea10345a9807d102a1e8c41987830cc2149c5a34eaf87e60fac0d28bd49d5b102422248d58f5a2352496c9e312593aae37c86ff0d921202754c26507290e6e135839c87270e6c3fd839299c7201c6714ea789623a8e751880a9d4b203c751cda90bfd39964f689890cea39944194d938dca201c6c94ea189a615e474fc5850fcd3a762168c029d371fb474cc80f17ee0d6a74bc68f0d7e15942fc4e95887210c41ca4e93901a317c3924e9186ea0dc40d7810c9d1f10a409083969817302c01b87149a8b1b146a24e8d93961fd2745c2350e2530de0268c3699ab011c66a4e898b462f82634c22718d2372a743ca8701493a160ec861c9d071b143638b8a90ef278c43b4c6998d20d6a740c45f0a6517de39085f70ded36c63fa8db10bf139fe01980370bd921ae565886b156538f63a48e3c90d72b1c40a8ac3156e2f5c0538a0b0cb61a4440589d713b227ac4ed89e9131227ec419882f0d721aec6c58ce1032a0b5c3c78799199a0bec03687c110d626f64f189bc9cfb1d242864e7b8122046443e89c1112939e6193835a9cef173c4ccc9990df539d655f8e73902e1e3c4174d8b902a362a738c815105d39be12787249bfb02dc05884a5096237f2736c33306e539ae19d839c9ae7283c5298d729cb31f1439b4cff816e02d43e28cfe92c7276c4b14e2d902a38d2703c33b1005265e4ed899697b32f644014bd797ae2b0a44dc9db1135355e70389fc9273276c49c4bd795562f5c4054bb98c3e2ee25ebcbd715962b1c707806f00e6196c342881513ae27ac4f4883307ea20bc3c689d913b627ec1cf88090b7a02dc05a80b3088a1064210883d153e1ec46f687e715360ccc71683731576041c3a58d5715252f5e4078ac70cb62b2c40a89d713d627a441983f5105e1e344ec89db13f6202470785bd00de01cc3428bd7157638b454d8ded153e0cec21083ed07d6060c401809500e2283c5298e589c5b205405a80b3012a01c45078a5306660eb422283730832040441e87b10f662afc5e58e2c97af196c565881513ae) (ReplayFast.packedGroup 6 0x28c2bf8f4b8f16280c15d4f498e921cda7a3c81b102e2ca27a2c5830afe11aa7a1c049008a18627a0c58309b13cfe40c881716d935e63668d789e7b2de43308b6c9e6f3cdc79dcb970f1e2e2279cc1d703093cde5cb8f2f17113cd67418f338f1e1bda798c9c7131a3cbe36386f69e5b005c36d8a5714fd3cae04f86ae9e5300d401983748d571ba419b88028d531aac05086a89e4f027404c86ae9e4b1f643ee87829e47206c40a8b2e9e4316e437388029d9f076c0974e8d8dc61cda5cfc37306f20cdc123405b8162016a53fc5b70db6124429785ed0f06280c32b87a7173d27ae53d89eb14fe20ba697ca8b0d061792547c037092229ca545c5eb03621792543c3390b76200a52bc8590cfe295a541c12b072d29fe41883fb161a19845854a7b9032206c5904a7792ee19844e74a53803e0ce45294a73808a011c1c94a6f80f20612535c049008e1d02533c20f0729298e40185e90bca0c9406980df09220d7419e89b494bf1c5c4fbc20913ed296e1138c1894af190c3408a0300f9294e0808a5186ea0dcc1708246945f06ec43b49eb93d62c8440c882e941f1b6c2db8491140f14bc2354a038f060b743c549f785b209124f5cb230cc22c824f2c2251821278e3718d2e804b28ac01249d3944e274a4e8ca4713a1273e51989ce939b290c4e649c9949627224e3ca3f138d270651189c0936b286c4da4991942626424c7ca3b131d263651b898c9303285c4c0497b943e25ea4bbca2f12ed0e6e403839a814b283c0524975941e25d24b9ca0d12e5010e01880428073281401c4919804e24624edc0351d9d016e018805a80af00c402b405980620162028c0a900a1013e054804e80a702a4029405180760142027c03b009d014e01d8052814b281c052401d803a029200dc01b0149006600c80a4804b29bc01249d394d600924e8ca8b0049273e53b8024939b2a1c01249c9951e00924e3ca83004927065338024936b297c012499194ae00924c7ca7f0049263653d80249303296c012497b94c600924bbca73004925d6529802492e72944012409b8136009204cc099004901260248024808f011c01240438086009201cc039004924665018024813b02740124045808a0092036c91900d9004648c80108123260404848539302214a4a8c98112a1251e4c08946916b260445a48979302225a438c9c110e121564e0885490a32704428494593822512499c9c1126524a64e089288daf274c36b48b993a622e2426c9d3109923f64e988fc9187274c461489393a6224a445c9d3111521a64e9886891d3279447448a993ca22a24aec9e5136925064f2894091b3279446c48c193ca2302444c9e5111122f64f188bc9223278c48848d793c6235a463c9e3118d223e4f1888e9243276c490495b93d63a3245bc9eb116d229e4f588a6819b27ac066495993d625da482c9eb1209247e4fb891e915727dc455488393ee220a43ac9f710e9246e4fb8974910b246c442419f9236067a484c91b121121fe4c6887e92af26344bd4955931a25ca22dc9c708b508164e382048feb27443fa4921939a1fd248fc9c90fe924764e787f48daf263c36b48eb93221b5a2d9c95b0b6523a64ab85b2917b25542d948bb92ba16ca45cc9590b65116e490845a916f247c22d48ab923a116a198c8eb066122a64748330840b22ec10248a791720812442c8bd0409220e45b8204833f22ac0cf487f9152067a43ec8a7033d033644280cc90eb220c066409190fe0242438c87d012101b643a806c90df21bc036485590e201b2008c8550021214e429801090a32144008484d909a0042604c6e9181117de36285f69a5f00746974f1f901e2dea750c0491d4136f61d28dbc9b1f17146c74e938d8a3a4a783c6db1e0d38961068e249a7b0cf469e4cbf8d9a32fa74ec0491d390e6e19e839a9e37201c78d4ea9900e3aa2747c3b51d1d31fe4038c7e9a6b1b9469a4311815a0c420f4c0ab03d107ae05581ea81e700ac07940f5805603d2117c02d045d08ae016822a845b00b4116411b807a046a08cc03d0231095e01f825684b300fc12c44b9808212e225ec041097912ee02084ba890700bc2414481805e1202242c02f090901460148050809f00a40274595815e16522c9c0af0b25014e014805281e300ac0784f1d902a20f2603c817180d3b3e16c8ece99ff1d0c67f4d0580923412698c0371a6134b601b8d2c9877201461d44d980921362269c04909a5135e02484d689ab012426a449f806e127a02dc04300b5167605b859c821700cc085410d80660432087c033021d015e021805680b3010c02c41f3816607ca601c04918052eee0ed8bba825f0114097449b806e126a088c0330221093601a824c84df011c13744a1806e128224ec0370939128e01b84a2849700d41254247806a091a124c0350491091601a824492d702cc4b54ed380663b4a740c54f1d0134fe01b8d3e9e370cec754489d8842227278cc05502c13c5e2968650985b14b43c449cb93d6272c6164f1598923382789c52d0dc21f3c3c14f118a5a16224d8c9c7136127a64f4880e9e1f01540b14d19900a346266dc80519b53c366248d8a9ddf24fc28b48f193b623c24d6c805100521e64f589ac90db205477987b9012221e44f2886d1dde1e5c3ca806c9e17122c2354f09892a1c62783c7a70f06153c38849e993d2))) (q (q (ReplayFast.packedGroup 6 0x40f643b887b1762358c7fd8473109a40ee2d380e71b7511ce2d284730b9d3f664048fd8a07322b445788771ff640de66686b8a06b039c2e9503389ba1afa818c47d0bad40be2d286d3124140b637482af0f0940ae2d085faa05316844905025864e0fe4077835c89d31ec47b1804d05de09ec5d8824f179e1d0423d8591094a13a24d2c01d0032011a066cb5315fe2e644d286910d2a1a5c34383a3101e275c6658ff913ba329419390250199409e1ae818d07a540965b18aff17320e8c5a990271c67332c1af87b116c62d4c2db863110123f6c57280e1204a2e5436d8803067a0cfc4e8852f1c6540965b18ac515122d4c3dd90251762003c36a88e912b5409e57f8b990746086c810c21d0b6e2bfc4049021204b20247ed8ae5158a2a243d987bb171e21dc0488bb911c223345a0831104b2408e026827c819b2d8c57f8b9916a60e8c40789d719963fe44ef898b13aa31944ee8bf3194a21e44828631148a2b145448327107a106c5d88877012220247ed88e1119a2b94066835b06ba087407080e9202a21245e785110da6256c3b484530a96151439083110d8209647ffc13b04f903365b1880916a63f6c5728ac5151220f420d8bb108322bfc5cc8ccb1ff221e41d185b7148a0c9c31883f9078e0f145e780cd06be03847ff8b950db6200c19e833f13a2111c2978f99109223a4267895b0da22e3a7ffccb70da63ffa066c8090b6e0c9c10d8359019a40865ca86db10060cf419f89d10922406a066c80910f229145238ac5151232dc3f786d30d9a3ffc5c780b9019a044c30e839b099e012265bc76b0a7e1dca4d2c69116c61a5434b868715fe2e642db83a3101e275c6658ff913ba32946648a45158a2a241938b87044e401c1fc89a50f623e9c7f18b95171e1b84402880317722d044028fdb067a0cfc57289d1009a133c65b827a934b2d8c4ea8c6513ba32945628a89107a106c43b88571012238449a8fdb06222b947b18b41134a2ee45c750159142236415283d7017a05ba807cb530b6e29145628a890c621ee48078bb110ee1a045e788ad2029407e3d885b715fe2b1c523821b06be037c80f8b950db627dc3c587850a4e1ea4387807d0d0217b280fc7b1158a2a243d987b9171e21dc3a186d9100e238439c8311203b093c13b50098db21e84804501b8f421c5a809d01316a540663d88a470f66403c5c780ff0db21d0c40387390e2a09ac2488046a02f1b6c3d48716a02b17b4809c46d092e19f45a081e90b22404602684eea01f2b1c52387b3171e403646a900b8db240263a187129fc7089c3628dcb0f7e3f8a7d3c6c70f763e9a803c227183a39e2802c2270dfd19f65228ac50d761afc2a1806d12fe19f265cc2f51971400e2bf8e80a003252c2c94fff8daa21245d8841b0f7620f27fec45d0c393fee338866d179d3fe61d18fbb864e3eea7fbc35f1feb1fbc2e686fa9fe708741118d749fe3186430b84cf09961ab404f826e9fdf19742d18327074203b46ac895f12d2246c47b8639078e0d727f6c5a50b4e21127f5c66d1f912f862d1865d17c13fa67eb895b1fcf16c44264fe5844e1b146e58d031fc71bec5d88549179d3736665835f01be25642f48dcd0cb61fbc31c4fe18f3e01b44dd44bd889212f27efcab914fa232a7eec4dd0d7137366648ccb0df637341af4fdb8b6a18847ecc1250c2d3f5e3698fd58b5e256a7e9c1e90d813f46129825117653f3e0f2887712453f363d98e0c9f97197c7e4c5910d713f1e5dc8c3b19b6161c0ed86ac9f8b2e347d08af89f8711b47e0c7150e220b8c1224fbf8ab216727dec125072d3eee1fb822306b53ee613f827d03ee09627dbc93f1ac53e362d089fb13fe258c42f8f8d124126564ca89d49f6b30cc41d4fb381da19742e84fb18d9a1ecc4ad89f910753ebe1038d930e723eb62c284d29f3316e4248846a9f2f1d0c39b4ec7900e3b1a36bc3a3187e20fc20d841d10761fbc40789d513be1ad44c585f90bf63e4c02084550e3a15cc7cc887b043a3e5c36b4fab92b635427d4c5790b393e5e42687651f2d3e9e37c8bb10f222f3a7d2c41d0836232a7d1c7ff072d3e861d1880e9f3f03cc428888c9097212c188416b82d62f1a7cec88b10dd3e660e38f930082106c41d857310e221dc44688b31f3a18e435d81691f313e7619386630cbe358c1fb83611cf202ec1d080f29f3715cc6a14f99878e07a41d08e789f2f030c31f4f9593861f02617c041083620ec2b98c2f09753e4e05780ab0d7d2abe557801d0032006c4bb4f8d931617e47c686b89f23120c008892a9f1b11542b285d10b9e039c26e85411f193e3e193895a9efb3df40b64f8d8906248c49688450da212ea7c5c89310f53e2619e826e9f0f07a442a88b29f0b12ec00889349f0719b47c0c47f0b9d3dfe45681e89efb22845d84f7b8b5217ea7bcc6bb199e19b44654f779042207c5904f739ee63dd45b3869916b13dd6346869116ad3dce5bf8b650d122dca7b8c2ab0f0d3dbe2f5845d0c313db65bd866116dd3dae2bd85830a153da615c8eae9ecf04247b2c41506e53d8e1d3804d04fd3d865bf866116e53d7e04b80930d593d760e881f29eb7235403e84990e2d3d661828309043109a613487409eaf0ae477f87849eab3bfc3c14f538922005c7a785eb10b21a0431688d51ea31d3c3884f4f8bd217b4244862c9e9b) (ReplayFast.packedGroup 6 0x24e442f8cbd094d42565a885b70bd1129e5478327187a3eec42a888d07f60d7406f8bcf14b6106c20e880f16a22a145c285b717621a542f485ed08da125c59f858f1f8a0384026909b094e139a7e2cb5101e62b8c06080bb0c4217ec5b04a8f864e0fec5608aa5200e16dc55a80a9015e203c4eb89dd199624ec1ae80df0bda11b424b88f589de2a82479c327151e23cc0158029000230f447a8cc3028523ce54789fb120e37b433983fb10623bcc20d841d0c620c9c479803d000e00ec542880f13ae277c6658cc31f76424c0a2887307ae1acc46f883b0ebe0a92479ca8f13f60fec418878d1bda19cc779841b083a18c484b88f311ee32944f0880f212a1a446c587b110da2e4c7e282230f360b445c286db0f0a27dc389874f04fe013459f50958c62425c47b89e111e632944fd890707f620c43c68ded0ce6196c779841b083a0f044078b5114862d842db8809213e20ec3d8886d17263f14162879b170a1b6c53f88030f0a0cf419f809b05753f164fd883b0f62241c3c6841b083a18c41938bcf1762340c7e286e10f0a0a6484a83d6a13f106c20e832707f61a1c34a8bb1179e0b2c1eb81651a75425e4fd89071bda19cc779841b083a0c9c1fd8e791f76424c10e8bcf10e60f5c5d888df0d2a0a94436883a951f37b43398ef3212e2a3c5718a551422311e20d841d188d425e1938691213e425c5208c1d1879427e020803d1d4a2a1284bcded0ce60fec4188ef30c62425a84ec4970bc9426e73c8fbb213308745e350978d22241c20d841d064e42348458bcf1f760b2c47683d70d6a05bc6a0c5ad018617ea547cded0ce63bcc20d841d151e2d845148a6d188f203c4eb8ccb1f762f3c5d8869521152a3e6f6865b08320fec2de8c471a822a145349007076a1884404812514f20e5c19e833f151e1792623ca41144a401c31083b51012049451a8397188e3cb624885e49a8318c46a08f2ca12b2f3c43988551192238c5d889b9114a340c0b783110f3a002c113825904ed424e1938fbb06ba215405e908f914a05ba796c41d08363bcc84685bd13f6241c1fd88310f1a37b433984190c620c9c1e08809024a423c41d908b0f6221b45e78fbb05961e6c47688f707ae247c4f0816f0d86203c05c8b5114862e4c5c286211fb60ed43c28f2d1e86083c1c94d419bda19cc1fd88311de63502848c00b001e16ca6a0c90708361074193908d211e422c5e782cb1a820f5a845c9fb131222bc8458bb0a11f202420d841d0d0e1a547ed8bb116a22f3c7fccc1d1ff142364fd8989114a227c43888ad0d2a422e66681e90d7d42260de86ba98833eec1658c4111d9419657a832707f62dec1d1900716ea3c7c4eb89d519262414632883107a220f43c6875f05321ec4832878516f1421e0778360a09f1a5434b866f1bda27b465e88f112c618c419383fb20ea2a5452c8afd10ee2ec440788bf1142420c0b7904f00ce03bc376836103f208b283ac6310cde37b44f688f112c60c9c1fd8c9d20ea0e8c5428ac117622284841816f01de0d842e89085843a4182841c5a701ce174283ac66f1bda27b44b18c9d13e2262c4f38c65197a23c419383fb101e39e48128fbb06ba2a14560821d01ce41d2658c69f196142062b985f891df1a7c4778d02a0ff19bc83ece151bd941ee1d1832707f6275c4ea8c93199624146f688311ff239e4812835d0a96087407385cb1ac621bc426891f113e235c369816f054a0f5a83cca4308321a1c348883916c216f44048125072e0e4c30e833d067e29cc12784a5099e1c9c5c650778cde37b44f8898b13ce31944f68cbd11e2258c20d841d064e0fec73c90251f7630f41ae821d01ce203c5428ac120eb11cc81bc695206d11ce43b84731761039643b8bb11ff641846dd85cf08fe11dc6b180e5109141ce23e84eaa0e31d2466d506fa0c238a2836c6c5182541ae43b8bb11ff641ac8308dbaa0d703ac07184739ac611cc42450698d961b2442450678d2240aa832c6d90db62ddc831c7b316f141862d285a71091417e061811aa0bb23d46618c7311e624ec5f280ed009a11f48248d290d6e13ba82dc20f057540fe40789d719963eec81289df131627546328821043a410c81f841d083620e47bc505981de039c6b1886f108a21a4128805104f5415e4dd879ea0ab16845b25053867a0cfc4e45051900e049481e504f95ee0e9456686870d222bc42de8809024a187430b84a50c462bb423e880b13ae27746648c6b1276139435885cf0bae1fbc1ab8c12a09b20242de903904d6187435289a4a07b188c2648618a07309ac26889a49ef340e40f48f7884eb0c9c40789d719960d7c07680e71f76409461e89df1316275463289dd194a241441e883f0d2e1a54823903d10ee2ec443288ad11c2358c4508ffb03d205bc36083d90b2207fc028831104e9412e05480ad04fd412623e85cf0fde304a823c2ef05f209da475c2f51195113e4ad85d3089e23aa81ec80f13ae31ac81e5043901e2754632883f0d2a1a5c41e89d7199640944828c6b043a00b41939043120a31ac111821d044e00b4193866d1ff63fcc4398bb112b61eec3df82f511d6113c1e883590ba5410e81d90430b4a173c822c44f12b5410e428884d114a21ec0b782f507b1410643b8bb11ac63fec23f85d6a07f203c4eb8ccb204a27546328c6b107620f434b86950836)) (q (ReplayFast.packedGroup 6 0x40dc35c8bb1179e212429c85af0c6d43361da90cb824a20241cb509796de351c5568a71145a307442d9096922b19843468ded122a20fa692c66f1bda27b44f38cbd18ca203c692883ea19314e435c50c7a0ee2d1c5a890c58cc2424a861c1c1018605ba0dccc1d0372424e6a38dec83730fec193835d01be3eec5aa900717120f0479187671592292432d867310b617b44378907092e222c1e9880f1686424c05e89df038206e40798cc3009a0512860c2ed04f942fe2c784ad09d942f60e381bd02891a3e0e5868f176142ee6a383fb07823c8c6f68ef31062196c3398c1d07f62d548038b89064e216c4838ac9151a29241e08f231cf23eec1ae821d10de21cc06f888b11be17b42368497101e2d0c4eb89dd127642dc079909b009a13ac22a845312b542de05e80c107ae256c1798f00a16719ec42a897ca04f351c1fd8ab114620c9c6f68831204e42ae0cd905f983a0d72813c54b0cf625fc7fc806c9d0f006c4c04cb9874a42ac56648eb864e275c4ea8ccb120a319473c83d1107a0b544754c418c6229045428ac115c621bc42a888b114a2a3c85b8b60951f2b0c52185b71fb6428c35386a5084e3a1a46ec01b1399226682f8ae28ecf0c9c1fd9026801318c419383fb113227b44f3889b11e2240c6328c3d1cf23eec1ae83d307a2338441e883f043a02f417a869702de228c452888b11262374079811b054a1d9c49088b9001232e405580a902892266318832707f637b4418865b0ce631045478899107e27ec4fc89ff113623c4482898b187a0d741e98bcf10aa02f4849894d111a02340e081b901e61afc0a2804d0b2522666f683fb0d0e1a4435990b3113228a47ed8a10a16742a485990b9901e2a1285bcd4101e605bc1b081c1043a17fc2fd84531099409e77989ed13ce23c44819026a16b3bcc6758eea99731a5434b832707f642cc4f689e711e2240c632835d07a60f4441e80e1197142ce34a8697064e0fec6f688310ce631045e78873176226e4859883d13f627e4478890521260f4a859c32707f61eec17a83d10f3a241c4788a5a98830c9c62050b19f3a03ca857caa5144a18c45a883a3101e42a619383fb13ae27546498ccb120a31946f68ef307a620fc3398697212542864f8898b0d753f263398fc89d2f38545778acd215616dc52c8a17142a2a5419383fb1bda3bcc418865b0ce6428441d89fb13fe23c442f898b21462bc474b8889179e0b548544e97912222bc5d881e91d2d428e31090a2a1431e347798acd2156296450b8a15152e2a543d8886d15f64284578908b179e0b143cd8af70db61e0c3c2852713ee01f438981f1020a1d0c3a78af900b62bb4708ce111d4d422e448908b1762217c856c573023317fc2fc80c7023142ae34386911fb62bc2468ca59142a2a5420d841d064e0fec855880f13ae27544ef8c93199624146328cc31bda3bcc4188e7906ba19cc16a80e111a221546b188731076229446b89b910da05bc3ce83d704420a92855ca59142a2a541fd880f13ae27544ef8c93199631944c58ded1de620c473c867305aa3e1a854c36101e6429e05d85ad0bf53e1e5e78f8717613a5e35f8e970aca16b408c85fea14b1ecc5c6427387462d442db8273044e0d8406f85e894ff0f04791839f07460e845a8908d10be24e44788ae320be106c20e8419064e0fec6f68ef31062196c33990a5130e26144828c6514fe20ea852c3a107462b8c5608a8514822d448528625167e429c4448bcf1f8a088c1b050a7915e2ec40f4858f0d7d42961d18b510b6e0e845718ac1150a290c520839f21462d8413982270f360d845e78855115e2ec444681e901e616b474b427387462d442db8ac1150a29045c29095213a037c2f28b3f06c211b41118273179e13bc2c78bb0a1472024092839719220e4c19e833f0bca11740234a7f87823c8c1fd88310f1a37b4339865b1de62d44846885f11e22b8c82f8ac1150a2b0c5218a410836107420c83270f6221b45c990a116c2428c5c28a7f0db618943c2878300b60a644fb852d07ae1c5c0b285e11a761abc0ed81ef02b1428e113879b06c22f3c42a8bb1111a15cc07980bb0bfd29fe5a885b71586290c5c290950db629fc08280fb0bca1e144e68499055e01f2850cfdb1012049435386a5072e0e4c3ff833d0f0a0c044d2508d95c6417c2db8ac1150a2b0c520841b083a1064318832707f60f0448389ed13f639948458ded106220ec846865b0ce61e343d8886d179e2e4c165879b07ae2e140b2816f0db629fc69d865701721e142bf89cd041e0ad41c981210035417e34386911fb62d827c3c695206e33343398f870d7d3c063b182a491e700ac01480010285234620d841d064e1a5434886b310e22ec444c88a5112a2f3c16583d702de417c78044a791e627b465e84a7101e2b02253c8f313da23c44f8898b13ce319448189ef136232f44d1885f12722344253509f892e1c627edc8091fb54056092815e894f0fec193835d101e129c33a8eeb03262b8c35d8511876a41e2253c80f16a20fec73c821d064e0d747dd8c3d0c62144432d8673094d1446542841b083a0c9c1fd903710e2024443d8bb1116623344738bcf202a1e5428886bb107607a409d87b30622096413e4511950a1a1c348883916c220247ed8ae301c2213436985110ed123ce6f68ef30cb619cc54788f311e2) (ReplayFast.packedGroup 6 0x2b14544883b0f6220fc20e83270dc240945c38227200e0f1c6e6861f1682013486b84e8a04b1b843d08743010e1c4439b8b4108da1294809c04d09d52eee57f83a31aba275c6658d6913be262c4ee893b194a332460b8821019a29145628a89107620fc20d841d00ca171c19386310b6e2eec35386a51e9e20245638a45148e2b1454487b11ea62e540448b870e861b6439c826b04da26927a9c8090dc2200c19f833d14d614bc2678f251d192eee3188aff074635744eb8ccb1ad2277c4c589dd127632946648c17026220840668a45158a2a2441f841b083a20ec03285c7064e2eec7a7cb8f1a061ecc7f290d910e22e545c38bcf11661e8436d9013203e1c5a5ddc5b707462b1c5228a47158a2a243d888071e9e2e5480c8089170e1d0c36c8f530e721cdc135826d0b063c9c5dd89a5067e075c06e40898f72022280cc0df06be086c1139019170d3d3e40385b7148e1b8452b8803067e0cf44e8852f1e9e226c32b4c1d983a1aa27f7c1d70cad30763108c1c988f0e8c410883f083610747d089d713be32f4665898b0a22311c32f86bb206e380a7d3c6bf0a861aea7bcc04d21ad3ba613687409bff045442485ab12b611542fc4c2f84ce0e5236bcd5d13be262c7c989d50d6a275c4ac8ccb104220fc20e883b064e16a44ad85f90dae1b2438e8c2e9137068c068810a90fb435c7d24511904220fc20d841d064e0fe413a8f7f06b9033634680650b8e20840668b70897b013427684bd09dd113e7ed8aa8859303cc1af4275864e0b22044c2271f4d01960328b7c810f1d1466d406580ca021c57f851116a6208441f8fef11362dbc338866d0111021e3468b7080cb01940438aff04ea2d4c338866d1732022607683a1104220fc20d841d10760c9c6ae8c1713ae277c6358ccb131630fc1af8f93044e08746ff88730112340c3dc8ff3089d09d613a8b5285930fe477442758ce22e64410883f083610741d18c171f42275c4ef8ccb131630fc7c9887c810f196c41083270d0e1a5c34a8691010e2a5450a8a5915fa2bbc57885bd0ca2194c0b28ed305922b341d28d5d01da275c665890506ba0fdc7fd90d904ea20f2164c69115e2285c54b86871ef109d61ec83d305920bd47fd8bb0810f09d45a983a10d6603b404380a91582051c6628fa0810f18c4043427584ea2d4a7bcc5bd1012049430b8f790c3909d635886910d0e196c8128fa104ea27740548a91155224ec2de8809024a185c30e8623207f12942768aa0a04b290c5618ae316c216f440481250ca2194c30b861d1da63de631184650afa016c26a8125076a056421b8a7284eb1a4434a86870cb618c41d18c171f42275c6658c3f1ff609d420c90d9140a295453683b50b7a20240928651072e187419e833f08ca0122032c0651ef22bfc5a9889b904220fc20d841d11362e627fcc21d06bd226e1d080ed113620846ae8dff13be262c81b4f7995fe3de45a94d69864e0fe46b44f79874218c4076889b010f3de45cc80ed07421a5434b8821064e35746ff89d7010e332c821835e913702bc05580a90d82051c44d89889ef3106c34a8697173237fe07683a1064e357460b89d713be31ac6658cc3187e0d7c10e906b007a00ec0a1406595fe0194288cb531bfe2b042888f929bff37fc5cc4a73900e16f4092839707260e6c19f826d14e641342678c869bff208441f841b083a0e8c60b8ff91f42275c4ef8ccb131630fc43eca891ef101965a9806510fa02bc0558ac10d8214466698fa080cb019428880af015637fa43ec631173209d61d18fa113ae332c61f8a890746208481f827480cb144443e80648a23268c65e8fa10a222b8a43ec6911ff22b8c43e8b609ff30e8c4078bf7204921f640485bd01de0fe420c8687024a185c311805b076a20242de81250c3a06241cb833d067e043c0ac81e110fa059432c846513a101964c490dd182e2a1457183b500c9305e1d18ff880cb01941d18b9880cb01ac0328821188e3eec60b9078a1bb1a445b190dd005e00ac52085d7074631b461f50dd9512106c34a86970d0e436443b8bcf115a07a4360859115ca20242de81250c2e188c5a050db87fa20c416583d0a1b3107420d8bb0a1af33342b984eca1ab1e6c4f250d393f632f485b50cf884e3fc285bc80b1629426e41f841b083a20cc41786b9206e0ff42a288ca94c70e9c2db8a9914ba286420d8bb110122f3c1fe88310f361e5c16882d5161e2c4c7b186db160a187c5314e119c222c42770cdd71dc13ffe1fe88328b3b15342ce4ff19536006400e801b13693f4e40789df1316277465289d718d619bc5d88877012241ac5e788e11386002c00787950a8a152418887c10d82175c7e88ffe9dc340dc43b8f87115a15147e94c1d8b6a20240928393072e0cf419f8ff114e514e63378ee088b3106c20e832716a22dbc7b68a851582168c3468ded13da279c4f88921123631944c586370c7220ec2b7876508b205a442b8871129222cc28c81e90a721af2319cb6707823c8c5bd8d4707f60c9c6f6880f13ae27544828c6507a618cc41f49eb96f630744f54fd78db233d24f5cb7b1a8e0fec73c821d064e0d747dd8b7b200e2d9c5588a3114ea0f044f58ded0a9619ac43988df137231f485b909b1fae1e7285bc905216d3dfe7c990370d7621dc0c98f7ea16b42d407090cea1a316d42f550cf8d1a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c2266dcacf160a106c20e8a9914ba28645888cdb10ee21ec43288e1188601447dc831100ce01ac4e24cdb900e1d243d88a9b1436158c3dc8b130dc21ce47a4826b04da130c53589a5067e3a3a425c80d13be262c4eb8c93197a208454c8a5d1432399484d86730cde2c1c42587b30f7a2c4c7d283fd10621e343cd8b0f0e9e1b6c67a484b9042286454c880d13be262c52e8cbd1cca275c649909b0ce6275435a89dd194a1ec420d8b110e92201c4e28ccf0f7215cc6ff8b130dc2336c39c8b09049e17fc09b827b059a212a4e2c41b083a208442b8fa5138a0ff43e08e338f2e20c26ffc7b1199e1ee42b98b130dc2336c39c8b09049e17fc09b827c94e7049453984d10c3929ce54d8a1b076a29cc21490ce99e716f43438a9b1436106441c83b510120494539861d07262c442528cf29bb716f46e7c6231fb137360dc8b169aaf1b4412887229a5f117c692c54f093930ae3a28fd6837300240dc8c2a99d7376c36041b983722c0265cd0a11bd906e60dc8b9a988f262c35e41b98746424c5bf83a3148e2d547b086610b6e42ec0dc4c418b46173a615c0091739307624b862c982f12a43194bfba14e3e7a5ddc0df0bd92a3e2da861f0bc9080e1018f0094ff037c0af49eb99d637b249ccceb06b923ae2da85b71ee523463de84af1aae340a456c4970bd518ce2d585f888b30fec6f68ef3106219cc3cd8d6285eb16842fc4273923626120c5c4970e2214243618c2a80cb3fbc3284009904201943198afd16f600241cf83a103162d441398b6f08b22452139cb7b0cde37b44f8898b13ce319448189ed134623c44b183fb10420c9c139883f107a0f4c1e88cbb0d2e0bd483a427395c62b045428a4116f62084193841d083641e47bf903706c2174484290d8831718cc57e806500120e845bd83fb113209cc7b68ded13da279c4f888f1120631940c5488f8e9e129e3d0871084e718cc57e806500122dec1d088990b8e0e7c1fd8821064e09cc4fd89f911e2217c64989051bda3bcc32d8673094e436c62083d2894f18cc0328afd001209cc4fc8c9316f6171c53f42738c662bf4032800916f60e8444c83fb04e637b44f689e713e223c4481818b9316208441f841b083a20ec5608a851586290c1938f7f206e1aec1b090d910ee086c10e8223044e23644568b8503d206240c583d7054a1ecc8068b8c84e718cc0328afd00120e84571839f0cb62a3c5b08b7b0cea19cc4108899107e106c20e883b0b8e2b045428a4107f60c9c846908b11e224e442f8889179e088c1b08fc504e500265bd8afd07f620841938009094e2d44692866f1bda279c4818c6507a60f4441e88d1107d00265608a8514822dec57e83fb10420c9c0048b6f1eda1a3448a8ded083a106c4f689e713e223c448d8c65131630641ae8fbb043a42d47bf476790924362319c06510421d9c53a8a3115622bd41d186330c62223c5a48f1f20ca107420d907a8c6720844f58632911f171c1d188210c62409a3b3c0650ece0e8c447907f15dd234617a904e911f1d9c1d18065111e2bcc330907c911f33641d18cb9074a0e7c410883f0836107420c85c71d2d1d9e6248065111e1d9c8628af28ecf296450a8a95104218c4468883f19761a5c40788210ece0fec4eb8c931bda20c433988ea911f01945238821111e129c48a90af168d291e3379092894f20848639077094d223e0328821111e1a340049097101e28b455690a88013171c41084a70ece171c41084a70011223e2e38821107e129c862909690fb171419f88028daf20246e740898cc6022233ecb930d8e2e12032c06513f632f457f8fa1173101960328b7c8a230cf4274c6e91005033619e8bfa811305a431c40878c7214f431f40659732033403285c715122b145228aff010e2b941da84e91fb62d8c623808889d32b944108aff148e20fc20c8c1d15ca20845638a4710761ec441f84190b8e18c42db808916c6202409290a314e60e5c3408643171e1ffc7aa87b3172902261d18ac51512208441f841b083a20ec4078c1713ae27544ef8ccb0d6a262c288867d03d222b444790ad10ed021e57f83a3148a2b1454480cd00ca171c6ae8c1713ae27744ef8ccb1276262c6b484e901122dc443e86d7010e2d8a43ec821107620fc0268fcb10f9022657f83a31aba275c6658d6913be262c4ee893b194a305c410883f083610741938bbb16c6332c6648aff074629145628a891076171c0448b8f1a063f945c38e33203e4082044c5b715fe0e8c5228a47158a2a243d885c71ea62e5480c8089170e407c8074bbb95fe0e8c6ae89d7199635a42e389df1316305c318867d13aa1ad44ee893b194a33244108a45158a2a2441f841b083a20ec1938f4f0746332c6b48cc9158e29145238ac515121ec420e8821064e201c5dd8b950f72022486c8b870e861b6439b84a50bfe04cc7fc8dfe9777201c2db86e110060cfc19e8a6b0a5e19443408f5489d32bfc066806517761aa4043c5b516e20e8c6ae89d7199635a44ef898b1992305c5228ac51512208441f841b083a021c5c78d031fca43645c38bcf0a6e3f2c5a0861f092e34ba043c3a31aba275c6658d6913be262c6648c17148a2b14544882110761ec441f841d09d22e543dc808921b22e1c5e786d9010e3f2c5a044e9904220242da83a31aba275c6658d6913ba24ec6528c17148a) (ReplayFast.packedGroup 6 0x44ee3a18d2aa273004c00a801713a144de3cc90050a8e20ba89ac0bd02d9440e8818a76a267203c898cda90bf944be1ac8ff4a25b16dc2f6512b8d1a207c41f8639083205941f6512981da28340138dbd0ba606742a39127880e21544865103802e0054009866f220616dc4e95125a1de285a891c56f2243112c28b511f9bde0fb288ec6932111446e5198017002a004c5238ded13a6446632d8a771cff16dc73f511790aa243420251158c3a187c26a51139e52286a888c40907d5443e00b80150026196c3288a769ddb208420e8eeca21b06740cc8da0a2170fec4f4510584c2109c1c950ed802e005400989d11466005c00a8013139a202c8828a4b102a275c64988330676287c1fd90eca1f3205481b883b107e20545068a05004e20e417d8e6521f21aea884c52d0149441e15b8784a20b2004881c017002a004c32d866f1cfe274a87fcc9321fe20ba880c7c520e143fe635895b0dde173a87ec35f0dea175a87dc59303ce1b0287cc1bd119543de3e58738a1df00c401a90ee9b2f089c6cb880ca1eb07740eb83eea1e73fb445f822aa1e31b243658844a0bb089c82e835e98db089c23e8c1306be1fbc6365015806600c480a50ef86460a5a876c33314350e1e1c38740a1d7160432c50e98e4a045c7e850e788fe439623b8bc6a1c7247c4f350e18afe195a86fc033006207bc09081589b2308a46c84f858d6a247c2fe85fb06560ca422485711f091ea63d487a700f9437608383728f5f01e403b87ae9c8f391c39250d388ce15e426c50cf896a12dc5d94fb38b463eca863c17b0cad431622e84d8a1770fb416d83f2a16f0bc40ff82a2a16b090438950af8d861ff480f86f6a15b265c47890a98df242863f8835aa12f14ec2404f4f9e9e1bda849c2410f521e9c1b88375035e01f2846cab3003600644e7508b8d960ca44904bc584422f1272cc6e11cb1421e20090858f3620c283fc6cb0652256a83ec041179e41e283dc3bb19b941e62b881cb176141de2d584a90bf941d677987ed1dd54196070832b06b932a62f485eb036632a2607cf67181d3d2e3ff8f4aa09f124c5475043803600740224767895212b43b350278d36340a812c7c50e71408601980370bdd407e23685e4a033126470948f5815e02a447a500f86223ee2806c5a30c71401e067810a9fff09647f7c31104ed2fde0768d5d17ee0d72163c1f9058e0a927f2c1fd045933be2d08cef0bf53f5e07681429fa7208448389fb07a21d7c41e4fc593ce246c31b4909921227ca7ddcc730fe93e7e2d08aee9eff13cc22e849c910322043514f618daa2132636cc6d0ba53d4e23680df0ba53d3e5f2891c9e0300ec01f8a79044e09ea770d04b044e2ad2708c041007a17f26ffc27f1b9b09ec175831099e701b44a943f9864e0fe48434cdb916607aa617c4b114e71c843f785f894c719d44e2c3ff1065238619e8c2e9097249c4374485931239947e48d62845f217c4b1902b026636820c5cdcd03722c644108b0d15d22c540c5822f0d0e1a3434b86950d222c2c58485bd090a2c1440589d518ca20f440589d518ca277449d8ca513ae324c3488b090d1a2c2c34a86970d0e208454c8a5d1432212c3d987bf176221dc4ae88e1138a298c5678fdb160e19bc419882f07fa0ffc7704a63874e01347b1827d0e3e13ac27685410d6220cc41783fd0dea1e72425c8090b7a2a6452e8b11109629cc567484b874e013442582ef05f209f2425c87710f6238462189c51f71121658a8821161a42dc4eb89d51926319441e87b110422a6452e8a1915d2212c58887b30f7e2c4c2428b070cde20cc41783fd07fe3b841d38fd2890b202430f8e1d0c2e1304262812b025a26d47f882670636109c15a830c845f062c41090d3107d062e58a88211532297454d8a19161a2ba420e841b090a1a1c34686950d2220e458590d910ee21ec58485bd118223846218809216e275c4ee89d513be31ac6498ca517e6330c6798acf00ae0e9c0c58b05009a27147b18fb904fa355c53186c5045e0ff416a883094c7013439084a5095618747e88113065e050c060891e938b0c4416883fd1061062e57483a710122a6452e8a1910962c446ab818b160e19bc7ff906a8317187c70e84a50e421b143668b0f16261d3c3d0818a9097202454d87490992278c6c9861d025626d2242c41b083a106458a88211532297454d8a1914362c34574884b09b6016c40589d713aa277c65e8c9318ca262c732909b10763f2432d866f0cc21ec45838b0b0b6e12145678f87076a0b141fe90a310622c243c687970f362c4c58786db0f0a27dc3898f5b0e8604140f88e10890b208450c8a991016277c4c58a5d197a39944ea8c6513ae324c84d8661161619bc583865b1f9220ec35a89dd12763294665841d009a3de453190d9138a3e94584892507fa12c441885f909d61e6c2d584849097208457490b713aa319441d8b050836107458a88211532297450c8b0d10960e9c567880b13ae277c65e8c931316399484d865b0ce619bc3308f87160e2c2c1fe86250b6e20c484e879b161d2716410880b13ae277c65e8c931316399484d86731389212e582841b083a106458a8a9914ba2c3440689d713ba27546498ca50d6a212c56783b519b61ef443b887b10ca238444980511bfe3a5e13e827b059a0c426ffcacf049e1c7c1c981250232)) (q (ReplayFast.packedGroup 6 0x45ec5194a1f94460b245138017002a004c4e68a1f202a264451980371026275c00b8015002627446498c6b1fd228dc8768033002e005400980350cde45d4818836f01da26d250fc2c921da287c1cb8f31824a18ba73fc3092299287e7f48a371446289c23e8017002a004c4e680750842109c2148185014a274401b881313ae33247f48017002a004c7988ca312ee168c26fc6651c510b2601b84df002e005400989cd1026275c6499173136a0b2473f8421143e446c4e84e7f802e004c00a919321da01d41cb812d03e627445258017002a004c40a8deb07ea44644194deb8fca1112164d173006e005c00a8013139a204c4ea8c6521da37ac164811321be0e5a164cdeb002e005400989cd145645cc4da80371026277c4c589d50d6a275c6658c93197a288c52590770262171c01b8fe9146e28345028017002a009c00989d1102a421c51986911de617ec2428fc910aa1fcc2d68845111a08841644deb802e005400989cd145600dc40989d50d6a275c64990ed132244948108113025e0e2c0e98deb13a2292c8b8881512ee39fc32d911e9bd70054009801722e626d450f8a4b002e0054009882122e225dc73f89d10cb637aa8b8c5a9230d408600b8015002627348b989b50b8e00dc40989d518ca275c6658c931fd228dc8768a0d004e32b41cb8a1f083235a45258e61104233844e8908707f620cc810910aa24b43b40098395073210a40974c6d844e31b43f88c1289bf290c89290ed006600d48b88a23006e3fa451b881313aa1ad44ee893b194a275c6658c931992005c00a8013044e46348c8847d08f6274c26f86f90fd2465451fd08713a1137e7f48a37044e0d1400b801500261e3426f8a3f0f1e27428cbc7b31cbd137e0098017002a3fa451b8a2308fa274c13890ed232e263c8cc8395049e3a4c26f827aa33310840c58a1ea32f288c00b87c50dc2396439c824f04ee09ec187804d1d42464c50951959fd228dc5068a05002e005401380130fde1fc436586c50d8e0d6c1af8a3b138e066472c8d63094a211407080bb142617f401291938c4240528c8cfe9146e089c00b80150026401437d8c530f1a1b0c3638a3b138e1f1472c8739094a093c2728277231f162c18787e6a31b11c436486faa3172814013832b065221128c4c24f1d2531760898c5ca30f1a642fd5185999a16528c1c7eb105238a28c0c4ab09d545fe0898419072d40863cc90b29cc3207c34c883e9be300dc4094a178b521a242fd4037802e00540098df113a627341cf9173136a0e9450983a3142e3fa451b8031006a45fc4c786c5101627745f98323051a093c39280370c4a188451184b1145500de7f48a37002e00540098df113a627348bf898f101627745f9839f22e626d41d18a170d8a00c401a83a514260c8c146824f0e4a12944ef898b146600dc0198163202a40840f08a2b0cb612c43608e61138145fe1cf8017002a004c4e69173136a0e8c50b83a5142643b47548cd921bd37c66f889ed22fb32f48bcc80b148537c66f88a42a1bf292c2108a1f104228cc00a8013002e26d486f81b8a2ef19bc6d25173a1da3ca26f8c80b13ae28cc6f88a1313aa31948bc9177002e0054009917313a145de1cf80150026005c01a90ed00660dbc4da83a3142e31ac86f91770fe60d2c2e8917b8cde274286fd0df21da01d400b801500261064210842714960614052883f19c220f4346802512ee20240928ca3073228fc13287b3131d45e600b8015002645d44e851779fd228dc00b8013002a43b4754898f0d8a45e44049176a2f33fa451b90ed002e00540098ea9072e263c09286c522ef28ac2d0895aa2eb0fd4337883322e720545254df1873e43b40198017002a004c01a83a514360dbc4e883f5081219bc6f88a1ea2e30dd450d516f8e960994149516d8b4217f28b5c6510b0e1e0a8b4c1bd037e20fa8b3c3b522cb04946565163860e09ba7f4cfe9148544f6184826e9fd300dc01a8fe922794586127839ca2b70cac4ad511384de0e7280dc81710653fa600b80150026456c4c09113006e00d48b089b5101a275c4ee89d513be2fcc6328cc322c6355c80d86c30fee1b6c3908723147e3fa438c874f144612ac25791650832397c5255165849e0054009801722c226d48768a0d140a009c1ca839d076a044c4c8804d028605140708fd103ca28ca7f4c8791926005c00a80130f1a274440b882f13d20fec3b48401080615ac2288fe8a037005c00a801322b626048899161136a20344ee8bf322c6355c4eb8879192600dc01a87170e2a406c3c6874f147e274451186cd102e20bc4f483fb0e421c8c3b48401080612ac2578fe98a7a3fa28b1c037006a458c38b87dd0e29458e36d8a3f0f66292a8b0d0ed006600d48afc3ad06e9444e876839f0746444a8aec1cb11a5456e1d9875121dd3fa643c8a0d140a009c4378d6311ae24fc85b87730a2e21341958fe8a2b3152c35c51578aca16522b3c6c10ace164a80dc037006a406a4e5c81713954556332881910653e767ce80f0a2a7168c33285d0a1a318848685151856e0fca8a7c5710e4145361808784a2970adc3c55099844642628a4c69f095a17e28a3cda91a954516364884ca20728cc00b80150026440a82ec0ed20b9450e49c8830a2831f3418087389e6328dc00b8015002628fc3c78f30a27f1ee443b513d9476) (ReplayFast.packedGroup 6 0x1c540d7855d22f70b9403e4f9b85f61a4483385a1038e3e6c2fc51798ff60fb41f981b305b601f2874cc150d6a29cc2fc85ff0f7a1fbc2d585ad21d129ce60a86b514e507f616a835100da358c4ad89bb0de207f43ce86d3108945d64ab89fea2e71b7c38b514d8b8a1a9c0bf8652a273170432b865101a2180c2f351298abe06cc03e4fe78b5e3f9a892c33521b9447e4ac881f0c6e403441f856f038602f40c682fb10e221ec5d888a5109a41a40b6832d12b5446e40f868d1016275c4ea89df1c4238a44ac8c65131611fc23e900d107e40dc35c81c305f62f0a7bec63f0c6e070c0c88f7ca233428437d510f8e96098c39c4d838f32360a884c3fb0802244620f89111ac5440e7e486b90d76163c0ca88caa1f300bc01686fea1df01b44dd879ca1db1bc485050e18b6e438469d50df9526006c00e80191321434e33886baa14714348698508a12713fc69840d586ea03547484a0584522812319c4490c65303e04a8093012e167c2db85f90d122aba009c013181d410e00990428f53004c3d4504d8026424a654c013195140e600990a2a043004c81c49a58026269280ac01320993d6e0098f5a9eaf004c7ab4f6980263da204dc01301353c9e0098f269eab004c7aa4a578026295a04cc013013101160098044813b004c04e40478026011a7a1c0131e850126009804894d7004c53548d580262352757c0131d5d3bfe0098efe9d23004c7484c0d8026303203ec01300f92f560098bd49fd306cc0d383ee9f0b157424e4f29903e1a6441d4f1b8c4a056a73fc1a5030937c616c82ba9b9b06b40f94c6f8dc2201c3a04bc5900a1d02525c6910d71290e23f8477178928ae3628a37145628fc5214a2b982227945154a439fa22ec413b82d1179d28fe12990470e4528ee08b85fb037e050251bc2251457087c5e34a1b8766108478d4a1384420ca41af4a0d87660e4a4f5cc850ba500de0768a3e806304b41cb402793d63062009c03100260ed450940178dc21f4488340138062004c1d68a1a802b20c43f486f88027009c8be89ed1fd228dc1148037002e005400989cd13a2281684384011d3502960e9812e806b1d2c67140278026005c00a8fe9146e00d451d8807006200dc5068a05004e0ecc4e68981044e204c4eb89dd13aa33246498ccb194a02941b1835b1d3603a43f887f30df21bec2a48d63231646344e091391af6271c37087c50e9241c439c8a2b049e3e1409a827a814b00dc00b8015002600c44e68fe9146e0ecc4c0881313ba32944eb8ccb1992089c5218a0d004e02941af80e901c2292c3f786f90df615242268a77979e21bc4718927090201346e68f62949744e401b8017002a004c01889cd1fd228dc1d989811026275c4ac8ccb19263324113803514762834502802714b625ec2108a4b0df21fa436586c9226e2f1a525c013002e00547f48a3714b625ec1fa90ed0f1a20b43c7882b138e0fb41f587c50dc2059415b87830a1e18f44bb8181221102961fa8037002e00540098031139a3fa451b83b31302204c4eb89591992089c01a8a3b100e43b450680270fda1fc43f983270df21bec4bd8549084244e4416878f0806271c1f683eb1ac61f143708165056e462c8c6844b138218f47a48977098e06040524a439fd228dc0188037002e005400980ed076627344c082271026275c6648c6b19960d7c1b187f10fe60c9c37c85d105ae20b48944a3f88fa31bc6364a338962289e2d486890bf1288e26a861c909711f48094075809a460201ac71b006243b403a8017002a004c1d683b3139a202c4eb8c93109600945258a27006a062c4bd84211446061c1f689d107ea29dc4194a23901243b400a809f025a444a1b7c69d107d00d689c8013002e005401883ad136a0ecc4c08fe9146e273440589d7199600dc52d897b08421b146cb878f138e33244ee8bf31096009452583b51322089c6498a2706de16f4629854913be262c4ea8c65197a43b421c8a3307d60fb415b8181014a158c352852d006a443c34b90f89097292c7f48a37002e00540098031139a202c4ea8c65075a26d41da89910766260411386c5006e365c4eb8a270592288c6648c530a92277c66186b513ba2fcc6658c93141a009c01a836f022e45a475385ff2056050425a848101d2212a513c017002a004c40a89d094471a4451940359fd228dc00b80150026273436289b51302365c5068a0503160dbc01a8723107a287e12988d286df3fa451b8017002a004c51f4035941a28143df8bb112ba1ecc7f48a37044e314c2a480271fc61e7c019c40301d20d8a018c017002600540198807131e3fa451b89cd1016277c4c589d518ca275c6498cc9197a43b479489b5101228ac5258037006227445199103130220543489087226e43e2018cfe9146e00c401a836f0646288c14684b123110b2634f8d028067292c164803306df1d548774033802e0054009803313010bbe73f826e806700cc4ee9178806744e401b90ed002e00540098a1f12f610841ca824f139a37c44eb89d51926319401989b505de28ca019d0ed006600d4204836e85df3fa451b8ca517ca20545068027044e44dc8438ef304ee21cc473831105de0bb478e4a1f948644e47f48a37006e203c4eb8ccb14b645cc50d42c9806e3fa451b8017002a004c51189cd1026275c63582c9144e11f450f8a2b1b4a))) (q (q (ReplayFast.packedGroup 6 0x1ba44ba8ac3026a2aac34387fd0fee02dc05a8ab31ebe38fc2f285e901a2033c32b8c270eee1df427987e69c7f1b8455d86db156e1b9c374897501722b0c40a86c3149e02dc05880a7141601cc5538ddf101619bc282850d13ae27744ea89df197a12943aa8cc918d62fcc632898b1cca1c843928a971a0620fc35d87bf04a243540de84728c0702dc05886dd0e9e1c1c283850d0c063d02679ccf30b2538de4a68592906f1b9c37489750ffe1ff404a8093012e20bc41b881910360fd45578a9f0306397432b4e2b8d0e1a248d34dfd97e627f46c54ddf88c612826a2c1830cad33066e1883c987319bc607c47d1a8a1bdc3f58be513de20ba3b3c463093917d61938dde8bcf037c6dd45db8ca62aba254c0b5016209941db829483f71d1461c41358bb62aec09a874303f50cc61948ff883f739a40fd85f50b5616b43f987ef0b3e176c55d8135156e202c4ea8c6510d6303c71589d719922a8c63589dd12761ad41988aa7234220fc41d82fb038e332c04a8093012e1d9c7f884a90ad21394236874b0bce2a5c06f8e488953293c0538a0b176221ec42488930442046437d83a508da284c06f85e683f7176c55d8ab7101627546328c0f1c56275c0fd8aa31cd21ad48d0883f10760bec3d881c71996293c05380950126282c04b91490bf221ec25284a9100e1d9c3a08ff104ca41fc54b884d0746089c05d832b06bd1d9e2ed8abb101627546328c0f1cd2468441f84190226201c6464331822611f471f8a9b2342201c41f8419191907ee73481131c562a8c2ed8abb149e029c50580730d861ff437086d90dc6300455f8ab710d6127405c881d181e17944058aa713ae27542d0847d199231ac63286b50bf2256c71f86fb107e12a40fd876710a20cc209ace69022638ac55185db157602dc05a80731bfa203c4eb89d51992319409a86c30ffa1b8436c86e3157e2adc435849d103a303c2f2883b154e1ec480f8d54826b38ac55185db157639a40898dfd101e275463286b513ba24ec65289d718d617c404b8f2d156e21ac6078135154e468441d87b11c6e134c2dc8cc0a343205456341358226293c05980b1014e282c2d0847d0bf2173c2e984a50952037c0cd90a702b62a4c09a84ef100e150c39e824f04ca2a5c51b827a9e5b38ac2ed8abb1cd2044c6fe880f13aa319435a8ac7102a4684607883b0f623cb455385a11d8e17e2796d1a90b723cb28d4c5f1012e134c71b51a1958e20542ed8abb1cd2044c6fe880f13aa31944eb8c93016e02d432d882f0f1a303c6d3883a9da311b43884e3f816602c42d085d301be03b471f4dfd816602c46fe4e699cd22a9c40585a113aa1ad460785fa99f311b467c882e9cd339a471585db1576303c8d285fb0bfe1fac2cf87ef0b5a129440589d51bea31943d8883f1da2201c1328737152e1b648d04ed18f623b4439fc7f70e7d46964aa89df101539a62ed8abb0e8638ac2ed8abb181e202c4ea86b50bfe17ec81587eb0b3e1fbc2d68aa71cd246862ed8abb10162754632886b181e20fc4eb8cc923421792724c3a31c9146865518ab7149e029c505807308da127437d8463044e087c54d8767153e0cd478dc807100538ae2ed8abb0e92176c7158c0f156e2aec05b80b5016201cc285850d094a117423684a11e36203c4eb89d51992319435a85f90fd61fbc41d87b10dee407e3c687e69e3702d405980b1012a024c04b839f1b3a2a4c0b08163019e041c4ba826b1fe20a541d18a969c57176c55d80b7016602c43a28c390a16143455384a508da168478d896d12aa31ac4ef85d3101e037c1cf8d9d1c553c6e2d08c0f0bf137f61cf81611b3a2a4a2edc0b70162303c40589dd13aa2fcc35a85db1c0a2a8c6fe8aa70b4217e4252874f0a15381635a8c65149e02dc05a80a7141612c46a585ff14e61fac3f785ad0b561ec43d987bd107e1c9455f81c70f423f4470287e68bb72adc2ed865b1566468c5634dfd8e3617c43a78e44981f1a4455945db95661a4455b8ab31016275435a89dd17e6275c6358cc90be2025c04986af234a2a4c8d4901f016602c42cf8c0f1a9617ec6fe8aa30226176c78d501f8d8a407c37d91a115661b1438d85f10442089c54b91af09622a8c3aa8e44a35f1ad46328a4f014e282c2fc85ff0e4a29cc3f585ad0b560be43de8ce1109a46b60e3887aa34b2adc40589d50d6a275c63585f10126025c55986af2352469480f880b13be262c4ea8c6513ae332465e86c5149e029c50586f70df60b5456388151b1639943cc82c919c21efc0368bcf12a62ec40e391691d4e46ae2c986bea3530254049809700e62a9c2d085f91bfa11b42508d3f0b9e118432e91a78ca22aba8d2c80b13aa1ad46328a4f014e02540498a0b012e167c2dd85b70b72303c2fd8975155e045c08a81f51cc2388417d90cea3471a4440a8a4f014e282c40589d713aa277c65e8c9318ca262c7328e711b160b24670879b0f321efc88e88caa3432a6c8cfc1070bd1467637d87f106bd431628590c50a19466e2368dfc9acb35947494ead816a02cc75647a78f4e123c3c1858508d54666210919503462efa8cac3ad06e534965d48d24a32720cc4f68963197a24842e8834b101d46461cc9163072d462e010810ca3130ae43c4517b86ea0dc40d7917aa30f0cd41b89181881e104403e517d866e1b7c1ba83710e26) (ReplayFast.packedGroup 6 0x324c54d85cf106e300437586db0bb614cc8d346eb83fa2a9c600846d016e02c455b847d1cba2a8c73e86ea980311b405b80b10dba11a455b850508fa2a8a427cac318fa1fdc30181fd0ffa184c23486170c562a4c55985e9154e19bc04a8093012e31ac649883712ea035c3298aaf1032168c2ed882f1ab22adc3c78a9b1cba2afa315c603016607f455987fd0bd22a9c3378ac30fee02c40b1815b073e044c08e8c011576203c4eb8c930c562aac309846912ea20de36f86e91cea2ada315cac3101e275c63585a12266466c6d241fd8c062b0c3fe80950126025c03981fd0db61b7436f853312ea19445578837155618ac549884f154e03ec2f68d6b133e1f4a427ca930b521b7436f897501721b6c55f881715861b6455d80a7141619944278d6b101e36ec4eb8c6b1926272c6d29155105e1524886834f0f2e3e726b5c0b301620e7c6b3c11d02b1213e3328ac30d860254049809701be03e48a98dbb1fe2257c8c98347123d18ae41b81fd0dba1b7c4ba8ac30ffe02d40588131109e0e7c1d283a715362a5c120829706ea1d4c080862a909f024c04a80970ffa180c03981fd0db61b742998651155e20dc55585a915861b6455d86df12ea01c415e8abf0ffe203c2ed89d713ba2a9c4e58bf30fa617b406881011fe20c9c54f842107e51f4e36c8abb0d86125c55184b10e421ec43e948378126025404b87fd0c0601cc0fe86db0dba14cc3288aaf157e205c56186d90dbe25d403882bd0ffe1fdc7248a93106e203c2ed89d7154e324c30f8ab309aa198430e8833019e035c1fa85ed07e21c2454f83771bda3fc241bc6dd0dbe25d436c8ac30ffa1fdc05a80b1012e0e7c1d283a715362a5c09582410c3a0a5c3a984d48bb7168c33286db157e205c56186d915761ffc36180b7016a203c6dd89d713ba037c0768c6b19262fcc54d85cf22aa20bc2a483f505ae1e341bb870504821f9c54b87b11aae1c842248d6a83fb180c5618095012601c404b8ab7109e1b8437486e7157625d440580b913ae31ac6498ccb0bb60e7c7a08ff10496359c7af8aa7106e07f45558e49152603b48a98aaf1e5a2a7c19383fb06b939263fe87f70c46047c51141fd9586202c4eb8c93140a332c6358ff901da07f241bc6770f3220da0fecac31016275c6358ccb192628147fc80ef0b4227746528a4f014e282c0fe847d08ee290c7249059152d07f60778cc915861b0c52780a714161bdc37d918303f93fe62d08a4f014e282c5098da10ba619e433b90e49ebf025c04a80931e823fc4038884f0dd2092c6b38ac3156e1b8455d880b13ae324c2ed839f140a275435a8ccb0dce25d405c86030ffa17b406f80d1019e055c5098d3b15262abc7fc8aab1ebe1e6433488369ff31b9c37087fd0fee44527afcccb192616a47af85f90d322b2a7afca4f014e282c25a88451ac641d45594d67956e2b0c42786e11576202c4ee8bf313ae332436180b7016a02c4039846d0ece1bdc37d84ff0f1a089c54b8d670fcd3d064278e5d8dce1ba44ba8ac31016275c6358e5d0bb61ffc03883b9048e10e41bb4f2d8ffa2faa724cac3101627745f989d719921b0c05b80b501623664609878d1e59176e55b8ac30dc22aec40589dd17e6275c6358cc90dce1ba44ba87ff0ffa1b0c05b80b5016239242ed8e5d06ea086c6cc86fb0f1a11b42f68aa718263cb655187550a0e368c3f34e5d8c061ff404a8093012e037c06881010ca62a9c8a98aae8bb7180c3ff87fd012a024c04b8a5314a22a9c06f80d122a6176a724cab715861b8455d880b13ba2fcc65289d7199633244f086e70dd225d405c87590c061ffc3fe87f70d8602540498071012e3fc41258e490f321e6c72e8a9704de0e8c52d82270df628fc2368efb110a11dc55385ed019e0e62442ca0b014e21bc527888504a2213277dcccb1926100c1b18e9b1df5221652780a7141621bc6b1884d11ae0ca415388849cbb2aec4ba87fd0fee1b0c05a80b1012e0a5c1468755049e2a8c26a872509622aac095861c9c932b0c3708abb101627745f989d71926332437386e912ea02e430187fd0d86293c05a80b1014e02540498a0b012e20dc6cc86f71b9608a4110846d0a8e2a5c146824f0e4a11244228d630cf219ac5538aaf1c8717b40688652909f2adc56186c3109d180e56186c3159620547218ab70c061b84427cabf109e1e3c6cc460395862b2c40a86031c862adc34380b7016a024c04b8abb1016275c4ea8cc91926319441d883f1a061ec43d98419157e39243f386af0c0e39743ab8e698ffe1fdc1d983969cbb02d45618acb102a180c7218ab7157602dc343880b13aa319441d87b113ae3324649883f1a061ecc55f8e49012e024c35786070fce1ba420c87ff0fee02543aa91129c93106440a87ff0d86293c0538a0b0f1a1de473888310dee1be41fa819d05a6151c1f58fa5153d390e5618acb0d0e390c70f46038c062a8c5618acb026a2aac40a86870ffa1fdc36180970efa275c4ea8cc918ca20ec3d887d30bca2a9c7218ab71aaa1e3c55f86e10dd21b9c26a897502561862721c6d90db6390a3e9c0b7016a01cc3b387030e0e1f9a3bec80b1585180e3be80b7016a025404b8e49156e1b643a786030fa53926559877d157e2b0c565878f1c9242bc553880b0cde38b44eb4e499a422b0a71fc6370eba20ea3becacb0dce)) (q (ReplayFast.packedGroup 6 0x21d454983a515661df44ef898b13aa31944eb8c93014e282c54f8ac7102a3bcc5028d5f011a023c65d90370ce624426c2c917083d357e5618097012a024c6db8ff1156621d454983a50efa275c6498ac7140a2054779827113be262c66189d518ca27745f98ccb149e029c5058d5f0f3201b44398bcf12a623341d9842106762fec75483f5157643b46b28bb103ca1a5c35f883f0b26138e85e84e309c218ac392822104ad35963df8f1d05ee470a6afc815074a27a41fa8bfb816a02cc1d98d5e90eb21d45fd8aab154e1df44eb8c6b156602cc05883b51b8204940ac862301be2a8c23e85d70cde2b1a2fac3250bea43325fdcaa70efa275435a8c65012e02540498db71fe22acc34885a120564684670883b19622fec0e382fb064e466a5fdc5a115661a443be89d50d6a31944eb8a4f014e338441d895b0d8a1b1c7cd48758efa275435a89dd17e6025c04a80931b6e3fc45618ab30dda02d405880711c7618843128aab15461a4460b8d6517f60e7c1d18a9710ea378c0fa86cb049636141468abb049e361a43ac6b500e216b48538d411a9621d455d8113100e09946c283990416092a6f1cab31c76188455586910efa275435a86251546305c5278a0b108a2b1c3be89d7192632f404b8095012636dc7f88ab3014e282c40a908709092fee5598097012a024c6db8ff10efa275471d862115561a4435a86251546305c6b285c702620ed45fd4d6595661a4435a8c65149e029c50587ed0fe60cac1948ce1107632c42fd884d05f646b25fdcab30d221df44ea86b513ae332c04b8095012636dc7f886ed016a02cc5fd8d65152e06e41138a9f06b610846f14bfb812e02540498ff1149e01c4505821b04960d6c1af81f503322fea6b2cac3016a02c46c28297051a2aec1278d649c772b0c05980b1026a36fc5554db7958635445618e3b154e2b1c40a8ab303fa293c05380950126282c04b8c931b6e19843398675155e16dc1d68ead06662a7c40589d518ca200c403880915762aac1648ce11f4a0ff484251d788da1bda6dbcc93158e205441983f50efa275463283ad1c762a9c5638815156602d40598095012601bc04b844508320ccc670883f06e62f5c343868d11d604046db8aaf030a194a71dcac319b2475471d4db795862acc40a80950126025c20c8f1d19c220fc3d88aab0d0e1a3455785bd0ca60f9c70a81fd1ce239cc3c68db6a3ab0eb47564e3b80e601bc2e38685158e2acc3378ac3102a02d40598a9f075a47543d8883d0832111471d880aa3ab2acc40a81fd149e02dc05a80a7012a024c50580970efa275c4ef8c93131639c47398a630f1a2afc84d87e70d221a345558aaf0b7a1e148d88f24a3a7086c6cc51d18042042a771cee30b9d473e6f0883ca39b19bc73851cb83fa200a76ec6910b4219bc2fc8edd1ce1472623f8e28a3632acc04a8093012e1a1c3468aaf2362194a8e3c54b0a8a1b028e2c24706e146c629791b0a3871b1439151c18b6e2aba8dfc33b0b7a3d028deccd91e3946ee3c786c71af61be41fa821b06e146e63308e72a36f081c12351b593f6217c81551b3852e0a54103824aa363024c03791b1003e0ae40c251b1812a01c44ba8183057546be23284d4a35302dc05a878d0f1e1f9c3a18ab69c0f202470351a78b521a646a551a3830634ea8cdca4f014e234a8c9c01f0309460e41f9115838e17ea756c4211d59444e2d08e28a1cb19e441950af8cee11e42e75081816602c4037816302c2033c0874f89872e3e241c950758d8a355282cd0ff0905415e08b86a10bf5407e1d98ea89ff315d48404cb18d6a31946584beb8b8a2faa7cec9fb13f2258c6498cf90b9d3d7e67491529caf07f43298803066a395a7a0c80910053cb640a883a9cfb036c72b834112e939d608683769cbb0cd41bb4e498a5e19425d1c7471745379e23088029b6f1e1455f41fd83fa2b1a6c7c47d0c5535ae1ba80cf1d21341e1d28bf701da341a600c1e50d7521ae23484d490b311a426c484f80da1d6482b47d381f20562143c39d050e0e5a315c80b17f21bea301c0b70162125c28341fd83fa18ac3018db68c571c6c36c886a8c0707f47078ab315862f5c2f888590cb61ffc3fe809700e62aec3018ab70db61b7436f8abf0a6625d440b86591b1e034454f862b1016275c4ee8c9317e620cc6f687d307ea2a6c2f58373077618b2315c1fd17ae17c404b8ab31576180c55b86dd09b202dc05884970e9e141a301cac303fa2f5c32d91a31595176e0c183f083fb2b0c69080730ffa07f43158aa70bca180c4278767156e118c23685db0fee1b0c04a8093012e1bec37b878f157e1b843748975019e040430b8ff11c8a089c6f3484f8ffa17942318ac30fee025c36c909d09aa38744058aab13ba2fcc3e9462b8bb6037c3018ac30ffa0254049809700e618ac36d86dd0a661944557883722a518ae559866f0bb6037c561862b0ba220de6358d508c572b0c2ed8603156619bc2e38ab71a3627b43fe80950126025c3f585a3105e2abc3c78653157e397476945db83fa2acc56187ff0ffa1b0c2f48aa70cde18ac54985db073e0e941d38a9b152e0dcc1ba840907ea086c1208a9f156e206c4198e5d13da2afc4cb86eb8f1e1be22edc62b1526180c0fe8ab30ffa17a4553866f15860254049809700e6213c55585a1101e36ec4eb80ed18d6) (q (ReplayFast.packedGroup 6 0x362c41d8e2115562f5c3438aaf0b7a1944329845f1cfa3d02885c2070e7939164fb83ea8beb17d471ac1b9156e07f462287108beb2b0c0dc8ab70e8617d2447c6911c0917d662281b9156e1d442fa8aab157612c426d888f1c4a2b2a718ce9b1065389655981b9156e1a4440989dd13aa2fcc702488f952e2aec55581b9156e07f404a839f07462a6c19991d50e2e2a7c11d826f1c4a2b2c09a8627111e2b1a712cab3072a0e6420c811315961a444108dd38bfe30cc67045f583722adc0fe87510e862b0c54b8c450bea0e7c1d183a715362a4c1998809024a386c38b8207232117d62fa8dd31535386e1998809024a0ec41cc4dd383722adc0fe8c450e2e08ec3be880903fa394a2facc4503722adc3a187510be936ce4048125076a3e222fac3451c362a9c5598ac3157620444ef8cc313aa2a5c26d81b9156e07f404a809300e201bc04b8717048a007c011810f09aa36cc2cf85bd155e389432e8abf1b7a1b344118a930bea247a6d9c809016602c46e981251b65374e55384db152618bc076804d1ba5386e2f88bd703722adc0fe807100de16d438b85e50bda0914310810b803e042a622c78d188935ae1998e911ad6007c8c84c4581a62b1a507c2070e29180e3378d471ce1034e5618e1501a62a9c559866f0c05244608990668953206c88541fb90360fec8a140d395862acc04a809300de025c5078ff103f62a4c6ae891113ae27546498c651d8a2abc622810b1136034c2548831210a0fd454f91a307da1a1c20c883f159531160498095012e2acc0fd8a93141e3fc46ae89d719263b1455785b703722adc48881fd0bda17a424b862d188a206c7038a9e988b07ec5498097012a024c5078ff11aba275c6498c45106242141fa8bfb153d359e34a8d0283f731141df81b9156e07ec6228e1b046a25d407d80b30162359a70dcc45077e31140dc8ab7016a02c43a882969c1f041c1de8374941f06e455b8c45048207ec6b9880b13ae324c254883107ea3672254c815159507ee62281b9156e07f40378021092216e40fd85f117ae17942f68621021609043a8871483f716e40dc8ab7092231140fe84a90bca17b40fd8241020e1c543a9862c83f706e455b84910b7212a42f680df0bca2aac01081fb1576311404a809300de025c7f8810b0c4a055c55184b11016275c4ee8c9319962fcc3a881fb157631140dc8ab703fa02d40588715052a086c12787250fd21fc4418908506be0fd46b08a9e895306e455b849103f631140fe84a90ea61c547228625152638c4488c911233627b2488c65b0c0739c456544a99c1e196c0fd81b9156e025c26b8a0f10162afc4eb88171c6907ee56581fb1222180a0fdcacb102a31140dc8ab70e8e0254049809703f6386c7f89145153e421425489ed15862a4c8cdccbd1ab9451619d81fa9c3706e455b8d730922386a842c3fb106136761dc837083f72b2c0fd8c4503722adc3a38d9d15562b0c09a84a90c5936760fe89ac8c072b0c40a8bae83f731140dc8ab70e8e2acc0fe80a7012a024c505809703f6125c30184c91586189438a8e1b094a2aac549821b1fe236746ae89d713aa324c77d8c650d6a2b2c40a86911ce2362c67089e90bfe19cc17d81c72211311654b8ac3188a421455d50a985a60b3c13b5085911e42148a290a8911f2acc0dc8ab703fa20245558acb0d22202c4ee89d517e631947028d8b15461ecc24b888f157d42a60fe908510060254049809706760ccc54f8ff10746442a622cac303722adc0fe8807210a45148548c45067a0ccc24887431f8145164888baea153201c8e5508583722adc04a8093012e205c40c881b157e2abc54f85b7067632227cdc7430e7130e63628c389d5b08241234e3d909a12cc3904e3b8c4a17a2715c47d0436175c06f83789b830ae43c24db798d633247714d5f84ba0e5253bc01f021d27866648ccb2151244655980950126025c337866123822a9a0dcc1b9159521d600f8874910b2aac2d084a5156602540498097155613642fc846708ca38aa43ac2071d211df62e085bf12e911663a5829483731df44ee8ca513ae332c04b8095012636dc7f88ac3014e282c43a8a93074a116454b822703721fbc3f98d970c560d6c1af8dc505ae152422680e914ed06e60dc8abb012e02540498db71fe2116454b8227158621d454983a515661df44eb8c931992293c0538a0b158e20547798a05226e41fc43788850fe20cac6cb884d231a38f455148859416029c5618097012a024c6db8ff1156621d454983a50efa275c6498ac7140a20547798cc908b22a5c89b886f20fe089c6658a4f06be256c070914483732b1c0dc877d13ae332404b8095012636dc7f88459152e372c1138ac318a61524362887515260e9455989df131627745f98c93149e029c50588151de6281483f895b1ac601b4195884512a611248c687210f7a3f8c2c981e50d2e1afa0dcc77d13ae332404b8095012636dc7f88459152e372c1138ac318a615244ee8ca517e621d454983a50d8a28fc0dc8ccb13c21fcc226835b06be0b5c07480e1110a1e3c56344598efa275463289dd17e6275c6498097012a024c6db8ff11566293c0538a0b122220847768dc11abe2b1c22c8de39aca21da6afcabb016a02c46af4dc190422acc05a80b10d2a340c55d8d5f8e9634e2488c097012a024c6db8ff11586) (ReplayFast.packedGroup 6 0x43ba884c6651ce1441623e84e4a1b706645e7497d8d8e35ec3c78e730f761be46c1819d05a621545e7897d17621a5c34e867aa19f1d1439c509782f60fc2842c4c50c25420618f8294a0f31d547b5505d8f662c4a67fc75519fd416e31e8637038a44d2821c24f238540f627f8756a07304a404c502783b2037280cc66f0d222f7c2d0881513f627e44ff896310be324c4c58da51b4217e47388833149611fc0cc84b70f3633ca2cec5770b3927d640a89f49fe7062c5814fdf84c234ca7e8c0c902d93ec611786ba9f33097c14945f788fa17da7c3c26d0e71218e40b88631ce53dbe17083ea9ea7358c46b82a29ea312c43d985f69e9b319448d883f107618dc17d856f1a853cce3638f329e6b12c42fb4e578aa214ca726c5a11c6b438c4174e31964a089c5754e2580ee1a12702c0d70309380e0378019208514e629c8b490cca2d9a5e4c5a504422f226f8cd3f0cb219440d38db58ab61a126c8c26107293636037801b003a00644e84d738a12142c2aa84a09ac307646014d2380aa0a5a67fc05505290c26184809580de025266ac047008a0e72565c345159531161d0905c97ef0e945fb4009868a00223d3c6e70f4d303e3ac8f3497f71e4c6c84847867e211a39fc06f034601f239dc73f0e752f5e40a8f869777100c8844acb84e2062a563c6c5181d28de0168a36948700b45214ac38082433a55bc81b21b52ace0168ff2922b206c48a4aab903a3ec2553c03f1fa11e9e28e87a695470e8c6cb4a9f8156380a54dc5b91edd2a5e51c8fde94c7206c5314a938f564062541c5b5207102264138088949f161c7a64a0b8d9a36324d2c81b210925d63e6910e9223207c813488f808241e2442c805207909a63728268908f202454147d38dd246223bec3b322091846225909684070b2c10146098dba3e622fac30120b507f62be91ae837308246f841358a1215e428640d380de006c00c801d131d02de69180b2816b131c7a440a581ae0292059c06f0032007400d8a6a81632bf41328b8c814f03ec06e409780de335204ac01b134901c6337881313ae31ac649807081272d4c5ce906716c501ce5dd835e80e320cc3f585ce80df2b0c2fa8aa303722adc0388a970ea601bc5538c450c1101be0388a97158e2acc33780a713ae324c0378097012a024c09a8ff11bda2a7c0dc8ab70bea2a8c3a980b501620ecc5fd829707ea086c718406f956619bc04b8095012604d47f880a713ae324c6f68a9f13aa1ad4635807300de171c34281b9156e17d45518753016e02d4058839f074a358414a8a9307ea099484088330c461fac44288470b9d029e069878d156619bc2e381b9156e17d45518753012e025404981351fe2293c05b80b51416203c1cf83a5152642043118aab0b421f9c3d88acb1b16205434889fb1f1a258c1a585d080e338145638ab301a61e343048aa70cde025c04a8093026a3fc41d182710bea2a8c0dc8ab703fa02dc05980b100e201bc38987111b6a0914236801f021e1df44eb8c6b014e2f5c2e780ed1556167c54986230a16056c30888028efb025c04a8093026a3e847f846098bea2a8c0dc8ab703fa33d2053cccb18d6025c04a8093026a3fc45598a4f014e282c2e985d70fe619b43388ff306bd04d62fa8aa303722adc09a823b0e9e2a6a09ac1350bea2a8c0dc8ab712ea122c7124135958604d43048a97074e2a4c1cf80b3016204743e94609826a0e7c2fa8aa303722adc05a80b104821d4c14b413583722adc2fa8aa30e9e04d2300c419107904d656185f5154606e455b860115562b2c09a8e35092e122c55386090c5235cc2d089750776203c11d8c8519fd18265618aa715562acc05980b1026a203c31489d5077603e435a891102b118060dc8ab70bea2a8c0fe8601091635cc7a081b9156e07f430446018bea2a8c0fe80b701621802304c77d0476223a300c50d0a0e182430084c11c992f5e069878d0bea2a8c0dc8ab703fa1c445eb8497154d389662281b9156e17d455181fd1ea138160dc8ab70bea1d3c5514cff83722adc0fe87151ea60dd25ebc1b9156e2acc0fe80d30cde1e347688da4953706e454d8ab6957f007c11d8e9095770d044014a9b83fa223e62287128beb31145658ac3156617d404a8093012e2b1c40a880b13aa31944478abf1d022a6c55d8d8b10762aac343868d155e16f43284abb81a61ec43d991a915752a6e037807317ae1a142ee8134911f2b0c5598acb101627745f989d503722adc67f8abb1536223c5eb4a9b958606e455b8cff15762acc40589df1316275463289dd17e6275c649881501a6389454d85f5149e029c04a80931416025c72b883b1c0a1ec43df8aab228a2abc33091a190661aec16b919ba2d2440a8a2c1fd0b7a2ea44048e4c9caf2acc04a8093012e1a1c348868d15562abc2de88091cad450e34686610d7138967128ac69cfb31ac6d24e2595862b2c40589d518ca0d1473e8009153e450c1a28ac31596002454f8a970746034c3c685f503722adc0fe80b7016a1f9c3a18abb1c4a2aac5eb91450f662afc3c282b90efa381a8a2c81501a61e3455981fd012a024c04b883b1c421a1c55785bd0ca23a048d88784a2872acc0fe80950126025c3d88d8b1c422aac8df8aae9cfb2acc565880b13aa319440a80d30f1a17d40dc8ab703fa02dc05a80950126025c3a887e70f62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2df295dd2bb16b54b2e5bb869116b94b2640e92149d073a0c5c186cd17014b169628b64a58f205440b8b96a58b2dfc8bb8b54a58719bc71452c196c21a445bd52bf99b220fa95ec25d04314aee3488b74a57319bc5ba52b786e20ddc1de810ca56b1b1c31552b38aaa126a958c82721394abe4028618a55b01e400e8019008606b40d381b103664ab44eb8c93255e4ac48bc897aa55b380c3fd880f073e0dcc0ac92aca563196c00c801d012a380c9578ded07260eb44da52af836606c432d8019003a1fec1bf83731fe237b4210897aa55b437c6ae8ff0a55701f42938f54a12f460484b52a983b2074c1f9441780f201ec20b499f933e470a724c5c31c914a9e1dc8378a54b079435d81c902894a8e12987b70e454a861288feea4b7006c92d4459864611625e4cc132106175c5e485cea53f16dc8708e810cad4a769188376a53717b406f905ea5331f1c3e48e02a52f36942e785a316ad48ae03e922724553e661198f98a52b060469d52938ab6489a948c32f123d4a3e3ff837482531704094861ca51b209c945c621233d4a2611e8378a1a3041c86852878db21d1c39c416b82d205aa484c3fb134a24241e95285867a0262941c89f02d94a06092927f876a0e4a842c61f210949f6130839ca4f717b40a785e4a4f31d342618bbca4ef0c5c146527582420e4a939c52f0f0549c62678048a4df0edc02d815a9d3b134474e842b085a1caa92ed25924b949b6184873c97471b645d1526b8dca1d043e587cd003531360968c4ca4a71344214842724a549a62678740a4cf0ecc30d526584ca0ecc3a59260a4c730ec095923ca4c3358480f525f8a1e11aa92ec1dd0b0e0c2c92dc019003a272292cc58703ba0c2c00d52578256170430e52558852025c19983ad084e380c1cc525380364912928c0e3146d493e3e887cf1c0549363e587cd1c05492e461886ea49314bc8ea524786660ebc7545245899e134400c8048a487007400c801b004947e619983af0c351cae8fc80b30e561ff430e524184da408430e451d8a3a16242aa846aa2af13ac8ab84eea47f0ccc1d78d90a47b1b9437180449d233a440868077048d48ee6498ec4998b0e9c0268813198a050a91cc3a7009a309205bc73904da02da91bc57909a548d611d8374a4671f2418c87e6a4630ce419b89c8a45f1e1c3c18217057544fe3dd913ea45b0ed46564e0b8f661b3470551318b4244c4405522b82060dca30dc265100e0e6230ac6150c3548a6332863c8fcb1f943ee82e6a44f1054209807ca44b168c32e8dbaa447093c70d521fa43e194a910c5b71a76487e328817b243b149c03e521b8b8617144c7521987b20f54196832f07fe0ff45e35217846a1c5290ac7b31c8235e2909c23306e13eb639c8fad0e79482624c8de384761c5a413c80b13aa31944ee8bf313ae324c2da8b6516c6482458f85bb0b7200942db8b5710021ff4413820f040e09745788acb16120eb41b88f6707ea104c6f18f5b16b5209e40589d518ca16d45b285b716ae482458f882710021fe49098419191e2d62909c3951a660eb45788acb1611483e15a801aa41348244eb895913aa31942da8b65241e0fd42db8b57103e324c5b188330cc22d62907c5b5241e2d92908c4230035483e2da85b716ae2d8c5ac88010b3e1984895520d881a102c03e4de3903e2aa45368a291af620c44198b5f0f1a1e6c3cc866b0f0a358c3d887c5107a20ec5ae81cb0d36378a602c6c71af61e3c6025209901e0e7c2da85bb0b72009440087f924122c241d18af104ba482a904c39f0b6a16ec2dc802510021fe4904920b88420e52904c39f040e33726a1c83d1976350a903c3e7235d48163e387c9003144a689486e70dd22602894c7830f120c143e38e8698b318c453d8c5880df01bc894517980de45e28bdc06f22f5461e0379186a2fb01bc8be401380de004a3d4c06f0f514136037904c995301bc654502180de408280ac06f20293d6e0378f5a9eaf01bc7ab4f6980de3da27aac06f1ea9006e037801a803301bc00c401d80de007246ac06f11a93a760378e9c9d5f01bc7574eff80de3bfa4f1c06f13c530360378c0c80af01bc02b405980de0162601c06f180501f6037807c97ab01bc5ea520385ae445a900c5a1175547fe2a4886ea3fb08a460882d706b547ee3a487cb098e1cea8fcc06f012a006400e801b00921cea8fbc6c50ded47d603786810cfe01f28f9c3b123c51bae36386eaa3e30b8412551ef876e3ef28f6c6e50dc627328f5c6dd0dbe273246ec06f003a2372563c78f158d47a60378241216a1c542ae917aa3cf1fdc3fc91a8a3cb3124730518180de46028f1c06f002643725cfc10307762e7a8f0c80b13be262c4ea8c6513ae324c34885a10cde362c40a8ef30d7636f481b883f22d20bec54f4fcf8cde39ca743c06f003a3a1a6b0c06f100e0e6439e8d610e713c160ee8f049deb3bd47e786be8b1f12bc2c784eca3bf19fc32b51dda3b617142e189d1102a27228edd1d9173a20645b951d9902a207c5b851d58f121e0c18282baa39701bc00d8019003a25ea8d8c78323621e1a8e0c889112146c637491af86060aea8d6c1b106e546a60378497213a1c4438a8a8b0abe0b8c03e51898afa11942985145804614ac15e4c318e9a30c289ac12b07393d6611a8f58a23719742d1911a9c0b074c702510f85ae) (ReplayFast.packedGroup 6 0x293c00c91cb0832274440d936380324d4a9b0c1c1119546be2db9311083234ec3288f1702ca0614296897b00ee46bc3c289d10f62206c4e480131fe24bcc48289f91e394d761618d250e064c4415f936103ba293c00e935ca6c30b0c6928703057e39249aec74f26b13c5e2e28f1700314d6e0ea80990b8a194a9acd35526b2126a692c427057e0b0c9ae93170b6e4d7c9ad8021003243842c3931b260634929adc427057e0b0c9ae93170b6e4d6c27f8489266e3c9a9adcd2f0cae061403c80770ece4752692cd2526b612729afc5b70ca2194c697931b26054d7669f93091ee229bc9918651149e161c6ef935b80f646c2537cd3f14de007432b84a10ffa4d6603d91d49ee30c2c7b891b0a6a7272434392bf13994d2e6e19196858710841615343939a4afc4e4532597d64cf43284dd1803215fc6a2c5c51a89344e91383391ba10b0e99287430ea2344c24c84971e8e4d0c38682bf08320b0c343801326a220fc4fd8cbd269620249a9534b8832202c9a5535183162cba009c333075a004c1b842c3857e109c16193251a2612642db870d0ca24a7c99e817900fa0c8421882e6986f2e4c59f8b8d15fa2d8457186cd0f6612c461b4fd3a32e2c9c19383fb1fa62692995c5a11c15344e9a193250e1a106468987f9100e20241bf93510e9e4d5432b8165263636043438f472696202c4eb89d5120a319441f8b2f173a4bcc58c4d13a64a1c3499582bf26864d4c9ac86870e061d3c3a887431a26167c2e185c5243600944e489c71c162702689d3550d0e3d1c20c8803064a195c0b2818b2696344c596535986660eb49abc43106e14d4e21386a524b6007400c91cb24aa26d43a88008a6574d0c992870d057e4cac40085c30b8a4d4c4bd89cd13a627440238045136a0fec193839917ee0ed44c8532ba64a1c0c15f932aa6ab153c22f849aa6a74bec1d6854f1b024c6c32a53518ca24d3e2a7845f25d94d369138376a6972e6c5c98b3f16c22e348cb84b12693370c505534791e628429a2c7031ca54d0e0508e81261130fe61f8a1ca657200c329865101b64cf2992c2bf08324c942db932b253e060c99e865126834c2c343933f88da3cca99ece8108be027299dce311605417682e8b10a6732e145c98b99167e3d465b08b8d0f1e3d4299ac3ad14a14cae992841908da4cac7a39334a66f1a94404801d00323d0a99ac6871e674b7441f89fb132e32f479953339012185c70e93319c0604ac2658048a65f1174269532d972a1ecc5c7532ba53e075498d85b70ca2153c22f930309394ca612482e6a5e3319435a883f0fd6207459e92f117154c962109324a64f202c5fc8c0ea64b0afc2138d3f261210642368f47264a29bc99193210ca14c9669f86570caa170c2de85c51e4d4c8e2e185c5013929be00e801914de1282990c68725ba20fc4fd89f9197a324c405931f96a22e145c98b991f9e2dea98ec21b05194c6e068838c9e8f3d1c596882517294c362e185c501354b9679b8b9c857f4c3415f92e5262e4842892c23705cd40f6892919f077a40f2986c2bf25ca4c5c00d930d0e1a025c00d83030dbe0cf410c4d139016275c4ea890518ca20fc5978d1316314c5e0ee81d51a754c369869316a63318ac5c45317813e4b942db801f262e13fc2f4838d253d4c5e04f92e50046007c24e8079030a4a7a986c6e926214b9615f802325ca4c3436f870d262e006c0c081dd0caa3a0429392eca62f0d04183931585660862986d2e5057e34fc98681dd24214c3632a818124214c2e963930aa5cb0afc972874f26194c4e791882116594c4618583030f094c3e4828d12a61b0afc01184a11a7e4c2403c801f030a195432b85bd0d5d4c2e9718b9ca5cb008c24f849b0dbe1c3403c854f25ca4c260ee81d50ca94b9600f801b012e061418186571002086215fc42125ca0afc27f80a10b6e007c870838d0bd14c1e0048b2d15d62c9496f8b28a60b0cf497d8109046e01f21c6c1a303090afe050842101460cf497285b7003e4c1436f870d071a15fc2c38783057d0e362db8f170b6e028405186df067a007c15fd0e1030a01dc15f838ca60b028421092e50046007c24e8079030a43826c3cb651722361c5a1530389fe17a2979c3271a254b9601192e525e6147c97653018b7a202430949eb93d6202a97fc6cd0e454bf65a7921516994bee91392f9875a0dc297bcb1f0b422c7297ac4ff09e6184a979c0a10842028c19e92e50e1a1b7c011801f083211b43a78743093601e403d81850caa195c34386a50b0e167c95592d9057e4b8c41f821913f6093c42f8cbd25ae485459e92f19a962d7a977c80b17254bb63a7849aa5734ae45a552e58842028400f8023094201e40c284a100f601e424f8d3f083211b43a486550cae1a1c2c387fd0b3e4aac96c92e325c94bae74192e6a5d32e0c5ad8b81167212c450552e78df6303c589822715f54b9695f8cfc9e67202c5c98b851e662e62971c815103a2e52970c3bb21b94b7e3c78aa299fb2e4c5c28b8d1732465c67e8c0ea5bb2e6c5ce880b17f23cda852d0a517254b6e5c187b317014b665cd8b9d16aa4b0c5bf52d790162e3296ad2d516314b469688b8ea59f4b3c5ce52d597362c045c492d3844e18aa1c6c803071a0862968ca7d16ee2e345a68b1123c22d72967cb9b16022e2479d8aa316314b365ce8b630d22)) (q (ReplayFast.packedGroup 6 0x62c5958b2515d64cec5818b2707464e3242dc0db057e216c6ef875500f201ec2a793810cae3ce406b801f1cd24752537c3fb07ad216e06d82bf272a1ec43e492050f8e0c2494c801b24b62734537931326be1a1c42d5399873e0e4a9cac0db1b7213cc27f939509264d7c2f493890a5a4e5c9cc87850fee1abc30cc619019e3d0a9ccc5e9271214b49cb938b05560b648e584fd03154e5e374920f0f094e562508d3f00f201ec32886570f061e1c79c80d70fee1ba415d861901461aba9c6d38d10194e4e37482af0f114e460ba817f26f74dec03e538f83a605fc1ce820f01314e365fc8c52a71701f415d80ff01354e263288ecf0cad36e669787570f8a36e29bdd02d01314c865b18b8f1a9b352c5a040db857e11b406d859f0ff220042db85bd0b8a34b4250849f1a7e1d243aa80792642353496e52fd872e0e5402282671c0535363438e831e8e3c9c9b5938d072e0e541278d3d25fa037c9c38b8517262e643c78d4ca64319547028c8d26d53b3e0eb931a90b720ec1c989fb073e216a6e4cc651b91036e9bd82bf01b613fc27987490eaa1a1c236938909264e2c9c68ecf264247cc9b5538da71a2cac1d6818aa71b3a0c983938c9d9f11b49c7932126d6294c7938ecf0726081c1ba85e302123ce494f538f8d4a1a9c4048a87108e380c4708f42a71b3d1c1cf880d13aa319441d83ad20b94e2e23692dca71334b42508d3f0cae01e479c8e0503ae007c54386af014609bc1c9927d875a4daa543c8090c31036e3438f4708da34bc24e849f25ba01e429b91df1e7238140eb80db150e1d2c9c286a526fa202493e4a878eae201c1ce872d150e4daa9c3c80b13d6275c2d08cc916b62d8c6078b5ea70b4ce4741880b13ae27744ea8cbd199224ec63288f5107e20ec96d862b0dee00b416a932d181e2a045948b5f17162de41648e651f494dee9c0875526f54e0e5c48b97173a4b945d68e72a6f74e046f8849308da4c849b59227075a4dec2f18372a70334bc24e855b0ca14dfe1138b16a6fb00640c2537b8ca24d7c0508e80a6f3265c65e8c0f25dd4c86990833d067e273404d809926ce27429bacb8516962d6c95c9112a6bb089c95a42c385860f7e19a83dea66f201430953338b86118c988c33b1e353dc615887889bbf1d443aa849c949f2d7c1f2c69116f10afe21082be87bf0d0412443db866a4d721bfcddf1a590b0e1f283db05cd0afe15f83df0e064dd4988837f00460b0c52781dd00390dfe1ef82bf06fe16dc6ef437f857e424c9ba83df0e064c447b891f506fe077452b8c2d0b0e4cdc35750938bba424a1bfd37507be1c0c38682bf1bbe178c2ee91f526220dfc3a8841903162cb45918b2b15d62cbc5818f23074620344ea8c6519c220f458f87b1085240b4999437f9ca60dfc6c05377965637b458a42c38b86008429782c2a6eb0f7c15f870d0ab64dd420c875109fa312a9bac74307bd4dce5a985a116c54dc63fd833706723d0a9b7c9ed13ce32f4632880b107a2e6a99fcb5322262d8a97dc1b103660dda81ec3af1b01312e7a3818b16522c9c5958aeb165e2c0c3d983a318953dc61ef82bf1bbf1d3c6984d2583162c7497b8e2889fb0ccc97d4433876236021efc2bf207a0f7c0ee86431ee210cc5d48587003910ce81e82bf07be190c7b881dd086647d42f1933f0ab611b424e81dd185a1d543578a4f26421b0c99a818b164a2cac99d862a8867156c6968ddf0046293c00e43dfa07a0afc2ad8f7f07be13f469285e3091210ca616c2af00361ba46164433a3ea16dc3aa84330f921f1c21491cb0036062c9b4c333266910ce788902d26d2109c21991cb086239b40c5536983b2075404c833f01b90f7e2ad83df09454cfe81e82bf0ab63dfc99f81dd0c861a947b8801d1c0620242508c2709394cfe15f855b1efe4cfc27f9300a67f16f42ad84a31a5e1a042ee9368a62f489c1b9503da07a1a1c7a38419267d2f167bf92af0e9249343b38bc4a07b40f49b78489057e16dc21385e30eaa4dac2ad9227262e4c848ca536f857e156c81e83df8b6e34bc1ef849ca6db09943a0536b83162ca45928b2d16564cec6cdc78f1b354da630a8e050cb14d9e00e801b0032271c4c6878f26c734847975321867a0cfc04e5317a62e3a0400c82c2a62f02840ea8e810cb146be4cd8be518e627744058b511b4a2d8281ec41908da3d1c99082bf1a4b34b42e18d3f07bf0084161c659034e07540c242bf88320afc1618d25207a1c0c3869311235e124498b83df1ba202744e8936313910f7e9108d3b05620f7c3c2934f8fb60b9a8d7d03d0e9e46bc0ee8d25058640f43819311057e10649aa936aa35f3494161903d269e46ba9aed18106ed40f69ae93171a4a40f49b48dd105860afc20c936d09124d9c4e4536da62e1064697936ba6ca161c92e801d1b1a4d8e40a9362a6d310ac692503da6ba4c5c2db8d2505860afc2368e4917d6488469d86510136263404e82b107be34bc9b587850d861b843aa88dd13024da43f28be50492277481e8dab13214dae4e4809b013a363420c87b1237a23729b4c6fb04361f929aecd2505860afc20c8d3f261235148d7935d26ca49742c3801d26cf1a1c4e8881526854d963c187870ffa0f9c32b535d86162ea404d51af8ca219543fe83e70f113496692935d09220afc98b82c30e064c443868499235e) (ReplayFast.packedGroup 6 0x4b0e40a8ec187463832639c49f0e86036c3a48d2f06fe1d2c6a28c73100e1b9455d4c7388da266e4e689b5131a26049ae89c6893f16dc7608d3f0ffa3c9476092c30b6e0dfc24f87550b7a167c236930b1d064dd49f2932725d6264c4cd891f18e64f2c9da834d27c14c9e9bf8afea58716dc7608749093d3b063a18ec0a3db21e43b54ec18b8a16dc2cf846d1d82026c04e809925853b062de85b706fe1d3c9aa859f01b611b43e9875126b24f2498592d127a2481440589d713aa31ac63293cb0f6630846c58b45274638a273ac2ad00f9163e15c83f286ff036c15f833506fe163c2ad85e323ea460476083da8b1f036c1bf85b7066a0afc236858f09fe178473a8d2f093a4e046a2807b23da4c9c9ee809b057a44429eec3350dca18143169367866a1024970532780ca3c4c37086050d5d47b619a875723da3a0c993821b04662734315898ca64f4e843ab51ed866a1f4c4e6898d131e1b14315821b274139d63868a2f89320f6a2c7c0db06fe16dc15f846d0bd20424080858f0e8639d469780650e9636e498886e523da026c5174e75866a11b4249918100fa0fac6f282ad05620aa40c089cd145f274404e93668b1f036c1bf85b708da0afc8cf85e90212040406f858f145e153c8ef896b09261d5c2048c98945f0cd48c0807d07d60ab415889cd131a274499389c68b1f16dc19a87030e1a125c24c87511eb6461c8c082c5073e0fac15682b1139a270401c891912e627444e793251322263c4c089c70d0e204c366804d198a205c4ee89df197a24ec5f98cc3090a163c9518a2f028d0dfe1bf8e748c0b16f43028650a7932e645ce8b8f16c62e545a0880b0d9a4f229edc66f169d39d69ee80db093e0afc9ed87551ce94f866078bad1af539d66a284a100f601e49f08e74a7cb4dd437d862b235e2d449f1cb990cde2dea9bad375170d4f8619a8247041244429efcd6511954e1e5c2938716954c5698a801aa7bb1c3406d82bf27b635143a7849b00f239d619a840920f639d29edc3350a9e34fc8c0870d07d637941ed81830e7e0ac4156933c9e57028c79553d984da0e529ebd3a523213a062db9389253e3a04050931aa7ab2eb437b53d3a73e2d329d1d3a716c54e7e9d18b8e986f200432b80651ca9036e06d8743186e424c2ad80db0e1a1c0c236874f0ea234c42f1939f1656062c689934d066e27329cfc65b23ea4e7c2db880910060cf419f8f42a7633c8c419539f858a202c4eb89dd13aa277c649893b18ca262c47a84fd03164d4450e8a6116362cb45918b27163e4c4c4198d8b19c21a443df9345a23a440a610cb3716b22ddc5bc8af518422c327c5c1211c051816302880298972a9c3924c3781b61d0c3a88f8b186e062c6258a61153a2cac5948aeb16462c9c5978b0307461ecc3668fa1273e27740e5869517e64a8c4694c3781b630dc40485bd268930de06d87430ea21d3c7c5870d186e126427e818b16562ca458d8b23164e2cbc58f880b09621a443d993b098431b341d184b1184105361ca814d07394f263d98c5f1a2d30de06d87430e9e30dc7c58f4708da4d5424d807926b24f443438655279206129e8d3cd25ae202c5c993cf967e2d449958b60a79b275c4ea8c6b18ca20ec9e587b3171e2d745a6917716ed4f2e5ca8b5f16f245dc5a753c98b8a19429e3c0951c060e4a9e2c58309a94f0e9138d9ca77f0fd406f8376a7172ca46bc8b2681af035c0224c379f16036c15f80a11d021d3c3a18751186e16dc0324d2597362e5c5c8880b0d9a27745f98d86986f028474091cb09aa3494643846d186d321e2de8c86986f4a1469291cb186d34963fc8064986f4d647478c8d186e062c692937d965a2c8c3378b1ca6b3415496c51cb83b6472a902d2c11735472e0e98654a0ab41545aa4f8b81b61c0c9ac85b722d612643a8870d1f1613f40c5920523961e149cb938b01364df419f8d3b1006037430786aea40b1f2490291cb1d0e4e3e5658ff0a6fb4eb47ad82ab26f93e2e06d870326b216dc24c87430ea21d3c38681b7250a200c40484fd031628745308a9d16562c6c5758b2316062c9c5978b1f10160e8c34884b113aa4e7c87486b50f7e1ef47c58118a6b3036c3a78703057e4d549ac87830f12083c3e3920f042a01943fc938f277e0e728b5c52d22d50c4e18982e6a78301140238a0ca77f076c32a53bd96461a4458f53bb866636729dcc1c302dd099e40087f9073a02541338046a76f0f5c1e982f3054929be40d8a6ea76b2c245839177161930f661e8a18a76712c49d8ca7313a94b0e46e801b211a363496189d284cf20043fc826707394ebe5a68b451a962cc29d6c07702f2026c15d53ab81da27aa9d4cf9315614e9e5ac866f168929ae4f5819b1c5109a6059826914d54e960678044a74719bc5bb53a187720dd29c5c3050a4e4e5c3c282ab27150c163c183050f114e7e9898e0ca73b08c410c539b82fe0262942c33f25094e565d689a4a6f708f41b8485b86e60a2c1bb40db81b6216c3fe85b71a7e3c9242dc46d10b6156c24e8ddf0e924e342ad8ddf01b61f642ad8d2d23ea178c816937b0f0a1ffc99a537b85b213f242dc0db08da216c03285271a7e34bc6ef84ff0e924dec3ed877f271a17a40848101244e01f48928098a6f7036c42d80651a5e1d2427f85271bbe34fc23685e9271a0424080937aa71b))) (q (q (ReplayFast.packedGroup 6 0x4d743488fcc85b70b6c3c44315a41a0fba186c1a10ab60c5434281b3035a424c32282bf08da0c346509378861b0dec849849f26fe06842ad83150d0a06cc0d6807708c6008c32082bf237e0b04186437d837a440a1bdc1a10ab60c54849849f0d0e196c236930b26b24bb41bd84a326ea46bc3a48c0f279a4bba1bdd30b08da122c3a193d0862b4f3c0d091f50d02177424f84890922118c22e86410ab60afc1bd86a726fe0c541be83899012394a1bec46d10122a1c092880306fa0e2402c8f5d178a4e3414682e107050dee84981a1279e127c340855b057e0dea9f0cbad0dd54f2e58a8b9916560fec9e5437b9e8e1224248837b0e964dac913927d1eba4f6e19992e0a79f0afc0d093b58c8a47d49a2c33b21754cfe98592dd27924ce49a28c9710154bb699f8b98a127127c0d0864308c63c9224fc1a1057e036c2ad849f25da128224fc55b0c8a45e4849864123ea4e6485d8343093d4e661a082ad07e54e1619d84f2a6ff1a94353801ca6830cd44014f39a7b62de273fce7f1e5e2c4a73fcf2f200a2bea10bc18b1659068610b845f0b86068432847e597264f3c5c6437b88da4b74343934126724e149e4880b268a275c64993b10a9620c20d0c46d057e085c3f285c308be01942318cd50cae008473f8f3903420dec9bc4ee9900e3ba29bccdeb24fa1d243aa83ad271949f66f593790e9649f29bcc75707070c8c1d9844486f7124424580230042117c2e186571e7201dc16081a100ca39fc236874327ce0074186c31b088a1f64186838306f613ca999cb07044e2bba98fd31f16793d468c083ea8fcb085c22f846319aa170c032865726661f92796c7c1137a12123f2c17b0fca3cb42048463241a121c7a852c384c20c32796c48f24191f9615f846d1e5a1f9496e833507d60a647968e83261611b49618b9917262e345c28c0f0f1e1ecc4c989ab0ed54b0e19a83eb1e5a008c23692c300f6121c24682bd0eae4f9c1808c990d5e386c0f952c3866a4c2c343846d00fa0aa416c801d0d4a4b0c24493cd10154b0e9e187568fcb3cb423187e50eaa3d467a892c2a69f4b6c70f531f969e2e2c5af92d38b42352a961d1bf0d5d44a641685d69ea33a0c985868708da1a9496e93392682202c9e489d713ba27549a28cc917e631949f592e910761bec110905c8fcb3cb4741930b0d0e008c236875704924b3c243848900fa1f94154801d0d4a4de27a1c22715f93cb6236870d0916124424793e700fa007415487e486270aa41894eb1a41a0b9a72dc9fb0d9a268c68b4cd58b8601948b58305003913ce3818802893f3d0c793421789e60afc06d82171ea2396c24f8cd49cb71f4c326858e99ab4c7c3fb87ff1cb6351466a4e5b8ffe193472d44f39ea21a1c10b849f01b60afc27f84f31bbe01e403d854f1a8a01944e68047008a026c4e8809d26ba20344ea8c6518e61fdc69fc7ff073931ce955925b0f623cb227fc3411d6113ce9a78f51042e036c1bf82bf08da13cc36187ff07d60fb47828781030644a44e689b525a62632279cc73269e1d5c27984ff1ea2085c24f80db06fe0afc34392c30c9a34fc1f685e90ff60d0c30c8f26a69f1d4438687031ea2085c24f80db06fe0afc9a7937f06820ae47658218a6ff1a1c961864d19414b0e6a280650f0644a44e689b5139227443d892c2a69f1c0c7a88217093e036c15f931fa63e153c19d931f0c9a0fcc158840d00f94c7e32b83e30f11163e1a0858e9ea3127c328854f1bbe3d4410b80db093e487c15882bf08160fac68783df269d3d4606d8217093e487c15887030f0a1c349a7821701b6127c205921e9e67096c1864217893e036c9cc900300ca1a1c639937f068207d49da82bf08da4c2c10b8755263e0fac159801b0d4a4b7479993c91ea2202c9a293e49ea32e4c59f8f5117094d16741880b13ae27744ea89df199224ec5f98c65131623d4974883b0dee18ac60782fb0f3620b40168a8116be2cf49a28b78a63f085c9da87552616036c24f93992006195c032868718e64dfc0fa82bf08da0fd41f18323263e4f2c9f586a50036096c9f0830ca7d74c7c98593c910164f964eb89dd13aa32f4649893b17e61ad441888f525d21e3c3cd8a81171628f45af8b3d16f23a9c60b8d4b090a031c42253e18f62387a98fcb89172e4f845ce4217a6164ed41bf80db093e4e64801865702f601943438c7326fe0d0474182bf08da1d5c967931f07d63b2c4fb82ad042e4c5403e86a509264de69f29375279a4c9c9bc880b13da2e4c5bd8fcf16a14c7e801865707c60fd474192cf261605ec032834108da102c03e8493263e202474192cf26161a1c9f5531f87ea1a1c00f880304264fac352801b06360c343d8883b13f2324c98f8e0d073e4bf29f5ce8327ca4dd49e6932710164f845c9539981b64dfc1a0849f057e4e629f4c5a115554f7612e8395051608629e5cb9317324f845c253b598e61c0c386937f0e9e036c24f8341057e4f2c801865700ca4ed40bd846d1eb60d049f3931527ba3b2a9f3c68726161a949e8d3d126b14f76343930b06820f8c10c824f237e4f4469253cb86824e669cc93b5855a102c1f553998ca2194c2a7817b00f94dfe639849f01b60afc9928687200635144e6898f138e4d744e487b3103a38329aec045008e4e62639cc730e8636e2975c18107e536e63a4874b1b71) (ReplayFast.packedGroup 6 0x21b441f8c21038e17942f6862101be331456f4d29978e1bb42e385bd1016275c4ee89d513be32f4649893b18ca330c4c5883b107e340c9d482fb20ba1ecc5408a3d172a2cf457d8b791cca3f2461085e50bda188406f8ae1198a013469481c71dea2ec435b8bcf1d9710044194c21907e20ec17d865b23ea20cc35d82c523352f1e6108a41150a2b045c68b5115fa2cfc5cc8b93162a2dec33787b3242a20ec12889fb13f227fc4b189a31926262c84182bf239a3bcc7f584ab0f2e2f1a610c80b13ae27544ef8c9318ca262c41d883f27520bec82e84a10f6629f451c8b8f169a2ddc436939f2111128641f883b05f64ea45408a3d172a2cf45a78b790cde46848e64075a6161d3c3a880db00ea30845cd8b9d1016275c6498ecb1a4a093c2db84a10bca17b4316815724f63cc6210839289430cec2db865b23ea20cc1fa842109420fb4401839d03060c32610c0750b6e1d3c3a880db1e6230847bf929b23ea090c38b86dd0dbe263c4e387b3212647aa94dc5e50bda041c31650938cfe47d41218717230e1b7436f839f138200944e7880d0d224eca610d3c918422e3459f8b9316c22dec3d98e5b9cb6362a610d3c90b6e4c2c40589d713aa277c6498c650d6a262c6108ab914fa28e457c8b8b16224b2c5ae8b7707464bc441d84190f7621b40e3911d0bf6196c3f985e50bda4a6c316815707ea054c6f54c219016275435a8c6513ba2fcc2db90930ca2143c6108abd147a2cf45af8afb16f2338434884b105923a9c6a58c1725a3071c3f785ad1895308640589d710f21b343d987690f2e3082849c80b13be262c4ea8c6513ae324c65e865b23ea20bc1628c21157a2a0451e8b3d16be2de467086912126447416484851f9b1efc43b4c219016275463289dd17e6275c64987b3141635e48cb87951842424c41d82f7155228a45848ef320f93dfe19a85b7003e060c5f581011efe19fc12183da9e631d3c03a8ecb8b6e0dfe8df86dd0dbe0dfc764c80924ae3f32704d0bb23e9269e69d83ef05c247d203ac74f0ea201d44d38409066a10841d69199177e0fac66e83731bd6060c121823b021a052415e83010725269e9e489a717222d545cd8b7f160234945a18b651632415433784210746093c25891331b7a044c93f8ae6934f4f2498592d1134e4bba6dcc7b31c11269e40589d50d6a269c5af8b790d224c7a4d3c80b13aa31944ee8bf313ae31ac3d98a0b1af23084849883b0ae24e8c5548a2915e22d145998b090d2e420c2558aa680eb16f403a893d90120eb4729870519b901d6985874f0ea201d45648a49151a2e445aa8b9717362dfc5808b43173a2c64366880b0cde0e8c4eb89d52076324c7798833105e0fd416b879510de358c19d842107d60a64441884d1fda11bc96c4883843a0ace1948251110501d6985874f0ea218c41598a4115822e345a88afd167e2e645c98b1516f61b343d9866f084236e44d089a717e6324c43c893d131627f477991cd1066465c41d90370f2a1e5c0e58bbb00da0ba417989491b661dcc8908ae300ea145a6dccb93171a0afc6bc84a5049e4c04940862e856716f4985874f0ea2036c1598f30994314a400e42b39016277c4c589d518ca27745f989d71926196c4048e2506761084650883307ea0fb415981831d9132865228ac516fa2d4c5c78b9515fe2d0458b90370f66282c6bc83a3207620ec2558697154d0ace210833b0b7a0fb41f581830c9236e41598ecb1b660e7431781131942184a6dcc2bd0602026c1ce928108d6044c650c4a51942282c6dc4e2580f63892764c6dd0dbe026c76452ef96a22cfc5c98b61240a4caa93ec025235f1a444e750939b163082798c65103fa3cc27e6c7f7061a1872798c8090c3a3cc43094f7f8cb215448c08f519bca0fc418182bc9b7336e45884ca1967a2bec5a78ca1162539166588a96994332845704db995f22cec5a68adf194303b46624a8783062efa250c7f70ff61c5c21082431c890dfe0fe8d0d00910c4e17083ee861b1b7436f8044857f2e345058b928493489c17341a18b8600740c0865881b70dec18681a1057e3d4412480db1b72156c2e1845f0cb2069c0108185039a3f34244874b26d6489c93e424983420c3415f84a10b6e47d4124864921760dfc3ff8a86849312842db830d0cb206041bd81a10ab63d447bf82bf23ea178c65087490e964e040118249241a0c4c00e87cb0fc61622250cf5109413f363a484a2950f0ac45434f518e860dea6d6cb4d22262d7224dcb8d15fa2e146d68b1486f70dec24d84a18342156c25085c3061a37c224dc37b0342156c3a79355061a126c2e18659034e1a12758cb9322262d3a6efd2ff0e4e12c459e4ca187b60cd416c8f50978b2d8c5a08d17171d266e366872486f70dec18681a10bba156c4cd8f7f2601266e1bd8703092246fc06d44638092011430a437f8cb24e6485d834326790dee0d0837b0cb611b41bf845f08c61224792938326164f2499c880b13ae27744ea8c9317e6319473892e90f1e2de45af8691267e33821bfc37b034247d42ad82bf08da036c1bf8ddf241a1c3419d83ed07d6060c156899a8e1b483415884ff0492127a1bdc1a123ea156c15f870d0922036c1bd849e950f47d43c486492689127e1908eb086f712448fa85b70ab60ab4158930b270a45e40c189cd131e00944e389cf1392)) (q (ReplayFast.packedGroup 6 0x1d47a3874f0ea219ec5c68b93167e1ecc4bf8b611bb22fcc4fe92c110750f161fe83ff078a32dc7d2497f875a1a8a33dc80b1e8e1d3c3a889dd13aa2fcc632867b15f22bec57687b3141620ec6ec84a50d0e49ec578467b8e9e3d1c93f89df1316275463289d7120a324c3a8867b16762e2c1d686a316ba25fc3dc87bb13064ec476d854b0f2e1d7c5e3883f07aa1a840c88a96978f1ee451c8a7d15723e9433a8b769307260c965883e93070ffc1fe8a3914fa2ae441c8fa51f922dda4bfd2cb10751a8e19985bd1012394c36e86df0e0a4f5c947467b9e8e49fc4ea8c6513ba2fcc49d89d7120a324c37686310d462af45408a3d167a260c5af84b105922f1c34886a11d664ec476d854b1bbe1efc41c885712a625fc4dd91850f3a13940338ab70cf61fc4197846f1895377e59e83ad1bbd3ace59e8a3d15022af44ee8ca506660fd41fe83ff075a0dc410d82431bbe1efc0488bb111ce2f3c18885371ec648ac5704ddf93aa1ad463289dd17e63c746ef8bcb08323aca4c1c3330b7a202472986dd0dbe271c09583ad23211a8e64986310f661b345058d79232e4a8c41d8041094a15c420e868724f64b649d88edb0a961e5c3518dd90be612d45108aa113960cbc55346a3883a2aa451488571f4a260c33a86a2a5b315c402086cd0f6621e41e183c513961dcc65b85f308a6145c55492d19282436293fc9d518ca27745f98b1b164e2ca43d98a0b1bb220ec2528b1f0d0e49ee2de88091d92394a90ac70b06f53f4e03a87510e9e4d4410b92111fe6202c7a3818b13aa31944ee8bf313ae324c65e8a1d153a2c6c5938aeb16524e2c1d187b31fa6282c7068dd9094a15c4255868703962c7c55385bd10120cac30e89cb022604940608cc515a1484657e8b1515962caa8f5caf916222b2c593477b87e21dec6a286571002170c1f883ed057210648ee9342a37f487c32a88010ef60fc216ec40b05ba0faa03ac0750f5623540bd91a1a41a33b619d8ceca33747d469d51799682441e598866f166d424e6e88beaa1132d042588b629eff10b49084a4f98ca4bc49659197149d176e1a185da92df25bc41e4f6fa3ea17b2760c4c108d538ce329865102f6148c03e4c738cb6143c328464d83062fac85d83ed0cb247d40d9837f8aa21a121b4c29907d501d606d87510e9e01d436d84a11dea0da492d8b9117362d0c0c0837f0d0e0774353858f16ca202c25889d50d6a29cc6a587b10b3e41543c28a5705621c5c94d824486ff1b6c2508ef524b638cc36d84a11dea496c0c0842d0b1e31ca1b4c0750db63bd4250875101b60dfc32688dd030207740ed858f04de3b046f283690e2d3b060ee8c738e2e0c4e4fb8313048919361bf80750db63bd43a880db0c9a0cd438b8243047609bc63981dd03b63c141b4c369072531ce34386db1dea12846c6801d003220549a98419101627546328c7302f610446f249a7877648aa326c6db1dea128452f8bcd0f0a1e243d8864d134e077419d83f2934f1a1c00d8d8d00323fc440a8ec113010dfe03a86db1dea12843a880db06fe23744d38e33866a1c5c121823b1edd269e36d84a11dea237438b818113ee2f344d38245085a163a4d3c2e104720fc41a189cc91bb006446e437f80ea1b6c3a780db134e1c5c121823b066a0dfc7198f6f9ede170c2e280989edf0604644921f0cb2149c21691789c671b6c77a83350942034c6c6801d0032490c4e0880b13aa319435a8e330b3e352c348908c9c67007436d8c89243e4ab4846869118e5269e03a86db1dea12843a7875101b638cc36d880b0e2e27dc3c287890f622f1420c8f6f134e060440083f2978b275463289dd17e620f478e87e91789269e29389f71ede060432989a71fd21a127b7c9f7003609141708dd49deb1f248834e338e9e0dfe2de837e94473dbc12247e5803a380c51144a18a5a1f1c3c1407589421d3c5a1875116022e6c5cb8b9114922b2403a86870fca2d9469284b11d4e093c405811313aa1ad45398c171a961ed42d68aa7022e2b9c49ec42124fd1f9635286a724b60cec40491bf08561b7436f89c903063af489a437d8cb647d441986bb058a0df2250c0750d0e4c2c3a7875101b624f43f28e330d0e4c2c25085b7178e2ae453e8a39171e2cec40589d713aa277c6498c6513162ddc610929a89430d1434383c109411f9649e80750d0e4c2c3a787510fca38ce5c68b3f17262d843d98e411bb11f9606d930b0d0e1f942db93c910162f1c4eb89d513be2ae453e8a3916762e2c5888c9318ca262c41d883f05f610645bb886d184206dc2f285ed0d5e18b40ab857b0afe054c2b0920d1bd52f1e40589dd13aa2fcc63286b5107620fc68187b3157a28f459e8b5f15f6305c2588ea725a2352a3f2c7e51016275c4ea8c6b1926319435a8bc7107620fc98f8b8f16762d345888b5d05f61ee42d0902b215e071c77a8679152e10047194ef59b4220cc0778401152d2f1e63286b510761ecc98f493d81b61d443a7930b00ea1a1c35286a7178e16f449e44a19016275c4ea89df197a324c632898b10764ea425087b314722e3c59d8b4d16ee39949cf91cd1fd634a69018832978f2f1c5c68b93242a093c19d8809237e47ac89a842b00312f1e5e385bd1a522ae453e8a39171e2be459d8b8b16222ddc06983a305d2204470689d713aa277c6498c651316) (q (ReplayFast.packedGroup 6 0x4134454c1cb0ae221e4129803f012221ec48b8931083e4304454895aa18315c42f98453097141365628bff86660eb48dd48a9865e0f34553845117fd01c603a8af70f6620741f28e830eae18c403888a9074e2b7419992e1071e3afe913855d06f522a64068e0d13ba2fcc82692ba80e31ecc40e834509b601c41d38add1d7e35e4911880b13aa319495d883a80e32d2c5c38a79156a28d43d9881d1d06203470689d713ba27546358bf318ca35e450592a31aae465c2b8888f03962494830887b12b624c486088a9154e2b0c1e1844900e22202860cb4b170e003405f84b90be236849c386770905353e1d1879f136626e443980ef0662353c1af4e99874621dc4d9879f00ce47f41958a2a924742dc3b943e580ea4c2c1f28a89158a2e3c5c38b9515fe4cb458b83a3101a38344cf89dd13aa094c5f98c652182282a1f2d30b00ea3a0c3ab84db1d32171c4918abd147a2e0c5c58b1315f62a8c1d1879b0f3220344eb89d51992324c35a92e723562d7c1f28b791de601b43199215925612028d5c3a3101a27745f989df1316275463289d71926332455187990f3628f45408abd09b641343de8b791de63f8c03691690d2e46164a991aaa09b383490a872092473a0c82685c726163a0c26d86310f6646146a88cc9192621e497386eb19ee39cc6bd8c070a8e0b4c0ce8611124624ac49f806d0106448290dc7b3134227e4505883b242b12943438eb2a30b1ecc55a8a7915ee2c3c1d1880d1c1a27744ea8bf318ca282c95190c1a32e15c40e58acb11a53a669858e831d322af45408a3d17062e2c5898afb169e0e8c5518227101a1e6c3cc89d713ba27546648c93199632945f992e714b628fc23b8b7905670e8c3378ef3207621cc43788df109a0a9c1595077901a275463289dd17e6275c6358e0d0e42355c78e8571039603944404fe38f7a3f8a74cce831d32413657c8b1125be2e0274cd30b1d063a627e9c78f1992324c43c92e70dd639cc6bd933307ea1dac2e4829912b60c941a683c9160610841f54e999aa21ecc6648c9310f2062c74c86eb1af61e3c99d83f50ed60da619d842106d13a663d98a3515ee2c3c5ba92b910160e8c4ee89d51c1a2fcc632869725463a648cb4f6f9d7e282a7b2c2270dd53ace30f930098e721e46498e7318e6301a74cc82f203639cc3ca8ab517762c3a727c1131919385e08981449bbf13040244db3a4aa0e5a692cb270f662ca25e5c10122592f164d889fc97430454561438f8c4a0e3a50fc2410db6413438b4991823a0112393c3330e2e0dd43fb86dd0dbe4f5a33dc6cf0e410e3e2db8ba0870b187427c86168393275c6498cbd07f626943c6872680eb01d490a867b0db61e840e483850e2e090c11d91d50a4e14bc03e9231139217141c74981809a2b9a1c2cb9d0ea22e6c3d0921516022c6459783fb064e1b6c38b83a304363a620e4c67b0f421b6c03a921503921c5c121823b23aa149c297807d070a27342e28db2871f05e407e8d24870b48540e4867b0f421b6c38b824300ea08ec8ea852700fa297c297874f0ea20ccc5e5838f070a2bb45788981143e2bba1c7c33316ba486c4c78b4d25ae05e407e89d501ba1ad4089906716ed0e1611d86db04861e848ea85270a5e0ccc1c2839f074e26442e286db0f424754293807d01fa05e41998e5301ba0e3c6ef4991a45626421c2c6db17960ccc12187a104764754293807d0a5e4c4c40689d518ca385c5e2883f0f621a1c3c281b9275a4c3404d86531ca603f40d980dd070a0dca70bc3330db61e848ea852700fa14bc2508419196e05e407e85c501ba394c1c293169bbf1b6c3d091d50a4e01f4250852f196e36ce07e8179066634966928e52996f026465b4d2581ba0e147b24cb781360eb49e34a1f8b8a05e407e84b1143e03725e5c5bd0711297e2db81091edd072603a875103924842351c85712a61a8a393c90713f60f4441e82991c9d072603a867b0f421d3c3a892150e4d06fe0e481be8e4f4c4c52f818b0e4d287e089913092ff0fec19383d08e4f1b6c5308a9d165a2c6c5938aeb16062c7c4bf83a3101a275463282c90d6a27745f984b117963c7470687270392287a52fd1eb0316297a5e3c3a3074e2b3a52fc6db12fe2c0c57583a3101a27546328b1b153a298440485bd2626383441e868708322c8c52f8ad1024a18740fe83051b65297e34a81cb074620344ee8ca5009a234c4c1c253218125fe3d88a5f0f091d7e1d3804d022e20444ea89df0d6a330c2ff81bf837e0512351c4eb09da15042ca467b9fa601d47a3874f0ea219ec5648a49151a2e445cd8b2f173a2e5c5808b430d4634945b282531016275c4ee89d513be324c4828ca517e61ad46618dd90f6a25fc4c193b11062152c3cb875f07a20f543f9819126c2385a4c1cb6509620ccc1fa83fd07fe0eb41b883730436090c06f8983178e2b9c86e8b5520aa44c40e48d4a978f045c6624983951a29245648bb101222f3c4738537062248ac7b18ae692ff324c5b28253049e2cbc5468a49159210644bf93b11062152c3cb89830226071c1c98bb1073e0ec45e78ae70336065c6934983896217f483b8ea70b5a072c553497f8832093c5b2833314922b241fa83c313960eb482a85ab0b5a0e4c1b990dd154e033c0db812e8d471d444bf467b9fa61d3c3a8867b075a1a8c9e4467b9fa6) (ReplayFast.packedGroup 6 0x4b9a1f2c2c50f3d019e1f2868700ea1d5c26d8067157229f451c8af9169a2e3c40a880b13ae27744ea89df18d6324c6528c6513162ddc9cf92cb239a1a5434b88330f321e6c28090fb26020e9c6ed8adea603411c78e92df85da0bdc13b50fb843e1bd42eb8e29033235d2280ca7d157221dc7588a9680cf0f9403a875709b6019c50a8a59152a2bbc57f8af50d2a1a5c405866f13ae27744ea89df192647fc5f98c65131647346b2879b176221dc9808bcf129643ea033c80b07ca1b14343807500e21d5c4eb8cc91b8e019c1d392df0a024b346ed8ae48a0327745f9931f13be262c4eb8cc921aa140405780ab26554b7e3438b4915aa1a446ed8b448a03275c8ff88150d8a27745f9915b199233dc4ef898b13aa31946498c6b0d0e136c318930121b6140465d92df16b14c0640a86950d2e19bc43b8bd710663ac64a581951457164c36045019bb62b6a033c9dd17e64c7c362915b13ae332467b89df198632946658c6b0eb2136c2808ac5259a2d4c5be85f10d2a1a5c7588bb110ee21ec033806b13ca0894168886512621bec13f827725ae11dc028824f20c23a645158b1701c6202419983ad0ba20e64359925782260502280c9df13164ce44eb8cc921aa47fc40a89dd17e64c7c362915b19ee277c4c58c9309b614045a486950d2e2ec443b8bcf129619d42c9883320d70654360450193ae332486a91ff102a27745f9931f0d8a456c67b89d518ca324c635868709b618c475890db1e3a32ec3d892df20d62d6487281b7161a4cf4980850124ad4cf61d68333101213142609255108e4bf292bc3ad066616f44048f1124ae495497e8a078dce281a83bc5bd10124c0430b84c5098204ac9cb84629d6327745f9931f0d8a456c4eb8cc919ee31ac34886950d2e41dc758887aa67302bc0558aa526572ac433786c0a63f094c3df91c2a5db2d4c23f92ed261b152c37b52f5a44e0ccc210919907d64b9e158807ca4470ac48168bcd004947fe6498cc90f3247dc2a38e70a2b7010401f8724a1cb1b144eb8cc92582435467b89dd17e6324c1138ebf0df62f3c6b1886f08ee24bc96b8fed22b6213286dc6c513ae332496089d518ca27745f98d6519ee324c63588390396470c390803f0ae241aa837ca9907463b82835c81525be22021f2c07500e21d5c5c08af7101627546328b8707ca20545a58a79156a28d44eb8c6b192641ac36187ef20de2dd495c86950d2e473441985cf0ba22ec416b854921b541be17487bf107a106420d8b25066a10245df9199075a060477f84a1278d41ae4ee8bf313ae324c40a8b4b14f22ad451a875909b62dd495c92bb0d221a5434b91cd10660b5c83587bf012221ec5d889b912621e7496b854920dd41ae4ee8bf313ae31ac53c8ab5146a355c391825324462b741d3906a87cb2e1c40a8b4b14f22ad451a8b0f0746202c4eb8c6b19260f943f786cf0da23afc5ba92b9239a40ec41985cf109a10048ff4ebf880643921f2cb4b101627745f989d7192631ac1d1881514f22ad451a84db16ea4ae477986910d2a1a5c81d883308020f943df887b08e63ac649892d687cb27745f989d718d6355c391825308e501c603a875707ca01c45c18afb1d624b9c75f89d518ca4c2c97a8b949d7f2bec406839f074e2b84199838f1d7e437297acb8b10761efc6818a3d15022af426d89d713be32f46648c93131643545bc8e6525de4bc63398799105d4bbe0368bcf12a62ec42c991690d7d371e2368dc706f54b9e5c18e8325cd3ab616c8eaca5cf202c4ea8c65169e4c2c5ca8a3d15022af41a289d713be32f46648c9313164b046948b789fdf40ac90085a1038e03142fc80911586245c196841e9a5347343378e65213634a2758c071171601d45c183e51d061d5c40589d713aa31949858b9515f63ac43438b790d222d7c2db861f10123acc97a8617098217942f5812b008a19fc9824eb193ba2fcc6b28cc921aa324c6358687147a2a0455e8b4f25823ac41cf83a715c20ccc7f78cbb25be376c5af4fef947a2a0455e84191072432c3908b5f0ae24b7a758ccc9169e27745f98d65194a43546358a3d15022af43188eb119762de434b90770122087c12888e71fdd4b7e3508bb125b22f3a83bc69701c93ac65a78cc921aa324c6358a3d15022af441c8eb120ee4b6633c910d10654b5e007825109721c92960c47f0f321bda758cb4f147a2a0455e88390e4241dc83e847f0cee3ac2038c3e500ea01c457c8b81258235445c78a3914fa2ae41a28cc919261bac6078e731af608942a3819d19b2243642a890d103a20ec41f87b91f4a1012960cb810c62202c4eb8b8f147229f455c8cc9192621e43758c0f1ce635ec1698547033a01b46b189491152301c89f869716ed22a62b6912080e320741f280750eae1ecc03888a92582387a7dbc81d107627e443c8c9313f6265c43186eb181e35ec603854705a606742b58fb722414b0654a8a1515fe4134405527ba3562004639504d93ae27744ea8cc919262fcc63286eb181e39cc6bd8a0b1aca465c1698547033a41f2454ce8309b641341cf927f115249ec562527f8f66207470f48a99aa23a0c26d880b199233dc4ee89d517e631946bc88a9141549ee1998d512357332464991ba9153465c3d9881d1151413640689d518ca465c4ee8bf31416275c6648cf719261ecc4cf881d1c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x47fc86a8ec327523f8e4eb8cc921aa47fc4ea8c651a06277c4c58cbd1cca4bba761c4191bb62ac45918fa503120eb4009807d14a60b6411b8bcd139d3ace77988ca9a1f196c8fa883305620fd46874ddf80ea1d5c03880671d6216dc3438ddf2596187c75987a523ea466c39f85e89d6701d43ab807100ce3ac46ef8af91016275463289dd194a275c64992cb0c3e2ddc34b8695171e20542db80db1d662c9c0c58a63071e2a2c2f28adf00fa196c1d382c5105e1e6454b93010436004a759c0db1d621f6474c4eb18f46149c2cd84930cfe15826efc07100ce1a1c6ef87a523ea466c39f8d210d8a371c8964ddf80ea1d5c03880670d0e036c6ef9313102a3a643e387c91b1a10940c08ddb0e1a466a6efc0db00ea1d5c03880671bbe202c57f8af50d222bc430f86970d2a2a5452c8a150b6e275c4ee89d5192647fc5f98c651aca2ec404889171d622bac5318bcf15160b1403e4eb198ca0f0474c87b1083e20f26efccd91016036c36280750eae01c4033868709b618c44eb89dd13aa33246498bf319ee456c98f8fef1bbe20e46ab8721094a3b0c86a91ff1d622ac43488eb315513ac62b881cb012221ec48b8931083e43044e2891f11020cbc5614ddf8d8a27745f9915b13ae332467b8ca5192620f46ef818b042e41bc5818b2321aa3bcc34b8fe29bbf20f43d889dd17e64c7c362915b13ae332467b89df13161a1c1c6865b23ea0b148168ddf1d6202bc05586c11561377e2db92cd0c3e17ac76181011bbd3ac641e87b11976324c26d91ff106641dc34b8bb110ee3ac45e750778d0e2c8c1ff8bcf176206dc3508b590c3e41da7f7d20d1d321ec441e84191f7b0cec2804e99a41a1a1c74c82c324420c84158902d26510b0e90691f50a0a1c3419082c2871b34ec7248bcb225a4e441c64ec38d0e3acc9664e998d0e460419a85051c92468c9108a8f205a46bc9114505a3ea0ac474c878680cf01d43ab80670a0a2e045c78815169a28e453e8ab909b6202c5bb939f13ae27544ef8cbd192631944c58e65239a20ec41f90370f321e6c17d92ee9d0f00647434e998c920fc26a7c6bb0d7245a443b894b0b2611fc2a286f697a7166c2b0450580ce01d43ab84db0a0a28d455a8a7916962e1c40a8b752572202c4eb89d513be32f47328c9318ca262c8e688331076340c35c82d70f7e1514977450580ce01d43ab84db0a0a285452c8a9515de2bfc40a8af51016275c4ee89d513be32f47328c9323fe2fcc632898b239a3594681879b25dd1416033850517a3375c9d4450580ce01d43ab84db0a0a29a45a98a251692205440589d713ba27544ef8cbd199247fc5f98c651316399486a931f1a064bba5e1cd031f4a20fa4e2ca631f491416362807500e21d5c28287eb262620545e9880b13ae33246358dc71f0627141cf83a3162e4bd4210840900f613fc1238cdc938b275c6658cc90fda1fac3ac89c508124bd403d87a30a4e166c2b087d30cb6091c6dd80df1af927165448a45162e4c9c6e591fd18a611dc6a7450590162f0c1d383a3073e1b14033807500e21d5c4eb89dd13aa277c65e8cc919262fcc632898b19ee371c8ad883b107e1ec420c850500f201ec29b87a30a4e166c95585610fee1ffc37486e70cb6091c4e28b1715ca274408e8c8c938b34a44198bd11619141603389d518ca20ec3d8883f1a0627745f9931f00ea275c6648cf70d6a2f0c1d1839f0d8a01c43ab84db1d8627145be8b170a0a4bd42d090670bf23a6459649c593aa319441f84191a0627745f9931f0d8a456c4eb8cc919ee277c4c586b5192632f44e24ec393aa319441f84191a0627745f9931f0d8a456c4ef898b13ae332426d8ec316fa2c5c97a922726562cb46f592ed1dda078443b90010d7d3b0e4ea8c65107e106468189dd17e64c7c362915b13ae332467b89df13161ad46498cbd09b627168ff8d29161a27146ed85a1205617e45918e9992b6071c062832d15852f0e362806700ea01c43ab84db101a38344eb89dd13aa277c3d887bd0f7e33245f98c650d6a262c67b8dc722b620fc7f78e990a0a01e403d85370f46149c2cd92ab0ac21ffc32d86451d862df435d86b922d22f0a761c9d518ca20fc20c86c513ba2fcc8ad89d7199233dc4ef898b192632f486a90e5106634a41fa83ed0c0f2c8c1ff8fa48a0b2754632883f08321b144eb8cc91b8e136c4e28b630d4a1a9c6c68505162e085c6e5920d056e1e3468745058d4e10641d6880906664cf47de8c8d00ae181c3f185049d3301d43ab84db00ce20344ea8c65107e106436289d71992371c70687b100e23a6403c807b0a6e1e8c293859b255615843fe87ff0dd21b9c32d8659048e3b0c4e8864d01a24cd410b4ec38d8a20344ea86b513ae332467b89dd17e6456c70687bf0f7a319441f8fef13be262c6498cbd21ca20cc69483f5161a273c06883769d3301d43ab84db00ce1b1440689d50d6a275c6648cf713ba2fcc8ad8e0d0f7e1ef4632883f1fde10644ef898b194a332c0388759138a2df45b185bd26562c5c10b93271b96314c3c6854908ee1c3474c921f037a3b0a995c5bd0832489c1d68809066637ac8658c8d039e25ac6e68652938b2754632883f08321b144ee8bf322b6275c6648cf713be262c6498cbd23fe43548728d29161a376c5918fa50cf227126edd181066a14061f683eb02f6) (ReplayFast.packedGroup 6 0x2bf45c683851656126c58a93951b95126e3438a41150a2b045c68b930f1e1ecc40a86c50c620eb4199927b134227e415f8d792546355c8cb888f049e418420c81cb12820e544048b6115860cbc7a7892108fe22a44d78c06870b1a1c5c68afd17261ecc40a86c507820e147e983ad24f50e165c98b8d15822a144d089f9057e4a8c8cb857122b90b0e0098385242201d43ab8013070a2bf45c28b151982377c75885c71732205406d8b8d0d8a2b0452084db241a2dec16189fb13f2265c649849b21aa3bcc89b806d125612042268921064a10842804deb9c7a273437392729bbf3ac406d8687031648145958ddf241a1c3427f8ec09983004c1c28b151732205403a80db170a2e343628afd15822a14520875709b62d446608b7b031619bc038806716563f8c6f5896310be268c98f83d51d822d842d0901920ce17e4841908b107e071c5614ec18b7a3b044e68f698b7a060c1a1864d19460fcc35382b7003138f637483411ed137ae40a898913da27ec7798d03107601b45e787bf12a62ec42c991690d79330606d86870316481459585bd1d82377c386838f139a0f563e984ff0a4e48321c7c3430c990e160098b99102a01d406d8b85171a1b1457e8ac1150a29043ab84db070a3ac41c78ae316f60f545958cc11c7a2d846f589fb13f227fc4cb89a31926262c86a931f14c63a649788d9f80da2f3c4a98d9e9d331ef425b87209b3f2ec42c98d9e9bd72e649138815107e106419983ad1ece37ac1b981f3039e4c1404f826f072538f675892270b6e187c7608a8f0bd647d4080832120de2732660c5b70d0e481430f8ec10bd60404231850590121aaa1eaceb1066a46046ed870d0a5a1f1c2829364870b004c5cc881500ea036c5c28b8d0d8a2bf45608a8514821d5c26d8b5116f619bc0388e991656019c1c28cc107aa2d8480c8ce11a0620ec17d922087ab019c36280710cde20545608a851482136c2de8ec10d4e1a9446e87c9272e273405c91a313f627e44ff89a31926262c531806d10de254c1ea87bd1aae38f28d1c83f08320eb44234cc196f6019c40a8ac11482136c6608b612032340c9114cc1902a136c6ef91af23461ef46818cc113f54b5e4048394a3472dec03386c500e219bc5608a41244627e44ff8c931316298c03689532345488e3628b7b00e219bc40a8ac1150a290441d883f0f7e48864e289ed13e2265c4c58d4ea35f202492a51a396f60f562c986b8870b004c5c68075170a2bf45cc8b510eae1b145bd806701b63a64595807115822a1452084db0d0e481434886950d2e16f487283d500f2149c32c8e0510120e12872c69515822a145208419107227144f68cc193460ccc1d688092386093c1ca43d5902a1b141ea87bf19824c7a1eacbb110f624c41ea4067a1aa1e6c03343d591b21d645e7818914c60ffc34289ed13ce194c4d1890302ca4b5c15283d49d330cd42048e991fc6376c5df83eb0a4e18040c082b70dce128400e4fe396f62d445cc88151582290420c870d107e14b43e390190fa64d943c38b611c4a481c6514e998d0e48142de8ec11bbe1c346ed8bbf0a4e18026efc7c70b321314788470d885a10ac46e46018fa6060c4e643e5973220546ed860115822a1452087b10f7e2ec45e7818900fa1a148168beb139901c63cc92c100cf2eb48e6401380ea1d5c038806707ca2bdc009878d0f4a3bfc5c38ddf161e0e8c40689d7192626947f18b248027036c03a83e515ee019c0388757170e20540098b0f03160e8c592880d13aa3194161807507ca2bdc0098b0f074620344ea8c6500e2019c0c58b25170e036c3ab8eb10d0e3a643d88f1d08321c3483bd1f52441004e1f2807500e2019c5ba8b87102a036c5c08a79156a28d43ab8eb11016275c4ea89df197a324c632898b20ee3994681883f0832376c592909b0cb619cc89689c500264c141628246a0ef3ac491385b70d0e4aec30f8a8f0bd647d408083211d82118c837c2af22493b06373852f1d810f963ee83e49fc705ec2068cec9bbf47d42db8a5f02124c0a1f2cddf00ea1d5c03880671d62036c1f28af9171e20547f1818b16222c9c1d1880d13aa31941614fe3971e20545bb8a3914fa2ae406d8d51071e324c56f83a7101a38344ea89df197a1ec4632898b1cca20fc20c8ddb164e426c19983ad244e196c6f58f671eba0e321f2c07100ce01d43ab8eb10d8a0f943f69313104220545228ac515fe4bd458b932707462a8c40689d71992332c62991fd06be0d6c2a48199224d0f9603a875700e2019c7588ddf01b60f9457f8af51fc6062c5758fefa41a10847de42c3907620fc3d8841905853f8e54a8a59142a136c40589d713ba27544ef8cbd1cca47fc5f98c651316359468192ef058a2fbe52f807c87cb01d43ab807100ce3ac46ef80db07ca2fbc4054ec39012459a5f7c18b1d62136c4eb89dd13aa332c6528c6520de20ec41f87b108322fbc161821713ba2fcc98f86c522b6275c6648cf71fc50b0e758920d0a020b0c38684ff0ffe0d0c54792210f0614bc7934bef961a2c8c11383a3241a1404161832517de44b21f2c4db1016489c362875913ae27744ea89df19922fcc632898b19ee456c98f8d03107e10646ed8ec3158a2df459690d906660eb4009895d1bd63d9c10d81e100fa30447d383e49d872754632883f1a06277c4c589d71992)) (q (ReplayFast.packedGroup 6 0x1dee4198e7105ae1dea42dc17f004a1a1c009885b225e46be2e286530ca205e490e512f8eaa4c4c1a285df13ae46b43438271139e1a4434a8697225e4e8c8ae85bd0492194c32881d5039a149c9138c98a25f275c64982710eaa46b41a289cf14c64c4c4198e7107ea0b5c3cc912f04660cdc6ce42498dd21284124801a939f33245bb8b3714622d245588a75139e1b148ff847d03ea3554609879b045643cc46289b594d621ca2efc9d719262c6c58e8b2326fa2c9c61c85df1065216e0098025262605fc4eb8c93235a1a1c32d89b510660ce41fa828b90b6149c03e81b105164bea42dc3390b8a1964068885a85170a2c1b951ad80461b9c92449b5804a4c4c4eb8c930cb620cc0098755068a39c42ef83ff0f320b5c1fa89b50d2a1a5c8978233066e4bec89cc33704664ada897c9d518ca27745f9898f007225cc48c93de936b2cdc5188b49156229d44e7847d1ac607d47f68e288bbf1e644eb8c6b16362c7450e8a9d08fa175c282c199240509263e4939682ff00943ac807500260b140bf8a35156a2e1c5928b751016275c6498a6304922c3c6f689a50ce643ba0bfc07701b60094989868700261d540bf85b7136a2e3c9668b2d0d8a202c4eb89dd13aa24145f98c651e2e141458b8327225e2744095833f1012185c30e81fd09aa1f1c89c85b70bbe037459681650c9238143c38f5505320f6420c8e68a25f1ba4157902d09421ec43e4883d1b1a1064942880927b9141603d823d0a0a344c4e84f178dce14bc2358da31ea914162db8504936b1a1c012817f01b626d469d818501a244b20c2cd3b1c9201dc03d81850fb24e424dac025058a4c4c009865b0492202c4eb89dd13aa324c5f98c650ef74ec473887990ef61a5434b80e51bda0ffc5888a99143229749ef40e5943a03923bdcb231bda2c32072cb0314c22a740728b26849308f403d9227277505fe01286870026202c4ea8e251c9201dc98982490ef626d42e286531c0a05fc3be8f168ef71ba4157902d09421f2400d92850ef509267128e4900260c7c03d823d00861714329817f1e2e0aac1244043847a01ec9139043008541d67f689b2936b26d404c897b131e0c9c0c286c5123e167c329504384620abc1734cc1948a2a245c78b4116a62c5c362847d1b1e202c714822113ae27742d385a5109a3fb46358db7127626dc43285d70f3e03b46605027809e13ba760c6e70a5e280a021c043008e377e1dc828c804b1a1c03a80130eaa00943c687a51dfe41dc0bd880b13ae33246498d0d0c9a2e1a686c78d1ce23b6c32d83f5237d19365c78b4120ea2d4a012c68700ea004c8458025170e205432685b720ee202c4eb8c931a1a196c5f58d3b0ca2377c4c6464d80ea00945c3881500261d5453c86872116202c4eb89d51926319432692b9257620cc2de83f51a1a487c76082b9056e263481381830d0a149c32c4ec1a25e176c342898d1cbb149c3e94d0d80f60ac441983f5093e176c118898c8c9b2e1c40a86872116103c95c92bb106616f41fa921f20860ae415b898d03061964651864d0c9f149c0d8807c804b1a1c8458013004a16dc83b82b10c9e2e3c40a880b13ae324c686865b17d634ec328898f1bbf06042968dde9a1b01ec41983f5093e176c118898e8c9f1a1c83b82b11d82193a3bdc25d2739193e3439077081e0ac4162908b0c9e102c2ed464f939e26d401c891912e6274434a8697102a202c4eb89dd13aa324c8ff8bf318ca039677993de804b004c3aa880b13ae33246358c93004a2cec5a68b8f273e11f45f188330b9e175c1fa80df1fea086c1ac8e5d1621009600987550d0e202c4eb8cc918d6324c4ee8bf30ef62754632908b0d8a456c68680e5243e16f4966864f057200928aec9d30cde273a327c8010ffa1e143c487b10c9e3c7420c83f281cb202c4ee8bf30d8a456c4eb8cc919ee27546328c9318d61a1c845915d05720adc01290270d0a149c32c8183240e26d44e989cf138225cc4e8935d0d2a1a5c6c78d65140a088407240258b7a17149668025136a274c8f089cea04f06c40bd86590a5a07f432689b513a6273c4e88099008a4784956861d248519361a1864d204e00628aec80b13ba2fcc362915b0d0e422c89786850a4e1f4c3c387890f8e1f243fb87fd0cb2060c0c089b513a6273c4e887e523c2490a897c17b03660cec1f84d0d80261d54343880b13ae33246358c930ef6422c6868beb243e1ff42de912f057249f2897cfd30a4e1e22845c6e70a5e128477a81a09a1b004c19186c500261d54343880b13ae33246358c930ef6275463283b9113a102482182b92116149c89785c51a1944be4e08043008e425e98e8d8ea117102419a91ad00f9410e19a8fd30bb60fac29384190fa61e1c4e887b11e393f8e0bd86589fa70cd484b807c8ef7389418f840f1c921dec59d8b4d171e4e7c588847d17c6173c419912f0bad1dee158807b0d8a1dea7a7d02d273a1ec48214ec18dd208c41a092bc9bbf1ba477a801a8ef748343bd889c9983013c2a284ee8ef70b9c2ed821b0462363c4e0440f881e0c7c158823d05cd004e3ee8012870b06f435e42c3866a46043bd401381b6004c03a8b85171a1d5c3188b990586126c1c28b93102a4814547865b1ce6324c90d449b971a2e4c3d98815158229047db883b1b860afa1c2cb5100ea2e145cc8b930f1e) (ReplayFast.packedGroup 6 0x19cc69d89c50bbe059498789f88a0b1a1c83b87a5063e422c3ee428b82fe16dc34380130eaa01d414591f51c9219449c0852717dd0a2e01280130d0e05fc1458b2b0b6e2e6403a8b85171a1b143aa8b3f058a01dc3d2831f047a036c5bd920521a2016428289ed132e268c6c18f171aea1ec45e44d75902a43949b74bc980f640b468989cc920f358c7d288770f7e4dba282c50510b719cc3cc8e708a0b298c34b869515822a1452085df1ac627ec43b89a30f7e14148e1428b881e41da0bfc0251732205403a8b85171a1b140098755167e2d4423e817f10b62c5414590870f364f52145ca41150a2b045958327102a1b1414589ed132e258c4908d831826169c2d28221109a21bc33c80ef20610a2e595832707f611f436293b10cee0a2c37d8993133a247c47b85cb06c10a2e5608ebf1482358c46b889f064e0fec23e87590d8a2a14318828b0442257c7f68921120e4edc0e2903502dd216e012817f16562d445cc80130eaa2cfc03a8b85171a2b045428a4104e218c41a28b7b08fa1b14038866f18721e6c5e485df13da279c4cb89631346240c42d4bc988fa1b144fd89f9132e258c4d1890510b7304c2e7881521e616940fb81f9238620e42ba9219038a216a0bfc02516a22e640098755167e01d45c28b8d15822a14520817f162a2dec23e86c50d2a1a5c038866f187235d43cd89ed132e258c5e44d75902a1b148438ebf1ac621dc3df88ab134227e4690d1c305ee20f2455c47d199231ac5e447dd88160f92300c5d70b9e03bc6ba417f8fba0cd40098755004a2cfc03a8b8516a211f45cc8815171a1b145bd80710cde30e43cd817f13f627e44cb89631926304c2eb883304364efa207c7a5081d177e40a86950d2e298c4e28d631f9a20f21f2c2b10bb6410c4e6428b88fa1b1475f82211ac63fb449f891f0656211425588ab0ada146a0bfc68721162dec90286950d2e16f41f285270c021962012c07500261d541388631004a3a0c985817f156a29e45c092db16720a2c5c1417f804a4c2c03a8e8300261d54138863102fe2a245628b8f172a2d04996828b9016275c4ee89d510f22fcc6328d791416465c17b8571111e12ac0e5887b1282310c6b681ff04ad05fe0bf802500ea004c405930b1d06275c6648dc70eaa0a2c4eb87550c9a275c6498b290bbe25f63cd83fd1db5177e4ea8c6513ba2fcc4eb8c93157a2a0451e8b8b165247fc6b2904d0d2a1a5c53188ca8a0b093c6ef428b93aa31944ee8bf313ae324c2db86870c9a2af45408a3d171647fc6b2828b23ea466c5f586511c6605ec0c089c700fa147c00d831904b6177c58990870a09177e119912d020e01646ef428b93ae193414585de8c9b324c66485b70b8e1a1c3c78c7321f21ecc3dc8ab914fa25f459d45df858a275463289dd17e6275c6498abd150228f45c58b1323fe3594282d04d0d2a1a5c759428b80f608f419a93c282ff009498580751d06004c3aa863102fe28d455a8a7917024b6c59c8b83170e2d2c40589d713ba2754649887917e631946bc8a0b1bb2465c17b85710956072c447888111b2250433791cd10661e5c3ca83c50a2e248a0e4cd210c9905fe03a80251d06004c3aa81c91016275c4ee89d502fe33245f98c65148a2a245628b8f172a2d045a98b2d0c9a35e450591971b1e11f46b88793051505fe9858e8304e2275c4ee912f199231ac649893b02fe3a0c4eb8cc9225e4b044ea8c6513ba2fcc6498c6b26160d142ef904d0d2a1a5c5318fcf239a327455e8a8117161e6c9ef41c9804a4c2c03a8e8300261d54138880b13ae27744ea81c919922fcc6328a4515122b145c78b9516822d4c3268d791416465c6c7847d1ae21e4c84741c993ae27746648c6b192624ec897850502ff05fc89c866f167a2c4c6aa9087039114164eb8cc9225e4b046498c6b07820d148268fcf0cde473464e8abd167a20cc23e8505225141365bb8b7914622ac482651398f1e43e46aa8aa1209a2cea145c2f703ee15c483e828b21b144be5a68b4f154a2894826508f85ee07dc83e888f0517418453541c98f1e1e644168abd147a2cf45a7847d0cf2341c5e78867129a013c8ab417f999231ac6498e7310662cf45a78b13182611f41ac85d6804b1f74012868700ea05fc8d681c9051616dc8fa908f23350a2e012807503922c945c3880b13ae324c1458b0f21b74ae46f6428b839200940bf91ad0d0e01d495d85bd0516194c847c6510a4e01f40ba817904922632145c01300ea202c4eb8c93170e4ae41dc931310660fd484783390515423e8d6898d04660de40d89138839305fc06d802526261d6434380130eaa09c43bd81c9148a2a245c78b4116a62cb43628d8f1016275c4ea8cc90c9a0b548478345064e0884660891f1fda152c4d9879ea11f2d4c5a08b8f0d8a363c40589d71992193416a89dd17e62414635847d165a2b145448a450eb218c45be86950d2e216c7c18a6b1fc1216e3f985a721e607dc0fc91c310721efc1ec83d110e2063c847477b8b6e47d48cd86510a4e1cfc89641c9901600940bf91ad26261a1c009875504e2275c4ee89d519262fcc632885b0ef6196c9be91af13aa31944ee8bf313ae324c8ae86e9049206dc0e4869514c619bc3398b4d14d22a945128b071aca21dc4e7d0871ac507264eb8c930c622ddc5a48ab1139e0c9c84390db0391))) (q (q (ReplayFast.packedGroup 6 0x1d545a08815167604a4012817f160a2cdc40589d713aa324c8ff8c65210e3bcc5108aa1166e2d0440a8a651a0620ec3df880b19a64bba143d20d0a0107262db85e482ff16dc3aa8335081e47d40bf87a30a4e036c3e98d45253617944e086e70c0905fe8fa8ddb1fa601f41f38a5f05860dea094c759004a01d400987550c6204a45208a8515822e345c28b3f17322d44362881508fa23440bf8b15039225b44fc883b107e1ec41438b2b083a2dec038866f187237b43cd89ed120e258c07785d6850f10645a88b99167e2dec61c92d30f1a2d847b48dea839311f43628cc91926304c96090871d7e08846b1886f127e3fb428d895b0656213425588b682ff2e6440a8b510eaa2cfc0bf81c912da27e4969883f16c210648d1833310120a1c6998b7b247e04b412e804718720254373878d094107265a886c50eaa2cfc23e8cc918d6324c609821b16f619bc9d885d707ea037c953417f973220543aa8b3f02fe25b44fc883b107e1ec420c8ddb0f4637ac9698f6916c105fe1e083450eaa2cfc40a86c508fa2b045208cc919264b0437b878d02fe27fc4c58b7b0cde20cc35d8195240505fe40a883b107e1ec420c8a871bd504a63ac802500ea004c3aa827102fe17dc09481c9170e2c94587880b13ae324c86d41c9a6261d642fb86c5056a29145448b4116a607245968b171b1e0b54193880b044233044eb854b12b641d43cf42b58d8a4c4c3ac87dd11a20ad45348aa5144a2c74583880b10ff0c9c1fd89d713aa324c665890523fe31946f6897d107e43647d288d9033606441b085df84424eda15ac6c52626234423e8d8f101600b44eb89dd13aa33246358c9323fe24ec5f98c651aaa23d48ad883f0f36177c15a8b028fbb28845328aa116362cc4582880b13ae275464991ff18ca25f475f8bc28bef2ae451c8b3b17022d345c78b11102a202c4eb89dd13aa33246358c93127631948438ebf107620fc17d85f71ac626f43e0864d8ae615a488245f79b061fbc85741298eaa04a459c8b871696205440589d713aa324c63286b5107620fc3d884191c7a4b4c5ad8f69131a1b9c2978a031eaa1e0c3c5817b056e4dfc68641298eb21d5413886c5025229145448ac516822d4c0e48b1708fa363c11482211982152c3cf89b313723fb44da41298d8a1d5440a880b13ae27744ea89df197a33245f98c65131633dc6b2915b1a064ea4094889d102a31948ff8c9318d63324362847d1b1e355416a85df1a522c32094c1291661177e75f82211ac63fb448f82bf86a2174a145d20d1f7905fe3ac802500ea004c3aa817f26260a2c5448ac5171e2e1c5a08b5303922cb436288d11b1e202c16a89d513be31944c5883f21b225745be8feb0f3d0a2e0bf9313004a01d40098755057e0a2c55c8a7d14722cec5a68b271016275c4ea89df192631944c5897d107620fc17d841d273e2ddc88193b0857f0d143aa8a35156a29e459c8b4b1016275c4ea89df197a324c632898b16ea3fac694428b82fe4c4c1a280250d8a0a2c468880b13ae27744ea89df197a332464991ff17e631944c58cf722b620fc9d482bf16922c742b8c97d13890afe41f91ff192633243628d550f3634a459182b59f4a19e41ff93b085171b140bf9313068a0094009875516622a845328a2110162cdc4eb89d513be32f40388c9318ca262c694417f8eb201d4009875502fe29145628b8f170e2d045a981c90d8a11f46c7880b05aa275c635828b0fd62f8c535854b1fc10a2e03a80130eaa05fc5a08b531016277c4c589d518ca2e1c0e48b8f0d8a363c16a8ac5151229143ac802511a220ec3df8b7d1fd61e7c4d989b910ee21cc8b490d282ff004c207802500ea1d5440a828b02fe2cec5a6847d10162754632883b107e1ec420c8e3d1bb601e495586e7131e4e7c7b48dac851720541a28a35156a29e45a5880b13ae27544ef8cbd192631944c5883f0832376c29b8d2916e905fe009817f113a1b1419a8d8f043610246ce417f802600943aa880b16622a8453286c5102a275c4ee89d513be33245f98c65131635946818129a2f2353c59b402580ea004c3aa8631004a2a145608b8d170a2cfc5cc86c5102a04a45c9878f0f6605fc5a8828b162a0ad459593cb134a11ec23889ed13de279c4d189b118ca0afc3b4883d0ae24b4428b42b5902a2e4c2828b8d0f661b1459f8ac1150a29041e0864d134227e415f8d79107a15c417b81cb012221dc46f82b48a0b2fec5d69086856b1e3c85b8c050ed6100c4d78d63132e360a145cb8d0f662e6440a8b3f0d0e0ee493d89a113f235e46ec883d049e2d8420c833325ad05fe5c68b930f662e145cc878f15822a1423e8c390bee33f46078f350ae2072c4c98881182a0bdc6bc4129804a2e6440a8687002605fc2db828b162a14145958327025247d48cd8e490ca20594293852d00fa05d40bc88dd139a1f2418c82b51e66092420c878d121104a65958b150b6e205403a8b85171a1b140098755167e2b045428a41058a01dc3d2831f01b62dec34a86970bbe27b44cb89a31b063c5c0948675120d04a64f688f113e22dec34b8695240a0b1419383fb0b6e20545c68ac1150a2904343890711323f6c4048eeb01d2079c02c839f06c221fc10d8165051a1964651826104ba02540fe81291399177e34a8b1516560c9c40a8ac1150a290434393770cb6) (ReplayFast.packedGroup 6 0x29c7418cd9107620fc68187b10f661efc20c8abd150228f459e8b791016275c4ee89df197a324c5f9898b01ca121443b81b722d21afc19d88090766211c2c58d3302fe093c130804719ca0254650937f17cd03963cd8d9905a63b6a053d32d1c3d010e012807500261d5409485b701ca29045428ac1171a2e1459f8b990d8a20544688b7b014e2cac0218b610962072414589fb13f2265c42f89a31926241409f8dc71b0630bc2ff897d14c64a6c3df8bcf162a2ec40e092f2851712c440a86c511a22b045428a41107e106409f896d1342138c2ff41c98962196c8fa82c5039227ec4fc89ff10be268c649898b185e17fc9d886bb0f7e06ec88141c98962205436288d1107620fc77687bf027e21c44b68987112a3f2435d811903ce3e92021c0e5014e2cac5bd80130eaa2cfc0128b99102a2e3403a8b850d8a23445608a85148204a42db85c70eb218c42f88043039227ec4fc89971346324c482813f1b8e360c4be8a6310e6215446f828b162a44b45e5810927123c5c293807d1dfe273415786e9066e3d3a145c8a5064e4bcc4bf8921019605bc2d9808b001e0a920e4c815107e106440483b3108e05fc4e686e70a5e3c920bfc33d1abd04fe6648c931b0615c2021c8150b6e196c8fa867f0d021e9418f80db027e27ec4fc89a319263c5c9bb823d1a26010a09fc7a5107620fc3d88419205a0ecc42389cd0dce14bc7aa40a781ca2dec0098755167e00945cc8815171a01d45c286c511a22b045428a41025216dc05389fb13f2265c42f89a31926371c6c1837b02fe04fc5b0929b185e352c60b8b150f7e16b4779908710de358c426887703ea06dc4e690931e562faa09fc12901ca2e3403a8b850d8a029c4fd89a3132e371c1bd81c91ed227343ea813e8393004c03a812901ca2e6440a80a713f2324c5c68b850d8a27ec4d189971b8e0dec0bf81c90f8e1f2446e81dd2529072603a812901ca029c5c68b850d8a27ec4d189971b8e0dec3ee89cd0306328c386417f8cb647d441987a5063e0fd41f240a781ca2e6440a81290b6e0094009875500ea20ec41f87b1083204fc0c18343071e3da485d8f2b23ea424c15a81db014e18b40e4413f9c7a16dc6f589cd0f4a3bfc29791f5218d039609485b7004a01d400987550c62039451a8ab514f22e0459c8b87102a2dd440589d713aa277c65e8c931996241463286b51316399441d883f1a063f2461087b1083204fc59290d91f4a22841fe8edb0f1a0b5416580db02fe2d6c94d8d4b1d4e2c3c3f990c314dd05fe1d98b2515061f8c56e8b0f074a306209fc07501ca2e1c40a802500261d5459c812916ea202c4ea8c65107e106441d87b113ae324c53c8ab5146a277c4c58c210b6e0ad42078e3d1ed214044c640e599b20a2c989817f02521d6401280130eaa20ec41f82fb027e202c4eb89dd13aa277c649893b17e61ad44c593a906fa039453e8a39171e2c9c5ae8b771dda298c4be8fc9152e2f5c2b990bf199e04dc2ff40e593be262c9d489dd17e6275c664883f083216dc3628dc7253615a468186c513ba2fcc8ad89d7199233dc649883f23fe21fc2b88b03163e421c75381c701c90df69d48c93262620ec41f82fb06fa3324989883b107e0bec20c86c519ee456c68186050ad32d8c2588ea709c73394089824f141904fe1459313004a20ec41f82fb08321ec40bf81290026202c4eb89dd13be324c49d8bf313164ea4191860709c629f451c8b8f164e2ddc7768a6312fa0ecc7e48a9717ae15a42b98ccf21ae13940f0813f027611b422287e307ea2c44193905e89c7277c4c593a913ba2fcc4eb8ccb199220fc20c883b0f621d643628cf722b6340c6e387e309c62c5c5968b7d064e0ecc5418ae5074a35a48fe8fa508f616448ac86f689c7340c36289dd17e6456c4eb8cc919ee277c4c593a91986324c65e883b107e0bec20c827123fe21fc2b88b03210e121407288c722d21afc1d98a8315a20e94271487f964621fc58647e38be216dc946912d02124e2477f8527071a489c7ae8c988c0f4ea46499313107620fc17d91f50f4a036c303837d94fa28e45c7837d16ed181e8fa87a5262620ec3d8902d0d02332441f82fb083216dc3628cf722b6340c78b860513a20ecc4234605a3ea0b1432d93a9192647fc1be860727610a2e66c828a8bef20248b2428b82520094009875505162e3c362880b13ae27744ea8cc917e61ad46e3837b0bee1fac99086051ed2274471e87d58b1e1f540c082488c0b0a2c012880b13aa1ad4009875502522e3c36289d71992371c4ee8bf306f617dc3f59321083221043d886050fba27445f5914d084637423eec6e9057230241a08f570f0a14b403b878d20ee3044353821b012e4c52302d1f50f4a0ac481689d10862176a2fbc83b107e1ec420c8e3d13a2060c1a18f69217647d4207437b8b6e14bc78b817b0d02195a145c1290b6e009403a80130eaa205441d883f0f62106440589d719260dec15a828a881f1d54191840f039218b41df920d088a054c89645018dce14bc724914b26fd0a2e40a883f083220ec3d88c9306f60a2c207c7a30a4e1f8c2b0437ba3ea1e9468742c3815e02a455484b109d90ad61bd8d2f218e3bfa0bfc02500261d545a0817f0eaa2c6c40a8b3b154229945108d1b131227b44fd897d1a0620fc59b8a63138a19cc84d417f8026)) (q (ReplayFast.packedGroup 6 0x3c8c597818b0b22171c2db87db0fba2b9c40583a713ae27746648bf31b8e43543ea8a8f225a0f240848eb11dfe3c5c913807d1e4e0c84837459196fe2cbc7918b9b16aa19bc4058605081f275c64993b0856701d43ab84db00262c045ce81850d0e2e245c886c5173629245648b7f0566171c2078b19259e089c1d18aa31d6220343c687990f3648344eb89dd13aa036c6648bf30d6a1bec1bd859116ca18cc77d8ed88b231a943538590881f2dfc1e0868717122e443628a4915920d1419a840926ce3c14573880b074e1f8c4eb89dd197a33246498bf31b8e43545e58a8f0d5e15fc2c3840f258e3cec73289e9105e19cc88b440f86f630244e442b38782061403a801317122e443628b9b16aa19bc40589d71992324c6e38e73172e103c58c83a30565103e40589dd17e60cd42048f0503aa192c0bd81831dfe0e3678b8249139107562048cec830b01d40098b8917221b145cd8b9d03aa2cbc32385b71016275c6648c931b8e0e3458c89a51bda1e3479d865b0ef6390c0c2438d80ea004c5c48b910d8a2e6c41587551016275c6648dc713ba2fcc64986470b6e07545ce83b9108e44b494d8109081e46ec5cb838d08261dea207c7fb186e194c0fe840e908f0ee42db86c50cb61a048fa8e7308264dec5cb8f17246120ae00986470b6e171c0ea8b2f173a3c8c03a8b8917221b145cd87571602062c26d87db0fba2b9c40583a713ae33246e390d5225a04241e48eb1244e0e321e4cb7f173a324c5318879173629245648f3b172e4b744f4882f0ce621bc493861109021dc422683c912b50e3677f838c8fbb18948cf47db80ea004c0c585b7173a2e245c886c51736196c34091f50642104c40589d713ba33246498bf31b8e39cc4178b970f1a3c5c3ea906f13911f561d68a528c8f004c0ea8b2f173a3c8c03a8b8917221b145cd8b5516fe19bc40589d718d6324c6f693b10c8e2c62386c23d09f9191e1fa86050eaa0ee43ee460596fe2d545cd880b13ae324c5318b8917221b1466492c114922b241fe8d63125a20bc4ee8bf318d6275454687571602136c87d931908ee0f7c128832d1aae339487f85730b4212e21efcfed25222112118c4a519c90756009807517122e4436287db163208c40ea92cf07be1d545aa85b70ca2143c5a18b89173a2e5c96385051e760f043628b9b14922b245bf92dd08f6202c6cc89d70442324c43c8c731de61dc43db8f5283ab2fac0ea8e49241a27243d18e5c87bf2e745c48b9b1e761c34967423180262e7403a8b9b0cb6191c5aa91f50cfe181420587a50562422c2ed849f0faa272411883df07e1191e32d80130fb62c641e08b9d00ea2e245cd8b910c8e0fd45bf880b0566275c1d18c6b19262c04419875517c62d0a323c65b00261f6c1e08b9d00ea2e245c886c517362dfc40589d713ba33246498bf31b8e39cc5cb82b3084233b427f8647034e060c78b935c85672e245cd880b13ae324c73986c519924b044ee8bf3194a275458c8a8d14922b2450288ab16861d5458092d51546089c23b8a3f056620ac74d47db8782004c5ce807517122e443628b9b14922b241a2833508121f6c9b38ae70fc607549638f3b172e211c3aa8b0116fe0e9c40589e913ae36646648c9305a64b9473985470cea445a423cb8917221b145cd87570772474c1b847e397221b1432d868123ea202c4eb89dd1992324c5f98dc71ce62e5c1bd8eff05621f541f847db88120d141e08013173a01d45c48b910d8a2e6c5248ac916aa1f6c0ea8f3b172e35446648c9325821be47398d7b05a619e488b47db80262e7403a8b891736196c40589d7192639cc3ed8b968fbb2d0c7158d8e8fb7102421092f519da13fc2af8183211627223eac64903064e4c4e4438d8b6e19442938d3b1c92036c1c687db0efe44b45e5873f224a2722386c7551aa62d0a303c2a30ed61dc43da851683ab2fac72489c905720d0427f83f103aa05ec77f82488c0b4b1c79d8bae8b23092492d89c9056e176a2b4c34107e10c0e18183ec8a030c9c48f44e3843635f224dc89b2259103e702861c87cb0074846437d9992332c7fb895a856b007c086428b91ae42da0e4c8d9128242dc6b641c1903a3ad209fc867204d04a61a889ea81cb20241d980a782fe211c9e04043815e02ac36040258df615243cf401380ea18c4012804300262e1424d8b988027010c985802500ea4d3c01280432616029c318807500261d540128043027e04a474181c1157229f451c8b3b17162c9c3c7880b13ae27546648c9318ca360c0728d7b134a0ffc48641c18c6201d40098755004a010c09f812926163a0c0e088d11016275c4ee89d51992324c8ff8bf318ca33dc8ad883b107e1ecc6928abd0ae22de209fd30b279204fc96d8e4125d104fe9858e83027e2ae453e8a3916762e2c5ae878f101636644eb89d51992324c63286b51b0603947398d7b182e06744868d6304420d3442285ad123d04fe98581c1027e12c4753880b022627744ea8bf318ca3394640883e827f2d7c5148aa9027d07065108aa1167a04fe3d9883b1f6e4d22094c04326160094009875500ea4d3c03a930b014e0f04741863102522ae453e8a3916762e2c5bb878f1b32202c4eb89d5197a3324649887918ca39946c18c0f01ca35ec41d890d08e212143dd87b90442235c49f82a30a2e1dc2094c0752616) (q (ReplayFast.packedGroup 6 0xc2639e83090e6d424e2c0857d0e6d423e94c8eff0f0d4236366876a9a030d0c680508b902a473a842c2e3049541de0118fc0a0eb1e8436d8ef4a0db1b6c15887a90f11417e66087110aa601f24b7c81512dd099e2e19323008a099a826c06f07e10e3e0d08181071e163c04c41a1813e02840d0503584860dda814c0ed06c12f0e5e18b4c919728f45408abd1195409e51a8a79156a232a810c049008a187280ac31904c20a527fbcb8f20da2e1a55dc6df15750c0e18183f0806f1fcc01b4feb8f1e2c4a7f1c12d1c053f4e4198edb10fe1e3c95c44e9868213a27e6c8d50e21395e32c8e570ca5364619d842b1b213ef69a58a0a9a3b049468e4fbb8aba128a49cc93910653ede7dd8d5897b720543378691107e2f6c6d04f9f8a5a4c8c32b4f8fa36a070242ec5a110b93ade3d58eb69ed30c041474d4580ee090c60649c99a8a27227aec3352302461c1b98243020601f27acc71701b61c4a7abd0bb057919ee25a867a9ea721946b18051044609fa7a8c1e70d75068629781a09e9f1b9c4124f4d907e20ec20c87b11c793cd62968fe310493cce40d882117393cc63378c6b192633e48bb44a78db6129a6f7cc6b1926256c6f78bf09383006400e801b1381191e84186469e4f16ac25a8db09e2f0c7411f8d229db3125403e4e3b81de19c42e8486d8b463b62347c7ef0d1d1c0e3dd886c8e031c0c380472b900a1caa5cfc415173d36762d18e3a9b2b201c6ca4d87867e3672208c4111b0d3bee7c9909a9db300ac88f4d9f9f26367a764c81f1e993ad67c99102878b206c1e24eaba1f23aaa477c4b711dd1c0636c870097cf0eb45f34c1b815a306a759c3351ea13a764048e9c9d372024920472b9c061caa5cfc077173d141640b8504893f01ec24f4cb7813a32da740c5e31d0139760ee935a9c9b0d0498a4e438d9a4a8a647c81f191d3906937815c9c77206491441fb864e07ea719c26d202908662da82189c57201c9ec48838da2220a70fc7fd1d9138260bd93ac94df0c9c5374e0590364bca6cac6e51b2937ae2da90849bbf1b648674ddb8be24a32626c8091899374636f8f589b8f20248f74dad8b6e477a6cec809226930c64028c3086630e8c1984d87866646626bfc26d204135f63748f56915314ec4544ba3900e2e8a6bac3372469357e05191449aa714ec8904a938db22a4a037c2e500dd353e193866f1036438c6f64d23877e348a69dc691038126363d0898c9a5302f49db4c378e2230dc3894d13854235b2687c5ad1afd343611d917c99fb156c3884cf79bda33a46ad4cd58f66272c4fc8e5e99a712d465f4cc18f5a1c42639c21b06f1302e11d8c0a986f4d54476c30503721e2201bc3a1006d068e4768dc4821b03440d1810c97e30c943f98bf106e53086362847d0e091c9e20a81b10fa91c167dd85ce8e031c143808726957f0cdc55f4c1988fa2d0a483c019120d301610d80df1b012fbe103804697d73e7c5784be78666495497e4be39f9e2eb47974bdd93da3b6a5e6cb650f662d7a5e5d05d16312f2696d8b8897872d3c3d98b54957308fc1734a878cde393252fd02916c1294e120903c9443069403e4a078a8e4c32501cb0f0d8a2c424e6c2d917991a3e36786d110922b0c34785f8938b14b450149b9877208cc1bc49b587724c5a4c7c52717b90e3e2e2838e931b1b6c250497f903625fa4aec33323e522de6648c9310f222da412ceff094114064128500921b0e8c52d490995720b0c5504907803600744c648b7902e39cc6078d7b0f1e1bac017854707ea067416983eb1ac60a6449f876b22461dc2322c6451c1122ae8968a5106ea08dc8fa487f9e722e52423d35f0b6e194c98d85ec90571b9c2978cd48fc701dc52f47db847a4eea3eac7fb06e51dee2e18a068eaf047c02245db8562176c5e689c88c974e2489646478d8a304452186f68c0f2c0c1d28ad08bb70ac42ed460590423e3a1e4c9a31af10e3631285e486f71fcc2e842b38b6e38ea12dcbf106f1086631190d1043212249b84219a1a21f7494992e08357096c93b41858572086203ac1a903560dca009c1850d0e01d40098b8917221b145cd8a8d14922b243188b9d05661d545a18b7f1016275c4ee89d5197a33246358c93199624145f986b51b8e18145aa837b1e462cbc732838d16320fec1938ded210e35ec4ad865b090a227c46b83c916ca361c7538c170b5a430c42281ff14dd0f2658c86310d4a1a9c92d82e907920e7c1d2842715062b9a1e4c32707f630641ae8221058e03049db93b912fd0e362db832317362e2436283b9108e4a6c868912d0d4a1a9c02c81091eba0e3479d8d991062086c1fa828d012e32621c6d12d02123bfc1c6437b97362e245c886c5173a2d0c5bf880b13ae31ac649860516aa27745f98cc90d0e0f2458c837b16ca361c753824f02260ecc798437b87822d0c5c48b9d0d8a2e6c5bf880b13ae33246c189dd17e621e46498cbd0d0e292456486310d4a1a9c92d82e908460dec9638f3b172e4b748438d9908e2121411088d7127e181a1bdc37b0f923da471e89c8879316dc36283b9108e0cd466e91bb17963d9c11983c9172d1816337847d1b1e2f8c41985d704360fd406f8359254e2c622c8c0c101e50e362db929b225a2f2c353810907190f2678b89c88567004c5ce818500ea2e245c886c517361d5c58084db0566) (ReplayFast.packedGroup 6 0x31ac2d185cf0a9220644ac847d08de1e7430a80f1017e02f44ad87611b39185663585cf0a92420c30a88449bfb37f468b4bdda15a2f7273ece7d12d9033e52880cf1d213cee5ac85a116913b663488ce118660bd25eccbd9029e2d12766cf3b17393b065b48b710f1e2db273dcb4108fa2e1a5ecc14f17b1368e40e881f16d935ce9bd807c9a731dec6d18ec09a3f090c03e4c3184ca30c267fc4ab095e2eca62fc6631ea1315e22484b8980b14e45b88b7d0cba2d4a5f7d0f10da61e7230ad07f06521e7436a895a89f330142e944bb83b61aba243c857126a168481585f91cf6003425d442f9e2e3b621dec29505260c7412541518db2338c5d18429180505261918d38808f0efc02a81490c2a011c3a6927b1f3249bc03e832308b2348c0a8809503de056407c83bd09862fba0a8c59b24ee1f2c0a843178ffe2004235415388520e4a023c3bf02a6037c02383390eaa10bc1b940478eaa0efc0a980df00aa0c5c119804718ad10ee3628d988723121c21d801c808f05241df815301be3b340f786152482015402384870722025c21dc4bf24690e460a4815301be0e44646442f82a6037c1c88149077e3b342178c8c862f05241df8ecd06f210ec69141ab864633fa0a9c1ab0c4618941df8d1f094a054c529832319fe093c18b8b6116ba118c5ad4317862e2d445cc8b7b240a19bc42e4317862e2d2c5a684639016317c67243178b42202c4eb89dd13aa31ac5f986b50ba2426c67293d282a706ac68f84f9077e015407c8153062e47cc119836d009212fc00e8c570502118a68fcd1f01f218541df80550eaa0c8c14a8d23040e0ef268fc149077e3b343aa8391086e323230ac149077e040c0f88ecc88c710a47254317829201541df8159062e49b41b68d22877b0efc02a8d1f00fa0efc02a83230b3633fc2838487008d06ae0a483bf00aa057c924849b01f207bc83c927d0356118c30a90c50c2a49f40a4849b03de01541df815f020e1d341de927b003a35ca862c755218a14242aa8d1f00f918560a4849b00aa0efc0af80f924fa07bc0d592730091118e30a84c108c549f60a48055077e057c07c8755077e01541918599052a348c2858207097e011a83cc05520f201541df8149093607bc0d586af24e649f20d5c2330356006a93ec055077e05240af80f9008e386a939c77d003949be11e831d0eaa348a924c3bf02063c3e0f88f0e82931d540a4443f829e49cc2e8414f8b4616845ab41498242053c1df8055029249248ae8e03097e047421f4149829e0efc02a80f90206052493e93a524de142425f90151c0549f6011843ea4df4e94243922700fa0c74937527b84c60c5c14a5277898e48d62cb850682a315743f3414f82a20efc02a83230eaa348c93792270466053c08e8045090e01543aa859b246a141a939c5390cba2dc2937c29507161112936c0a3013e0c5c14a8097088949261df80551e1e142c28481f10aaa4906913928900f948d61c883bf00aa0c8c14a83331d1e04741308e03097e10fe022823304ba0a4a1c8c3bf00aa315c21f8055077e0e440ac443f877e10fc3ea5231874a0cac070835ea4533324375822117f6324c3638e731af6281c1a6840312b621bc7f390b2a447086c47686c30df548866cc87e9105d487e3fd87ff26d907ee59581fb162927364e691ac935b1b644d6521d9aa60a8c3b843bd8db21d1c1de91e90ff60c2260ccb5518322e228ccd19916a1486e1218712a43305bc9db50b58e8e42d290bc23f181948463ca879710dd271e00e80190036271a903c7f71eb147ce1918d229caf060472b51ef8f5a1f9a7cbc6d91f2d341623685d690d721ac6828710a3bf05bc0fc83d69ec321bc3698f60a3a705bc1eb51cf8dca29428dfc58b0fcd46ee16c82bca36b09041de8370a35f0994943516d808200f48b68a6ca263010401e913114d9468e23e89eaa3332cfc23e8b84976f2d245db8b749f371b647cd4ed18db63b428c0cc0d047e01f2708c03d1cf5159633785a113ae27544ef8cbd18d61ad44c58e651b420bd48158e110d721aec2b29180a30f06ec73d5181837604cc54f48b7901622dc4eb50938e9a424a8becb7716922cdc9698b58a2f3051454851738b321f9a8b2c749002545761db805520293b8654c8ee11529456618c92c2a29b314c5c3514b970e339c5c751458ea6485a89cc23f051d3c663a286d91981126e1df8f18871b16dc1c6849a8edf08ec8b9476d8eda1dba2a0c5470a821ae289acb950d8e2e1a897c4c308d544a63a6828ea24b392432886530a4e05d477f9390a02f090c80b51238cb64a6a24dc5b70936194a793c6cf1e4d44869dc83d69b4f162c6d342398dbe08e4389511f820e0de2882c80b17f247da18fc31f052e0b8c3f3510398a213ba87dcb87162e2a8c57f476d8fd21db2385c70b01b52ed63718bb50039392e0f78e4aa1e72e4c5c2878f1731424e131873a89a7134c1844465a12611941844e919d2229423e8c7d10f154396136873a978b2f143b950e3813e02641a18f569a6b34d400d4de1902a378441d50db8b06161c39b4f579eae0fca86bc22715d91e9615887a50f09434e2c0857d1b29433e40e8769178a397a863c5570fcd430e02380490e792ed62668bb4a15f2d3c5bc8b5f1dba2e52650c0a30142170c650865084d349b4134509b96962d6c5c492bb05e9))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x15343c14a1382ea195a4e9c80704ca1d2c4bd49d18b8e2dfc83c92c512c627b46f649c78f9a1f2c00c49c1a60e4d424bdc6e1204925de3708f5492e72e646f08b9a92330ec4865491393aa31944eb89591c7d241e2d18e3491bb47d43ee47e58442002c509835b033242c2395c84920c211242e94723900a46bc6c382651746300c0ec8399099e4a1234fc6610fde1fa464989591ce2192e3b0863687c347d4325426990760bec41f40d38ea633d204ac6991b7101262ae85e48073379c388401b9f5a119c39e4019a4b623746c6880b13ae332401c80d325123a1c1f08095138e3d9448388070072034c36c801b003a0064024874304d117ce3cb84011db50f9633b80b38f2a39c204ac03901a61b8404a87c5016502566c688dd1016275463280950072034c40292431b160f921f0c8dd1b1a202c4ea8c65102a00e406983e1107a20fc3d886870e5617cc92143e192ee3fc2129c35f06b6066416b9126812b1ec400c801d003600e40698049012a31ba111c5410b9d00e600c801d0036274492d88dd102a202c4ea8c651922237492d880b13aa319440a8039246a0f9201cc01b003a00641f089d311ba4a24743925b1016277c66189d50d6a31944eb8ccb102a25cc48c8e03012a106401c883b0f7e32dc49e8c4b1fe2437c5e3880901da490c1988cef0b4228ec5d082f48073496c41c822303960f0400e801b003225cc01c8e03012a107c62589171012024434f9242844723749448e8724b6202c4ee8bf31aae106411189270036007400c83e113a632944eb8c6b123200e47018095263e094c39187ef0d9e32dc49e884d1fe2437c5e380e72076260c2e98677009a120a111c01b003a00641f089d311ba4a24743925b1016275463289dd17e632944eb8c93102a25cc48c8e03012a27047f883a31d7e25ec1e087e517ce20ec0e5891304a60bb439182770fde24f411190df10de19dc6de49139226107a5f3c8dd24b6202c4ea8c650036007400c83e113a627044bd87e50d6a25cc01c8e03012a1ef43df883910f6071c81592771895270646e925b1016275463288150036007400c8973007225dc8de883f19761efc343887b0d421a748f94977803a006c00c8419196d1f9692d8815003a006c00c8973007246f441f8cbb0f7e21ec34b83e487c30f8446e92891d0e496c40589d50d6a31944ee8bf31276275c40a871b003a006c00c8973123200e470180950fca2f9c3fb880924860b247048421127a32dc86f8bc71fe2415c735895b0d8a241c93789c1234e12c4026897709d6004c7e14e6b8fe20ca4195884d154e21ec3df87229c13237492d880b13aa319440a8c9192f643141f2497b803a006400d897b25124e3c7434be7803a006400d92891d0e380c04a8be71fe2312c565897a9897108473547e5803a006400d83e111ba496c40589d50d6a275c40a8e03012a1b3c4ad83250fca2f9c1ce8ff1084218144bd47e5a4b6202492184b50bf217ce34883e487c30f843f285f30b5649da3f2c5ad24ed17ce1f088dd24b6202c4ea8c65102a17cc681883f083223749448e87101627745f989d518ca1f944e387ef003a006c00c89731232202465b92431fe216a46488acb12ee27044bd8eb11fdd17ce46e92891d0e496c40589d518ca27745f98815003a006c00c89731232202492186a10fde0b242f943e18fde23749448e8724b6202c4ea8c6513ba2fcc40a801d003600644b9891907c2490c16485ad0b56382435085f38be6312a704c019003600741f092430b5225dc2d585ad11ba496c9448e87101627546328815059227745f987e5138e1fbc4b98919107e32444e08eb107ca38247768fef12f5382600e801b00320f8492188dd24b620544b992891016275463282c9107e106441d87bf0072380c0488917083e3796646818a992312c47538725038e2a9a1f0c8dd24b64a24743880b13ba2fcc4ea8c650fca271c2cf89df1316330c49d89d7199232f440a871b0036007400c804912e6246401c8e03184e324481089c121be1a1c1f286ad009a0e9c41d883f00261ec43df8419217a430c16290d5120e3c1c36d87a100fa1e1440187131c120aec1f08de504891f962cf925b0e36006c00e80190092380c0e08a0b0d0e17cc9218809184e1f9260fc501183d4a362288518a37b46f446e528991ba202c4ea8c6507ca496c00e801b00324f04210841912f6208491a527da06e2a7c35d52779012490a0a4c74b02913ed68b886991f6949ce3c691f6a4df027404c809b100e034c24b874f094e271c40783e518ce34ea924c5ab0da6256a91ac01d0036006441f8ce1191e1a1c8f9d24312ee20242de9020a18b007400d8019196e2f9c20c880919c2490a861cfc9102a39942428bd71ef221da84dd1db261647d437087c50f4941e65aa866f1739416619991e89f33048c08f8d3500891836402860d03b60c227a8c0eb0ba121b640f886d10753a461fa91549ba31fcc1d2835c9b0f2e8c26782650e8e201436c90f7235e361c861833d073637447f14dfb9bf6202a6cec8270bd1325e64b880c85b701bc0d986e70ab6117c16d807c97f316e424885ed00de1c5a5f7c81117f21baa4e4c57b1941185641589c8801b324c63588190b46455441785cf05ae06642a48d6310aa01b4446892b1376367400680f1069e18545f7895a801b003405f90589b3b) (ReplayFast.packedGroup 6 0x47ce3378d58814f20240534cab944a20dc655417982f202628f8cd0d23d303f41b951bd9e663c8c59643e18b6e14bc24883e0932b16844ca880ea30f163c92c8c08a2f7168465850358bc640d48fa4e278b42389c407431f86820c7a043c63f010e14622e4c7ef0fd620bc2e486f6a2df1fdc3ff8399042646425dac039232115964ea856518ca09a208ec121023a2ed2894c195033a1aea219c10708653f163308fc4a0c719cc7385053822645c27f4c08b011a1f027e1c6910cde45dc4af8c6b12c631944c389ed107e09a47e48833223a2eea08fc11f247933ee67d835a8e7b494c214873d1bce0e2c74d4fb5882a1112731cb7720c62dfa723c7ff1cc6391a75bc9c70e75142e2cc850a976b2ed404c4e478dc61b9404c4e33899e3a324e4cf3f13922e52680c3f106060af24e4c82316e1251e34681c0916f12c47238d4a9153006409084291f111196371846481bb037404c4215834e3fa41f682150579049e5978327163101160938044912f15b415188df128e024434e88a887c720141998e1b024a3a3c71942dd8e9e3ada133c26703162baa133c26715e62bd457483a5159a0e7c54a8a5907820cec21090cb15e21a242d482dd15fe19841f1898713f21aec44b8b0087c720646498959106618e41fa816507dd0b7657a8421073e2ba41d28acd0676432c578826715e60b74403922d0226469450b42dd873e2ba41d28acd0676108416e90cb15e2099c5798af913920f8c15c820f116d0f8e210826715d20e94566839f07c64d724e4c301056e22de1c98afb02262c0441187b31f690f8e57c8af515e60cec8658af10d1209bc1c9811302422c043548ea70032207c5768599097e3ed43d887b30b1214ac57d42dd803e047416e426795d20e94566839f03162bac19d842104ce007c08e8d0105bb0e4c1cb830120a5099e57a8b0115d2062c5758421073e0e94566833b21962bc434886311f860f8c67683eb02f6060416e912915f622dc715916f06420ab400c89c726ba099c5da80db13921f9a45bcb0124fe2be216ec42106762a5416e8eff11aa2bfc57d8af70d8e22dc8b7c8071c560e5413582bc87c73f0c57a8b0115d2062c5758421073e0e94566833b21960fd49068aff22de0f8c70a8eda8a9f10f43f343e38f1a0f8c293854f0a462bec04c878f15ee2a4c36f856180261c421f1c78d0b6e194432b80650d5e15ec2c383e30ac21e1c24c917595f61e3c57b4897902a1a446c58ce104d245a420f8917112e22d404881e90ae6399442f8118a2df20545788691152a29645778beb0cde20cc4f689e722de27c27e1caf516022ba40c58aeb08420e7c1d28acd0676432c5788691152a296432d8aff102a3f0c1fa920d106619fc4f689e713e22bbc5f5916f92c6217c6328cb11316420c8158269230e1aea7e1cae903162bac19d842115fe0e7c1d28acd21962bc45808af514b23f0c33f91e115dd3f0e574818b15d6108419d83eb13ee33b40bd8fc315fe196c57a8b01073e0e9456690cb15e21a44342807d050e0c841568afb088a4d740f086bb130e26146498c651ce634ec57b8af90db244be24887169f87157c0378fc2a25313fc415935ca0a7201c1374357923e264c4af8c1306ae174a78dc6e11e35341668285069c272c243488b18981745d431c430d80461b7c6054039823a0c3401c809886731b647094337866e0ce404c473982060ec41b940fd81fa0262278c4f125650d0e2c386ae863f0d0c04c42938e72414c89783b3049709943a58ea90c3607646b0924d247a1b9439d812b023a44a491b8059063e092c149512984ca1d2c39d91fb00320c6480a912909ee42143f3512f8e72414c132874b075e47e492381d91ac2493491e873b023a11645f384c700b11ce6132874b0dc61ce41d783331ac2491a39cc74b100e0994371873d09861ce44e38023225d45461db9274a25f09943a5832307660ef42148c0300b247c47254fad80461b947d650f78d8a1b1c5c889d3172d03d60a28147017603d283bd0f70e7a3eb49979076a24f1f1c3e48018a1bf16fc4d650c5909211d45e750c38f921f1c858c429003140963fe85c18f0a16043c445bf8b8216fc04c5021876632b27f8c55b0bd53f562159150977b2ef430d4647999231ac3234fc58d1a27d27e1c3ed05ba069c03e40ff81fe02627afd20d07d931ee7af91088abb1b6469587130aba45ea0f9c07503e5170e2e18c7a8ad30ae42b44f078f7e106c41e4eb18cc23f147624e878d9e3f52742c5bb0b7202643fe8e6b892e451271fc4890a05382638987110486126403e4e0385c6091a6f3d0db06112e863a38ba081ab200406a4db9905e2e726c6d0f91469362653d88309ae7454c3328d88996f1fec1b842858e6e0a143a04c91884a00622e2c5c50b860262637c61d0c2e13243174c6383ba3a125d0c6d923d1026e199809d0aba157c5d083b90136097c1198c038e96318a5d0c1010b7617b204dc09b066602742ae85530772026437185b9225e2e84083836d00b245ba5f3c80724aa491a04dc33307720dcc1b8810104662f9c04cc09901352f9e1dc833306e208cc1b9810121ba02742ae855f0aa61b8c2dc912f08d61794938862c813b0ee47b392271ae5026e04e809b00312e861dc8373136a01bc2ae85ec8bdf17bc2f685b50c5928ee60c92c48a9b1f1437087a30fce)) (q (ReplayFast.packedGroup 6 0x275435a91711d82036c08e472d99564aea218cfa321e63b347f583c5100e495420c869d06663a3c4e3839f0f1a10c421b843521ba1cb4442874922e5221682390ed0b42016c313816301be2f6c5db89ea8e5b3e8c34e8feb073e43cc199843121ba411c21a8437078a201c92a8e8f138e1e3470d812507c609ac76085bf0b46221474d805b0af605643f380df01f227ac396846d1e890f167f583330d3a0e7c1e290538b76386c8b1820726ad32ae3c78b78878b3e8c87690f31d063fac1a2930b1d9a202c4eb89dd13aa31ac43c8bf318ca1ad48299047195644c42d0917b220a453c416910d222644642a48b83156a2e045e49203078a465a829cfa321da43cc766880b13aa1ad41cf869d1fd642c4199843321ba4d9c10d83f50826460c8db85b70732414c76050b186661fe4404930b1d9a42c421990dd26ce086c1fa9183820e3a0c40589d713ba324c5f993b10cb61f742f692e908da18aa858d0ed1d06411c2d0880b2162275c416914f99263f4a88cc78f0f362af49568b8aa20b1a848c150ed96be1e3c5ad50b1a49a202a7f5cfa322ea3fac53f5047969e1e3c5a54fff967a1e3c59c4fa395fe3e8c58b8feb874643ca7d1cb950d3a0e7c3c690f326163b345be8fa30832202c4ea8c6519c2323c41e8b6316e20f8c9964fa396fa0ccc2dd8b63259a202c4ea8c650d6a34ec41d8b8f0f62201c1cb8395022609ac8b880930bfe26445b88107094a3a3406d88aa9b67109c8584c67866636ca414c80924aa16ea34ec82906021a748ba4a7f9fd62c3a414caff15ca1a761d390f286032b843c78adc83a7319c647418788120cd420883ad084232b41ca801f07de0c0410791bb19b9007e0c381d3003d061e06b81d3030d04fe3fb8fa280d701ac5948b2b1016275c6648f2f0f1e2cb2035cb2f165a2cac40589d7192646f4843813f00d62c7437689d518ca27745f98345143a2a74530869d080621bc6b18c43126220a459386c51aca18ac2a1821b2676089c110834d0646247c6878fe704ae2c7c59083b319ca004c2528453052e1b5c25c84db00b120a650e8b2d1656202c4eb8c93237a421c09f8a9d0d3a100c43988e710de310c37689d518ca27746528cc9068a1c6c4e98aeb26760e8c37d86cb1ffe411c96f883c8d3b2cac40589d71996332434e89d30dda0d145958aeb26760e8c88c469d9656202c4eb8c93165a46f44199087027e01ac37689d518ca27745f98345143a2a745308b270d8a18ac99d82270442150c414883f14fe4ab434e8697216520a6595880b13ba2fcc4ea8c65164e1b142a183231aca275c6498edb0f1a20cc843875913be262c4ac8a1d153a298441481b722d2072c0e1912714fe21bc6b18c43127e095c67290ed1fce4a3431f50ed943a2a7459090b3002646fc35f4a7f9de62c8a414c6c50a86359446945439a061ef48a7413f9656202c4eb8cc9027e2cac40589d7192633243f486c50d8e2c9c59489d315d644dc596413f8dee1e64596406b9656150c09f806b1016275c6358cc901da4eac2eb87ef140d01ae2a1813f1656202c4ee893b13ae332450e8a9d14c22b444148e2913d6152c50380e7220a4014361806b164e2bac58d880704ca1d3419f83b7109f35841ca48298a8604fc2e386ed1656202c4ee893b13ae31ac6648345143a2a7453087ef25ee4bf43158a07024a2c6c99d85d700aa188c1db8a7e8a872cac40589d718d603bc2eb8671164504fe595880b13ae332c6648a1d153a150c1148bfb0df61bfc59486c30d8a1e6c09f45439656287454e8a611ac6150c3f792a721e1150e54e8a1d1ac62cac40589d718d63324530862b0dee08847f6860113d60d444ad8f471052213a09fcb2721da1f1401a8aea80d701ac2a58543218a401409f52fd88fa1fbc3158d55044e08a41108fed10ca358c2a585450bae13bc076804ea5f71d1c00952f59016325475f52f384421bea978c7bd18a94bbe907812aa5db1d2c19192e58b3a1f9a96ece85235121f6370887ca5af076409752d5840e0912968c12b025a34d2967d05914a63434961c6dd013137ce33086891be628ca6b7c21b1add4ade110927920fd4ace3f587e92393281c8e44e27901e275c64986771c4e152473852ada3fe4f7a953c0e713d54a8e8b481e8a5331a5c8b486ba98031a5c60052958e8e4a160a8901e801b31ac0069152a1db0e8c80286fb256a3f8416b90eca4ff0cac073835ea4f31fac3f787f306f9431683486f90dee088486252778dc61b949d252758c3e46a2938c04502e20372937c4dd0b9d3bee40a8efa92272074489443f8b8e10fa7e9d2e31fa5374e3488dd2812b1b3404a411d8b8a04726fdc66f1bf53c1e4108f06a137426c8de4d1d867a3472871c17d21c518662df86189fab1714992473986661ce24bbc7c512ed23762db88dc87d30fa418f491986763f522ddc33312310cfe93c8100821f16e419f4101867a043a04cc101013105de0bb809882e305c404c417d82fa0262095c12b013103de07b809881f703ec04c40f981f202620c1c18301310cfe2dd809881a3034404c410f867e026206cc0d9013102e605c80988043008408741878042061a00fc01f030d04be00f812ea4b32bfc91c8b40a49b37bc4eb524395ca2bfc6628b40a47b08d4146828f0ea6016291bc0df22a548d683c8b7e90fb201c43e85110131) (ReplayFast.packedGroup 6 0x223c53181c88e6b03ec0af47338766202431180551a3a45746df85bf03de3f647b580188d3f202c9638ecd095a137c0358e83195e06fc4eb89dd13aa277c65e8c9317e631944c5915b1ace1a7c5c18ab50f2e07046bc919714161a5c17b907d0e63298c469469f895a3b3426f92c71ace324c26d8caf037e1e3c3cd8abd0d3e45a49568675032a20ca34fcd651ace1a7c34b92ad10ee19d44a58a2a8d3f399467986be83771a2433089d713aa277c64986b5131620cc16b89590b5217ec89486bb0086256c31c81bb018a358c1e592828afb1e5c0e0919720fa282a27bc66b1de1137e035900e826f1f9c2cc801881af11f426f409796521e3c592406b8f1a025c26d80d700d643b476683c501b604dc87944318832393c8b843c58e9600d419181d30dc63a820dfc7990f2a2e0a0c9c5830afa1942035cecd00d6133c0808807078a064c096839d04ca45d439884a501ae025c080812d073a093c1cb839f0f1a43cc40689dd194a24ec0df8e8f060106fe026827d231e13b20c9c1bf102a0f1403584cf020213442528097100e35fc00c839d072a0ba40898ba5024a0e7c3a5830121e645d4026880d198a27744ea89df1276319466184ed028a42f42a28ccd032506fe40a83c500d6133c08084d1094a025c40384311afe00641ce839505d2044c5d28125073e1d2c18090f322ea01344068cc513ba27544ef893b18ca330c2768cbb107e05142a281bf0327064c34e443180d60f14096839b0b7e1cca1e2d25300d50e1e6ca880702560e2c371874083a71d2c5ed406b81ae365404b880700d6044c096812502560c0437180350e823ba48ba80db049e0e041c5801921e601342b1881113ba27544ef8ca518ca330c13e8143028a0c3c0f08193088a0fd42568ecd258e325c0f2854b0d6609a434e406b81ae36542df88070c3a12b403584191b661a947668ec1070e499c06d90f303a620321c3c8070ffe0e1a035c80701ae36542df861d095a1a1c6468a7f078a42c44e48ec100d600647668431243e0cec06d90f3001220344e08b290d3e275a218c1b7100e323453f809724ce3a3c626917501b60c0412790f3101a48e44ee89d513be32f47068227127631944c58e651ef22e0c134843080d7201c06b8d950b7e187425683c521623b0433089c9191a29fc34380970ac63b340359267072e0e748ba80db076a093c8798301101a013491c89d513be32f41138c651986262c7328b8304d24a94218cfcb086101ae3ff921f02020cec7a2846d001201ac59243c5900e09b469f8ee881af12b476690f3138e035c87687b109ee04b44038101099e0f1227bd0f3138e035c876812d1d9a1ec44038c4d0e6a0f166438e211d81035e76687b121e6296c4054097900e1e347ff874909ee025c87680d7078a1f2c05a85990fce43cc06d84ad101e27546328ecd102a338420c8441027d0f167ff83c50986201c3a48e8d1d9a43cc04b90ed0f6213dc06d880f14b727546328d8b09590f167ff8749078a296c4e390e50031296e63183011a0a29fc69b90f3012e13dc06d91751aba275c6658df50f1e296c5944df5895a43b47cc8fa29a6f1d246c9842d21c534161d680d7100e319a1e2cfff078a318e1da810101ae201c6d98396878b12947ff809721da13dc06d9175060212b4879880f13aa277c65e8c650d6a330c4c593471d9a4b1c1e289951cca17fc2fc8f2d275200f406387ef0b561e6c3cc8a3700da485431540d781ae129404b84f701b643cc08990ed1d9a0f1475240d78226025c87684f701b61d244038d9301ae011474687b11d9a0f146fa880f21e5035e3a48d9309ee201c4e38f490e763a3436187ff24ee09b41c0838b01ae473c7ab8a7f138243ca04bc749100e13246c98097025a34da04bc78d012e13dc3a484c91b2616fc82880570602036c4038c3b0c3a411c34384ad21e619bc40789d713be31ac4c58c8d0d7229fc2c580ed1a09025e3a484c91b2616fc4038c63138e1cec04b8599086a1f9a27bc78d07660bfe13291fb067e1d24754861b03b200644e382ff202a424c27b87e6a2e710a48a8445980b211628a7c78f0f322a0455e8a3d0ae22ca285fc09d136a06c434250b18d4e1a9400c500f97021e3c5c54feb8eba18da7d1c80f197a12b44ef898b13aa319479681371d993e663488ecc9e5b2e0c3ca8797102e2ad451a8e6500da358c4a98f2d0b2633347664f2d956a29e45c186bf03ca3b3489f8d8a8e67133c402925302020e7439988029a6f271c719812a974b133c268880525a1047e4028ba5255e184c091811f1bcd2e9640287fd174a16fa655c4cf09a220147cc4bdb84ca1cea5dbc29d1ad9221602c8d368e5b0c8c3f34137878a12b440a880f13aa277c65e8c6513164ea47328fc9026e40dc39644ad99562dd209bc3c5101e152c4ef898b275220544ea8c6510761ad44ee893b0cea1cb43dc8ccf095a28f45c185ff0f36215485f88b3026e4a8a396c815101e2754632883b04d220fc4ef898b0d6a27746528cbd0d3a3bb48b481c70d7e17fc75384e10e5a2e0c51a8b81164a1e5c9088bcf1436310c471900f22e91cb63c7879b147a3cb234ec43117061e6c46544318f2e1e3c81343c58be21a4439640db8f1a0e7c34e8fa31fd643cc19983c5100e3a3c4e384310b763234715839521da044c00c826b13221334746880b1d9a))) (q (q (ReplayFast.packedGroup 6 0x2c644e8839f022215dc2bd8ba30b0a09945d187230e8e36cc942817f141a0cfc803814b265e49ec08e457b822215dc1b281ad03622ed41cf8e4114ee3b4c6df925d21d636ca088c1ad03620d9458c89d10fee201c5cd92fb1c822ebc08880210e2210bc6984577835a06c41b28b1913a20e7c8d78e4114ee36fc6d98365163227448d78e41073e06b40d88a771b7e2ed42bd85769c830d9458c89d1002606b40d891f50bc608fc46a87189b7f0444010899102020e5a5dac5b714ee17122bdc3651632274400981ad036215ec46a872c8aef06b4050842126360d9458c89d1235e06c432c80130aa215dc03e831d23dd06b65cd81ad175f1e843c6930b086f2e7432d8bae835b0d9458c89d1086e2e6c97d81ad0e2110de5cd86df0db21ffc3fb836516320e7c1d2801315ce00e41cb8399086e06b438c443786ca2c644e8839f050610dc0ac49d196020e8c5cd4365873e36fc6ba8e6d04822c045cd83a71d6627447208ae700de0d942ad87110fee1b645da4e6da51e0de40378f589b7f2e6c0d88e6d0476090c120807d1602157c2ad83a71d662b9c6df87109cdb06c41cf8e6d06e21ffc46a8f589cdb01bc7ac86d900264a4c38c4e41a44e27461cf8e6c8e17178c2ee8922835b1c2c1cf83a507462b9c58081ad16aa125c8fa84910bc61774340823f063a040414787ad181a084c9038991072e10dc72041ad8e16171c2ad846d173a1a1419181b3035a11146d98421165e27442de8809024a1ccc3528ffd1a6132862e28fd52006195a154d30b05522c645ce9079172e0f045248ac918d6324c41788330f1a3b343ca8ca124053ace3a1801299432d54886819916ca175c2de89ad08da004c38c87110476090c36e81831d650aa65ce8b9b16aa202c4eb8df5173a41e45aa8c6b192620cc1548561869e0dea154cb55173a2e5c83c8c93105e1e5c5248ac90f2a358c0df878d18d6420c5468ec10b3e41547f681f519420c0c211817b03060fac36e82a900fa123c291846b099e1582650c1f517d242c400c842107da0fac0c182bd1c4a32825f4c18117d13b0663585cf12b615247b04ea99e0a0e3a752c74b00253a3619b8802984f20246134c6f900a31ba73ec33325f1393e10d8ac9151a037c1bc83b907762c049288ae69c7f108c1828527050d37d66358c931d7e1fac71d4df18e8a004a6dfc6dd01f134fe3658d39865a247a69bc265051d284e2e281b3035e284c29780dc9a53201c7158f8b072d34160ca8199028d340607d85ea990f321c597457d8f2a15f20c9c80907661df41cb90b11b66064c30e4ba58f322e949604cf3892a1432657c31f100532a630a8f7123e931160838922806f00dc6224c879bda2c62298c7850f1216042984c63885a10ac00c4117822e04545d94c5d9cfa0bd25fcc09906e52fb63ff86e50dc602648e74bdb894a3b9a27cccc918d613e437d4ba5975a39c253fc3ad066616dc1b993890a5e149c982809894cf1f143c249c1a1ee1bb44e98b9104e22dfc8de8b9d165e0d145648a49151a171c337880b13ae27744ea89df1992324c5f9898b258236e453193b10f36358c43783f51186299c0fa85c51be22702533c22b07be11dc37d49c187721714360807b00ee389469c924101a2194a360c5c5008e0c8c1dc9165235a299c36087e70f62449c390939b094a196428185270c5201f481c80fd01b91b062e2858b0b361664360807d003207840bc8fb501fa2702533d2330b3647a403e4a5b94b60c0c32986570afe006252dc18117d928ae40085e49247248c1218ca90bd60dcc248833692470dd44918378939303cc0058d289383076406e49238ffe2fe419b488f998a317491c47318dbe4b0a345c6611d951636345865f0b1a1ae234fc7150e321b7c36e88d50f5a10340bb8d008c33474408586188d3b19ac437457595b203b45a344df8dc604aa257c9f91a750036332800c895b248c65f43018cea325a0afc0f91322057a17cc4c11c7d072639282f90e4106fe8798097938207242ba888f0602137c34f84ad1ffe202c4ea8c6513ba2fcc4eb8c9318d601ac0df8ecd258e2f246b286970d3a19d47798a63106629fc04b819926ce40c482341c9938201ac74184df0d3e12b47ff880b13ba2fcc8ad89d518ca275c64981bf0e4212bc76692c70392359434b883d0f1e1a7455e87309383137c34f8fff101627745f9806b1d063b3497884df0d3e12b47ff880b197a4b1c7328ecd039201ac74189dd17e6456c4ea8c6513ae32bc88c888f0602137c34f84ad1ffe202c4ea8c6513ae324c0e4883f0832453c0e3833b1d4e0ed486590ec911f01ac74184df0d3e12b47ff880b13ba2fcc8ad89df1316275463289d7192632f4657878d111e1e3c4e08ecd258e272441d8e65107e1ec488c8419229e45a460081c706761afc79e8ea70b16004c876854f0fce0fac40483210636110453382bc9393137c34f84ad1ffe202c4ee8bf313aa31944478ecd1aca4b1c4ef898b0f1e270455e806b1d06456c66189d7192632bc3c6868d0d2e3b0488c80130cea079c53188330d8206642c589c90f621f9c191917501b6349a4e4d15b11a620f24e0c4df00d63a0c9788ecc911f1a7c2568fff1d9a07265c18797102e2ad440589d518ca27745f989d710f2324c26f806b1d0632bc0df92f125b635e450581c1232e388417b84ab20fa) (ReplayFast.packedGroup 6 0xac10186ed033605948778bb50e361e3473c839f05962b8c07683a116a22bf40588c2b08b10b2e0988c9310360fec41989a50a96332c19383610056066c1618165179e23ec4288e7882cb332c19383fb06c2324c40d88330336269473c890505962adc1eb81c3017a0594332902902de228c47e885119960c9c1fd83611926206c419819b120a269416583d7017a2adc0e181650cca05bc45090290cde1e5c1f0878d1cf20b0c1a283a304ce2b6c33785c70832196c40d8b7f180a2de453a882b13a64364080939f1b8e23bc9d3416599960c9c1fd83611036241464989a505960f5c05e8165156e070c1f082031066066c3c680df1cf20e7c1a283c10d9e0e8c1d2895b04ce03cc3618887113e05bc3188c59180a1d4447a87130e2208d4248810101ba264456d46cf99960c9c1fd83611036241464989a505960f5c05e8833033639e45a886cf01e6222447d885195960eaa367cc93134a1e34101879717261b6c7118327120a2adc5cd841b19960fec1b0881b05960f5c05e816503860f8406f8e79073e0b0c09883a100b22bf44e8875113a623d411a8711202a2e34248895b0da21b3c0808bb301ba158c307c04500310f861018ccb064e0fec1b08c93103620cc0cd865b134a1e3406f8e79058624141e0859f0b96030442882c50f2e0b2c55b83d70386059431a816f1146222c0798131074a0e845c98b5116de2bf436d83e11d4a42546608cf50202200c32982350c5a183c06e48518182172c2cf819b0cb6152c06f802b073e215444680f302620e941d08b5115fa0c8c3a885ed0bd2124424c84970202016414b823f046a01f47b6862d02f204ac06e420399960c9c1fd83611926206c419819b134a152c3c6802b1cf20b0c48281bf0eb2080c2e580c110a203cc1d283a1150a2e6c5c28afd210e274c4398b8d11be1abc1e98a6f276e3e9400781ff11b618c47b648db8f7a358c3f790b3117a359c25b89fb13461ca2357c855114a2d442cf865b02ca18d40b78b6f036e20ac32990e104921abc944812b0ef92146649881b07f620cc4d2854b058624141938887111a227c42a908705962adc5c483d7083a18d40b7420399960c9c1fd83611926206c419819b134a152c0158e790586256c10183a501c22a145c290f1139d080e40d832712b6324c4d281bf0eb2332c1fd83611066066c2a5802b1cf20b0c482834511b62e1453c8b8921de0e8c1658ab704ce274c1eb8b81017a1b44367885110a6229444688df040627268aa80f291b7324c40d83fb1066066c4d2854b00560b0c4828327210e41fc42a8873114a223446f89c9276e199446d48f58ffa1fe4400810f046a23d495e4cc18db63d6246dcc9310363afc1fd8833134a241419385cb01ce256c0b781c311b5080e20d841d0406474a46dc97f1c0a236c101490d9926206c1fd88330cd626942a582c3120a0c9c4868cc099f30b1c4bf4cc18c82256a5d9ca8514822eca628c4971d0a17b25dac9cb171927463a8832307660a5a486c6351fce07e4537464185aa492c32048f58532083c71c83d091b7022c0b7487d8cde37b23d6c6e114cd0b0e5608ccb07f60c9c16180df06ba0e94548806100ba0204041805f00fe274481383610442086c1cf890d152a1eb45528a4d14122414649881b134a20cc6bd878d037e1bc432d895b064621f455686351fce236c9db487d90563a9407d825d051d0b0e64982c30f1a2692161cc9307f60f041618bb515590b0e4e887ad154a324c40d83fb0b6e2b244d28833037e196c41585e9225a11b416188f515610b0e2db85e90106020403f806100ba017c1d28a9110fa0acc3108a9715420b0c628880a91eb203c4ee89df1276262c47a8f930c3e1a4455449d18f5a2a946658c9310360fec19383c119822ab456485b7134a20cc3c6865b1562002497d8cf90bda11b4684849713a2203a684c5b70bd217b42488083010201fc03080ab00ba02bc02f83a515220acc3108aa102022aa494a8691152e1afc68482c299f3037c1b0821b1eb21c6436d8e809983324c1fd83c1176b31645584baf9022314448449d193ba24ec47a47ad992637b43378ab08c831bc47f2457b889a41122bbc66b192d0d961998e1b22c6432a154c333232906b640589d718d6420c7148e3b21cd052e24491d10bd50476790809882230d945cd8eb3173a044432d8b7f035a0aa48fa811d047e1b6c38c930b0bc640f458c8c9707f6052c59742a9973a203c4eb8c930552321c9d8824107ea4eea154cc9318d62d545ce833b0aee20cc1fa82a88aef2e743f592c71da2173a1b2cb9b173a044432d880f13ae31ac1b287eb1e464b1c19d86db20ea263492d842d03020e3c2c786870c82190c9da90b109762d545b292c51b76265423680df094a11ac06e436582222e745cd8b7f101e275c6498eb30cb620cc1fa857716aa0d9419d82a9855241d44c6925b085a3aa21b2d35106660eb4686837301be0d943fb86d90dba4f5a2bbcb9d0cb604445cd81ad101e275c649883307ea3acc8fa814b26a20ccc2bb414b9d6606b48fa82390cfe052c8d086dd030506b65cd8b9d0222196c6a381ac8aef090c81a871886cb2e745cd880f1b76275c3f58c6b192633e42eb41ad8f1a1e84985882e829747d43408cc10f5a102c606849104720b640c1831f07e104768fa8681242d04461b281ad0362)) (q (ReplayFast.packedGroup 6 0x1f439f80fd0ca6092404f85ca81a32e6c0d68b2f1602116458c801304060444415807b0642489c1f4906f0b8a202c4eb89df18d6262c271856701be034432986870b961f243f3858b16fe48d435c45cb96aa42c45b292351b41159e0d68b2f17362c0422c93691631138e36d921a88b3001c1d18c7c87d301ec1e9d22714fd04460d68b2f07a647d433f811107d2178c0c58437a44e0aa2088c3d323ea19fc0888203035a2cbc1f4818b06660eb427e88ab046e273404c43e98e1a0d761ae8b9a87cf0cdc04e43d382222e245cd804b0cb6080c0d68b2f14922a345648b551016275c4ee89d513be33246358c9317e6262c4178833190e1e643cd83f507fe2f3c6b1892f129a2dfc71291ad066e34b41e986ef183211dc23e916507be07d469f90550b420f540f083d717220f7458086c11932497419191ad066e431c85f43dd9aae0944672857309710f5e370910087ab159c35d43d3973638a42eb85a51c9e3fd2101c1ad165e2e6c101835d96320b560038d5084073bfc20a820317361e34025880b13ae324c91a882e84071e845c48b9b1dfe1e343f1810908da202c4eb8cc909c61bfa0d6c33b035a080c3fe86e70dd21ddc3bc8183209a195a101c203056e108c3e48eae840706b410187a3050d080e10185c5035a1e340258b9b084a496c29690c30f160f741f3843714b5080e0d682b904063024893842525d5080e3ba852d192238f20d6c1ad06821ba41ea87d31c7e1094296925a835b0b545aa804b173648d41eb8b891016275c0d687ff064a0fa477a90ff216241520d6c2d5246a2e6c025880b13ae324c41983f517d2449c0d687830dce060c67641ad8a5a0d7477a80188097012c5aa8f3323b64b1c79187eb0fd22e6c5bf9235035a0f4c1eb880b1c52275c4ee846d183231ac5f991650ba2037c19d91db0fd211643e98977040647745c886850b36172c3d891270e4210940c0838f03b612943bd80dc8b97263c3f3854f0dce10d40c183ec88b3149c1ae920d00fa38fc5f48c2d0bb50f5e088898d20ea20ac101925b063e149c212828687a74b1c79191db00f23fba0d6cb9b14922a34564878d0f423bfc5c481891b3238a46fd847f05a6445c11081ac8097476c9638f230b6e0b5477f868102f6103402543d18772337216ac2d50dce1ba40c1835d040636b48fa920d0bb50d7637386e903061ffc3c08527241a0fc216ac2d51c7e0d74293852d241a2fa400c435d8fa632a216ac31f068214bc65442cb8db61e846f88cf484eb1b345cb42038fa618520c8c5b71c92194419b85270139012e32b8a5b0a5e0c7a003c34503160644138800502ca00b416189051926206c1fd832707822dfc62c89a510660b542a588550c8222944ad804b000e002c0fc9120832300146498a6316fd012e649881b07f620cc0b2890512fe38140fc8635000d00160b2802d1926269440d83fb1066152c16a82c304060014025885511fe22340988ccb064e2b2c32083ab06ba256c2e58590809719d45bd40058406059410d89051996324c40d83fb064e0d144d288330f1a0b5432d854b000a19d475f866b032209d456583d314de0e7c133841903f20c8c53a8b6716923a9454182971a462d640258b3708b2202c5ba822d13ba1c64462893b08da25448ab40059926269440d83fb1066152c0b282d5005a0b0c482832710aa21bc43988a51186237c00482710c82256c00282cb000e002c0fc83d107ae10740b7400782ca324c4d282d510360fec419854b058600b443988df10de230c42a88a5120a0c9c1168d7b276e032c0b7808b038633e2002c81b07820014042800714ea08b462c8d7b2431116616a802d120a324c40d8d7b0de24edc4ad88df0b5a16ac429420399260fec1e08203001209c434e845918b229d416544599926206c1fd8833180a171c0048271134a152c0b282d5005a0b0c4828ccb064e2b645b383a51dd641946ae885510de11644ea88a5118635ec3b1469d84060024649881b07f620cc4d2878d02ca086c63586311d4a1a74376871908da1b3c357909f10a301644e846af801209c464989a510360fec419854b02ca0b5401682c3120a332c1938b4915aa1abc77983a520ca3574908885513aa230c452876398ca08b477691de8d3b18c41018c9310360fec41989a502ca31ac0df87590d3a4ae437a86af0d9f19bc6838ada8d5f332c1fd8ad5074a419422c469d8b6e171c64989a50f1a206c1fd88330cb606fc41587590406002475286310646152c0b282d5005a086c161832707660404147825d0172116452a8adb15ba3bcc11086f110de21344ad85ab15ae04ac0c944599926269440d83fb1066152c0b282d5005a0b0c4828ccb064e0e94775885510e642cc87788a511be357411093b713aa05bc6328eec8407324c4d2881b07f620cc2a5865b02ca0b543c6802d04360b0c48283271eda2dec101887d1de62d4443988df15962bf4320832312b60ecc14b828f00b2097484f8b8521e608846bd882b276e02e435743e1876634da165c1651926269416a881b07f620cc2a5802d0586243434e42039d663a947a18b8482cb332c19383fb06c200ac73c82c3120a324c40d89a51066152c0cd82030dda0f840b2885521de229444682cb074a256c3b183d107ae070c05e89c902dd0b2e19383e10586324c40d83fb106626942a58ccb06c2) (ReplayFast.packedGroup 6 0x375c02142cb8f962f9a155c33f2529080e7078233021d06b60808489145502b60568aa91582064e56480ab015e2ac43488dd70d7d02b656080ad074e2a441d18a99073e2b2403f808100be020c02e806103262a5c13888091c360494127916f158a202c4ee8bf31af2080c55e40ad86ba2a4456081ad04360f9c15580df015a0eb46c040ad959201fc040805f010601740308193152e2b0440689d50d6a2aa405680a913ba329413e82e70e3e0d745488ee7155a0aac49d89090f662af41388a991dc203b41658aa487cf2b2403f808100be020c02e806103262a5c17387b3157a1ec405680a915822b1440689dd194a09f4127827110120f9c1d68a991dc211643d086db153a0cec2108e3d1d5e1e0c626839d02560adc295801887cf0d7454880ad01522b04562880d13ba329413e824f13be330c05583d3153a116454c83331c2e0e621e9c33b24150d7605680a915822b1440689dd194a09f412783b506ba2aa470d85f71532116454e435d95922b04562880d13aa319440a835d107e1a44558435d80fe020402f808300ba01840c98a97015a02a45608ac9101a2774652827d05ce1c7c12789d50d6a106441c928115520ed46fc839285cf2b045648ac505ce3c3455842e795922b04562880d13aa319478e8419015a02a44ee8ca504fa093c554880905ce2a949408a91015a02a4560880d13ba329413e824f13be330c05582ab028a03b40898a9906660e72173c0ad01522b045648ac5101a2774652827d1552202440a8e0d0d0e27546328f1d0832093c4ef8cc304e202ac7ed8a91028a044c1ce833b0666062c54e42b3822645e20c9c2b315322b040c988010ffe2b1422c931115390ace199819383262b1213cc80b0cba168c6a4419380be018403f8081010601741599027158209e410d81931b36232a159cac105ce201c15942e784f2086c0d642b38e8609e436c839f07460e9c54c8a91048608ec74789a7138e15643d587370a9e1c441b9845d01f109e602f808300c2020402e807f0326232c13c8a9915822b1417382b315690b9e1d182271eca337c82542b38db21d0c606900b1a562b0413c8a990746308c236878d0db2064c560827915320e8c56280ad0152329449d827d049e0acc550849723f62a9440689d705862a74649805f01060184040805d00fe232c40b8e671062196c1fa8665155a2fa40bd8e4d19410ace05480af09dd09e613c8ac085570e9c67880a901560e9c0a3427980be018403f808101060174159902703262b148af88cb04f20fd41b880df05550ace8af80df015202ac36c87430aba0e7c40789df198630340a3810315210aae05480ab073e0eec4078cc7152109e64058c951af5064e4038ac503262b0437082039562202c4ef898b2752010c343865b0cc219bc5568aa50b6e392474641ad835a20320c9c2031532020c040807f00c2017402f9009204e064c403897b049e09e465289dd1f422b0213cc227015a02a413c42038dc209c44fb8203049a0b8c53342498f421eb2101c27113ee064c253870f0f5906b6627904a8327064c403874315820e9c1d18a9115320ccc7478ac51562202c4ef898b2752010c343865b0cc219bc5568aa526ce211a0c9cac1100e02b4054881113ba329449d827d049e1b8405480af0f8a1d2481f8740824f12242f541118dc21d04927839881a32e74996914a80272e6c0d682030222034412487fd0ffe1b6c3748b89002635444158b2f1992001c58c809d0132149c9d0804b8bda11b49114013824e2e6c12486db17121b8400986c301a206b45978b551016275c0038b1907720c8c0258b4300b23ae46c7404b9736012c0d68b2f01a209245aa880b13ae001c3618b190772064c91a90551bdd064e0d68b2f1736092436d8b8916aa202c4eb80071632277c4c586e100261ffc068820316fe48d44e0868721621ae42c59232824f092436d86e100261ba43ff87fd0d8603441018111105606b402582ab024e1d5c0c9412796aa0efc5c48b9b20aa202c7d589d7024e011c60c84f8855703ec2f682b30bd234bc9c0849d0c4201942aa83430e5909260d68b2f06ba03441018111105606b45cd82ab0b8a092411e88ed0a4e489c1f3807d01fa05e432981b50d0e07845bf92351bae1aea124c11104060aac2e2916b01a20ee4415832307a6104c65b824905cd0f4e10180d105560ee4088882b035a4754293922707ce0fa41bc42ab81a20ee41018111105608cc7528323051e083c3c48527244e0f9c4dc904307d1092619b83ad24aa32341bc8395041e4e92068cb01035a2cbc5cd80d108b22c62068c0d10dc2080c3e287830a4e1e1478981111056489c1248321205a0aac2e280191cba44940e88e008493034437082030f8a1e0c2938785022220ac955824907d21f1437087830a4e489c41583372329092691383370b6e4b843f1810910064a742f48805183a3ab2068cb010222080c0d68b2f1736116458c80d1049216dc1e98527271210e2124c0d1040604444158b9b035a2cbc580845916320cdc1f485670872149c03e922709c609240bc8373088606d221cc82b066e0194124912723aa1e1c36d8ead14a210e494e45678ff2171412484e30a4e4c248e58c8c89c701f4913817503da06d21f4cb9b1016275c6358b55040604440d680df07d2167c91a85d087d3037c41593890a4e)))) (q (q (q (ReplayFast.packedGroup 6 0x5c470441ed8436021411a856714b208fc03e817183da05c20b2c00514fa0214805821b15262a245429227241a297453081650316275c6ae8554846b086c11a823b14b2159c52e417181fe05c40da45678bb62a122acc085000a29f436c87430e2217642f185dd0ace402c10d8a8d2136179c53a91f50ab229c22b3c085150a0e7c4918a5d07460e9452c85558aaa29522acc68d150a001453e85591966159c52c84191b0e29b22f3ca850436001453e87430db2351411f8a5d14b2176e1d185588b972a14042882714da001453e86d90e8a49d22b3ca85007a01042d491328abb11b43a187148ab32a1401f803b1849137e3728d6088c713243a683b318622ef46c984de810b2a14405800514fa021452c874b08c629d453c8a6913ae27744ea8c9312761ad42ac916d14ca0f5c5408fcf1511118e0428a5914d2001453e846313aa1ad48b683b30e45118e0028a7d0db22a142318a55010a29646ae880f14ba0e7c82c446387ce29a44ee893b000a29f40428a5913aa1ad48b6846314ca156453c83bf0e45156601d804120e515560028a7d006b1b643a58265006a05448a889c687c7201c74789c7016d02165348a8522622a34542800514fa02141d383a314aa29741f185bb14e2106453a82cd99b2323a042ca85102229a44eb89df1986021452e82cd14aa001453e880522ce29840038a88859b00ec01e8fd6810b010c01d803f13ba329413d821b04fa0b344ef8cc313ae324c5468a69150a001453e8085007a28042aa8a6110420eb4544855914e20f8c52a8143028a03ac06f837907ea489c64b85370cde215466d4559950a29a42d1866522aa0fd42f383788aab00ec01f89dd194a09ec10d800514fa10241998805075a17dc1e9841108420de41cb826b231604aa271c0050e9629f2231c74d0992188c08f443d807a01042ff869115190fa640483b71a390dde1d383e8800b2a1401f8041000a118c53c4005950a001452e803f007613e452c85590aaa29941bb821b048610f4271848b092a0cdc03e91f1073e3092271ca8d150a01042538f6f150110f60028a5d0aaa29945428041244e10f43d5859b05ba1f9c36187b118c10dde2aa8a65000a297427183768ab3010c3768a8515122a3440a8a75007e28043a78eb314ca29c4346866110164b244eb89df197a324c4c58e651ce220cc7e5910e86ef001452e855514ca0ddc24a84fc86ef1c5438c87ff0dbe1b7446a80fd06ed15565428a8d007e00ec020880b13ba24ec5f984eb197e11b42538a8089f309049dd83b90ea2090419182971a1a489c20a87ab181a1c6436e928f092a03e402c44e3a44e1eac784449d8dba394a227c61f1159110e06f814314a90016546800507cf202c5424005950a110c1cf83e714da0e9452a85f714c2275c0028a8888872a141f38a6d007e01047498a7914ea2a2440a90b913ae27744ea800517e631945308cbf06762a044048c890b7e16f47a6868d14e10fa62dd8a54831f010c40c86611d8a20cc31b863905ae14fc0c790ee87cf00f40208a8d150a29d43488ea285871b7c36e8d0085670ccc1329247075e47e46b0927706e506ae7098b0c83270ae4158817d02e6149403e41919bda0fec4f688f1205103d64ed90850f0902be33b8f808087010c56040ad8c3e125c7428a8a81571ff42df82070e25006e3fe801a81530efc0d540838ea6479a040c17700f901763328da48087010c0c98aa8808720240568a950766017454c8043015202ac5628081101e2a744ef8cad0bee330c159408180860b0c63e407f8766092c371926480c3001c63e405f8b0636ca02ec0ad152a02a4041808100fe018402e80af00be0ebc19980f51562011c550844f13ba24ec277846d07ce409c2218aa50406437408393670bda0fd454e865b158a206c0c843e7815202b454a83af01ea2ac40238aa1089e277449d80af09de11b419982411906287c9dd84331e8e0fd45528ac50cde064207ac0ad152a010c05480ab152203d455a8a5301be33c40a340f595220d1402180a900fe02ac02e83e715420fa422185f11022277c6618147028a03d405d91c102350f9e5488333015a2a541d780430152020c040807f00c202ac02e805f09b6138c1f38a97102213e44eb89dd13be2aa46648bf31986051c0a280bb09390f9e0568a9504ca201c92391f903b247ec1f344f9868a010c05680a901020184055805d10221b144eb89dd13be33245f98cc3028e03d406f8887111a0dd4463892904361bec240800f096a095c67244e395622a4402180a90156113c4eb89dd13be33245f98cc31316051c0a280e3093a2aa47c986911591127603f808100be020c02e8061015a2a5408991f9152e0d145268a090be2202408d8c751122225412788c120d224cc67284b9001e112411586fa889f010c4074443808602a4057847d2206204221cc3af0ea64b3a1f4ca91008602b454a80a901560fa48fc811319e205121f4c043175d0f9e0568a95003236cc91f435d903a20fa173c751259d010e562804315320e945488ab1073e2b2440a8bd10d220b9c5548aa50bee19bc54e83fb03210b9e3438691089d064605580af19d620ca021c0ad152a0e7c56283331562020c040807f00c202ac02e80af00be010c32d86610cde2ab45528ea5259e409c40589d713be46ac4c58abd0d7e1a1c0c840439562) (ReplayFast.packedGroup 6 0x4ac8c84509892e1424286857910b2428c8d44937926e1462500c93f0879276e08785ec939f16d41c449cd8dba26448b749c98a0640024e0c233207926e604c85e892ff1b844bf498f820e31146ba810e92ff1f3c3c549518146027c26948018bda126491342039002080a49bc9410ab1006e403810f0b6a09ac00d4609899e1822499c7f91266043a465c499119524ce12f8fac870304041c080dc925301dc8f782df181924362da81070762188449149099a3e13f2173c3af05cd23f63fe8de3021d23d6080880291bb34644e38f870031236e374878891a71b7436f80f891971eac38c41a1833a178a085c8cb021616dc0d0852f0dce01948fa82b11ee20b9487a48cb8216008c0c0809f067610b47ab46459a8e1092299c2b1062910960df882e86d72e6c5c4899f1721042e0c0810b23360c7c21290ba8217042c18f85b703ba076c32288c100c9042e2db831f0142395c0ee864500ca14cc03c818107e6438c1078f050b6e060494f85ed03b60774085836b0725042e2db8181253e17942f681db03ba042c0ab839291872e646bd8b84918306041f690bb0a4e163c509807c915b17140c1865685c310d441f423d82020b8411b823d076203e44c887d5232122ae4178a630cc71e5c3ca843c8c7f18fc31d87230cc6110a450c23b20f50abe157807c807f262401f47fb8ff61fe48cf81071fe2478a44bcead0f0922462b285549113157421e48878a0610f2021c0431765220602190ee800b001402192fc801b0014021800c822f001402181168afb010c2be487d80860014862487b800a010c469487780860014956487380863f0a438c0050086225a395c0050e55191e00280430c8d1f9602187e490df010c002909890db00140218cfe90bb0014021886c890f0014021848690af001402190e690ab010c002922884a7010c129485380863842426c0051a1d21260028f90908f010c7f0484580863d4a1efc00507bd15c602180050ae120ae02191168d1f010c002868e904f001460d481b800a367a3f1c043000a2202351c043000a1a8a300c043000a18023e9c043000a350a0b5c005008605aa3d6c00521e11e060028043227d1de602190188eef010c9014763800a010c7644741800a478239fc043000a446a396c00500863df2391c0051fcd1c7e0218bba8e2b010c00290e88e1b001475a4703800a010c51b46f1800a010c521448580861212367c04315851b0600290608d5f00147f6469d80863fea320c043000a410231ac0050086436230ac00500862aca2f3c043000a3e922f1c04321651776002804317ad176e0028a9e88e7001402184728b97001477d4011800a00422b3c00510911596002884c8abb00144224559800a010c5d84555800a010c43d45038086001443b44ed800a010c42b44e7800a010c4384091800a010c04844e38086215226fc04310e501b6021806c8887010c437444180862f3a21ec0431ac510d60028f8c87cf010c55343bd808600143814377a24e3d5213ecdc31c3109ee8828de9223908d6258885c8433168c714406b80d6399a105c6eb170e2d4c89a8e7b0df505c61cc92d7072905963aa8502824f1b8c372903880ff0cdc03f409783de048c0ae4085841a03e436e824680ff03e41b9404194f620ca01fc00504d2399493e403b8c4a00ec970403d902a159201dc3371002041c0934005810a00fc01d839f00fe2a140028a7d007a29541d38a5901360bfa01ec03f0666021403f8a89007a010410c936708664b8453683f505c2237453885a90bfa29d44b68c9318b100fe01d839f00fe2a140028a7d14ba0e8c1d28a5914aa1d3402a833f0556099480f84df077900ee0b2803b00fe172c5368a89150a001453e83d7012d00ee042800514fa01fc0b28a6d17721a1c2e584c9150a2a2453a90b913aa31944ee8ca513ae324c01f803b1d8a29c48588a8d102a3b6c41d83f50f62424c52c8f01184a297410d8e7c82cb29d485c844113a901fe1f38a85000a29f40b2808500fe297404d8a591512275c6648171073e0e9c52a833308663d9c10d88d51dfe29e43758a8082e3277c66189dd194a001453e8165010a01fc52e809b14b200fc01d827b0436021403f8a5d007600f41d684330886360203fca89000a29f411a8a5902e242e411a8a590646001453e874b068a059454283a514aa00d41f0807f0416421211aca850746204411a8a55150a0e8c0b28a89010a001453e803f0076275c4ee8007194a298413e8f01061e2a4c46a8421076a48340f88444846b2a14532800514fa00fc0208dab2472277410d8227127629e480986d90ab905c64eb8007143629820b2c16514ca29d453c8a8d150a0214544880b13aa1ad421e882714da00ec02089dd127613b42c584eb08da319465289d7192600fc11a817109c629641bb865b1ce21bd491c856714aa434452e4377810a2a1401e85e50bda188406f8cc514a908d65448815000a29f43d887c510762a043588e7282e32a1401f803b0fce0c3c21a832314b209f41d1837714b90596532800514fa00ec02086d90e86402c388846d14ea05c44e3823502ca162c7df84e71a3224dc53684418d6a10f20b2c085000a29f436c87430e2212448058a9302ca1f9c2f38323088201f412281ed866e47c20b8c559010a001453e86d90e861c44248900b1526059411a81ed14ba)) (q (ReplayFast.packedGroup 6 0xe7c6028b671016275c6648c6b0872073423e8b3504b61bbc23b8c930f3206fc3cd89d515b228b459091bd14c610f41ef81f51a7e2f641eb836488730fd42048438887f2dbc5b4833315b22d9c5169367020e4b842199369164246f491382070a6e386c5b98f731016275c4ea89df197a324c632898b1cca25f477682690bb901fe5b7801515e60e9c56c8b670e6a0e7c03f83f5244e102421c8b4714ba041c24c89d71aea324c0878d77008110e6337843880ff1cd45b7801515e60ccc1d38ad916ce0e7c1b983710e724b8406f88d3047624245a3807f091e23fc21f8c8514b923fe1b28809024a20a42dd92530b7e3d1430e44399c2a010200ac735002a13e45b4425b9016275c6498c6b199237ec91085c907ea086c12d401596ce00545a38b6f1016275c6498439239a2dca21cd1db0f321e6c5b38015168e2dbc40589d719263f3c5b689df1316275463289dd17e631ac6648c050e6a0e7c516883307ea0734377847d13a62dac5b98d650a862f5c4e4906b10ed07362e785d701be31cc7fa4015802a476c0e640158e6a0b9c5b48439166a2dbc5b3880b13ae33241cf833323562db44e98b6b0d8a360c6498271068a28b4098936721ba383c1d48b2107ea086c47f8a63002a1e6c27141cd873e1cd41738b6906662dcc5338b21081210841c18bbf039a07ca21cc73523b6011c199843916d22dcc5338b21081210841f68c3792d60e0a533c73506662d9c1cf8b6f145a202c4eb89dd13aa324c8d58bf318ca298c4be8b6d1dda274c5b588378d8a150c43b4735873e2dbc58583a3074a2bcc56c883723b62c2c61b85978c4a299c39a86250eaa165a39ac1ef0e6930de5b78c3716ce2dbc59a880b13ae27540038c65164217dc5ab8b731ee633846b38ea704d22a02627c6f906a620c241bcb6f074a2b641cf88370bee3116590800713ae297261bcb6b14360b545904837968e30148ed8b6f16ae346c5b789ed10660d5441b8da08da3258c490834b1b41120e0cc882a83f31d4c36d92dc829f171c1a683590a72275c0038b2123b62dbc5b98c931d7e332c63585c7145a39c481d814f0ba2175c87e88090b4a15248b3844315b2249c0fc84828aeb31144eb80071642332c63585c724fe30dc416814f1012459c2ba837b06bd053e8ed8b6f16e6275c6498ebf18d627545168b57029e4a5c7138da108860d3c48f857b0da2159261bc9d723b6324c2e38c36988b275c8ed8c930b8e100461bc539106529ae4078b6e910f174c53580f08683203c4ea88151962389c4434159877e03dc0ac418586820612618c4c90b7e187219fc8070db230dc618833f10050e363438f7323ea0e3261bc7450db2125c61b8333067a3f0261bc8070db2200c618c7f91d0a125c78c87451a5630c496a8ddf0db21f5c67a4c31892e043c11d8d2a985b1b7c7354c2b8f8a1f9a4dcc10f1371308e4ef898b17ae40dc43d403f997a2f5c01f4c1d8e621c5a544d2a51511192e4eb89591926208c3308ec50c9606ea53ac6c519ca072452645cb902a26244f689fb1cca1ae441788330b9615143bb485186663c6a13fc62514e907e643c8ccb145a2d1c5b780ed04fe2da41d287eb0fde1fcc2d285a71ba23bac1af840110a211e40fc886f0ea22bca428cc6b10a107e610d8a2d08da11e438c844300da1e343d0856512922db40fc876b0ee215bc6a9485199962dbc1d28b4701da28b42e985d70fe616942d386770cf20d7c4378af3199603b45b783a506be086c516827f16d2136c098885084ff0e9423e881113ae31ac2e990310cf20e9440889d713ba332449d8004805300a4016827e98370e9c8114c0d92fa203470689d50f7a31942f3883e97d3096462184428b2f165c8ae801897af277c4c589d518ca4a623efc7df08892f4630f92b0979f2be40e08afa977b08fc84f40b38ce602ca5ddd08708792ed6134887a976730cc7734bb1819e319a5d7cb1301da2b82564c6e50dc603e48e7402180421d5a562c47d1e5d2b0e017802b0ba92b065cf8f54957b246c8064ab78db61e8461b4ab58d1a319448d883f04d2359c31c81c310f52ace076800c9563319448d912a955b0ffc2f3485d92da217c63589fb1b4a174423b885c955305f41f64aa7a14e1eb2552cb53180a3a224e4cccd13912a863d686fa94a7294c8c84a9f840e09ba54ec8e1019d117e36e845f0e212a663d58cfc952b23642ac4a9181ce03bc4444a8d8b3a1e1a544c5030cc52a161dd911e9503071c43d4a7f89963aea533c10514cd29f65dc880509921a9c6f34a7b87660cfc132926094f31fc4194832b0df6004490a4a75892e388c161c7fd058529c61d1822718ee2032536c7fd0bd129a666486fa94cb1d545324a67877e3c3a532c59b0a19224e18884df11cd142e4498554898f131c2854a1f943e12e239ac1210935165e02a83b70b2e01f409a8489210209744c887348b2f124c2cb850c94c31a343438f75168e3f6c56c4a5d90162dba4e6c6df0db22732511c9f714451c1e36e86df0ffa235438380ff02ee17b403783ec94b315743314317862e0c7a52ac335222129362aa8c4304ad290e36c8faf0e251cbe2fa87870e5e44f2139c95912d90226044827318bd18368388bb918761d243e5860c812b12c404a4a378d0e19547b94a2b840e05c250fc9310aa92826036892a82e30cf40b848598202) (ReplayFast.packedGroup 6 0x2c8443d840912c206dc0f98c98803f2dcc03f880916d60eb45b8801f083210842138b210fb22da427c804102862a7c6b5401f96e2064c4ea8c6516d62d9c8ec8d6700fe20244ee8bf313ae324c1d68b6f145a16ec00f8b2114c63bb44c78b6909f201046b58a9f168e028c17e843904b502ee05d856682232dbc0888b691016275c6648c9317fe2dc2088cb7302220d145b38f7516e210fc173804092c3102419a801516de0eec9b38373168e30144b0484b8ce61e5473346458f2e0ff44f44387847644ea0c3c3ad10121344267826b04da49140228c66822301fc3ac8809030e044413582650b7e0e1a29cc333075a20242dd8c8d088a04b40f9438796de3d1c5b88015008214e463f864482232dac03f824f14ba27745f98d7916e501fe40483ad07a62dcc7bb8a2b1b661064199839914ba2754632883d0f6201fc5b6919716d613441c3407f96e62d9c4048a2b08320eb41e98f771c3629744ea8c65107e1a1c5908eed13ba2fcc49d8db3066631341cc811116d6212c5b887d916d201fc36d8333075a202413880410912184c55f862f0256122c53f484b8ac62b6425284cb098a04ac59a81f5034a2d1c55f8b69109629d2088c80909a20442515c3ad06660e524dcc5bf0572409219ecb6d1b461e0441d41a5834a106419e8b6b0dd22d9c5b78a2d16e626e415c8b7123b6064c4eb89dd13aa324c5f98c651e3a3d3465d87b10d2e35f43c281890f1a1e8476d8b6910ee0b4c21d4a01802a2d9c5b78f1516ad26e619e8b6b034a10645b98b2113722da45b887d996de2d9c51680150e6a203434b869513ae27744ea8c9317e63194531898e834b0cf45b58b6716de28b40d28b6916e2005440689d713ba27546498bf318ca2dcc8ed8d670fb22c2c5008b2112fa3bb4531887694030ae452a47d996de005440689d518ca2d9c6b389dd17e6275c6498a2d210e001c7798b2110ee1a5c7a641a58dd2008c4dc8b211c7a13fc2c781a50f5214c424c87d9094d26e65b88b6f002a31f43748007161608ec3d08717093213f24c7cc9311ff25f443b433d96de2dcc19e841916e2476c00a880f13aa319478e883f0f623dcc9298d94867b201c19e839b04d60e545b8898f164238f415c88fe931f0e7c5b7880f13ae001c1d68b0a91ff4aa49274893838e072c815476d825a187239cc75317791cd65b791d919651bbe1da833b1a5114c697385308d6f0c2c359c1dd0b0e0062305ce430d9a150c8cb81c1039621ea29ec83d05e614f20c9c01514d5020615b82b1032600642908d5f010117de15b82b1036e00642908d5f010246822b6c3310d5d14f63b5876d0da614f42b68a010a2d12fe3cc8440821b043467644898b7e1fe400a8b6f075a035455f8875043608245b48399072a31345f7860b1b662db4088902516d61e3421d443f96de00544078cbd145a2d9c60285ca803f3234208801f177d0c3e1fa8c9682872dbc00a8041101e275463289dd17e60ccc0a187eb0b3e1fbc5ec8e1b101204942dd824f1d1e10645b9883f0d0e187474d84a50e4a2daa0a1cb6f002a01045a3880f13ae31ac0a18b6f00822d1c21c8b668287050c2e882eb81be0aa20a1cc0500830eb4199801516de3d9c0208ad9087e4d9c21992e1131e243411d8909237a0fd4312810f0932448c64b404196ce0eb41998f6715e6122459a804104360bac913890900fa0aa45b48ead05c608dc06f814301310bae5b7801516ce2bcc2448b35009a010410d8c2523b60c045b9880f13ba32947b182eb13aa319409883ad145a14dc25f823b021e0c3c64b865b093204c419985ef2536037c404888e861f0c3c1a283f5059e096c41584410ac63bb42ac44bf8a6e01ec175821b16de005440789d7199228b45b4824703ea12fc4f48c11059e2fa225fc2d111250c0640789df198634141804041809a2dbc00a880f13be330c4ea8c6513ba24ec4eb8c93075a0ccc516837119ba360427e83f5164246f406f85371b12010466281470f1a044c35b86b320222dcc236883f107610647bc813f0ae21c5c5b4448996de005440789d719260eb4199848906e233746c084fd07ea124c6c480410f1a196c54784bf013230743c681bf0a4a2f4a25fcb570f1a2dbc5b38015101e275c64983ad19ba2c8453184fd0a6e46f44ea8131145a12fc0b88b731ee61fdc403871716d630345b444bf83ea1e3400a8b6f145a093c135821316d61c5c5b4879b1d261b1421e8443096a2134948856489132dbc00a880f13ae324c09883ad09120aa41fa922708120104249865b0bda2a3c3fc8a2b021d122610d8b6f002a2d9c40789d518ca275c64983ad06660db42449305040e08ec29b8b6916e6476c5f78b6d097e10646d98ce1107e2d5c34388091bd512fe8ed8b7316ce00545b78a2d09fe0e5459088071012298c5b58f73181912261b683ad06663d9c04c84890e620b7448444898912043c10d8b6f026200545b4824717de0b7c5b686e704b612fc75d425b875a0ccc6d9844503e6073c04f8c670726201c54f414396de0eb400a804d247236ac5f7824f13be2db466186e70286044c1c98db30a561e220e6cd81039a17a410387f902e107360878c9f137101fe27c8af2802b1cd41cf8b6f16ce005457983a715b201fc21f8b47101607342fb8b731ee600f45ab41cd80fe2da439a801516de2bcc1d3843f168e))) (q (q (ReplayFast.packedGroup 6 0x60a085cb9916c64b348d285f880cb274c5c7833b1732027c216810b03020e3c5a983ed0b1e42ec34381db216217144608a1316c6019477f807d0ab6155c0aa899505ea0e7c4b88393027e2fcc12787830f621ca20aac5c51d4a1294844877b02ca141c06e81550c51197e15b842b22b114262e785d101d6215a1b3c6250a1104761b3811c8c7f18fc32f863a8d631ffc56446a98d2a23422fbcc010e1915d637391d48aa308248dd4541952a0a8a024c55f009114c62af85510f0d144e2db8c631f3e14b433f91f50cb2483415886b707e21ffc4e241858dd20612274c5b506763c84274812a89df1b6498844eb86763c6a25ec1bd10f512265d98e60887f1454289888888730ccc1cc88752321107e2208e3687031ba46e041ff84ae07fc0078d6c82af049419d88051fb218742678e9d21960e741cd8157070205f46bf4405a38e418a19ec7310e1228ba189c6df0db21fdc46989910762294a0d2c7ef0de627aa0c3c44310ae222c44340a1802222ea047c541090101fe36e912e803f0cac2b2401596e62dc40478f3f16da007c5858b6f002a01fc5b580a1101e275c0038b2113aa319466481870f7609a478e8f730832201450d8af31eca2da436c874311ba278c096839b21c5061e5b38b7116de005403f8b6b101e275c649801f1616023c79f8ef3145a2db405985f300da254c26f88e70886310c22080071642277c4c589d50d6a31944ee8ca519920c440c381b7011a1a5c8b4883f0d7e071c4038a1b0b262bcc7b28fb916d2138436c87430bfe23745ab418785921a542ac408f803e2c2c5b88b6f002a01fc40789d713aa31946498b67145a1d645b991db1de6061c0d28edb0802137c4e181f3011e1c7c3e9408f80fe2dac00f8b0b16e22dbc00a880f13ae001c5908a2d030e2d9c64991db1de62dcc0d28edb0802110c49883130cde275463289dd1276023c1348f730d221ac41eb8b3514c2286c25e8af283e71a5c7f4883a834b0c4c60281a5003e2c2c5b88b6f002a01fc5b5880f13ae001c59087c50dc21e948ed8c930f1a1e0c19e908716d21d0c19f859d03e50cf600f8b0b16e22dbc00a807f16d6203c4eb80071642476c5b986e10f8a1e343c189d518ca0c4c60281a50f0a17dc5b3818719263bcc3ac8a2d09be220448b833d083e1f4a19ec01f16162dc45b7801500fe2dac40786e10f8a1e0c8ed8b7313aa31944ee8ca504d23dcc1eb92ed15e6089c980431380fe2dac00f8b0b16e22dbc00a880f13ae001c59087c51926476c370882f10661e341fa81938f061e1415c808119d9061e03f8b6b16e22dbc00a880f13ae1f148ed8b730dc2277c4c58c9316ce14dc339885b105e2da43c685450e861e0c35c91891ee60516402873681432dcc050818703ba01fc5b5801f16161aa40a28b211b0e00220a2c6a923b2061c0db868716e2007c5858b67145a05145b681930593275c4ea8c9318ca0ef441d4145814201fc5b587430db2061c0ee81d7003e1e842c782c90f8a0f5c3c1935525da0c4c38c40a1830e06dc3438b71002a007c5858b67145a2da40c989d713ba27546498007194a3194050822716e6476c42d87352602421c77984df1b0902865798b73003e2c2c5b8819313ae001c59089d518ca324c5b4818703ba06dc050868700fe2dac5b38a2d23b2216c35490871de620ec21e88050f620cf4191874b0a9a38cc9068144830f1a1c5b991db0d5a158c0c38b6900fe2dac5b8801516de007c5858b67145a064c39a8e0d13ae0bec6648c93000e421c42d8ef31642137c4e18a1b15e63d943e041878d5a161c354807f16d613444028f96828b13fc18f83ed07d605f415b8aae80ff01fc5b841438d8a275c6648c13044e277449d8ccb18d611f40a1804f074a4eac6b4800482871b144eb8cc9182608841148d5513ba24ec635847d09de13ac2a284ab0c022a4433880050ba501fe00f8b0b188a00545b7801f16162d9c5168b7323b6064c4eb89dd13aa277c6498bf318ca330c4c58ef31ace01fc5b4885b210e21dc220869722d2253441f8419038e0cec35f85931d4e2d5c404916715b20514270804d1d263944579407f96e62d9c8ed807f168e064c4ea8c651ace27745f983c1028616d40c38697067620246448b6d232e35e417ec2f710f50b260d286db0f42129c2488499063e14c40bb8f5e83e71c4c3f383230489073e9728782830f01fc5a381430b6a064c4ea8c6516e607045b6814f8db6381a0a1cb6f00fe2d1c0a1819313aa31940a78b3516e62d9c8ed8d67078200545ab8a011ee63c3475382fb1501053e5b9874f092e129c5478b6d1ee607020a1c19300fe2d1c5b38b730cb6050c34b91db003e2c2c4eb8c931de627745f98695145a27546328833080221dc5b483f511d63dcc34383c108420cec7ed880919122db43058af3070640840e78dcc8287476c5b983c116ce064c4ea8c65107e04461348c2280ff476c5b78b67003e2c2c00a880f13ae19bc649882f106610040a78b6f002a203c00f85751615010616b890b129626cc2028069033206543ce85d708fa0f5200fc01f16e6201c1998b7102222db41a289d30082050c21f86871ee60f5c03f84890c5e061c309401f86660eb45b8834516ce28b45b5819313ae275465e8c9318ca007c5ab8b7323b63dcc50082c9087e172c1348419008219cc27c8b690ae2) (ReplayFast.packedGroup 6 0x145431b416b92b2256c806832d02d523ae07187d291bb0ad44e046b1899a3e5a30dc6e50dc60ccc1d889910c361ac243ac87515c9236e5b18b99132a2d4a3a2c7450db2132488590de8f6b1b343da8c5491a72ea43ab464b8b52275c3258795247521ce1a283a50b86001c572485d8d6a31942d086911b4232c488282690d3a1562358c6d90d61213e40386e504d6213a40bc2631d6d0c1e70d83070b751f4634c881684171d6410540038652000a0e2c7f3038900f6348803c836701dc0d9406587020192356c7ff0fa10c4e36e83128d0701dc83646318c621a0a32bc6310d5914d63188534802b195c00a46538ca6005242ad39b0029060e0c1801482f305e400a45298a52005233fc67f00291a0634080148c93192400a417582ea00520bdc17b002906060c080148a47148c00a46a78d4e0052296c52d00291a9635280148a3f147c00a452f8a5e0052293c527002917162e280148b7b16f400a45b78b6e0052422c0131de520660098832860b19cc18248178b5221720ddc8190375205640b8854805300a442243dd801e0f72105c6ed04151f9640a88728007000c3f248c18db241da0e2c7ed038922b60118a428d3f129c34f487da1f221f2454c8191d6115c642d857089770cdc25d48898c622a92443c3fd1559212e40b884a8c8b205c322470794fa3f1a2dcc7ff0e0d02562d4809483230c9c0c843e38e920f8a0a5c5b902951a2e40c868a90eb49645cc486f876a22a239ec8070e7908569218b98836706cc10a424b8202092a42cc0131b71215e3c78be2909343ec5cc401d8b7e007218bc317148120963a8918090430e9c69347fb87761fea3fac80910b11fae0158a908fd3201c46e4365820249c208bc3b106c9000600081168e671d5439947d9805a21ba217c753085d1f4e01788568fa31b648e7479d805e21223bfc80b1731109e2138fde86270cdc189477b8be22f42377cdb30ddd1d5e3738a7e8e9b16d449944c78e92131a385c74d14f517662ec870a8e6b16d493a42f98c3e0be235bc3ad18cd1ace36c8bec8cf7201c7c340b58f9602d232cc7531e2d19561dc924082a31d1c0a846518eaa4572327c6df2289133e37087d0876f0edc267444f8b6a113a321c8051c65181e36c90b48b87181c59544f188ba13c2133c26715f9074e4e381d2899f04941f485bf099d144e32880148a17195400a44cf9012099430d83930ffe040426792690d6e1872234c6590029046640584b113aa1ad453981190f7a1efc28541d38e96099440381d3250e338c23487ff049513d613f84970c4a3a1454588d489ab18742bc84f509a909b63ff88090dca09b437185128b0f1b7436f812a8abf208441f453386361f9a289c12b073900763ab801c828b1b840a244bb80fa03f49a689b5048d12861ca83ad0766062a148c291077e01621c7c77d084e37921bbc26910a50c5e0178a25222628a20e2c6370c7a07147e8430b962e198458643058f3248ec758898721910b6e7bd85a9018a35043fa89570c71055625a81550cf50ae63108105153505b60b6863a850f3cac91741d988fa38a20eac04d1bfd05560e487c2825f0ed40974081865610fa009d30b0026476a037c31f155101963c280810f05007607b80dc802746f400e8013063e060c15c86e900ca1e2c757852d1efd01968de8287003b0074009c01300c900768de831f00de00741f683f10ad20ac42e28a5b03aa004c0aa41d58b8a07740ec86590c9e037200ec01300de46f4906852718120072037d1bd063e01bc296877f18c60fca037d1bd03aa196432a85c50572236c037856883ab46f418f82db0b0e461c2e288ad0cb647d435b83f3056e42c425d80dd03aa004e40a801285b70ac485d83f106160b943c487fd0d661962143c181224d05568de8065063e05546be8183003905568de81b3034e0c0c2b48155003101968de86e70a5e0194011801c80cb05ec0c08376803b46f40328287062e0072143c5c51f3e195c63185270a5e0c7c143401d96a646f400e82db02aa318a16dd1bd063e1fb45cc8bbf07da2c5c1fa8bf713222b9200ed1bd0dce14bc2e1815503b6318c182801c80cb46f4250831700ca0b6a18bd1f50a2619fc299406581be196c8de87eb17322d4c0ea85d11b76328c6358c6313ae2efc03242db8b8a46f41c791bd06760b6a182c2b7060a157c18a42dba37a055463185c305b60fcc15b90b085b712842e28b6316a646f43f58b9901ba1b9c29785c30d0e055463183ed177e0b6c18b846b12aa12944ef8065132907565a98b9916c6037c6d08c6b13ae46f43f58dbb03aa01965cc8b171f42019413344a18b8a46f432b85270a5e0c7c9068a5a871f0c7c06e43178b8a1a1c32185f9094a1dec18b80dc82ab476c2e291bd173a4b8c3f687eb0fd22e6452280a30ac61f1c4c6852d071e3e7c0aa8b870cb22d8c32d8aff0d0e2df440589d713aa277c6648c6b0d6a262c2fd86b902261cd441284a114ae06243c68b531b3235549598225083d1cd65cc87ff0dce037406f8da114e22d4c04c8b1682ab2e7497180658fd246f48ed8065224e197c00c852d18121cd47cf838f16c62e644e98b8f131a2e1c19d87eb259a042c40584a52112275c4ea859919921ad478885fb02261e742508a570f1a475c0aa479da37a1fdc810473582f63d3c0c1438f8b8a42c46518f350dce)) (q (ReplayFast.packedGroup 6 0x345c3ec8251167e229c65f827f053a12dc40d8ae281432e345cc87950f2e1e342f8843f01422bf222bcc63144510fe5c686cd0782171c40e8a410f1a13e43a88b15093e0c7c21f85410172060c25689fb13f2115c49044ad8b6e207441d91970d0e106432983ed0cfe483222bc6cd0f2a1e5c40e8c9310f2211433184e311ae16cc22b84530959150636f8e8a887f2c543ca87970b8e29043c689a11926272c42285410cc6002c00788bc814317c42db86cd1732207421f8bf3123a171c52085410016003c0504541903a2fcc4fe883b0d2e359c8cb89a110f21b341e085d90a82115c3b9443f9af2093c210833b101210fc70345d98b6e1b341e0881d148226845f98c9310f227f441d91971ace1a1c34b85410ee635b428789490a2601b4121884516291506179854081431b3440e85b3014223a44a282511aae4b244d086970d2a21e45db855888df2e345cc881d16f62904346894713f627e44ff89a31316272c74385a90b622d842378afd1aae1574761866318be2b8a237c661171a251c4fc8c9320360fd4237449f8dba1244388446f93fe262c330868d0d7607842108382887f161c1ce42e78ea20b9a1f9c7311c450cf686f920485cf0904645833d0e310ab6595832705ce2c52139c18307e505ae2de89ac817f15142a585491496342c6d240398fe61fc43f68b7b1726290405f813104e62d4401c8b2b065e2e643cb87950cde11bc21f8b61240a05ac4b6898713f2285c1568b9a887f2dec5cc866f064e2c541da85bb17361064346843f0abd11be5cc8b5117362dec3378327162a0ed419781310fe61fc419287ed1bde10fc4b689871dda24cc81b8377101216ec18385bd12e2386c74784191d36465c5c643778fe61fb45b0920506ee17ea01cc27316a202fc1368b8516f62e4c3c68b9b173219bc7618b6108420ed4192843f1a762e3437788070db21d0c05a8397115a00e221fc7f30fe21fb44fd89f912c6324c6f785d120360d3c58a42ad84d240dc882885284e702fc3f987ed04da2e145bd8b9314821e34156843f08de4d9c58a832906563b0c5b0920517321e5c330827288df0c945958327076a2c5486e8107244e35d424c89da887f0ab41368b85017e0c942db843f16560c9c1da8b1521ba041c400443f973616dc15680bf02622dec9b38b1506520cac44c8ec308421b944fd89f910be324c5cc8b6104da2e145bd8b9314821e34422827f0cc62cfc60b855c855b02fc192826d170a1e34156867f05b22cac4ae832716290ab605f832504da2e145c9878d055a2cac19383b5162a4374189890d244e22dc5b042ad8cb602fc3f987ed04da2e145c98a410f1a4d9c58a832906563b0c5b0920517321e5c139c27f0cf62cfc331843f0aba18dc1398c16848719fc340807d0486127c15683db00fe0262176c68d0b9502fe3f987f1064a1fb41368b8517261e345cc82ed075a11bc32d855716a22afc05f8c7f17362e3427c8def093a27e490281c08aaf0eb41738f670bb224242ab8a9311fa1dbc24e8b61116e136647e82e700ae0eb436e87310e020aa4491854f0c5a141c2c284d8916f2a4c5c6867f1c462e6c04a8b3e88df0eb45cc83250f1a263423787fd017e3d9c0879209121102fe3fe834517322b8c3f68b7b14822d4455f85bf16c2481431480bf0e862e6c79885cb130e3ec205fcabf0b7e2d845a8878d0ffa322c02b8afd0ff22b8c5208b8d087202fc06c8b3f09161d3c851446f8f1a0c944c683ad0fe21fb45208c7f171a13e457e80570d3a2d4455f849d08de2424913818908220aa45f88663165603f44af832d088e0f7a24ecc7f101212743fa446f96a22b8c5208b61240a18a405f8b3f0e9e03ae2cd8cf2817f1fcc3f888b7046a12c412880eb017e11bc62e469d875a1a724c6c3ad16f619843378b510b6e1a767b38909093217b42f287311c46273c31642ed97321fc419287ed04da2e145bd8b93162a0c9c595842117360bb434e86610cde2d442db898f234200541f986531526143c14c8687171a42945e281c08d3b0bb458a832716562e6c2108b9915c61fcc1368b8516f62e4c34e898d1ab22d442db898f19da468432983f515261a1c8528de0931f16dc44d85ed0bd2125c248862d03061b7c703498d864e2cac3f883250fda2dec520895f18d6258c63289ab130e27b4600901b077a0fd441d83eb0d0e481414c85bd0ee6143c28942ed962a0c9c5958b9b08422e6457187f30fda09b45c28b7b1726290432d898d16a247cc4af896518d6258c6328ca5130e27b481b8c0120363afc1de83f5068e0d343318e5f19da140c4b582f705da0e0c13b8afc931b196c58a832716562b8c1928b7b0f1a1a7416cc4210cfe1a0490691a100fa0fac16c82ad00fe060a34ecb9b06560ca41938b990f2e1fcc3f68a410d1a19ec21f863712b2261c4fc8c01206e2ed441f446f88de296233dcb990fe61fb427b840313ce25cc48d8fea8bab1fcc3f6868d181620ea215cabd12bd09b637690f282af16f40ab897108561f34136867a87f323c434e84410baa0fe411086c092e31a9c352801892c30e7c1d090cb15c51756077896311e2175437a83f892ab19c47a84933822604948338b609217144c767801484fb2e4c5c690a504fa34ea372c33b16f62e4c5b08d3b171a4c4437286e30306208e7ab8f2b0ca505ae411895902d6) (q (ReplayFast.packedGroup 6 0x1b56476890b06f11b4e293878883af005428981d71ca919ee33289068ccf01945df464982f6181c6be81828c474bb43c146078a5e1b9c3c145d990b62eb46c140218eaa196427a807d03e200821a9c4d30a4e475400a851303ae0d4a2abc2b11ee2318c32483148a6714b4631431d863a102c1588ab889e3005c37083810f0614b4297852718c60064906806e89a71b843e784d289bb1e0c3d2852700f9133e41d8da70d71047e402811f1956185a24dc0550eaa46cc171829686a7006490784ce85cb088443841b5950e3324649895b210e20c442d88450b5601b41a9892b09021bf20d7ccc91926313a07bc17b0ad206d42e280f70a5e0052091c8d503e210343ef40218c460154172812302c6006401081af24d9048e09182e58c46126a0efc1ef1c96048c1728a2103bd134e2968782896f147c28944ad8db23462237c9d518ca1a34330803e887f149c28944378cb6144a010ca77004110be02a848b02b210ba215c3450746099a1b3c753067e01541b343b198c60fb20b4c66702d210ac2e74397901238ac7f18396867b345c59f43198306194a184c019138e3ba2174cd3907bd0b8636c87430fd109b62df849c84a31b4c36a87ea840b0b746a2922a82a319742d18fb6817f0a84128820481431b5c9e28fda80730ec4686811680232e6c1368b850f1a004405f8b15014200e411d900a814302fc1998b14807309b401c8b9301422d440a88010853b20141848157825a1ada0a8cb850db21e343a1871108da4f8c19e90df16c216846d2829d12bd02fe008826d170a1d0c36c8b93007202840a88b2b017e20145a881570b3e168c0d18cae84e70c7c00c8d35228209ca0dec6870d4e25c435c89c70b1614ca0d1c9e30d4e1fa20abcb850e861b6405f880516f6055c343868d13c616f46574157817e2d4440e8b7b053a257c0de89fb13f224844ac876103462e143a18b511ab218dc0ab8ae2837b0a744c2895f16a2207441d883f04d21ee471d81a31ab21aec0de85da817f2d4440e8b7b14822d8490285a1017e0a744af89850346369417084350d72447441d8269139213743ad8db0853b2074632891f0eb620ea0a8c151001105660f8815882a309b45c2801101422d4401c8b9302a20a745b092050b422e143c68607162a1d1c36c881d16f62904388846d173219bc21a87050eb6362a14ec4191b0d0a461918291180505463c68b85053a181c58a87470db22d4440e8b7b173219bc1708d1900320544132812d14190b865bd8a4116c24814170429d8e8e1b643e6826306321cec3f384f10e2105f63a88540802309b45c28039014200440be8b9316a22e3411c85bd053a0cec21083b310120e5c6c8817f0b0e04b409589711eae0064294817b0996144c6da846a853b2cac1368b8500720284008817d17262e3436690a516a220745bd8b990cde13e458a93771a9e0fec4f785a70b4a378484589b10d2e1a5420d825589da010c4a48d1282fb2e4c5c68b5116f6168c3468aaa802305f45958afd17262e3485280a116a200e41368b8516f6108419d823904aa0044964859f10122e14127839d0b0e200a0d1c66f173100465a885a50b4e2cac5bd8a410d2e1a541f3801110f6465c1e489fa80232d442d38a4116f61a542d2869707ce1a1c2cf82391d862b8c404833b08420ba40d1801109b601343178d790c2e184c4d48587094a21849a08fbd162a25844c141a385320bcc1f58b9907ea19bc8454011967e1a1c2d185a50b4e167c366881d1482068c65f89a110f21dcc6b6850f129211a4008818103ea00640c184c50dba3c2a0d1c6870b4a169c2cf88090676290425290c11c3e24bc9a08567162a220c4b0821d03450956366881d155624844ad86970d2a27ec4d091971c8621ea11ccb61240a4fa20becafd214a2e340508b51007209b45c28b7b17261e345cc818b0f2a0eb40be87fd0dbe45bc24e811316c248147c7417d875a0ccc0be871108da08e459f84950916489c0f68908847319bc5c686cd103a08243828b610b3e3d020becb8d0d9a2074520874f167e08245b088090d5205f44f68df7124105f6337881d1156406c443919719aa27ec35789a31aad02861368b8516f62e4c3c68b990f2e1e540508b2b02fa429412a8e2304722cfc3a882090316273c5b04255971a2e6412a84f9162a001c4fc81c1232e481420c85871cd109560c587ff0ffa0c4c2ab869c8473127c5cc8b7b0e22126411c818b066e38241d68f6684732e3440e8a4109f2209458a8189000e11044fc91971ace18d2104ce5b171905f636c833f15261d0c24f817d0e9a0c8c412854101fe08247508ba284131d0c2a086d9100a34644ba8365003105f68058b2b02fa08ec0c5417d8e86127c5498b2b0316026421b40a184da2e143c680a10db22a4c3a1900b241a127c1218173900a3464631817302fa1fa20b9d00b0e8608e41048d3500fa05cc1f7417d813e05f42a883ee84870cfc5498743093e483480587430db210844038951115a15441f7817d02ee271c269807d1f2e15e449440a1973209b45c2803916f62e4c3c68b8d214a11bc2db80a116c2481412a936704860cd434e42559a7627e443c8c9313f6268c3ca8797103a2e14520878d162a21149248aab0cc6231c49f884d053a1b3440e8d791d3209540ff429d8b5a34ec4ff898b13f6268c4fc86cd1482) (ReplayFast.packedGroup 6 0x262c4ea8c65206e275c649883313ba2fcc6358b0f0f361e3c0df8bd7143200f458483d71622219443b850314c60102521c3271d862caa1abc01306ad282e3f98349069631c24ccc42116551bd60098d7289370c8c1df849a8c03004c19487f300d23afc33c80ef0dea18024b4c677174923de00984030cf203bc49c46f58026100c33c86f50ba1180667486008deb25a44b188f713da0d8c37a88348bfb004c5b085a117362e343628b99148223bc15f896d134227e488288650a0617f452f891f13da264c8438ebf258210f22fec5a10d8a2904194832b0d9e010c2fe8a7508ee214c1138999194d219600987bf1a411a8e5058d79232e0bdc36742bf802633246358c93256e256c8438ebf057d0f9e44e842a809f004c40589dd17e627546328d650a86275c6499087127612c401985ab0b5a33943f98a2f10ee140c35183e70fd221941d2804e945f004c35092bf038e3a9a516c78d07ea19263248cec94531b3c53a492b8b5616b41d147e98026100c8558c96874701b421e892b0aba12043f440338026202c4ee8bf313aa31946b2854313ae324c84386b519963eac83f910506561b3c43b85fd14ea214c11383a30065288633283170ad5287e0bd8a139dfe19224dbc9b714261b14009880b25ea275c4ee8cc918d624ec031812920fe16840028b329427004c5ae8a391676168423e880b25ea07648d189d70cee039c64988a70f5a2eea4dbd373168239ec5c786c5114e275c3bf48a78026229a315c013074a20444ee8bf313ae4adc6658c6b19921b140768a45175647242e9832b08ee007c2b389b7119224bc62b8ce5039208046cb8daf05ae1e7a094c0131016275c649908719924bd4960843d0d5e3eac19587d3025218aa2b5c56b101528065ca9135183e2cb24fec013044e3e844eb8cc91926332c95b90871d7e44dc93f843d0fa62a824fac013199631ac6648b87168239ec95b8aff264e31b48028c1320924634850854b05ae1faa1a0c013101e275435a8c65220a0d024f5c8070f8a1b844bd8bdb1e9125ee40387c50dc21d247a4897b098609ac08085c51e3515ae00689d689532d4c0df8b4b0ad62a8c57784a9113a2c723a3cb9d17122c043a38b96805b38ec01649e397d6089c93c49958d2a1ee4706481f8d1a207c40789d518ca09a4647865d184502565ac8b7916ee2dfc04a8b368e6f1a444ca880f094a27546e487368287050c360886693b722dc405497f92fe2c4a4e7c323110b0ecc1db8884938b05ec18a4163877607c4081816293830b7c2e0825a936b16f46e749b3a06e1ae435d89c900d2176a4d4c3a51fad1a0e6d983968aaf1b6c2ab852d0d051dd640f8774931b0c1c54f8e1a8f131e244c1cdb31a511e263708ead0b821e24701497f874a2b824bacad5074a2c1a4b0c8090d0e1a342de861292bb06dc43d49418b7a25c44a049518b46197455849458a5e11a24a0c3950ca6060400c4937978e099a421c69922e245fc421492d8b463c0a491d27714d924762238042834b1fac0d2835e920f4b4c319879c91d30ccc1d78ba0918f255447548b78cba22b634685a3103e275c4ea89df17ae31ac4ac8c650ec6262c11185cf0c6e09a4488844b126d0d463e283508cdb1b1440789d518ca275c6b392b71f561b042ac43dd87ba087c6c742238cda088a0b5c8090b7a05ac17081010d4e04b464d4351900a3e6a016ccc9005a2fec63586c7256e0d42017c5bd005e0c1c4b843518d5e256c19587d30ba60d4495a472b8b4e16944ee8bf313ae332421e8703125a1abc60983dc853f12d43678565053e1edc4a18d6c844b1b1c3c982248d372de40e08b768267319413486b518d61684882906705ea256c7c1855910f60cbc19680bb10a61cac4e481330d7d08c642785c4844b089437c402f9012386c092824f04621872016cd710d3500ae017802b005a467450c42bf86561f4c15f86fa8d372fec21e456b969e1b1c5a542fd903e1a6c2b586368193072c17e40878d9e15640648941010d22ae2d0883d220a0bf2100c20104ad224623b8890914f3324635895b057e304a05dc6b50b42305c81591a31a7e02ea438c227203920760bc86528fc7072c3f143198b8a0c620ffc1ff1af120065198b64803f0ca400f47eda34e2d623f4c2210c551f6620f86be8f9f02447ca47cda20a21ea3d3c6e70a4a1e0a3cbc527002a19263248181224d17960bd87710bda1794082862c8dff316c37f4789a1a625fa3bacf2910761a345ac4771802a400c32947618d721a26344868d16c917be6478e6116b117a631685ef0bd211847c2475b8a4e00523a9c5b52515080e3fc85b5021e080c0b8c25d02e102c612792c901611d1e1138bee8c9f072c88a428984d605c20fcc81f0d1a3832041c61f0b6a427424b844f0ea607e404180ad0c9e196c00887351732235436e909f0e724e9403e86170b36299434382890fce1ec44fa8b9a879f1fcc1e7863880bf3f6c541805f0dad0e562968512825f008c18f8421100e09ac1ca812f073914d601180a30f4e0af222fc6dd20be117c03c87750a690bc60088b9317362e3485281c10d9a4bfc50585430ed2423434b82f108a2287a39dc1bf17362dec5c28b9327c2473213ccb9904f22df238cc6db0dd24712382c7710ed61ee428b428d851a0a3c3aa80588dcb0cdc90980988dbf1ffc37486e717f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa48cc8b8506932e6c5bd8b3f17322c5452087e516c200dc094c3b3025100de5cd8b7b15fa002401b8b2b062f3b0c5714029800200a45a841439d8600245954029962a00a40a142cf80262e645bd866f026203b449c83f507f62cac21082bf986e33b20e9c3b306461d545cc866f162a2e143f9832706520cac59581d323e6173c71d8ae30fa6015416291b283a7004c4af8963156a27b42128833145a20ba0a1c01314822e645c28b7b09b62e345cd81d315fa0ecc362866f0bfa1ccc57180ed03b223dc49c8fb702860fec2cf824b9656381c21086e7014d076600983b30d8a2e6433787f3064e0ca419582bf1656261c4d089f9084240dc6008865123a029a0e9c0130d8a19bc033822700e2074c47b837d088611044678987134227e443488e3129a28fc81b8dff07aa15640f2805083a71fcc194832b0c021f4c73b4029962a00a40578afc8287004c5cc8b7b0cde2e140088b930cfa1cec42b8e350b4e1bc2057c3b3049500a65c2822700262e6c26d8b9916f619bc5c28a41000a004433e842513da279c4f8899712c623c4632898b0dfa11dc23f80130cde00a41af85cd1c6900a600987f3003e356471d88b1129e4a8c1ea400587ae25ec5b087d113d500060028b0716a6202c4eb8007163a0f9c0028b0716962d240008b3109521d645aa801316a62c1c40589d71926421c4228a2510b611044df88e30886001c58e89df1316275463289dd194a332c664889d15de4ccc6ff9301231a01342ee801f03e62f5c1ad882d1b9500160148005170e2c3c1d28add1016275c5c48007059e3b0c592400580520e7c00080af0856050c0948013074a26dc40592f513ae27746648c6b000e24ec03181a50cde0dec87f800516363b0c56941a595b63b0c5914129829204a402c41438052000405783a508560e7c5728129171e1b145a083a515ca2df473d8a451016275c66489b71fee3b0c1108349165a050c1ab412984ca45cc0e940af80262c5c50c8b0d16322c14337847d1016076442b89d713ba27544ef8bd70fde2c4c6358c931b6e2fcc632898b12d2175c419879b206e066441588770316274c5884029802600a45c392b916ea2c3c4078a4713ae2c946498425106620bc3ac83f50f1a2e2445686488053004c0008129101e275c4ee89d5199231ac665893b17e631940d2802908fa00ac0578b9d171e2df43628865114e1fcc002866d0ce22f5a0d2c00102520c5c057c80f13ae31ac6658c93140a02bc664802b034902be3f880ae862f000440789d7025227d4191874b110a274c50d9373140104a60098b1714322c3458c8b050cde203c301847d03b2275c4ee89d513be2f5c0df879b0f32325c3f785a70b4a31ac5f98c651316363c2eb9037033221dc3818b1113a62ba2000c00102522c1c5a9842b113a0b5458e4129800204a4587842b074a2b743998b89059f2d6c5ba8741170d04a60098001073e0b3c215824b074a0e8c0948b7f17222b9c1bd86c50e6641547d54129802600041cf82cf0856092c1d284550cde0dec18b873315be284440586c513ae27744ea8bd725ea04a47d58cc918d6324c5f98c6504423fd48438d651ace190218bc01300020b3c21583a5073e092c22a837b0cde0c5c243880b25ea275c4ee89d517ae191c5f98c650f36359c43b4487802619bc191875515be2d74965849b0b4243fc4c389f9099d0dee009866f06960d1c4b3837a88ab28c456d8b770e661b1479d803316b10e8e0098b9d171e2b94362880b0e66275c4ee89d5259a4dcc5b18bf318ca1ad48bd92bf0c0a21943e6424b8e161b8c12542cf962e2c3458c866f1016275c5298e2c805b00f4405400180022d245a584db16aa004c5a98b07101e275c649884510b62894502844111c6110c6218869087a001c58e89df1316275463289dd17e63294665889d15de4ccc9808dff0622014413b92310f5a0e8c00782591ace21dc34b881a8003004c52b8001146a2e1c95c8b75148e203c59289d713be324c6fa898b1066109441783f508021d643c688810a8a2e248a186488003295c26d80010053203c4eb8c6b1926332c0148a05005a30f405781a58026203c4eb92b7025100b640789d70fe21fcc15f40298026203c4ef898b13aa31944ee8bf313ae332c6648a45173a2e3c5be86c5256e2194014866d12b647f434b916917ae1abc7d38671087900a60098b9d16fa203c4ea8c651ace1fcc193802d14b22cb43ac85f11d8618ac572400194ae203c4eb8c6b1926332c52e80290002001c50280af08c60692057c7ef0d9602ba0d2c013192648044ad93a316ca2c7c2d18e71084a1e34049c7c509e1000652e80290e36295c26d846300262df45ce880f13aa1ad463289d7259a4dcc5b1809311b609a483f895b22f6441422a8001090d00a640789d7199630f452b84db005206941eb8747037e27f452d41a58026203c4eb8c93140a332c63592b70252278c057c6c9015e0692014c013101e275c6658c3d13ba32946358b7d15fe4c9c95b8a7106b60df46e2927924fe03bc3648f830f5a00a416787ea94bb295c52c83d70059296e3018af4805b004c3f987f1101e275c6658c6b199200ac15f8b7d005a2e5252cc013101e275c6358c790fe61fc44ef898b13aa0afc5ce92cd16fa2d8c95f917b0265295e58b8b0d1632180c4078a5380262c5c3378b1913be) (ReplayFast.packedGroup 6 0xd2415186ff1b3211b43f880728547089c1108e3105460d5e04989410f463bfc21182b713890a8e0098e7f15f61bcc23889950e0a145c15187bb180d0d2686b8eaa85a3201400085b70f1a06fc37087c50c0e23d2126c18b0002000c2db81d315fe4c9c596880d13ae33241268849200a1fc489a846d14e2024c06f8eff0d0217b2126c80d13be262c4ee8ca513ae332c6648b2d16fa29143c68093172a1e44129824d1682463413bca45003e23947618ae5009a3d8c1688dfe849b1d2430f8707177230ec93b81bd0cb629b20ecc0130316000c0e9871b0002171c40789d713ba27544ef8cc91926332c6528c6513160764843824d1ce220c40ce827700560c3c0d0843d09be0bec4de88e715e2089c7b28dff260207cc02685dc861f004c42d913715e90bee009880f13ae324c4188e71033a421c4ea86b518ca332c66481a1087a110c3488c17003e0bec37c8aa706bd0bee0098f0d19c20bec110884d220a1c7a167c34d109a256a13bc013101e275c64988311ce206748438ccb199200ac13b8af1044e44dc5048eaa84ef004c40789d7192620c4738908713be262c4ea86b518ca332413b90050dee2bd43f7885b19c23c3488282fb0e3d09de0ce85470342110c34889270c66023a126c013101e275c649908713aa31944ee8ca51996332465e871b0002171c3c681bf0f321f142788b23277a2bac61f8e6509be110c46688e7124e003a0ecc013101e275435a8c6513ae332c0c5800303a61c6c9938b63259a20ec134883f03b221243f786c7220a32c43e741d980261ec45968a450f1a13c45ca87910f72094c3f987cc8333004c2f883d70c1a187c61d842524ee196c6ce41458f1a06fc61587c50a9a3ea40a241858026277c4c589d518ca275c6498ec50cc21e3426740bd80261ad463285a90d323ca4658910504d21f3a001c0af000501be0378018802f183461d861f1245000e0e980031712005c0098b871cce19845ba40518d6a31942d481d90c9e398200bc013170e06fc370878d0f8a1e0c287880d13ae324c27b89df1316275463289590eb228d438d8b750cc21a340fc868b191e18ec1348881038616343e7400383a6000400b8b9d101a275c64980031d8a2dfa001c013173a2c0440689d719923d945cb86e10f8a1e343c1850f192644dc8438a4909ee110443384df11ce10f44ee8ca51996089c2e38dff00062d0c02883d724622d945bf87ad0375000e009880d13ae33246499137210e13dc27188a5088625646658459044e4634026801f000629c41ad8723105a416a00bc1d30002005c05e80130e36171c733866115ea004c733866b101a275c66490f90cd2324c8438443124e137c47388cd13aa31944ee8ca51996003a05ec01703a62bfc9938849101a1bfc3f787f1226a275c538895913c2066457f81850179066600985470a7611ec31b8b410d320f5c5b14185901a27746528aff00020b141fb90a9049a2cb41278185021e13aa05ec199148a137c4878acb080d01a600980690a92152c29f86fb233a1fbc36586c920b618f445180bd0ac9044626f88e70886249c46689d518ca27746528ccb1992003a00bc01303a61c6c00085c7101a275c4ee89d51992324c6658ca518ca00ac00b84f70f1e1e6c3cc800709be110c46688e7122e270c493800f15ea1a3464781f31969003e1139301062209dc12c800f00061b2c7b184810df5005e009880d13aa319400b818b16fa1a340888c8e802f004c9938aff101a275c6648ccb0056275463289dd194a2564403878d0a960b3c0c58b7d165a094c34681f9191e1fcc19582690f620c3c5ca88470dc20e04032801705a21e0c8d082770a4214941278019008a312a187c0130d1a26543ae872c859f066c0ce836284971a347324225856e25020eccc6502861e0479441d383a602be057812883a7004c40689d71926332458c8b0f14322c5c574818b161a3fcc42d833b0842074c73388311d8a19d41fa882b07da08940bd8a131625074e0098b170f1a06fc37087c509e20194185830f19d905460ce86f9140e0b4c2f1414380261ad463285a91cc23ca4882914905f61f3a038c401045242b201bcec315b900a655989d6800b004c41b4001805200045cc8b5116f619bc58a8b8514822e6c0028b8d0d8a050c59f91991872282c1ab80710f361e642d385a5006e09c40a88ae307563b0c47d8b2b26ee0fe44f6415180261b143548b990cde03b4818895f12ca31ac6328c1517ca261c4328c13180208840214143800a00045c68b9b00522dec5a88b15170a01c40a887330285054600985f109b62e145c686c517360e7c5cc866f162a2b8c1d08afd0646074c0a88fb70b7a076412580130b4a169c57186c5173219bc52080070322261c4d089f9043608846009037051a1b04021824f125e1efc13dc4b90e5107660098b990cde10944f689ef13ce268c4d88c6505e101c600986c517322dec3378a41240a2d842d0877911de353c41f826904f621ea002c00116a22e140029199069100160098029100e00045cd839f17322d445bd866f162a2e140578afd07422b8c0028009084a2cac4f68cad10be24ca014c00116a200a459f8b15170a0df45c685fd00262e645bd8c390f361b145cd80710cde290401b81d911ee3084167843d15c61abc7618221004e2caa0ecca4303b22b8a1bec00116a2)) (q (ReplayFast.packedGroup 6 0x42c13882011d2612ac3ec410b80260c9400085b5107e1064031810b04a6287c7af82778cfe1e8c3cb4253837e2a8c5e7424b8026198455a410b8886007c1928e31219a463440d8ad0809f004c4ea8c65038220fc4ef898b18461afc330841f0b6e3a9c5af810b163d00ce009880d13ba2fcc4ea8c651aca275c8ff80070d8a332464981991996171c40a8b2316f200cc2da804f0fd2256c00284df087a06dc46f9127054e0694210816d15ea03de1d9865f014e03dc00c416d844e220c6299231089a1572027c013101a275c0038b230d8a3324649819913aa31944ee8bf3194a013c20184f7192e287c32d89191281013e4048007164610841928d6523fe001422184df036e007c4739127088e0c4471e812b20420e744388af480671b145ac804f00661fcc3f4406980260094007880d13ae3324649800300c6277c4c589d518ca27745f98cbd16322c34088806914c619d4581842510660fd40b681f3943e33b20d5c68708d105b6009824a8223004c362854323fe2c346648c93033206ac5848e65000a01b48b48a2f2309031e50f83ed0606318c4b880c18a5a11a2034c013161a2c64362880d13ae3324649819913aa31944ee8bf3000a1a5c7768e0d16062f2c00991ff1056325c32d830b1282287c48c400f804a000c5c88c7d0002171c0018b1100d22ddc06380131472324c42d9087108a110c493843d113e11044df88e31192138c0038b2712b2332c66485f1101a277c661800f15f204441d984211d8620240538adf2042111c08985b3018241940a083f503c20e0a088c013101a2754632868d03f246e42d8866104d21f042b78fe902d9003e40689d518ca2774652800e818f00042e38003162201a45bb85c70b6a004c51c880d13ae2754649800718ca216c4229087164e110421e8443137e031c57c811103e6256c3618e830f5a287c05c824d8d0e11a429391a08173004c7068f4d0f6202e4297878b08d20adc4b841f39472007c22383b30842029a088c01318ca1a348dc866103e61d8a063c013101a275c649885b210e21140884069802628e45bb92cb16ba203c4eb89d5197a324c6328e6510b6421c134802b00261fcc40789d7199632f47328c93210e216c21e884d04420d6c2d487ef09be270c4ea8c6504d2277c4c58cc912560bec37581f3105a1c32015c0130d6a31948828e44804b000c0008b17171e2e740158069004a2e3c1d9880907a632b4127899f09d24cb2012cb2d00262e3c40689d518ca1b144ee8bf30a8621945be8eed0122237c27389d71992332c2da824d0fe647f42f8827113be330c43c89050b8e07fc3ac8025212229d415284a508a61b5c2d98ae50182032c063906502820f641fa81e108320e0a012c5af004907fe0098b8f0a86155462184ed12922e54996894703fd09365c7880d13ae33243628605165a0ecc2108809014e36441e98cad049e04b44cf80190f624cb407bc75708da49cc5d4406980262e7440689dd17e6275463288650d6a275c5be8b631a7633845ca80690b3e16a42d585ad01ee2cb4085ca1f002627546328c230cb61d6c8d040f7802620344ee8bf313aa319443286c50a86275c6658cc9148a3bb431a8567044210ec37d854901ed01a600986c512b641fc195810a8057004c5ce8003171e20344ee8bf313aa319443286c50a861ad465289d712b2332c6648b7d162e291400085c715fe4c9c424818b042e45343c6854904a61fcc194832b021616d4034802b143e468433f87968057004c522854904a60cac3f9868d191e1cb4225802b14f1042e0098b9d148a2d8c08591050d9d013e009880d13ae47fc6499087009d074e25a801e8333004c3cd883105a61be209dc013101a275463289dd17e6275c09383ff0aed049e0098c9312fa1b142a191ff10ee179c1b740258026332c66486c5148a13b42aa89bb003e256c8fe87230442009460840f7948a13b42aa89bb003e47f43cf404f8d8a013c495803281a3004c3f9832f220a1b3c27685591dce25242b3851b08b501a65ca8b8f1b961e446298a45194a2fcc068844904ee29e2015cb2d148a09dc03482528007074c000800300562e745bf80f71686202c4eb89dd1992324c0038ca5108a2cbc1498013173a2e248438a4916021d1c113913709be239c6ff8037130103de01584db0526004c0158b7f14922e245ce800303a600042e38b0126a2089c40689d71992324c8438845226e110c49380731d5503ce2ce8782805702bc01540938e9618345dc84c91876049c40b8970806f024c3d18eff241a1a040f880f68057000400181d300562bdc0c580371649022e931860c806f004c5c3807316ea28d42e3880d1cce275c4ee89d513be196c3398675192632946328cc31062100426f88e701e6066459c835717060764045813b06220d647b1803683b3004c5c3880d13ae324c418840113aa319443c8e670cea19cc51a899505920ef429e90268277004c8b48821006d03ce0098a3509c6223426f88e7087a20344ef898b13aa31944ee8ca513ae332c5ba8b5b257609a418881d9109a16b410e833101e637fc09d8ccf1ec6206a0ecc0130d6a31948828cb1204d01ce3c68093037d00ae0c5800303a6076412680130002203c4eb8c9303320b44738865b10f2332c66489e9080610042db85c700560c3c26f844300da178c46f89271292) (ReplayFast.packedGroup 6 0x11ba178c01305e1145e0098d1089ef004c38244f1802622aa275c01309ed13a6009885c897f004c95f430580260c1216dc01305b50b2600982c88973004c36844b380262722255c01317ad00fe009803e8603004c18044a98026308a24dc0131569121e009860a890b004c6ee442580261092240c0131a7d11fe0098e6688fb004c2bd447580264b62035c01300d5116600992f488ab004c2a144538026359a226c0132209112e0098ed88893004c67d443b802645ea21ac0131f55101e0098c9684d3004c13443f98026374a1f3c01312710f7e0098f2687b3004c84643d580263cc21e4c0131bdd0e8e0098f4c873b004c1ef438580263afa1c0c0131c190df600993b686df004c71a436b802648021b1c01319610d7e0098f9c86b7004c8b443578026421a1a4c01313d10cc60098484864b004c8064317802640ba18ac01311dd0c4600988d0861f004c65d4303802640da17dc01308690bde009892085cb004c48f42d38026256a168c0131cc90b3e0098ce0858f004c68142b18026333a153c01310750a96009883c8547004c31c4293802618da137c013107d095e009863a84a7004c1ec420180261dca0fdc013105d078e009876a83b3004c3b441c5802620c20cfc0131069059e00985b517362dec58a8b9914821c6c362816700222e4c852850502da063c4f689ef13ce265c4d189b118ca303c37c8c07211a2194172883a831f3f1428286c510b639cc422865b09be110446f818d0d0e1a5434b85130ab2143c8678c0705ee0f244d7418d8026070496489f9216e47b20b6c0130d8a0c9c00383fb18d226844fc8bdd0a8635e44328eed044229320b3c01317361b142da8b7b162a2e642e3875901ea0f04060868d02da48ec7628fc513f227b44f389f30f7a1efc41f899700e21be437b8221031e059c0c6418f80262e6476289e71236290429d8475115218fc2d881c3008506365cc8a4108861c8c125416d80262dec5cd868d07821d643628b99148205b44f689e713e6268c632854310ca20fc0c2816790f62e64201866103c6059c0cf80e9062d0616009868d18ca20fc48d87990f361984036810b129215640e18201156905b60098b990f1a2dec330871b10660fd4210833b1d8633b440484ff07d625ac15b838304de0e74626812b224e234c00c41558026138c45284430d1a1b140aa8987134227e42a18865107e107c1c2855882ab004c49386c519920554743895b09024bcc391415592b2332c66481c5069e0d34308919c818316d40278a1f18c61a9406040f580261b1458a8b9914822cac193800707f626844fc854310ca3bb42aa80910ab2222c46f80f502aa20c40fd8bdd13da279c1638921120629bc0c6859082ab004c1fd83270f36042c422867513ce24e467d8903031a177a07ac01317322c5459583fb148203d4085883103f62f744f680e10452265c43e410b8f3612fa07ac01307f60c9c33a80e9127101a65c38ec516e9009620c80e4801f16dc50f804f0a660052001c013001e2dd45c38b8900062e045878a350002009495d8b5b10223c344eb89d525b61ecc6498959000e3194592883f1e9a1064087804f0b52063a027c277143e483418a83ed05620c7c03e852f0d020052012c00f004a2dd2019c68d030900960078b871712000c5c08b0f146a20344eb89d513be324c632898b108a0094762868b128e22042a29142804b003c5c38003101a2c3c4eb8007164a00042da80f700262e1c5c48bc9170606fc706869703b1003e00980030002009400786c5101a275c6648c9300c60664034800700662dfc5978845017210f40278b6501ea3b3437c883104420b3a07ac4df1386110c40689d50d6a27745f989d70d8a1d6407a859f0b5203de50f8277234103d6009895b186a055400f404f817220344eb8c93108a001c59786c51992066403189dd17e632942da804f01ee042c580842110120cec07a8d33172e093c3db899e82171b141138a3e81ef004c362880d13ae256c6648c930332211405c806d1292137c46f8443124e10f400389dd17e621e42e380f71d9a2e5c79b86f91d8a113424082210f6a487207bc0130d8a20344eb895b0b6a222c59789d5199633242e38759054e05b458080f588422024810812d224e03da05cc0130f3219cc733404f88420c9440689d71992018c4ee8bf3194a1b1422184df0882007c4e1844701ca2c043a38227147e111c404880d13ba2fcc027855909663a4c673824f0f620e7471e812a809f1d6440481b7011a449c3e18e3d06d604ac8b04033802620344eb80070d8a332464981990006018c4ef898b13aa31944ee8bf312b2332c00085c723fe150c6b28033108a001422184df00da138c21e869722d2222c621893111be2524706883f03820a9c3d88419038e070c02785f1021605b407a8201212202e412b81bf1d2647dc22990330971080600985af0cc2146431d40b9802616d42f8880d13aa319441f84190b8e424450f827704ae483474983ed08a61ffc05c88bc81eb2ca407a8aea82db1fcc538816d0b2103d600988090766029c0bf84470a3203d4330863a81eb1b9c19180010a5e3c8407a878b1e963c947b4410b80260004406800313ae332403186c51926066400391ff13aa31944ee8bf30a8635940198845000a1a5c8b4883f038e013c2218c4313be262c4ad801f0496))) (q (q (ReplayFast.packedGroup 6 0x28bc43d41b78142062c0db8b19162e2c3416c8b02836f0284001831917222e745bf8b0126a206dc4068b4313ae27744ef8c9317e6330c4c58845029e2e5c3da8e4314922dfc5ce85b5000610847618ae7009a03341aec66115123b1218cc0a103160c6410b8b7d171e203c4ee89d517e63194229835d071b03245ca435d871a030218cc00306ba0e8c18c8b7716f22bd41d9c80d13ba27545f98c65090d0c66001835d05b316d40018421101e05dc066c0cd0b72381a0bbc9d518ca05da066cec308420cec40485b51c0e033416c86dd0b0e0c644c78c4b1d7a25c21d1c003029f16d40a7438d8006312403fc68d0f421b6c64782a700cb0e8c20c87b10f4a0194122807f1eb60c7c20683ec836f16d424b874f0c3e113c0db873523ce2a2c55d86190ffe131422b869e86bb2c8c131caeb164e20344ee8bf313aa31942438b290f421b6c2da880904c60d7438b807f020213ca1aec80d13aa31944ee8ca504364c041ae880311da14bc080435d93aa319433084a90599098e40487a10db616d41314357971e4b340e08b9482ef323c346866104d212a2050c0030ea20c8c0508b19162e2c340bb8b091e1a1ec482e834d8db61e8471181ce82ef02845888b190b6a2c3458b8a1900061d44404817f1606202c4eb89d51926319453184531dda3c1c2ac817705872c4c36d87a104c7127c47a41778c8a212c22040ad901216d424b85970c3e02b422782630c3213146d940a18646000c3a88177173a2e3c05092cd101e27744ea893b18ca07041538b950f621b6c3d084a70fce388c236858b1682422427240a182ee2e7400185b516fa0c8c3a883b3101205fc59682c30922125c07280a100b210646d989d1052a0b34352870f0716187426a8e9e85872e3c3a88271094e06dc5ca8ae50d9a3574151c9d713ba275443c8bf318ca3bb478381fe836f16d431082c315163f320c7c5f3087905de19180030ea20ecc030818f08420cec0bf81d504be05dc24b8e85185a203c34f89df047e330c1c69347036e2dfc5cb8b650c960a4610387f70dba36440c18f56840f33d416e88d502f646820bbc25f03aa05fc21083b306461d4402c862d052a40544e882070aa2043c131870909321244906882502ee0fba131c7510bd62a2c46a90071cd21c4212fc33b08420ecc3a881230a82127c087899101f639a406e871102ee126441241d58ea21b6c3d084a70a82127c24c882502ee46820bfc33b08420ecc3a888090b6a3b0c0538d9102fe322424f8ef911aa10341c1896b07dd06de4ea8c65067609bc134869b095200cc32d898f1045063e1918751101a275c4ee89d5000e2fcc6328b2716462cbc22980c916521b6c3d084a70a82127c24c8cf5021e209407f8365224e073a064d197038203246bc40f588423752049c7b10549005e1ab885b108a1102001c003002e2d849028b9b16f62c545c28b99000203d438d8547165605540278b93012606165c28b15173200045b0871b02aa013c5c985050cfa2904461885b108a10f40c289fb13f2265c3758221069a2134169418597322e1442d8b1500022d8438d8155009e2e4c2828a41108a10f449f8ec511860fd433e835d054e10641de81b7015e0cec676812f15fa0fac0c18f650532111c4c989ab09ed013e3ac818513ce319413783a30832043c02786610b520a8a0aac71b170a2e64520878d00221e3c03986e10f8a19842d487830a1e0a4c4bc895912ae217c4fc89f104d20a9c422810b137e3fe43e040f5962a2e6452085c7171a03d41e0815502da2e4c8528d3b1f8a27e42db8c93031d05b61e0818513ce319413783a30832043c027866102d906167388ec50cb6003a0aac3c117322904008815513ce319413783a30832043c038804f0cea05b62d4849a82ab2e640088a41108a042c3cc879b0782171c210807113f6217c07b86611466055440c40f78b6e03da038c7990f3610f43c783c108a609a41d18503021e0d6c0278df300e103d658a8b99165603d43c7816c804b2e6400389f9004a157a0b3c33b101240842138fe2811b02340f2841f0d7901c6085868d0cc21e643cd845304d2107c0c28559130a01c20a2c98913f6114c134841f0ab201c61ad86bc802f000c5cd8b7b170a00040b38b8d00e200445c9814500062c545c28b99002e024e4f689971eca02bc57e401780062e1458a8b990a0a2904000885b1ce6211476284df0cb6239c04986eb133a218400b8b3f000602bc7618afd03aa2b8a049c8050b6a086c1138afd0e96024c148826304be25c432985130632060423241458006152a038c00300022e140b38b8d17362dec58a8b9907ae153406086610d1a0514762923b13da279c4fc8071132e2cfc5c687c50eb22e64520826f05461fbc37c8449044e062457e89771dfe4bb2151c91b0ec6070c1514449932e360c37c86f7088608842388723003e0bda0a2cb7b173219843e283d70dc22e143c6814500ca1e0c57e850f044e33b41fa844910321fcc4f3891b052515360018001170a059c5c6854b9656151e057818a828b0c8c3a581448027004c4ca454380261cda29fc013136514f60098842853f004c14f4133802604ca1e7c013079d14ee009867a8a67004c35442e980260ba205dc013017505a60098168836b004c0da41af802606ba267c013099d021e009808684ab004c12a446f8026) (ReplayFast.packedGroup 6 0x277c4c58303095631ac64e89dd17e632940c58aeb23d62c0c2438845110215248e385cf0bae1fbc0768359147e176a0f5c00316a62d245a68b1d15de20344ee89d517e631942438b4f01cf275463281770395002e032800b17362d445bd8b990cde2e3458a800301ce0f040f5820d9726004485286cd239a25bc4f789e7136231940f1845303820bcc34b887a83d706945c641e19f6600320d2c7a10db60c8c5bd8b990cde29043a886ed02de2d8490285a100de27ec4ff82fb12c6217c4c58329065645dc111890680df0f0403784cf04962612073cb7b173219bc5c68b1500061d445959377064e0fec003802713da27bc1f389f9043626c40738eed08a634545c990a50d9a251c8cb831708360952005c06500061bb40058b9116aa2e745bf8a4920f22c64523880f165e275c4ef8c6b192637d44c5885910320b5c1fa856102362e5c4e5806120a9046e3ac88810a8a152435c85cf0d0e167c2d18020803f2d4c0038b1c80170194001800b0782227408d880f13ae27744ea8c6b19262fcc63286b518f206945bb8b0d16fa2d6479d83851c4e10ec0db81cb1cc62de42f989cb09e2110c669801e83971b6c3d0806e836f31ac3328d5b001901be210806e834b0194005889d0236203c4ef898b13aa31944ee8bf30782000c0c783570cde00f41818b5d01922d7a0c7c42113aa31943ac86db0f4222dc037c06f143e1ec48d0858f054e149c2e281aa823731240058065113a046c0c78b791cc628c45be8b0d0d363c740e5880f13ae277c6498cc3070a0f942f984e3116607ac1e088091d8640840d28bf524ad063e0b7800280df287c2c787850f06137430382b70a5a1034037416f8f420c7436d842102ce018407289b90b8214d4906411b8646000c3a8880f13aa319408d8b8f02de2e544a39197083206362de88092042059c03080e50b0e483429484cb091e11aa0b7c9df1316275463287590db61e8445b85bd143e093415384cf0f62196c11287848237275c649866f10320fd4030c4211d860afa010ca1f08d214bc296831f0761002e03280210016203c0668061160e2c5c069c03d1611018640789d50d6a31941938061171e2d8c9668b5305ea0a9c38e836a819b2c74596803d163d00865868b7d00c22c8a005c0650016008450c8b07162e2c445818b13101e19bc30189d713aa32f42e586450f2a324c632869514c601fe2f39196804309c40108061171e2e5436682a3101d00869be8b2d143a2c9c594880f095627744ea82c917e6319434a80c880170c8c001875100ca1bb43ac86db0f42002c50c8b07162e2c44581880f0cde180c01989d713aa277c2558c6b19262414632898b14c64ec42298f0707ea0ff42738881114a15248e385cf03c21fcc2d3838302de10646d9825305321702005c0030f421b6c3ac83230ea21bb40108061171e2d4c40789d713aa277c45b8ccb18ca330c2de84531dda3c1c04884e70aaa231444a88691012002c0e787c70f92449c4b8812d10d61872005c27109b6014c19385f104e21ccc5728bf7135237141fb811b001608b2010c0030f421b6c3ac8751163a4df440784a70e26150445b89d708da08fc63585d723aa03b49aa852d0a4e2b441df802080cb01fc0018b1501a6062c5958b8d16f62e6c5cc80cd16c248140078b930022429469d86cd1f8a27ec10e89a30679003e36d87a100ca388c4fd8b3f10be268c5198c2f001e1ec434084dc819b2cac5c68b7b162a29045cc83a31726004485286cd019a27ec4fc89a3192621e497f85f301e60a2c0f140cd96562dec5cc8fc50b6a000c8cb8419019901963d086db054e019413740d3971a2dec5cd8a411732034c1e0818f16c248140ea8b930022429469d86cd13f2324c2f980f311ae06320c7c17f01a503ce42280b3031d034e1918751171a2dec5cc8b2b000e27e40db8b611a76362c5c987b10db61e843f380d301e506de5958b99000e27e47768b8d08a60fec15685c70be202845c980110d9a07044a39197134a106420d89ed113213b447882f701ca419422388ba814316d43a886db0f42129c2a0849f0932009441286870d1a1a0440e407f8142000c0db880f13ae27746498bf300fe2e445ce8b7f14922c645b28b0126a221141068b970d9a212c72181bb043a2d0c25887b51336093c12285030cc610f42008348848b12c4349875f1d4e2b9c089893c8377275c64981bb1d8908763a782070fee0912106c9d50d6a1b6c3d08e23168628cc07b407f836e203c4ea8c650142062c00182d9041a2df403f8356841b000c050818b036e203c16c89d50d6a31944ee8bf3041a08745bb8b3706321fb407b421d8006203c16c89d518ca01fc527821d16124174786421d901e27544ee8bf307da275c649884513be262c4ea86b518ca27746528a3925962cec5ae8b8b15f209a47e485f3059210f4220802b06b6071c42688e30d7e17fc10e84e11bfd0fb66328277090e28f459e8b5f096228bc3488715023109de57d8d3b15e101fe3d0807f0b6e003c13b85570d0201f2106c0030142062c0db880f05b2275463289dd17e6125c3a784a7041a0c665bb8b79090e2bd2122c74f092e16dc55d8fc10ffe1b7434f818313ee091420583f0841b1d3c24b833b084205dc34f8207041a288a16cc9d518ca4ef45938b1f054e09bc13482c71a4a1b6c3d08e231636)) (q (ReplayFast.packedGroup 6 0x2aa00fc01f160d00c6216803081032e648a9895f1356168c5c68a411726004485286cd0dea0b940ec840108060ca404040d398d62acc8a940b7901a11fc20389dd13aa0ffc5f98c651e0e15f2055c807016d01962db84ee80a319dc3ca819e80871254245920d234203d40bd8e75030500d657783b3169d00a62438b28804f1d4455b400b93ae27740038bf3164e2c6c58f8d251bb22ca2001c035005201445a885a316f62e6c3468b990cc22c540058003004e07ac5c9801100ca47347e2923b11520ca419589e70f721eec4fc85150086246c13781c30649009e014803516f6002c50d802680cb168c3468b99172600447e2853b0eca22a2013cb990cc2009a028c029006a000c0058b7b17361a345cc866100ca062c0f58b9300223f1491d87b90f76261c4fc826f00a22d8488e887a80a32574170403580522e645bd803516a219bc5cd8b150006002c3a186d900a2062c59581eb034600445b09205239a168476e89ed13ce27c44b1885f18ca262c8bb8d5b089a09a47ee853e80a32e645bd8b510cde286c013c323162a2e6400187431656009c10d83e0806b000c014800b0236062c0f58217165500a60058003006a2c345be8a3116fe034c014818b164607ac5bc8051169202ac78f8b59036e275a055c80f1692168c5be86650e86275c64991090f1a244c343833b05c23b0c626812d015631ba028c0350006002c5bf80d30052062c0f58b7914622df458687430db21c6c19f8b37101e275c4ea8c9309d617cc0ad805116b204bc68c86090c86124422f415b8cc610f433481fa825f16d436c8805195e2c8a014ca3116fa2c3408d8b490cca168c40780291b75034e01a8b7d161a000c00587430db2034c40789d7000e2c8c09781eb034606ca097cb7d101e275c0038a1b1645034e01a800b0006046c0c581eb042e2c8a01ac00b0006034c5ce8b17025e056c5a9922501da2b9440f80350011056e0698b9d025e1a34001800b0e861b6440789dd13aa24ec63286b5054e1ec4032815b16c63b1c513415b867e016c57f8b4115261d0c36c88051a323e6c7cb8fbf094a24a403e92d51a5611b48098ae50c4207c40828cab02b504be0698b9d0006002c3a186d9025e2d4c40789d518ca1ad40b9818b165a07ac0d18b63259a4dcc21d82cf031f09a4226887a82e72e743a1832316a61b640c78b63100e150a097c0d30016000c08d818b03d6085c596411b80ca000a069c00b0e3605cc069880f13ae08746358b551492078458c40d38006002c08d81bd03d605cc3a186d9101e275c64981a301a62d5483c8b19172e41546dd881903f61e541a782d704a20b4a069c80f025e034c583412f825e000a106cb4f007a2d7a097c80f13aa1ad463289d719261d0c36c880706761084106881907ea33b41f581812282271c09780191f2e13340c1420d8cde3ce49d18a251e1a1a4416787b1077a3e5c0e38ed48367108419d88070e861b6427785c504d6213c1cd88c1076a029416e91a08347201468c81a318c609cc04f86a7036506f60b9811b0316000c00587430db21c6c9a88b1d26fa203c30189df019a08743c6898b100a068c2de81bd05c204040968e8f18dd05ce08d800300161d0c36c8a93101e275c64981eb041a483410b8ec50f1a090c24f81732015087633089df1316330c4ea8c65197a1a3423782a704d212ac18188f30f9e0b242e54217867e16dc10b824311aa1a042f242178e861b640d1831f13590836001800b023607ac0c5880f13be262c4ea86b518ca277465289d719260cfc3a1935115d63fcc50e8b1b108a2ca440380b30be605dc22088e3041a4ef458f88c1059212fc134824f06b6071c74b8ef70d7d08363a1833f0036201c36c82e10e7a068c09686a702020e6c30b8fc110aa178406e41eb849227dc804411b8016046c40789d7192607ac83c8b191bda286c59741eb80060c8c3a18a1b03d506ce68c85bd18c600640c084690ca606cc1bf41eb901e07ac583803d031e2c220f5c9d7000e03340c7c2ab1109046e001800b00cb0cfc094400b80060194005818b031e2c545cd8b5116f62e643378b8d041a2dec5cc866f1656290437681eb13f627e44ff8963192637d44c591cd10320fd4200811a83d72cac5bd8b990cde2e340e5c4530396168c346849b04de09a44c2887b06b61aea0c7c00b00ca000c376818f17222d545ce8b7f149241e458c8b0126a2203c22c89d713ba277c23f840718d632945f9898b05ae0fd42b0811b172e212c4e58e430cc61104357861511c64a820c7c00b0316019400181eb031e2c345be8a31164620344eb89dd13aa2fcc6328319039619942d18dbd0019063e032800b031607ac001880f13ba27545f98c65043a085c5c78453071a063c407421d80ca002c0c581eb101e275463289dd17e6275c6498c6b197a000c376866f0c06327401e881907ea08741168b1115d2172c58484870d0e1a3458985bd004108b64eb8c930cde20641fa82d7007a31ac64e89df1316332c3768845023608b45ae8b8b15f23b0c3318adf01da15b48f9422d93ae324c422866f10320b5c4ea8c6513be262c181803d18d632744ee8bf3048a173c2eb822d1d862fac2438b5e848b275463289dd17e61bb42a480c9110108b64ea8c6513ba2fcc0768baf044b121c566421d901e275c649866f1032180c16b89d518ca) (q (ReplayFast.packedGroup 6 0xcc3768003074a007400f8a3916ee2d745a692cb164e4e7c1bd82fb04d2070a00fc003074a007c4d089f9013e28c45ac8b2316f23cec5a4831507f61b348cb850113ce0e142f980510bcd027e229809f1e0e3bb42aa893101621a4469d8f39038502c65af8b450d9a32fc0e090c11a9d027e58f8d3b1651007e00f800716464ef459492f706f62aaa041c42b015209743a883231a46015432c83a500e21b6c3d08083173a2dfc5aa923516ca027c02180ad0d1225b44c3902b05ea1d8408984a50b1610bc283409f94922e7412e85f50ad6027a041c7a10db610ac3a883231a4601540548659074a01c43768083148a4b345b18b7d171e2d4c9b980b10782010c32e81cb13f60bec3f884b881632d4c3ac825d0bea276c04f4083874a10ac038808316ee2d743a08b4c810710ac3a88083078222740218665015a25b44fc81cb12221dd42f78b590f7e224c43d40ad98d631e406940438086129a041c083101502863448661099d027e36988ed00fa14bc4c881588107275c0038081819a2c8a038c25f09ea01840058b9d05aa2cba005c05f0016202a030c4f504be1d4419186db0f42129c24f871302fa12644c880fb047e043c412877d05760d948938a8d03bd00ce001842b074a007400080330b2e2b5c56d8ae715ca2b7c5088add0d22202c36284bf13ae275465e81af083221cc63282d100e206fa019c80b13ae275435a803317122e745c88b7f16862d943628007146606bc59780f71d9900ce40589dd17e6275c1d2805f00664ba40df8e83035d017e9668b63171e00c45a040338eb2202c4ea89d7000e00cc5938b5d1676050c07b40339016275435a803301ee05dc024c7ed166d00ce58f93bd163600c65178118804b0ffc33593b0803b000c0198b1517362e34012801d15c60e8457e8031009205fc44e816f01da0202024c03317362dec5c68025003a00c43468b990cc22c540018ae307422bf42e1937707f627b44b98963214a3ecc0508b508063000c1cf8b1515c60e8457e832303d616fc3a88b7b173220240c685c300622d44337819104360a3414b826100b225c40de861d1c3e04b409580190a52046a018cb99000e27e4776845307f60c9c57185f10b8e02840418b93002201643669197038a274420c841b13da086c072855511e20bdc1b0844701c222e200ec02500662e345cd8b15000600740988b7b17323b0c5958009122a001c138841b083a27e41d584530a0623e200ec39f17363b0c02f8b2b003a0022012c03316f62e345cd8b151732000c404839f00022e14362804915c60e8457e80610d1a009404f8b3f0a661764056833b02ce0f4c01880b103622e4a056c68d173219845718b151482170c9bb8915064e0fec65c89ed083610740f3813d11e2140c21e822906c1027e4048755037a187c17c8c271c3a1664064402581ca00944cc4061962a000c57183a115fa16d42e38b7b14822e642f8809f167e02b4595842102ce018407286a50a52483433f8512815b1b142998327000e0fec4d089f910ca3bb42ac84e711b2005c4f689e711e20bdc481909114ea29344368d7901c2032c1b0822906f9027e40481bd0c3e38744b88427020206b4340814a809316d45bd8b9b10120e7c09881251fb6188436b88990b0602b432b809f03a207740b0815d1506432c1c9813f1f120154082833b042209c40fe8631016201ec02491d5172502b67ed897100bf04944048ec3071e2caa019c0030182017c49b8751064602b40bd8b19162e00cc586417b815a000c02f81b2815b000c1cf80c100be24dc19181eb0ea220242de819f16322c44056817b00b218bc80a89710c26185c096933082f7000c49b818d0b7a0e7c19181eb0ea206f40bd8587025a0784095848b023614a46d9801904c244e438882c10fae45620f5c25d2479078609685870f42449c0ef86070f0a1664977417b8b7a20240bd89710c3902b62de8003126e0c8c3a88809073e02b402c82951016093c4ee8bf31af20b0a0cfc0030182017c49b819f031b10840c6419f833e000a0efc7a1224e1f9a0dec4c1098a36cc072405f8182000c404839f024a3b0c0bd805f16322c5c5868ff30ea20c8c00e80338066202a02fc00310123b0c092817b00be04c4060839f085600740de8b7d146215ac5a441bd837a2e745c78b531c421ecc4ed41bd85aa06f20e1c00713f2261c65c835b0a7d06f659781b782ee202a00ec3e90b7e0c8c3a88125101225c430e81b71b661614265857902021f9c46a8179003906de399880907d216fc09289710c3a07f4191875101ca04fc2658513003221ac54c81de818303040db8a1916322c5c586830b0d1a346c2e541b78182000c000805f036724dc404839f074a2b9c56d8adf0d1a067c19d80310842059c1e980e5049e4b2457081b18dce449c2958f55081a01820cfc8731aa103260968656818300040cf8a1916322c3c58b8a03161a2c4440589d713ba27546648c9317e631940cc845303462c0c06480c11625068e6498a631dda00120cfc00100be000c1d28add15ca2b7c362880b13ae06bc43980c1037d017e0018809073e04947ed8ec300be1b5c2c18db32196040415c817b12e221bc00c86310646105c725417b8efa0e3c2158b0282e719845a4415b8e9e187c22784970ef606c4286859b0c6104be026835c8237130478540ab938e) (ReplayFast.packedGroup 6 0x2024199809d084e14dc33f8971000e06fc7418037038a2e045c48b8307fe0ff422a807e806f00046498cc923562e2c5cb8b790332068a019c001075e20241998b25013a109c8d5867f12e2001c5944031901a101c4eb89dd13aa19843358bf318ca2ddc5188b7f024e2dd2016c97d0345007e000861f10120ccc21381bd12e2387200ec3450001005e2058efc801f11d41a0400b9d8a07ec3328b4880131a8420e855e800f16f421f400382ee2c8a000c00f0006001c0058267162a0e845718807073e00043a1800916560cec377922d109e1f2c35889908013003c003800b162a00245cd4001801e2e6c00180070016099c58a83a115c62dec5cc871b00022e1444c82270a8e2cac7618b6102aa013c5c986eb175a0612007c003000e002c2158b0d162e099c1d38937100e0e7c0c58b0316321bbc1e9922d0f9609ac4c886e3099a3e5c0008b0f1016043c4eb846f199200dc294807317fa39fa005c129055602ba003c01d0006002c5cc8b1517362e345bd8b61240a003c57183a115fa005c0038b5101da19bc6d08cf712be2cac63281a51a762e4a003c75106462e345cd8b99003e324c43c8007165607545c98011214a07141ec83f506d1007e5b08b7b17362e644fc8d3b1b162e4c3d8834c802f2c5400183a115fa2e345208b9900022e14362801f096209f46fe83110f7e009c6498007002e2cac2ac80f703ca37ca013c96d134227e42ff8ce504de044c640401f970a1b142e38a411732009c595801f1726004469d89f9192606d41a388c2804f1b14193800707f60f7c4c389f904de0b1c31a8571124a27b4047899711e20bdc2d6856704421bf41b080e90215003e013801d001648145b08b7b171a2e6c58a8b99000600b459f80310316003c5c990a51cb5003e5958b99001e2d4433792d31866072a018cb8d16f62e640188b93214a0822018c4b102622dec5cc806116a216843378235034a112c18a835501de2cac20e841b0bb61212016c027003a002c9028b7b171a2e6c58a8b9900060e7c016818b16561084091827f16a219bc0188b93214a08e41a38de0806319bc3a78043039602b44fc402d89b604c49028b7b17362e641b380a916a2093c33792c91726069459583fb03861efc4b9402782620074005920516c22dec5c68b9b162a29045cc8001170a1b140138b3f096209f42998dfd0f7e00b42588b7b17362e6400183ab04e2062c59580f71be612f4244402d91f223ec281801713da279c42f8c650bfe071c1374027a40a2d8426d8b850d8a00045bd8b9b162a29045cc80030b2e062c595801f01b62e4c0d784ae803f1b1407b816d0cc216a412587990f36279c4228017103205141a382f680170074001839f0016286458c8b0d1622384c584801f161e009c49b8acf06461d440168059160a0a54258880b145e3a9c12784bf13ba275408a8bf318ca1ad439282690d1d00b6001839f003a002c58880271632007c5878937064607ac3a88acf16122c347098b17143200b424b84a712fe2f2c69d89fb13fe217c4c58031067610840198a17052100ce00184210ea22c3408981391cd21aec18582068063000c49b8751092e129c4bf8d3b13f221e44fd89a30b8600c42d480330d0219fc46a873900f900ce3668e8500060e7c19181eb0ea24274628889b00a200cc25284fb13b21ca2028c6dd1216194c9d2857f1b6639a2019c4971c461e3446a81d924be03fa018cd3b13fe262c4fc887913f6217c3668315155617ec2fc9057018a0cb409c8cd1053d00b65848b0d162e00b44ba402796122c347098b190262009c0188b04804f2c6400f8b0f161a000c1cf874f004e13d424b862523ce27347e08ff3141e0f4a013cb09162e00b4583401f962e286440589d713ba27544ef8cbd17e631944c581108017007400183a50066002c56b8adb15ce2b7c348801f00622b4a00fc69100060e7c215832303d60e945088ae50ea2007c4bf8d3b13f627e4478885f192621cc42285f30166138c221888d004e16a402885a112e901463f9833b0b8e125c34f821b0b22081c1b086dd07ea060c67640279556074c2fc401f89b61a4400183a514222b9421587510dda0c8c36d87a11c4625d42d0837b0cde0bec134806f0386170a005c033000610ac1d2801d00e2007c013800b173a2e445bf8b5520aa2e5c1bd86cd0869002e21583a500160cec210889d00aa01449668b63171e2d045ca93731c1501565ac8b77166e2de473184b10d9a3182028c0510e822d72028cd510cde31ac6498879015a014463c881905320d546d085d10bae2d7c5998bcd0fde169423c80f3040214cc777402780060e7c2158033003e00741d280710c4e009c3d086db0ea20c8c21081cf224e04840f7915102c20a0c38940278066007c001801d074a10ac0388026803f000c00e83a5085600cc0388083003e2e745c88b7f16aa48d482a8b9706f61b3417b82e513da257c40c83550ba1007e001801d0066020c21580a9049e136c1d280710dda007c9668b6316fa2e3c5a98357265a2e549b989fb13fe1b3455589631346262c394832906960cac11184b50f3a174a00fc00308561944054825d0066196400e8083057a093c02a84db074a01c43a88323073e007c19d8421113a048c04f80ad130e27e40508e630ee9027e1f58f57241a06041c8818280a3324c76b8818803f))))) (q (q (q (ReplayFast.packedGroup 6 0x2fcc74c832f089a472478386a311220342036c00f170e2e3c3628031173a20344eb89dd13aa33244ac8bf318ca1154015c00116c62cb45ce8c6500122e3c78386b506660eb47b38b870d8a29145be92cd06ae34ec1538eff0f6200ac2d48ee7086a120425a8086805700041d683330082489c04e84fd0dbe225a007c031001e2e245ad802b1696203c01e8b74805700c4007802b171200745ad8699146a2dd4330880f197a172a015c001075a0ccc7b3800f0b6e007451a803116b62c945c48b8116ea4aec786880f0f621ef43df92db13aa32f477f8c6505a2172c004865b0ce6409c162807d0a4e0a1c289400f806201b40078b9116ba00ac5a6880f007a2dda015c02b00022d741d68333101a275c4ea91ab017900ae0008333075a20344eb91ab17162d744ea8c650012324c4be86b519923d9c51c8b772596362c53180b9059e09a421e8a97083200ac2b9884d0bfe3bfc0fa811300820e4c09f809d05dd003e00e806d00621b1440689d713ba27546648c6b19262fcc35a80630332003c5b280ad20aa2d5424082e52582014c197843d0fa630d40c3893f05d2303c047851b096a116a056c031001e2d9440689d71992018c362804b80020ccc40689d7075a46ac5cb8f6719922dfc77f80b903760104913809d09fa01f49ed86df1d5a2702020c0010b6e19fc293890b00960dd2007c80d13ae3324031806d0062010440689d718d6324c66486c5033227745f989d518ca35940d1800e80a719e41ff8818801f2d645a48f3b001d010640689d71992018c09d91ff13aa31943628c93033227745f981a3008206fc3c689df198624ec000813b0b6e1b1422a8d6523fe0eb45ac800910ee155427683ff10d2254c20385950cb6066c0cb80b100a62cdc94d84b11dbd014e00084db0fba2b6c0a08147022604540298393027e09c405640b1883236cc1378687072902b612782ef1d2607d4367406d80622c9c58f8b2f0d8a20344eb89dd13aa277c65e8cc9192647fc5f98c65131606646b28e99163e287459193bd059e0b4443d806d145e0d6c8c2409f803a45542419152811f168c33291530902038c2844041901a275c66486c5192606644ea847f038a47dc1ff81a108ee10f42e482e8806300c40208b2d171e2e745c38b7d16a6202c4ea8c651e0e114c7768555126215644ee8bf313ae31ac664873f0d8a291440485f1011e1ec4996809315fe02bc1ee878d1dfe1b044f281891f061102049c001075a2e3c5c3802f0b7a1b145a98809066617c4213832312e2024c05686130f1a18bc37c91f71aaa1d5410d8c571cde0a3a049c271170e2e3c36284a5037a1c9453a8b4103ee3fda020c01d0002027c40689d71992018c6498cbd101200c40208b8916ea2c945a592b90c06172c212878d0d1a02bc89387c702ad010600e809f101a275c6648063192631ac4ea80310be201045c88b5516fe2cbc580923521aa1b149608a6309c61cac446848105a636ec714832f118e03c2020c09f101a275c664806313be262c4ea8c6513ba2fcc6498031008225f40588b77169a180c3378a63060602e47e788b70f1a06fc2f38093015d02c6649897d18ca332440491ff0d8a023c0d1813b0f62398c5a480af0f1a3bfc8fb85c9031211dc174843c815f00041d688090666181c3fa86e90f061e14296820f015336cc250409f800220241998427006220344eb89dd13aa33246358c9312762fcc031809f17222d545bf8b2f171248d41918a631f9e1b1423f842503321e3408589bf015202b42d192250ad612044638e28815b000440485bd005e25c4309861d0c5e04b43aa9127026d02a636284a5037a1c840e48b430c9a1f0a04fc0010062010440689d71992018c4ea8c65192631ac04f8b8116ea2d2c95c8f070c06298c7768453080e15641fa83fd0882152417585d6813f00040188041101a275c664806313be262c4ea8c65192620241998427075e25f404f8b77169a180c33780b914c63f3c3c681bf13b60c0c2f385bd12e20a943d88607014e36cc1ca852d1c4a46c204fc001101a275c649897d0646275463289dd17e620241998427011e04ec0d187b11cc616f401789711692027c309861d0c5e04b400c8599014314b42c4409f80021b141d784a5037a1c9402c8b37049e425a020c01d101a277c4c589d518ca27745f989d7192631ac5938b1d16464df45928d65239a114c2038e73008212ac28140738cfe413a018c5b5101200c45c78b2d173a2e1c5be86c5101a27744ea8bf318ca21940398b9d171e2e1c047804f2659023e000880d13aa3194199899f054a020e127807f88321282039cb9d165a20344ea8c651dda27745f989d710f209c40ff8001075e20344ea8c65173a2024199809d1ece109c03981f9191e1ec420c8eff0f4e0392039c67f12e2001a018c031101a275c4ea8c6513ba2fcc40485b500a101c600e8b8916ea01be33082ec80a301840284069800226342194061800233240318c9306660eb402781bf1d06109401b81c517022e245ba8b8307fe0ff422a867300fd013e0008333009d01460008333164e2cbc57584871652013e2888f2101324da2018c001101a275c664806313aa31944ee8bf319260ebc1998043000600c41fa93bb06e6013c0df8e83006e01a2027c0010466202408e400380062cba021c033000233240318c93075e) (ReplayFast.packedGroup 6 0x3324007834907ea000440393db0181030e6a380010772030c2db8003037e03cc0078425038a196c1fa804b1c8e041c9708a850faa17b419b8d2f0ee211740eb8513050a05d41a140d780020b2c1e240c39a8e00040078805000606fc0798425038a196c1fa8753009620344eb8cc90183000419983ad1cfa0aa410d80df01821bac59c8af7111e2b72060c00106662cf4570888f15f501760df8d8d084a07140ce8b29164a1b1c50380c0809703cc02c8149001d000e001800f023a1d64079871b009624b440889d713aa31ac02e80bd01862ccc06b8b5a80bb2d5460c805d16c9030e5988b5502862d12025c00301e6003c08e87590e3620344eb89d5197a324c4ac86b50272087476286610d1229245c48b4316ca1e6c7bd83310096145c06187ac82732d6459b814316fd000e09c811d001e1c6c406810113ae275465e800318d6324c09e93b105ae05042d18ac30ad6023c038414196aa08745a4413d8cca05ca09dc109055104e600780010b6a214208ec0f3001e04e408e813b1022275c4ea8c6b1926319409e813f80021e8c9138eff0f1a016c19983ad0c4e28ec0fd81630cb6046c2e28373016206a43ef413d826a003a09dc9d3001d047600087c50276047477f81090d022e7c2f4411d80021b8408e87850c0e3ab419b934d02120abc04c413b80021f14370809b0c4504e6097800e826f2e7c000413580020eb4199804509a6260a097c5bd10a20002094c001075a08c463f412389020cbc3e940d58002171411980d4823b16dc370807b0cfe0d4a022c001075a0ccc40384d31b661adc5158e2b072e029413580190b8a01140ed89448237201c14441198b6e013a08ac6a51369044600086d91a8904160008b2923562c92080c80f192a002a079c00f01e60004199880f13ae324c07b80ff252a031207fc001015603c407b86290e920ccc1d6884f100e06fc0e283f501f6015c2638bb081f70acc00040ab80021d2419983ad109e201c3708e59016a02ac26180450d6d03de000874906660eb442780f1100e13241eb846301ee06fc00580cf18621a9435b40f780021b64256829c81e7003c000833f0e9203cc1fa92270692166c3c681bf0f8a153a079c00101e21d2419983ad109e201c19f82b31c8e39f405a824705be096a078c0010666186c1f140ef8cb61092076c001020e34f49b440b7816e0312074c7b51c8604ba060c01d164a02fe0cc882a806307e45be400f80622e3c05f800f16a62e745be89db0f6607e2007c031173a02fc5be868d001e02e45b180b70b52204c6d49320817f003c0188b2d010e00045c784f90efe27744ea8bf318ca1ad405f80c516c64b349b98d4c817f00041998b9d171e2024056932d172a0a940418d78815b16f436d80ac8063000401880c11722003c27c8b01165e1bb405f40c180622e4400780c101722dfc5b280b7101a1a242d49147168503060008031001e13e45808b2f17221bb404380bf80022d541d68333149248d4406840708fe275c4ee89d507ea0ffc1fe8c6b05520dc45f880df0436175c6dd854908fa1fbc21e8881017e0e72043c08701a500f6000852f0da900c60608031001e03a401e40eb98f22892074c80f13ae275465e8c6b18ca1ad42f78775107203a400084f9018a24b48be93af193a01ba074c001101e275463287750bde20e44ef8cc313ae256419983ad1ece23544848537093223f405b929b0cb6101c1fa83c727b6095c9a3856f110d02de0008333075a3d9c484849911aa0384711859b09b100f600083ad001e13e4060803101a6031402d8627016e1c0401e87a101c62afc0658077082a4754154852f01f9032e00080cb1211038e000816301d100f640689d718d6038c63c803c81d3000448488d5075a0ccc06585270f061dbc6ba91270ab6242c3fc8e8e816f0004060800f01a613e4062862700b620344ef8cc3006203949a38ab701c600f602a803d0cde083405b8b5c81cb00041d68d0d0626058c46a89090e22123c0af40c58e9e0384314805701d6000407080570e9e0eb4913890909fa07b436e848b0a1a04d4062871081c72d145a48bc31e19038600083ad0e9e0ccc189820481a700041d683330b6e3d9c46a8909093219fc2f683f3253503461fe843d1102032644387811e39030606480c1101a003c4ef8cc313ae324c6358cbd00020eb427c80d1157e1fd40699347082a01bc15492371691034e000934700de462c5a48e910551034600083ad0666414a065c07b0db61ea429391d4819303040078001007216f41d684f901921eac0118abf0939008e000807910120ccc18983071052263408b8e8f12e2147c38b8023232634c428540c980020eb42de84fd0476127201cc001075a202427c85bd0e9e00e468680571ad610e43fa85870916130408d82dd0e22141c2949227018b1f8412d40c18172003a037c01d00dd02e600084f90b6a0ccc1d68f671212235424c876f0939021e000806d0b6a0ccc1d68f6711aa242433f869c8063003c018880d05b20202018c00f0062021a056c3890001021e406801d13aa31944ee8bf3197a2874591937d0b961a3400085bd164e13e4575848716521b6c1c44031801e00c4591406d921a0002018c00109f2098a007c00f170e2e3c362803116c62e745968a4500da2d4c9b9881113ae27744ea8cc905a6319435a84810d8a)) (q (ReplayFast.packedGroup 6 0x3bb453181e90562101428184411e0e25f45c040398002011c199820327b610cc04e83f5082608cc33f81c525361e340df8d2f091a475405889910fee3232019c1fb01a24ec2011ceed1926298c56f8a1115ba114c47f401b88d2144c0d38f54803316f405186a50a5a11a41ca8e25034e3bfc91740078002006c001839f000e006401180b9027a00cc55f826c806700041998003073e26341b883f5081e202a011c0011016275c6648063004604c403485bb001a10645aa82cd1691008e40589d71992018c65e807100b200cc03783a71601006600080071012006c001839f003201640118087015a2afc6b580390fea18bc40589d713ba324c5f980611b660404515831b049e096c1fa93b1246a3ce43378d79169901862de86a5174d008e00085bd10120ccc40589d713ba27546498bf318ca018401185bd0ac61a9404887c70a5a02bc1ca8469034e3bfa02ccaf5074e2b6a011c6b71b662a740804019800216f40038809003601a41838e1b024a20a44c68117022a25c41278213041e158c30e880b094a07f42c289d713ba27546498bf318ca1e2c02c84fd0f56008a003c0010036000c27c80191016275c4ee89d5197a33246358c9317e63194031800700e20094050806f012e2d0c5f08b5481432ddc0938b7e812f0004199809d00f62024213810109f2198421280970f8e023e290922e80870004310809d233e156c8684007800213e4001801b0032202c4ea8c6513ba2fcc4eb8c9306662024213810106460e7c2de89710086001c31786130c2e132c053812b071608cc146400780020ccc404842712e216f408085631c3604941f4824f0c3a1294265858501f203740bc865500f617d400380599d0602445e040078a62001a00cc0010666202421381010ac613e419182710eaa06f43998019003e04f402c80a116922dd45bf8a311016275c4ea8c6b192625f404740a18142385421240a1812e0282080c00110123f8c35b40a18b321f1c3f340978f1a3854762401f8002187c04e859b0926059200cc0010e6606f43aa84f90666202421385bd003e25c430e812d0032158c2cc805d012e1ec42c080a113ce10dc21240a18be2319460a80a116ee2dd45bf869b1aca1f8c78e40a198ca385404840978002017419187e70b121ebc2a985290caa0ad49d24091837e298c21281c520f219bc79c867307fa3bb4512809680bb1f1c0504059803a2b7c5738add15b60ea456a880b11f219bc4ee89d509562fcc6328d650a0500ce50889d713ba27545f98c6519262b7c5738adb14c6049a014c6a51bd5006e597800116462c9c00d84f915d6202c4ee89d502ee2fcc63280ad0051006e000880906662c8c001839f1016275c4ea81771992324c63285bd00ba200c35586e70fea04ac053842700661adc05887c70a5a389485f87a3245d003e0008807173a003c5b186991026275463286b5086209ba007c00111d2201c5ce800f1892106408f400f80020eb41998c8d145616ec089824f042a35bc43a400380062e7400780590e86024408080010006003c36c88071ca6006c18688110b7e27545b186b508624792080c00f00b2000419987430251030640384c90b7a1a9c3b6409180b2003c00080c906660cfc36c82dd100e13f43a280c480b3000c5c38b2d001e02440608b411022275c635888916a62d0440889d513ba24ec73d805901772df46328b87173a29145b192cd059e02ec21d863480b300041d68b410b7a012c0898125025a2b9402c862f02922bfc10a901301be129435683090d4a4cda060c00301222d4c5ce8b2d001e03042d18b8716fa1a3432e880f189222b44eb8c8f0d8e25641e782d281832d4c40789d713aa277c4c58c6516fa2e1c5ce8a45015644d40608b63259a0b3c21d8132818300043a48333075a213c2e2810108c6012c93b86ac8123000c5ce8b2d001e03045a0880d13aa03b409c810f000200745ce8b87101a2754632830f054a157c4ee8ca513ae21e4664871b16fa4b34776812f172a44d49b187810f761be4236847b08e222fc04884ed21a223344a48ae509ee0a6c15088270456096460d413998ca047e6478b7c81db000420c8333203e201c1d68a2b191a09ac08980ed14a2037c10a410f800203042db878d001e0eb406b800a812f10f42f380968097201c1c789710095035e3a58323110a035a060c001001e030404d83ad01e2022c079c0f30236043a079c001075a002a060c00f00020eb4078808b05fe1acc08d810f0025002e3598012800720344eb8c93018203cc005800f000603cc3a180c10db21c6c3c6871108da203409e8219028103ce060800f01e6000c08ec0010e860c342e28c7e820300041d683331a321cf41cb40e580020eb419980c900b61d0c36c80e51306346431340c991d20002060c001001e030400140c38002030654992270e86044409d807c809700041d68333100a0e64646861d085235fa009c001100e394a001c00301e620344eb8c9319920174007804b002501ae60c8f36802701ac0df8101037e20344eb8c93038a0ff41ff8cc91b1a275463292352572441c43f86c71aaa054450380131dda032421e40978f020a92025c0f30182000400780f30136035c00780c301e6012c00088050e961d341dc90d11bb61884083855b023e025c3b390db0cad030e06180f30183000c0df881113ae) (ReplayFast.packedGroup 6 0x202c13590d313ae0e64649908f01b63b6a004c00104ca2f9c8fd800880170014001839f0016007c01787cb09a236542df802b173a29245978b01000e2d541d381250ad6012a015c00500060e7c00f802b005a0052017c00106661a0a016c005003e000c005839f00560164016862f1016008c017841924a6258425f402f80020ccc403839714563234030826b025500b600180050016385407b402b80020ccc40390cb1d1e386c092841904d612fc2df86871d35007e3a58463139d002e000839f011616d4004800a802b2bfc1d38ae48013000404d80d6800b0004002801516822e3c001800915ca0e9c57f84f9170e1b145ce8b2d16fa202c29989d713ba27546648c6b10f22fcc63288651dda13b40ff8935003e2d4c44480930175007e0008005002a2d04001800915ca0e9c57f8b8f16fa202c4ee8bf313ae21e44ea8c6509f22e1c3628b9d10ca2cb477681ff12b233242998333073e0274015807b0f46202402084271c4204043d8808e802b00040028b8f0006002457283a715fe13e45c386c5173a2cb45228b7d1016275c4ee89d513be332443c8bf318ca262c43284531dda13b40ff8935003e2d4c39f80930029007e0008005171e2df45ce800300122b941d38aff09f2202c4ea8c6508a6275c4ac8cc9066600ac0de801e801300040028b8f165a00240988b9d16fa00b43bf805f13ba275470d85bb10522fcc632824f083235e416682a5172a1ec400c402d804a04c45ce806900bd00960008b7d171e04c45ce84f900be202c5c385bb13ba10645f982cd005d00260708001171e2e1c3628b9d148a2df40048b530efe1cfc4eb89dd13aa277c5f98c65131600bc229801596c64b3409982ce801300040238333173a01a4312803b08664b343fd8413236e01fc25f400796020e9c5734005800e000c0028009002a02dc40589d50d6a00945a18b9110022dfa012c80b13aa1ad4011804916ed008e65e846f00de0e9c50a40159016275c4ee89d513be32f46648bf318ca262c03180150d12198491d806f0d722e445b28b890a8a1b140dd401599262dd45918025014100260008005000e13e40048b9114922dfc5b28b890d8a1a242d4880b060a06ea004c001000e001427c827100122ddc5ba8b2314622d64362880b0b521a6421a89dd13aa12fc18a8481065e2fcc20e841b1451002640589d7197a3324031806e800b00040038003073e00240028b9116020e9c573880b13ae005406980e1139a415491a8b5500b6189c0718275079100565bf8b2f17222c0440589d71926298c4ea8c6513ba2fcc6358cc900060e9c5738b89002a1b1486a905516aa4b140918434800b0004004800700060e7c00286ed01a6202c4eb89d5192631940168059157e0334019820d0166008c1d3827715f100ce00085c506661e8436d80cb1ca610543938373007a03f2016c001000e002400280d3018a202c313805b0dda000c1cf8131139a058c07189090a6e020402a802393ae31ac07589d518ca324c5318eed00461a4434a93a70065008e4ea8c65007e0a9c3378bc2800b002400380031016275c4ee89d51992324c5f98c6500c6001402c803701a2008c1d38af9005a2bda01bc0010006002400280591016275c664806313aa31944ee8bf319260ccc1cf85b700a23d9c3fb80390cfe014c7418105004600dc1d38af680a7000477f852711da242c6c0403980021fdc1998f670b6e489c27e807d0faa3ab419082e3046e096c04c85c10a52109432d890a800b0024003880b13ae332403189d50d6a31944ee8bf31926005401c8f3b16922ddc5ba8b2316b21134029897d000900e600480071016275c4ee8bf313aa319400a8cc900c632f4001839f019a043c01c807900f61e8c29380710fee3d5436991270bea04840a9407180021e8c03d83331d1e449c3d3922f014601c201cc0010666489c01c852f0a5a01c465b823d134d01c60008db310de1adc47089908073000491380390ff21f5406e890a807300041998e8f224e00e43fe8ac08073000491380dd121602c4289837914563cac54f40158002324c00185b700a24f6c21987f707ea489c75681c50f1a1b4c06d40098002001c001839f09f200545bb8b7516fe2c8c5188b591016275c4ee89d519262fcc632897d001200140298b49007202ba00ac00109f2001c001839f002a2e445c48b2f16ca1b1440589d713aa33246358c9314c6066403880af15ce415491a8b55258a12044758da080e3000400e8a4904e204c402383a9168623ec6c18440802b000427c8323000e000c1cf8071015e0344405810f002a01e403d87a30a4e01d43fb88dd23a901d60008333084e047c3e3922e802b000406a8333244e0054297852d022a36cc3ea84450fb601d415a84ba824f17d4146411f82e215d408ac0010666109c0b8860f0d6d043e4ea8c6513ae324c0df8091239a114c5a640158002489c4eb8c6b01d627546328cbd01ba242c3ea801481bb007432d8685034e06ac2e54015800202c400a80a519190346066880a815f00041998203013a19fc04b862d25360734697890a812f0004199809d0cfe080c19184930bda02bc1b6828d04ba025c04c40af8002080c199809d0cfe124c2f686e5012f148c4854071803a09c4001839f02620ea447c88fb1202202c45a89d713aa277c6648c9318ca262c0318039019a))) (q (q (ReplayFast.packedGroup 6 0x2a4c088806b00f9008e011875101d6232c46a80550109006e00d85c70043000c01b8005021a034200dc00301960184052801b00ae021c40680fd000a277c6619347197a02dc07a8095009a008202bc80d0196000c03080a5003600144ef8cc3268e015a026c04d000a20344ef8cc3268e262c4ee8bf313ae324c65e806f06022e440748b9680af000c03080fd000a015c01b8cbd0076021c063805f01a2202407a815b0436037c4478020814b203406580a516aa039c5a440a58196040c00180610006034c01b8005018e017c2108ced153e02941c941038196053c00140e780060f0407340fd93aa31944ee8bf3000a000c1e08ae715be089457040fb88320b3a07cc21f0e460b9201ac6e1006e064a00dc00500060f0400d8b55006a2d3207bc10b0ab1032e00180cb01dd03d6580806f15e903be01b80f51d5a031a06cc03703e5034e21182b701a5032e06c8003002e032c01b8005084233b40528a0d050225ac22240d980060c8c01b842101b101b6051806d00ea0edc13582468003263400040ed8ede0002075c2e700010396333800081c7080c00040e18c36000206ec3870001036e5158000803b00742e540d98a72000206bc25b0001035680b800081a7295400040d185520002067c4f90001033608b800081970f4400040c79cfa0002062c731000102fe414800081774f6c00040b38d6e0002058c6b30001028e2198000813b02740004047808e0002050c0cf0001026e356800081331f740004093a3560002048d29b0001023e9b3800081174da4000408587b60002040c4fd000101fe913800080f34b840004077957e000203ace1b000101c600e877680d7104400040639ece0002030cc830001017e1d6800080b71054000405582120002028c1070001012e081800080932efc00040418666000201fc371000100f61bc800080770cd4000403788120002015c4130001008e1208000802f0ebc000400d87760002002c001001a000c9b38b5307760cd4204837301be09e4002400d80020eec001833508120dcc06f93670262001440589d7197a31ac00691531449001600080050006102419a80e107763d741b988a101f2123c3d58339002d00864ea8c6513ba2fcc00183c116862bb459d84871679005e00088a10b8a0eec19a840906e646d47ae807b06e2021407c848f0a4611ac76180f50a6a135a002c00100064d9c1e08005173a3b0c9b98b63259a1dfc25f89d518ca1ad41b1818e800b0004001936702620084000801d0006008c00b9367081204c41e080f11016275c65e8cc91926018c0068ced143e036c2128e8300560012011c00100064d9c1dd8409008e22740118a45173a2e1c5a08e7b16fa202c4eb89d5199231ac444803b172a3cbc105879304360de406f84e91d862d8a011c0010006011c09893670043008440540178002000c9b383bb0046005c57f8b8716a600dc73d881113ae3324635800116822d4c001840916fa222401d8b95041635c410d837901be468c2eb85a50b4e19c4381403b8002000c20481f2806f0004001936716a62e741e08ec301e24dcc5b192cd171e0c546778381097e071c3df887a802f000400193670262005c408802193ae32f46498c6b1992000c1e08037004230a4006c56b001a2d5201bc01d00d606fc2128fd31b1a4ae4883819d1e721b1c0cc8d831055005e000800300460eec9b38409066a108420880f1006e005c27f8eff048e1c641b98cb705de053201bc01d101a275c66480631926000c1e081bf084a3a0c1a4802ba572281c0ce80be804300040018409143e00945df8569147610642e284bf0d0e0082012c0010b7a102419a80c6804700040019367008e102444e81311d86286c012880d1442275c6358ced1476287c0df860300a9006e57783a715a9002e0008333121201dc4d34005901632540e24003800a000c005802d00362e745bf800701e2202c4eb8c6b1926008c0728a3a80470004199839f13061f2c051861b27b610cc1fa92270372071462c8a930a3e1e2c06d401b80020014005802d100e000c1cf802b00361b643a180c501ca016400a811d027a24b43468c7f004610642148c8f138e27ec1af8f9710be38bc5a2402380021d0c6868807191a0364230846706721f5c7cb401b80560014005802d0006006c5968b53002a202c07889d501762d0200dc02b000a002c016880700060e7c00d811b00b200dc40589d713aa03340118c6b1926319401d830f012204fc09a403b80020ccc20c80cf191900de70a80fe803700040158005001600b41998003073e04c4078861b1306189c02d87cb02c6202c4eb8cbd18d6324c075800d006e12fc95d801b0b8a46ac6ca90d3094a3d5406d90ae80370004343802d01e2016c31381630666260c3e588071d1e186c01d90d3232628dc00d80ee807700040b1880706663a3c4c1861b26d2000434380f926361334294851d0d0a28da01bc0010666000c1cf89830c36201c20c8a2b191a09ac4c885c5006d0036006806f169100de00084cd1926158c1998003073e14a42358fbb094604d429b8105110e3f4a016c0010666201c3a582651d2a03ea015c00106660014001839f1ece00ac549890880570014004800b000600ac00a92cd01e203b425f402b80120e7c079800100120ccc1cf8f67100e260c747810727b610cc9b483f51d5a) (ReplayFast.packedGroup 6 0x47348aa86bb032a01c2000c0050006002c5cd801900062e34000800b001e006c0018b9b002e005200dc003000a002c5cd801b0033004485280188037001c0028003173600043d080cf0016003c5a886650b462dec037896322a6173c06f846d01aa129c07680030b7e2cac020805f101203443fa807f0a4a1d5c39780a8802f000c002800716f62d44332874f094e11b40108c40801f0014001801700162e6c007801100333f145bd401780062e6c852800f8006000436d87a11c46002c5cd8b8d001e00560018005000e2d8434c85a9167e2dec00b8d4a801f02e4000400b800600540058b9b171a006400d8b930022000c3668037001d006e06c800a8033000c005800117361ec485286db0f4201ac26e400b800600545c6800b17262e6c852801100362caa005c00300161ec400a80010db600645cd8b8d000e00140018b6116a216845bd92050cde362c00e835f10be1d3c9698b3e8017005400087a10db61e0c293805f0066002c03b4019800600545cd8b8d003200dc0128b9300224294366800f96f6000c002803b16a219bc8e6896f13de10644d8800f07d50066001801517362e34595801917260044852801b96f6000c00380050d9a2d4433791cd12de27bc4f389b118ca078c22982a1079a18d4360836e803302b40004015810e0002007c29903c5000600280070006003c5c28b9b16f600041e0803b006e00545a8895112be279c8e6885b0f36027a00bc85f00dd00060018005000e2e140078b7b0cc22e6c346801b0eb22e343628b2b002e2d442d1801915fa008c098800116c21de43e8831520ce0b6c776826910a5008e0018007000a2d442d18b2b16f61a343308b850d8a2b8c011806f1bc20bdc1e585d48003017c0208075024a02fc00080cd22de1f1c01f820f026e2f5200cc003000e00145cd8b7b16a2009c59f80410b461a343308b850d8a011c037830515c6258c17b80190112454c620832f065a202423b88eb0aca109c3cd8943020222a42b18518804f000c0028007170a2f84010c96300dd005e00780170006001457e8b2b17362dec3468661171a2e14362802115c601a405d8b6107ea16a462c89ed13ce0bdc632891b079e0b3a010c003000a001c5c28b2b0d1a198436280231f8a0a9c6f0879b0f3227ec4fc89ff07ea0ffc4cb89a312b2262c0638443263e355c390821b0e460bf46298fdd0041008e0018007000a2cac3468661170a1ef43df80230f361e6401080270abe27e44ff8c93131617dc62c4027800e00142f3888703ce1212011c003000a001c3df87bd170a1a3433086c51d8a48ec4f689e713f2265c48d8eed04de30441e780f90aa900860018005000e2e143cd8799004227e44ff8c931316298c04680f68043001400387990f363bb413784b30ae2179c4f881e7188d005e0028003170a003c5bd866117361a3400d8b8d00062cac0208017013a14dc00c401b800600145cd8b93214a218a00cc003000a001c5cd8b7b0d1a19845c286c516c216a4037831510be0bdc77282db1a960cb425a855d0ace252c31a8593059e335c3b04017808202743d1807b002e038c19188090086109c08087c70a421e1c0dc8126801f001c0018005170a2e6c5c68b7b001e00645a8866f003627e43bc8c9316c20094212401b800600dc00d8a1f004a012407d8b608037000c002803b171a2e4c00890a5084a465c4f7841913620fac14c83d88033003c00ac08f006e10846768c3701dd003e002800700062cac5bd8b8d170a1b145cd800f16a219bc00a8afd00ce00645b092050b421de400e82f7062a3bb4134896310be0cbc196847312aa0dda00cc003000a2e345c2801516f6003c5a8866f0be200645c9842513da27bc4f389a31362319456382f08033202402f8041003202fc0808db3016623840504015800a000c5bd800f16a219bc5958b85171a005459f8c390022006c5b0920517bd006e0208809084e040400cc7c7003100560018007000a2dec5a8866f171a2e143628b9b008e2b8c00a8b61240a16843bc801d05ee157c11783c309090056001800509b6017c0208b7b171a2e143628b9b0be206f4404842712e204042b1859900ba2e4c00890a5084a218c4b789ed0d2e106420d89a3014e34cc2768447049e24d413d400f8006001c002805f00822cac5bd8b8517362e34031800f15fa005459f801b15c600843fb880916c2481413e84b100461c544f380388043000c0028b8d170a017c0208b9b02322e4c8528093134227e48e18083232d006e001804100be018c5c2807900d2028c03f802b16c2091c13e86e9004500560018b850b6e010402f806316f6005400d8b6100422e4c0278eff0fee008c03f808100fa3ab419085c101ad008e2db867f00a500860028093095d006e020801500be018c039880900fe020403e83210052035a00ac5b700f2026433f807e801f16dc02f8041013a19fc0078015015e20242138971096e040200ac003170a2cfc0208b7b0d8a04c402180a311322d84048821b096211b45348026801f017c0238096800f000c52040059732000e0108007000a006c06580c9002a000c032833f001d006e00d8007000a032c0018061002a00dc5ce842100d6034446a8031018a1ec4072932c8037021c06540078042006c065800500060f04011800700b206dc043401b8042032c00d80030e86)) (q (ReplayFast.packedGroup 4 0x2d4433281fb13ce31944f6885f00be0004403804118f6037c0098b61005a3b9c29e809b094a1ec47a4401380be0004403801f005e026c05a400f800a000c0048b510016199400080ab23323102006c005000600240008011015646645cd8b850f1e2d4400586650e3600345b08da5017a257a006c003000a001c0048001002202ac8cc8b3f13a62bf45cd87c5170a1e643cd878f0f1a017c5a8800b0cca168c38d802f006a2dec2b18b2b17c21a344af896518d6258c0b4833118ca246c49d89870216179c49f89bd10820a4c35d88af1fd214640f484512025002e001800517362e140048b5100022dec337800b2332003442b8b93008a1e348e689ed132e258c771400d800a000c004800b23322dec02f8041170a2d4400080e124ca215c5c981351dfe1e24025805b0079002e002800300122d445bd866f000203fc07889ed13e22b8c4c5800b16c248147d8400b80be01040008749109e17140788009003e00bc06091fb0d4a028474d40098002030c004800b0002017c079800100be02c42da801280130024000400b80062dec00680510002010440380bb014600240458e8f005646dc036926b01b60e645cd8b61094a106408983f880030004007800b00060014003803716a219942d1803b07822e6c5bd868d12a2257c4f389850446) (q (ReplayFast.packedGroup 2 0xc0028b9b00122d445bd866f0002002c020800d001e47344f68963188211b406e90de801f000c000800b0e8604443c6801104921f141a880350be90036000816b00170014001800d00122d44005866503f627b40078b3f00262e6a007c00312c6003c5c98997001a2e140048ac516a1004e00280030012) (ReplayFast.packedGroup 1 0x3000e00140048b5116f619bc000800b0e861b645cd800d16c248142d083d5003a0d7c4b6898712c609a422682f51496088c93784b2801b))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457789 : (runProg 6 (evenMask 217) (s2457789,get4 s2457789 0) p2457789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h91 h96 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457789 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2944 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z806 1),Z3895,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,Z2198⟩,⟨⟨(R u7 Z286 7),Z3390,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z978,Z3969,Z978,Z978⟩,Z1715,Z2362⟩,⟨⟨Z457,Z3586,Z457,Z457⟩,⟨(R u71 Z1148 71),(R Z4047 u127 127),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1842,Z2568⟩,⟨⟨Z622,Z3756,Z622,Z622⟩,⟨(R u91 Z1356 91),Z4147,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u71 Z2000 71),Z2745⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z3118 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z854,Z3915,Z854,Z854⟩,(R u96 (R u91 Z1561 91) 96),Z2253⟩,⟨⟨(R u71 Z312 71),Z3443,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z3991,Z1022,Z1022⟩,Z1744,Z2401⟩,⟨⟨(R u91 Z506 91),Z3627,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4081,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,Z1881,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3786,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,(R u57 Z2067 57),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z886,(R Z3933 u124 124),Z886,Z886⟩,(R u128 (R u96 Z1631 96) 128),Z2303⟩,⟨⟨(R u1 Z377 1),Z3489,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1055 u69 69),(R Z4009 u124 124),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1774,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3663,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1260 121),(R Z4111 u126 126),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1918 6),Z2646⟩,⟨⟨(R u7 Z697 7),Z3823,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,(R u121 Z2106 121),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3339,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z929 91),Z3951,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1675 65),Z2332⟩,⟨⟨Z424,Z3545,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4027,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1806,(R u121 Z2525 121)⟩,⟨⟨Z578,Z3708,Z578,Z578⟩,⟨(R Z1294 u58 58),(R Z4129 u124 124),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1952,Z2706⟩,⟨⟨Z739,Z3864,Z739,Z739⟩,Z1459,Z2158,(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 (R u91 Z3041 91) 121),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z824 65),Z3899,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1508 96),Z2204⟩,⟨⟨(R u7 Z294 7),Z3413,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z989,(R Z3975 u126 126),Z989,Z989⟩,Z1721,Z2383⟩,⟨⟨Z466,Z3596,Z466,Z466⟩,⟨(R u71 Z1155 71),Z4053,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1849,Z2577⟩,⟨⟨Z633,Z3760,Z633,Z633⟩,⟨(R u91 Z1362 91),(R Z4152 u127 127),(R u91 Z1362 91),(R u91 Z1362 91)⟩,Z2005,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3166,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z863,Z3919,Z863,Z863⟩,(R u96 (R u91 Z1566 91) 96),(R (R Z2272 u112 112) u124 124)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3456,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,Z3995,Z1032,Z1032⟩,Z1748,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z513,Z3637,Z513,Z513⟩,⟨(R u57 Z1225 57),Z4085,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1889,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3792,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1396 u27 27) u32 32),(R u57 Z2076 57),Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z895,(R Z3937 u127 127),Z895,Z895⟩,(R u1 Z1644 1),Z2311⟩,⟨⟨(R u1 Z385 1),Z3500,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1065 6),(R Z4013 u127 127),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1780,(R u57 Z2496 57)⟩,⟨⟨Z554,Z3670,Z554,Z554⟩,⟨Z1271,(R Z4115 u112 112),Z1271,Z1271⟩,(R u6 Z1924 6),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z704 7),Z3833,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1433,Z2122,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3353,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z937,Z3957,Z937,Z937⟩,(R u65 Z1682 65),Z2337⟩,⟨⟨Z433,Z3555,Z433,Z433⟩,⟨Z1110,Z4032,Z1110,Z1110⟩,(R Z1822 u52 52),(R u121 Z2532 121)⟩,⟨⟨Z590,Z3715,Z590,Z590⟩,⟨Z1306,Z4133,Z1306,Z1306⟩,(R u7 Z1968 7),Z2721⟩,⟨⟨(R Z760 u32 32),Z3874,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1471,(R Z2166 u122 122),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z832 65),Z3903,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1513,Z2216⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3424,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z3979,Z1000,Z1000⟩,Z1727,Z2388⟩,⟨⟨Z473,Z3606,Z473,Z473⟩,⟨(R (R Z1187 u32 32) u56 56),Z4057,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1858,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3773,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u91 Z1368 91),(R Z4157 u127 127),(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2022,Z2759⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3180 u58 58) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,(R Z3923 u112 112),Z872,Z872⟩,(R u128 (R u96 Z1617 96) 128),Z2276⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3471,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,(R Z3999 u112 112),Z1039,Z1039⟩,Z1754,Z2437⟩,⟨⟨Z527,Z3645,Z527,Z527⟩,⟨(R Z1237 u27 27),Z4102,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R Z1900 u69 69),Z2630⟩,⟨⟨(R u70 Z677 70),Z3806,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1404 91),(R u57 Z2083 57),Z2806⟩⟩,⟨⟨⟨Z163,Z3323,Z163,Z163⟩,⟨Z902,Z3941,Z902,Z902⟩,(R u1 Z1653 1),(R Z2323 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3510,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z4018,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1789,(R u57 Z2503 57)⟩,⟨⟨Z560,Z3694,Z560,Z560⟩,⟨Z1277,(R Z4120 u124 124),Z1277,Z1277⟩,(R u70 Z1940 70),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z721 71),Z3840,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1450,(R (R Z2140 u44 44) u58 58),Z2845⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3376,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3961,Z951,Z951⟩,Z1696,Z2342⟩,⟨⟨Z442,Z3566,Z442,Z442⟩,⟨(R u7 Z1122 7),Z4038,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1826,Z2548⟩,⟨⟨Z607,Z3721,Z607,Z607⟩,⟨(R Z1317 u122 122),(R Z4138 u126 126),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1976 7),Z2725⟩,⟨⟨(R u96 Z777 96),Z3878,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1479 u125 125),Z2170,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3111 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z840,Z3907,Z840,Z840⟩,Z1534,Z2220⟩,⟨⟨(R u71 Z308 71),Z3433,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3983,Z1004,Z1004⟩,Z1736,Z2394⟩,⟨⟨(R Z495 u27 27),Z3613,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u120 Z1196 120),(R Z4062 u127 127),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1875 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3780,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1372 91),(R (R Z4165 u124 124) u126 126),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u120 Z2043 120),Z2770⟩⟩,⟨⟨⟨Z88,Z3231,Z88,Z88⟩,⟨Z878,Z3927,Z878,Z878⟩,(R u128 (R u96 Z1626 96) 128),Z2299⟩,⟨⟨Z368,Z3479,Z368,Z368⟩,⟨Z1048,Z4003,Z1048,Z1048⟩,Z1768,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z533,Z3654,Z533,Z533⟩,⟨(R u121 Z1252 121),Z4106,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1909 6),Z2642⟩,⟨⟨(R u7 Z688 7),Z3816,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1412 96),(R u121 Z2098 121),Z2820⟩⟩,⟨⟨⟨Z189,Z3331,Z189,Z189⟩,⟨(R Z924 u27 27),Z3945,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u1 Z1659 1),(R Z2328 u125 125)⟩,⟨⟨(R u65 Z409 65),Z3519,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1089 70),Z4023,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1798,(R u121 Z2516 121)⟩,⟨⟨Z574,Z3701,Z574,Z574⟩,⟨Z1286,(R Z4124 u112 112),Z1286,Z1286⟩,(R u70 Z1947 70),Z2700⟩,⟨⟨(R u71 Z729 71),Z3860,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1454,Z2148,(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3384,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z974 u52 52),Z3965,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1704,Z2348⟩,⟨⟨Z450,Z3581,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4042,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1833,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z613,Z3737,Z613,Z613⟩,⟨(R Z1321 u122 122),(R Z4142 u112 112),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1991 71),Z2733⟩,⟨⟨(R u1 Z798 1),Z3882,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,(R (R Z2191 u44 44) u59 59),(R u121 Z2937 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z3896,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,Z2201⟩,⟨⟨(R u7 Z287 7),Z3401,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,Z3970,Z980,Z980⟩,Z1716,(R (R Z2379 u112 112) u126 126)⟩,⟨⟨Z459,Z3589,Z459,Z459⟩,⟨(R u71 Z1150 71),Z4049,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1846,Z2570⟩,⟨⟨Z625,Z3757,Z625,Z625⟩,⟨(R u91 Z1357 91),Z4148,(R u91 Z1357 91),(R u91 Z1357 91)⟩,(R u71 Z2002 71),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z3122 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z856,Z3916,Z856,Z856⟩,(R u96 Z1562 96),Z2258⟩,⟨⟨(R u71 Z313 71),Z3445,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z3992,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1745,Z2404⟩,⟨⟨Z507,Z3632,Z507,Z507⟩,⟨(R u120 (R u96 Z1207 96) 120),(R Z4082 u112 112),(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1883,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3787,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,(R u57 Z2070 57),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3237 u59 59),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z889,(R Z3934 u124 124),Z889,Z889⟩,(R u128 (R u96 Z1632 96) 128),Z2304⟩,⟨⟨(R u1 Z379 1),Z3491,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),(R Z4010 u124 124),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1775,Z2488⟩,⟨⟨(R Z551 u44 44),Z3665,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1261 121),(R Z4112 u127 127),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1920 6),(R u120 Z2674 120)⟩,⟨⟨(R u7 Z700 7),Z3824,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1429,(R u121 Z2107 121),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3341,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z931,Z3952,Z931,Z931⟩,(R u65 Z1676 65),Z2333⟩,⟨⟨Z425,Z3546,Z425,Z425⟩,⟨(R u70 Z1102 70),(R Z4029 u124 124),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1812,(R u121 Z2528 121)⟩,⟨⟨Z579,Z3710,Z579,Z579⟩,⟨(R Z1295 u58 58),(R Z4130 u126 126),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1958,Z2707⟩,⟨⟨Z743,Z3866,Z743,Z743⟩,Z1462,Z2161,(R u128 (R u120 Z2902 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z826 65),Z3900,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1509 96),Z2211⟩,⟨⟨(R u7 Z295 7),Z3415,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,(R Z3976 u126 126),Z992,Z992⟩,Z1722,Z2384⟩,⟨⟨Z468,Z3598,Z468,Z468⟩,⟨(R u71 Z1156 71),Z4054,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1850,Z2579⟩,⟨⟨(R u6 Z635 6),Z3762,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1365 91),Z4153,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2011,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3167,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z866,Z3920,Z866,Z866⟩,(R u91 Z1571 91),(R Z2273 u124 124)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3458,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z3996,Z1034,Z1034⟩,Z1749,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨(R u91 Z516 91),Z3641,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u57 Z1226 57),(R Z4087 u124 124),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1890,Z2623⟩,⟨⟨(R u70 Z673 70),Z3801,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1400 u27 27) u32 32),(R u57 Z2078 57),(R u120 Z2791 120)⟩⟩,⟨⟨⟨Z141,Z3320,Z141,Z141⟩,⟨Z896,(R Z3938 u127 127),Z896,Z896⟩,(R u1 Z1647 1),Z2315⟩,⟨⟨(R u1 Z386 1),Z3501,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1067 6),(R Z4014 u127 127),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1783,(R u57 Z2497 57)⟩,⟨⟨Z555,Z3689,Z555,Z555⟩,⟨Z1272,Z4116,Z1272,Z1272⟩,(R u6 Z1925 6),(R u120 Z2680 120)⟩,⟨⟨(R u7 Z706 7),Z3835,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1434,Z2124,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3372,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u91 Z939 91),Z3958,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1687,Z2339⟩,⟨⟨Z434,Z3559,Z434,Z434⟩,⟨(R u7 Z1116 7),Z4034,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1823 u44 44) u52 52),Z2537⟩,⟨⟨Z599,Z3716,Z599,Z599⟩,⟨Z1307,Z4134,Z1307,Z1307⟩,(R u7 Z1971 7),Z2722⟩,⟨⟨(R Z763 u32 32),Z3875,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1476 u125 125),(R Z2167 u122 122),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z834 65),Z3904,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1518 96),Z2217⟩,⟨⟨(R u71 Z301 71),Z3425,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z3980,Z1001,Z1001⟩,Z1730,Z2389⟩,⟨⟨Z474,Z3609,Z474,Z474⟩,⟨(R u96 Z1191 96),Z4058,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1860,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3775,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 Z1369 91),(R Z4159 u124 124),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R Z2034 u56 56),Z2760⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3181 u58 58) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,(R Z3924 u112 112),Z873,Z873⟩,(R u128 (R u96 Z1620 96) 128),Z2280⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3472,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,(R Z4000 u112 112),Z1041,Z1041⟩,Z1758,Z2439⟩,⟨⟨Z528,Z3647,Z528,Z528⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4103,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R Z1901 u69 69),Z2636⟩,⟨⟨(R u70 Z679 70),Z3810,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 (R u91 Z1406 91) 96),Z2086,Z2817⟩⟩,⟨⟨⟨Z164,Z3325,Z164,Z164⟩,⟨Z905,Z3942,Z905,Z905⟩,(R u1 Z1655 1),(R Z2325 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3512,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1074 6),Z4020,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1794,(R u57 Z2505 57)⟩,⟨⟨Z566,Z3696,Z566,Z566⟩,⟨Z1280,(R Z4121 u126 126),Z1280,Z1280⟩,(R u70 Z1941 70),Z2689⟩,⟨⟨(R u71 Z723 71),Z3854,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1451,(R (R Z2141 u44 44) u58 58),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3378,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z965,Z3962,Z965,Z965⟩,Z1698,Z2343⟩,⟨⟨Z443,Z3568,Z443,Z443⟩,⟨(R u7 Z1124 7),Z4039,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1828,Z2551⟩,⟨⟨Z609,Z3722,Z609,Z609⟩,⟨(R Z1318 u122 122),(R Z4139 u127 127),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1977 7),Z2726⟩,⟨⟨(R Z787 u112 112),Z3879,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1480 u125 125),Z2181,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3112 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3908,Z845,Z845⟩,Z1549,Z2221⟩,⟨⟨(R u71 Z309 71),Z3434,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z3984,Z1013,Z1013⟩,Z1741,Z2396⟩,⟨⟨(R Z500 u27 27),Z3620,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4078,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R Z1876 u5 5),Z2594⟩,⟨⟨(R u6 Z651 6),Z3782,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1373 91),(R (R Z4166 u124 124) u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u120 Z2049 120),Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3232 u59 59) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z3928,Z880,Z880⟩,(R u96 Z1627 96),Z2300⟩,⟨⟨(R u1 Z370 1),Z3483,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z4004,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1769,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z538,Z3656,Z538,Z538⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4107,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u6 Z1912 6),Z2643⟩,⟨⟨(R u7 Z691 7),Z3817,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1413 96),(R u121 Z2100 121),Z2821⟩⟩,⟨⟨⟨Z190,Z3333,Z190,Z190⟩,⟨Z925,Z3946,Z925,Z925⟩,Z1661,Z2329⟩,⟨⟨(R u65 Z411 65),Z3521,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1091 70),(R Z4024 u112 112),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1799,(R u121 Z2519 121)⟩,⟨⟨Z575,Z3703,Z575,Z575⟩,⟨(R Z1291 u58 58),Z4125,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1949 70),Z2701⟩,⟨⟨(R u71 Z730 71),Z3861,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1455,Z2152,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3385,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z975 u52 52),Z3966,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1705,Z2351⟩,⟨⟨Z451,Z3582,Z451,Z451⟩,⟨(R u7 Z1130 7),Z4043,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1834,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z616,Z3739,Z616,Z616⟩,⟨(R u91 Z1350 91),(R (R Z4144 u112 112) u124 124),(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u71 Z1993 71),Z2736⟩,⟨⟨(R u1 Z800 1),Z3883,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,(R (R Z2193 u44 44) u59 59),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3039 121),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z814,Z3897,Z814,Z814⟩,(R Z1502 u32 32),Z2202⟩,⟨⟨(R u7 Z292 7),Z3403,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z981,(R Z3973 u124 124),Z981,Z981⟩,Z1718,(R (R Z2381 u112 112) u126 126)⟩,⟨⟨Z460,Z3591,Z460,Z460⟩,⟨(R u71 Z1152 71),Z4051,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1847,Z2571⟩,⟨⟨(R Z627 u69 69),Z3758,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1358 91),(R Z4150 u124 124),(R u91 Z1358 91),(R u91 Z1358 91)⟩,(R u71 Z2003 71),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3123 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z858,Z3917,Z858,Z858⟩,(R u96 Z1563 96),Z2264⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3446,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1027 u5 5),Z3993,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1746,Z2419⟩,⟨⟨(R u91 Z510 91),Z3633,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1216,Z4083,Z1216,Z1216⟩,Z1884,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3789,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,(R u57 Z2072 57),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,(R Z3935 u126 126),Z892,Z892⟩,(R u96 Z1634 96),Z2306⟩,⟨⟨(R u1 Z382 1),Z3495,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,(R Z4011 u126 126),Z1057,Z1057⟩,Z1777,(R u57 Z2490 57)⟩,⟨⟨(R Z552 u44 44),Z3666,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1269,Z4113,Z1269,Z1269⟩,(R u6 Z1921 6),Z2676⟩,⟨⟨(R u7 Z701 7),Z3825,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1430,(R u121 Z2109 121),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3351,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u91 Z933 91),Z3955,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1679 65),Z2335⟩,⟨⟨Z428,Z3547,Z428,Z428⟩,⟨(R u70 Z1103 70),(R Z4030 u126 126),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1820 u44 44) u52 52),(R u121 Z2529 121)⟩,⟨⟨Z580,Z3712,Z580,Z580⟩,⟨Z1300,(R Z4131 u127 127),Z1300,Z1300⟩,(R u7 Z1965 7),Z2712⟩,⟨⟨Z746,Z3868,Z746,Z746⟩,Z1465,(R Z2164 u122 122),(R u128 (R u120 Z2903 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z828 65),Z3901,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1510 96),Z2214⟩,⟨⟨(R u7 Z296 7),Z3417,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,(R Z3977 u127 127),Z998,Z998⟩,Z1724,Z2385⟩,⟨⟨Z469,Z3602,Z469,Z469⟩,⟨Z1158,(R Z4055 u112 112),Z1158,Z1158⟩,Z1851,Z2583⟩,⟨⟨(R u6 Z638 6),Z3763,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1366 91),(R Z4155 u124 124),(R u91 Z1366 91),(R u91 Z1366 91)⟩,Z2013,Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3178,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3921,Z868,Z868⟩,(R u91 Z1572 91),(R (R Z2274 u112 112) u124 124)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3469,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z3997,Z1035,Z1035⟩,Z1751,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R u91 Z519 91),Z3642,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u57 Z1234 57),(R Z4088 u126 126),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1892,Z2624⟩,⟨⟨(R u70 Z674 70),Z3803,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 (R u91 Z1402 91) 96),(R u57 Z2080 57),(R u120 Z2792 120)⟩⟩,⟨⟨⟨Z161,Z3321,Z161,Z161⟩,⟨Z897,Z3939,Z897,Z897⟩,(R u1 Z1649 1),Z2317⟩,⟨⟨Z391,Z3505,Z391,Z391⟩,⟨(R u6 Z1069 6),Z4015,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1784,(R u57 Z2499 57)⟩,⟨⟨Z556,Z3690,Z556,Z556⟩,⟨Z1274,Z4117,Z1274,Z1274⟩,(R u70 Z1935 70),Z2683⟩,⟨⟨(R u71 Z714 71),Z3837,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1439,Z2126,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3373,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u91 Z942 91),Z3959,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1693,Z2340⟩,⟨⟨Z437,Z3563,Z437,Z437⟩,⟨(R u7 Z1118 7),Z4036,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1824 u44 44) u52 52),Z2541⟩,⟨⟨(R Z601 u5 5),Z3718,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1312,Z4135,Z1312,Z1312⟩,(R u7 Z1973 7),Z2723⟩,⟨⟨(R u96 Z768 96),Z3876,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1477 u125 125),(R Z2168 u122 122),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3106 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z835 65),Z3905,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1519 96),Z2218⟩,⟨⟨(R u71 Z302 71),Z3427,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z3981,Z1002,Z1002⟩,Z1731,Z2390⟩,⟨⟨Z478,Z3610,Z478,Z478⟩,⟨(R u120 Z1193 120),(R Z4060 u124 124),(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1869,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3776,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1370 91),(R Z4160 u126 126),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R Z2035 u56 56),Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3183 u58 58),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z3925,Z875,Z875⟩,(R u128 (R u96 Z1622 96) 128),Z2283⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3473,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z4001,Z1043,Z1043⟩,Z1760,Z2444⟩,⟨⟨Z529,Z3651,Z529,Z529⟩,⟨(R u121 Z1249 121),Z4104,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1902 u69 69),Z2639⟩,⟨⟨Z682,Z3811,Z682,Z682⟩,(R u96 (R u91 Z1407 91) 96),(R u121 Z2093 121),Z2818⟩⟩,⟨⟨⟨Z187,Z3327,Z187,Z187⟩,⟨Z911,Z3943,Z911,Z911⟩,(R u1 Z1656 1),(R Z2326 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3515,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1076 6),Z4021,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1795,(R u57 Z2506 57)⟩,⟨⟨Z568,Z3697,Z568,Z568⟩,⟨Z1281,(R Z4122 u127 127),Z1281,Z1281⟩,(R u70 Z1944 70),(R u120 Z2692 120)⟩,⟨⟨(R u71 Z726 71),Z3858,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1452,(R Z2142 u58 58),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3380,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z972,(R Z3963 u112 112),Z972,Z972⟩,Z1699,Z2345⟩,⟨⟨Z446,Z3569,Z446,Z446⟩,⟨(R u7 Z1126 7),(R Z4040 u112 112),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1830,Z2560⟩,⟨⟨Z610,Z3733,Z610,Z610⟩,⟨(R Z1319 u122 122),(R Z4140 u112 112),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1978 7),Z2729⟩,⟨⟨Z792,Z3880,Z792,Z792⟩,Z1481,Z2185,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3116 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3911,Z847,Z847⟩,Z1550,Z2222⟩,⟨⟨(R u71 Z310 71),Z3437,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1017,Z3987,Z1017,Z1017⟩,Z1742,Z2398⟩,⟨⟨(R u91 Z503 91),Z3621,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u96 Z1200 96),Z4079,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1879,Z2606⟩,⟨⟨(R u6 Z653 6),Z3783,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u91 Z1374 91),(R (R Z4167 u126 126) u127 127),(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R Z2059 u112 112),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3233 u59 59) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z3929,Z882,Z882⟩,(R u128 (R u96 Z1628 96) 128),Z2301⟩,⟨⟨(R u1 Z373 1),Z3486,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z4005,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1772,(R Z2459 u64 64)⟩,⟨⟨Z539,Z3658,Z539,Z539⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4108,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u6 Z1914 6),Z2644⟩,⟨⟨(R u7 Z694 7),Z3818,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,(R u121 Z2102 121),Z2823⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3335,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z926 91),Z3947,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1670 65),Z2330⟩,⟨⟨Z417,Z3522,Z417,Z417⟩,⟨(R u70 Z1093 70),Z4025,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1800,(R u121 Z2522 121)⟩,⟨⟨Z576,Z3706,Z576,Z576⟩,⟨(R Z1292 u58 58),Z4126,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1950 70),Z2703⟩,⟨⟨(R u71 Z732 71),Z3862,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1456,Z2154,(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3386,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z976 u52 52),Z3967,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1707,Z2354⟩,⟨⟨Z453,Z3583,Z453,Z453⟩,⟨(R u71 Z1142 71),(R Z4045 u124 124),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1837,(R Z2566 u58 58)⟩,⟨⟨Z618,Z3746,Z618,Z618⟩,⟨(R u91 Z1351 91),(R (R Z4145 u112 112) u126 126),(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u71 Z1997 71),Z2738⟩,⟨⟨(R u1 Z802 1),Z3884,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,(R (R Z2194 u44 44) u59 59),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 (R u91 Z3040 91) 121),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z821 65),Z3898,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1505 u32 32),Z2203⟩,⟨⟨(R u7 Z293 7),Z3412,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z986,(R Z3974 u124 124),Z986,Z986⟩,Z1720,Z2382⟩,⟨⟨Z463,Z3593,Z463,Z463⟩,⟨(R u71 Z1153 71),Z4052,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1848,Z2573⟩,⟨⟨(R Z628 u69 69),Z3759,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1359 91),(R Z4151 u126 126),(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u71 Z2004 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z35,(R u57 Z3124 57),Z35,Z35⟩,⟨Z860,Z3918,Z860,Z860⟩,(R u96 (R u91 Z1565 91) 96),(R (R Z2270 u112 112) u124 124)⟩,⟨⟨Z315,Z3454,Z315,Z315⟩,⟨(R Z1028 u5 5),Z3994,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1747,Z2421⟩,⟨⟨(R u91 Z512 91),Z3635,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1223 57),Z4084,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1886,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3791,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R u57 Z2074 57),Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,(R Z3936 u126 126),Z894,Z894⟩,Z1640,Z2309⟩,⟨⟨(R u1 Z383 1),Z3498,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1063 6),(R Z4012 u126 126),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1778,(R u57 Z2493 57)⟩,⟨⟨(R Z553 u44 44),Z3668,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1270,Z4114,Z1270,Z1270⟩,(R u6 Z1923 6),Z2677⟩,⟨⟨(R u7 Z703 7),Z3830,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1431,Z2117,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3352,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z935 91),Z3956,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1681 65),Z2336⟩,⟨⟨Z431,Z3550,Z431,Z431⟩,⟨Z1105,(R Z4031 u127 127),Z1105,Z1105⟩,(R Z1821 u44 44),(R u121 Z2531 121)⟩,⟨⟨Z584,Z3713,Z584,Z584⟩,⟨Z1303,(R Z4132 u112 112),Z1303,Z1303⟩,(R u7 Z1967 7),Z2713⟩,⟨⟨Z752,Z3873,Z752,Z752⟩,Z1468,Z2165,(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3902,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,Z2215⟩,⟨⟨(R u7 Z297 7),Z3422,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,(R Z3978 u127 127),Z999,Z999⟩,Z1725,Z2387⟩,⟨⟨Z472,Z3603,Z472,Z472⟩,⟨Z1163,Z4056,Z1163,Z1163⟩,Z1852,Z2586⟩,⟨⟨(R u6 Z641 6),Z3769,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1367 91),(R Z4156 u126 126),(R u91 Z1367 91),(R u91 Z1367 91)⟩,Z2016,Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3179 u58 58) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z870,Z3922,Z870,Z870⟩,(R u96 Z1616 96),(R (R Z2275 u112 112) u124 124)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3470,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z3998,Z1037,Z1037⟩,Z1752,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z522,Z3644,Z522,Z522⟩,⟨(R u57 Z1235 57),(R Z4089 u127 127),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1895,Z2627⟩,⟨⟨(R u70 Z676 70),Z3805,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1403 91),(R u57 Z2081 57),(R Z2804 u126 126)⟩⟩,⟨⟨⟨Z162,Z3322,Z162,Z162⟩,⟨Z898,Z3940,Z898,Z898⟩,(R u1 Z1650 1),Z2320⟩,⟨⟨(R u65 Z396 65),Z3509,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z4016,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1786,(R u57 Z2502 57)⟩,⟨⟨Z557,Z3691,Z557,Z557⟩,⟨Z1275,Z4118,Z1275,Z1275⟩,(R u70 Z1938 70),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z717 71),Z3839,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1440,(R (R Z2138 u44 44) u58 58),Z2844⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3375,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z947,Z3960,Z947,Z947⟩,Z1695,Z2341⟩,⟨⟨Z440,Z3564,Z440,Z440⟩,⟨(R u7 Z1120 7),Z4037,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1825 u44 44) u52 52),Z2547⟩,⟨⟨(R Z602 u5 5),Z3719,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1316,(R Z4137 u124 124),Z1316,Z1316⟩,(R u7 Z1974 7),Z2724⟩,⟨⟨(R u96 Z771 96),Z3877,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1478 u125 125),(R Z2169 u122 122),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3110 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z837 65),Z3906,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1532 u126 126),Z2219⟩,⟨⟨(R u71 Z303 71),Z3428,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z3982,Z1003,Z1003⟩,Z1733,Z2392⟩,⟨⟨Z481,Z3611,Z481,Z481⟩,⟨(R u96 Z1194 96),(R Z4061 u126 126),(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1874 u5 5),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3778,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1371 91),(R Z4161 u127 127),(R u91 Z1371 91),(R u91 Z1371 91)⟩,Z2038,Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z3926,Z876,Z876⟩,(R u128 (R u96 Z1623 96) 128),Z2297⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3477,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z4002,Z1045,Z1045⟩,Z1763,Z2450⟩,⟨⟨Z532,Z3652,Z532,Z532⟩,⟨(R u121 Z1251 121),(R Z4105 u112 112),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1905,Z2641⟩,⟨⟨Z686,Z3813,Z686,Z686⟩,(R u91 Z1409 91),(R u121 Z2096 121),Z2819⟩⟩,⟨⟨⟨Z188,Z3328,Z188,Z188⟩,⟨(R Z919 u27 27),Z3944,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1658 1),(R Z2327 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3517,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z4022,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1797,Z2511⟩,⟨⟨Z569,Z3699,Z569,Z569⟩,⟨Z1283,Z4123,Z1283,Z1283⟩,(R u70 Z1946 70),(R Z2697 u124 124)⟩,⟨⟨(R u71 Z727 71),Z3859,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1453,(R (R Z2143 u44 44) u58 58),(R u128 (R u120 Z2887 120) 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3382,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u52 52),(R Z3964 u112 112),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1701,Z2346⟩,⟨⟨Z448,Z3570,Z448,Z448⟩,⟨(R u7 Z1127 7),Z4041,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1832,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z612,Z3735,Z612,Z612⟩,⟨(R Z1320 u122 122),(R Z4141 u112 112),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1988 71),Z2732⟩,⟨⟨(R u1 Z795 1),Z3881,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,Z2188,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3117 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z849,Z3912,Z849,Z849⟩,(R (R Z1555 u27 27) u32 32),Z2251⟩,⟨⟨(R u71 Z311 71),Z3441,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z3988,Z1019,Z1019⟩,Z1743,Z2399⟩,⟨⟨Z504,Z3623,Z504,Z504⟩,⟨(R u120 Z1202 120),Z4080,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1880,Z2613⟩,⟨⟨Z656,Z3784,Z656,Z656⟩,Z1375,Z2064,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3234 u59 59) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z3930,Z884,Z884⟩,(R u128 (R u96 Z1629 96) 128),Z2302⟩,⟨⟨(R u1 Z376 1),Z3488,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1054 u69 69),Z4006,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1773,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z544,Z3661,Z544,Z544⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4110 u124 124),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u6 Z1915 6),Z2645⟩,⟨⟨(R u7 Z695 7),Z3820,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1418 96),(R u121 Z2104 121),Z2824⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3337,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z928,Z3948,Z928,Z928⟩,(R u65 Z1673 65),Z2331⟩,⟨⟨Z421,Z3524,Z421,Z421⟩,⟨(R u70 Z1095 70),Z4026,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1803,(R u121 Z2523 121)⟩,⟨⟨Z577,Z3707,Z577,Z577⟩,⟨(R Z1293 u58 58),Z4127,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1951 70),Z2704⟩,⟨⟨Z735,Z3863,Z735,Z735⟩,Z1457,Z2156,(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3388,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z977 u52 52),Z3968,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1710,Z2360⟩,⟨⟨Z454,Z3585,Z454,Z454⟩,⟨(R u71 Z1144 71),(R Z4046 u126 126),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1839,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z619,Z3749,Z619,Z619⟩,⟨(R u91 Z1355 91),(R (R Z4146 u112 112) u127 127),(R u91 Z1355 91),(R u91 Z1355 91)⟩,(R u71 Z1999 71),Z2742⟩,⟨⟨(R u1 Z804 1),Z3885,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,(R (R Z2195 u44 44) u59 59),(R u121 Z2943 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457789 ok2457789)
