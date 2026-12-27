import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2476684 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1007733) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 16107044881) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405471) (lf 68725987057741)) (node (node (lf 927837191354318982) (lf 8255266875) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 1015862) (lf 11611234469) (lf 11611234469)) (lf 55531042021443) (lf 8634112179769926238370)) (node (node (lf 3246879176145877778452) (lf 3195173) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 1482805) (lf 139653278580836) (lf 1482805) (lf 1482805)) (lf 7315497029) (lf 128108608659625)) (node (node (lf 6375858207) (lf 17046683653) (lf 6375858207) (lf 6375858207)) (lf 1116998273120665752) (lf 52232641372183) (lf 69826572574799))) (node (node (node (lf 565253) (lf 1859763) (lf 565253) (lf 565253)) (node (lf 1035920284480454790) (lf 10201333784) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 35738222010401) (lf 69825498701855)) (node (node (lf 10403094675) (lf 141304358887615) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 119859653066816) (lf 7449600047) (lf 7449600047)) (lf 14430101703) (lf 130307497435301)) (node (node (lf 6789122479188201341064) (lf 3342667) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163571364) (lf 6375989323) (lf 16712016041)) (node (node (lf 53328528777241) (lf 688135) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844221098) (lf 999917878962176150) (lf 132507192090799))) (node (node (node (lf 11342651529) (lf 8121147447) (lf 11342651529) (lf 11342651529)) (node (lf 101716705222823) (lf 125355600674856) (lf 101716705222823) (lf 101716705222823)) (lf 106115557171361) (lf 1144036915530088654)) (node (node (lf 83417800140907063963435012) (lf 3162371) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446957) (lf 16643981396) (lf 62126769446957) (lf 62126769446957)) (lf 14564335813) (lf 4058752127208773959718)) (node (node (lf 120409073885339) (lf 1106053) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813337) (lf 62128917192781) (lf 1071985919098699946)) (node (node (lf 11476967587) (lf 16643981319) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 14564384921) (lf 9372026984762365821102))) (node (node (node (lf 1679533) (lf 141303956054201) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 128654940913716) (lf 102816082665643) (lf 102816082665643)) (lf 4765294659) (lf 7181475939)) (node (node (lf 47832446984211) (lf 3326221) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855301943827363070096) (lf 131956025983066) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129206509478091) (lf 1071983720075411622)) (node (node (lf 12684861595) (lf 14630469637) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 14430134467) (lf 132507057873069)) (node (node (lf 55528894308389) (lf 12885426193) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244535) (lf 122610245066907) (lf 141303419363561)))) (node (node (node (node (lf 1335429) (lf 1007735) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 1015825) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866543) (lf 14832845004)) (node (node (lf 401425) (lf 563017031416119356) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 117660227125306) (lf 12685025453) (lf 12685025453)) (lf 15369543875) (lf 4280131071041755430980)) (node (node (lf 88520954929301) (lf 3178801) (lf 88520954929301) (lf 88520954929301)) (node (lf 4279914871868140961812) (lf 15436054630) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 15906480331) (lf 16712016103)) (node (node (lf 14966595743) (lf 10200743943) (lf 14966595743) (lf 14966595743)) (lf 4501284810151336230938) (lf 4353854988144777674774) (lf 61030076833839))) (node (node (node (lf 1613957) (lf 8121131109) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 131951596797976) (lf 26940786663461) (lf 26940786663461)) (lf 292768064666468384) (lf 69825364451407)) (node (node (lf 12013723795) (lf 140754603065534) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 128655746220096) (lf 16040468655) (lf 16040468655)) (lf 127007486173379) (lf 1062975421309026468)) (node (node (lf 7969822190145161576584) (lf 3342673) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 14027448519) (lf 131407546245323)) (node (node (lf 87046200935750735069642768) (lf 14630469639) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855786745484361882) (lf 1777753) (lf 140203907735759))) (node (node (node (lf 630801) (lf 7986798679) (lf 630801) (lf 630801)) (node (lf 101716705222821) (lf 136350717116456) (lf 101716705222821) (lf 101716705222821)) (lf 141300197728417) (lf 1144036915261587614)) (node (node (lf 99516339658901) (lf 3227907) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783085) (lf 14362083414) (lf 106114751783085) (lf 106114751783085)) (lf 14564237449) (lf 128108608643271)) (node (node (lf 120409073868947) (lf 11275378728) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023607) (lf 132505178595533) (lf 68726792478821)) (node (node (lf 12013854883) (lf 17046683655) (lf 12013854883) (lf 12013854883)) (lf 106115557187757) (lf 1794139) (lf 62129856946281))) (node (node (node (lf 647185) (lf 140754200232120) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 139650057355316) (lf 129205167038635) (lf 129205167038635)) (lf 13356277955) (lf 6913024035)) (node (node (lf 118207768879251) (lf 3260687) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187619) (lf 15301640288) (lf 3557187619) (lf 3557187619)) (lf 120410416439491) (lf 57731273498665)) (node (node (lf 14832378013) (lf 15301640197) (lf 14832378013) (lf 14832378013)) (lf 136902151184565) (lf 981902380672499858) (lf 132507057823917)) (node (node (lf 95119098552483) (lf 14362001425) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956087) (lf 999920078253867162) (lf 141303419347177)))) (node (node (node (node (lf 1597575) (lf 1007715) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 92369177608216) (lf 56628540137507) (lf 56628540137507)) (lf 1144019871287689374) (lf 53332690034775)) (node (node (lf 1450129) (lf 563013732344234044) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 126456320278586) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 4280131071041755185188)) (node (node (lf 88520954929289) (lf 3277119) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973740197) (lf 15704490090) (lf 101716973740197) (lf 101716973740197)) (lf 14832738501) (lf 16175145189)) (node (node (lf 12819095703) (lf 12080021511) (lf 12819095703) (lf 12819095703)) (lf 103916399648939) (lf 119311441748119) (lf 69826438291503))) (node (node (node (lf 581639) (lf 8389566549) (lf 581639) (lf 581639)) (node (lf 3837138962656239321096) (lf 98967321215016) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 106115691421857) (lf 105784551419033653416149022)) (node (node (lf 7748434236364146507923) (lf 141304358969585) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 139650862661696) (lf 12819226791) (lf 12819226791)) (lf 14027382981) (lf 61029942616103)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 4353710855362368127014) (lf 14966972619) (lf 130307900137643)) (node (node (lf 725166411895472272) (lf 15301640199) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504365) (lf 66526963769431) (lf 131407411994799))) (node (node (node (lf 1286289) (lf 545000433883349080) (lf 1286289) (lf 1286289)) (node (lf 128105521225897) (lf 102266661453876) (lf 128105521225897) (lf 128105521225897)) (lf 141300197630113) (lf 436900847076180048)) (node (node (lf 810733704834072708) (lf 3211529) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132504104607919) (lf 131955757547606) (lf 132504104607919) (lf 132504104607919)) (lf 1044949476048404616) (lf 131407143526567)) (node (node (lf 981886983818403986) (lf 12482723845) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953542185) (lf 1728595) (lf 62129722662989)) (node (node (lf 8338730055520019054755) (lf 11274616849) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557138605) (lf 4501419935184131276826) (lf 4169459615997977296944))) (node (node (node (lf 1433745) (lf 8523849851) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 14362001462) (lf 129205167022243) (lf 129205167022243)) (lf 13624729795) (lf 15772459235)) (node (node (lf 963853893275631750) (lf 3277077) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3691405331) (lf 16643981408) (lf 3691405331) (lf 3691405331)) (lf 981897982156300482) (lf 66528037642341)) (node (node (lf 8117414157133615939732) (lf 15704342533) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 4280059004650550607940) (lf 1067481769849749676)) (node (node (lf 125905692565667) (lf 786449) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148511) (lf 1810525) (lf 141303419314353)))) (node (node (node (node (lf 873787397950718084) (lf 811059) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 105563317338136) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 53332690001999)) (node (node (lf 1812111379) (lf 572024230804963390) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 12483264570) (lf 7449485359) (lf 7449485359)) (lf 12027736546106338197510) (lf 130307497681093)) (node (node (lf 88520954912905) (lf 3342661) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916265447573) (lf 139654083887216) (lf 103916265447573) (lf 103916265447573)) (lf 1695823) (lf 15638241449)) (node (node (lf 1318945) (lf 12482723847) (lf 1318945) (lf 1318945)) (lf 105015911276699) (lf 122609976631447) (lf 110621361574202983892762670))) (node (node (node (lf 1630343) (lf 7852433461) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 11274977320) (lf 97318121824421) (lf 97318121824421)) (lf 106115691323553) (lf 140202699612367)) (node (node (lf 29139004497941) (lf 141304291852528) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 15301640276) (lf 1450033) (lf 1450033)) (lf 14564335815) (lf 56631493189671)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (lf 4353710854812276670486) (lf 16040845519) (lf 1071986469458690250)) (node (node (lf 1335331) (lf 15704342535) (lf 1335331) (lf 1335331)) (lf 35738221977645) (lf 53332287332377) (lf 140203773452463))) (node (node (node (lf 1417349) (lf 545000433077911608) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 119858847760436) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 436900846807679008)) (node (node (lf 47830433718291) (lf 3195149) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607913) (lf 14630518874) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 1071984270166999206)) (node (node (lf 2214830101) (lf 688133) (lf 2214830101) (lf 2214830101)) (lf 66524279119913) (lf 5704933395) (lf 68726792429645)) (node (node (lf 55528357404707) (lf 442385) (lf 55528357404707) (lf 55528357404707)) (lf 864795044787617948) (lf 121510733439179) (lf 132507192107241))) (node (node (node (lf 1695879) (lf 8523833451) (lf 1695879) (lf 1695879)) (node (lf 1053944578930204834) (lf 15435874358) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235375299) (lf 15504007363)) (node (node (lf 18143619768341) (lf 3178785) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170899) (lf 128658162139236) (lf 12148170899) (lf 12148170899)) (lf 1679437) (lf 13282196226605860028456)) (node (node (lf 6375612447) (lf 16643981317) (lf 6375612447) (lf 6375612447)) (lf 864792845361676440) (lf 4280059003001081724948) (lf 69826572574827)) (node (node (lf 125906229469349) (lf 15435874321) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672815) (lf 68725718605909) (lf 9445818464107209818288))))) (node (node (node (node (node (lf 548899) (lf 958563) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 16107315312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117051) (lf 68725987057693)) (node (node (lf 1187857) (lf 8255135803) (lf 1187857) (lf 1187857)) (node (lf 12684992683) (lf 17046683702) (lf 12684992683) (lf 12684992683)) (lf 55531042086981) (lf 1876069)) (node (node (lf 3246879172297385738248) (lf 3227941) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 33538930286613) (lf 128658296356966) (lf 33538930286613) (lf 33538930286613)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 10805829787) (lf 17046741118) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 4353854988144777773126) (lf 69826572574767))) (node (node (node (lf 1122437) (lf 1728691) (lf 1122437) (lf 1122437)) (node (lf 1035923583082487942) (lf 125354526933016) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 2398355985748246003744) (lf 52232909938767)) (node (node (lf 12013707411) (lf 141304358756543) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 12885688384) (lf 11879702699) (lf 11879702699)) (lf 15503843527) (lf 1062977070778040516)) (node (node (lf 7969714099905612644488) (lf 3178833) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163571348) (lf 6375989319) (lf 9150666052579048063144)) (node (node (lf 53330676293661) (lf 1106004) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844221082) (lf 972895731106496662) (lf 140203907735783))) (node (node (node (lf 6198790635083801870468) (lf 8523800679) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 126455112319016) (lf 97318121824393) (lf 97318121824393)) (lf 141300197728441) (lf 1004422578034032798)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446953) (lf 1015892) (lf 62126769446953) (lf 62126769446953)) (lf 15638077637) (lf 4353900032388126785574)) (node (node (lf 102815008776339) (lf 1187845) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136309) (lf 12396644407632502292496) (lf 1941613)) (node (node (lf 12013838499) (lf 16644104312) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 136903762043033) (lf 9372026984762097385646))) (node (node (node (lf 918828892453732484) (lf 136904835801273) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361732267) (lf 131953475846196) (lf 129204361732267) (lf 129204361732267)) (lf 5033730115) (lf 6778806307)) (node (node (lf 47832447049751) (lf 3162383) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466419) (lf 136354072559706) (lf 1466419) (lf 1466419)) (lf 120410282221763) (lf 1908841)) (node (node (lf 14832345243) (lf 14630821978) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 14430134419) (lf 130307900350669)) (node (node (lf 55528894341157) (lf 12886089792) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956091) (lf 122610245001371) (lf 132507192074417)))) (node (node (node (node (lf 1597573) (lf 974947) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 1187964) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 14832844956)) (node (node (lf 663569) (lf 563017031415988284) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 119859250413626) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 4280131071041755430948)) (node (node (lf 84122774184073) (lf 3211569) (lf 84122774184073) (lf 84122774184073)) (node (lf 4279896855820162596884) (lf 139653412798566) (lf 4279896855820162596884) (lf 4279896855820162596884)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 10671579287) (lf 10201653272) (lf 10671579287) (lf 10671579287)) (lf 105016045559987) (lf 4353854987594686316566) (lf 69826438324303))) (node (node (node (lf 73735) (lf 8121131093) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 136349643374616) (lf 57727649128487) (lf 57727649128487)) (lf 292768064398032928) (lf 69825364451359)) (node (node (lf 14161207443) (lf 140754602934462) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 131954281152576) (lf 11745452199) (lf 11745452199)) (lf 127008023044291) (lf 1062977070777794724)) (node (node (lf 7969822190145161560200) (lf 3318163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638441930791) (lf 14966989007) (lf 131407546245291)) (node (node (lf 106113677910173) (lf 14630838362) (lf 106113677910173) (lf 106113677910173)) (lf 1548349) (lf 53332287348821) (lf 140203907735727))) (node (node (node (lf 368669) (lf 7986798647) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 11275305000) (lf 128104984289445) (lf 128104984289445)) (lf 106115288670369) (lf 53332690051105)) (node (node (lf 6641530511650192507012) (lf 3326211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849709) (lf 125358687682646) (lf 132503030849709) (lf 132503030849709)) (lf 15637979273) (lf 131407277777095)) (node (node (lf 837756402579759250) (lf 12080021509) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772715033) (lf 16174948559) (lf 68726792478797)) (node (node (lf 15235080355) (lf 17046757502) (lf 15235080355) (lf 15235080355)) (lf 106115557187741) (lf 4501428942933745877066) (lf 62129856946257))) (node (node (node (lf 647199) (lf 136904768684216) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 12482723894) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 7181459523)) (node (node (lf 118208171548823) (lf 3293455) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187603) (lf 15435874400) (lf 3557187603) (lf 3557187603)) (lf 129206509461699) (lf 66528037642343)) (node (node (lf 12684861589) (lf 15301910628) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 48933972369429) (lf 1080994218402152652)) (node (node (lf 99517145063587) (lf 14362484822) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956079) (lf 999920078253801626) (lf 141303419347153)))) (node (node (node (node (lf 1335443) (lf 1007699) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 98966247473176) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751483038) (lf 53332690034767)) (node (node (lf 1712273) (lf 2089087) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 128655343566906) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687883331) (lf 130307766132963)) (node (node (lf 119307817394327) (lf 3350935) (lf 119307817394327) (lf 119307817394327)) (node (lf 103915996995749) (lf 139653681234026) (lf 103915996995749) (lf 103915996995749)) (lf 15906480325) (lf 132506789388457)) (node (node (lf 14966579351) (lf 12080701492) (lf 14966579351) (lf 14966579351)) (lf 103916399648923) (lf 122610110881991) (lf 110620845065368920025317422))) (node (node (node (lf 1122439) (lf 8389566517) (lf 1122439) (lf 1122439)) (node (lf 3837174991453258285064) (lf 11274731560) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197744829) (lf 122610245099727)) (node (node (lf 1220629) (lf 141304358969537) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 14362001492) (lf 16040452263) (lf 16040452263)) (lf 14564253893) (lf 57731273252903)) (node (node (lf 10404224882845128286226) (lf 3309935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4353710855362368126998) (lf 16040714443) (lf 131407411962059)) (node (node (lf 864779649745649808) (lf 15301927012) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723570860085) (lf 53332287348761) (lf 140203773485263))) (node (node (node (lf 1417361) (lf 545000433883349048) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 105565196386356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 3579091739248066953248)) (node (node (lf 810733705035423876) (lf 3227913) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 106114751766697) (lf 136353804124246) (lf 106114751766697) (lf 106114751766697)) (lf 1044953874094915720) (lf 127008828350631)) (node (node (lf 981886983952621714) (lf 12483338298) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953542169) (lf 5839167571) (lf 62129722662957)) (node (node (lf 1351717) (lf 11275477032) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 122610379350227) (lf 508967238280806448))) (node (node (node (lf 1695889) (lf 8389615723) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 14630469686) (lf 837765199746654370) (lf 837765199746654370)) (lf 14161600707) (lf 15369789635)) (node (node (lf 963857191877664902) (lf 3277079) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 92484965266054652776169490) (lf 1015904) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1053955576194228418) (lf 62129454227497)) (node (node (lf 1302559) (lf 15704563818) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 3394597273064513765396) (lf 1080994217999302828)) (node (node (lf 125906229436579) (lf 1187936) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705591) (lf 53332555817045) (lf 9445818464107210014928)))) (node (node (node (node (lf 73733) (lf 679987) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 10201235480) (lf 127005338443943) (lf 127005338443943)) (lf 35738356260921) (lf 69825498701911)) (node (node (lf 3422724115) (lf 572022031244836926) (lf 3422724115) (lf 3422724115)) (node (lf 7449468971) (lf 139650460008506) (lf 7449468971) (lf 7449468971)) (lf 13893165251) (lf 130307766132933)) (node (node (lf 119307817394325) (lf 3211591) (lf 119307817394325) (lf 119307817394325)) (node (lf 101716973625493) (lf 16644014200) (lf 101716973625493) (lf 101716973625493)) (lf 5436465223) (lf 16712081641)) (node (node (lf 53328528793625) (lf 12483354682) (lf 53328528793625) (lf 53328528793625)) (lf 105015911211163) (lf 118211661586583) (lf 132507192090855))) (node (node (node (lf 1122313) (lf 8523817079) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 117659019165736) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744817) (lf 140202699612319)) (node (node (lf 46731190542357) (lf 141304291852480) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622121) (lf 15435874388) (lf 35737416622121) (lf 35737416622121)) (lf 14027382921) (lf 61029808136231)) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 8781650092566125297862) (lf 1071986469458690218)) (node (node (lf 2617548835) (lf 15704580202) (lf 2617548835) (lf 2617548835)) (lf 68723839311925) (lf 66526426865689) (lf 9372026984762366017742))) (node (node (node (lf 1679493) (lf 544999333566283832) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 12080382004) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 436899747296051232)) (node (node (lf 30238650343447) (lf 3244301) (lf 30238650343447) (lf 30238650343447)) (node (lf 7084346957107568115856) (lf 125358956118106) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12175328513094859710530) (lf 8781695141208057757862)) (node (node (lf 4093878293) (lf 1089620) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 6107619411) (lf 68726792429613)) (node (node (lf 55528894275619) (lf 1187894) (lf 55528894275619) (lf 55528894275619)) (lf 851282596235411612) (lf 121510733439131) (lf 141303419363565))) (node (node (node (lf 1433759) (lf 8523833435) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 15704342582) (lf 3288703013) (lf 3288703013)) (lf 8338874188302428700867) (lf 15504007331)) (node (node (lf 31338296188951) (lf 3277089) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550824099) (lf 131956697071716) (lf 12550824099) (lf 12550824099)) (lf 5436448837) (lf 132506789404901)) (node (node (lf 6375596059) (lf 16644087928) (lf 6375596059) (lf 6375596059)) (lf 1116998273120764072) (lf 4280059004650550493204) (lf 69826572574823)) (node (node (lf 125906229502117) (lf 15436226662) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672799) (lf 53332555767885) (lf 9445818464106941382832))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 958547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 16643981329) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117039) (lf 68725718556749)) (node (node (lf 139273) (lf 114248139091603012690067514) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 105565599039546) (lf 15906218155) (lf 15906218155)) (lf 11953940561512599404548) (lf 59930430971973)) (node (node (lf 3246879176145877778440) (lf 3309861) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 2213861519564692815892) (lf 131956831289446) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 13758980293) (lf 16175145191)) (node (node (lf 10805829783) (lf 1187847) (lf 10805829783) (lf 10805829783)) (lf 34638710399003) (lf 4353854988144777773078) (lf 69826438324327))) (node (node (node (lf 1220741) (lf 15168323762) (lf 1220741) (lf 1220741)) (node (lf 1035923583015338118) (lf 126454038577176) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 292768064666533936) (lf 69825364451415)) (node (node (lf 14161191059) (lf 140203773386943) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (lf 15503909063) (lf 1062977070778040484)) (node (node (lf 7969822190145161576596) (lf 3211601) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828761849185206420) (lf 7449862223) (lf 1925227)) (node (node (lf 53330676293657) (lf 14362001415) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844155546) (lf 999917878962077846) (lf 132507192058063))) (node (node (node (lf 237585) (lf 8523800663) (lf 237585) (lf 237585)) (node (lf 101716168335497) (lf 128654135607336) (lf 101716168335497) (lf 101716168335497)) (lf 106115557105825) (lf 1144036915530088606)) (node (node (lf 99516071190675) (lf 3195139) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494582086001678942224) (lf 17046683732) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027366537) (lf 4353927054535982366758)) (node (node (lf 120407194820755) (lf 1187973) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558569) (lf 12396716465226540220432) (lf 62129722712165)) (node (node (lf 15235063971) (lf 1015815) (lf 15235063971) (lf 15235063971)) (lf 95507501207548606221221916) (lf 16711884953) (lf 9372022478413690945710))) (node (node (node (lf 253969) (lf 140754200363224) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 136351522422836) (lf 102815948431523) (lf 102815948431523)) (lf 6644342851) (lf 7181492323)) (node (node (lf 84022336846697872777953286) (lf 3211535) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 14630748250) (lf 3691421747) (lf 3691421747)) (lf 129206375243971) (lf 62129454243941)) (node (node (lf 10805813397) (lf 786437) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 14698569923) (lf 130307900350637)) (node (node (lf 88255274378863047984037892) (lf 688145) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356211759) (lf 120410684874907) (lf 141303419363537)))) (node (node (node (node (lf 1204359) (lf 974931) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 17046683665) (lf 56628540153895) (lf 56628540153895)) (lf 864796144299262110) (lf 14832730268)) (node (node (lf 1187977) (lf 563017030879117372) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 12483035194) (lf 12684992677) (lf 12684992677)) (lf 15369609413) (lf 3984965149814424109092)) (node (node (lf 101715094462613) (lf 3162419) (lf 101715094462613) (lf 101715094462613)) (node (lf 4279914870218672078868) (lf 131957099724906) (lf 4279914870218672078868) (lf 4279914870218672078868)) (lf 14832771277) (lf 15638257833)) (node (node (lf 12819095707) (lf 11274616839) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 122610110882003) (lf 69826438324271))) (node (node (node (lf 188423) (lf 8121131061) (lf 188423) (lf 188423)) (node (lf 2066251531580122365960) (lf 10201563160) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292766964886405152) (lf 69825364418639)) (node (node (lf 12013756563) (lf 1153061708313116862) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 136352327729216) (lf 12819226795) (lf 12819226795)) (lf 127008023109831) (lf 1892455)) (node (node (lf 1269787) (lf 3342687) (lf 1269787) (lf 1269787)) (lf 34638441930775) (lf 16040730831) (lf 130307900334283)) (node (node (lf 106113677910169) (lf 786439) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026805) (lf 66526426882133) (lf 140203773485287))) (node (node (node (lf 630813) (lf 7986667575) (lf 630813) (lf 630813)) (node (lf 101716168319113) (lf 139649252048936) (lf 101716168319113) (lf 101716168319113)) (lf 141300197695665) (lf 53332690018385)) (node (node (lf 702645114753925252) (lf 3350935) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106114751783081) (lf 126458199326806) (lf 106114751783081) (lf 106114751783081)) (lf 1044953874766020804) (lf 131407277777063)) (node (node (lf 981871590655615122) (lf 12080685108) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136297) (lf 16174948557) (lf 68726792478765)) (node (node (lf 12013887651) (lf 10200743953) (lf 12013887651) (lf 12013887651)) (lf 103916399665325) (lf 4501428942933745877018) (lf 508967238281003088))) (node (node (node (lf 9961593105864873607174) (lf 1153058409375531192) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 12885426230) (lf 129204361715875) (lf 129204361715875)) (lf 14161584323) (lf 7181459491)) (node (node (lf 118208171532435) (lf 3326223) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959873587) (lf 15704342624) (lf 3959873587) (lf 3959873587)) (lf 129207314800843) (lf 62129454243881)) (node (node (lf 14832345237) (lf 15435874309) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 46734814781461) (lf 1080994218402152620)) (node (node (lf 125905424130211) (lf 14630469649) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956063) (lf 990912328639266970) (lf 141303419347121)))) (node (node (node (node (lf 1597587) (lf 1007667) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 10200989720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019871287591070) (lf 69825498701915)) (node (node (lf 1204243) (lf 572024230805094494) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (lf 56630687948871) (lf 128108474425541)) (node (node (lf 101715094462601) (lf 3178821) (lf 101715094462601) (lf 101715094462601)) (node (lf 99517816152213) (lf 136355548954736) (lf 99517816152213) (lf 99517816152213)) (lf 15906611405) (lf 16712016101)) (node (node (lf 14966841503) (lf 442375) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 122610110881943) (lf 110621361578709332567638062))) (node (node (node (lf 1237127) (lf 7852564565) (lf 1237127) (lf 1237127)) (node (lf 3837174995301750325256) (lf 102265856147496) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691389105) (lf 140202699612375)) (node (node (lf 46730922074131) (lf 141304358904001) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 14630469716) (lf 16040583343) (lf 16040583343)) (lf 15637995717) (lf 61029808365639)) (node (node (lf 10404369013426501156891) (lf 3342703) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4353683833214512447510) (lf 14966972615) (lf 131407411765419)) (node (node (lf 864779649745617040) (lf 15435874311) (lf 864779649745617040) (lf 864779649745617040)) (lf 68723570860077) (lf 66526426882073) (lf 140203773485231))) (node (node (node (lf 1679505) (lf 545000433883217976) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 12080283700) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545776) (lf 436900847076180000)) (node (node (lf 1237015) (lf 3326217) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 14362312790) (lf 132503030833321) (lf 132503030833321)) (lf 1044953874766020744) (lf 131407143297191)) (node (node (lf 1286173) (lf 12885426181) (lf 1286173) (lf 1286173)) (lf 66524816023605) (lf 6107603027) (lf 68727060930637)) (node (node (lf 29139809902627) (lf 12080021521) (lf 29139809902627) (lf 29139809902627)) (lf 864795044787683500) (lf 122610379350219) (lf 508967238012370992))) (node (node (node (lf 1302663) (lf 8389615707) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 786486) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235342531) (lf 15369789603)) (node (node (lf 963857191810515078) (lf 3162395) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550840499) (lf 17046683744) (lf 12550840499) (lf 12550840499)) (lf 1053962173398221003) (lf 66527500738601)) (node (node (lf 2214846487) (lf 16107044869) (lf 2214846487) (lf 2214846487)) (lf 136902151184537) (lf 4280059004650550607892) (lf 1957999)) (node (node (lf 99517413531813) (lf 15301640209) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 68725987057755) (lf 9445818464107210014896)))) (node (node (node (node (lf 172037) (lf 4501537042519412064306) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 117657945423896) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260897) (lf 53332690001951)) (node (node (lf 3025491222364862709779) (lf 4686022498755334094910) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4228243495) (lf 12885590080) (lf 4228243495) (lf 4228243495)) (lf 14430036163) (lf 130307766132901)) (node (node (lf 119307280490633) (lf 3342663) (lf 119307280490633) (lf 119307280490633)) (node (lf 103915996881045) (lf 139654620758136) (lf 103915996881045) (lf 103915996881045)) (lf 6376005711) (lf 136905372803241)) (node (node (lf 53330676293663) (lf 12885426183) (lf 53330676293663) (lf 53330676293663)) (lf 102816351084699) (lf 122609976533143) (lf 140203907735787))) (node (node (node (lf 9739988966106397196292) (lf 8121147495) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92919941079177) (lf 119858042454056) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744801) (lf 140202699579599)) (node (node (lf 46732801155093) (lf 141304291786944) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 15704342612) (lf 62126769446959) (lf 62126769446959)) (lf 15638143175) (lf 4353927054535982596166)) (node (node (lf 102814874558611) (lf 3342715) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558581) (lf 1712209) (lf 1071986469458493610)) (node (node (lf 3422871587) (lf 16107044871) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 66526963769369) (lf 9372026984762366017710))) (node (node (node (lf 1417373) (lf 141303956185305) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 125356405981236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 1859683)) (node (node (lf 47832447000599) (lf 3260685) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855234388183685070992) (lf 126458467762266) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 113813212455107) (lf 1044962122311188646)) (node (node (lf 10805813403) (lf 14362001413) (lf 10805813403) (lf 10805813403)) (lf 35737953443865) (lf 5839151171) (lf 132507057873125)) (node (node (lf 29140078370853) (lf 12482723857) (lf 29140078370853) (lf 29140078370853)) (lf 864795044384964764) (lf 121510733373595) (lf 132507192107217))) (node (node (node (lf 1695903) (lf 8523833403) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 16107044918) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 15772442819)) (node (node (lf 48930482233367) (lf 3326241) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550824083) (lf 136354743648356) (lf 12550824083) (lf 12550824083)) (lf 6241787981) (lf 136904835916005)) (node (node (lf 4228112407) (lf 1015813) (lf 4228112407) (lf 4228112407)) (lf 1116998273120764056) (lf 1761367) (lf 62129856897103)) (node (node (lf 6641602578041397330052) (lf 15704342545) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 96111964126363120197550110) (lf 68725987057749) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 1204357) (lf 958515) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 16644186232) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 68725718556701)) (node (node (lf 270353) (lf 563017031416119388) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 12482936890) (lf 11879686309) (lf 11879686309)) (lf 13758931139) (lf 59930162274341)) (node (node (lf 3246879176145877762056) (lf 3162407) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 4279914871868140961828) (lf 136354877866086) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 14832738507) (lf 132506789404841)) (node (node (lf 12819112095) (lf 1187975) (lf 12819112095) (lf 12819112095)) (lf 4501284810151336230954) (lf 4353827965996922093590) (lf 61030076833871))) (node (node (node (lf 1351813) (lf 8389599349) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 128653061865496) (lf 1384489) (lf 1384489)) (lf 292768064666533920) (lf 52232909938719)) (node (node (lf 10403111059) (lf 140754603065566) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 126456722931776) (lf 12819243183) (lf 12819243183)) (lf 118211393151171) (lf 1044961022799544484)) (node (node (lf 7969822186296669536392) (lf 3244369) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846776247694688404) (lf 14027448523) (lf 61030211084387)) (node (node (lf 87045020344130017658339344) (lf 14362402902) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 846779546229620890) (lf 999917328870719638) (lf 132507192058031))) (node (node (node (lf 368657) (lf 8523800631) (lf 368657) (lf 368657)) (node (lf 128105521160359) (lf 131952670539816) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728433) (lf 1144036915530023070)) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494649641645491191824) (lf 119861129461846) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 15638143173) (lf 4353927053985891008550)) (node (node (lf 120409073901723) (lf 10201636888) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558553) (lf 14027448525) (lf 68727060930667)) (node (node (lf 11476983971) (lf 1106044) (lf 11476983971) (lf 11476983971)) (lf 106115557187765) (lf 136354006220952) (lf 1974385))) (node (node (node (lf 385041) (lf 140754200363192) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 12080611380) (lf 129204227498147) (lf 129204227498147)) (lf 6644359235) (lf 6913024067)) (node (node (lf 87421443301523) (lf 3244303) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959857203) (lf 139652607492186) (lf 3959857203) (lf 3959857203)) (lf 129207314784459) (lf 66527500755045)) (node (node (lf 12684894365) (lf 1089632) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 14698569875) (lf 132507057823949)) (node (node (lf 88255274414894044026257412) (lf 1187924) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738356211743) (lf 999920078253867210) (lf 141303419363505)))) (node (node (node (node (lf 1335431) (lf 974899) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 17046839422) (lf 56628003266595) (lf 56628003266595)) (lf 1144019871287689390) (lf 1826911)) (node (node (lf 1319057) (lf 4612235521360850026556) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 125356808634426) (lf 15906218149) (lf 15906218149)) (lf 1026932878448541828) (lf 4280113054993776934948)) (node (node (lf 119307280507029) (lf 3277117) (lf 119307280507029) (lf 119307280507029)) (node (lf 4279914871868140847124) (lf 136355146301546) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 15906513101) (lf 136905372803301)) (node (node (lf 14966579355) (lf 11275395112) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 119311441748167) (lf 69826438291535))) (node (node (node (lf 319495) (lf 8389566565) (lf 319495) (lf 319495)) (node (lf 3837174995301750325284) (lf 139648178307096) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691421881) (lf 69825364418591)) (node (node (lf 14161240211) (lf 140203706269886) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 12885917760) (lf 16040452267) (lf 16040452267)) (lf 8486466157489704943750) (lf 61029942616135)) (node (node (lf 50031738724379) (lf 3211625) (lf 50031738724379) (lf 50031738724379)) (lf 34638307581975) (lf 13893198023) (lf 130307900334251)) (node (node (lf 106113677893785) (lf 1106016) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311931) (lf 48934106603545) (lf 131407411994831))) (node (node (node (lf 9887797121271134814212) (lf 2039929) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 12080037940) (lf 128105521160357) (lf 128105521160357)) (lf 141300197695649) (lf 53332690018337)) (node (node (lf 810731505810817156) (lf 3178761) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132503030849705) (lf 128657222615126) (lf 132503030849705) (lf 132503030849705)) (lf 972891882010476680) (lf 131407143526599)) (node (node (lf 981886983952629915) (lf 1089590) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279136281) (lf 1080978823360118928) (lf 68727060930661)) (node (node (lf 15235113123) (lf 10201735192) (lf 15235113123) (lf 15235113123)) (lf 103916399665309) (lf 4501428942933745811482) (lf 508967238281003056))) (node (node (node (lf 1302673) (lf 1153058409375531192) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 688182) (lf 129205167055019) (lf 129205167055019)) (lf 15235326147) (lf 15504023779)) (node (node (lf 711652314142883974) (lf 3227925) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3691405347) (lf 16107044960) (lf 3691405347) (lf 3691405347)) (lf 129207314768067) (lf 66527500754985)) (node (node (lf 14832607389) (lf 15436128358) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 51132995510293) (lf 1080994218401956012)) (node (node (lf 99517413499043) (lf 14630920282) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148527) (lf 999919527894007962) (lf 141303419314385)))) (node (node (node (node (lf 1597603) (lf 811091) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 102264782405656) (lf 96218610196643) (lf 96218610196643)) (lf 1144019321196232862) (lf 53332690034719)) (node (node (lf 1543675923) (lf 572024230805094462) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 136351925076026) (lf 3288719399) (lf 3288719399)) (lf 12027664488512300269574) (lf 128108474425509)) (node (node (lf 119309428007063) (lf 3227973) (lf 119309428007063) (lf 119309428007063)) (node (lf 103916265447589) (lf 16107143280) (lf 103916265447589) (lf 103916265447589)) (lf 8707854109071898132676) (lf 136904835899561)) (node (node (lf 8191210140627843104918) (lf 1105974) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276715) (lf 122609976631495) (lf 110621361578709332299202606))) (node (node (node (lf 1368199) (lf 7852564533) (lf 1368199) (lf 1368199)) (node (lf 3837174995301750308872) (lf 105564391079976) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744825) (lf 122610245099679)) (node (node (lf 46732801122323) (lf 141303956250817) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 786516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13356277897) (lf 61029808365607)) (node (node (lf 87421711769747) (lf 3252619) (lf 87421711769747) (lf 87421711769747)) (lf 4353710855362368028694) (lf 16040714439) (lf 129207851638955)) (node (node (lf 864779649611399312) (lf 15436144742) (lf 864779649611399312) (lf 864779649611399312)) (lf 68723570860061) (lf 66526963769429) (lf 140203773452495))) (node (node (node (lf 1286277) (lf 4464643554372395663416) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 117659824472116) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545760) (lf 436900847076114464)) (node (node (lf 30238247673875) (lf 3178765) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607917) (lf 139652339056726) (lf 132504104607917) (lf 132504104607917)) (lf 1044953874766004360) (lf 1071984270166999238)) (node (node (lf 4093878299) (lf 12885991488) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 5704933443) (lf 68727060930605)) (node (node (lf 55528088969251) (lf 12080783412) (lf 55528088969251) (lf 55528088969251)) (lf 864795044787683484) (lf 122610379350171) (lf 508966138500743216))) (node (node (node (lf 1433735) (lf 8389615675) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 15301640246) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14161633475) (lf 15772475619)) (node (node (lf 1253401) (lf 3277083) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 126459138850916) (lf 12148170915) (lf 12148170915)) (lf 1053962173398212802) (lf 66528037642281)) (node (node (lf 4228128799) (lf 16107217008) (lf 4228128799) (lf 4228128799)) (lf 136901614182553) (lf 4280040988602572242964) (lf 62129856929895)) (node (node (lf 125905692598437) (lf 15302008932) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 53332555816989) (lf 8892402629997261095088)))) (node (node (node (node (lf 303109) (lf 1859795) (lf 303109) (lf 303109)) (node (lf 783718705347707014) (lf 119856968712216) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356228129) (lf 69825498701903)) (node (node (lf 10134659219) (lf 141304358887647) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 117660629778496) (lf 7449468967) (lf 7449468967)) (lf 15503777987) (lf 128108474179749)) (node (node (lf 119309428007061) (lf 3162443) (lf 119309428007061) (lf 119309428007061)) (node (lf 6936804533563976614036) (lf 17046683772) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7449747535) (lf 16175145129)) (node (node (lf 35736342732825) (lf 12886007872) (lf 35736342732825) (lf 35736342732825)) (lf 7010609527555859234970) (lf 999917878962176198) (lf 132507192090831))) (node (node (node (lf 9740061023700435124228) (lf 8121147479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104447402149) (lf 11275075624) (lf 128104447402149) (lf 128104447402149)) (lf 106115557171377) (lf 140202699579551)) (node (node (lf 46732801187861) (lf 141303889133760) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605737) (lf 16107044948) (lf 35737416605737) (lf 35737416605737)) (lf 14564253833) (lf 4353927054535982596134)) (node (node (lf 120407060603027) (lf 1089543) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813353) (lf 62128917192783) (lf 1062978719843958954)) (node (node (lf 11208532131) (lf 16107233392) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 16711885015) (lf 8855513644349823500462))) (node (node (node (lf 1679517) (lf 141303956185273) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 6913040483)) (node (node (lf 47830836371475) (lf 3293453) (lf 47830836371475) (lf 47830836371475)) (node (lf 8855301943827497320592) (lf 128657491050586) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410416455883) (lf 1071984270166769830)) (node (node (lf 10537361557) (lf 14362386518) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 14698602707) (lf 132507057873101)) (node (node (lf 55528357437477) (lf 12483436602) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 122610245066955) (lf 132507192107185))) (node (node (node (lf 1695919) (lf 8255266907) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 16643981366) (lf 11879686315) (lf 11879686315)) (lf 46734412128323) (lf 15772442787)) (node (node (lf 18143619751945) (lf 3178789) (lf 18143619751945) (lf 18143619751945)) (node (lf 837768498751226002) (lf 15301836900) (lf 837768498751226002) (lf 837768498751226002)) (lf 6241755205) (lf 15638257893)) (node (node (lf 6375596055) (lf 1089660) (lf 6375596055) (lf 6375596055)) (lf 1116994424494424216) (lf 47834326425623) (lf 62129856897071)) (node (node (lf 8412490009117514285188) (lf 15704662122) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405487) (lf 53332555767837) (lf 974965))))))
set_option maxRecDepth 524288 in
private def p2476684 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5a64ec5c510d1326e2e1886a99330fa41984c978f3a2f3264ac71510d52446423891099270fa461b4c9186de21aa647c1f904b132361b7886892230fa444c43fd80da0ff447489311221322e0fc87130d4932261f18898990f19c44124c8586b630e2641c1f90e2619c43ae86a4990320ec42a4c538a3a314a617c365185d30361b28c0c98ff1bac42c4c4d804200746264c7d85ea0f1c1904c7b86ca0b642294c79869e24b6420885491db24b4466c06d119a23b263bc3b3071131d62ad86110b992fa64198be898e7208439d4c7187be2262634c84318d131be0a483a898db1d9c0314c6b8dde214a634c78f1129319e3bd889498cb0b0c2154c638ef6197c35e46918cbe1b0a346c68d10061a42630c72110cd317e30d889898bb18f462dc7b7114d316625286d698af0ac40404c558e0621925f1c83917c5314e28f889498a30da44344c4f8c1e2252626c5fd0ae5312e3bd889698931c6c4324c478f0a1b1a622c2ed066123d649c88f49887183c44c4c418e42300a61fc841186130f60ca84148af7226429288968ae715cc402857a987718f40404c39905a215261bc61b186b211444c4c3389de17b2618c82710a930be16c845a985b20fc42a4c2b8c4a2262614c021003a3092613c1f90e321a92612c5530aed308e1d7888a984318cc27685ee983f1c2c60ec37310cd306e3d188a898330da44334c178b7e219260ac40316e5304e30a88989823183c2d04c0f8c6e169a606c2d908b9302e27785ee98130dcc603c2d904b5301600f801d0615300e1b6886a98030d945ffc1f904a92ff631a85a697f717d4445430f90720c2a182c305100e0c3a5fcc6fd10c92fde24a85830a4a1af25fac4910b052fce1b48bf1916e219a5f7c4a50db92fb625287090b7e1b7440f85a297d720b442b4be985ce0ecc1834be785ca0cfc1854be58cbe1a2a5f1c87f0aaa20725f0c6a70d4a144c3b48062979f14dc5e74bdf8f7214dc0404bdd84e21d025edc82b10a12f6610c870b0db92f5e3d2808097ab1e6c3a04bd39076225a5e8c74916d12f3e15a8080979b22c44534bcb8cf600625b4c83316d12e365c68aed10e62bca5e4c26b07512f1e3bb8aea978b14242f64bc3841a1afa5e0c823072617a25dfcb4f15d52ef6205840901012eee33d882497731d143444bb7969a2bc25dac0e301c22ec25d9ca21017a296a5d8c21104262d7e5af8004974b02cc2ba4ba1815220925c7c40b0c7e22ba5c6caf3171a2e3c137827104d227cc4d7896710e221d457a8ad909de13b42738ba1003202040318ba502920bf4205816f07452ebe1d181950bd12e965c68b8f04de09c44f989af12ce21c443a8af515b213bc5d28019172b05242f44b8d971e09c44d78967171a2e845ca4bad81ba0cca5d3c20d06612e5e06e8584971b2e5c5d38b8f04de09a44f989af12ce2bcc43a8ad9028e05240a08ba5171a2e0403185e71757145439c4ba7974e17bc5ca4ba98b52167c5924ba7971e09bc5ca89f3135e2e5c5d2c63b0c7202025d1c67710492d1e5a38af096fb00140f18b7c9743159c2b28018971f2e5c5d18b8f174220841d4881f13e626bc205840901022bcc43a8ad90c7217ba5d1cb8f174220841d489f3135e2e4457a840b081202042768b94974326bc4f98b9115ea2e8c5c68741171e259c5d08af310ea2b64276808108122e641d44ba397222bd45c789af12ce102c1d4882305f60bf400c8ba115e621d456c863b0bdd2e862778b9497330bec17e8018971f27cc4d78967173205845ca814702922e045c78b9f8e761d04148850900c52e665cc814917292e6e2e085a29733259c4d78b8117320bec00c8b9513e626bc0a384ef0e822e3e5798871171d2e664b389af170227cc1d0818d17321cec3a08509173600645ca814109da018c040828f173b0ac40e84b9b93e626bc27784eb15b2020443d840915e92e660c689f3135e0ad404087b3172f2e4457a4b9595b22e4e43a8af2972321c45794b8f95ea2e363da87b301012e2e47288c7809e231c46c4b898eee1afa5c3c8c3016e23064608004970b19f4277873e97071d045c0c67d0cfe00625bfc00516fb013c460893911ad2dee378868a96f30d245a64b778b5221425bac4ed0c72179a5b9c2f5078e0e8a5b8c82d060d2dbe375885096db211c1f9889696d71d3c5b4c3bb11112d9e252859e96cb212435e4b6389362d86274847a96bf01b4462893b11c92d76472806c96b70d244294b5985da20725abc46f08d61ce242dc84110a2215437583491555216642d87ff10b12d5624886c296a715842b1801896a3086436e4b4f8dd620f44294b4d90521bc44294b4b905621525a4c1eb06492d1e5a1882b156d2d1637586f115d619bc5744b43964a21525a0cb41154e2aac375885110562a725a0cb4114fa0d2442c885510562cda5a0cb41069229e43758851105629ba5a0c85910aa1bac4158aba967f07e43534b3d94be1bac5314b3396662cc259ac35514d92cce5998b3503f22cee5368b3986be28ca59bcabb0dd62afa59acb33069a0d240fc8a3696670cec1908b31965e29b41aa8a4e965f0d0c1a48a52965b2cac57e8b070dca2c52595cb2b15ee1bac57d4b2b8dce1bc45824b29959616c45744b25964a2c9e5938ab30b622ada593c5b70b5a2b22592cac115a616ac5784b2390a22c86414882b1571) (ReplayFast.packedGroup 6 0x2242713c79d115d38964138e2390e6341a710c5b710a9387e41184ef170a0e742f74e1d86862d3a70dc873111538663a789f69c2f156c5cb4e1590ea222a709c74f1121384643a88869c1f1c544324e0d972e273a68bc8771a2d382e1a48c3e984721dc6114e098e361fea703c8771c0b0ecc4474e0393fe1e743fc4e01904e16d46164dff841a0cd26fec74f110d37ee3e187389bf30bd41d14df78e86221a6fac093011a1b8c26b4df3877637c6419888a9bdf1ddc33286bc9bdb0f7c1984deb8e42274a6f4c2e5060d107620e86549bcf1b9c4294de59b6a20926f1c83703c22f926f0c1e10d1d377e2e18c8c9bbb16dc5ed4d8b90f2362a6edc7430d113766049808d1baf129438485bf09a937562df886a9ba720ac2db8b6e9ba316e46d84dcf817a0c2a6e6c2e51039372e41a8dc983c20c1a6e3c2c3084937160f0868c9b87197c40e4dc18ef61de44fd89ff1b7f19dc39c48c3905616ec4614dbd80aa01443064dbb9b661a9a6dcc053128a070c0fe4db78e2a219a6dac013002a1a026d9c47d0ae136c60d286549b5f11d423784d09b5b024c0468073130e01544a284af091e13425e5c987128a19e45e54dab972e276a6d4c1e106152e5e4268b969b4f08346d2c2c30469368e24884ce9b4320e42d58d109b3f16b42a9883f0b0936762d78d989b3702cc6bb4d99907234426cbc2c30f9d35964ff84230cc235943454d958eea1fda6c9c7490d15364638d8a029b1f154c2b84d8d838a20926c5c779112936262d489e713e635dc2fe8a0a9b0f159c0a54d85892213426c1c6610e8a1a2a6c0c775114d35fe3418b229afb17f44434d7b86da219a6bcc82f110d35de2a985749aeb0d3c4ed4d738de221626b8c2ed1adf154c40e4d6d8126023437184d096f720a45bd4d6b8be615d26b4c4f30bdd35963a48a0a9ac7024404686e30dea09744e94d6187c630da6afc83513cd354627985ec9a8b186c44a4d0d905e353a5f1c5530bfa15d2211c9ff0cc2074c6a88a071ac2357c4f18be31ac6274c0f089d708460bd419280b30b7e27ac2e28d0d139d108e33081d31ac6274c0f089d7084617144e7442393c6274c4ef8423016616fc4f58d0d86ba35ac06e89da8847074c047808d064a0ca417183ab13b60d141f08333066203541148121084635a44e74be39aa2281c4ff8d611abe278c5f189d706de273c4ed836d13a6218c4308d6513d60374686847d1a8935ae2d481011ad306944f94d0d93fe343433086830122282c674882f14061bcc3444d659aa216fc5034be390c6218419d81d30cc2024404681e113a60ddc12b89db139e081c1728335066203741ef83e913d6283c4f388ab0c6a2f8c4f74d5f9aa2281c6af837306d2274c0f089d69abf35846a88a0703a627fc3308d6313a6357c37186f31ad2219a6afc9ff03a619846a88a071ac2358c4e981e113ae31f44ef88811aca219c45989f3141e357c6b4c8b71405357e3bc88950c36357a6b2c9ff03a619846a88a071ac2358c341805500a6282c3b887091aa2281c42e89d31ac227fc3308093012227ec6b28a030ff21dd435f8d67841a276a6b2c9fb0e92274c33087770d7e08a43e74d6381220234129825d040e1b8c38e870b14062e244fd4d619aa2281c4ed884d1abf16fc4f54d5d9052356e41e8d5a9aa316a46a84d5b8dce21426acc34913b535563c286be9aa3074c6aa89d31aae35426aacd551aaf21044ed4d559052024404688510dc609746a9c33b10a9354641486f510a1353e4398d4a9a9b0f841994d4b8e9222226a4c20d0d85351e17b82f90031343604980910e861d146864d4593ce154c2d48093011a218c26889db092221342c34d43930a250c04180b501762dfa6a0c88116b134fe1d583209a7b20a433087450de21a22462c93b118934ee049808d0e1a34e625284d09a6f06942164b8b971601b269ac60f0ca934ce24885869a6303742c34d2f8126024402a80530f4634b63b887f69a57037419a4d2985ca0cca693c19d07ce10aa612c0bd184934961d684269a4720f442b4d21840e1afa68fc5550be615c246bc8d7009d34761a1892c9a370d0c4ed4d198756222a68bc3b31115345619d8c2c9a27100c22c4d118aa6343e05e857491870d8442a48c191862302686c7fd1405342e1dd888a9a1302f41844d078e8e221a610c55f18411e4e036879311d624ac4994d058cc2340e3a48688923f24e448f43d788d6141424743d587ae01741ea4d018cbe1984583879b161d33fe438888a99fb02a40774cfb8a1e142c3514cf9843a1b7267bc7a719eb087436c4cf3914e22ac2038bce997f12b465f4cf1802e12ac36b86dd0f4e087a677c5bf159133b6288848e99d71e9c3fd4ce980a6015404987710ff9339e4b7896b19cb19bc3534ce38b4212e42d34ce1830a064422c4cdf880a1eac4564cdd8f52336e2a587fa99b3128c36b4cd7875620841914cd586be2162669c35f10a52f5e3d38bd699a31c1436c4ccf90f62262666c4890d4d332e41683551859332643d8910998f07ac662c21704b1330e0df8320998321f444c4cbf8f4a1b5a65ec82d125932ee416885299731b8c4294cb78eea225265ac5a910b132ce42088529963184432a4caf89221b82656c207066132ae1f98c36995316a442a4ca78dea214a652c3e9112d328e37b885299430dbc4334c9f8cee)) (q (ReplayFast.packedGroup 6 0xf2c0c481b09e5f2acc61d8f211582279c4d1832b15761c3453788411e1612944ad8f4f059a3cba7a4c7750ef23d227a8c67715793d3e22a845b1e7a0f2c0c281b09877256c4d18ab306562aec252870d1e6229bc61d8dd515823c2c4208b7796ee168a7a4cc9f15793cc640f8b5116a530ee61d82cd15660cac55d870d094a29bc7a48ac11e162104797cf2f1e613d3610383349e5f268c4f3895b0b82010407584d509a60204285852b091e15842cf4c3b95660cac55d870d14de268c4f3895b18762b144238f3d143637547974f4b8e1a12942298f2b1042208c36e8cbf0b4e086c0c480809e931c346ea4f3d8e1a12942e0804104ba096c26a81bf04362d4c2d1859f01d614ac0404c3b95660cac55d8a6f1346279c4ad88b315823c2c4208f310e1a12942e0804104ba096c0df821b16a630ec44f859e86572acc537884b1e7a0caa7a3c84b042219a435f4f4587560f2c1e48ac300c621c42a688890e861ff27a1cf1f07453c8639085bf10d90cae1958a1b14de212c7908f2f95823c2c7974c3b971e30ec4574f3984e20e82795c3a31e3e114a792c49d0b450cae55c8f2b1566256c2e080411e4a2b0c78a8ac11e7229bc4258ab31346279c1958ac5115618f45a68bbd06860b3452a83c708a93c962e08041025229bc42586ad134611442248f3f15823c2c792871f04b609740df82250556214c1a18a551e830bd41d04f258b82010479f8ac1157e22e409481ad024e0594537884b169a0d0c52a8b73018a3c940a6855f0b413cfe390886a9e5729bc4258ab31e563cf638c8f0514aa375479e4b7183a62dc279ecac11e163c9a79dcb991e6b12243514f2b94de212c7908ac11e163cc479a8ab91e562b147908ac112b60104561832b1e732afc16c871f08aa097412d83c7079206fc101432b94de21c41954f3594de3c845608f0b10963cd47984e5b85fa396a79acab91e422b04785865f1566268c4ad85c1008203a479a8abf05b21c7c12e825b03a606fc00c849d09a611f4347432b8ef6212c44b8b4d06563bea79acab91e563c8479a4f37893a167a631c5c118c52e0642589a312b621e443d8abd156a2e042af882505ea3ca279ac7c711713cae5598a6f1e422b0442589a313ce3cac45488ab0c7a2ef415487ab08aa2afc1e38a551e670d0c5a64f2b9e423cac5604f3194363cbe1a788529e573cac5374f258c6a3c940d7814c9e5b18d44574f2b916a2afc561874f1e16197c425868b03a631f4794ca551e4f0d0c4294f25916a2afc53789a313ce18f404082cd18da2d32791c55f10493c8678b8ab298c71dec44a860f0b3e12446314f1f830605740d84f1d964a214278dc71710cd3c663a788889e2f1c846ea4f158e4221b2789c4eb08f53c462ad8ab49e1f279c4ad845307560f2c1e48ac31112018c3a1854d0fed3c363b687fc9e1720a44168f0995723c1e52a8f0583f231f2781c13d07453c0624686a29dff0ea41d08161173d31b619d834314aa0f1c229476d8ed231b23b5c76b00c21db26f2c0af1bc93bf61a18a6e9df7197c421877b0d7d3be63798d969def2db444b8ef587c629b2779cef3108e213456b4ef394e221145414ef194d62134544483f907e21045384eef96162114566441189461b72207c41100f6103a776c3fb0c5e2262775c2af04e93ba62d58d8e9caf20f472b4ee7864a0c840b580cc9dcb212c771c66510393b8654983af15513b7e01486a69dbb207c35186a5005207b45a94edb8cca1afa76cc2ed1daf0f841984ed58e3a35ea769c1ed0d493b4641a85709d9f0bb4766c84b174d3b2e42586bc9d9322c47604c57806e315a763c7ab081222a2762c84b10393b0e16787ab0ff53b062df8c489d7f1c3c3554ebd8abe17a275dc2e705ca29aa75cc839106e2ae25dec081177a18fc4554eb79386020275ac1910b4d3ace2ad881c9d6317a42f5847709e53abe32f8661160535064268d409d5b078434548e39272238a755c46b09e53aa63088e9e9d4f16b45ed4ea5915e229c751c403117d23ce41f8ddc81cb01b407288e9126223ca750c2e7060d3a7e42485829d3b0b945d64e9b9162219274cc7751d2d39f64398e7c9d2f21c46a24e9590e2221a749c2c30fad368e049808d1b453a4637286889a8f25144c38d469b671a8c2a985ab1b653a3e4188dfc9d1b0e744124e8b8b6636c2744c3af11193a1e41888869d0b186c3bc8879108a2252741c1a5084d3a0643e8b6c97cf07845f34e7f916621a273ec749110d39ee45b8c509cf31cdc2f74e7790e237ca73ac86910d61c6c45e4e739aba27ea738c83d1bb939be00a80a71ad139864138e609cdb21e444b4e6b8e6e0e9a734c7370751399e0fc82529ccb02b40a54dd3907a374a731c7ad114d39862d48e5f907a214272ec945130e351c4124e5b814e0e8a72cc2ff1049395e373882910a539564fd878513fd394e38488649ca31b944218c629b831dd46e04ccf8c2a333a727c09301221d0c3a487f70f3627fa726c2190db1392e3ba88969c931bf436c4e478ef62f4a722c55b0c2216c42c14e4385ea2092720c6ff0d4538fe17c88249c7b185444a4e3b8cde07e438086a69c730f8c44b45698026005c2b44e3786662ed419848e791ce01b271ac785112938ce1f988989c6320a43454e2f87be0cca716c55b0c221612715c015029235a2714c3bb1066) (q (ReplayFast.packedGroup 6 0x2af27bac8b3158a2b0c1b98a6f108e2adc3e4832b0dc6375446cce9715651f2619586e31346279c4ad877511b21f2416c82d3157e3dd45608b370de222a455c8ac50cde1de455e8f930796018c24687630d453e4e3378c731dfe09c416982cd1f0a0e8c7d886db0ec6090403188e582ba115a3e4c32b11b21dd437188e50796279c4ad83c900c63df455f87c9078e29545618833075622a47d54f5995663c6c7b98f589ea71b6436b8207094a3db455948e592b6268c19586e30eea236422a837315820dc44548ac511ca31cc4f38f4298e720847a948e58eea1b8c55d8b370f0a1b9c3fa8abd0eba2ae246cc32b0dc63e9455f82d9116a22dc5628ac11586209c4388c73088611243ba8f0e8f1721c47ca878b00da239449d88d91f261d343a5804e98e73e9455f8ab7158622dc56088b5158a0b643ba832b0dc629bc4d189e712b631cc55e878515763ed47d787f71f7a3dbc10d8f99074220847d64fbd84b6010479588210db13ebe16c854b1f5d3ed641388471f753ebe2298faf10420e8c79581830082020410d825a9f5f3eb410d86db0976096a639cfa5157e22d45628ac3116e2b044138a6f108e2adc16c877506561b8c4d189e712b631cc55d8fb51f363ebc7ddc33b06e23ee650d8fb78b7a21527d7c67708a605747d783a49f6b19dc61d8faf84de3eb2639cfa5157e22d456288b715820b6419586e30dce31cc55c4fa58eea0cac7d282cd088e3e7c562877b0ef22aec55e86771f5d3ece244847a9f6319dc61d82711f0a1b6c11c86a49f5f1b8c4d189e712b63eb636c86d71ede3e16251849f1f093e9619587c90eea3e941d583c708922954561883318da3eae7b48ac49f5312343554fa78ec61ce428286a298db1f1c19586e314de22cc5608b370de231b455c866f0dae12945598b2518593e963ba8f9f158a1dec3bc8abb157a3e8e33b8f9f0f8e22e419586e31346279c4ad837308a61b6436b821b1f43128c24f80811732060c1d14f9f8f8e0cac37189a313ce256c4598ac1166e1bc455c88af0cde1b6436b821b0946127c0408b991f3b063c1d14f9b8ebe1d8403148e391c601b27ccc28504e93e5e0cc865a9f2b180c1e1888a9f27222444383c3078218040274f9185420a7c1984f8f87f63e363108898817302e41e183089f0b02045cc8f849f1707041d04f859f0a0e8a46fc04f1256237a7c4c6251f0f156c2c14f85828600627c1c8731f031d1c4444f7f8bea2ad27bec7f50a1e1fea784c82f10663c227bdc18908b53db6172884d01ba3db27bccf2b08a6096c17d8f1f044a0aac1d24f778e2e21aa7bac77511522b143bd8c1f15753d5e33b867b1ead3d164f3895b1e893da64388888865729bc195833b06e62b041b88a1b06ca3da452a48c5918a00127a1cf4308b13da64168841156e16f442b4f3b8bea388a639c7751346279c4ad8785157a19c43ae873b04d21fdc137854d0a96018c04081391e760e8a61dcc730741245e49b891696ef09bc1d0432b94de0cac4268c3b14362ddc5608f0b0b6a0d3c42b4b7796ee31827acca6f143611541e38a5506823ae422d8199075603743908f591ec23da261dcb7714de0cac426857d18763dce3908f718b8a21b2797c7211eb53c660e082029d3301040904b7796ee29bc195884d0afa3c647978ab91d3230ea7b7c1c9038e0e8274cc2d9157e11444598f6b158a2b0c55b8a1b1ede3a627afc8210ce219d47abc27507413a6638c884d1ea22aec3378e990db13d46426877b1d2d3cbe78c8b7714de0cac426857d1eae3cbc7a88f5e9eab1dd424886d69ea30b6455f8451109a22cc5628ac3156e3d5455d8f6b14363dbc74b87750ef23d4436c4f6f81ba2134103823918fa29541728f6d86820cd27b5c0410b8a04a27b2c8751e9b17d44434f1994de0cac426857d1e323c1452a8f6507562b0c4198f5f05ca1c64426886b0b8a286c06e83411e9a20cc1728f6704a93da6172825d1ecf074c1834f6594de3c647828a55065621342be8453033230ec1728719109a21ac2d485c5143603741a08335040e096c7b0c03b02093c66537832b109a15f455c8f571ec20eac5618f191ebd3d8e06e8a1a9e332ae47ab88b3116e2b1455f88711e313d8655c8f5714de0cac426857d1ebe114c55c8f2f1eae29bc19589a313ce256c45988b71eb62b1455f8f1f1eaa2aec7b084531e3e3cac1d2882110462e64435849f09921b7436b847b043614cc39a87c09ec32ae44ad825d04b6074c0df8d83157a0e945b9826904053d7e78e8ac09e4f2af4439888896ef29bc5bb8f0514aa1c64195884d158620cc79389a30afa29bc42688b3116e21ac5628abf156e171430d80f105fa02ac6438d8b15792dde5bb844713460cac2be8e5b01ea062c5b98a5501e22ae47ab8f2f14de21347ad8f279e4e2b027a9cb99093e1b5a5bbcab91e5e0cac2be8f53158a3d7c1958f5714de21345bb4f5f95723d5c4d188b7157e2b0c438874f1eb603cc0c284531ebb0eac4444f5b8b8a21aa7acc5a910d53d5e4178ac29eab1dec4268ac31d2e2ada7a9ca6f065621342be88b318753cbe537832b109a15f43908c3b95823c2c78e4b77958215f478e432b94de2acc1958abb0e1a2ddc7828dd514aa2b041a18f0b19652dde4ad89a315660cac55d84a50e1a3cc45378c3b1e422b0478588411e5e2dda7a7c45508b6) (ReplayFast.packedGroup 6 0x2aec1958403158a236456086e7086e3c2c53788471e522aec46c8ac10dce0cac21b8f0b086629bc2018ac5108e268c4ad82f518fa0c8c0f58b4f1aba0d3c5928a1b16a603145c08c62968721c45e948d995760cac5378403158a211c1ef88b7157e2b0c436c77b0f9321c444b44c586e622dc78d432b97322ef421f82cd05b20f1c52a8ac3106629bc17283c913ce256c1e580630756352c5b884c506561b8c3e48ab91e3612345608b43068621b429b87c10ec63d9c355486d891a19bc36e8243047233823e4cbbd05b22afc5cc843f078e295456188330756352c5b884c50f920cac3718a6f0de21d3c560886d156e236456287ad1e4d2ef65cc83c714aa2b0c4198d4b06561b8c7908ac116862b145de8ab90de23d1455f4bbd9a962dc47908b990792279c4ad83cb00c62b0c1e38a5506561b8c5de8371143629bc5608343108220cc72d84a51ead396e246866f0dba08ec1228ce18d56143c2684bbd9a96116c5b88f2116862b145cc8a6f1582210456183cb0f920cac37189a313ce256c78184a51e7a3cc40d88f4f030a169a5a1cb99078e29545378ac10686210456188331a962dc426289a313ce1edc3dc8bbd16852e6619586e3098a2dc46a58ce1183e2b0416c8abf0de22ae416982cd173133862628b711a96116419586e3183e29bc72d833b06ca29546708edd157d3386560882d1346279c4ad8bd719c2062478684a51e62169a76ecd4b13ce0cac3718b71183e2b0426289a312b61bc476e8ab89cb713145b88d4b08aa0b3419586e3183e2b0416c8abf0de22ae41698b999346279c4ad8b989a972dc4262832b0dc6279c4ad8e5b07560f2c22183c915863c240318f751a962ae4337848d1e1e1f6c3514f0f957e2b0c1d588b90f5a3e0c55e4d4b95821bc455f88b50f362b1455e88711a95396e5378f751582210472d88b5158a2b0c55b88271f762b044f389a316e213145eb82d914de21043e48453035a06147a58f0297333cac3378b991e1e1d9439587630f5e3e941d24f0d958221045a14e5b9eea22e44ad89e713460cac37184c516e23dd45608abf0de22ae47868e5b05a60b343d68f2b1e1f19bc5cc8f0f19c93cae33781ed04723e1436e4f0d956e29bc7ba8ac106562afc3788ab918da21041b88365143629542de8c389cb7114c45c866f0f6e1eb43dc80811f42060c36e83a504323e645cc4d4f808204aa46cc8470b7e23625b8c32b0dc6279c4ad8abb16e2396c1d583c707960f2452a8ac300c6353c5608b370dce0b642a68f0d1571353e41986e306e63cac55f82d90a9a1ff43b3875f1572353c55e4f2b8dca3c6c55c4e5b96e229bc55d884b0656396c5608b370dce0b6455c845518da0dc41b28a1b14aa20b47d54edd88aa0dc47a1882108aa0dc422c8f1f1e860e9417d82af17321cac7cc4e5b86e6115416c8f9e96e329bc55d84c506561b8c4f3895b1eea2b0459b86e70fb62ae46368e5b07560f1c1e583c914aa018c172848d16e1396e3e4832b1eea2b0459b8ac3116a2b145378abb10961b9c55c8f03098a1f6c37189a313ce256c76e8b99104219d43388673074200641578e5b0f8a14e429b85a697331a8c3528b99091a07dc0314c738e561a9236dc6251129131626287c906561b8c5378ac30db60b6455f8c7311522b144238c1f15821bc455c866f18b23c0a36dc6db15860f1c52a88330792279c4ad83cb00c60eac262832b0dc63df455f8c7311522b144388f2115821bc455c866f091a1a8c3a188889e430dcc7908f5898e72afc56184c5065629bc55d8b3715820dcc4548f21158a2acc7a88ab68db7131419586e31346279c4ad8f2b05b20b341698abf1f3e31cc1d183a1183e2b043788ab90cde3e4c13a821903da1b6c67284a3091a3e96040813900c53e7e55f832b15762cdc3728ac115723de61b98f1a9e57131419586e314de268c4f3895b08aa0dcc1b8836515822954420882d1e5631cc7a14f5795663d4e2da88549e57115419d84590dc62aec59b86e70fea2ae47bc8ab69e1f12343b74f07891a3392262c95b13460cac3718f0718e6131422382d3059a279c7ab8fac9e0f29bc262844705b22afc7cf8ac5108e11343e4832b0dc62cdc5608dd515863c0e46c8ab697331a8c352848903da2e64781801898db0cec1a18f06898b3dd4560832b0dc6279c4ad8c6d158a13141e5844308920f245618f0b00c621c47878ac11e562b14561887107561b8c55f86f115723e943378fa69e571b8c4f3895b15762cdc373854d15721db43fb44c59eea2b042628f2b156e29bc420832b0dc6268c4f3895b1ea60dc41b28a1b14aa3ebe2de8c849ea731cc1d083a308a63ef47d7815d043608643fb8f9b1f313cae2628f7515820cac3718a6f157e1bc455c866f1e560dc41b28a1b1ea629527d6c6d904363eb27d5cfb7156d3cae7ba8ac106562afc3788ab91e5613127d1c1f70d493cae4ad89a306561b8c63983a113ce3e8c7958fbd0082086c10c825d03ee09d2262ca6f1eea2b044208ac3156e209c7dd882714de0cac55d86e715723c1452a834308a62adc59b88410dc6268c4f3895b1ef21fdc2a68fab098a07dc4108063035e3caa7bcc9e712b61db40d78fb8898b114c3fb8fab03ee018c0d78f79098a1a8a7d5c25d098a1aaa636cf75158222d455f8ac31f3e209c2248c6c96e32dc43554fa59f02)))) (q (q (ReplayFast.packedGroup 6 0x2f1e5e38aec9f8f1bcc37b8afc9f8b0bdc41281c506413f0e191832905ee07fa7e0cfc114660d1c5084fc186ba0d1450a4fbf8e8e1d3c57c4fbd95d216f45114fbb95d217d456d4fb9943e03745394fa79f4e2b242da8a209f6b19f433f80189f6321d443b8a8a9f5b0b741458fab84fe1cea7d3c5b10b7a28727d2c9450b62263a7d0c9030bea25127cfc8771a2e221c3a78a5c9f2b2bc456985b314553e4e52d8a570b6229927c7c05f02953e16013802506513dd601c80370dc115fe2bf83349ed71ce44df8772936707044d94f278ce21cec35281cd13653c660f08be899e30c94191828d03fd311e384886a93970b9c1a88dc8938f0f841a28424938713bc23d49bf8e720a143a049bb909626ba4dbc1a506ba10b24d9c28103f926be17683e1068a2e9a4d5c5b3172d269e0ef8be4934716ac7b5499b8cf233c24cbc843188d264e4138f50803325dc00c498f92be266a4c5c95b132d261e4ab899292ff253c4c7496392fe262a4a2c967130d24f64bd893c9277260c49d493992e624e249bc94d126d24c64a38930925725bc495491392d6244a486c9491219241e4a989069207258c4814081928a0202480c945120100ce0118032933f009c78c494185463c9a021c023008500f6042803c807f021401f403d805600f201fc02b007d02064a0808080230044040400f801e0202006c00d010100664df80189337269c00c4997934600624c9c99f0031263e4cb80189317271c00c4987935e006249ec9c3003124ee4e58018927326ec00c493793260062498c98b003124ae4db8018922726cc00c490d931e0062483c99b0031240e4d580189203261c00c407780ee006203ac075003100e601c8018806f00dc00c40338066006203cc079003100d601a8018809f244c02740059226001247ec91311f9235648988d480db24ac03648dd92622372465c9311195232649b88c891df24dc48148eb926e23ba469c93711a523a649d890085e724e417948e19272241a442c93d11090bce48682f280db23ac03648dd91d201b2027c8e1009d236e46d804e91972374027400591960012464c8c900092f7633f8bdc9c6f212c71b4f31869e3cc27b9c74f1af13dae4188be299e300446784bf790922fda5dac02d17692ec60178bb09bcb02b46f24e6f8ace39ba715c5671c5533ce01c8cf296d720bc5b54bd190e62f4205cc83301713d9e4238f8e9ddb211c7764f5990663e527abc6711f4d3a5e4228e9699d302446744f5390fa32aa623c665188d3d4641d88529e9f0ddc7b94efb8dca3bea7a5c3771ed5345e4198d169bc71ba46f14f49916a337a67bc67b19ed33e633d8cf8999716c46654bdf80722f7a163c089058d2f5633b8bd4858b022416241a7810e069a0d4c0870351079e00f81e683cb007c0f24215805e085224bc031092d12660188498890b008424245438116150a5ecc67b17b100f600d803c8a8b022c2a2403f803600fa060c01d01813d164388b689e871c546ea4f1985023c6279ec36918f93c9e0488f269e0b0d947824ced805233b267ec03519f912be01c84ae8a9f024c2a740cb804a032a067c025019d033601280cc81a3009406842dd81220b7216dc09105b50b8604882e0836b023c0da40438066010a0dbc08f036d06c604781b0979f00e45e740ef806a03ba079c03501e503c601a80f0844700dc111421f806e087a07ac03501e9034e01280d285bf024416f4205804e08120d9c08f0365088601b8220844b00dc112448f8052123a101c027040507fe01381fe8403009c10041fd804e07f278fc08f1e3d3aae2828eaa87af00a41eb4f3190823d4a795c3370666081c40d8d330dbd3ca60f581f504e93c9e13f82de9e4316a4308855b172e171450d4f0f8ce21d8c3524f0d834a0d4c2134f0b82de1834784c06107b93c0e02081289dbb2d3c55d4e5b89da179a670c6f110a1336e276873e97af151c2674b838c66179a46cc3df112d0cae19589a313ce0ffc200808111b233845c182d917ae1c1c66d4b8397062ada609c4ad0dc12e0e6098abf15862b041958403158a0f7c4388bd30656100c562887114de211c4d189e707fe100404087750ef22e0a670cab719c22b0a6a5c4ed0e7133861958a6f08062b1442383df10e2225c55d832b14de100c56288471346279c1ff840101021dd43c28b83957a0f7c4d1895b186e22645598615170531b629c852b0ff5318e4168b4e982723641b98c6097030f7c3e448d98656100c5628b81158621c455b88d90e0e279c4d18401086610ec1ff808107be304c65f8b5298270cac2018ac510e21c1c4f389a308022f5c4ad88210cee19ec33c8019065629bc2018ac5108e268c4f383ff080202041ef854b0fee3e641d3814918262ad25c0cab7157e0cac46c8a6f08062b144d189e707fe100404083df17012ef627686770f5e1ce25cccb9714352e0642384a30e1a3d2444d8e6d0c362af455986770f5e31625a9cc3715652366195843714de100c56289a313ce0ffc200808107be2aec46c8ac11e162d4c55c8c6d17322b0c4388ab71582211c5c04b99908e2cdc4294b538656236455d8a6f08062b1442389a313ce0ffc200808107be2d4c561887117312e0e55a84ed18420e6c0a48b8297332adc5608b818a962f4c61b88990eea1e14559860f0c2a2af42508ab516e313b429d4b53957e) (ReplayFast.packedGroup 6 0xedc1da888721fe225c793ca5b0c36295c2af861f0c421d0c4ea899112961dd48958b5d118e1d643aa874b14ba298c530870f0ce23c9c412512b8eea1e443c6878314be298453186770e063162894d10714b544862d88ad69eff17f47bf43b1876242648909122a24f40d444c5123a2462b62892d0fb0d49448e55b85f91a2d44861d891212131410e83190d70caa238c0ac9042a243442455a857b8bea345a1d8c57b07622b1288dc1810c322d721d8c57b156e15ec84c911b076228e288fc00f12190ec61c18fcf07612d4e007893c8763443c14d835106ae2a7450d905316a50a6e4d089e512b23d6444c861f0c42345c30083b1118e0a6c5ae510f92b6279c1d98ac106b242cc55c8855132616f459286e30dde1bdc50d855f1576443c55f511d8e221a9288dc57b222544663a78be4a0a3231c8288b5ca22f19c435451158f0a2c1a889c3f314dd414630f90d718a6180482886588af742642bd910915e9442e0bb86548af742641c18fcf221644242bd889905ce0ecc0bd83888af715ec14dc89705ce0ecc14d83868af728fc4d6896513e215ec19f8a748af715ec4718d170c0a181c1d888d6a2232bc451f89f312ce264c42a8b470dc61bbc37b85bb0abe2bac5778a21221f19bc86f8cbf18b203ac074899b0f4e003c01a510d8ab202dc2ba510ba2164262316c62d18d1442e1f98a75221317f468b50d78c3e435a23fc8e308fe2d72883c5b71861426684c8a66a20b298c3bd8a5ea20729843bc8a62a20319bc35250ff87e6293a87ec70518b111fe46b847f1189426684c8af2a1f719bc3388aeb21ef1e1457650f58e221fd2875caef0ef22bb284ccac314962c7c8759099145943c61f18f0ca13343d484c8b1a8aaf428468785570ab2231284cc87d213243a487881e115fe43dc60b50f988fa1a9a87bc87d0e1e1bf458b8c4b161143d62dc8c84a1e7071c13950eb949643ac1ac8b1b21df0cec64e50eb90fa292c7108b1b21d62abc1f189cb15fe43bc878cc3715a943be2e1886515021bf44dd8b08a1d738848758b1aa1db2a04608c3331132035460850eb90fa414c56a861b113243a61f98a809e1b0eb478650e78b8a383a872c55315ad438e55883e11505438630d90c2a1bf170425285a2a1bb02140448236a1b70a6414f822e88ff155c23f8570a1b317042d050d798a6194286ac1990ca9434e33b873aa1a316fc72950cf8ef62a9a866caa90ef22aaa750c37514290ec61d881dd1d41432e2e28e52a19316fc26b50c78e1e219a862c67f04ce1cea861c5530b0943060c48458a17f00440068036a17319bc3ae90b8a17b19c43b286a8a17719bc85cc6fb0d4942de2a087cca16b362c50150b383c23a82858cd8b162942be2988eaaa15b16dc81f8854a1571e6c36b50a98ef23a02853caa3137629d2852c6fd0e1e428e575877b15dd42862ff85fb118d427e1ac8e208adb205c2b6868ea13b06fc10f509b8ef63a0284cc2e706ae373a84bc0bd1b5142562f985551a1d414e2e190529a1f16e46875093a07e214a848c9f9136a2e2a847c1a5020942361ac8852a1171a9c351828f03f9422616189b6a10f08346aa5085950626ec55850838fe6420629e8650a0ff2144587507d8aee0c2c23e81d319c941ee2a98582a0f3322455150778e1e1a9283ac37510dd41ce19f8ba6a0e30fcc199506f8cde1bf436b506d8cde1a8a835c3f707ea2e2a834c70310cd419e7ef8a80a0cb04c45bf50638116021c32c50618cc2207282fcae91596184456d488391062b924f7c9ef002200340078902800b12140028918a0bb197c3308abb0f5a2af282dcac5108a2aca82cc845158d415e5808845159541567ef8a76a0a70dd44345051834e413e46588faa09b17ec825c4830ae1412652c861114ad411e55b8ab50c222aca822cacf0f5a2b32821c8f9034d4106820835f06aa28c2820ca3706b2294a81fd03f069a0d64527503f94620d0c519503d86b221524e5c3ad139540ee43e887b151540e643e8fe4a06b40d481b8ad90c4a2b2281bc6150c362b1a81acaf515ae18445734fe59dea3f92819c2630e7940c657885f515c540be31e863f002140b6295853509a940ae7fd84750b4540a61f083af0849409e51b86f3155540961388efea047150429f8b8aa0433574566501f8982131c3fb501d81ba162280dd01b14660d8c50a501b869e0d34508501988d617b280bca7b0e9229da80ac851107621045415013831e0532808cb010dea2932807c2af05660742806c21d0dc1402e1388f9b0e7540267cd8738a00f01fc29890058e8226fc13950038e0a1b5a800c87710e62a4a7ffc83f10a13ff629a853108f53fee01c80350b453fe60c980f29fef14d42574ff590ea21cc56f4d558cca210c6aa4ff395da17d456f4ff19fca3bd47ef884314f13fbe1f183f314d93bd644c8fdf1de93f9e7f38fed96261d245804feb9fbe29f46c58a7a9fd3063c0a54fe796263f845804d039d5e340a7f2ca85122229aa7f1c93912263f8633086889f7f3efc586874915f53b7e0138ede9fbf211c7194fdd960229345858a830cbe212c6a44fdb8a721f0c7ecc07b0c913f5e013802506493f5633f864585ee2092320c64500fa19027e9c07900ea19227e8c7e10fd21ce27e7c87710e22a6a7e6c67d10493e9e40985849f2b3e9c7ca4fcb832603d27e4c6790dad)) (q (ReplayFast.packedGroup 6 0x372c43383771b9224326e5c00b0012001c38e8dcb121947864ad85fd23c225ac3a791e6a3d3016402b82f506de0f647c251e7906247961dd8890a3c7120c2408b7ea39721342d580dd034a472a8eec967000e002400589630716255c4ad88310bfa47728f0c8210052009c8efc7150d4d477641080290016002400380271846241c17a89371be60eec438889113061d0c45886a900321d3c4b5438b92b6001c004800b12c620c44b385fd104200a4013838b116622dc4c1801910e2221c8eac7430e9e1aa44b5438b92b6001c004800b12c6259c8ea83ab071625342fe883105ea254c8edc87711150e2e4b3895b000e0024005896323aa0eac4a7895f06020bfc1c9838b23ba260c45591db0c1e0dd48ec8930a3bb20c42fe8cfea3b7253c411895b12ce257c01280230016016c00388ab1152183c7e5853923b2251c09081ad0102190c3da8d50a3ab253c4af80250046002c004800723b624dc17f91d51306100c45588a90c1e3f2c29c91d9128e0dd40908455035a0aa404051db86d23e128eac95f0c36253c004800706020bfc8ec894706ea475407a81850802115a8ecc5ab23af154c5cb51d58c3617f42d5802500460dd486a8120a3a7208c0d98183238217a28e8c7af2009473e5cb8930a39b063420651cb868e0b8c0058009000e040419980bd07c2253417a8906a3930d1c8e3c84d175947160c388aaa38704848e0c189036546fe1b78c9ca073186c81c51bd904e0d8c6164b658eee2d928ddc75b077a22428dcc7650ec6018a8dbc20d0cce0cd407088c8a36b21242c351b38e36135a8d8c4730a5212ba8d7c493092a2d7a6ffc0dd1bfd33062a985af198146b623484aea3570e8c14183a89f3337e41d382ad1f3146a60fc86a4a34f20bc1dd835103c246828d2c6f31fc145d641b9174a3470efc0cf842ca3431a2c8cfc819060d46760fc87650ec60c84192816b00c5466e43b8b8d151942ae4f9800f001a2512331c66305d220725bec1db16f9247633b90aa892f197c37288430ef61af4438877b108622542918031112e466c0c086e50cbe1d3c41791730f9a238c4668923123a1a24291846109f6125c30d8542a3370a7477d519990720ecc184519786ce31f28cac63d0f6e22ba8c9c8b320a546460c580ee9eb319e433d893881733d6440a80b8a31f1c648c6c04109a52e263328b88a00b2084802518b801e004401a46298c5231a2859c359216546263cd86d8a30f035486151858aaa17328c1c2d70ff146063788a40a2ff16ec642517d8e9e1f5a8bdc77b22e545e61a98d08a2ef154c51c48ed87e6312a318c8ed0c6145d60f08d82a0ab21f482a5173811602243ea5171806200b42c34dc591c6233c01e4233846e08cc14b82c68ea3120c3a88dc4a2df19845dc509f8cde427a8a9c35906a22ab287fc3ad1b8d330605e8576870b0e148a98a5b22ba43fc66088b714a6308c2fe8a54a2d71c0c435516986ba3c9a660d15d22a629a443e89d51322252c52d8a631982188430f916b22d245b63c18896a2d7187c310887d13aa26444a583f522d3238c8b3d16322ca235c3008755110d459630183b7111533068a98cc114d1458e1da91618eae222207cd0c301f235da87fd15d22a629a452d90ff1982186c52b8a6522c228c437a86ef14ba297c337909f0eea2d0a660d0ff198145865328a5b1bba29528afc5b714a945768a98a66a2b71bf4352515986ba06942155157841a3112104c66904121afa89cd1390e7545568208852a2a70a6c8a98af522122b128a9c29b163d454646988daa29f43b4517513b8ca205e432d51258a8214043e650998aaa15c214dc38521320a6c51f8af3227622dc551887d07c6225c1a883b311121d0c4e58be915d2074c3879124a2770a6c84c8af310fa2bbc89d88970ef22bb43bd8aeb0cee1dd41d9887d11121d0c3a78ae90e76429489c513b85360fcc53a50ed8b8a325214dd0ed053644ea8a5c35322590a6e876914b221221f4537833f0535453638a86a4a2970fcc68b91498bfa29ba8a3c55d0b05408e0459022a28b1bf443550eda1da292a8a0c127025205940d950eda13221f4173838522822abc1f183511e1a28b48a186150c362b9456a855f0b8643b28a1c3e319814506623861b15aa22dc58b887d21d2225c3ba87790ef62c44584867720cf1c2462c4c4790fa419a24cc5c5188d119e23384989deb21f477a513f8abe2d9e2df8b66a27b197440e51238a52153a887cfe90bd923ee47d85e6a13342648878ac122122bc2888c75d0d45443e84c83b3221e28fc1ac90b315d2448c8888ab6a21f426488783592277442451c510fa132443c8838a38a21f4264883857b221e2ad289cc9b30d4944de2ff80bf1aed44d6587866115f9413e32a865102ea069c2a0904ea267035419951318cfe2092657c207195d42b60c780b091f7063c2f648dd834e237447d40cb82be02840655099a1322bca84fc6ff18b1426684c8a49215a28e284ccac3213e2c6a1d8c08b010e196a1c2c3b121320e0c7e78a69070a2952897c75b134d41c617690709e4f0f8c89643859e4e29642aa8a5b0c2a17f444c888b070a1732894c34b149d3c9e52d9129149e0fcc53285fd112e22644458887076a0edc7935129a07e44a2896c3af1d0544a687f9129113144ae4eb800d0022003c49b512994b644a453285fd1116) (q (ReplayFast.packedGroup 6 0xe2c19d83431fae2532771c00b0012001c4b1884b0cca0e2c012802710e648944bd8ee310662534913c3690649489642588271039485e0058009000e0bb490b8403120d3e364b9800b0012001c00c88050aa2258c7c68e22a447100c45552219206156c4af52178716002c004800705da0b94483894d23ab0f1c1d0517f910e3e360058009000e17c42f38fa09dbf0aa416e4ecb87be183c4574ca990fa0fdc7c64beb905635da27ec4fb09fa363a3eec98f0c6a240a1c5c00b0012001c1c5893d12c62fac48382f5126e253c42083430fb92fae43b896717d6002c0048007071624f44138c65110d1f760058009000e1f7400c838b127a20840148027169a25ac35386e312b620ac4294beb8016002400387dd00322084014802723a91f764b38beb19521f74910800b0012001c1c5893d11763b7c90b885106763b2a76fc00b0012001c1c5893d0b6e262a5f5c00b0012001c1c5893d0fba22d44ab894f0692258c4b38ca917d538e6137873a98cb002c00480070bfa262a5f5d10713151f760058009000e0e2c49e8c650fb903f60cc80d5004a008c2d480fd0246251a3eec7dd17d60cec910800b0012001c1c5893d1042214c90b86e31dbe25ac4ad86e70b5a25bc87e898e8fbb2fac19d800b0012001c1c5893d0fba260c41d917f242d379e43e8e388fbb2fac19d922100160024003838b127a208401480270f4624ac41e87dd0d52379c4b547dd8016001c00487a312560e2c49e883d244220843ec87dd1dbe25ac37388570052008c2d484d6a443002c0048007071624f490fc82712c545fe8bf895aa43b1e6c87e521780160024003838b127a208442a885910521b8c76f896a97d70024005800713162fac654c00b0012001c1c5893d18cb21044bf4beba42e32a400480070016319449b838b127a4864765800b0012001c1c58beb1279486e30685e69b53008c0138da89d97002c0048007071624f44108023004e1b8c76f896b0dea3b2a90cc34312fd32a60058009000e319449b895719520eec4b151f5905a329a8e2c195031e0e92654c009000e002c632893712ae0e2c49e8355105a0b8c6548d09126132a600480070016319449b89571952260c90b838b127a0d544168057004a008c8fa9219131e486c09091c1238a06ca90dc59501d64854453521980160024003838b185a24f28fac057004a008c8fa521780160024003838b127a45fe2db89669953002c0048007071624f41aa882d107645fc4a3897f00160024003838b127a20ec1f48ca9004a008c0958199084d484e4158f85869224b2632c00b0012001c632898a9d9725246d4c2d904b931960058009000e0e2c49e8da913060bd44a9887d1f0a258c1d5882718c9385e2fe89669b5336a40058009000e0e2c49e894f1f0a0eac02b80250046385c765863d0c7e259c04087ab115210144ab91c106923a0c4a381210b2a4832765ce17129e002c0048007071624f441188211156229c3ba87a30f561ea43ce892b010225cc0c886650b42169c24884bd1dbe25ac3738eca9c2f36a40058009000e0e2c49e894f10820b8c012802312be385c45588a70f561ea40408407030e06444ab812106922eb44984e1792be36a44a78f8500ae009401180071f96385c90989470242470421888a9242b1eac3d48080a427002c0048007071624f442082e301ba0d3c1994e178c1e257c0058009000e0e2c49e8025004618ec0c48fa51206048470b4da9929e0bd44a9800b0012001c1c5893d07be0fcc4c188a91156258c3d187ab0f521e74413892b010225cc31f863b0cca257c481855b1a810e2e6d4894d07163e141d582f512a6256c0058009000e258c418887718cb479c4b3438b871616fc63252118dae3b3e36e87a7043d31966d4894d129e0bd44a9836912ae0f840058009000e0db4486833b242231944bb87031d9e24aa632c00b000e00246d4894d06de24c44b3836912ae06944a782f512a60f841b6890d06763192908c38b10ca36a44a6894f05ea254c1b4895707c2002c004800706da24341b7893106760b8c41192111162258c4c18fcf1823211c608521192ce002c00480070032483e16191589b53002c00480071b52258a906c057004a008c095812701d606ca905c25904ba0a9416f430f83c20c3a904c20d10961afa903c37710d14816161822e9b53256c41c800b0012001c6d486e30e2a1c84384871b12d62434495801903c24462901c8711bf948063bd87cea3f747ec00c4da9871636a419d8dd49b53208476f896b0716256c41c82e30016002400385bf10d636a405e9201128d36a64ad883905c6002c00480071b52256c41c82e306e6255c1dd8308a4030dd41bb8957121a47fe1dd8dc89b5336a448649c78586271a8fec70912dd47ee24b892a96cb19945b251f98aa647de2d78b96a343078437991a0a3eb04ac0938185036547ce0058009000e1b8c37e87030e1625ac00c9175121947c6014802300b6134c89184d6a3df17140914e179c2e24c28f6c7090db10e2e1c5805700b618328f5c8b3130d47a620188b31155479e2fe888aa3c31d3c00c51dd8bfa002c00480070e3a3a3c00c51cb9062372e2fe8c228717256c00380090016258c418896712be20840148027129e0e2c4ab91dd2396251c8f48937067a0eec8f089771b9625ac38786a69b970b8c0058009000e) (ReplayFast.packedGroup 6 0x262a2ccc7070db1163602d8957129e16344c18f33067a166402d8957129e16344c183e9108e015c0d98f33128e0b9419e8025004644cc09145999072211c4a3800b0012001c2d485c310aa24f22c6cf33128e016c003800b0012253c4ab833d0b1a16a42e18cbd127916361c58f33128e016c02b81b3244e1634412863d0102001c00580090c6a404c4a7830112ae0094011920d024603542ce895b10721664420884b12f625bc1bb866f121a25ac4b989cb12a525ce1c5805900ae10243eec3dd07451666003800b0012489c31a89670fba20e431e808100ae404c4a7805b12ae0e2c2cc8d4d120e102491883a912e61a0415782ab0dbe1b8c8f98ddd12793536172833d1a991666003800b0012489c31a8903129e0b9491c458d804a008c2c68599024548e60058009000e19743378671125625cc425887f1039489e02d805703663ccc4a3894f12ae0c0402c800b0012001c4b183dd244e48e42d485c31c1624f291ccf33128e0094011812301aa016c4ab8967129e0b9419e895b0bfa37cc4048332a46f17f46f9522780b6255c4a7838b00b2002c004800707be0f8448383a1244e22ba91ac26f0e8148ce15a8414a46309bc20483a8929317e473b43e7909a0b9419e83e701c60cca115c2b9040e008c01386e30456095c4a44d25867a0f846925227855e02043d98274a4431de473651fd929e21342be82e500b6255c19e838b0016002400380d501ea062c199819107c20e8c48351fb8e1621aa8f8c4811191477643a8df29e67253c172805b12ae0cf40058009000e258c4c58da9877620cc684431f855e0ea202dc0070012002c02d8962861f02f4187405b8012001c005898b1e6625ec02d8983063e002c00380090b5236a44b591dd126216e44b350438e1247ea6d4c0290046009c38a9042863f259c00480070016009c799897b063e24c44a78da912d6016c4c18029004624fc4c787150b7e410e35584d710ca1fac8f8493f8c36476218fcda912d60024003800b004e0c7c799897b1e7a24dc419805b130621c44a78847083224fc07b89670bfa47f42e1895f0aa6186c7b38c3707f2410c2ba51fd9e6625ec1ba8007004a008c093812b035a3d0c07a4da99e6625ec02d89831b52251c8eec3750016002400385c51c2e00648f8849723f9385e45b871b10dd36a64a78009000e002c013831f1e6625ec79e893700b6260c910896f1b5247744864da9906621c40058009000e0dcc3858da900321d3c70b8886a44b20cc4445221892e25dc8ee894906e61c746d451dd817a20cc5f34f33863e0e2c01280271e6625341e38326a2ff087c36c5161843e1b82799c94f00b6260c799800b0012001c486917f12d600a401391610dc61bbc913517f8dea45861a1882d108e214a0bfc84707f60ccc0bf88989f6f02640994f339e6631947db513d87824582632cc6512cd3ede799805b1306253c4b3913d22fe16f44a3871f1f6d45fe1a18847186144f64388343105a211c0058009000e00645a6896b0052009c38c8df70d553ede1b88da89e67002c004800712c53b8e41c9094863f001c004800b063e258a673c605110d0c7e4a9800b0012001c4b3831f126e319468b431f80b6260c4a78847071600940058009000e009c7998325127a0cec1b388271f6e24c202dc94f071600940058009000e009c02d831f12c6339c1ef88a30806101420380811dc62534885c325085e0c9a771c0070016002431c89030c7a257c2ad884d0a6a254c43b82ed10663b8c8858939227a401a885c2ed103a0cc432e8665040e1b844b74fa58686441a673c0070012002c4b1805b129e3e9449e8841244a209c88588b519ce0062885c05b11513e9645988a89dc73b8c4b3431f80b60c7c4a74ee386760d0c19f897b1292219c7bc895b23ba25aa18fc8a70012001c005831f126e22cc45a8963127a00644198841244a339e6738852921f1874885431f871600940138325064e488421788ac80b7253c771831f00b6002c004800722fe24f44878fa51082002c0048007244a48be6188962921f2534203863f244222aa1e2c8cb121e0f12910c38b004a009c1928d3988860c9a02dc94f001600240038ee3063e45fc49e8841080e01f402d8343105a48844c7863f115622d400c854f10a600a401186e30dd634e44b7522180160024003894f1dc60c7c8bf893d00f6008c01392210dc6339c4bb87a312560894377894905b2095a673c6e30052009c37886eb19cd489e672896ea4430024005800722fe24f42be8fa5105a0d0c4208856a42f18ec2f3517f880e002c0048007116622ac307863f032606244b3895f22fe26ac49851758de645d28bfc02500460dd40904f8d817a4662799c38b004a009c913431f929e3b8c7998551100a204c203807b00fa0e2c0058009000e22ac45a896300323e3449582250f7e0c7c643896a9f1b002c02d87ad12e613cc3a3917e9e67002c00480070c7618fc910431f901a20140058009000e22cc49e922912920c7c7998936863f0e2c0128023004e0d9418f844704a53b8e4a7921700fe1eac15787b50f723b8c005805b09e63e340058009000e1f744c5522d81ba24c2915c55110491f760058009000e15542a987dca453212c1a68ca2a42f253c02c800901021ea429c85330f6e1ecc13a8f8d1dc7002c0048007125625cc90b8ee2a44b))))) (q (q (q (ReplayFast.packedGroup 6 0x27cc43489f70e9e3ab44eb836906da0dbc4f189d3139e0b0c947877511520f7c8ac4ead93ee282c43286e31bd61d3c417865d1d59344e048808f1a254a3e4fb836906da278c77c89d2a51b116c20183daa5173dbc10f4ba181562e8268ac8270b6215f468a9289811e02340379287825604a404f80f4a50b13548d684d6a50712bc23a84710e714a063b1848b0e7214dc23d527f85b21fd22bfc84d103615fa93ec8431cd949ee00a80cca4f309c439f5271864a0c840b59270a4ef0bd41909275879a0f3c031527385ee19d419283210d4a1a9c0b5851324e30a4403150db8dc627ec33886a50d4e1d748ce8b0505ee0be424490daa4df233449a526d8de240525cec67f0e520a3c5ce8efea4d710243da88aea4d31c2c601526786da0dbc021526580861342931c3691d42367452752618cea1aa292fc5670aca25fa92ec51502de018a8cfd19f0d1d496e383925984361b62897c82f225d495e45b925708ae06ac0315257916e0b5c22a5255893e1b72929c63f24a3101c455524f8f721014454524d9166307a925c9db001e0034008897ea49319cc33a897ea48f209c445864b8c96109a76bcaaf15323b5c540524585f219dc17b8f7505ea4014284846b08e21b5c370821f1c761c1c3b95243939e003c008800d12614906172884d106e370a91fc2e5067a0cc291ec1a30bfe19528d8c4d72362134a067c0a5019d467e401919ea4771ddc53052399462297c5278a53137629428c5c325014a3b9a8a3c2c1171511862309146800f001c8c551b9800e46e28cec007233942fe00390bea017001c8055025800e409203bc00700ed3f4e0038fd2a013001c8044075800e01d201ac007006901e60038078806f001c01b4ffb800e3fea01cc00700713dd60038f74a057001c815476d800e1db277fc0071dfd3e6e0038f9a9dcf001c7734be1800e2f82031c00700c52e7e0038b9e8aaf26140418943077302f40d281db0772041c2ab88d1007d48be4118dbd0bd9489e0b7816307491b6e43d86daa42b1414278520d85120b7a86dc007104200dc01c86e30dd6436a8fec161029547be37b86f1121a07e448950e1850209ca86dc6dd1255404e420834d10a93f5e1a18cb29ccf0d947334f338cee1eb43704f2b86762162754c323064e0db40ff4e838c3619425bec48309022df25bfc5870a4616124d3cbe5134e2dfa70ac20b21b61afa5bfc1d716fd0c2e172897e83b7076c174830a820303740804d378e3a21ba656c6770f6238e2632c7ad1151150e1618ef91d2626dc28f8542985b18946c543b98772078c18242bf8be237ca07fc0ff0855077e15f81df045d272e41b89ca985720f442a4983892e00624bdc45708a61fc445c496f8ab625ba4bbc5fd1d1d25be312858492d7069408049678bfa3ba24adc5fd12b5257e38484d092b736a440d8d0e92af21ec615494f8ab63aa24a6c8b310cd251e2fe8d8e925b211487047dd8bfa39da1c5c5530b0d0a762f382978a721ce20bcc7b30c7222ba0bbc17702f222620dec2a705bd06ee1d9888881fb22bc3f088aa80b716b4616405990860e12014c2c30dda1f3a013c8771111008e1aa8b4f0031002614e8008801706f40dd830680130a5c212400780160024003894f0fba00a42d48023127a210491740258cb614742a240238fba008c4a6805b12ae0e2c012800b0012001c0138325064e0db41b783ab121a24c402c8019058634dc4b3405980b2260c02d8957129e0fa400580070012008c4a6838b004a009c192836f12620c9c1d587dd01f90166014838b004a009c011894d064a218402d8957129e01640058009000e24b41ef83e1120e22a476388ab242a1e7413a818f075124b600580070012008c4a6838b004a009c192836f12620c9c1d587dd00b6255c07ece8312cd02064268f2a8053253c01488411096211c4bd896f130602044bb88b118a90206014894f108225ec003800b0012008c4a6838b004a009c192836d121a0dbc4988967064e0eac02d908912ad00a600380090016008c4a6802912c6201c40a838b004a009c1938c651a3100a6011894d00b6255c4a7838b005200940058009000e009c07e83df07c20fa44838983064e0eac4b18c6512b620c44458891010221cc3a1896b222e24e2040c3ab0716002c0048007111622447098d0d10ea1d0c4bb893912061e74457863b0c720204918826f0bc61cf207ec0fd0fbb008c4a6838b06763f5a115c8310bf2385207ec023129a016c4ab838b004a002c0048007004e03f44bd8325064e259c1b783ab1d0624c207ec94f06660cc4011894d00b6255c1c58025004e0c9c1d58427084a03f411588588b1b15542fc857480af0b9419e8cac8047016c1808007001600248098907125a1f747998947004a008c8f7858d12be0c0402d805900ae0f748fe47dd8716016402b81b3030e060c3ee51f387720774183427b87720c1c13d8424925b253c2c6895f109a259c0058009000e24f42d8805b12ae20b4496501380160024003898b12ce002c00480072212258a692c8771be524b619e88548b1b3ccc4a3805b12ae253c19e800b0012001c4ad88390b1a16a42e1892d127925ce3ce88be8b1b016c79989470b1a03ac4ab894f06020094011800b0012001c0918199030e060c69289070716016402b87dc92a721ec30a89108b1b002c00480070b1a) (ReplayFast.packedGroup 6 0x4aae41292a98ace15944804b79908e0fa45bc52a78122023412e81bf04b54a9612e825b037e080a951ce0d0eea155c50189db108e4a861a49288a53f01bc028929f002609c40a5529f80e2014c480814904e54a2641489f30106214c42a86e70b6227ec87e89ea9a4334840e84e0d93b6211c1f4889710e2282a5bcc83713ce0244046833d05ca48fc103825704b6074c1bb8dcf139d155e4ed88470aae2de450345579c1a155c4e783770b86310473345579c1a279c4ed834713e616e441a82270aae1c842df8c0313ad38364f389db13e627ac30d85530b5638341bb85c525114a76385822504a52eb64238baca537209c428529987760b94184529783022ec2949c27323b71f0c39d5147913242d60be85849ce720c41df8e718c0e222a735c8711131399e047808d00a204ac094809f01a1398615e91469cab1d5c16087ce9ca720c46c74e518dfa219a70cc415038e0ea26fac565104936b61a382e51a752e562b38b949b57159c2b280cd120236460f983269adb21dc1d788889acb208c2b18525819a0c9a28ec51d0a4a1f3269dc3e91759345627785e6985711b44124bcb905221523e2c19b0ca91b466ae8a0688eb11d42574083941636f4041442382920e9a041c083140e27cc21185438b6e279a211c9e70da202cc2a18083140e209c40f807100de01cc02a84230ce219cc27985e70b1a27ba211c42313e617f436880b30106281c4138055252a37d42ba880d16451b464f98083140e209c41089e70bfa1b444e787c506760d6c1b089d713c60c8c1e383ab23b6277a3e2c083140e27cc4f385b7187e276a368c08f084627cc4f38083140e16dc413808d0256048c19d86d1179630ac4fd46d1884627cc0418a0701d234544f544238b52108c33a8083140e19bc4fd883d104e2154048808d00e2276c112834d06920d0c4e989e31cce275a367c1f90e320972211c5a90106281c4fb84230cee39ca069c11f01a51a663a78a0288471a644fb8083140e209c32e89ff0846364a34cc9f70106281c0498091011a014c37186f10dce1bd450189fb13a619dc33d8d651b2233a43fb86d104b6095c10183651175150e0418a07104e1974037807300aa1f1450788710a861a644fb86cf0cee27fc21187490d161bd44e98649252a34ea367c083140e1f1450788710a8616a434c8e7313ed1a660418a07141e20ec30788950cde19c472a45438106281c3e28a0f1076183c6b689ff216a35b43e28093012201c403986cf13ee19bc38886990a851b3e4f98d6d0106281c3e28a0f1076014c02a86830ee2250c0418a070126024404686e30dce1fdc26a86cf13f535b63e28a0f13e619dc4fd867113ee020c50386e71076250e6ee89e68f8b014c02a87c50e8636446d586990ee219f46d68e191ada250a70cc093011a01cc02a84af252a133a6d6c7c51b2236ac4fd86990106281c4fb86e71cc11a66049808d0ce61c4434c84d109ae164c7fb4dab80a601543b786710ee5364602980550cee19bc3b84d658cee19bc69747c59aca280c3e2870513f61b8c4f989e7010639c45034d89924a15126b2c9e71aca17f44f94d6d80e201bc039863513de17d44f94d658106281c4138e2313fe19c470c894299c3209c67049438cfa19fc4808083140e209c410881f00e201bc0398887112221d443b83ab13de277c0a48e6b0bd91f1604980910fee227c3fe4083903e024c046806f00e601546de8083128627dc33786710ce619d44ff84f3120216fc38a89e7095e27cc26886990f8a280c6b286430bda05244ef8881141617f46964d65928627dc337867113fe1c54049808d0ce601cc04185bf095e134434c87c5140636f440f89e713e60154279807100de179c4f7887f0be6282c696c7471d0d340e2fc8886934f20c46be49858f0a3a5a3e2c093012201c403987f70ffa22c43e24943930a250c50186830106024c0468055252a16fc38d8d02930b261437186830106024c0468055252a269c2df8d02934f1b8c4a18a030d0619dc4d386cf1ad9269e049809100a6015469649438d06020c0498091011a01544a186e30dca1bcc4fd89d31bb217144f589cf13ce4a5441a84d11b121b4c05e825b06da275a4a1c7c7128626144fd8a0b092e283c4f586830126023402a9295134e340e6d6847509a1269e04189e713e6154c2e289cf0b5236f440f807100de01cc42e8dab0c1e184445389ef0f7e1ccc2f34985810619dc4f388351ac9250e2df8082924f218442e825c8107020c4f346c98e9e1a22360c82f1a05150e3e287f68107024c04680551ca64a5404191b31405020e94980551ca64a544fb8d910126023426b84cf0dc6217c39086c9092211d44e989fb1ca2283c45989e3141627cc3608e930eee15044ff867f120202544e989f7106a208432e89850106250c34586891bc6075c24089d71192269c6788927077e03142a189cea52b11bc2474e518126023426b84cf0d92124472889faa527394c4fb874f14154a461f4889a9ca7394c4188a0a9ca719c43378d910126024403880731ca6280c458870f1416283c3e287f713e61d0c947c5fd1d29394e72989f29d5b05242f64e538ce227fc5058d678bfa388a360c65d0dda359c3604d9190ca1c545058d91141e312450189f7092e394c4fd4d9190ca3ab46c84e03812602443a187491c053ab643287151416)) (q (ReplayFast.packedGroup 6 0x360e2e180f49aaf250c2ab8a0f1416360c45888b31406278c3a78d569b07282c4a186d1139e155c5078d131aae278c1ba8da29aaf01cc038806f2256276c1718d5f0d06014c19e83bb1aae277c17d82031b0637244e94d8392861b444e78091011a01c41bb929d04b9355e6af8d6c9287281c6ab89429ab316c471649d7838207fa4a1c9d7140e250c4f94d2f84e21cea674c8151bd9275e4eb8a070aae283c34186e30dce1bc44fd8a031a5e22d43ce89db13c6210495049d7940e33a437186f113ad33a65038d5f0da2273c2ab8a0f0122023c5058d131b06356467483671c1135666ac89e297fb157c5fe4d599ab2150c42c4d8380e601c4037912b1a36357c6c14da38122023c0298051251a11726c1ccb313b5350e00980d093af275c5014d138aae283c3a78e03140533a61e38d1298571e745aac8b5124f100c45446d1924e280c2ab8a0f0da222c438d89d78aae283c341809301221fec3ce8ce88da3279c4f985b918561b444fd4927985627ec32f8a0b0e9e1b94417868908fa44640e987c70106024c0468b551a86278c45f8d83104a275c4e989270e42135a493c091011a249a4ebc1e113ae0bd44ed89bb13bd360e61589fb0dca282c3a7882f2232197c3448b550f8e350c45f8d8300e6368c6ecc473095d368e61589fb0dca282c3a7882f2232197c3448b550f8e350c45f8d8313d6278c23e81d301260234038806f00e6397c8958de313a6376410384d1109211f432f885d1b45397e4248091011a397c4e9836d04ba094c42e82071b47368c3614e5f93e60694049808d05860d7472f885f09a1397e41183211c1b0eac2164d8388fa074c07b8083012602342df84cf09ae127442f872113a607844eb8d47104a158c7734d4396aa30ac4fd8a0b0dca20bc4f98557141e22cc6a14b55985627ec50586e5105e27cc5aa8d43940e16f472f4b55985627ec32f8a0b0e9e1b9441786892232074c038806f00e62d548958de31b06274a5aacc2b13f6197c505874f0dca20bc344847d2232024c0468c6113a644bc0eb8d4313b6212c1068e0d16aa133a706c47d185627ec049808d0b5216fc43189eb09a2279c06e84910aa646d26a1c82f13e621a42d485bf13d6279c24184810bfa350c6bb4c6186da3182704c45d13be0eac0134d8398c2360c6ecc091011a1c8412b4d8388fa30ac049808d00e201cc1128247002e21942df84af09a135d60098d749ac716f46ae4c2b93e630ac5038d630e1a1c144e98a0306c6354a6bac1bf1dcd35ce2b185611201358e6158a070aae283c07b868313e635d475e87a31ae530ae2ab8a0f1856358c70489da98570b8c38486830106024c04680551c1a1344615848e9ac737644f58d6313b6360c6954faf802e123a706c9e71bb227ac2a989f30b72276c6c180dd1c193af60418093011a015436b8c59093e171c24784d69cbb0b9419a4799a4de1e626b9cd531405358e4ed8d630aae283c7048083040e2f2c50189f301ba27ac4f38dd90b7235cc5034d638aae283c7048d629c1b1244252858713d538261a3834b069e278c4e9924d140d358e6c1820713e6279c2dc8e091ac6281a704c9e70106376438489eb0dba154c6994d83909a210472e89ea9ac7020c2ab8a0f1796280c4f98d538b7a35ca668c6f11052360a5e5c7a319a1155e039807100de2f2c8958e09140e20ec4f98faf139e250c5e58e09140e155c4f1868300a61b8c37a89d306e23af46b14bcb93ce382450389f30b6e20a441d8a0b0bfa0154028860d0aae278c048808f17960f1c6a98e09140e27cc41d887100e201bc03983df168630dc44c877513d6183c30a89ef0abe17a41cd8e09140e20a40418e951cfa1d0c39d89fe9797282c4f98e09140e20a443885fd0aae278c4498091011e01c4037841717960cec68c8452979727cc7048a070b6e20ec5e54d539aa6114a704c9e713e620d470489fb141638349474e099416382442188350aae278c038806f00e6125c50188b725460cec1b4837306ea44ac4ed89d3139e0b9484b52a390e2024404788d908b538262ab89e3012602443ba877b140622dc704529f90e225da944c8450c3641ea2a1c54313e52346468803c9d7b4a9c1014e5d9bb2281a727c65f0d7d256e1a9895a9c1b1d3c50187031c9d24b62d5892c9b7b0d7c3b84ca7906e0e125bcc8470cbe1ba45e147719052329a2abc9db07d2106444980930122282c43887710aae1d3c5bc8a028aaf1dc450588710aae274c4ed884707d210646de89ff1b82280c44b8893012602443ba87850fee1fe44fd8703117537063bc8ef89b7b01bc038807313e6276c505895313de1dc4438855713a6020c7068a031b7a3be43ba8dc10e7613bc94f8c93122227ac3078ebc9c1b276c505877110e20fa420c8893012602445bcce0d0fee1fe438d88ba8ee3282c43889db0aae274c1a2884707d21a0c02980550ee61dc47068b792512281a5bcc9db0e863d144eb83e910e238340378071105e224c20c841501260244704806f00e201cc4f9874312a627bc4388b7905ee22241d583af1e72277a706c8471c952de695487db16f236f40418051002a13bc2f387410bda3a347f44b79810639722abc9db0d0627cc041809301220234038806f00a601cc02a8557140638343ba92a3140e1c743fb877116f2275c1b6825b254e0894922895313de) (q (ReplayFast.packedGroup 6 0x1eec03f87bc8c13182402f860aa0a321c4828504fa0c6413a886c351234143ce4498384a1c31d3c3e750bf90e634b25bec82f0d91007e00f8b7ca16700c48d7509785ce466281cc845207103e62d780f88537224c14d4e3590f238d27f5c87d1fd5137626e92809a77211469d4f8d85ce3e32848c8292165330641c8cc0a0570d648fa48dd810e23727d3c84d1f4d40764b690909def21f477b4c99908e326274ec84d1d393e964208fa49b530d4c6d4500d906644f27ebc82d1fad401e41791189fbf0d448f94663906e198a7acc87722c9373e41791ba8ea31bcc3a84d4790ee458a2dac5b5237915b641a856c9a1f20e46874d1b8a72401a66cc84d203932f640f902a98af1ba48974beb905e39f2505c78524f9281e3d3925a940716b45f54957908a255a2c6c8310b1925be422896e80b720ac02d41db906e076a314c87b0c5127ee41c910c93ef19ec80649f390fa3f7a4f5c67f24f1279e15590f293c7070487049db814e46424e9c6771eb114a6269852909ad273e028800f001a004449546cf8e9e35b22a1c3511e31024e028800f001a00444c3408d99b201ca041c0510f6e2f7c03886dc80e701440068011001e3dd2038c05118ad01be00790be80a72b0c58f892d15a90146049841900e601c4037808d2256014c4fb80510e2a1c6438886ff140e41045018c6313f50146505809300e601c4037808d2256014c4fb808300a220cc1dd87430d4a074c6f489da812701cc038806f011a44ac2a18093139e0d044ed40938a860cec02989f7012643b4503454380e601c4037808d2256014c4fb8093140e279c41c871513c6020c2a1837513b6273c1728a0b00a21d0c35281d31b9d150e04989eb140d024e4f3807300e201bc046912b1a36276c4f985b700e601c4037808d197a44aa048c5b710b102360498a070a8602346a389d2811b150c19d805313ee024404686ce9a8f0d344ed49eb80a627dc38a8a0b1e86351c4f5507585da0cd26d9c3f3188935ce0d281008a87279c4ed8093140e21042a18b4a9a8f36cc4f3409380a627dc38a89e7012627ac6d98a0a8127014c4fb8715012602342df84d70912351c0418a0b00a21d0c35281f31ae620922a1c05313ee27cc2a18a0713ce16ac2dc89eb139e0dbc7a14db380a627dc4f9808300a220c42fe87431b6540f600981f31dcd3af641983bb1bd30cf46f44e5f87d2381e106923e9c070bec4124db98c2a17d43284dab8e962e2a6d1c47709e1360e416903c8b13186c2c44d119072373a507c01502950e76418928e811f1c3c5f9405590e2324a028ca0f13e6023c02a89e7106217f4028805313ee020c038806f00e6221c7b28891101227bc1d5839d1a22281c1b78dab1049344688389f2873b014c4fb80830739283e4f9808f00aa279c41885fd00a627dc041807100de01cc19d8f65112227bc1d5839d864207cc955408f93ce20c44f985fd00e201bc039912b011e380c1ce833b13ce20c44f985fd1d2a283c4598da2873b01cc038806f2256346c503408f811e20244f388311afa27ca047c9e713e6023c2dc85ab1b7227aa047cd83140e01cc038806f225601544f3883113e617f40418e0713d634446bb8ee9139e02cc23e8e5f104a01cc038806f2256279c4188567073a014c4fb8083011e0234037837513c6276c07a83bb05ca048c18388631ccf074c3534e5f93d6014c4fb89f30106023c046807100de01cc4f78e2d01aa0484091837710c6422c704c5691049381e039807100de44ac02a89e7106227cc2fe80831b7248ac6874db99b06281c039807100de44ac4f3883113e617f44e785c31c12399a6c1c9e713e620c42fe888713e6279c404910680ab279c4f9807100de01cc02a8a070b6e360c8958dc913b5360e4f389f3106217f46c149df90ee06ea02ac9e7106227cc2fe807100de01cc02a82fd05f2277c703912a80ab279c41889f30bfa01546c1c2f513be27fe43b888692030ebc4e3405580aa279c038806f00e644ac6dc8901139e02f44f985b90bfa014c4fb80830ae611f48ef490180e601c4037912b13ce20c44f985fd1c060dd41cec05101a2023c046806f13fd01564f3883113e617f402a80510c1a014c4fb87171cbe24041ce888693ff399c6c18120873b01cc038806f104627cc02989f7010621c4439887510ee283c4ff89ef13be13bc91785e713b60e7430786350e8227ac44f91d91e360ddc4e74e5f80a627dc048808d03da072412b4deb8c3e31a26e4c343187d06ee41981ba9abf0ddc4354d57904e221a689c3e9247d250e0e4821e8da30724412457f8afe2e5a34cc77b1d2d155e45b907480a7250c6e486d1139e397c1b7886b1bd6397c4a18557141e344c45989e31162280c6e486d1139e0dbc43586e3011e0234094868300a601543b986991aae357c041809300e63be43ba870913f6197c3bb868913fe11f426788250b364a0a72fc557141e250c6898a0b13e6279c2fe88b313c61a646af807100de01cc8f2912a9a27282c4a18dc900e601c40378d1322561a646af86d1139e27cc4f38e670bfa38261ba8e03a3ca278a689c9430da246fc4e746998d32344c50546999286155c50788b10d32282a6abc9430aae283c6ab8a0b0e9e344c4588a029aaf355c17a89df0aae283c4a18d5f0da2273c6e48c8d1166282c6b689e29b931b444e785c51285) (ReplayFast.packedGroup 6 0xb6a9f3c7a3116a22b29f2c4ef264d4f8e25584ad001a00e29f0c011001a003c4c753df87a606c29eec6f710b14f6e37b8a42a7b3233c01f53d782da03329eac5f91c454f4e12d8259050e0b7a9e8c7b3115d4f3e3ff88091efe222a9e6c67b0cf200d29e5c05d03fd4f266118a88a78f17f455953c5850e0b729e1c70d0dbd4f0625186e0a77f07cc19253bd8f6e1ee400353bb83f649c4354502fa05e15842d353b9894216929dbc5b71ad54ed617c82f712754ece2a9884510394ec615282dca75f1cf439c81cf04e54eb620388a891c3032419147f1905621c42fe888b00b6106c61b45d18bf2174213dc7f10fd20a4a114c3d307a2018a10ac5e90bce0504273806280130eec004842510660c1c13d8229042a23840f246b790e20fa442386b7112d38de40e86671c6d4eae40f8741275326fc4f353a78aca159c49553a5916e3b029d1c55b135520f641e884114f14e869d08a19069228529d0c361069e29b29cfcad314562b8c53f8af1273b18444d5539b83da1a9a9ccc82f11114e5e3b186fd20de1b6498b81c70e814e560f58320a7273a0454453918086133a136c26d001d4e3e32188aea71b1ee4454538b87420e9c205814ca7130f2c1e48062a70f1bfc0465385903e2f7439d82910a121dca9c1c81f0f6e22bc29a86e0a7030eec7c0537f84ca0e829bec33b10a54dee417883314b94de645488ab055e14e4006537787364c7a9bac33b064a40fa9b9c79f0f4200329b8d3710cfa19fc48653718e721cfc157879f223d2fee2e48fb117f54dbe9b78a410dde2bda9b7c6e70dea290a9b6caff0dea292a92bcaf10be62b8a028c05124ad4976028925ca4cf0144933527180a249c293bc05124ed49960289264a4e7014493951b980a246e28cec0512339402e028900aa04b0144812500980a24022007c051001d0036028800c80230144008502f80a240ba3b6c0510ed93bfe0288efe9f3701447cd4cf380a233ca5efc05117bd2f860288be0808701440214bcf80a22f3a031c05100c52e7e0288b9e84fb09f41e24c6b907a31aa9b5c7050f4a4da625186dea6cf0144037800d0022003c01c86dea6cb197c3738688a6c70c940f580349b2719846c95361851a080a9afc6730cea24f25a9c05100222d4a75bc0510c7218ec75b42e9918a231c1748fdea6bb01440fc91a90d4e144c938535b96320fa455553598b3a3fe29abca75041a2baa9aac6750cde08829a9c7ff1002312a9a8c833053532ce1a4882719654d3e2b180eea4eb014493a534d82de0f629a5c291051e0ca27e1c0c906ce3f0a9a4c0510e12134426685c500854d1e2cf85a70b8203ba88fc0510022447a9a2c5fd147d4d0e0fc8324a68314cc99fc55f0bde2ff42f3933d82c64afa5b7c83d16dd4cee53c8a7514fe374c53e5339813e03ba99bc40907420abc4574f9d832a3e726f0c6e90cbe20dc6f0533590421b747e493338566087a998c84311354cbe99585670aca258c438893aa65b204c30d8b96a6574cac58f887515cd4cae438887b15c94ca658b887116314c9e39f8739055e09ca992c0f1032d4c8e028800f001a004448353218e721cf433f931f855a09ca98ec3e1241d4c6e74b8a66a633186c6334d3786e622dc69b50ad9042207c0c990aca62f14bc23884f0a62b005c2758274a6271c2c36c4bef8e1a2fba988c1ed201d4c3e17e82fb126d4c363dc88aea57f062c95f530b8e8e2982984c6fb0db14c1e37f86d8a60b05041d353038f0a2982980c71f234123fe1a78a4e91c3238447f4b5b90822d6a160c3bd0582109261fcb2f187d3ede2e885cb02f63eda97fc7a9114d4bf602084cea5f7101c202912aa5f303b403a52f7832202c297ac7431d29420684087faa5e717c474a52f186ee353a977c7350bdd4bb60738074a5d7125c53152e98c7644aa07cc0f90ca94b9e2a985ab0b054b9610c8258a5c716ac94452e18bfa2faa5cec05109de139c0a0814900c62e7403b52df90e231c296ec78516f14b6e2fc8e94a5b321c444a52d79c46298296aca5105da293a969c50709e54b467b28a58a59f2a8c5558aa5153a4b362fe8dfca5972a3c0f08a34a5930cf41a88a32a58f064420652c58bde179c0b1814aa587017430652c1952a1d3c54752bf814e052a8dec051115646f445352bd94a6293c5098a5125770d1c95cc3e12259001e028800d000d4ad632f92b4a56f197c748523b94c648ec52f52b58d7a1ba43728a469eff3dfc55b85f915b14ace07480d102554ac625b84bb0a2d4abe13583a0a55b4aa42f785e702c64aae286860ca553149c281854ea54f0f5c2f785e72547058c288860c92d702f41a9896aa54306cc0da81650082049a94ec16b07b94a362a99240a5032e5c516527d8c7a1ecc45352798f6a22a292dc2b50f7d3a7619e8e9ca45f272c525522b80a2003c008800d12c547d625791f389a61354285848ea3cb2ae455f8a5516d62a728dec191179d46ee2f98d0ea35f010412e51a58bfa1d3c71451a18082096a8ccc2b300dd46465368da9142901be028806ea2cf3dfc4435165944a36a455351638e9e378a89ec87722cd443641b910ca1e7089c879430f86ae0c3a897c745234940e620c903885370c0414d4e35908638d226ec67d09b934ee1a38d3aa23320e44ad46c18e4a1b02803c3411d391ef637290068f7701440af80628c17)))) (q (q (ReplayFast.packedGroup 6 0x100c17d807f08fa1b8c24783d700c227ac2f385eb28ae1c24390881f0aa2157c1cd88a10446074410291bf20ba2c5c5848b1115fe2b0c3a286651a454176a33905d28d720bc4188ab8a8cf519ca348a1b0b662adaa34c5ab0b5e2882a33cac9156616e450e505d9f7e1dd4a3194651572417434454658ae217f49a28ae91df22a8aa31cafb157e2bbc2fe8ed0a8c32b245598ad1159e517e2fe90be9d473a8c426884b15993a8e538884914f1091e123869f0cea18e417d807f1d46316c38c822303a20e6ca2f85eaa8ab17f471242478c72091c1c783d70bd5091e31c840300fa0f7c3718ea318b61c8c26584c7048e5152a2fc533114d515600b8013091e4a9c02f855f0366034407a81231d732c94a2a8eb91ffe29fc515900715a551765b48887153a516e2fe8aa2a8b3164453f884d15a55156a2a8a64848f07ac17d83d7254e17ac40f839b0642091c0e85457891e142c25a853aa8ab16445278a6314ba2cbc5a654538eee4382a28c3432495513e5d883309307260c489544d80c6139c804544b85ea1cec3af8f9b289349d4982544785621052a22c18b014e03d2a21cb090bf22b72a20c05f00c20f6aa1fc833070950f62c886e71c9d38862c88e20a87716dc57a4d158aca34521f8c3ef07e22d72a1cc1f906ca0ca2a1bc20b0f121afa883c591220d4fce00793f2a8671d3c718541d85b21c1c12d4d23906a1a22420c8291a4516464208590a82f1fe43f982a304fe1c4c16d53c39b1e15c42aa8ac699ab121c268850308f520fe031822911c120f60f592e490771c4c9ae46d38f5a22ba2c8c83f10762a0c9e186d30b2229ba369c63d0c7e492a2c8c83b150620fc41e93c30b2212b492586d3080e33529eec82505ee0be401c46d3907a1b4c53e883b15061ffc5409433115d354e6b38a7a8b2320ec541883f107a16442cf85a50abe29cc6a980eb277a29d484f94169aa720fc41d8a83107a335454085910b3e157c53985f90ac616943698a7d0ffe354c07745918da629f441f883b15062a043ff880927ba29dc3a785c10b222ff46818a728b2320fc2c886d314fa2a049ee8a770e9e1ffc40489db283a221aa1ac821064950762f885f90bd229ca9eec5a90da629f441e941d286a4f74a00c66f04325002a1ad3c3107a20ec5418a810da629f43ff943128671eb453d8d6714e94f76519901b27b950c633786d70dc21c0410f541d8b8220faa0cd03f10b1354e20388af0f5a508a66aca7510821b4c53e93c310762a0c41f883d094a335438694310dbe427c62c941914ee207ca0e85a701d228549d08d52a86320f441f8841094a4f0c41d8a830f6e492c31f942f283a20fc41e8841094a4f0c41d8a830f6e492c31f942f19aa29b43698a7d17de08644bf902f01d628549d094311aa629daa18c83b10822a0c9e1883d107e129481780d514de16dc2448e3b12d6293aa17c56301da169aa16c6770f5a316266ac84114de16dc3698a7d14da28cc37b8cd4a85707d4194542981d6001a9e1c83b10822a0c41e87b90da629f441f8a8127861d3ca1453c3908220ec541883f107a1ee49e18f2d14e629d454087ff1ec950a684f8a76a84b16dc53754239c4629eaa0fc15911b9505e4208a810da629f43ff8a77279f1d3c7b253c390762104541883d0f721b4c53e883f07be0ac42028a6d278628cc25286e1103e50749e78a74a7870ac441d8841150620f43dc93c3107d419633787010db104be0979064a78712949e153cfa41e285407490de8da720ec4208a83107e20f43d186d314da22d462e88a9275a10149254cb597d629da369c83b10822a0c41e87a3107e1ffca0b93cf0da618d4a0c8a7514e60aac540941f196a3d92a0fc5f5108229dc41e8677283d1b4e9e7883b10822a0c41e87a30da6508c33d9424a84f0ac410f5425843e0ac44575423908220fc41d8a83107a4fee3d190fc996b1d0c39d90168da7210441e883b1506508c9e786d3107e1e8c383821927f632d4a0e94050dad4fee9e7883d0432086c38394230da620fc03793e3197e207c9fd54239082505c53b883d107e1b8c252891d14ea29ec53792e1150150861eb84d0a83318fca0c541f97d629eaa0ec67b0cf225fa9e7c841107a20ec54187a3279e506e38286dea79f20fc252883c8da7106441d8841150620f43d1883f06760d541af93a1149e28cc38386d30db21b7c40f88210cf6501406280e901620c9419181f502c24f3c457838f07b14f3e31f859303660492369c84106be28cc1aa8a4f08324e8441d8a83107e20f410d8219279e207c41086790da625fc06280e90162169c0c794198c7a01ba9e7c84106be28cc41e821904361c1c1aa8a4f08324e8441f883b15061e8c36b93e3280a2e3c0758563018a0be453580b115020ebc0a293ce996b158c0768cb50b41505e41f883d1076210454194158f46427aa09c5f51be54e1e3379386a82328fc37b8aeea81f22d4455540d9be62a9aa05c4890ce6422aa04c2cd04a5501e3a39224a6d31edc9b445998f46166284bc0bd150a425c5575405895600e29fad3f127e9500e8cc86dca8031c0436e53ff8912422a9fec67b0dc21e943d3800ea7f732d42cf53f989561b829fbc2a70ff14fd60ca8539056a4fce006801112754fc629c8195056a003a9f7d3cd0dc14fb62b1856112754fae3d287a7000d4fa63fd87f30516) (ReplayFast.packedGroup 6 0x53bc007818d03220f7c2d285e929962c94a7d9504aa0f0e148498a96aa0b52d4a7f95039f9e21f454c54ff9132225c5db877b294953ee41194ef001e101c11181d10e6a22fc45354ef856a0ab439d54cd87be53bca7d860f032a4fc400780710e720ab415381d1104617b40b0815d299a53fc20754fd949a2c74534835929f953fea7c88b908ba533c19d94ff2a03209c4188ac0a9ff53f4a798e6aa9fb29345858c6b1639533631a94cca9f717ac09d800f00e20ab40e888230bcd3ae612384c3096a132c263801708fa123c1eb94f100be53bc0308013001e052c15a85eb0e723ae42f6855f0c91514e5268b1f16022c2c5898ab116320b0ca2954f99f9e53dea608b1ea9e753cca7ac843108e29e2a79c80f101a2c2c5898ee5150551aea1d8ac4a8c752fc58e4eb98026052c2f5800f054e0ad41ef86e3080a228c31a85ed1f961fe44fb81b30aa2518c068820502461c8475c5463a8ca1b8c0f58723237e518aa32d46b15fe20d456154639d5e518c5dccaff162e2ee45885463a8ce3abc7df94630d122be455c8af70eee5192a77d4ef29e306540c685eaa9df004c007807102960ab42f6882303a1329ea768a9915fe329c53354eda6f60e1454d94eb951e2a4424b8a94a9d307bc03154e782be052aa72c05d04ed538e2c88850a9932264a5e46d18da21b82123c6e3299219d434f82470a5e13b4298914d098e1bfc38c871129c3104ca6654df85861ddca6ec7470f9d536e093812902ca0342a65c59129962b4aa6cca951556298c5778f0d14515336a6694cea9af2afc2a98ad0a99f2c6c58b8ac314962a04584882b24515336592948d1fff209c7ff48f3a6ae28fa209c55f0b3d091ea64869f0cea453412394c900fa01fca6686ff082619d41ef86e3299e23cc31985390e72522aa6aca890aa62a1a479c6ff00fe01f400986e329a617ac0a5805d02c2057425a84c30e3214ec16e8775164a3bbc45c94b508ba23cc19d94d5163631fc58b54d59dde3f3c44b54d38abe534626384b50b3d533e38894c8a99b532434f8675048e01fc03e80130c72531c2f3814b1046017425a84c30dfe1c6429d87b304ee521aa65c59110922c1aa64c24700fe01f400b8013091e0f5c02f814b298e105aa3cd4791571531e31c85eaa98b2c4c58f86c11601530e757937b291f1a3c3608a6103c22912777d48f1dde2b5aa60c87110f22c4221ac437086a1fe26c9c82f1b2540ae58e8a4d160240ac53454bf961e282c58354bd963a2c7c61a94bb8b224a6a88ad115161d35fe57c878515ed091e123871b048e1c446bf54b5963a2f6c56254b1a082016aa2bcb0717b62aea6bfc24705f601fc00b847d0dc6123c1eb805f00c2142c4f587050e3e52d440f855f297635fc29c85e128ae08140e083a7078e52caa2bc60f05f6004c1ef9457295e52c2a2bcb2505f60e340e8820729723bbc5918b0f1aaa2c1a6bfc017048e0f5ca5d86e308fa123c02f87050e3e52d42af89eb07be515c3ba8b2529723bbc6bf9499112d52ee31c87a928ad52d64f585ed0bce0e3c30786330c7252d26bfcb1b1afe2bfaa5ccb1d160252de2c88d7ea96b0bec00983df29623634a5754b19de652a4a4c8899296152ce16d88bb0ff123ce5758b07157623cc56654b1963a2934580947714d152be03f807d064e03348cb8414a95b0db49ca54ab86da0c82a54caff1612292c6f08a66a94f2c7c56a861b15e551fea3f8acaa94b2bac30d8acca94729345808b0b2943458c5344bb796322b4430d8aee848f2edc38a8246a93f2c2c5758acd293b3a14581548784460742123cbb7048e005c23e86e3091e0f5c28589eb096a1c24a4486331d5e521c6914eef90863bbaa43c60f290d3abe7578af90cca2bda691cb1716222bfc56187451a45526e57a8ac50b562b5aa43d49928d60f7ca4388992927524c56b549990e221cc5895487a91e51825dbcbb7048e1b8ca4386330a6227aca4bc6ff291552565409491a3f228b2a46d4911629521e5db82470dc6521c25a84c30dfe5224276948b964a523458f8b1b1586522c584548d964a5184a46948f25365242a49caf512ce2b12a48cb0f1582517c578548f90923bbaa46cb19160a2afc58a948b90862f6aa44c9eb0c1614eaa43c675290b0bec791547b95fe299c52594778b2240aaa36cad30c362bc2890cb2915f930d657a912116392ede123847d07ae27ac25a947b103e15442af94770c1e178429c9473164a51c403e83df0dc651ac5db946d1869520e6d48a22a8db3bcca3685fd1fce2ba4a23c49715d52ede17d870d0dc2071c1d394471de60f1c2b885fd147e2bbc52d8a75067e2edaa3bc47d048e0f5c00b848f00c251ec2af881f13d60bec37185eb28ae0e6c1c7860b0e1a1b340e881d3040a51dca40cb17163633465888cd115fd51dea30946b1fce2114a3b547f8c362ba2a3dc9eb0bce17b4319839b28e60bec3718d8d28e251ac59282fb28f651f60e58824a8f73efc17d81d10cba41743448d8f28f317f45744c3596324ca461a8ad0a8ef2c94a3b94711f7e51aca3c88170aa62b4c7188acaa8f315dc2b880b30bfa0c8c19d8bb6a8ef2bec6bf8b14a8eb19ec7015473962e2c6c5888d3d15fd51c655c8abd157e34f4560546f8bfa51b25dbcbb715d151b65ed90bf161d41765698acb15a234f45674247848e1c5400b8639048e)) (q (ReplayFast.packedGroup 6 0xe6c1c7814107322c94a57806305260b5c1699419087956fe44c893aab7b5684ada8b952b661594addc93d2b73262cadbcea7131d56d6887855f2b66183c319889927e556ce5ca956f0bcd56c637186952ae6560c20a559380fe0ab4153952b1d563ab42f68077071e05042459592ab5f00342988ead8ace3ab2ab9d583081255cc31c95ad8c6a3adc008800d2b572c94a2c95a997b6262aab9c4092b062e54ab9956f28b2553c0088b5300174f84753898a8013002c0044f2b886a1c5479555a796222a0458490871495569644585fd157a3e0455f5595ab2a2b0c41c8a66ab2b20cc4188a54aa63295c5288a4f14c22954a988a5eaae3169c2cf85c313b553eead095069e57565421a824707be55c43078f2b29f65684a99889928ab515458f54fb8c1e54cc38986fb29fa53ea795c247086a3cacaca95712b06105c03f952b0c921a7c26384b509123fec2d182f9013e442aad1c32929ce17b2a2acb13158a2c7458c945515e955c6ac184172a561a54ab855a18b223ae458e559f8f8201ca879ca97163a43cc524559d887a4a6cacbcbdb158545768ae8a98a207440c53455959e5610d412384052b061a54acb9594ab372bbc5758aed14ea554c51f559984520c9aacbd5330aa215942af85672a9a497c9f089631272241c4c5884d05da20c4acb86fd1dca273aacbd3e10dc63a9c5a95595ab0611f4ab886390c6a0044006922b21564f844c58e538b5617f47294f2b9e56103aac9c29300c55646533958f9e1a28b2ac6d5251635562e2c88852ab1320ac4138ac2aaef2c4c3a38b189e5710d438a9577086a1a5445295830c7201c431a84b50dc2130c75588a3048e1b8ca658b252b0e20942f680ad29ce3fa40b082ff164a1a7c371840d054e1fe41948f2b0879561e2b285672b0b262c5ed893cab0701f475594f0ab03164421e557f9586016c56a54ff9dde53faabec839070955ee58f8843161155e65548a0b154d55de12395770aca159ca958075081955de2f485e7031a3aacabac07f081955ce2af9571904a17a42f380ad2adf3aac2358078aadb0e14ab0d37b2ac155ae9658a50aad353f41c25303a606297aab3ca83068629a2ab2d1c715a9558657f883714cd55662c88c30aaaf2a544ef8a62aa872c443c28b08aa6b20bc344522f95fe2abc9178a66a0873fec7e94435aa6a10d412383df2aae5564ab09543208545863859160aa87183ca32847d0dc6550aab1c00d0031410e1eb8b950bce15944b1893b2086244aab0c247086a54d438d9558aabf0e64412555daaba24f2aacd55707ae53c41ef9558aabb24e44898d3d00315566887946508fa1b8caac860f299200345a985912a19556e1af911eaab30f5c3718b950bce15942af954d131624f49f095371d4d555ea3283d729e211f4371954f0022003491595559272244c3a48fe2aaa708345c45535886a0f5c123952b0bda05241cc953500ed2cd659a8a7f067a2ab259acb2f166954ee5628af51bba2c729f7d10f28ca183ca3893ef1de6443ca9d5551953a552e1a48a6e886b091c21a83d729e212d4371841707ae553c23e8f8f2a95553e31c85e72a9b15942b38078aa97531c2f685eb00220034038922b103e229449c89130dc21b02aa4c39d15193e3e008800d1f1e123aaa3caff1622198469154c98c1e18cca9b94c8aa8b20d44158afcaa7722645808b13163234f458e55378b2254dc58e552d8b222c1c4218b1c886b0f5c123952b0bda179c30783df08fa1b8ca3284352a5a54ecaa1c70929e5550657f8b112a7f2c5c525953da2ea299aa9dd53328ca01ec263952b05620ad403f84b507be11f4a3893ef0c9154e60e98252a9cf0284a7353ef8c1e4fbca31951711322c0458c943b24d94fbe2d180a727dd54de4228ad2aa6b11bc412552daa6654ac37186352a121c24a965533a0022a644408b10aa5b5194a968a9916222b0c5848a8115aa54c6176952f8aa63b92a96ceaf08fa3efc6f2952d08de01daa96cea3104a0b8c3448acb1ade2ae2a84c6e3291b2c94a2c8b23087b523458d443580f6132c263952b054e0ad403f84c3096a1fe445187050e3e1c6ca848435087a19242d180a72a5a276aa84c3df1146518c2c894f92a1154b6a73812aaa5715942b38076aa533efc444537da6fa094aa93c497162954962c88ac31bba2bcaa91cfa515e954865618ea715a9547e28587f8aa3b017c03083d8aa372a941dd8a5caa332c045348a4d16163fb46f15517a9ea2a0c4258b0a9f8b217c7e254fdaa2e209c4198a64a9f753eca7e5517963620b4533550b85862a92346c68f0d1a20bca8555159f7e542c57f54fb91323ae62c8884714fd091e1238eb929f619d434f950f2a26003c0a381950bd63aac138873b0dfe1c443e1551385f60ac4a88c26b03a1543e204840b001d53ee75c824707be11f437183d713d612d4a7d819527e2003c20489f70c1e5194a79d50d221e53caa86d10f11323f9aa85cb110e8a2c5aa84c60f113216446de8b00aa0b2c5457e8a49225e2c3aa7dc9eb05f60f7c37185eb0bce51940a3839b103e003c03882b5081207444fb81d31fce53de757868f299b2bdc5058af89fcf3f9c58f510fa93253da6deca4d1b7a2ac275cc01700263ae440f8695091e0f5c02f910f0bcd3ae612384b5098e1b8c75c869f0dfe1c6438a8711299a3aaca77800f032a) (q (ReplayFast.packedGroup 6 0x5732b18c8252c5f0bf417d8ffaac5b1a54412562b94165292b14c9db0b49589e17d8200ac4b1b8c84956238c721ecc5b856218f3a1ceab0dc8731be556f631a841296830bd4ade4435848e396c3718ced0d2a1a7c37f87190e222d0421a5587a9de09a439d873f09da1f0aa6fd4df163510d66769587086a157c2b385d9291653bc4f5873900f21f0a21ad61729de587c21a84ed0e7e0e6c2f74435a9de10d2b0cc191000d585ea9695532bf6424aaa9d52d161e29245838b152aa629faaf8ca7b0e8e29f2ac3c51105ea58625a0c24719da1c4438c86ff09961a7c34a84c71cb6144437195f91682100cb0d8ea32c2e2c941bd95f10bb227acac355f1964a102c201840907be18340a081690bde4a1c276800d2be22d4aa6fcb0f14922c1c58a94df155957763bb8d969683100cb1085670bb657744118b251d46144493a9607074e018c1328b411279588672195dcabf318d4a6955ddab2a2c9475194e190a210f272dc2471cb61a54a7094ef2bf21c54aee55f9802e310c68d819500215776aee94e11cb61a54a7782472bf2176439c86ff0e2257243e155f9848e5774a708e5b0d2a53bc37f87112bf2587e2ea87390a721f0aafcc6950dc6131c25a86ff0e3254b420b81910b4a5674afc55dda9c2396c34a82472c361c54aee561d91663142b0dc5d5114a1ce2afaca971a2e2992af9d3e1200e490aaeec24729c25774621c56518855776a698b2529c2396c34a94ef0d3e091c28885f108fa1b8c26384cb0dfe1c6438896172bea159c2ec87390f665774203800f2be557d6a7785112bba101c30681630bde13b4007800d22562d4c92590ab24563e944c555dda9962c941ef837b081a4b1c0c381292bba57c4afa8ac0abe74f845a995f31315585eb0b88232c33581c3065617904a3f5417c898b125624f4486897f105658561a68c6aab3b20947ea82f900e9310e00a84ef1885538672d848929c155f654d8ac52afa29a2ab9caf5158a29a46878a2ea9c353841238e5b0d3e1a54371914d0dfe1c64388959d0dc655ccaca94faaae7174c41282f705f255cab09cac30aa62b52b08c5d30c1a581cb07c2f705f23feaacec635164a532cace55ad80ee56b2b06ca87158a0a6c52a560b9a2e4b5e96b8a62a217442c11480cd06ce0c82b04cac11456299405e8572ac0f05b40b78326ac0b2a6c68b8a68ab9301f4ae456039c462a4ab00ca8901ba285aaffc229287157f615a88a6a9c3396c34f86950dc6131c25a86ff0e321c44a7055f9964a57e456095f521e557e6afc83852bf720b44158a54abf32f6c54355f783a201daafac83914c957ce4158d8eabe32f6c55f8ab71472286c9078a9ca9c34534a7055ef85da3b92ae3c5390021396e72d82472b8e1754ac981950a2233b494a80171a360042a76c38529da2a62af6cafd160e197cae54cdb84ce003c33f8cdaabd70ecc1d78a52abd3197c5be55ddabba579e8208fc115595776a6595dcabcb31ac51a55e396122c6c6358a4aabc32a3caefcc23154957764298a9714922c1c8ab8a7eabb708a419155d9aa2a221ca3953f7856a4fdaaebca9915022abc58489bb14955756a8a9533110d55569158011001e0034aaa55d39bca052a594d5152b9e572c42886891651574657985b115a9573e5908afd105e2c6aae6c07d031a3aac2f755cb95fa2c6c5be8b14ab9301fc20b4f8f95722f6c57e4e5b848e144494a8ced098612d41eb85f107be11f437194652a663e3cae381952b92004472d94c8ab9351942f886e32a1a1c6c3848eaf17725454a999465110d543615882b50c1e51941ef86e30dc254b4a8655c7848e0f5cae38cec9cb71c6c3848eaf1cb5571e2b280151887310c2f755c195862b547538b1aab6f54544434f8faa66519400a8c430aca17c437185ef032a228c452863900e2004437082a71d5e1fe472dd515110e1a2457f4c4382c606340a544358f86572439d4247886a3e3c34a94ef1cb6091c1ef95c12b6e0654ad786ff0e2a1224a968c43127556deae084351f1e1a54a77869f1cb6091c3718d15172a56d44c58079006a00e48a684c70dfe2d4c2d2952d2b6d57067c786951cb610d4ae388a52b821cec2ef95c9872e321aae3ce5b0816100c21a8f8f0d2a53bc34f82471a2a2e544c58079006e00e44b1898712fe3ccc418914d0e32273c5a9890d2b8b0d2463555bda4ea0c9a621c96310e2310aa51d4a316313e3e72d8435048e0f7c1eb94f11d5a3e3cade95c1114a4fd429c80110eea01e44b195c316862d4aae1c71b0e121f0aae0c7390e7a207c1cd85ecab7b0ad45ab80769f1f179c2f5881f07361cfa795c00d16a616447954e5b886a3e3c34a94ef048e1b8c72d81951a361c549158195001a2d4c2c880112646183c1ef88772b5a56fa72dc4351f1e1a54a7782470dc6345426384b50e2a56d472d80352b5724f42d295aa9cb7159c72d800cab6b063403a85670bd13e3e21a82471f1d549e57e8b1d1636549c58355b194ee0d3c5114f8f87ae53c4ac98f8f2a9a179c68d8539252a01849904f8f87ae3e3c00885ed091e207c0309326ab270ad48199320ab0712340314f2b988624ea21ac4350e2a3caaab9d51712fe24e400c890d2aa624aaa57c84b2aa53cae12384350d3e3cacac995830d2a0f7c3719573221e56c4ad095b52b7a183cad7956f2b7e1594008848b0bda) (ReplayFast.packedGroup 6 0x597631d965caceb003409f967500c55abe1dd8a84ad5b1e744564cb396a648ac0498cb324950ba61748b5cab8b258c49e890d1256261c4bf88272b8923960b088e49873164461c56a782ba1162ad4cd01048e1b8cb53855f0ace2c94b568179096a572ca6595a90f6a599ca9555a996a6003cad456ad8abe2c94a8086e30e225aae21e958110a15a7eb4f8a86ad53208c807952aad4f5404680847d0dc65a6437f958d29962c944288af115a6251c5605599818e5662acbd5971635582659294192c115a960d78122ad47418c4f85501aa02562458d56a194de382c54e53c7a78e2b22ad6c6392b595a7e1d98a54ad3b115422c83711e3d5a6e54b8a49160e2ab44dd8a7e9fff2c947ff56998c6a5342b4bcaab07c229f27c7cf8f14dd542ea858a40ad2b0bb453f49f780e627dc7ba55ed842603848595375813e00d27c7c3e1153938ce1c08cf09a7b29dc53d8a7f1a7a29f2680cd0108fa3e3c9ba881f07ae1ce42af86e3164a38cca6595ecad2717f45754e338abe1b8c3d69537164a52d4a818b23152e51b47198a7ead23052c13685390bd5589e55c962715855a3e39c82af0e7d5a0e1a1835b14294dd67c78d0126ea1c3426384b5254e5a0c139568d93e629f2b45d6870ef629f4b44c9f315295a1e54889f314f1260e006922b139e003c4c193f2ad0b098cb428076a527003c949427399da123c1eb805f00c217b447d92bf1fd2004c2d18fdb0c921cf403f8272ad074dd43868d01098e12d4ade86e32d051b2632f86c8ad0b085c0e85365801a48ac4e7800f122600643a79364ad07532c23e8b252bdb2c8caf6568195aa2b0c5338c25145959fe53a85b114e14c6654c8b1715aa2c245798b1f10fa4c62b3ec1e903a159ee03d87c32bcd59e6448888b10ee4b02b3bca951a2e298ab3ac7b504c61ceab39c14500e959c63a789dea6eb3e3c68093750e45572e3698677177a319431d889f1e661cec1558072a6eb19dc5de8ced091e0f5c030873f11f609b49934f8f9a0211f49ba855f0dc63e3aa84c8af2ca2179a9bacd012a66573c23e86e326ea54242638fe72b9612d42c8870d1d5e396c59488950c1e104a7f0cafd1fc22c3aa31d64d28c559be53b849714f9093e191824f064d37966f28fe8ac8f396c44a5627957e125c55d5447a8e251cca9696472c4e3774574944715dd542623e86e3096a131c38695bd1d5e532c5945375aa124dd2b28c5331d554dd625a84c708fa1b8c676848f07ae017c03085e70bda597c47d860f1fd24afc73280130b4607fca9b96472ca24dd4b265663a07e5932a84cd01242f131c25a95bd2a113f4654283e914d5340690b86e31fa2207c2af83d70e0a1c7c39c879d2996573c59294b52a061dd46808a97151e28d4548966314d5340659294cb16462bf453f8ad3158234046b84fd199da3f441eb88faacdb54b4ae79506accb0d644c94fd18e3e3f44ae792170dc61c14a9696650f424dcc3cf800f121a24f4429966b869a492ab32d217096a131c7e89664acd3168c04f8ffaaccf19fc136873aaccb123c1eb805f00c2179c2f687390e7a3fa4053867f04e6168c03f8648abcf04ec0a295e700c5598e106943cacc30e148aa8a96acbf179cb2d85ec9fa333b47e8565d848e03f27e8d2170f3a091c7e89645916a22a2af3d0c500e93f4612392170f3a22a4af3882107ae3f42af3c247242e03f431d871f0e0a573c26395e3096a56f4a6584cb104a19fcb2291c12cba0dec9438f9508fa579cb04caf1158217f4b0455e7abce3e54618565d891e0f5c030951d0bda07fca738326ac8b017c24752d59d764b5290bc47d0dc6485cb22855f0e0a591ca9b8b251646589ab22cced2c8a123c1eb85ed00be3fa43828db5015a2092b2dc18f29cd59665928b22acaf56845808dbd1639595657e9653961e1b0458d5651952e593e4f98a7eac9b573c429564b95e228ac2dc8ac0965f2cbc59a8a4ea1d343a454c564995322c245888a810f0a3a02682cafd161e341458d5647ab9e3f9ab22c3d70bcd590e54c83e3155d518e54b8aad07c6518ab20ca9307c62aa2b13ca9714fe0fcca315217848e11f437192171046157c2b380fd091e18ec02f84c709961c1438f95cf2aaa1eac45488b52a3a06ccaf1962706764a1caf380cd064558fe0f08a66ac7b0b443fc55558c7218ecae79554ac6f00340a552178e0a485aaf1cb1b14962a041a695e2aba71b045918b0ea42f33b424783d7242e17b402f95d2ac4f532cb1386c12c71589e5878091957a0244576555fabc2222c5f58ee0a57b4af452d4247ac4e122412354f3912e396e72d877b0ef22c0a72dcb050f0a2c3221ac3690645091e72d962720ba1594ae6846f08d610d4123851108fa1c2437185652abe4b0c1ef806328ca05042f7860f29e5557e2b296372abd589e21a96270d2a1a7c8a6562799da091a8b7c2f52c4d10d621a848922dd571e15682a7052553262f781630c1945be72d843529924176237846b0aca1cfca778b57073617bc0ca95c69f1f516459294712a8a41747c78ea7161e45bc58a54c99cb610d42b295cd08de11a423e94c9254d58ee5848b1718962c7aae5cafd161e1984ae5563995722b2c7538afca9935324b1bc4090c720042aafd55f0bdd58d653b834314b958ce134873eaa1b16dc51f54c9832a0f7c371910f2992543400855cd832a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52868538a8c9fb301fc7ec4bad85da2eb2a29c07700f201d44c14de596122bfc58b8a4b150232363bd8b7896fb125c547468d9de63f92139d4a11499060eb6b868d030611f437194650e361c84384827329ee53b4405957b10862c145be8af684e7060cb6b87090e421c6c26584c7091e017c25a83d719da1a343718c8d103e179c2f682731bc9323623e806100be0f5ca29836929ee3404646832103fe070439f954729d63abca8a94650d12575653b83f329993236a81946507563234a8a88892b4d32361b48dfb2d1e1cfc2af856713c6323477354f796022c7c58595e91631514e030805f2a3a5194b2f81d303fe070439f94532b4e53dcaea8fef2cf55b9e3bd86c4adcb28c45e18a4eaa0f569c58f4bad86962eb26fdd68f053a37ea842ca9b161642145264c8d86d2323422492872a0e04a2b2fcd012d920c9c2b3965e8d1b060c384868cadc71ccc41256e1951e55ac54887bd15295b7e5238aab1396298ab6ec9af15015b663a796cb905e35b2a20ca47155626bc53e50e194822a944dd8a769da328ec54f89bb14e11a36123818308fa1b8cb6b8ced091e0f5c25a805f00c2131c38d87212b7a1a344598c51115622a4a20863b1dbe115422c837503611a3634690e12d962a3c5468a871da22a22b65d4652d962ae45618abb2bd22afab65d6d9245e2bfc56a8ed18aa63b42917c8772d894386346951d00be340403090e100c2519441285510ace5b2c0ff81c10e7e3a8cacd95d515fe2b545618ed18b563b42346d67b0d1a48bc55c8ac315765b6e55f8a3922c62952917d6d90bfa48bab6ccaf315d228fc52d854315451a36a8e805f1a02018434690e1903e597c19381c51d511a360309465104a159cb6581d303fe070439f8eaf21c21a3455c50e19d5e5b3487085fd177143865798ae9147e2a8c5e382c321c15b5e38a8182adab5a4c55d56d3a78e2b52b68ca39153a26ec53756cf8bfa429e8538a3ead9b2c5c2fe8aeead275a4c58456cb80c2017cb64951d11660da462888a9064a3b9c08d8edf08b55b26193832106de0332680c8230bda23ec73241839a021bfc0c146cbab7a1b2c79656619c4a24e20c1cd010e22060ab08c9af14fd57e654c8b1f15aa2abc5798c8990fa186c6444183abf2060c5838b1d162a1dec5c150159046583a0c1d5f90306340434f86e30e32540480a96112a5a5982b63cfcf111657ac54d8a511cee2a12b08c55f098e1444b0894d0a02b54045929014abf357e40c156c5911657acb61ca512d8337cc54256afabd65abc52855f98be211f437195012bf22c94a65885115822bc47748ad2ad7f0be449e56b998462ab2b5bc88b110e3b843a38a9518462aaab53ca3515222a549148a6aacc30e14a4b55519bba2b1242cd55110b159063bd8de6830734043888182ab47292458394e7a10e29faa4bca35211a2942a45cac528762f6a1bfc8992c821e14b304183a9160dfc0c194971a01534e19d83289fd73faca738a92a6a7209c58b8b0921d24d4aa4bd5a10d3e1b8c37f87192a02554ca4b96a72d6e534c2af863310a63aac19d95a3207d5a9ea4b86ff0e325404b5a95a12a665a9ca6956b596322c745858a4d24522a0ab53c60f1fc95a9654a829b14c55a460538034a6174c2c53154978dc6525aa45cd010e22522a871d0e31535303e2af8c0eacf72a6454685fd150d598654883e3154d522e1bf818329163402a83c1932a0d51b6a368b1caa0f062c2f550e5a1ca2b12a7dd68b1129539e6c58a94a9171b8c26384b50dfe522c31b8412a82f505c39d4cb3963a209c58f437f9a021c4468086ff06fd2e0e5c18a9684a325ec128845897073a0453f437fa9f6060c680869f0d2a091c38c848d170622e4b308cb306fe0a76276829c86ff091c68086950d3e060ca7d8719170622e424696611966540425a84c72b421b8c1bf8649104a168c67e80e9006a0bdca83529385920a4a66dc92b127a2434b0a897e86ff340438c84cb098e060c34a82470bd2534ca2294e7104a02b4732805d11ca5a94949837f1faa01da659c8230ace32ccb5e807f09da0a5c66d87390e7e5a442f582dd2d4d598603e807b2cf61f0c7d684590356062403185e9218a32ce2b3855f131624ac49e8019121a263c92f85ad069a31fa5c1cd010e32060cad086e32d365aec2af8cb309da2e0a659c1831a02123437195a10e325404b4d96bb2d72157ca7d869f0d2a5984b5a8321064e0e0406480c500c632cc13195f6ad7b09b4afb56bbaa023c7214bc4ed052d571653483551561433e8678aaaa9f757140c18d010dc61c642469501045253eaae2cd010dfe5712b5ac2f705f2567403b8cb2ab8b0f540c18d010d2a1b8c38c96b51e460bdcae256b98abe01f4b3d86370bd1571617c95c4ad6f1b8c38c848d2a0208a4a8355f78e764664afb87c2ad6b5404a968b2510a22a5c58d8af1158221dc2fe8d18ad672a745578aa3128e2a7ab58c5e90bda18e47555699959e59765cb8a26ab5322bcb2885ea84cf286c51c90891539060e68082472b5218ecb2e96b10da6060c4118567115e01d403d8d010d3e1a5438c848d290e1cd413385eb0276018ab04ca892b2f4f1c68b4183ab5218ec2f481450276091c680965d2d62062c0c186d30d2a567423e86e32d32034426384cb0e32532c0918f952c12565ab58c63b00f601f445786ff0f7d) (ReplayFast.packedGroup 6 0x7a40c189671782321a815d1551279132e58e946b297107a60f4871f242e5c2c365818312ce132c85788fb03d22ca4a96970305f63abc123847d0dc640ac1d08f6f1366073ca88937d8c66530a815d52d2ac211f481596fd17a2594a815d0af0bda0e54a96902b221e23ec17d847d0c1e20940e5937d0c66003c1688cb7056d4df675794c2899707a459492172a5a060cb8182fb2e16259c36582470dc65c2438f826507420f24ab0915509952f46ab09154899729945878b1b155a2f4457e41e98306259c12386cb16525c2cb81921703d242bc37188fb05f611f4ab0910f28e654a41d583a104d656ec00741e985f65c2413283a10512549c39181e9099654b43719561104a072c9be5217a42e060c4b397032e161b2c12386e309865c3cb58814105f611f4aaa87ab04d60e84b1e83dd059651f415b563d8f5622d4b1e570f92ce091ca845217ae16485ab86d21910a55c2e4b381830d2a380cb8157098bce17a4282814100c55c1e53d83e91551537e8aa94deae07060c4b395b3215e3ab449e85910d9624dc90c882d19715beea7e96fa9653060c1238b29177a32b4b8182fb04e2003cb82c14707515c0e59495cb0cee259c0c186cb0dc61c34b80893d126e24ec486882d06b23d42b7dd6fb2e030bf441256fb927a24dc48696ab8b224232ae5c247096a572a594c7051651557629a85390dc12ca637f896703061b2c23e86e3091e0f5c25a80610e1a3ab447d85e7040a2ca4aae95bb2c7f0beca2855bb8c665c02a28c67b2a2208740074b298dc618e4a28882116515146a28867b2a221b344fb5451927a24dc03b891300321644a28554784ca0742a70c8251bc30beca374b29904a0becad6496783061b2c23e856716521c24add83d70e42259c4f58de0a91329f48ba8a329bc324dc48993a71bc224324b3c6e308fa2ca4add871b12ce551c88785670e12514ca8a86cb2ac2123c0308721040a12d41eb84c31046060c1239489028e3d741d154899eba52224b3cb292b761c8438d848f00c21c24365824708fa3abc10285670abe208c40f86e32ac254544b394e11166334aaddc7151651527ea4f8b04ab1b0b9477254899046207c1d18f6f0bc25224a8854e1915622a431c94bfa01e1efaa28d45116992ca62af8b29299653841eb8567103e060c36586e32ac252fc4f5968f127a24dc03c807528a2214aa5fd4e1165252fc365871f0abe11f43718eaf2996530eb1c868f29865606b1f8a4aa97f2ca4a7084b507ae130c2b3855f103e1b2c0c186e3297e5bbcb8054bfaac20f5c2b3881f08fa56044f5968f2c4652fc49e558188fa157cac64b29a9c21c141eb85670abe060c3718b292a6e56044f595baab031b8c2af9700a8df01dc03c80752b3d2ca6a7086cb091e018438682050e0a12d41eb85670abe060c12386e32b962ca459289451316258c00c958128dd4d6e9ad8a7cab0b2a9c1f48a78a9c31bfca7054c7964a5aaaa30d46115a94e0eb668abe9653208c40f8b29298e3dbc9c19510a98f208c40f94c7075207442f086cd115d53ae411881f29d5538634a86cb0306091c37187110abe532c2b38b252b0a157c59294cb29fa5bec4f594e0adf7157c59294cb10465bec81294e0adf7208cb2885e52dd309c41d454cd94ee2a941f494ccab572a943a48aa88d97060c17a82470dc61b2c28884c719da49d434f84b50e2a0e846fc83270642581c0a485d70f76033408682652b551b2e26386caa9d7003c10b95108d97060c12394eb1d5a11f437196e9091e12d402f86cb0e361c8438496fb28a656f44b356fb93d65bec1e396ff9d5e5454a328cd38d12334ab7dc2f507420704b6455a98bfa2af2669d51515ee2bec5208aa52bba2be2594c1470c7656a24b3d4651316258c4a28967131d1b2eb7484b50306091ca758ead05ea2ca438286cb2df627acb7f86e32e02157c2cf863319a55c06592843d2a6e2c8ab7fc67b00fa01ec0a387c10752071c37056fb927a262c489801912c62514ae9c591297b16dc67046cbadd22ca438284b5048e1b8c36595cb2919334e17a867b001e09ac1d485e110492ca6b74818328ca091ca758ead05ea11f43718b290e3e5bec4f595d32a5a52f42af85e711f618cc007826b07420f1cb7e80910d822c6c5258cd3155d02465878aa9148a0d7c04856fd95fa29046698aa4a97b3ab4b7d89eb2a5a5194a5e8b2510a2515c58d8ad3161e261457855d3add2091c0c194eb0dc611f475696fb13d612d4ade958c8d1f58e4a32868eab1b532cb1c8b252ba65632b7dc93d1316251469ec5911bb92ca6b74818328ca12d412394eb1d5a11f437187232de227aca8a8eaf2df654b43058b290abe179c2f688fb0c66260c1358217056e0ae41668d3d2a755beeade948cadf317841d456f1927a01dc03c94bf80ea4d929f7caad297e0fa453f4d3da7de396c69e87cf26b55ba638a96e8a98f0e5413595a9298e5bc2b7bcb0515762c0cb4990beadeb29bc4188a80ade72c7c4188ac4add31bfcb745511aa22003ab78c63b001d5ba638896e88a4b0bd41e391970a495ba60c1824729d63ab4b7456ef93d601e4b7556ed9cb6443c44a56eb8e725a3c3e156e9aa021a7c17a8719091a49d45a083a11bf21eec132965f927a53de486892b003248a44bf54eb85ea14141eb92750d3e0e846fc8b4102921eec13482652add)) (q (ReplayFast.packedGroup 6 0x362c9ad44cb84c24a4a1c8c27b004611ac23781e90c1e11f43718b290912008a13dc02308d611bc0f4856511f617b41c8827b0e0e1bec23785650dc6390c2654d2394fe0fa45564bd1954a244453b44cb8996299458d8b0f15fa29244b3c1e11b25132ead0966284f7050413d88bb090e4e2213dc24704f6122423e86e32caa0bd41d08489090e54b4371806304c20044319965884f71c7c2448eaf2a5a005c23e86e30402121c031827b04c24df40084391804611ac23781e90aca17b40a088fb08d2091c265870712ce0bd41c89275079a0f1c2858d230d292cee59d86c986920d3451b469580220b6c364439188de0e8434a82a307211a5600b869504e9259e26580230aca11ac47d85ed028211bc2448707048e259c1c9c3931049259e00b820108de11a44b380630a162f44691c7a718c71fe415286e097a3005c0088bc1843e55724b3c46f0d2a0b2c1c882928d2b0044364827f0742250caae44cb804611ac2b285ed11f6050412384cb05ea121c03192750742098413f86c90021132ea96802308d615942f688fb08de07a4244814108fa1b8c26184870e3e018c2658695002e08044b3801104c20b2c14949678a72460c5e893ee8d9314ac29c87f88d2b4e245e89654872b2aa44888a7a87230984157951f00c507a62b288fb053a5a3c00841cf95de2b4455f8a7d23b228a2011c02312ce060c365824708fa0e440e783ab03d2179c2f495b32e122f04755839517760a3438d807f0d2a558439094a92a12443ca9446958d2a1c5ca4341e98306073c4b38391215e17b41c988fb0756008c36582470d922eec0f48639001e2cbcb168c6308fa1c84a54887314c22c0c57c8a4522c62c32631cb2f2ac20eac23e87212a5252a2597c8b11d8d07a60c189670046073c1c890af0bda0e4c12386cb07561b245dd860f08fa1b8c0f4962d1653443ca628e5b112a55ec4218b030d822bda3f1ca7b159e47e451346c9a15e3ab449c893700f2258c43988330d921c6c59495288d9342bc3f186c8839f0e44011896703061b2c12381cf2b665c2417d937e839f11f48578ead11f6073c31c8b2f05f64abc0074b2f8dc624e449b896310661c6c00c87471fc62ca649c80190e8e01dc37186fd0e2e24ac3df890d0eee22a46cb91ea839f42bc47d847d0dc6443c38d86c905f63dbc1d0826b039e003c29a85390dc21c54ab095151d5e1c846918887291e51e2364d0af1d5a11f43718939126e258c00c88330e8e3f8c756893b0dc61bf438b86c88fc71c0c38e8ead0dc624e449d86c992562434843897e8723008c4b38183048e2ca41c88b950bce17a410a8bc1028e0e5414686c92dc622ba364c71b09da060c364867f28a25af2364c71b09da01dcae1873b0d2a318a1c8c247030651cc0f48b2900461b2c23e86e30722572c3f1892b003224dc4b1871510661b244894391848e060ca398967165e0e44756921718c719dca294391848e060ca39802312ce14c4734870907222092597c247030651cc01189670d2a1bf414e8391190d2ca6011896703061b2c1238f3916522e542f48215126e00d403b8075006601e401c8963028209a41d08c3b05c6169cae191e91156261c8e9885d10be4a1c4988da913152ca60f4824703063ce401186cb1652572c3f1892b003224dc4b1871512261c848b1890c965307a412381831e72008c4b38b29165e3ab42f694530cee3a3439f4b2f8bc60e8c38482fd28a52ca638a802283d31c6c011c1e91652259c0c186cb048e1b8c0118b2f28e640ac846947d1cd23ab449e89371256006490c8c62a8fb11f490b850528e653f471387e32de142365948b2f2056091c0c181e9004651cc365847d211a3ab449e8937105a5bc2846c1e916522cbc81582470306008ca3986cb08fa178c1d194fd05fa5bc2815d02b048e060c0f4802328e62cbc4b386cb0dc64232a39c9eb0bc64552846d08d1cd23ab449e89371fae25fa734c8210bc639a2846c3d7242d40ae0f48183048e3ce438f902a9e730bec79c502b96522cbc01181e912ce060c36582470dc653f4846879d0c6a1f8ca65964520554236a9683d721192cbe38c8b2e9c4f485c2f19155053a0e441d4826904de018c0b593711c4e56ba9b8d52d29fa24f4b86893687230bf41c8807723b54d96a7e952d2dd6178c1d182fd261e5c3449e4b2f8e222cba846d4fd1d5a23ec9b8893d211a24da935c16b0161485e2f683950e7d2cbe34f8695004607a459489670d96060c12386e3053a2cbcb7585e32df6455617d96e89c4f064c0584b2f8c761f8cad682fb165d1f8e31d82fd029248c4ad7402383d22ca44b381830d96091c23e8b950bce17a410a84ed028e09a4a7e80230fc61c7c71383a105f624f403b93649c4f09a40a38b9517820a3471395f70cfe514a713d4fd028e49ac9b28b528fc7008c36581e929fa060c4b3821504d217a40a385e709da2ca412386e30e46389ca969155074230ec8b787e3052545565ca8bc107920a34815867f165f4094807800e80471b2c0f494fd0306259c10a8269172a2ca412386950d3e4554389802307420a4c17d82d3127a24ac00c8b2f169d008e2f384ed0bd2051c10a82690e7646645ca8bc107925a14b3e898716a6273c011912aa2ab060c0f48967042a09a434a873b0d3e1b2ca7e8b951652091c8aa83a105260bec3f1965ea2ab) (q (ReplayFast.packedGroup 6 0x56a633a8673003224ac48692292491568e72d910f2a5a2362aaac6e30e22585aa9ed52d29fa58925b1cb6300f151564d9945503f954be1b3883eaa230644a884b53801a2d4aa8fc5650ace01d2a88c16d0161541641183a8a9a7489c30654c78f4238e2a62d4ef16ed530e276879f0e710b1e4718909058d52e62748010a587018496154b58ce619d403b8f5ea91f1e14652548d955a37cc532548b8bde141c93a94879bf20e9c1568274a8fb4d7c41286a90aca07cc49e54739612292c58d8aaf28e30d7c6355463851a0f72a2ac28d0749514633986750069511e1b48cf08123159400881470bdd008e01186ff0017002c011c0230a22123c2b28091254d4fbe55683bb14c94ece30d8ab28017002c24496d6a7633fbc87152ef94762b345678a71041a3b6a1c9d6b9152d002e38a800a848f1644583884b14fd002e00587110122008c28882470dc6131c25a95bd072618340a0816f244e0e8c457882325dd002e38a800aa6ff2adc576952f14e94df693a82f52d91002ea9680910046144412386e326fa018c0a0816f244e0e8c41182fb05fa17bcab784ef09da09bc2638ffb00ea2d4c007800aa6fb008c28892c2a6e328e41068a6ea52b2c4c5308e77155142c65a082f5050242c2949c79d16ad47f63a48aa499a700e401a85a498c72b2452d8cc114412ca6141873e8123024401185d50c1e144423e86e318c6334c31a86330e2a1c2494a96eb1651458655f8a6310725a9283fcb17105e2bea7f4d38907493f8e51c8abd157245d452a4cd39fd218ec31c82470122318c01185d50a2211f4371860d00ba05a40b78fe3252a519424787210e1200449be968f19a53fa663180910046183c2888fe31fb2123c94a87091fb6587c8b04fe38e2a0242631c71b012125ee57987e1951a308c55146cb855e0aac37045d38c7218ec9c6801082bb1b8ca4540918ba6057401185f108fa1b8ca808091072618d488784892bb10e4ea8094c68123008c288860d02de05a40b6805d2a02174c0ae80170bae091c23e86e3012218d41c98fe70e0a1c7ca9681ff0d9625ecb3694d328c51b2e2f88df92952424c36543938122174c31a815d23d6008c288860d02de05a402e80170bae183c12386e30e261beca968c6304f20e4c3f0953a98c718d46fc8c63161e568c58e4c63aa5a3f8a048c5d302ba11f43718c630c7218ec26180910021318e592950108fa1b8ca9b95c1091258e438286c120fd1b2e5878beb15f9174e0ae846f004617543718b57052e5a3c3ba91eb00222c9431d95370c1e52d496c95c089972a6c0c1cc231561057601181830d9614442e986e3091e58b437f82fd05f64dc403a95ac8047008c2b2846b02ba179a128ca9915aa2a0456182ed27650576631802308d611bc0f482510aca0054123847d0dc6132c94996b10c763fa48fe805d02ba1224390870926fa5bfa669ceaf2a2a334a9bec8b308b23b7c4544f81aa66569457695332d6e3e049c1529398c6183c011846b08de07a4128847d0dc612243848b28a3d718cc31b80109fc32a6458f8ad5108a0e1234fc5390f81132e265802308d6318c23781e904a21224390847d0dc61c24b7f44cb804611ac2b285ed028223ec12882471fc218e4459801123a61c8434f80170402132a7f0c02308d615942f6814111f6318c307846f03d2094423e86e323d61a7c7f0869f08de20948b784cb890e132a8a4d14914e9485ead48aeca3d7183c00885390c6645862378469002e11f4371916123d65bcc38a8fe6a3d7443c81551d385ea0f1c1b48d2aa11b54f457f50799de6364a815ceef2c8d3f863858b289a570e8415184548d3f1a7c24584cba712132c0314d05953255ec1c24c638e360942618c639165e0042128c02308d6159412885e68d2b1d246b6427b9bba28fa128c02308de11ac37181e904a218d413d848929190dfe5cb8a20859729bc6958a1a84f7094431c84c30046159423588fb002218d423781e908fa1b8c048d63d09121c1438f94cb2c725704360809084a3008c23585650bda09ec23781e911f6183c123847d0dc612241bf825128e20b2c38694468597573ca99965705961644a8242cb85961a542db907915191a5642882ca84a300547f4815d00ba47f4237846904a230c43914251917209421bfc47d048e008c13d856508d623ec23781e90bda00548fe8fe902ba12244bd805d08d20dfc38388bb0d2a1e9c2618c6286ff54cc307847d0dc654b41bf94c492f725ecae786e31a0a0cec2c8964c986322e422c8edf27621b823f0d53306fd1a3e54b8b1b15822ab46e58af086ff0dfc44a43938e261bec16884590fc2088415b439194aa078451c42cb961e2bf458a87451fc109ee011846b08de07a4371827b0c6a1224a4680230aca11ac2f6814108de07a413d863511f618e40088705091211bc23e86e329963abc34781d3090e018c13082cb07260a4a13dc02308d611bc0f485650bda050447d827b0722423424386e3186256ec008824700c60984386965720560bd4858d27507414236237856507261b8c0a08c312b760044123908d090e018a846d08d04c2132c8b783a0a11b0b4c45c969c9863443c30780150dc61a7c38095a1186214946c99454986356848158b1d163e51acab38c30a0575684307902b21622c3a815d5a11fc754048494e8d8792132a6c9c899072a) (ReplayFast.packedGroup 6 0x125435e47f984f62c6c1fa95cf00462bf45838a492a5a1b8c56087f92c8a2a5cb23887118d2315c32f8af1090621c450289c112f241ac44c564784f62c1c1fa8afd1492573c58d8ac12a5a197c3fc8af118ae008cb228a970dc6120c50289c112f2187c310820b16ba3d64463564585ea0f1cb2292df2b962dcc1d084e72c5a051c137867d2986004296fd2df16355916307946d0abe5764b0b963d2b962dcc273962cac7b0ffc2008b52ac2f1e7c2a584a116e11fe65248aad2c2e1fe48a18a968ff32c6c43892df2b960184273854d196e22ec3fc563996ba15140ce8656ac2f2c6c011860f2c2e139c2a685170be251b42af95d90bde5894b16c9eb029224f2b0bc60f1636315c56080230cbe1b8c578946d0bfa187c310855f2bb2120cb0b962598462a5ab0bcb1b10e2572c46c8a05138225e43ba879116ba231c0aa80630c1a43145ca893cabb319f42779624ab970bd493a9496ab7f021c044842aab77003c4894cb9801a447a13dd52d0dc609ec1fa95cf2a5a56ec65c834d14dd41ae7ac906aab7754b437195bb069a377453a492392461512a59c9e50b6e27c23fcd4b30ff20a8c39e55bb87ea573ca968cb8a92f0e8c1d0814126a5270e33e89c2a77721c430f862116ba231c30183bf1115082e10587911c9d4d4e13480628d8700c401786c29ce3139c28b4cb3878639c24ebc28113ad120e24187590d112f4e30d8a3e97072b049478af0907f127401c469d80c24eea13dc27b14711a4e85986bc8c630cecae5901a87eb1c641fa871119665ad228ec5ef02c646e21fac3f5160e1c4458a877b0d262e0a1fac7110d264d4ca4b86932a061c44a9686e30e3214741fa96a687ef1a743b1927087eb1b8c429901b067621441fa95bf069a56ec3bd8a4287eb002c2d486e30b923a045e988951dee26544ec8a6f07ea0fdc753863114e2146441f869d0ec646e411495cb81920ca241fc55f0ce2555435496eb2c1e07ec273883eab7f29f43bd8a78ab77291cb0a8b04ab4f199c35e451d8b92569cb53851d10a1556eaf8834d148e1d1c522451d9cb6591caad8e8107ea0fdc4ca89d914fa57c4537851d0c6337742d68630a92f1a4ca9694fd0e320e143718719292d56e62d384bd0b4156be0b185eeab47296c1a18a749dfb3bf452a553d8ace20927a2c34b066933fe2b38e3e99b74e9c71f892a8d37497c71f897e833f067c5c5400b8d36002a34bc3b319fd1a4ea9686970d3a1a4c3b191b90eca336c0a082f524ea581c1d395530e62183cad14cdb8d2e1a4c8dc81410eca1d8c3a194fd0e3254f458e8b1b14ca3d1497994fd2a5a4e24aa9860f2b461cc427783a708460bec66d4f45963a3d1455655a39d5a17b44118565074e0e8c13883df265e56faaa9c2150bd6208c39883a6a9bf299c1a18a809fff3ffc994887116122a04557910b8ef64a427ffc899112a4d6c3bd95848d27537c38886970d3a1a6c34986e30e32442c7ff9552a217442c3b7805f0a1214547568524a2170f1c17a806100ba0a14ad1842322153ffe887952d2b5e1dbc28485152a025ad47ff860f1b253ffea6785e70abe3ffaad7c2f52a5a01849dd833b2a02214aaadce5b17a5537e38886970d361a4c37194df0e32556aad1c3c9050a0e82aadd4fd0c16443ca9696b52b46556c3b785090a2a56bcadd85e6ab5f53f42a89093160e2c3c532958d14fd556ea7e806107920a2c142842307423fa441182fb028e2d8c1109093056e2d4aa6fc7110e3253f4a9686e329bd348e6918b1caa2313cc7565365ab5e2e5288bc63925fd3cae1cc84e90bdd389e17d83a9056e051c007442385fa108a34bc0230dc61c4434b867126ca445c795955512760bf42b381492a220a5cb7584e71c4e53bc0ca93f2aaab1594a9d5117a22e0a5cb7584e70bc613bc49e82fd2aaa389e713927507455556a77819516a54d9633882fb13d609c4a7b84e709da1cec0f880630f860504a779154a22f445c2b285671279445ea9d951112793cae34b86712a5a008c3718f2b05ea1aa40f995b9190d3cae34b86710e221b8c88b82972dd613bc71383df29de0654007922b10e23caa713c2972dd613bc2f185df0baa139c8aa8e2726c9445ea7e86970ce21c44a9686e310a6445c2b285672dde13b42f295552ab5445ea7e87112a5a1b8c42986970ce2008ca9d9511222e556c0f69092aab724dc1ac87191219555613891550e7653bc3e1551185fa0524ad68b950bde561ca7784e709da018ca88800caa7713bc23d87390a6e5baaa7bc9eb04e20744276873b05661f0a34bd52d0dc654ec88787112a5a5554a7b95bb103e0bd472d96170d2e19d4339881f2b1232e419d8c7d24ee0184a45807900ea01dc4c387192ab553de388910f2a5a56ecaaa80230d5207cc0fd82f5221e1c44a7b8b1516362c3c3a395cb0ace51f2ae5cb1b291624f4aec95012b9553de72d910f2a5a2364a7b55b98aca157c2b395b8a9170bd40a4948b172953de0f981f929ee15942b393a7121a0064a80922924bd53deac481f903e60bd4ad681fb2c5a17a42f3814100c6138ca7b562d85ea56b4a9686e32916177442885a9164a334cb12c49d08f5555638c9554ac2f4d7c46c95acabef1594aecc5e90bce05042718062ab9717c444355c1962237bc58b55bb8c1e591aad4d5a926bd56b60a48b95074617bc0b785070c19)))) (q (q (ReplayFast.packedGroup 6 0x59f668a92c30a3958de338855f2bb256e44128007031603b401a85ef03861ca435455e58e8646e43948887027617c42f5451d89de345428e93e4813f027c3719524a237199c33488c52166446c2c14ddd8e324bf204fc0fd0dc6209c04f8ddd2c15027e0ae80fd2c6e209c97e87192cfa1b8cb05807d104e157c4538f2d2b72128421984372b7a4d1c2e080a9014e027c80d85e9064617c4af2567d904e03f42c886e31e3a2dc62af8ddd09424ab45b8563780fe01f445f9636aceb599cb3a80769bbb05742af88a71bba22fab05c5911e3937767968ddd2b71580eb0596032ced26fe27689beabcb582caf28a90acb313b47b552fda5fa16440ae86e32e762c8aaf0cb9f05060f62a5ec187032204a2a19d5e12853221c44592c10e9e0ebc55552fd8dc6549407e94290ed6008c757967d0e461644371943325fa2c14a5e8af6a5fb1dd497e855f2cb14bf695685910d7a2c8cb8d84910b524bf2a14d67d02ba5d5c3da85910dc62c8cb8d8b250abe50a4adc51e1801a003c8f08912aeb30d940f58328aeaf1b8cbab9524abb70d94aed575781fa59f4a1949ff960a2bdc54896d50e9e27fa5d5c4e7175550ce391815d0dc650cab2cc5912cb150cea1988aeaeab1014203922aaa730b4c2295433917e1014203843b086e004400689cf00de003c48980330032197ca9c94329bbb10146ee8006aa431644a90567d8b221b8cb2c85910dc6157c250967d0b3d361e02f85151b0d03f638880fcac232c1c1239610aea7102c03a856d8ace15b2ba8c67129855d3655d96932c795cf628385eeae672a1c9b88c4514dd4a6e55d937105952e0e2c886e32535214e33894ef0e76278c35440fd90a60574b9e80fd1d6e2e0c5878b1b15fa5d345784b8397061fa47634b8384de1eac20494c72e661cf207ec15d170603f2ba6d2e115812e0e429815d2e7a10242058b531706445ab16c8870bfa2bc2ad7c4ed2e9256bc5ba4b8382ba214cb9e840908162d4c58d8afd0fd22bc45608b8325c22c3a5c1d4c3103e13b45c1962cae7b214c0ae973d116a5d3407e8eb72e9f1eac454574d90a65cf40ae8407080a2d4c45a9116ae9718745d857499f36530aba3cb5914fd5cf64298af1152e2c6c55683af10ee573c8f38ac090a71644ae786e302ba214c45a973cae8b2acc56492e115a95d0e07190b2ae83003c0088912ae7f2e54961948aa42f485c5884d73955e2bcc5408ad51ae628b2b9ed73b10a158de20688ac9ad358dc0088d68ae7716a459295bd0abe18d48de85a09bbb18d40c895b890a7573c2c886e31bba214aaafd5332abe59eca3c92170e9235b454e92e11545377638f8ddd0d9229bab9cc37108b55cde204902500ed009eaf58026ae6b1e7445341e98cfa13bc0f44e79903e052473c8422ae6739a407e57319122222443b967aae5f19543f0572d8c6a229ab95c4070c7622b24e1c56513855ca656a96d327934f2454f571b8b225c6c59157278c7656d2b92c40b2a1e0044006898aae472b2456a8a89225a2a7ab90c0e900693776ae7859110a637743648a74a6ef228c9bb85eea09f413c861513b8efe1f2c89d8b5cae3f02dc00f571d8cbe2f9400f868891ab235448c571bae32286c6ee8a20ae3316f42dd8ab6ae2f296c2de8a12ae130aac0e38224aaa321f444a43f5829201e20aed70915ea0fd40ae95272a5a1b8caa8571595d616c4566571395e616f45165711892e2bbaa04c21728115c3e4cf8252ae1b0d0c694570b84e20742b84c15d07ea549ca969709160a2bdc58494bd957652f45755709ae122bec5748dd315715c2637196fd2a4a125c6ee8aeeac832c5c55796411531583e0b2816706453cde79b960eae07285c50c8c2314595bf655f849715855bee568849715a95bc63af95ac82fb07fc0e281c1233d0576a96817d02ba2c72aa3c2fb2a8d5ba617d83a6a183065486056e3855a0e8a447c5f1111d5b5e3a18de29b0f179c6c385eaad7b09841d056b5802242aab53cf9b0f4240cab4ec01301995a161b281f504a536d66da9700acfb16a4591566d951a0b9c52d5663a712525a835c3b520d505f638f817cacbf18043ac8e94acaf1dd46f3427b8ec209eab16d62d0bdd0ed63ad83b51ed1594e44389df2cf5593633f94c32c9a003a9f2c0170cfa4f92b26c7a12ccd591e33e84ef137d58f6548963998462a9aad6c4e713d5539e273944982da018a97bc98b0bfa251296fc2fd2b5a4bdc006519f8cc6139c39f4b838cfa13bca6194c701211fe60a085ee8cc70bd4a24806284f70f3416a826903ea0a4a0bec27b02fa0fd4ae78b1b0e862e0a174d23d0ca2231c28d89252c7105f613d817d14921b8c58394e7161d05f613d87f914ca2c6c43883f52b9e008c57e8b07149228144bc952d0dc62b04174919f15e20e142fe8a9725be082c8a9963d15a62c942a9892d0b0627ec331889902fa42cab1ec55f2bb224f4b0bc55f02920bf4ad68c21075218dc137800ca04b19fc17d9024a33f0fd413d8a4915fa29940f08b1b2b9e4fbcb2342e995822c6cae7802315fa197c52486e30c1e2bc41c2946d0906187c3108a970abe5764b0b82e92c7a15b449e915393d63ce427393888adb0bf4ad642e994ca078450289c112f22ab49f7915305d215b418242e983c221c432f919f103a0c14105848105d602fc1745647955a37a453f56458f1e) (ReplayFast.packedGroup 6 0x3b9a04fc09f0e2a0b84bb68b092f1f2aec41889fe85c3027c38a82e0a5df3a8c977578d867e0d5c50a51619632210c8b0405994a2016453457879d465b92bb9d00714415b7e1ef9006abab17c4b624bc393be29a2170c2e12eda027caea8bc30abe1c84adc85bf0b3e46f445995d72ac65584b7097870a852f0e17092d52baa5584bb6809f1d461c845e18b1715fe292c5408a67067e0834b6f977b1dad5b7e8ba8b109787027c39092d52dc221dc5e18ab914ee2b2c2a98ee515f25dccab14bc3813e1c84b708ea325aa1b8c5e1874f1b021d3c32f87211d4621dc6b78a571bc628ea6c0ca551bc628e25e1c65f2dbe2f0c4598d80adbf5b7c54a578b801a244abc4d5612bbe1c84ab086e30a861d3cbc38a35150a469c5284543952a291c531854315555e1e3a78026ab7756ec54355d5813e1c84aea5777867e3c62139c27310865ddcabd4273aac245848ae8b7d2f0e09ca8b0d16116315e1e24b9351a6a22972bc2c2b104495e0e58b877b163d5e0657d877b16015dfe54c8b1f15e628b45578a672c863c32bbec5150ee55dde58c827384e62c02b6eca69158a2b5caf7cd9d145d5756bb682e12ac253b6a8b94ec8c8b19d4322525b9156229caba925aaac7438454754d19cb61ddc58942e1813e1c54170544782c639929a0c9bb15013f16b688a869e3b003cab14ce985ee40f2170c09f0e420b8457f976d162e33a478e8b1f0ef655ec2af809f0b7e167c24892b485c333a478e809f2eda2df49a087212eda3c7458082e12ba93c7604f87210abe027c2df95b90b3e3cdc99e84a1093a46f441288b310be511c33f8f1d1f89511e9ba8cf0a683027c390976d19d20b842af809f0b7e167c24886e32682125c7ee5341961a2c64523908714f90b862af809f0b7e167c24e84a11e6e56e4a688fd5104a4cf49a0822126ea1ccc39b9447081e0adc170828705120c9a5becb7d153533a6a32809f19d22a645618ad50aa61c84b6e9533162257bc54056dd99d22b54424976d1532027c52597772dba5dee45988ab114e1eccbaa577795aa212482acb17163e529ca818c6699d333a482a8a93150e2a3c9708a8ca0ab027c390976d013e4154a208ce92a66519437197772abd5de65688abf13462bbabbbd5151d5e519445988a70eea5dda5e1ca47178629f2bbbcea32eee35f4acd577794722f0c5374ce9813e1c846745773916622ac4538405080e1eccba0c00d2e8156ee55f86cf15395106a329773160133a682a94652eda027c3719441151228d454d8a8f258259ec424865f14d60834add8a85068a2f0c3ba888719d222baaddc8b31156229c20284070f664c8aa20d055013e51045808a4114ee56ec4dd8aa4ab7722cc1b48cf31cfe22ac45384c7080a101c3d989c3001a56eaa20d76d20aa519404f865f2ee63a8cbbb94410e9e35b443b92ceaeef1b8c45988ab114e101420387750f6600349258bc3223d5dd62fe9428aee721dc58c92cd958a4b3457a5055aeda41545becb7d15295dc657d8af915d23a145655055aede51fc82a576f9126125cb46cbb72d195db638d809ea2d32b2451d8a9f22d22872bb5c3f317595da60df8036abbf2a3ca3c95dea2ef45dc51d5767acf65b1abb2d4652abd58b654e962d150d444e8898a86aec72b5c3c28ace9aff35fc580575d957a1e1456256ddadba2abab3aca9d2c5b29bc4d78a38a99316b455f4117914e045c455547d8b2220729c8cddd2e552dc619f8a64822f214492d409f81fa027c08b8b70a67b179c99e85ee96e32c545878b1b0e8e2a5c44095012c5907c606e8f44822f5d74338800b013e057458d8117104615942b38ac1127a5d9c0f887b515e217f4afa822328fa07cc429c72b03a107c604f9767022e2b044118b1b2eba002c0ae9765114e22bc21b885315e20fdc5b84117813e5d74005815d022e34545ba85e90bce139c9c887b516a6051409d81f0a723057408b85e709ce17a45ba8d152ec6027cbae86712cea46e409d976916a52dc62fe95f4822f027cbae815d022e2c6c3d987b516a617c4338967d2b3a57d208bd7632eba19c4005809f01fa05745d5976716e25324bb48b531f5a101c956860d2cfa05bc0b48163095e114c0cb9391022a045c2675769880a22baa64c4ed29915d9e38c975caec75d74005809f02ba5d9c3d987b516a65d8c68a85e90bce051409d84e703e324f403181f121795d9e04f8aad16365d743388a9702ba5404bb18d1516ea17a42f384e71ada1d0cb3a5763aa02027cbb18b1aaecb027cb4d57638be20e4ab8fc0bf2e3d5d86aba8f2caceb579cb3a8b529ed72eac7b5575f880a101c5a9575d813e2bf407e8b1516361d3c54b88772b9e58b6b168ac0aeb714cc2795757a8822c12b9dcaed034a289ab8dc0c500e9506637194189cb3005c3398e58ad772a1ca6a8574ac6f016c54f557580fa55d2ad4c36114250586146816100c54d06adc934101da001a591c59116454d06aec80352b714bf653a8a6f149e343c50a509381260f849254f1daa3a13ca6eec07d00f61efa6a5c7b31a95214629b9340813f164437195011e3a540407e9637013e377497e86e30abe56e473795a9104a157c2c888510b523cdc8494e6f814e39bc2f785070bd1027e04f859102ba1b8c29b8533267e5aea9c8c5c7272158dea8092fd013e05743da87b30016164437196371e39)) (q (ReplayFast.packedGroup 6 0x1b9443388650b8a045c176833b06d20dcc51697872b02344263bc6cf04e631dc19d836906e65b84a328fc519124e0cb6a94790bfa1d3c52d8de3147d322664496e09f8b2ae452a8f19147131de0c186cf11665ed2367c27328ca1b3c54c8ac315e62abc58b8c771a12299c1b6836f1502292c98e8a2c9a132abc54c8d09145a0ddcaeb4d09875a0b9c19d8d0898ef1b3c5578a99013e21ac2e28a2d23662a044ffc34707c20bb4ab246cf84e631dc367836d2f1e558c63b86cf06da52841398c770d9e0db41b7926728ca027c4ff855f254e4ab486449ff93fe17f4a338ea329b24b0450b49ff9f8a2aea367d4652bbe09cca3289ff151a2bbc3678aa293ff027c43585c504e651944ff91e50bfa09cca3295bb101250a2addd1e5013e21ac2d4827328ca56ec50b8dd5258329ac94bca85152a1b9496085fd068e5dd440a8a8901ba53544ee89510cbe1a24b5d833506662e5c5bf8481016a4a5aaddd1e50bfa09cca3294d990ee50a28f2c27328ca56ea63bc27318ee2ba48cd8aef15462dac52d4c7784e631dc43b92c12cf62a147adce2914a131de13994652f5e4792139c183013e22c45e688ab222e1eac433833b04e60da41b99755080e4bec00680112646003c88f8f19122509ce0c1809f1d3616fc64b8eaf2a6651941398a9915862b547518d71150109ce0c18c972ec9060ea32818318ee53b4bd5946529da57e47ad8a99163e2abcb2194d904e640e453354d986da37927add46529da57e45be8f5b04e60ddc96a94d92f36125cbdb4f5b867651941b695171eb65cca63bc18318ee57e65798ae915d65c4457a54ed86d20dcca764c778306519463b89ff161131de63b91b31ddd455e51790558bfa343a7cfcb1f294e5542644cf9f2ced31de0c191b320aa060c5be94412ede5e0474b8aca97e35bf455c4183a8ca2fc464497ab03062bcc55b8a8d15ea2a8c42183af18ee296cb36956d22f20ddc5104c7795ea210c551836d135f29d44d78a3e8307545c6448bf128ca060c54c8b1f155e590c63b8a671a0a40e67868377145931de54c836d150226bc52541838306157c6448bf1207251947e791572f5e31dc56251578abe0dbc2f485bf13b616827adcf5b15622a0c4d78a4c9eb717f46118fef14da455c51b4d3bae662a1a0c1cc8917e2519477797ab03062bcc5748ab7151a2bd48cd8aa31592197c2a98f5b06de34ea0c1d5f92f7a5eb42fe81832ada5ee20c1c37703055ef619d836d06de060cb3d85fd2e6532268d98c889eb759b440e4c8999122bd45f8809f1eb62b245518a8d1a77288453a82ed1a755ede56297b195625f1c5344c779f9e2a1c54e8a5505ce0f8c2f4812d18ed5ebe2fe96c4af5b5eb47e78a871566358454e57ad9f9e2b14558923714d15eaeba68b08991346cc6444161a2d20c8c192951d02c146ce04f8dd499132fc477795f917e246ccb3d85fd1dde2b1454e8c892da546ce5f8809f10d617140c14bf1a8ca027c45b97ab17e20cec1b983752a2e5e648d98af315d22a3452d8f19147d46ce60b97ad28ca5ebc2fe97b097e3027c5f851698142057c0665039aa2e45a445b85f128ca46cc81c897aa36717c4b1c5039a072157c8b488b70be2027cbde859f10d612448d98a8f2f6e5f1452857b786da28d453586e9041a1a428d9c09f2f7a21ac8b488b70be251948d9956d2f8a0ddcbdb8a68a36740e404f97bd10d6157c2cf92c322d222dc9a692671e6e127467691b30a1a18340b696071b1a3aa2bdec5bf20715ee6a3297c2a07345a445b85f12f82060ebdc946728ca5ef481c8182af8345a445b97c12f962a2454d861b2a063fc2be5d7cb06de0ddcab657cb813e21aabe0d7c115122a6c30d95031fc95f062f897c0af930b9c6d457c79b5228babe2d4652f865194ab683772f6e2c7c5588fcf1be55ef6bde8a86af872a6c54c95032d89563e58f8aaf2c86563abdfcad52f6736845165169813e5ecc2f888671d8245a2bdbcfef2d8e28b45578f0d14cd5cce7c79732a2d35edca328eef2c725efc8b4897aaf7f0ddca3397bea2d355b41b79168af835194bde81830b52171481c57b795122a6c54c8a6b2f6e2a32bdfd46512f651940c197bd1e9e40e20c1d46503062c7a81cd03915022b54a5391d7145940e681c8c231ea62a7a81cca71207229b2bdecac32f77308c54e5639952258e458457b995122a6c54c8a6b2f6f01545425169a8ca5edc8b48aff163e2a0456a865f2a0635c28b4c1831f9e3fbc61b9168af6f2b145598c8915395ece2f894652a2e5eccbda836906e60dd4bcc92dd1d825ec296ecae915ea28fc57692dd14e95ed604f8866af67027cbd982d906e65ed40b7816908b95ed67cd860d0a1a1ff2bd9cec1013e545cbd585f12f6a0dd4bd957afaf5e2b52bdac86f0b8a5ecebd897a7956e5e9c52d57b1af5a55b4a6a8a511a1e285abd7d2d515fe2c7c32f95031add5eb6ab68a86af57027c5f957a995122b2454f8f0d14395e9e5648d9d14415d5ebab8a9490c7218c26757a5954a45d451b57a3951e28d4528917515255e8652e874514c106c62e281b0af3f00542b3975b0bdd53669ad94d8af3b3d4c53b579b954a2a3c52e8b0115d243c45115799870a2a42bcbca4d22ea2c4abcaca9116162bac53c8f5315995e4e43e8c669b831d146e0579196122a44b6a8d16aedb0e7457542e183d6) (q (ReplayFast.packedGroup 6 0x54c6b1195311e895a2e5599681a8ce2e62939c1f324e554c68a7877b2a61453eb3b8aee9e8b027c0c180cf04a20da44a68fcf2c463bbc5858a9b2de62b1454192ef0ce2453c17680dd276a29341068f44a76b07e49ae86a709124ed2b11c09f019e2fcc1284f9f8a221a8a679ca69220a3a5a66fc43b04b523b61068e5c84a34b547519595019e23b454c8b0915862b54540855304a2337cbc18f9e99bf5deca998ee5162109464768ad515862bcc2d59595019e060c04f8cdf163e540c12886710eba1a8c2ab847d2d0109465849595162219941284cdf916e22ac88b975491db337c67988ed151a2a24b3b8a9a91db33ccaca962319be33cc4768aeb2cee2c2a476ccdf19e63f3c75195df2cee29d44768aeeacef186cb458e96abbf2bd4ab7cac5221229a2978c5c525e154c674b8e8114e94bbe57a95771af93a86b3b8ac499e7337c0678183013e22cc45588a710ce3de46798405080e0dd475087b32add3a861ba80430eea4b5475195952a661efca98852d09a211f47508acd15a228ec37692ee9d430dd419d929b0aa633047508a271dca289266fcea3019e060c04f8cdf2e66577cbca57338ce21d7435185572e225ccc50b8a872eeb2a34b3d94d52ecf343c5285733ab2a0e12b88c8b71a6e0b6426087fcacef2adc7a98a6e8aaf17142ab55df813e033c66f95df151a2a2454d8985152559b630d8e34ac475b4c52b869715ad577e04f8183019e337c7519595098a0e1266fc8b71156337c4339117080e0dd4ab7c01125f64f84007800d24864bdc6ce898a984b07e41b6927304ba09641678224860b02f42d78c25207a0c1292dcc77068e284a067c0cf0306496c5578ad515322a04139934d928e28b292dc0cf155e2a6453395951586027c684886b24b647961d691e4a4b7171451640cf819e46b655d96d5106258f288fc0c5064543e62a9881d1aee161c3338669012e2ed446286c50efe2d72849d5331be5399643b8e649ac35a3c4f1873e819f033c7e78eef1ac22a3454d8a890c363f926b0c09f21263584878c5c5192135860678d611062214c8788ac9154609cc53a50f1906217f46118a9f14da3d4c5584d619f9e2a1c55b8ab3153a35845625093819e424c855d5952ecd424eaca80cf1dde027c1c2825f1f0317146af425fab2a097c429888f1b7759b4af58aa322f2296a447c5fd2d8d214e5108dcb1431097e55b8a9d158a29548788a1a819f060c44780cf150e20c4429825f128f0dbc876425f813e060c5448a8d150e16aca6a967b04be207c2b38565120e07cc6dd425f8306191412f86712cfa209417c890684bf027c0c18e5924b6097c4309267128d214e0678a8514a22a1c4478a950306027c5358e5925aa0cf46d48a1721da17141bb8947146a00ec3768da6870f2a74aca83af1f01033e43b888f0306027c42995bb070e325472c894724ce033c1bb96cf1cc940f60e990f89ccb20c4b6240cfa8ce033a72cd2ad103e33ec2a7852d0711251e26a84d7235a14dc1c4d575115d0e1e0c1888f2b76214c04f85a90b8a21840678389103e208c2b38565207a4d7403c8077130e01d41c3869a8713027c32292ad04be19c4b3e9565104a4f7434d82f92c4600cc01b8077130e4f4c1c3c9bb223d097e322809f04be0e240b0882105f2399402f805d02c61dbc1c385e6871317a42f792c30a0e18349a6876f02da0c8c41082f9070f55bc351425f80fa3774457818d2b9a17a42f792c30a0e1dbc27986730d45033e04f95eb1cb2207c2a885670aca03c4b3b80cf07be579445781790f6a424c03a825f0d4a46e4394813b0bd605a40cb425f83da48e482a90a6819f21dcaf58e592cee033c2b28567103e4b541ea83870712097c09695df115e05e43da8947248644ac8558f0d0125251e96a88772bd60e2409680f11062027c0cb8075036e05a42f587290d4a1a8c0f6847d2472429c4a397a8abbf207c45087410e7617648dc817129b3061c0da4e59abd653641ef88af1cb2577cb3b81790f6a424ab3bc8311f01579650c83e11429577e04f8ddd02760514338967d237201d441281c30d4939661ef88af0bd217bc283860d0a6605a472c86710f6a20948498197015203c2a6cd2d52bd621dc1c4812d29b157561398a20a9b320c4a6c55bbada25394acec37721d953967c78a6f153a286c1a394a090a7223c0c1809f10ce22ac45390e724b60cec1ef82b50ce25284206818d29ca0db411195651046159c2b2807503e6214c35255658ce259f4ace54e5906219c443b837929b2159c2b2807503da579435254d990ee57542f4488f8306027c5e68e9b11621eac3d485c511560f7c4478a89150a4c8c50b94d914d63a74528488f916222ac1ef8183013e219c19d8bcd0f521eac64b840d030e0634a5094d91062223aa6cc8b11156027c4338bcd0f521eac64b8ed50446536440f88230ace159403a81f317c253940e854d9831a57342f485ef0a0e13cc339882506221a9a447d53307aa57ac1bc8e59103e159c2b280cf00ea07b45f086a502e21d0c4474e598bd217bc28384f32f3e3962a50cab7153a44b450d52c190ee20728f2c2e722f14726248853d099909ce1f082729913308c5364c77867a0d0450c46cf953a286c7c78a6f156609ce17691c88307027c0c182730d9e22cc453877518ee2a645848ac315fe5dec58b8a810cbe) (ReplayFast.packedGroup 6 0x285c38a88330602439c876889f06ee5cc43a19138a50720ccb3c438790660e1cbcc979b2f290e1e69283872c5a4a0c88492cfa1da0ddc853528390ee20cc967887722122bbc5b58ae8870f18e46928301070e5394add8abf15725b6c3a786e52a6a5e242e28f4f008211f444f84d309ae4a0cb6bc50f0a9d0e1e18083869a4b0c046928a89150e59ec8558d6f951a368450b86390c7622c499187ab11520a9c6b790e7151d35be38d8f4f0fea5b5c51a4d2590660b9c43b8d252f2a35bcbccd6d318462a7abcac60f153a36068a18ac49a4b349431c863b06023604458879d115258b4873887722122a8cb5a8ae928ba272c1538743147e1c743fa562d860257ac17391092f293606458879d1152539420682a721ce2ae46c0871d2c5936063fa87431e9e3602692c8331a4a5ca4bcd883310ee0c04b6292170c1e38d45624d2591623494bcc96092f3721dc17388331add5e66387886729ca0ddcb3a455d8aba2072bcaca2122f22a8a692c8332abd23be16981f7235d0c3633486670cbe20e46a383ad05ce3494302883911ae236c46088ef016e0c24186835103c95e3e02c91e59582479454b5787907202fc2ff8574a72706b422d51e5a7262bc2850c839209a1d4c46390a1017e15d23a9c75303c62f921dcc83907710ba601882e8a237205c88d506b907247923c6c82f20d51e2e3c6878aa36f19a48db54ff912653faa0bc75d282d378617e8de09f870f4c7e1420b9086082aaccc2f92b3152be37694ae999f164466745d18aaa1742a68c7c729a15cb63d6972d0cee319462e88a70c7e01cc156874129de142403893170dc1513e424833301c60384a2743b986a60ee2174d06305d1413e2d5904eaf0321346b7511b9016446a71bc84d1c6d46de42691b6860b20e4182571d906e5c726c9c8931b254b7e0a492dea72f19ec9cb577b908a319ab5bc8391aed59064219640a057224c8155001a0025adaa0bc671282d5176419945ca1b707e486d51378b5644da163c089058d37864108de0a70321cc9c04d2b87fe34aaa43c2f5290d36f62c88dbc9977164465d49838022260a368c67b0da14e161389384973b1cc45ce4fc380ba3f0a936c82924d936b64268dac9f330bd47cc4b4b8b222d2a1f5c84307d545e641c9178a3c300448f055af8c7256ba1dac82f076959164229644a3a70ffc8e94b63aa9a2d8a105c6e90415120e4178482996720cc659504d906a4132318c631207d42c603090b0ab33017cacc55b5832a56d2a1bc665286d174643a85d092d716e44b5575190624b6a99ac01726694cfe31a933eae9b211c948532d8b664cb2670c59119c1328e2c88ca29e6f208c79b56a780ba5a9ab86c5912e195cde3da9736ad0b0b4cb4254d18d5a5342aecc5652bb1310e6218d14a95b0bdca564e458b223912b54c82b1c414c1e337930690831b9c42053118cea4c42753c5911d4d41c642390708ee316443b84d838b22360a805c67f2015230e2c888c2990b164464248578b22215a42ac59110a92f6e2c88bda969b16445a653b187064ec292dc41924b52cd61808b34aa07207cb5453bf85ee4efa98ac07f26294fd64499502914b22949fa530f85ea4c3a90ac46b24294976148925c841f231c46b8b5d041e23028d7c371235d5b068928484acfb02fc2ff8a02ac93021c044842ca26f20e489b56438c3a06760ce8654841f1dfc10786be91371df45ae43eb87d61e4444d4edb8f12084c76d563788fa363ab11c75d2ea155e62fe922ea727442458d5319953a332c52a51b3ac6e2ab28d6c61b2521458652d8a13127e293a72cce5915dd40e62df85a09fdf20d46bb4f638b7e300a786c6ed1aa9396655f8ad1145229f45db91d89a9b17144324d3b94b6284c527893f14d13426bd48a56911f2adc54e8a551e1a286a0c1c5650bdd033e7b18ab280b3033c2af809f236601641b483732b2a060ca8b9799111e21942cf88b709224584abe83850ef629ac51a820d135f1bb4362488f8b7e033a0c1c09f1166305a02cd1b3019e157c0c1809f00b2499c68488610b42167c44788bd1cb24cf48648f370942321c755488fa366342443080cf0306027c458888f135e592458f49af813e060c06791b31a12218444788b100b2499c1b6836f067626bc8d6488f8abe59f444749afaa2e34ec4d78a8515364c6454949afaa2e34146a691cb135d35367f795789a13033c04f8c169a0b2ac457a8a2f21c644b20ded595158634245334059819e157c0c1809f0b7e21942d0859f0942127402c88bd267a341433888250152334c0e181c90d4e1a9425b87430eca1ca445783df037a095caeb92392b2a5d340138a8514d628d44258e069a0b39bc75584f328a2094202cc0cf0b7e027c4329595236622c402c8a9915e62abc5338b1f1a0a590c81c488f8abe1684338875d104a1a9405481c319a501668d980cf2b2a5eac2af85a101aa3f3caca9517111e0ddc02c83852cf65b02447d517111e2a1c54e8a551a9a29ba8d9d1b3019d309693981f904ba09641668224935f2bac61289aea63329ac6ddc3e91415223eaca888f151a36ec5104f45955636a451442518a121a8a067c09f04a2033c1b4894d1dde588c98c809f019e09441b4894d2c463d145668ad115ae4e4c53855319c462b3a9c9c77b27253d167a296232a6259dc54655319e8a588ca98967715d5))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc4bb52398aa616a453e8b970b8a28a2917c8b32c3a0da4bc4840511520aa422d84550b8a4f7a8f2c0590c7618e4bdc97c12f5a023c9158ea327c2492ca328ed190ee35c2732c0590c1e294452b884903ae298c732979314d1399602c8a5114ae21240eb8a6314b618e431d88b325f644ac45487b514c22954aca8d6714cd075eaca8e650c7218ecbd6912a812f025c0eb8abb10065a4cb1c41d7812e205c0de865f1da22a245288a8f00b2183c0eb8a6a9da3025c0de91e500b2200c3079729102e48e49179283154629b42d589471da14a0e9418a75259e5752941c8170b56442c5408b97269948be9178ac2a473197c55c8aff154a442c57451e594aa296c5298a672217200c40883af23cd214eb2e8a7a812f025c55d8aeb154e2a448e58b08812f06f44298a511512212454280590c1e29ac8f28a95012e442c54d4097a3ca2a5453594d51512016430786390c764c8c14a9239146a025c54781d7951a2a1c2d59282812f2a1c41a8a89151a16ac42489dd12a2535454c967b0f7a5aec861858303ae025cba15239951a2a2454385ab29aa48e4941cb97128e285a91cca89150e16ac4248a8f106a31042e28a99252e285a8f2ca6b15122a1c54685ab29aa01643078a99172e285c6928a9b1f9e3fc2853d1431545360651b94af14d9214e0de88531b013b465cb8a189913288c5cb8a76914b26ec508485380b222943078853155e299c54089bb149631042e289ff93fe28b2429d1e524725b3c76890a710ee20c4429836f21da50a4ab148538b5620c44298c88a3cb20c4b94883110ee4a0c62085a90b8a4794429c55310622e5c429528390625ebc52d48a580b222947779282a583014c57952838c1e4a0c418934110624b04bcc534185da47965369149184522968f2805911623b5438d88a5155e4d0452548a58c7218ec458889310ee20c44528c05249653949f048a59062229420682a728b61d0c3fa545b90ee35b4a2d8886a9cb0bb4bc051e594b6299caca95789b03016430781bd153a2acc52a88491b022b0c8f294e52b762ae2a72cabf153a0ebc417874f2e6148bea7296d10b8a31028f2cab3109222c476a9674a1eb1ed445a82d10eba43d2855caf1245e2c6a0dec1bd23c93dee10890b29e2b197c4088acb2ef62bea35bc3731e290e1e35b8c9884bf27cc53841bdaf1e0e1cbc8880b1022183c180865f0cca06f412f8f7b15362a3c54988950ef62a5438797329ef75824408880b037a097c4018f7b060242ac30795352bbe4424bbd8aeeaa6b204458f977b162d44e658f9783112942ae3078ac518ce2afa7bdc3011ccb1c6c1c28da1916e0dcc16c8c6d0c9206547bd425f837a0c0412f90ab15310c364f1873a84bf06f4405880306020e14849830104be44e20dec6650c7218ec0de88b3061a35be54997cf26451f8e56797cf27c10c364598665061a101445487b51622485c68b430d801a0044007922b25ee345a0dec7e32f3619940de8a891526368454c41bd9ade197c18681bd15fd0c36180922f135a2bbc4b289f115460c343038e64a45f200c40883012f5d35bebcf9109135a2bbc4b289f115460c343038d168fc75e6c31d86390c1e1f8cb3d8d6f15111f8e45886650cbe206432e87e321ce2bfc57485fd0602200c91747e3af6e1f8ca41d49515a91f8e3f1953529062a92bdbc093248636a4915579b8cbe2a1c55c95bb1585565ea728ac2aa6b54d46024387af225e3c30783872f6e565c777979b15122b5cbc98ad0af37565cbdb979b2f872a545468a9b0ef63a5c54c579baf86565c77788392f355f0eacb8eef2f6e183c5438abf2f262b12acbc63b0c725edcbe1959715125f1cbe857d3952654cc54c967b1a0d5f4650b967b1b39565ebdb86390c765f0cbe39596af9f101493c55978c7618e43079596af6b5ed49215597a8ce5f3cacb8ad4af9f20e445985532f9e48acbaa88a90f6a2c446a08a80af9f154c88497cd94425f2e5cb8a74af8722cc5439789080a22a43da97c2af8f0dd42e28e7eaf872af455f83012b2a2b0c1d98f82af6f22dcbdb8eef1092445c31d97ad27c15edebdb94d5150e2a34b3d8d0f1c2e285abe0c6390c765eb499157b78602565417397b72f865f1cb04979b85ce5e6cbe04e1786ea171470b57c7af86565431c863b2f5a4f8491592c18aa64b02be1c3752b2a22dcbdc838505b21c746368649032a4e4abdcc6390c765eb4bc457b78c1e5edcbdc83012b2a5f0cb04d60915a95f0ebe197c5944247e453a57c385ce4424be0cb1f150221f4bc057bd945e2e5c54157b99d422acabdbc60f0c7218ecbd693e124865e24bdad1f924955eb62028c04af1300340089788870f0e1c3ff88492e513016458974e870f5e3c1c38c0515315ea63bd974d14d5424e2e280410e4240b4324819303123d2a602d78f070e424c60241bd860206f48765093860206f479795d6980b5e3c849860f0602301454f8d0907c229c2602cc052bcb28648fc8a6c980b519c602833d06a62852602c83905ce30148358553139a579450a8e9f05ce1254249944eaf3f2abc8358a2caf2b0ddc78d5789801e262ab6dc777157958b61d69178ab1f19c4a9ac75d29dd4a0e5579143163d44e6ac78af2a1270e1c5614d258e36171474d4387860234941c38a89150a59ec84990ab1b432a1cb3d8a8d150a0eec94186711b42) (ReplayFast.packedGroup 6 0x394c94e85749f03213c04b8a9d15722afc5b58873157a4dfc7c054418f6a09bcb9b867d09de1d027c0cabb16d621cc55e88130dca1d3c32f91a71d2228e423e8f80a6ff18e40bc84ed0f662f74aa6954f0bde4b0cbbe839b0e793e065598abb1092213c04b934d1f0222bc2b687750f6a1af4bc48491028e270c8aa898a9f03183c3908a6f1f025a2a9a6c4092e490ff6afc934d2c4e17f41fe8e7715490ff62fe83fd1cee2a9a1fec3fd2df54d36afc8ac515622c0458c85fd1c270eec709529d94fa2804b8f8de8a45f48dc5b58aee9ef74b0cbbe4e7d8c7643e2185c30b2aa239f403f807d06163bbcab0884f012e4d3458f8b0915862bfc9bf94c109da1e7c5ee932f1ef617c49b285ed00f2050433e97489ef7529c504897d155e2bcc58f8ad51ef62a02487c4ed0f3e37d45ee807887fb16ac2fe887107fa243c61b4e7d861655444278097061654d4324818f032606540b9860f1dde558473e8ad5163e2bcc5848ac3155e25f45048aff0cbe48bc54094c11ef645542f8932f11f613bc7e9914f85fa3e748d5929d016139f673e8871229e21c477795611e2a524c438945b0aa60e0c32f944107fb21c43ee862d133a278461b8e9705424a341fe5535861654d4aa8ca5714b6294c5338a6900aa293aa9ac30b1dde55844278097269a2b5458f8af316122b0c5578aff294e4dfc40a94c1150216ac2a98a0912fa0fa47bd85f1172a34544b181b929cb0cf41f3923f066657b42c14f7b87d216ac2a989fb07ce48fc2c182131ef54dfe584865f245d4d361858e7d10e2453c9a6830b1cfa21c4ab0937f29272a94a3c8df2a6ff21c4777937f28b72a9cb6a8df2a6ff154c32f937f28834f7c53a5429913222541ef877520494f7e4388dcca6ff21c43ee928d14d94d361858f149beb19f46fa4e7daac22ac45808e7d150620541dd833d26832b14a4d8af50bfa2b5cb5b8a0d1392524cb8f83069cfb2b1491b8af49863171438d886a8617213c04b8b2f1162445c73e863b186244ac0069789001e0c2c69297b69cfb22c459795611156102c73e922aa6472a7c967ce7715a91fe627687f92e914a5e8878df2a507443c5628af5163e3fb46be5279aa86529c44a5239a21e222a917cad515862a041729780a29f5b4c89ecdf3153d44ee91580932d6a4f8402a924aa1f301ec0a385e90bde141c78592c30c1a0e9c0b692df1f5a13cc00b82749f5b13bc13880749e2b2acc768cab7153a2b0c5378055158939f64588b2f1156325ca87840b001a0044489893925ee39f25f8d6fb15950fbeb378a8086732fc456241bd90ee21f458f4097812e06f412fcb1d152e51b4b2741bd84be025c59281bd14ca532c5698a7f152e3b445838f150cca2c3c7d68b150cd2206432e8b1b2a022b042a98af1138228144bc913b0c1e187404f913d14921bb410681f1145643e419c858707de0d9c93943ef952e28144bc83df07de4f4445790b30f6a02545a9893d0aca559287cc61d0c3217f443b858121f107c610681f0a27b0d94888513b938228144bc86690cce154c2c280e1118244f2888c1f90e321a9c939935d09125afa7d6c8b50f3a588cb9590f516a53c5653f8ac115e22a5c7688b1b0bfa21dca808553160e270450289790ae211f42ba80b31d422c5471189a71116351c7ac8b0f0e861d541d586710d46231ca1c86e314922fdc89d92089da329fc5838afd0cbe573c5608ed116353a8645a8ea1222e3adcbaf974e9d4322d445591172ebd39960fc927319e535c68d8882499e7097412c82a50449097e04b825f163532aeb088a48901735c453f425f812e2b0454b8aad23962bc20ebc6712221025e0de80590c1e025c12f81d715765a4c7328b091006204431c863b1166273cbd68405160a22a43da8d071605075e04b81bd03ae097c32e80590c1e197c332880b19562b5457f8b112a6a0da46794cab837a025c12f81d71956202c332865f0cba3a845448a8d1f5a2a3a750c80b00b23f6c7ec86651006197478a8ea115ae5b4c5678e950e861cec4f1914c9d4301643078ea11f5b01647ed8fd906d21c54939967716264ed47d68d1b1eae192411481950312114a78ac0590c1e3c54a204cab837a025c12f81d70cbe32ac0478a8e995706f404b825f03ae202c32f8811011e32aa750caf513e629d2655cacb14ee2c046558ae899e71d74b11870f0d461924246819504520142405c6650cbe205cb0e80590c7218ec1b4894d11661f8c307871510152d669bf97cf2d69202e2d4929683af097c405805914be294452b8a5b03ae299c3328a6119e618e431d88b325f649e4895425f80b2183c12f8aeb15762a445848b591ccb5a1c5854b5990ee18e431d88b3139e5eb42028b0511521ed44d387471605097e7328b591ade097cbe18a8884bf2d646b78eef00b2183c12f8b1f2f06554212fcb5900b2183c12f8b5900b235bc307922f1d4221dc777923918ce453a91cc5532936251cbde522fabf25104bb7979ca3cb1304351425f84be2b5a6b7c71b17e534b670b8a2c96b3016430786390c7622cc8f2922f16b235bc54a8a990e4a20c4be94b5986d22534459961d245e2d643f18ad115aa5b4c4408d2c96b33a8c38a855328ca4a0c43b923916b229d2941c5530b524a0a91cc5530b5248e4941ca810b8a4a0291cc5530b5248e4941929794ee2e5c2e28a22a507)) (q (ReplayFast.packedGroup 6 0x41c2fd83fd11ab00fc46a8484885b20e42d58c291092154c51789cd0c36160c24a849316ca28520eac1730172014caca81d513aa264452d842d0dda28c4ace8a13149e2dfe0d285ab1092154c92d80dd23ee161c5bf81050c3a1acc01f8337119e0f94471442d94ce296c729847d0b5617f46bb894b1322212434183fd085a28c41618209189a284c518871521da293cb72833b041a1974733822e989b02d45fbc8c1122a5b02216ca6714b6394c1fe85ab0bfa35dcace82270b56252c4c88a13034a02d4527925b1e8e037446093d90209075602981730172075457985ab17ee1bb42168a4a97ef28244be884917ee292c1a88a81060a08340708e5c97ef2bcc2d5842dab3a10b20eac173109e025c02980b903aa2e345b48bb18e861d1c5768671253a352c5dc96b483ab0eecaca88490aa644642fe8e5308fa075437186ed176228cc1728de903a61a9c32e8671103a21cc5224bb1ab3a56542a992fd07760b946f481d30d4e1974338881d10e6289a0eac5ab0bfa27ec2a9884922e2394c88c8c4d07760754aa883fd0d7b1a0c00282091e8e28ca232c20900090ff6424849308ca1af20eac47d0b5627ec2a9959d0e2e56544e692fd10920f9c6f481d30d4e197435e86bf17ee124c5d8417382e63b2c0b980b900a6075457988390aa616ac6148d7283ab20e4424855303aa371457a41d59ca611f40ea869319b107562fe83bb107248e20b9c1730172014c42780972b2a1aec1fe8d9703aa2bbc59788b1222e180cb5a4d978dc62c5c45888671a4a0de20eac5ab18521aec3718849077644642fe8e5313f611f44828d251402291c53e83e71bd208340e981d5247e1a9c1f2865d21661b1a482ca29165e22c488b8603248505ce0b98ecb02e6212405c85531072395405c883902e6154c02985ab185224146b9c8491b2d241641c83bb0bfa394c23e92970d264ca444546938e1e075a0b9c84f012e1aec48280b902e635cc3498d2515dd1a4e2d58c4d0d2535ce6928b168d2716ac2fe89fb1a4a28045238a7d060b2124104820d07ce1b1491f83e5216505ce427809700a6565448280b928ce30a40b98aef14422bcc3878b2f11620d4c1dd911722f20c14b5a82e3103e39f20b9c42d109217f488c8e5313f628a44e68a1108fa1c3c59788b10412075c88b8a2724861994a1b81730d2524164828d731d97296c98d8a689ae7241402988490172154c41c8d731cab2bd45798dc594ea0e1e172833d070e4f7a6b9c8390b5630a442485531ae6365e5048b1f294e160c24a849316ca2a026b9c7170bfa394c23e929703ae336674b8b1892b328846d68a74920b02e4029884f012e0ff435dca63165e22c488b912b0c0718ec300c40b11550ff6ace959528ce10b41dd83fd1442384c8bc442d945a02f41a98d7287fb1c5c42485530bfa44647298a2908fa075c51392fd0cca21cc6e640b9909e025c0298abb2a6a295454e80b90ef62b1421686ed1472567448283fc885b2aec561877d0efe10b454e8a3905862adc55d860101ee28e41a889a113ca29bc9b883e71b8a08d2300ca9d0776099a216c90515761dec5628a9d2b3a0ff63ba8a1b06a629bc1fe82e51d96471a1feca1b109229bc1728cd90d760b2a05cc84f012e014c55d8a9d156e02e4562861b07f907968508ab681732a7455b953514aa26844f289592b2a2b0c72a81e50c32187405c86ed1472567450d8353034a10b471486030c023982216c3bb085902e655b861d0c3226844f289590172286cace8d96817342dc1a987cf017239820f2ce55153a2b0c0f286ed14722414ace8a1b06a60eec444881514de212450d82cb0d6633629a6c5410c0219420f2ce55153a07946cbcd971471395656187430e8e4d320f2cab71586241472a81e52ac7068c3018654a69b2af4338929d1a964d347c0978883cb0eec0f295518eaa42da482c5a928ce237e1bb8c9483cb089c4f289590d06237c4828a6f1bd23d1c0f2553594aa2a74aca8abf0ea62b0c1dd870f2a6a5d74338875d0d4a074c6f48a6eaa6b2adc55f8753158a428674b8ac28ea72cbc4589117269a5e243a8c63b1155037e37285ab0c36154c74f8493092a1d4c3a890a12f0e24b4105820911b62d7406f88c88343068432a544f903a384e1728a7496cb0b941f4833d289d0ff6ba68a6e8203069406e85ab0aa62124344810123ee2dfc7278481016a5d2a185c031005a46d2029c30b2ac2213c04b805314be295452d8a5d14ce298c24b8a6907fa4a749bf8bb922550ff62fe92d680a70c2cab0884f012e0e0c5b295f907fa2b545848ac312fa282457f8b17163e529c2a985ab1d3e125424980531df62ed41f74b658616558442780971c262b545618aaf16ca46369bf929d24562ee62058f8096cb2bfc5848b170dca197c57985ab141227144be8b11177245d45b2847d14960ee42488721145a17148c64e138616213c04b8e13154a51e4a208fbf1c5151069bf8e911f025d0494ed44105fa05249184f81828e45549174e918812543c20580112f15384eab0830b1f02213c04b8e91154e5b547098b049d233a4494e522f80f618eca2d9752a34b102420580929d231d3c32f87bd1d22469454f8aa3133a27842d585fd2e3e35da8d2d1a5171a48baa49c5c51abf1c846af529d95a22bbc55594d72d9a4a72a2dc4ef01214a761dd85ab137a) (q (ReplayFast.packedGroup 6 0x213c04b8005117a08dca4f821108ff2c645898a83295e2932108c211154629d41f4847e846f0db46db4211a21e3bbc30d8d92816f213c04b800505ea19c405b870f2c461a4c3ae94c70d4a07cc0fd82112b9649d4031905d082a3e7403a8567018e4b7a108c4e7091614447568963130e2514108897e816f0014427809705ea02dc11b447f971a53fc57a446586de0b021fec6710ec6139cb4796eb1bf6587c26e85ef02925bba1f3c71706da4d72160c2f524ea49dc19181fb0192018a14fc7151ee108de6438df50ace497c4c3894512c6084602a893a816f19c417a81f304e253dc3b280538ec6198a011c6a900461a92002c84f012e014c0028ab3153e295c41c80b72da62b541dd8211017319c494e80b908164f8431c8d4b09da1ecc453876507f9084670d8ace81734a740bc8f8127c102de0028a57153e2b5cb6992ce800b014c4278097017200145538a5f107202dc58496d5077606e470d8b02837319c494e81350816273c31c87b3137e13b4453874117ba4e9c9bb4135a53a05e47c089ce816f2a9c5858b092daa39da002c053109e025c0028775016e296c0728af5026a2bbc59788b1179a445c31d96b4826b2bcc5c68bb128b903963ba877b214a1e1487d8aef15da1d74b1186a5298e1ce439d96b50502051c7d6944d0ace0bf487c8f9d032649aa05bc84f012e014c00280b9016e2abc072842d05d62aac3bb8aa881cb2ac43c290cf155204d434940b7909e025c02980052b2a1dd442480b9046e224c23285fd016e1aec1dd81b90422039430786190c3a2f3450089bd119a24d470d879484230a8414f923e81cb0b942fe85ab112621242a983e722e2160c35a881d10e603920dcc3bb0bfa06e431c863b24962cbc94e8e1b161906e65e68a7c81cb418c328851f24de1e5205bc84f012e56543ba86830eee039405b8a610ce24a740dc863925d106e694e88af114e102c89589bf09da0ff205bc77d0efe1dd41dd833d2c92154c42485ab22e20f9c72985fd067a5adc05b801d226e239c48b81b90c1e22bc1ef923f04220b0423f41b98b562124230934d09090396aca8a4f0eee17f42d585531852394c88c89fb08fa2764072867114f5039642491710efa1dfc07285850b0e187485992fd03721c54ace908a81cb590c07244658eea119458b8b2f11622f3488b863b245511964e28a0912fa299c44985ab2b2a21242a983830b921ddc3bf877d15020b9419e83e7119a221471b881d0d6a446c0708586846f02e42d5884f012e014c002959508ca1acc35e8a6916321c3c1dd85fd1c52222c3a1823729311af63ba87dd26064414338875d2c461a4ca6387390e7644ac5ab8fad261e159c64346b3909e025c02980050eea02e42a99783163e529c38795430ce21d74b1194c70d4a1ce439d922b13663eb42b382fd21f22a04849928088cb1f1c3bd94d12f0629a433883bb1ca611f45418de903a6477a216cb2f1162445c8d2875101250bae33882eb234a18e43d989bf09da229c1fecbdd060b1d04aa6937685d74a740bc8f8101250af68d58274846f19c40b9420990722c7c4ad8a2e83bb0eec84441d587ca0af421541738d4604d623e8e52813b2c7ca539290800b212405c855300a600145298aa3107216ac04e8135146e1bb45558aaf2d6611f43498aa90cca21cc6e68a6c826b294cace8aa31432367406cc5fd155d027655185ab13c2255452988490aa60274558861b125a160c24880d9146e082453682e5067e038c10680e106620fe485940d9954616ac41c80d9143217148c7847d2d65036606e8a6c813b08dc55185ab14a620e44ce895510922abcb5985fd1b3a27ec50c959d146e34941048aab1182245411b86832d81001642480b90aa6014c0b987c703aa001452d8a690b56186c496858301aa124438a80d90dda027451840d98f8e212406c8a31149e5b941a2820d1032326206cc55314b6186c38a85ab1092160c248892d01aa027609a9160800b075442480b90aa6213c04b8839000a2e3404e8667289d00160b980050dda02e441c81d51092154c2d58c2901b229344e8861b0b0612542498b6514650366029959d01b104d61bb80410b8a3d2c8c784d52542123403e854e820f33ec2a740d9817216ac0b980050dda075442480530d06036450a80bd06a606946ce8cc1020e17ec46a84610c362a0a06cc553109216ac8b882e5067a03645068b7f145d0366424861b19321acc2c1400583aa001411b809d95ea27c44b2884f012e2e3453a862d16c9001605c817303aa014c42780970706172409a868301b2154c42485ab22e220e46149787046e0014519809d13b20d4416182090bf60bac0ee8b870aed08de42484932b4d077646788d7007a077411b42eb90921a0c1fe84850d7a24641758fdf009d02764248a330412154c5fb40058aa621242d59171107230a4bc3868305ca0cf41f38f47085a17ec0028577016e0274182820d1932283204ec2e5109229344e8809c885b154c42485ab22e220e4614857113f60ff489286bc81b3154c42485ab22e220e461480bd06a606946ce896b1982041c2fd80d907fa119446a413580a602e40ea94930859027630d83e929c900167a3855307fa15bc2428005122a038404e88f502692fde2d59171107230a4341857113f60ff45fb442d844e16ac341842d017a0d4c0d28d9d1982) (ReplayFast.packedGroup 6 0x40644885ab0dca30a40804915ad265b3490b8777188216a42e28c29122a2e344448af2922b1b942fe8101955e28245408a2d068e040246ad51515d2235457f447f9cb635120bec47f161500ee4278097000a05f43e3879500764a743a988b1192e154c88b860f0c76492cb5a85ab172e3494482479585ea19fc1388b8728961e7c0078147074e5bc493a403b800a05f4427809705ea2f143ca86631fb205f44278097000a0bd405b8bc500761e54a32891526e6198c0a48415001a4d948d583a30a56497416d871b0fed24563318149103e0bd45fb8195215a519c73480b319b23ab2331c149103e39e44b585ee80772f1440f800502fa213c04b82f504f61e540a4803b1fb209bc2f784e70cc500ee4278097000a0bd405b817d178a1e540a4836d0e3a21ac2d48eef28ca00ec20a93650ada0e8c2f8860f1da22dfc40f8914813b2254438809c8077213c04b800505ea02dc0be8bc50f2a05241b6871d10d616a413d881f28ca01f45fb842d189a33cc93b80b30a9a132401d875f1ce217c46bb8a9d14de033c50d834702052f16002884f012e0bd4a9e8bc499b72c2457f8b1f14962de45404cd98be235dc7684cc182921054006936507464974a61442d8292159c17a807d17ee313418e84231f3a10b2626c1490ace02c47fc92de97ef031407380b0978b213c04b800502fa0bd43ca4b878f4209bca25409d955e027454047959bea243c49d807700ea44ea0bec0b7109e025c00282f502fa4a746fa9465231a51049bf8bb1245e1e54925800d00de5ad48f080932f12273c32e884d1f6a00cc97b85ab0dca2e1c4868345041a1a2c6bb81d30166221c192881506de48b419a4bb1a53a003ca878f808f2b05f4002884f012e0bd441285670aa202dc9bf9441231a51946fa929d245e336c92f8019006600dc4c58987128a4bdc8f08ea30cbe1b942d58b87121a0d1410686910d1635dc0e980b3110e0c9440a836f066a16043ca4b8786da1c849e9417d816e213c04b800505ea05f440f867d0cfe5194afc88bd28a60ce40a485ab18c246fc5b282eb0bfa2dfc5c38e791bf23f647ce8414970f052417a92750632139c0588ff90bdd2dfe6cd943485d7275c0ff828d084505f605b884f012e001417a82eb002609c445e817d03a22dfc11182b105663bfa5bfc84f012e0bd41b691bf1dcd0ce619c8aba82fb213c04b8005016e0bacafc946504e207ac0f7817d0cc61d0cbbe850917ba3f6c2f5814724663ce41d58b651ed222442fe8ac496cb379458f42eb909e025c00282f516ca2dfc190832706de45a41d38df904d209bc20a82eb00fa01d4ada87c3018e2eac0314b7fa4ea0f3427382eb28a6159c0a489350bde0a5cb754b65909e025c17a8b6503fe275c147828d2b0e0e825b2c84f012e0bd41b681f505d6514c2b38149126a467c21682970c925bac7ce896b89ce49d249ac7732efa2f12216c1490ace0bd410a856d0bde0e34273944906450bae277856503721dccbbe85131a2a23ec7fe8648837315942778dfb2a765a3cb0f92a6816f213c04b8005016e06e43e3870f0ea63a6c59788b1085a16a488b8ca11daa3f04751890505d624d4339867513f600344b549fb8c765d4a4b5c6750ce622c4924892b121a03748eb820d0c1e22ac1ef8336926b0bd441288850aca23043c2806309e607cc0079607028218ec2f548c18ece3c02175c8b10e1e3a6c349879d0982505a0dcc0b7109e025c00281b905d624d438a88c0926b213c04b8005016e06e40fc893512b72aec55f8abd14de52bc51c48c18cea19cc40f884f012e00144ad896b13f60dbc460806125863ab45ca853109e527ee33a8673103e213c04b82f5286a0c8493b80c5079a522c2468ff70d56143c932496b82920bd4a55836d1e360f34a4586390c76228c00683a905460aac12a495b8cea19cc019803712b60db412c493585d619d440f884f012e001405b81b903f2256c49a8aeb15462bbc5e38af3147e2ec4014495b8cea19cc924801912722434a57892a926b16ac0fd8ea3109e025c17a81492916521c3078915863a461c05842eb909e025c00280b703720bd41f388250ace0bac0f987150d791ad602f86b491ab17f4448476993462a0235ec6a50d4e144c9be86b580ba1dba175c5670aca006449c925f121a52bc66d421193462c220dcc2f50ce24a7417581b907ce088c359871504211ace33882f503e65c2a108c2f5190e159c2a8867107ce37d400c925f128a24344c585ab0dda0b0c1a2820d128e1e54307822f03a61a947878765237249d4b0381412aa502de4278097000a0bd405b82110e1e1af4a3386b30d6a207c339867511aa052446091ab0ed207ec96183cd2b6a571c9b248d58cea19cc924893b1262251430d91d71315230617a948b02923fe4a43831901611ad617a88850d6a005c0f98be100be581c1e781410cc637e4135841500fa13cca7846b5910a443c35a8784910b01740fd8be08f0b49d40318141290d1ace35e8005016e0844387884f012e443c939888500c21ad440f86730d6612342a681f924ca3fdca4580388d6b1d9c35186b50f09221617a927524ee0c8c0fd9169290d1ad63b386b48f2b15942b391cf24bd1e16282848b0a221d46756893a8d7b251c00246b58d46141424585111d5a25fc4a28c93130d1ace93b851f8ece123475f4211816e)))) (q (q (ReplayFast.packedGroup 6 0x1aec4c54b59ad6a1aec4a2495ba456258c35dc40122a50a7e38797108077001401d829f11663de44ad803b0d762bac5828b0328be2c2235dc84f012e001414f803b11664e4420188ab0c72565435d8a5b171a384c5ac46bb800a565401d829f1166213c04b84031156183c2d58bf70aa63a8c6a5866510e635fc6b38dcd0d7535fe2fe90bf14f9352e66f8a2723b229ea5fbc55314ce2c4466f8a2d150203741728fa71dc90a7e01d8005109e025c23f829f0656257655f8abd14722b1437693711aa911fe5758b05293a2c2a14fc03b221e3bbcaca829f14b62bb453a86650aa6373214fd10f2b2a11fc9778b1e807700144278097007622cc201929d0c0605e44558bb12f120044925800d2d6a183c8ec8cdf126100ee01d8abb156e2afc5618699158900ee002803b15d62c2c53c94a523b2337c512403b800a213c04b83fd271219c401d895d053e525c79c82fd17ee2bd449d80b9189b1d0c4d34bf7909e025c00283fd27120a7ca4b82fd10463ce401d86712b2a2fdc4a284ef01721d0c8dc814125e617b214fc29f1dde0f7c6268a69150629341729072989b0f7c4ae94fe87fb31341fe4bf792ba0014427809729fe0f7c5fb9153170e45525fbc0050ce200ec4ae94ff07be0a7c427809707fa4e24a4b82fd134e1d0c05c8bf700f201dc4d991da97ef19c48a6429f8aa6001442780970ce20dcc14f882305f60bf47bb85a917ee24ec27780b9237205042f685ef02d2183c7e58f4b2f792fde4278097053e0bf417d882312ba00ec3388bf71a96251430784ef017217bc5c3c14123710a7e4278097000a2e1c1fe9389292e10041ff82251b2e2bd4541829f27e6183c6bf4d97909e025c0028b8712ba00ec5fb8d96970f19c413881ed189a2e1ca7b4d97800a213c04b8d4b0c1e0ff49c4949708020ffcb5a8d7f89da553435f43fd8ce21d8c27383fd2a9a5baa6a5caef0ef63bbc44a4bf78aa63bbc2d585fd0c36161474b865501aa1dec0cc8f4b039d257601d8553109e025c0028671233621c42d58a8312ba29341068bf710460bec17e893b09de02e48dc81410bde183cbde8cdf86ea43b25fbc67117ee09c46269389292e0e9c0a091b92b0e018a626c7632b592fde4388a691506293419f88151dde4cbc1fe93891bda525a4aec84f012e21c4541919b0ce2257441182fb05fa24ec27780b9237205042f685ef02d2183c7e591d91e9628ba4aec7170ce20014427809712ba09c40f694f71e1e2e1e8dc9389260925764278097000a21c4541919b265e0ff49c4949708020ffc9f9822509da0a7c30786bf8bce17bc0a0860c853f0dcc38b91d9145e0a7c0208cde80773bbc58f94a72f0622545798a812f062c5ca538eef0076292c8ec959d145902e62778e1f1fb61ce201dc811041a1bb435f4005909e025c01d8005085a02e4565895d2e8a2b3a4aec42d253a4dfc5d8922f27c110b659788b1222e180c9f040b98076213c04b80050172518205bc1f92955001601d8acd000a2b3c56b8a9f1b7629c2002c03b15ae3bbc54f8ad5000a02da108c8712776244205bca71159a2b2c5598ac9134a27a44ae80b70739040640e857105e20bbc8f840b790621d643ad83e910e2225c48887912775001601d8ad7109e025c0028ad510e22a7c17a867114e20fa4a7f870f2c461a4c3ae8795170e221435293e1028e02dc4c78567085a2fdc18d8c4c816f122c82e95ca8077213c04b803b020202dc55d8ab7157a1d4cb368ac4816f040405b803b109e025c1088b2f1162445c301800d001e48ac00897412d6a4b8449c4cdb963e550c66d4cd98b562c0453b947f23ae288a46acabb156e2b14bae90a08adf22c476a4211816e519401d821107d72bdc5858b0316125b54174c7491d290846080803b221e3a8c05b87c704222a8c57a8aed291e29d2108d10f0422269c8878aaf163e324c54042118b5608441748aed0e922bca174ceef0422154c1858fed0e921d643ad85fd0c362aa44b883eb05d2160a185d10f1dde49e458f421195d22c0457f8d7f1d2d040605b803b2a2a23540808abb153a2ae455f8abd0ade28e2080c8d5007602dc4278097000a2dfc6e295150422352ca328dc50422545475782f50b5633641b7830b020133661088cd91b2e37941d5832103a61ef26f2d465042222446cb4dc595f62c5c9c18beb16190c2e6cb8c2919b2388c2a986e506162aa451389fd148a29ec1de83bf172e3be430c861d0efe2d7424188c69b2f2abc5888a4b0adf1ddc77c421194ee2904a578af8820351940808b0316125b547114101a8ca54546b982111d5e1b94b7f856f0202352a6b9caf7154a290457c8d458dda5772108d465122a08446a28d4b95462f1c77c8a3e9a8b154c2d5857519b3485c2fe8777155e3be4525421184222baa4b5d779162d245657489a315fd2356002896b122a2354a56496b800a0db401d80b72a2a2aec55b8a9d15722afc55e88490dca1ddc3908c410b52171450d8b890f9e06941038a6f0572096c06783471ec12456002836d0076213c04b82f511aa52ac19181f50f0a521c02f8147288a45a40d98f4a91ab00ec05b884f012e0014a8a94651d5e0eac46a891512d62f165c6888715e525ae4278097000a00ec05b8eaf28ca54541d588d5122a25ac4488b1692d725ac5bfd6f7161125ae62085c5020304043bb88911621) (ReplayFast.packedGroup 6 0xcf41a28a3090db29a4bcb8b188fc7293ca448a7a8f275e8453144c5867a34a21bfca7714f61d1453e40df8abe167c2d0847113b617ba005c0050abe002c17a8fd5190e20946fa94532c2e05243318c210c6e0034919826f084649d41e684e7126a1cf2005c00b0672002c06f845906fe19f433f945329461e4c73c8f0b17290dfe00580050b7e0dfc262948528a50dfe17e837e8f27183c1f54753851e0812262c4590016037cafc81b90e860e74a514459917a0014216c5bf07fb1c84432437f8abe585c0a48c2107fa18dc1bf800c87fb0524610855f0b422e5487c8f0b1ef65314003420984122ac21f5d5171ffd0dfe13794ef08460bae148893481bf002c06f8b6481cb0a34a6240df80160014113803b2bf202e657f8aaf14ce25f450489c5145a16e41dc403b86ee170c79f400baa2e002c55d8a9d157e2b0c5628a6f0ef60fa43e4400baa2e002c5758b8d15462bd453a80e51949002e05c9595117a00142af8c8705fa0bec17186710076439c1bc886700165ec42fe951705d6297c53180df149d0bae2fe95171e8a46448b280df90e21dec44b83e9130e37dcaaa403b817222f4002855f190e0bf417d82e32f2a5ec401d8aa714be36a4512403baa2e21c401d8a53220a3294527403b90e217f4aca86712a2e0ff42af8f45232221b41f4898709de00ec443860d0e86050461096ea81730014a8b855f190e0bf417d83fd12c62c7c277803b0c1a05042f7860f1ffd00ee3388dfb170e17b2002c84f012e001401d8ab3017222cc201842d1156180c56886392da62b5485f87e2817300ec002884f012e02e41bf88b707d6295c17a8f3d078e0da48e9832301be3cf43ca824b05d6263c4eb81ff0ec22e121f5c03b15922b5c002837f15aa21c43e38acd01722b2c77789a5083229c41258a3b03c21ba462b833f041a08bc727820b1ece1e3c163437f807602e414fcacb15ae5bec56640b9800a02e4047803b109e025c05c8ad5156620c4b698ad12a622b5c56a887107fa0dfcae540b980762b5c0028ad510e22acc41896d31dde2b34427809701721c3c45b829f2ec6131470b888b0756225c1ef83eb10420bec17e908b0912263a1f5c3a1074626cc0a081491e3e2f8422c82d729690a7e38786712c461a4c3ae829f298e1a949f089b3118210040a38fe881732b544188ad12a622b5c56a887110620ff41f5867115ae0bec17e898f25ea02e21f5d66306ff0f7ca7f41b193ae0e8206fc1b1074e385c8b4403b807600146b780de83633ca44eb403b800a037c45b87c7109e025c01d84030ea65eb488b88ab0c06183c92596b523b2385c482403b807651941bf81b107d51e2e517847f817a268a1bfceef01be1f1c39281b1136a27e455d8aeb14be2c2c58496d514f216ac43882e5125a435c74b8f67186e0cb47c887928363037c7778005109e025c0d8832b14aa28e4537833f05ca385c94d41b181be3bbc01d80050f8e10640d88a5b135a2ba457a8af314ea197c172824b147e23cc0f086e9067e082c62b822f066259141fd82c6849722dc38e8c1c8363154c06f8eef007600144ad85fd0362092c30d8a691a1e385c517424b8cbe16ac2a99465116e385c38d8d3b2f7a21c44338dcd08fd06c653b8b010c36476470b8a2281bf0014427809701be3cf41e38369036222cc201894d23a6115412593c48363037c0028369109e025c17a83c7064602cc01d81b106170ce4afc85ab28ca5b546bb41b18076001406f83392bf216ac1b4884f012e0bd41e38323016651945f1800501be00ec19c8369109e025c17a83c71e7a2c7ca538a812f06524479789d707420f7c99840df8076001442780970616037c459840311564e44454860f0c721efc154878b0aa606c45758a5b15d22bbc5798a7522c628fc7a7946706fd1e2e55d832b14aa2ae455f8ac322c628e20d8c8b3080622ac30781b08d771ba490441b1aac206c41ba81cf06ea525423f8d6723b2289a23fc5fd24c506c645984031cfe115422d83cb03610c2e01d8005109e025c06f88b3080622ac9bf929d0c06183c5d880112d6a5e24003924b001a4764019924306ea1714a6d40df80760014afc833901be17f41858a6929460dcc79795ee86170c2c57b929f16090c2e438966f0d322bec9468a6281bf00ec19c95f91dde55840028b0914ce2bfc4be8b1f294e28244e28b172f060fbc8fc8a2d06ea037c7978a4a8077001401d808f000a00ec1b4830b116636da185c00500760da4427809705ea0f1c1918f3d03f607cc78286bb0616257455d430b800a213c04b803b1e0a3cf40f981fb06d20bd41e383230d760c2c059847f13462bbc57a8aed147e4d5c78646bb9dde0f1c17a83fd292e018c3dd83df08020ffc0b6855724564fccb5a887118bd155e276954d0bd900ee002884f012e00ec38788b70aae100c3a997ad129a445c455860306ea183cbda4557800a00ec42780970d76131446a8ea30e1e1e2c52d8a3f11e629d419f8e5d01ba155c510478ba21e56544ad898512da26d44fc8a5f16162c0c53c8e971dda1e2a4c2c95b130a3a8c70b8b5914d259b45304b5985ca16ac2a98b590c362934517833f1bfd2d66b4c966d2f7913162628004930b29ec4c28a8292b7154ca538a8123ee34b235dc70f0ce2588c349875d08fa531c352829f1366230424493890846256c5ac8e532f12)) (q (ReplayFast.packedGroup 6 0x3bbe339867500ed3bb6af28a9e9da30bec98890249d9719cc33a80789d7f2d8c244807898df0bf4637438fa4ea0e3c92e85090bd539f680b970707d247f2144c289074d39e616d827f05120e82737c28f040539a671b95050bd1387e56b8a831c3e29a2733cac51cbf2b5c54191f9145d39563ae8671298d38de5ca826b04c257dc03b4dad81264f849f9924b248636b489543d18ce208a41e884e70ec64c9a713c67104d246e439f4e1fa00e28ba709ceef1ffd37fe65386a30a12018a5f8cbf1159937b65128a29092e288a6ddd25d074d329e353828f0d45261672d8ca487df2a0c1f78a7880b300ec0a3856d22aa01d201dc07b00fa516a002c0050abe06e431a805923d216fcade85a10922128424e91bd116226140038409253a3cb42b68775126e0bec660933728ca54541d580ef0076329c6dd8aa7160a3be45214dbb9ae6212c95a4d73950245244484ca7aa2a35cc57d498580fa2e3c2058f811bb9182e03e90f883730014305800b037216fc9d28985067257e4a8a946529da3c5c43586e31bd926160058005274a182c02c860f1b7506e6002860b00b2183c005855f0b7e4e946dd946529da3c5c43595170dc6329c4c28fd51f9e06e46fa8cf12cd21244a7d8fdc9b773d0c1b483731b7506e641082f90372514a4c2d517130a2c7a6fdca5f14d2299c9758a5c9b77545cabe8985a7ea53ea0dcc4ef03723dec680893180be01743b9460b800a182c31b86330b7e24c46dd800b0abe4e944c29465067257e4a8a8db513060ffc6f686e310ca21ac2218375055a0bec9574deda21e35f4a8349858b7e157c7a18cc119be1c54156886505fa0524006886988862f9a305c0050b7e24c4005855f130a167c2d083751c2e03ac66f84a1093a39bc003860b28a60ffc13582fb0742157c4348825088e072c71349fdaeba2aea069c2fd029200340588be702d6034a4b8c971137227f45c54de592d226c44fa8b8a9b8b14543b74937807200d42d34931801600149d28005001636ec49b89310c6e16fc2af8d2d20860ab48f58df50cfa13bcaec8cdf2d1e0bd423e9465067257e43a194a9251e528a49bc5bf0abe167c2d084a1093a34b42af8cd326ea585c1ff92de861f410c2e1830e926318dc319961707fe0032187c98b121a244c4bf8931061e24da6ddc00500160dcc78b4d2986823442682c3ff04de0e9266dc22504b5307628a86a297ef01f403d814700ea024413a85071fd125b6aaf977e8d83341454d46638bfa198cb8146bf937628fa331c1a52e5d002ea8b800b00b2183c33193f51fc9198e54d8ac515622bd48e58b1e8a3f1c744fc40b9a7ea3fc2005c00b0e3600142df80b90abe21ac35f82f524ce0dbc412851f120a128424e8663221e26146da8cdb0d0218dc00781c512da0eac93a854d219211f46bf8b0b149a2c4c58086e90d8125b617a96c902822f9a331c55f05ea209469680390292198c31b9359001a02c418c8be68a3f0dbc17a85bf0abe19c43228673130a410c3198637029200345f39275062e147a35fd517001600142df871b10d602e41bc896d221e307466d951917ee1afa62fc5fd18bd1afe2df871b10d6157c95385a10b3e0454250849d2192153427986be983b1c6c2df855f16ca18cc31b8c1d1982502c7fd4cc18cea380a60ec55f05fa0524074800d0162030c3b68be71e16518c7568eab1d7d2f9eb7183a6970f2c245338aaf1496397c5404b658b42167c074849d28a2380c7fd496d800a16fc005871b10d602e41bc95952a2e0cec2af8b871a5a2d943078cc11ff60bf40a480e9016202cc4b68a4d14d22a0c5f38b0092db30744b64cc18cfa13bc8f587a1246930764388cc096cb157c95385a12bb25c824b6cb0914ce2abc5258a8105ca083464c43958ffa1fcc15482da861f0b9418740df922229d205cc00b000a02e4562871d0b7e300c4fc896d163d02e605c8c1d000a002c38e85bf180655842af89f9130a443c5b2860f01be34a41ca8aba9a5317f46948aa517d62aa2694c5fd1a5203b46088e951b2f1d2453040df872a2c2205ccc1d000a002c38e85bf1806089c2af89f91a5a545c5b280b910e2037c3078637055a33066389616855b3fec0778f2481db17f473b8a4e81bf037c6698b951e1603b205cc0b9158503b62af85a101be334c076961705fa39e466082ad084525b64b68a829aff51944458f69242e1d24a3c4d4b8abe55c42f74d3b859e096a608c2e507d20cf46084c5fa52a4b8462f8aa49a5b0bec8984d2994ee288c4c38a5c99372bac57b8b0925c22c0a62fce951cee4a543a48a5c983b002c38e800513f230745628b1f15063d8c4b6c96d14d13076002800b0e3a27e4a8b855f0b7e2e1c887898517ef183c5d8c3952b0a22624c2c55f0b3e168406f84a113092e1e2df8693190e1224b174b65956e2a8c5798a751442296c4c3c2e51b510e5671a839488b31354269850b0a9d002e22c800b130e42125acc36f1935261ea8b800b00b2183c4c349f986ee326a4c7ca9d14360d1c5374987930e3bd45424987ad0e261c77a97a8930f3bd454a400b800a16fc005495d95462bbc5798aed2702296a1fec2750749002e005895d2a2a57e419c83fd19b60e740be498593b625f62f792d30bd10ff645e83fc92db0b94bd8495d917a383a436c86d1601256e7f18abe920b134c23791f291ab) (q (ReplayFast.packedGroup 6 0xe8c433837508824c9218fc56d000a1c0c18f86890aca0dfc9618bf7093e30726e0c56d000a1c0c4af82fb19ee3f8c007879b028e46ac1d183a90382370402f816f1d6137061ee8bd306de336607881b7032d2f4e6188ee692bf15b40028703063e1a242b2837f03ca11c404885ef0f4e050436c860d054a145428687f68d1300dc01c86dc86ff179c2f48147183a11c401c431f8ada0164875879b1f3601cc7ba81412a56302a0f2d2c3000a1c0c36e86d7006e1e9c8cc856504ea051c7218f0b074903be002856d03ca157c18f807d095a167c2d385c301dd0c7e00281e50abe51d4002831f03ca15b42ed837f12be157c9538cd90d1217a24afc55f0ada00145e98f7b0bce34543949025126d0dfe2af856d0dfa330434494050bd20dfc85b41e5800a0c7c2b685db03ca257c6e091191cd23a3438484109d1b005c6768f6f04324e2428684a3269139a62ed80052a9a51bc9538b6189522d826e0c07f25861bf42088dc11b8a1a9435181bf0a2209d4a694dc18f5e409483784a91ee9176e002881f0cf219ec33785da92bf0794002831f0ada257c734870905f600149618dc51b825454a32910f0be242dc7f186d50f820aa480782af07420f1c102832b1ec2221c4364e6992be00142b6946f0e12380e24f90b69b831bf435286a3216e11a42888de100724e247c5495f83ca001418f837f1ef61c24875437f8dfa43ac3b191b92cc6050491388230e6217ba0f2c31f000a2e5410a81e512be4414887946f06fe1c24251841117b25da47b78f3d07561e4ca8a9465079235fc3c5d53f15fd0f2658892171d290dfe8828b95000a1bf420897691ede1a9c2469388842b001440f86790cf619dc831870b1fb9079618f8b95000a0854411856506fe51bc0f2876b0e1242dc7f186d50f820aa4a8182af1cd20e842f283c727120f24958820506e6096a0f2c005042a15945ca837f28de0c7c41186fd1da242dc7f18cdf09221dd43e082af07420eac72c81e50d7b2b1456b8af514d21e2c58f41e5a8ce1af46e081e515653706aca8f8310d935ce8a492fc90db529ca4146bd8d7a2af21bfc215172a001402c90a10aca0014a9580391eea570c8394215863e2e5400285e70bd2051c10a959f06fe538235ecaed25122b3a1bfce372bee11c41e490b7215a0e8437e916f0ed63a3210ac31f172a001468a821507923ce401b80391eea01dcae186dc863f001435e837f0abe21b42b68f7b254e1f8c18f8bbd1c063366961946f280a11ec283860d244e1b2c13a4bd38ada157c02c8cad16c70044007893690db157c5ca85e90d121f8e33c867b126d1a2641282fb280a55c21bfc005063e0dfc33c867b0ada01e21bfc31f00fe01f435e80050e12128c046852d06fe15b4344801717b233b49a44689aa9a4a9c5b1437f863e001403f807d0e12023429687af0eea104410384a30d7a2e5488280791ede2f641d5934908fa0dfc45e8ca10d121e4e5628af516322c4ca2f8b1e8d135194a8a94611ae63bcc3c98689153a2a8c557945f15551a263448ef307d23c7c7358e591b822f4a3c9cb112e0e1f22344cab919b22ba21bfcef32ac20dfc43687930fc63d14330868905ca298c8978a308d131a2481388d519313d168928a608f27446c53b437f9de61e4c7a2879306fe446c892874515a22bbc8d68aaaa24b2aa4b83923ea2372a94a3f8af910f2244288ccf7b1779441603f807d0aca52e42f350a594ba0b9453b495f972a1ebc68a902500f10c7e35e80050ada0c7c40f86790cf6176e95392ad007200cc4af431f8ada1af400290a51ef61c2487590b7093e3784a3788251fc6176c18f87c0a1d715b402c8cad0022003c01c9072a14b15b445e8005214a1c2443390b7093e3784a3788251fc61f04a818e691c6e05041d0831728c542de36e86d705661f02856c70b04361b72852c56d000a016468a870920e600e4850d0250f62003a839d40313ed418e00286770cf619e440f8b950bce56cc01c92a92691417624f93349fbf296c7ef8aeca0871de455e5007a1d62bd27f1c6d9043a071cb8293669fbf28fc8ba8ae89fbb2e542f395b3007200cc95484d09f6b5b748d68a571a1e2872738cef31ce13afe54e8a9f15462ac4536893f143139c65598ab7158a46b4537495995ea2b244ac8a5a9b5b21ac25f825a9a972ae45658b0128fe41ea60ec6dd23321b5a35ec0050cde1bf435e855f1982209417e8937280a1b7436b8d4b266a086c29984ef0f811af600286fd0cde22f42b68867183a01f403f84110946439c75f808d17b206fc3d786bd06f1307600286fd117a219c2b6866f21ce36b41bc82f5104a159476895cb1ce2123460e4ed18dfa19bc35e81f328dd39c6ae5848d0ec633ec7384dad917a00142b690e70dfa19bc6308ed125863c2c6d68dc50d4a1a8c0f6848928dd36b62b680591e7236b403b8f81893e12244e14ed18ada001437e866f1da209440a38dad1e1a086c66085e70dba11c403b4ed18ada016468a8dad1da201da7b8c5330a5e1b5a128c5eb1d62141412843998bde05241cc8ecb10493d8e205840907be44acaf9924a9ec31c841bb91a09e8b2c64bcb8b009e7f45a41d34f2f9bda28b2792c285084526168878b1f155e26145404f1f963e2bfc58b8aaf149637045884b87970e2c7a78dcbe708460bec03b4f0d80f601fca9581ed29d5) (ReplayFast.packedGroup 6 0x2b547958d768bc70fd427780ed05d600140f2819511f64b0cbbe87390eea18dc03d860f093e1b7423d851127124a2c7798e1f0656397c44a887129050fd607682eb032a00141fa807b00fa1f0417d8e6887eb001438480ed05d6001403d8195028e0af46f0807d1c050bae076800507ea0bac2b285670abe3f4c2ed864885d70fd407680050bc61bf4175886d0bb6003a436c00501da0fd42f186fd05d6390caca886d2d6a5e249f9922b0bfa478474a486d8dfa0bac3858bc08bc73c2460e85e30c910fd6002870901da0014784959f179e1d4c1fa88232df10fd60029475000a03b47848bcf2b3e1d4c6378d3083cb03b4307800507ea1c0c78481e5002e0bec67b800f0c6e051c0ca8f9d075245547f181c70eea1b74248886d0aa23bcc6a88ad72936160a6a8cef3013921b67218f0b0c1635420f2c00501da0fd43818f091da2390c0f2879b123a0854a26814110da386424f86889c572abc1f48a8090db2f3c436936683cb00141fa87031da2390c0768f1500f6051c70c868903ca11c447d92c31e1609d48e241e5800a03b41fa8f1500f6051c0ca86371de61c0c7688e431c323c2430786d70dba07943ba821f0bda42bc715809d1ce13c563818f09179e3c54344800d0ea631ba78ac7031e1200546984f098a6a14e436b4e698e123f8a5e9cad129ae160a1fac3f501da00145e988230bc239a4784807b032a0ea48aa81c70f8247b2784c00f04d60ea4758c709179d39a65e9855f0ace15947e980ec97a70014a3a80050e122f4a2f1c593095658c2175ccad0f6209bc3a085e309de0bac78d4bd387ea00145e9882505fa1a2424f8489138642da698c649280a30725e9c3f501da00145e98d310c9230745e79617280934c65e980051c8603b40a381951c321a2427788fb1e160e8c002849f000a34c499a4e19832606548a74d318c6e183c27788fb0be23c5484981cf1a622bccbdf8a669a635654698881310e255ca698c88711161d3ca8d4bd387ea03b400290b717a601ec7ec8753179e31bca024bd3a21e001472183f501da183cacf863720f239c215ec2bd075121b63d8826f0e8231bc2778038854b0aa415286d88ea70aac15786d887eb03b4002807f2aba14d429c86d70e160fd44a1882487eb01fc03e88232a9a178470c438f84ea108a165d043157d09961658ab2842b09a43b0873a81db0014076881f0cf619dc2208149172a03bc2f792c300fe137c43640ef82921d4c5ca40ed800a03b4381821519ee03bc03e8e6881df0fd400280ed0e06085467b82fb01de0f7c5e78401028e3d142a8855f04ca3c242488bd31d620e3493a83cd071e153416d8d311d1b1b543fb4d319de61b643ba81d1062e3a3424c8ad729362a0c6988a2e9d630bec00983a703825b2402f96071d612f4e009836d03d62f4a784d10f05f61c0c36b86dd0eea06fc0e383a707560f3c5f094651d1a2c7c7f688889d1b3bcc887889684cb085407780ed05f600143818bcf08023d142af8ef3028e0fd48878cf707be37041d382650382071c36c87751e120b6c78f8e8c9e573afc5614f1f8e0645343ed8f6e9e131c0c36c87751de6443c74687030db21b74672914d096e1f7c12b4dc19e163ac4305c05f1e110fd610a82fb01da001438180ef0f2a1e6c48e82712016176caca86d909221cec0a08bcf04321d0c3ae83a70802182c1d585510abe0fd45588a6915062c7c58088d505ca4d021fad59507ea3c546e08e951d7f2bcc2d58ad49b833a546e043f5ab2a5b4c7b48af3158616ac77994a70b05085600280ed0e063b4410a87a51ee21b5c2f784a907e9085607680ef000a1c0c5e784010322051c10a910f07be390c7a295cd0bde0bf403a84710dae4cd436e8c0f0eea3bcc7158e8d912e39c6aca92829c571c0c67286a304761f6c4334215800a1c0c10a954d0ff108560028bcf08023a32076c00501da01fc10a881f0cf219ec33b807902922e542f7850712b34b0c436c60d04ea05bc211421581da03bc1ef8005042a21b438480050bb6443c2af8ef300fe01f44ac808c9c3f0dd424c49598eea225c3c945db89da176a436c21505f62eec00245db8f5e2f7218fc07f00fa105210ac0ef01da553418f88251e5601e2076c00501da207c33b85db042a05243a9d73d1c5503b6002870901d9182e17d80051c863d14007963f0ea632b2076c0ef0c160bec0028bcf0802051c45e8f4510ca03b4887837f216e1b642598219037e071c67283a728ca54547ae8f1e81db00145e78147080201ec17d83df04e20e9c90680ed29e2497439f40ed917a0014432855f1de6154427392751ede4e143ba85c51d7e39c443689591c3e17f47da80ec9edf219c43290e706f22f6410c81ed097e095a7a2ce4321f1182e07780050c1610047738bce8c17182c773c7090009182e0778005179e3a3485b860b1da315942b386888c17051c0028e430c1617bc2388de09d1b051c01d80750ace3a325e7cc1d00e22f3c36c4e8d800a390c2f485ef1e16141c277860d0d1205b417e895f97ce4b7a1bfc2b50f810c7e2b3970081df001407787030ada0dfc2af87e3197e51d418f895e86ff03bc2b680050e0611041bf807d00fe39a63d2808c9b833bcca53858315a9245648a8aca888319e433d866f13a625144c5896325c2244a1bfc56d000a1c0c6e088b7063e0bec67b800f028e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xada870d0e115ed4a4637a8a46a51b1d3c531528780fa13b496252838f6a43fe87f88aea4f30df412a4b35966a2cc4532526f8e324e6a61ccc3914bd23feb4188ff142549ae5328a9713be2c6a932c23d043d498e17c832299db33b455252618a5e11c44be51dfa3be2c8a781c3711e05052e02f84e300ea052a92cc1f324c148e620496bca46b338400c522fa232538a916c8732a51489eb5a85b127c148363378824a2a749d48a94cf5a38a33d227fd03f10a913ee27f84fb0ca147f6386821b0b2619ec36c51f1893e11ea8f6c65d1049477e8ed968310a9476e53186f114b9474e37894e2a39f52dc57f51c58cf219ec03b51bd8886112494351ad917e22a28d5c70d04a946865dc8b52a31f34542f385e909ce04ec7cd95e6a17b07ec85e518d9e5a229c20388bea30f2c248bfcb6f162d1576333855ca27744ec53c51798dd63f5a08bc8bf022d0b5616a81f504b9365629e8d94a2df2cb45915165939e3574ba0516185aa097414787f6a2a70bec007826b2a1e0e828a7cb091aba2bfa8a6c36b26b944ee5538e0b161144de1aa8854828b05144be513186762152897c40700e537fe3378f711d561a8c35a8dfea24b4e8442a511ba082215288ccb170de22bfa149c2d308a608ec14951178cf219ec03a4cd199a22c5a882c7b9261a43fe4538405117d43e645a924e9db329d476c8aa296c319e45b080109e4b01e40a485ef0a4e14bc36f821f05aa1fdc1488f2485d319e417450eb961e2bf43a48b1aa15f2cc442a50ad84364192850cb1515f6298ca3b8a469c3338645575093806600e422c5073893e1332831ca8111aa3dd2821ca372eee294a813d33d09e625f402f92be85ff028c17f4fe384361b7a7eec2f516820f3414083a69fa722bc0c6897d0bde3ed62388fc887131edc1c44f8b916241a26d6cb171b5a2aaa7c1c7a317993d167a28aaa9eeb2abc5258a991edf43fc5334f5b8c7218ec0084f45961a298c4398d0a9e3f20cc9c04f15801a00440194eedaaea05e24ffc9ff153139a65648e6794ea57545464e5f905e2b2a70cca991b832a041f08da09b5b28a453e8aef25762a526d0ca99155e564457949ff93fe2a02686cd0d150a277c5294d0d804e3d6a676ca2314ee2a3c1398aca99b318e462d437f8e060dfa60fc8b30c7649424fdc7b124b1274e7b88471183925665448a8729aa29ac8fb8a16922b3bb454e48698e861a8ca8a45d38f621d021fec039006e01dc34486df0cee1f02187c00501a60c3c03e863b0816051c8f486d30ada0af417d8bbb0746157c6e083cf1276336215ec147081618ec03d807d13f60af42b282f50bd2370496183fc861f034c002830f0e0622c4597911706ff1e8c9b3430f861e034c00288b3080647a49c685d318ca18e4b5a9789001e003400c893928be48aa187c0050e12034c18786390c6a00142ca837f002a0bf40a4800d17ce1ee4204929d075631bc15182ab0ea60fd436f866f10d224ec48a826692770dbc24c4915a8ca052417e856728ce03cc05880b312d6245449a8d0d155e292c5799089145924d656792171aed21a61b68dac8b2b19ec17d800f2a1e1ee47f1437f81a60c3c31c800506fe19bc3448ed1183a390c0088bdf08d21b6410d908a86ff034c18786390c6a183c002837f0b271ee403b849f1f910dfe9f0801124965ad4bc485ab23ae1a2401c803324861714482430f81a6001418c837f0e120c3a0d9d60f03650dfe00280d30632004c2b38149172a00342f784ed09be256218cc40926190c3e002830f0cf6034c00787b70119099e55b8267157d0c3e069800505d6207c33c86770cde00e401980791fba33b4268850d0a9d0bae34482e9179e4c3400842e98f6e12a436b40d3800a03b417586790cf619dc0698147032a34c2069c00506fe1c0c175867b103e03b417488b704962fcc4338865061e0c64319859501a50c663248fd9043e4daa187c66f0cf619e440f830f1fa50ba61bf80050e060bac33b867b0cf2208440f80ed05d205242f1807f0f4e3f645f383f506321b7c0388934863316742c980b1063221aa1fac60b1e1654421c7c66f103e12942df89050b4621ac08a804285d319bca32867b0cf2274c4a2893b1316244c4b185fd05d10dfe002870907ea001417586770cf619e441080ed071e18cc1bf80390b264f8c0a4886510d221aa1c7c3f5000a0bac33b867b0cf2208407686491fb23f4c29a853902924d9436f82bd043e307c21992c3071d0fd60028709000a03b46d0853507e9380e3a2910c9b43001417586770cf619e441080ed06fe01fc03c81490bc7105415e437f8bc601c41bf86de8bc7178c9b386df00ee24d61558c6e8bc71a7c1578c6f00ed0bae07685e3000a0bac38181e50c6e36840ca814700f624d43cd915522fd24d600281e505d6178c03d80ed0c6e051c0ca87031b4224d47798f090c1e443c69882fb1fc61dd470b88951ccd3786be28ac89a6301ec03a82fd057924d63818017043e4952436ccf7001d178e00282eb0e0603b47848c1d07eb129432442eb81da0bac0a3819507ea4554a8f80050e1203b41758195028e0fd48aa8637000a178c64382fd1f023f4a2f1c0ed05d618dc0f28ef3032a051c1fa915516e656540c9860f0bc601d417e80b12cc646ac05984e7126a23ec39c85f10eea21b496c8ac515ae526c6bb486d9586) (ReplayFast.packedGroup 6 0xeb41be883900b63a9c19d936f059e449407a804126020b5412e82ab042e1e141d0805f063a470a41ccabb07eb357455c437d875a18ec31c8eef118222148a9878485cf0b9c598805a85cf4c6455b40cf8c6a2c9405687ab0c7618e406786fb0cde33dc50395011282164c173953325aa0df488d8ad314ca42ac1fa437da2362b02067c635015a183c067929f19ee164c1d68b2506fa573c41c955f163520e63d588392abe267e9b6952490732f24248883912b32a7c440ca711c162b5241cc59120f5198655785e186922a021becac1153a552c1be43ad8f5610240a48c6f1bf20a8c93a854d0fee49742848eac86fb2b04aac8ac282c32bc49708b1a819f02b431c8635253e33dc2c982e706fa0584ae78b2525aa0eb40678afd15d241048838afe819f033c55694b1153d033e2f08661161e29840678a448cc3220433083f48bc32b4c52b80cf14750fd62a992ef223629fa1d6ca9714a22a3ca3b8a3486fb33dc167821b075a4a841be91aa875b1eac4cf8203056e0a3c45187f485cf00540a482fd07ea2f9a0b0cac1153a2a1c55c8a551472033e1d69090815b18d4173830f015a20e431a82e7000a02b4067830f0c1e178449d946710a605844ac8acb0de628ea4acc5530ed21bcc644476994222e5c519416185ce0c3c05680cf0c6a00142f0893b28ce214c4ac8ff90f720db48fe856705f251940b091ed016202cc49a8769153e4bd45364769a8ce33b4a3289352a6639a4ba2855325e61da24acca8f106a5f4a429d597150d17862f08853195e2be2429c5e110a65584371888123221ee44e54853951e4bac3798a348bc32af42f08a86819f0b9c056830f0c6a033c41ccabf29ae2b445868afb152a20d43308d4114f912de4268a7c815b00143dc86fd0cde41bc41c86d904360874845952b096e12cc4128593091a451405480ad01460de4b58812302d21832067c0cf05ce0c3c00286350c1e25645768acf15f2154c2d58caf1276214a657ca93155229846578a4520d6524c5134caf86a23c645884959819e0b9c18780050c6a3f8c76c82e7000a18d418780cf1fc6183c49d92fd12b232bc5648a9f147629c498e8a1c995f154c6578aa514da20d43308d40995f154c6448fc10f7220d4657955f15014c0e1ef920e995f20d44408caea5fb18d4173800512761c243dc830f18820db48fe821b179212fc12c856705f2074ca8a946523da1a2c6764caf87c20bb44268553103a0cc483d865d195d4bd62a98d40a5e70bb497752cb951a16ac5444fe3aac21ee438492cb110246444e54e0394ae2b2c51d8f1915a9272e96a8fe313964bcc52b8acb14760eb470152f387c222042a9884d25de197433086d900ae29724e5ca77149e272c51951918f72086c989865d25aa464454f978114d946463dc821b2626524c96a865d23220f84bc08d08a5df213440e5191a926293c8c88a80a597294454786610e8a4bac965868aa5d72a243078a6b23f2524c50b4fe3af4a294a067c2e7061e001431a8abd150e17840678ed99276519a41cc8390009033e55987b914de3e3c384893b019e263c04045e1953a2acc3dc8a550bc21bf433786d9040e29bc7c7880b909a48fa2f0cab90e8a0ee654e8a55075a3e3c886888f292628e2173c63b0c6a0b9c4058ed9012e10242f083b91fc62cb21dcc80b0c6a3b645608b0715a62c5458794cb164a183c1dc4fe385ea20947f1935e9db318d44058ed9159a2acc56492e99ba62b42830d6d31c462b5276cc63510162c9476c8b3710564184582882b25a7216c53e50618dd62a9c7c28a789db33a9c76c4fe398de22fc9bc4ed98c6a2c9442c480b85ce20e44054b89a8b25d1a41cc7b90c7618e44a0480b971218d441c8a9728b22c3c57e866115825514569888110152e2617388390f7218d4592863b0c722e246658ad10de225045654ccb976a20ac3dc863b0c72183c2a98ccb1db2250457d4ed98b221ee437a8a4717923a7e248907a99971b8c2c887b90c7618e437b86f112821ee457c8a41151e086c44086d90cba20741768a76976b1ee431d8639157e1bc44a08ab897130b9c31a8b2529c61ee431d86391282573a5a2ced91519250633793070dfe087460e952b093e4f7241cc7b9081246b2173c2e7161e2c545328aad158220e49c08b1a8773154c74f8493092a28144bc90c317122ed453f42e78c6a0b9c5778ad11556332c53142e78c6a0b9c7f18b3d0dd62b345758ccb154d0b9e31a87b9077225045878a65152e2ab4560888105ce2d1457e9307040e516453f83e1247d2d1656985531072516483049418f7218d459295fb12824c1c10d911a928325048ed8b4515de2b446658aaa968b1bc49698ae8928357ecb0543b98c6a2c949748b45161e2c545788a6515fa45d457e8ac1155a299450289c112f210243dc8a490e1a47f46378941133e4a841dc8a2aa5d310242f0863b0c721bfc2ca859305fa48325a2c59108121ee431a8b250c7618e43078fe30dc6476c2ca859318de1d4c15586df09222f4c3788b4525a72b2c6658aa49fc757ec31a960a97931c347f145e1904617845e4952aa59f2adc6bb8ac8a56b19dc04652af80f601fc3698677179d35a614387f6828b05146b45261a4c217ba890d58b10aa44843739714a543086c12bc04104ad4a7e38280fca5374dbcac552978f46506a94ac255133e)) (q (ReplayFast.packedGroup 6 0x298c5ff8a469b0754042be8b2516dd281e941950119d918d66028027055e027c2be9501164a18d47a48a069997326c5bfcd5d10aa29dc31dc349154918d631a8c050c7518d6602857d0c690abe0138409055e24e63d588ae855f332c94e857d180a5404592863b12722dfc37586ef148e0abc5558f051a83298c42a834314f90abe0138c05253a10242b68ccb0c7624e47778b7f0dd61bbc5238f0d161a2c5c43996cd0dc610646f988bf14c622b417a91a903f20abc98883a124ba56cc3534cf595d61bac57749399272332a676caeb160a2c246b38b029997009c2be8c052a022c94657cac307b63d24b504c8997c207dc03143db87b62aea602d5010afa2c94013930d220a0c643dc840505620a9c9838c892a6630145788ac1163643ac6be4c05aa023012644d30d056231be33b8bca980b2154892833b26022cea59cc349167118ee2be863a976b4b4c58249398afa1a3a31dcb25165a2f6a31cd2a9284118d6592883886ff005433c837f0dc10fd61a496a886ff159423892c4804f18e431d80272f123d6c037800d001e00e41fa800506fe3ccc00c89390a365d0441a922b25ee388a28dc6fd0cde30721fac63b0c72009c7ad96b50c6a4f8475b83f52456492c4e79789105616ac007800d00de0b9c0498dd3003203f428d974117b621543778343197244ac16c8c008a3716ac6ae43f5804e3adc31c863b001e3d6c006803900de3ccc91592f706fa4a5c00c437d801a003cb3042e78b56382a067c34900b502b61a1805a804f18d4056929d0f6a033c002867706fa319445983f50a364b2c795870905ce20c43a985670e7638fc3a18026938f2a8c5da8aee8a370fd405680cf000a0df463288b3253a18d428d88312e52146c30786350c7218ec056929d0f6a033c002867706fa301463288b307ea271c43b8c6f15462aac53685fd109a3a7c8378e8f154931be4188c6f2d9a308a637c831000a0f446e58bb594ea240451f49c795123bc474f87091839146e1fa80ad019e18d43078ad51502213474f80050cee18ec31c8ee718390fd60678005015a0df463288b3153a301455f83d114724a745438ac3075e271c53743d18cee1c2c4fd437d800a19dc31d86391d6105665758b6f15dd033e0ac80ad253a18d4067809706fa2c941e88acd1592374c56890f512810f460ac80ad253a18d4067809706fa54042028b250f6a183c1fa83d1116a0b4407e90f51efa1fd40b3833b22410f462a994cb08320a545da85fd17b6215499d86e3165a0cec1a1834f167a49cc7ab83d120f6367c8b886510caa038c28d819911ba114c0aa82c900c52ed658b8dd316110fd6056929d0c6a033c04b837d2a022c945758b6f1aba2bbc87a8ae882b302b494e8635019e025ca808b25157605641edcb6f157d0566056929d06fa033c55d8635012e2c9487a83f4819f0df4a8084190c6a2c9487c80cf15e22c5458d8ac10bfa18d4569855313820a54307945914fe430c5cb86510caa038c29f88dd02b215d2067c0cf015a19dca808635164a1ed431d863917b621543718c1d13f61d4c81f87410bbe13bc9ee40cf815a0df487c95010c6a2c9455f80cf29c50df631a8b2506fa5404056929d012e0f6c07e8635015a4a7404b8a07875a5ca46578aa314da2abc5538fa514a62f6c6ae88550dde216619d8cec87b75404592913b07b62f6c3758aef15a22aac54a8a7d162e442c17688772f011a3e5928bda87b72cdc42c437d8c6a2c94056929d06fa54041ed868e8b27372c58d43db815a19dc5038b3b10a90df605686770c6a2c9431d86390c1e22fc632945905622f3c79986e309221bfc5918ad320f62b02067c6770dc61bdc4fd8a38815b02b406780051166493a067c0ad019e03ee750843c819f033c31a8b25015a101407d8ab310560f6c3d588b505a203f41be43db8c6a03ec5598ac9019e4ba456640fb8c6a033c59280ad080a03ec3d588b505a203f4a80837d9efa1fd4898816788aa116c9c482290522059c1ed40fb8c6a033ca658b25015a106414a860f06fa164c50089bd15de4e0c5828d9f20f61954328805b092a05d407d88cd11ba24a402685448b27164c57685959ba62c0a2c9c82b1d4e1bac5758d6716110df655f8abb2a022dba067c635015a43e4a8080cf159e418456840cf815a43e4067843c85cf1ee467a8592819f0b9c06780ad0f7243e431a8b25080a016c753833b19960df4983821b207d0df637191db1b060df48c090a086fb0b3410d929485cf02b4a8090f90c6a2c94560885529c62ed477e40cf815a43e421e80cf015a10143dc863b0c72016c753833b0dc616542c98c6f02920aac1518b73260e4a5481f40cf815a540487c8635164a2b0455f832b14721bdca7140ad815a1eac0678005180a22c438182b1054e315436f84b919d5033e31a80cf06fa025c1738ab310565ca2173c0cf0c6a0df404b80ad01fa2c94a8082e7075a016c753833b191235743778caf19db2a9451b82cf03f209740209124995f016c1a48a751502472c5354c89954e0d2453c43ad953a2b0c7058a6e85cf033c31a837d05ce025a1bec0cf015a03f41d68b0f15e22ab45608b1b10e648dc532837d13974b8457e43ad815a033c07e8635164a0eb45668acf153e5b4c56a88731be6295c1be89419aba2b2a1d6c0ad2a02102431a80cf01fa2c9431d82e705ea) (q (ReplayFast.packedGroup 6 0x208c35a8513243512560138213092a17f4b0144df94e20d0c52b449594ea372452d437d85d6094401380fd04265404592811708063a942b687b7092a0f1c17a84df2d6a004400785fd06fa006224ac027042612542c08a7b1a3a29822c0c5fd10aa42fc2a2ca7d0686298a1bec01106f9125653a8d1d14b50bae5929501004e03f410982eb150248bc3378117092a1edcbaa885506760d3452587011c764d748d488230d6a144c3069508892b22bc203938685d72a04a808d1d14cd094607e8b251586009c1098abf2a02045c174825100fa1edc6709387157109465618abd004e084c55f81172f12101c45591d3157219bc71185f10dfe37fc12888fb10463b4493981f306ce45a469c42e99dfa2152109c7a3116a229a07ec0fd14fe2c9417594cb01fa2b045788ad3155a2c1c24a8b0f163628144e089792a0218d4341866510e617f444588871ce6359c17483bd0e960f9476d82130f12231c3638925125e151437c8651068a160419b42eb81fa2bc45568b1b158217f4a809625004e104407e8af11582045c175840b0c6a1e8c9c34411915e22ac3d188be87732bac6ae8ae885cf19ec67840fdaa022c941dc82e7176a03f42088859164a54041d685531996180ca99868f154629b42fe8e9f0e8646cc2b896c50d921f3e23e81f90d551a3e7059149184629aa301cbff15851046592841112b1137e0a3840b074510461738b252a020ee45da80fd004e0eb420884df150229b453d914910e637cc52782f50c062154892914d1671180e40f92490cea5cfa26fcb252a020ee41738bb501fa0eb42088117004e016c19d8b3127421b249398e6505ea453415e8f150582207c26f87ce882310440678a8114ea29ec9708a7688232a8c557841115510ba64398e1b110e590c1de8daa85cf0ee4a808b25022e009c174838910b20b9c3d188af081a2154a7186e31fa6207c76886d904322cea173cabf15de2aac53e82e7162d0ba65928959004e0bac3d188af081654045928117075a180c9c381170f46009c457840b0dc64d9c3478e6105d22a8c208d2e115490ba643981170f46009c457840b0dc64d9c1748e0b229229dc6f986f5149e28cc208925f00f23c94a45468f8dc6009c540936d1e621044516954d0082128c2a592a709a1180e592950129c50ee6a808b250772538c3e386eb19da2cda1dcc7c7117e5404592802711560bac1d683b90d1e1b8c3018b111cc32aa47058a7a8c07180c1d68e6128be2aba730c117081a215419d8b3106922ce49398e3b24be5732301cd8315e50ee63e394e322321bc453b8e0b15490bae45f8027114e316c08b860305d60ee23e7c8250f9e17ba614c28104e91f3e0a48eca892b125475644fda2e630a43e787cd09fa3982727c2131c9d3bbeafd8854871700c4016838b13490bae337800d001e1bfc1754ead8c3241ea440cb2510a90ee600683b8882319ec10c84108d2b1a5458a929115f51a567e3918114910ee63db8b5301260044007924b2e820d245a68018822f045c01383b90abe2d9c00243b9804e045c00283b90e124aba1dcc117000a1ee4013930d05620c3c9838bcd2a2a54cca3282a7080a0f7c1bf869507723a7c4408d6d162d3a7e4d38aae910351944408939aabe27fa440cf61093224ec19d8d6d1ee90ee64298abf157224ec1dc4695aa66519454c967b110d0dfe34a8a8c822f009c08b8af11582540458d837f080a3a844578b150f6a359c587437f822e2ab4a808ac115e22c6c2fe802706fe1024b12437f915622bc3d588be855f005449c4117855e009c4409501022e1ed41bf8f4910b23cb44538e9f2b1e3ab477785b715d629d45518ee715d13bbe55d8a9d14de2ae4773c6e716b53b6654385b715193ab608b837f0f6a0abc44080271e922164796958f114e3a7ca808b7e9d3f19dc95787e929dd2166a80972886ff009c9418117aa022204157807f004e3a7c50381171e920dfc04f97ab075a21647564eb78cc22152756c02700fe281c5bfcb7f2f550dfe01382af11023a7c08b87ab1e5a0ac403f855f00f60dfa34acaf315da2a8c34a8ae8855319bc9844117910254040139105055e3a7c87f82a900fe01ec8cc8117013e281c7568abf15de2c5c5828a7d22de3e945318c01148e1bbca714ead910254040139105055e3a7c03f8a071d5a2dbc6764ead96de2aea74fd5011d3e3d24b944e9fa20a32bc5664def953a2d6c5374c05951a29d41f08aa2940f157c2d495bd0b421274813437f86fe409c2528bfc91030abc0138409140e1eac7a48f2d153e2c944404a0788120abc5038caf0abe009c2b68319180a37bc55f8b1714fa16dc8b78eef1c863e945314def980a009c2048a07115622fca808dd314de0cac9148a38995f54045928b6f15a130165038409004e15b418c929d055e01ec5648aef19ea2bb42af85911bde12449a34a078812009ca808319253a0abc55d8acd1e5a1eac67649cb86862cf249cc49d268d0abe013857d180a0abc04b929d081224e421e46359636272c58742af8afa3014a808b25004e0abc04f8635195e281c7a497ab10b31a0c5ed8855224a1bbc19d8b3110b22ce46cfc0411cc9216642c88549b0729d47058aa297ff2a040678aae940f009c60282af013e18d42be8b252a0232bc503807b00fe43fc8cc82a922fe360c5778a9517b6215488486ef0676) (ReplayFast.packedGroup 6 0x1cc2af8027254e03bc03e8117232a12b43db8b6108061b44211c117004e01e45ca92c304ea522c7858422882301cc25080ee87b72144bb043ad9b6a4d1a07dc5c10b3d03be013811700e6157c07d85930b2a009c03980ef022e157c07d8bb9075a12542088407060a54041ed8599285e4cfc60784ef006a1914347459980e6009c08b855f01f603bca8083ad092a1044203830507b619c424e93dd0d1d1256013811700e6157c07d8593092a1656b8c8a1b0b6e288224ac07301de157c013811701f60eb420884070929164e2af82bc89ff4b0cbbe93e4882303bc013811700e6157c07d950105d206442d085a9057a44921d6c0ef004e045c039855f01f61eb433b90fd23190c3610c8598857b03ac86c40ef80e6009c08b855f01f60c3479688ab075a1efc45a80ef2a02281c15e802700e6045c2af80fb061a54044558f2d075a1efc45a80ef140e127481385a10b8244921d6c0730abe009c08b80fb061a10449f392ad1e5a03bc1d6866f09fe4cfc60796510316409c2f480170dfe4b0c6e286dd09a2499435544ff894a01ca1d6c0ef004e01cc50381170abe03ec186950108224f9c252942f267e303c3f1818501d6062c81385e909c618340b7816d10aa477c19d901b0652114c11c8bee86672a545478ce115310c362af8191031a49845fe42bd981e03ac892415994ea301419940fb801a2d8a077c0730abe045c01380ef01f63cb445580970f7e22d45b180fd828e0af400b897c812f01cc01381170abe03bc07d8f2d0822025c0a3897d0bd2005c9618bf681f7102ca878011126d025e0038bdf17f901ce07d80fd00e6025c3d6867702b213b44df874113ce4f020acc0fb01fa009c03980970cee2a5c5608af1022e0eb455695010b2501ce01380fb01fa01cc77687b3022e229c0bc843b086e056404f84ed2a022c941868671137e1d044f189e7263e095493984fe861b2c9407d80fd00e6009c77681590f66229c45a916e82b3009c07d80fd00e63bb427687b300fa540459281170da619dc5de8cd9042626fc3a08d870866278c4f3965900c64194318885480e7009c08b8b2501f603f4a80830d00e619c41d68595013e180c31a8159080e003cb5a924b1e2a3e94b0a92fb19720d947324159964a03ec07e950100e60c3431a8027022e19c41d6809f0b2a180c182815926760c143388fa529c61bac3778b3d148e46a40fc836523721a9c93995990912006231ac027022e19c41d685952eaa0c148bf860395d62c2453c8fa514be2154a71833b069a436c5214595af12101c18283da875b1b4c3d6912e861b03ec03986712a0203f45928027075a0c3404f97ab05d2310c75b8d830b2a29b47d2961514a628dc8d4875d10b5165642a833b16620d24939869a8b033e14540430d81f603f40398671022e009c3d688a7117e1bec3ae830d0d490ba64578973115501ce07e8b25022e01cc1748581080e45922c0c0fb01fa01cc1748b25004e1256182916e86fb1dfc7274305916a5ab2174d501164a2dfa039d5010b2203f407d8b25022e009c36987ad0cee01cc45383df080e310c9638187117e216438286d9040e42bc1828a6d150a0bb47988a1906620cec17486c8860b42bc42a912506762ce4174c2192e363a62128c1c7043d03f607d8117004e03f48d087b309da2f74aa6954f0bde4b0c0a0814900c624f433e8baa81fb03ec01380fd0f6613b47528bdd2a9a56bc2f788210292243a07ec0fd0816100c08b8b252456492c70591a4826b2eac30640fd804e15b407d8059022e03f409a8179115e5e24008800f2d6a1e746e9801881fb1b4c3d686770816229c03984ed0bb626fc18240fb84a203ec07e425184a203f4a808b25022e009c24a809f05d22acc5648ad514e22b346578fa514ae0df42c0961514750df62ca8acc85d309440138495013e54cc07e9501164a045c29282e906fa180c31a8aed14f63e9453085812026291231ac85529c618d437787cf14ea28cc53585812212293a3e7c33b0aa61f3c2c08a3f0bfa269c2b8874308fa280c70d86a30166335a3e7c34f06860cec81f8a1305b24c0437cd1af037e089231acaeb14f23e941a68a5f0b02290a301cc9b0b2b22d442a94e306764dbc16c86e714ee33741a797411446101c9c9437d96122a0402d834d068635745258a670b022bfa174c027013e045c55d8a6f1aba2ae4174837d0b030b641b28c0124e60892292d5332a022c941ed8553230e14948b796cd1a82215444385710e861f3caad4525964a54048c386030b2a54046b34495804e2c94a8080fd04a21254201856d022e160431a86f9281e17f42019501161a21cc6a083c705ea2dcc1d081410a4a56da37cc403004e503c5774635964a540407e8251004e1254201856d022e18d437c83c705ea2dcc1d081410a4b14940f981fb04e91be63e3868f90aa538c4e5933a8c6b1f1c8b7460396de2baa2c0c403004e2c245b7940f162d1256537832b06fb404c51c42eb99c22ba2128c2eb04a2009c07e82132a022c941be9533092a180c53e8aef0c6a19bc42a834d069e291c2c08a288c072c94a80802701fa084c12882eb06fa1254301868f1102354c3378027069a0d3c6b38a45144e16063808e3b0b024532347d533004e084c31ad515134d180e0138a7523a62ba4337885506760d3451f87011c764d742c0d1a91bfe)))) (q (q (ReplayFast.packedGroup 6 0x13a638091a8896f1d2c3a688da892b1d546734423867655621edc5ad1c150f560f98022873307cc35243898f72229a0bcc66f27b904d63778856822f06b4b9c40fd880a5d3a06cc4b715a101ce6878a18804f009c0398005227e01cc00280d90cee1eb407e86fd0db2009c45388b3022e04d410f81bf19ca11f40bc8a9d153e2a8c7298aae82f301cc07e80050dfa03643d6830f004e19dc36c8117026a087c0df8ce508fa250c5d18551114e22cc7c18179128e214c4ff82852cf617f44e3428590a620c4a33857082f301cc07e80050dfa03643d6830f004e1b4c33b86d9022e04d410f81bf19ca11f40e3873b23721d0c4a18ba3275617642a888a7116610340c391cd040e3e0caca83d502e202cc0bc82852da659ec4e389df13462952142c579082105e61ef8ad51502202c533413580e6001406c87ad01fa0c3c01386d31886045c45388b3081a19dc37e86d9040e0f7ca49821900ea56d47688e3f0be234246d08135150a345c529413590a6154c6d092d51ae6213492d833081fb01cc013800501b21eb445388b30cee1b4c7c1830f022e473496381350abe17a42d080fd10ba1b6209ac073061e045c013800501b21b4c3d688a711663e0c20691cd18860f7c33b87090db2081c07e94f10bd25c9c27388230ace08640e381bf0e761d0c3b9805d05225b241879465000a0f6c142906302f259ec09a9148850b2abc5428a6d20862a920bccd0d20c505867e28a8681fb4b0c7bd89e70e7503660138073000a3e0c18780fd0dfa19bc6ff80d90abe20942f385ef0712511a06cc073000a03f433786fd061e009c7c1811702c20e6460f838910463b441428179242e108c54e80d91545108e9c1967b08461d1c6b695951062251c429417980e600140138f8301fa1bf408b816107320e24411866f1da20a1460f830f02f21d0c35281f3092a2a745578aa9217e2aaa24ad5952a665b142114179804e01cc002811701fa05841cc8c1f061e54cc24a8179153912560398005004e3e0c07e86fd022e05841cc8389104619bc7688285061e54cc2088e8708472a6458b8a8113fe292c1f0893b068a3dba208cac3150e29bc55f890114710a16337821903da49bc35281d10a260a143b743998cde1bf40468bdf0a350e26039800501fa1bf46ff866f004e179c2f792c31b8a04ec7cf806282c30c3c0028cd911660e2207ec073000a009c89f807301fa307c1878005004e058445387a32a2a0e64865946512710dfe3858d7a82c301cc458951501fa307c1878005073205841bf893b10a639a42fe89fe86ff4e0cb3d9515073251941bf9493082255045748a5b147e57ac886437facf6214c4ae85fd1b810586039830f01fa307c458951507320014a32816100e60c3c458951501fa307c1cc837f00091046a49893b12b617f4aa0439987322a721bfd51528ca0dfca4983db2a8235b4bd1437fa8ca0dfca998853082235b46e04411934e2a621edcb171b5a2bec49d8542873354cc0bcce9f1545058649d900113fd04d646a8e03109a311207ec16101fa01cc1878005022e009c62d8011001e04d440f8eb082c303f4039830f022e22cc206414b910e2b0a09ac00d12fa4b14006814b09e503f6039830f000a045c01388ab115e22c43db8bdf001a00440078f150e121a2431c881f258903be5648a752baa2a8a04bc6cf150d01ce08b802700e6157c0778af11582025c54b8b1b10ee17f409a817916a603f499f942f09de24f40b0864507b505860398027026a045c077809702f22d4c07e8bfd03223cb43ce8b15152e2bc45608b1b0bfa21dca80816082f3157c03e81790f6613b46108b75250e04fc961860d1b0e4c8207ec0ef15e22b0458d85fd2a02025c54b841101fa03bc5788ac1163617f404b8a9710ee54041cc441181de025c54b813515e22b0458d85fd10ee01cc2af8671093a4f741edca65075b0ecc6f84399962a05866fe8afc826b03bc5788ac1163617f404b8a972a022c3c6b38b1501fb3a84b5c409781de045c0138161012e13a48d0409782c203bc03980971d4203f43d483991e59025e039855f004e3a9404b807d0a6614dc09a4097804e3a9408b80970f7d05860778073022e05848d087b309da30840bc937f17ba05040a4839b092a24f20b0c0ef15fa058458740fd81de01cc2af8117004e03f45a9416181de058456041358bde05249a340ef804e03bc03983ad10a2157c31883db18422dd43389287027e04d21edc02700e603bc1d68851114e0f6c45a8f2d086610dca80807d0abe10445fe859f0b5218d42e089db267233f42f485f108460c8c347463580e6009c2af84110b3e16a41d6863101de214408b866f28621b5c3229401283118c60778073075a009c42888a707b622d4208855f0b3e16a45fe8f2d086610dca80807d0b824ce467e832323bd180e5618abf19c22ae2211cac3157a388c55f43ad81de009c1d6842309d31eccb118ea488470eb4a8080ef00e6157c01384110b3e16a421184031e5a15b48ca87a90a663b2c2f38e430be21a3c5618abd1c4a2afa211c073004e0eb407783991e5a22ac3d488be8733157c0138399198213a421145998cde1bec36b43ad81de01cc1d687b309da30840bc937f17ba05040a4839b00f212567cd8b84875b01cc013855f08221254077807d0759164e5378abb153a2ae41a48e56892b) (ReplayFast.packedGroup 6 0x1dac13c9015006a25cc0f584c3096a0f5c247940900c2001c08984030c7a13d413b853b0eea1a0440f8d208d03326c55d44f58c7a167a13cc0a708de11d407380f50e4205740208017093a158411f8279099e121c114806303ea5a14ae3822488df0dc406481af1a9d09e6261847b0a06149c27a423f88ea158424e80eb01ce03d4390815d014e010423782af099e14ac00384050c8d043e07a872101ce11d438c95cf01d603a40ae871f0dc6029c1b880410d0225cc00b849d0ac2133c29e810f00be01842a38503029a001c23d82cd0cfa0abc5b9951504f2183c11f845307562d8458d8ac315e616dc8e7423f8dc606640849435047e0adc3ba87cd2706195c577410f814e0dc40878d4f035e26fa087c371019204240874973a02a00d40f59409000e1284267854704520c82340c47501d603a407380a706e201043408109035e25cc00389bf090e00d40f5940892e701fc4b98017090e0894b42806292e740549b1468188ea03d438c847d0e42039c075815d0e3e1b8c05383710082353c064810f090e40549ba81eb2812001c3408112926f34f4afc4681ab9e18f49e8919706420eacb2a8b612a4911d607380f50e42532c0ae871f0e321b8c06a847482bb009c0ae4475964a0bac59184748b3710e459b857488eb2b8c7168ad2887315542a98ac685d72bc457782eb15e5044e19c95f91a7a549a07ac0e7014e0dc402080f500fa03ac6128113002e47d2089c0f5014e0dc40d68d4f0082039c064811309a601f40758cf308ea0c546b840f581ce029c1b880410d02353c4e3868f1882166c00384a1205a14dc07a8013044a096c16c8451087222b44be459b814e271c073837100820b348d7825b03d625cc074849d0b36167449b468181ce029c1b88041018a0324084868126ea044c269849d01e91a0600b81eb24e6331400780f5094247ca089d375090e08a403182d3140d039e053837100821c3441e8bb901ce001c25189c709aa134c06293750a5a12244828c5901e9039e3868371008220f405380e7032206b403a8d4f093e032426a84d30a16043e114953900c5029e1b880410b52171408786810e1a20f45bf811300fa2ed41d583c70452029c5ba411380820dc4340870d17722cf408781130b82171400384a317be08a45fb832904721b7441095da97ef08a43868bb9000e128c5bf80f5002a123c22e84d10a9622e25efc6810e1a0104053845a9773086c166825a96eb039c03a93cd093e335426885650a9a2dd25dac10f0d021c341b88041107a044c19489cb000e039c0c88075279a114c24f82390db9116e25180ab8a8e1342053c10f0d022dfc59e870d06e2010441e81130b8a121c2898511006a0be44ad80ab014e0c8c1eb870d0b520eac1e38bb504b6086c20b845b11724fac80f4bb585b217b45ba4b7f96fe57fa59ec6810e1a043c2e285a906e2009c59e8329235e0eac1e3822905b22dd45bfc48d1c752dd65bf8b6995fe2c5c58d86f116452cf62e286810e1a0dc4020883d03a607e45b483ab078e08a45ba82cd04722cf25bac0270e1a096c10d8b75080e064c9f386d329022dfeae78b6096eb573c0138007277a128c2a392b509a2144c3fb843d16c233425b4c6810e1a043c1b88041107a044c2e089cb167a08e45bf8452967b4da400380e700ea4f3492a46818d020dc42d485c5021e044c020868f167a2da4596832903a6573c5d194e3162a2dd45834ba396122bfc6ae8b1a96ff101c93180f496d322d46064b3d8d0201041b8868f022617042e285a9167a074c5b48b7f05b222d466e9301185e101c0384b7fa9962cb45919457162a2c6c5bac7bd15f92da601386e30e3e2d8e5918b1515822b8c58d8afd15e21d3c5b14b3d8d0201041b8810f0b822cf417c832496c33dfcb3c4b3d81ea3f2c59e8b6096c721d44d34b61880e01ec1128253088e22aa59ec2f706491a0602083710d1e17042e2868112f91a3e38c8c248d03044c087837100820b6438f9301235e06fc0fc8a0704520f4c347854d1b5e00d4340895b1f364dcc3fb468f83f2170408785c506e201044be871f0a9a1a3c0f581f909a2144c4be82d90fee096c1598224966f3dfc2f98ae4940f336c4e5c07f00f60b3412d807108a5271e1b880411a9e135426981af0a1626fe114942b00c51a3e1b880410d1e03a4250849d01d600d466380068d1f0dc4020868f04b646bc0df8973844a01fc03d89728d1f0dc416c82cd138e111c22894392eb24bc46a78b2d137e16a441182f905ea3f2c01c847109364cf43e19035200a1a3c8b78b1d1c6a2c1a4e3c371008235ec4df82f905ee33cc07a8313032206b422b49bf85b245344becb2d2a4e0a7c753833892e712bc00a80f492bb1244348495b81ce25660d68e9892732da4558492f8cde3902487c55515cd240648091fb000924061b9890101a62ac41b68a6915060b945628377145e58b454d490186da0ddc5738af514d228bc7718ac490e71c841b693b490b715f442d485d8afa0c3c872885ba06a2e5a42cc3bb1b8d21461dd841910660c045fd96c7004e2a2a405c5f91b391f8e53589df149d1f3e0138741039a401498f807f00f64e3a3dfcaf51a7a2b12368cac50d9f5aa457a46c98cde1c0460e469b953e16b454e468f957a2bb469e8b0e8c6b0d1c51546318ec23eac3fa45d983f61a922a1c0111e39)) (q (ReplayFast.packedGroup 6 0xdc4a0e91af043202ac0d680630406030cbb4849f09121344089811708ba06440b5812082271fac49740c386e2030c4ad40ab80be01842a68203091a1db474684d0806b0dc4020803504f200dc3868bb9107a044c03180ab05b250748d7811b00de06b409080c5024e127cbb4411b8a9a116c3d285130fed02ae07385c52a0209e40898063006a00dc02083710e1a2ee405582f9018a256c0068b7f1d32094c251845b0c72074c289811b04b608e41d583c713ce0b3439e953304ed0b3611c83ab008200dc3868371177202ac062895b001a094c0e98b7f01ce1714a8087b70f5e443c13bc43d2a52334211cc37101560314931411b888a0c8a055c2790226018c01b837100821c3441e80e70b8a16a408d8e3b0156127c166411b891a121c16640ab84f2044c031803706e20104386883d1772039c2e285a9006a38ec16680ab12b2039c08d80b304f2044c0318041006e1c34268850f0a7a38ec31c83711772171433c80ab1f921b743ba8277063a08e4229845d080e22e213bc0e7022600dc1b880410e1a20f42e091af18fa0ae499395150fa625aa089c0370e1a0baa07ac821104611ea01bc0e70b8a16a41b8804101ea02cc347803705f2105c08982d9260209dc191411380820dc434780e70b8a2cb4089804106e21a3c07385c5165a16a45b1403786e2010434780e70b8a16a401b84178dc61c7c0ae8b6285a72b0c56a8ae50be632c2166c963127a48d44894037806a0dc407a80b31d3206b413c89bf00821a3c07385c504a6074c0f5803704b60b641668b2d0156258c49e892b122601e48f0865f1c6102ae24380ab002100de01a837101ea02cc74c81ad04f226fc0208037090e0b4c03880ab893602aa169c03701ce171401a837101ea02cc74c81ad04a608e413b82d304f226fc020868f2a0217042d48455047e22e41598fd9024e15343fb847308e21d0c3af85150bce443c5d183d79efe221a169c0e70b8208fc03f82b30562029c457427781ea02cc1298239006a0dc474c81ad04f226fc020868f01ce17142e085a90862112411f807f0566029c7be88ad0865094e01a83711d320ca422291ae821f2b0456992571aed03d607385c10b8a16a41b88041021e124425e84b90d1e03d416c8253116a3b0c11f425384a62b4c4a08acc84a75404a65825315822c6c5f18af084a720e41dc8d4b20f6357430d8b0a821f09e413b810f00fe039c2e085c50b520dc4020868f04a509e601a8371019206bc74c427786e20104347807b01ce17042e285a904a7094c11f82d901eb03d45968113804e044a11fc37100821be412d410f81ce17042e285a906e2010408780c5001a1a3c4df82cd047e094e38f815d01e908fe00680a704b601c48cc82ab047e15343fb851309a108fe07a8639004e15b4a93829f0a4a361c39e410f80820dc408780e70b8a08fc129802702ba049c13b806f191e260a13bc03500820dc409082cd13960c748d7425381ce17042e285a904a61c6438f80f484a701041b8810f01ce17042e285a9024e309407a412786e2010416a812700c508fe0208371021e039c2e085c50b52046c34789bf047e03d438f8126847f170405385c50082009c0ae8127130618e4a29952b090e179c28684d0824f0dc402082d90a9a4c042688487006d039e01a83710082049c2378f03016603140d680e704ee043c13c823f07ae094c01381b902ba0b4a1ebc23f04ee00d478181ad00820dc438686c9177200448f9425384a60b4e94284d308b2142c16a806284a71c6438f872104a508fe01a804106e2049c06280e71e0606b413b810f04f202cc2378039093e11cc23882d307ae1c8411f43d7806a3c0c0208371024e031423780e704ee06b408782790072127c239847105a60664059928519e6309429e81f500c61534129894d206a0a7cafc83390b561962169c027037205742f392ab250909e62d2849d19a509de073803527720f5c0208371006a049c062846f04f2009c0dc815d164a09dc20b82d300c6151c26b848d0867549c5968bdb0671105e1eb803500820dc4093802703720574062846f04b646bc0df803703f207d4aa6849b120a335403143d788de010438684a309aa151c03182eb83ea0b4c8d7427980fe00d478181ad06e2010413c87211e9e46f422894ad19b509e601a804106e2049c06280b3047e09dc612825284ef0dc402082d90a96096c8d784d5037e126c01b4253964a03d61758b2d01e908fe59286e30e321c7c17580f596462c94a80859b1581039e02080e7205a14d429586e30e321c7c3868721099e573c23e81130c7a091c59294e328ae2c5458d95e915f9039e01a8f03035a01041b88127018a029c087883f00820dc401a8f03035a043c05380e701e9043e0f59409001d03d60208371006a049c062898b128a32f401b896317de03d438c871f0e42244c00c95d3127903d661291f281cf029c2b085a2814f190c0138648806b043c13b847501d603a407380f50e420574053846f029a0dc4020827907ae105c16682b104a65a140f58063006a121c272849d047e11ea20bc007082e12841e382f5074e09a41388063006a121c5eb43d781d603a41b88561006a07aca049197082d09e62028007094218f427a927d1e6e15842199395006909de08780a701ea1c840738475048e1c6407580e90e3e1b8c1b880411d5e) (q (ReplayFast.packedGroup 6 0x24ac5638adb2e5a2fac56f492b8e06056474d85a90f4622c47b287432105216e42d88ad80aa0dbc2c78a2f004e287c3d187031d3622c409b8a2302b22fac7b28a270e86247425c87f290b7163c3818bf30b66216c5588a6d004e213406e8e2d1541216e2d981591b6120fe24d80270879163e02a836d1126037a2b6c6d709971dd496c40558ada3e2c02a94a70e062fcc09b81590b1e20fca32885b0c36132a42dcf8b00aa529c3818bf3026e05642c79465279120fea32897a8b1f01547c5916b02b204dc18790350b1e216c41f8af290b74caca32885b110e217658f861515c9216e24d8615087920fe09b8ae922d605642c78beb15d9190e1878ae68b1f1c0c48e86770b1e390a02ac70317e605648b580550b5215b449d84328adb16fc8b5405592761c0c8b585a91f162fcc02a8a750e062fcc09b81591f1645ac2d494650ada28645588a9d01f3211407c456d8e062fcc0ac8f8b22d616a402a857d0c86285202ac57d00aa28b4579856d155d01562be883f122a015451791d7158920fe5518af5233624423f2c7e5145920e67338aa28fcb2abc2b68a808fc3142c5588a8315ae28bc7e091c68f9b19ec88b91c500f24d9a139cac915aa17d4563415982b21c0c60185bf127609cc3b5d149150109ce139830f04a515b658f94a7265a2442139c70317e605642b782730a161c0c2b78bf30ed61f3458f856d145d1f369fa87cd192628723e6c34727ea324cb91476b95622a7c7a98a8484e7300c2d48aa314ea288456480dd15ea25bc56c8273061e2a3237cca2d0d932bcc5408ae50d1b0a4c56a42eb8fca1352152c67908d248420acc0df004e094a06fc70301be04dc5f9946502b20a94129932b0bee0bac5588c23110e2a6c3a1849b0cee1e6c721873b04e24fb2175c1370e062fcc1758aa5153a129448e92e115510bae3818b5905d628544a98a1e85d71c0c5ac8253034a1a3453782eb0d1f16e432a468d80861a344a98ab48d1b06942dc865b0d0314f46eb45f7955e2a0458f895315c90a963818bf3026e037c5ac899b0abe0c3c2fb9765145a2abc5408b1f15320d1c42390710d020a922fbc703123a19dc7ea8e3f007105663818bf301be2d6457a85f7061e29d454682ed108e28845518347168a0564340c20701aa2fb22fbc70317e62bcc5c8813715d2519412985478fc2221c5f5874315da19dc3cd8cad0db2094439d40df8e062fcc2a3830f206a4cac2fb8aa301be2bd22fbc5f70a8e0c3c995870317e640d4340868d15ae2444538468d8e062fcc2a3830f0bee1a04995868d192624ec50a468d927628ba340c93b143117de2a3830f04a61c0c5f9903501ee17dc48a864381ee519c6d845f781ee519c2a3830f087240d4be58ac88a8f1c0c5f981371276519442985f70a8e285c50c8dcb145917de3818bf3127603be0778a8c8a8f519428597290a8e2c7c5588a830adb4aec54d4547a7ea30da292cac90aa62ada28dc62520f5143e87280270871130e1ef83a10a1510e626184391565142e87193b11fa113ce80b8a80897b3114b00833689373fb458f443d95b62b943a48ade88633ee456342859566286c2618b9683cb29cc1f48aa0826f07942cc87a30e0604dc939866f002e07cc85d87db1d821d7488787750ece080c5f0836f05ee581c3538bf3087a3bcc142843122d2354430785eb206d10c65a082cc83cb12440f2866f0e0604dc0f986a7073f12cc43241e5826e07cc85d875d0e0649cc1b7833b0cde2f8417b8cf717e622c43ed910f0552081c0e3909f0cde1a9c9c3828503ca10c453a41e59de6126c0f28139206a31c41cf449ba8ce3bcc24d93b1188a29b45408f2714290a16a33847d163e2bd45418ac515ae4394517885d0bfa0a1209bc1370e0612f2261c4391e2112f6244849f1c76130a237d035112910ce50e8ac91b622a7a152d3b1188904de381866f0d120be41f384330986219c43285a9194211bc4428bf31182018c25984a309721a4c6728317054a003410f8137179638fc88785510ace521c81a84bc854b0a9467544c38cde130a219c66f0e062214219876d1e02018a219c7030cde1a2417c83e70866130e767859888671c0c337868905f220942b3860908de22c499780af014a15445f98433127606d40b883cf206a519c25ec68d15062b5c42d8a2e88671c0c337868905f220942b3846f015e02941f3807b043e10ca24dca8925122a1a219c94728ce094c30488b1206a19bc38186d90fb642ec35184b3086645ac18b90d502e111d62cc87a50a3511be381866f0d12158c71f4451908e0fa419b439f879e0e7a222c847112d10f65648a750b321e8c57a884517221c0c5f98aa30eea3292219caf3233629d44358e9b15ea0da455183e91de6392a218ca211592037457a8aa307d2519c04044178e3a300a18ed32b22710bae53a861514e50b3677b8fd1112d0aee1f484c48527037442682798b6638b213bc8b7189106862fb81a084a73dfc5728af30be62b0a11cc3ab0455080e7b884f2833f109421382bb033d07de0c980a6828b23bcac14127963a044eab388548187127c24484d0815701041b88bb9006a0b64a0e91af043201bc0d680ab018601741478281051a07dc14994bd0322100420385c10242034405281130daa12e48b04113802a3bcc0ca83df123a39c40a29533224d030e020803505b2) (ReplayFast.packedGroup 6 0x1e6c33b8b1d19a2332c61a4cd1998e1d74ae78a830f3619dc58e8ab1069230d658e885521fa30d2663c79b0e0e331c58f8a83163a49fc558867721fa30d47054ccb869e559c01a8a2e998f2c7c45d87070f3619dc5418b1d193602ac87e8a2f15ae0d3c7004c498f36017c3af87f70a063122662c5f91be532f61ba85c310dd32e63d387a5001932c63128ae4995f19dc3d288b51cc630ac298955d27522f5264dc4a32005323e33b918898e3009c5634c698e0e087a624c6772011310e58d92d9163930be56a8ac704e6477452b4c2595b61bcc51e4c1f95c2298c5778b17181f17d48ee4c0994963d9451e4c078c7a18fc2528c0597920032600cab90de22afa5ffc25724f12ff67b28aa297ef209cac54bed954e1bbc51b4be38b5221525f0c5bd10a92f7e54e85b715450cb64ab832d12dd2f5e558802715412ed6ba88a9c8d130dac020871903f245349398e6519ca0be4244868896c7009c5b1873b0e724c7c030931696c7009c3b18765262e4c7c3a04b538c7e18f400649ef805a00bc72e8994854322541508898939f1c5c4a6498badb62afa4bfd575115214e44554963836a05c249eca2715be4e8c53d49138642243619189d71e7d241e5128b0b159a2aec53c893f15d5240e17a814d17ce10546fc45478e2a1a8a291cab515b62b1c2d58fee88eb40b422c42eb91665f3c93e82dfa4a6001a12cc82f279d024e27d857080df31a43c785230d8900e63808038801f0a2c16f400d8022003c006898b0022003c006897f000e2d4c037809305d6484a037c00716a601bc1758259000e2d4c03782eb10a90ff62aa8d0e80df001c5a98011001e003490f40398cde1b72019c00716a60bac4864007800e5ad200cc87b0a8d001e037800f0022003401c803308ea116400c802713de003c008800d13161714921800727c2184417583fc88eb0044007800d0e2a0064013806f12c60044007800d122627bc7d0887523c235e21fed1d712fd0066007800d002201bc00c93f307fa273c3bd800d001e004403783fd08ea273a1fec70907f911d600393e127e6211430d86ad112a0044007800d10f6001448140078b7e001a094c60f13e5001e483800f0022003401c80070b4a5ad423a80931ff6157c4f7898b0be6183c17580330caa06640d281292485241e0078011001a00e40378033127a003c008800d12c611d4049800f001a00447fd8039000e1694b5a855f13de262c2f9860f05d621d46f9912b1bbe36c49214475802200340078ffb0abe27bc4c584752d6a22cc8298c5124863b8c8954475802200340078ffb0abe00e400386470b4901be037924b27c2003c008800d2d6a262c23a85c516c6490a23ac00f0022003401c80332d6a1c6c4838093249647cc23a80051d3627bc4a993f280df1c6c0078011001a00e4003806f17da16fc00285a51d36191a5b1c93f27e6009c5b189ee974718445cb4b758eea4822483c90716ea3b249f04b75920e009c4f7924b001e00440068e172d6a262c9218b638c224762483c71b00de0044007800d00662d8c4838bf322552d8e38e8c08920f241c06989ef001e0044006898b1c2e5ad432392430be636749f085bf19a5241e0078011001a262c483924b19720cfc17288b700722d8c23a87031226219c0f083751a22490a5b1d24b27e60fcc65c833f05ca211c5d389ce96c320cc19e9298927b217c22c42eb801e0044006898b05d64f842d596b48a87189466442eb85d6150c00885a9001a003c49e8ffb0abe334c764864685d72d8400885a9001a003c49e82eb007200cc003806f0f8e2d8cb5a85b9248611645f694930e2a0dd41b789cf1972244c049924b2256083416181e1045d2d8e00885a9001a003c49e8ffb0abe334c01980072d6a191c2dc8e7f2282490a5b0c0110b520034007893d1ff6157c669833b2496191c73f80931e2e0d1465c493d96a6003c008800d16c10bae0078011001a0bac5b08b5285d71b8c2d4800f0022003401c803308b216a40078011001a00e437196b505d6001c74d80051316191c2d585a527c10bae37185a9001e00440068039006601bc36f8b63127a219417586e300220034007909296c70034037800f000e004401c85a90dc6489c65e86dc96c3262c2db96b4921b209caac825916c2024a12cd4e30dc60cec008800f001a00cc0378259139e2dbc3778543180e243212cc6e306760044007800d006601bcb35890d283a096400c91ef243244aa5b0c011001e0034705897e968b0db402a4a078bee0014069977f24d217dc069977f000a2bcc50380df167b22f486845f78bee2bca59bc377240e21ac38e88bc96532bcc503c7e515a9271e56285fd163d260e76b8a9905da2a024bec59d032630724bdcf09183a064c2d14973894a375c833852d216d25ae5058ade92b719bc8378959a6661b724a2c1f90d42010c26b4941a1be43f407593ea92573d0c93390c8915b02cc2ba8ac48ea349740b7867d0a2211ac59480628a4307a43a8409993da009c506400190ea000404c85d1230a148426d47e190ea1f8242dc61b0c221f86541858f804e29ca2a3c6252ef5056602a836d02b204dc3818bf30b1e2ba48cd85468b1f01541b6858f0c1e3e0c06f468195062a6c17687e08b1f163c02a926702b21c0c5f9885b115a24ac5588ad7034a1a0432b492b90b6056409b80271162))))) (q (q (q (ReplayFast.packedGroup 6 0x20047868a6f2b2a5194387886f1d360da42a34f0d88222aec2e285bf14363c6451c44118822519276bc8b1158a2adc732c6151c69104620895948a8f2a74562975d194910461b687171cca29bc0028f171566010450d8ab505262ada188c5472b2a51943388311045249d454384110e2a2a741d587ff128e3b5c7a1886704ce04dc4588005158a40d48a14ed78a8e56541889275150e519418b8d731dad10463449596862356542a39465082207ec031867103e60c443ae86931db636dc09b8abb03f2122403a80c706460cec9b88f0d1e033abc643431188225194aca8f1506220be438a89471e013c56a3287152b2a151ca32841103f6018c6db8f15150e3b5c19180c71e035194aca81f300ea07e40218a1b1472151c7808f4315763c669b88a6f06963c3278ad4652b2a10440fc854703f6018c6db8043143628e40f98671061e182477880751e022aec9b88a6f06963c34788ceaf1c853c3640387ff04c93c06061849f0a9e14b48374ef19b6e031c09e83231bf205c41b494d89db70bd417c932708d601d26dbc36f11c11046a3284111ae719c43ae90768823565455f8edb150e3b5c6db8d7315762afca3286712b2a1ffc4008eed08222a744598ac50ef6444c44b4eed8e2e39947bb84c90d4d35ceaca9465157e3b6c5438ed706420bdc19480a300ea19c42a386fd0d4a33948dc8469019235cc4ad4edb956e5194aca85471e7a119493b82f516822a7450d916906da0e8c9818a389b6f5194aca8db71daf0da454e838306da1042768cba314dd3b3e38589f88a8f51943b18671091a151a0e6cf1b17ce073417ec2fd00e93ade29a8193001939be33886a30d4a35844d98bffa42a14cc39d4ba784e219c43518c13242a27aa366c01700265da436686a492731e7c3d0800c91b33abc906489d94b229a496d8a548fbf16fc75785a08d771c7c5ff42558eba3e6c3a183df0eea1e84395879f0f361f6c3ef87290f3a00340c68195030e3adca8b825515fe2c2435d88d9081e0e9c41185ef113923665338b0915fe061c22e8de3149623641b98b1a91b30f7c57f8b091502299c6f18a4b06e228b4b8680d70dce271450481552e3a2b0a35dc65f15021f642078c0d0d76292a3ecc2f5074d09563ce879b1f361d7439487a10f3e003475b9517030e06343ef87db0fb21cac3a183df11b22c2c5418255067624e42078a9b05da2f0c6068ba714992f0e5e18a9a92731d743d0872b0f361e743cf800d031a3e6c3948eb7032a1d0c20083a710460bd42f7932b127229a212acb0108ba103c6e383a7044a0bd44338e6f14d22c7412a9477149923663ce879b11b13b0e304817091b31dd4438951711b13ade3ba874324ba53c41ef8eb71d865584765d32b07ad3b0e1e783d3081d3adea8b889da6562c7c5728af30c2a2272696c6e72b15304e40f873b0a661cfa489c7af1825243648682f500fe09bc1d082b512260c9c75a8d2d104a07fc6c3867d00c240cc18784f09d6b207c2b0855f1d631cec3a0850909e1244e17a916917cd243617a8913121a0bd475889d704e20c9c75788250cfa01d49ba80a107463ad4006819520713ad603e84150c7a49f443085a09d630e841d38e41031a276c006863d0f6649f443085a10b4a207c2978740921b0bd479e83c706d22432757c5630ac201d2756c8a711523b1c0ca800c9d4b3b04a3345878b06161c3088fb88197208c21b836908860dd406583a29d430b0c379822e9d3f06942dc8e8da06a1952738c5f315cd0df6425837c9cd309645334e6786da3c5a730cd0f1451393e5558ae112a62c62720c3a70742063420a4e3f953e29b48ec8a189c633b8c5734bbb8ad22eea70dc40b0812003262ecc5d11564e3431f800c9c074e241d14d2985ca34a25cacd15172a01d2700c3bb04550c7618e8b089bff19bc67286a50a2649c26e4c5632e6e01d4111970a981715946054dc784e25ba26e2c6712c461d7472a82150e721cec006944d1f5a159c5ca816d25bd370653a89f3151936d6203840500190e4e1c98b1a92fb168c4be859e9b5728bc3bc8a268b2b1654b254bc1978200326d0c66f0dfe33f26c3c28f03fd33f67848c1c99af1c0466b4cc79046462a47dccfd15b50b8601a870b05c252b447d8cc7199719dc28493171995331e01a82e1295a19dc66385131b0e208c17c91f100e9361e3b1806100be52b433b8ea9019a029471f4cc7806a0b84a5683d106ca331c6b98321233a0a3c3b94d7385f201d4066805d0ee6122471d4d01963e3366b79888691f71c2c60c88b307a219dc0698ed11c7e209403a8cd909de23ec28a93d7198d0b8638580350cee0d943a183d3045249741e391b90a1235cc68088250ace0b847684d73a8ca1c2c60c83c707560d9443588b30b7e35ca6c1c615156d35e65808ae90c2a2b6a6b9c439206a35c45168ac315aa47dc5404d719f6222226b3c0f50641354e20083a09aa31ebc3d8c7b10019352e200800c9a8328bc1a78a829a73159c2b280749a4329f41a78a2899b73ef466d4d0d894a169a67ec6f115c133b60ca8eb499cf49b466dd5b110a9336633b800d13a6474266bc66f26b9334e5178a8315ae2b141a7805a99a3208417b82f928dd01e63bc8b1480ef1c1c16c825480eb01d403c80770019332e39486d6998f0d949a595ff2bb61dcc3cd9244986b331c3ae95cf1506) (ReplayFast.packedGroup 6 0x100c22b4bd38b8a1c2443740d9804e171406c8b17106641fc531836f2289036676780d915c22c5c57785f515a2184455f85ab1c5a2f4c32a865101aa12440cc853d1b1e11f47a593489d9f3b3c7da4feba8262bba7dac70921be138c074c0e927993b3e767849906de0dd440f8f5b8e123d6c62c4f618e12392c62c4ed186ba423a5e7c195179d397e72f8e591631397e7b080d90b222c5438485bf1cbe3ed4a16886b14c6499c76895149f6b164458a88091f6a22cc58b93831be62aaa7dac591162a43447b0cb05109629f272fc80905a62c5c9c188869cb3211c53e4cd195d643dc57a4cb59cbe2b5263bcb01105e2c7a4b6c37311790d4e63b8a15149e0d4c536493594a60fa4534485b94ea216c53840cd800a03343e6c3770931138e7b08c5884070b4c44340cd8406092c06644418db209043fd420384060336066802701a60b4c4b6420386e6033401380d318b63c5ca338203145a3fb454042039f6a5454b4f81830766269c52d4183aeea285a066c0050e16009c5a2926906da24d422080cd1e1242dc25f849f107a01d2066c935019a009c0028cb50bd64f5c0c187cc819b00145a2870b004e080c271805f019a1f3265ac935000a2d14385802722d21f342718027000a24d48b487cd0aca110495391f08f9b2d1466887cd00e9138e01384e3040524d60028b452a2a009c62d8935137f2b1457a89a7163d24d601380d3137e24d45498a8f153259ec5f549bf95021dac65a8a7a926b00144df801305f23fac75480b324d216a45a2836d004e3c5c49a8e589fdb529c7f6493587e6211c1698e81244224d41654feb804e00145a2836d01a6316c1d58f171f6b54541698fb515ea2c7c4e388869f6b3bcca8a8fb51fd53fb6b098b9715a93ed61698889294d26fe1b680050e1635ec5a2802700c207d44df82f9295608a445e49bf80ba018401380cd137e22f25a4c82105ee3fb24e9c5a12382048a25ec20709791f361b68b488407274c7da87cd04053f262558fc893a714cc3e0975b00f647144e94c5b9fea009c18794f8871322ac62d83892083102c0064ff59fea41045885083874e2f9c13a506194a60b9483050778562088a838c259157141ae00680eb0b49418e3878e9aa0c33b9455450539efe37ca141c2d705064302797cf2f145d41261698ac51576210cb0650438c7a4bfa819d0331459410643f8ae480e72a740398aa2a0732a7450c909714a540de3a38f4ca0672bcc6878ac2a04f29d4ac68aeca02f3abc1368eb493ef1ecc3da800c8ac7158c2b0881f0b2e18fc44f89f6a0270b4c7d896c49ce339c456242ad8ac2005c00a85bf093a167c2d18193055931de92d8c7714a53fee5128add15d646ec52f4ff982723e741d181910b493fbe10c8bee97b319bc252906f17b23abc7b04f859f0a2a2a7f6c2f9280a200a7f1cab1108a2a7a7e9cc651cc606544bf80a69fa32b6c2aa8ab89f9728f42aa8a389f8f2a7c7e2ca7114762b344dd8a889f7b2b5c2ad8ae69f73444c5624fad9de60e127d5c2d32c193e964a98a8c9f4329642aa8a549f3f18544f94f8594a22a1c7718a16816302c403a4f7594ae296c8248b971425072e36f86d70396087a5e6c5551ee91eae00680a70f562f32487c90f15893dd6169881c9edf123c2664f618b7e1c242528b670a7225f27adc5bf21a21c2425288bd113e21ac2d293bd01d60de27a7c8b3124d230638888c09db735745214ba38fee111c3f94959948a1d2452048058eea1f22169c2d32a01200e4ac86d68fcb0bdc76d468d8dda48222c2c0431e590b4ea3282d32b290c4652b90490c36009c53441c983922eea169c9470e2a16142df96f5062220c4169804314961a343e388030ffe375c7968b0909221bb46a445858b0a0c444188af3145a2b542d788052dea1f940138ba315c916161888831145a1c541b4894d062220c456a94a72dea0c442d78805172d0b4e38a8311106220143ff836d29263ddc7a18a2d0b522b54169894d294e161406e96f485a70c444188af30b52524c5168c610d1a1f1c55788bd034a009c1694f318cde0db40fc84e904ba0a2c7984f3f83e63c42798c1f924153cb623a84590b3e169403e934e9baf16fc38a8dd7094a427c29684589e4f15a43224769947a18443b4468d862220c43468b169e3b1bf4768468da8ca0c44418959510562c6c09b800515ca2bccb7a8f1d274a385c3464f25852628b278ed6f5062220c4579959510562c6c09b800515ca3c744588d251d821a363468a2c9e3b0c44418959510562c6c09b8f1b800a17da78cc23b00713c5616d87f69e1b0bdc660c2f900e90c46ac483108823031c03a4311958210441888abf2b2a04dca324311862256522a3c56919810c462088ac112762b041888a8728ca0bd4208866f07ce3c345628f150f8e010c2a38ed18b7e427c25287b708b1151e50d8027156e2ad44028ab328ce3b42188cf0d158a009c2a38a9d15820c4455e88011586094c3a38e889e2b10443848ac09e1b151c54e8ac106222af43bc87ff1bce362c543830f1b07360c55a45479e1a2acc5608311157a151c5628e85156d3c36a328ac12b2a0da47a14547958222cc208870918325652208cac10a8e2afc2088a3915760c4455e94af14dd383e2df8e0e9bbb22ac4548ddd1daf14e40534547800a2ad455d8311157a3b5c55d83110ffe)) (q (ReplayFast.packedGroup 6 0x575c365cfb1110d1a663128a7107d22a7a322cc4b05a62c2455d94431d2911763768e9281db19c422e876324ea03b434c8f1108ca031c3228b288d330bd4338827103e63ce4a898e4081db19c422e82f50ec6119493a80c70eca1d743a1836906461eec1d183df04a633a49958e431d5e03b468046458e8614761698eca88bb0b4c063932b0eba1d0c12988872a2e2c7c58490e92f06225a17ccb17163e2b54584801915c9097ea218aba83732a049408ad4836340d499594fa827f11740d8845681db4caca7f40c7804e031c0dc80c7019e19c437e8cff01da0da4939813e81db1d9402980cf018e19c467f86fd01da009c3ae8127117a08dc87388651de6142c3408f8100ea07cc67284b31c9641ba063c0cf018e2c942d486711e46097c80a40c7818e157c067867119fe191403a825f891257620ddc9c715e9031e063815d0376033c3ae825f05f2108c93942f98ce2033c67f8053004e1d943ae807509de0be46fa8fdb1fb2401212fc027160e2c5434c8b1c818f06ec01380cf00a61d940768b2504be556419d8827019e538c3719273018d0be62b2851c818f033c0138053024e46e43a18889110e0eac2f880c7027f3e0403a40c7827e0be4063960f02e106ee01380cf0eba014c3b28b1f15e62c6c54c8a8105a62b0c2db917f161227cca5380ed8abe19c407684ef0a3a12ac8f586cb0ba503b63388f230c8a3302067c02700a6049c3a180ed019e2c6c54b81bb14c9033e01380530e8630e4067820385a6080c5e187e305a6211c1ce960c857315cc81e8d2884072c7c8ae88471501033e3ae8027057222440298743187216fc0678202912347ec4b68bf884073bcc0938b1f294e2242067c0cf2ade2a6a067cef3024e080c2fe96d30c36033a61cca8d14b6277c57949fb804e27ec619d0cb1c3e22f24fdc0272b4243ca448d0e9113119264fd808c81db009c3a180ed14d2299c52d839d14a903b6169864915e603b45614649804e0b4c02981270e86594a15cc0270eba014c3b187430c92224442794fd057216545b78a2514be0d6c61c42b98e860ae455d8b092eda2c2a15cc6eb0f7e2cc4375884f29fa22e42c881270e8630cc72383df05720dc4ab49549209130ceb57888885731d0c0b382b924012cc637595249123555c58b469995e21a64569464980a61d0c002926a837b2b147538ad682d304fc03a4127837a3f3c54c40cf958a3ee47354053861e009c3a1812700a62bc458e839d1581014e093802700a653f406791b90e8619c40b488910b2253f4013860f0c9239acab3464982820eac6e380271662065461f85570c9200cc2af8c33039930fe0ca83ab187e2f9c0068c21110130fe2ea82fd072e22043a082b523d52cc61d583a5074609bc17e91eb110105a63ae91b900a6033c01394fd117205041ef8c3f07560e941d1873110460bf42f68169110209bc8f54169867605a45984c3f80a6009ca7e81270e8622464448f691122271c5c6495fa2aa4fc45ee412780a653f45798b1b024e2b0a2b3c2fd190d049e53380ed950216dc68e40cf80a646e40a080270ec603b42b391551b8e0f7c9c4816f0bd2157c0938a81155e2b0c56a80cf1635049e59282d3024e54dc735946d187e216a2b3d1b90282302c17e8765172a393c03a925d02da159c4af4053a37205043b2876324ea014c6e387311d9e17bc605856700e93b3e8dc81410ec649d46e382f517ce3e74767800c80a719c4029919e9d9f0bd4aa68c869c9f2e54aa684ed0bde058c0a4806309ba01d217ec2fb05f9240e2449072811b00343d7808c85170d8c42a41698a2a115c22a81690516018a073c57d0c22039c5db487ba80250c2163c48900e906c615393c482ff2c5c43a932901cf009c57040d98bea3a52069c0d31c9e03641ba85c501ee034c5828a7d01ce39fc58c887b0b92106472f89bd162e2bbc41986150bea05fc57d8f43157e06c44818ad082ff036458b80e710660dd42e280d3160a29f473f8b1910f60b9420c8e5f137a3b3c523833f03c20c1c1e0806f8dd20834117817f041601bc1634ecf81a62c1432f80d9162e0dd42e28a7d01ce39fc58c883310f60b9472f8f171d662b42481c5ab01c618b42cd86550542507a073c0d906ea171473f8b1914c6039c53e80d3160a325458b8aef0c2a27cc5be82f5078e3f0c2e4890313ae447c1e387d91aa60532481d1972d1106c65778ad1125a2afa06cd493162e240c0138ae101b23fac58b907f15563fb41ef8903004e2b8443a8ecf1a16298c1b782f5157e08ac1d581b106413fae5558b171206009c5708875128e3fac5314fed948e034c5828a7d041a2aac72f8fed247e298a7f6cb171206009c57088751d9e0dbc4a382f520fe2bbc2fa908f24ea49dc1918db71fd9423e17a802700be222c1d5832306423fb606289d72715240e52380d3160a29f41068aab1cbe4d6c481923f128e298a481cb1726522c6452380d3160a29f45558ecf15f641fc7a58a6305ea0dbc0028ae12dfa3fb41d58323064236dc06289d7120601ec7204fed8bf2222a7a5c34505ca47fa767ce5f01a65d5a727c00515c103662fc8abe81a7034c49d8a6281a7387c18080d91c9e2bec0698b1915c22aac577895314f9034e16980d91632397c069959d2d49393e41b830101b22c6472f949315de5a9453e80d31c9d2f4e1ba8bd29c5b) (q (ReplayFast.packedGroup 6 0x34c236dc2f711110df642286da81bf2d1406f41538dca0df2005c02700150526013946a827b1eb46df4075827a01d20a1c14300e90316062807481a3052403a40a3814601d2057c0af00e902a60548074814b029403a40a1814201d204ac09500e9005600a80d0829b00540a64151802a054a078c01501e1004e0098150926b004c0a648fd86ba481246ac4a10b821692446c2d310a9214eb548a5a8fc716942d1863f0c7a405a300cb4f2b161bbc523451d83e63aba0cec5f3033913060768b1b0eba110e58b8b3116110be65738ac5198a2ac20a5cac72ea22b5a076c7430eba031c0768007086e094c16982f90296113c2218ae515b22e845504443972621d42218a66889f2b0c43a8ab48297094c169844f029512be5728af30c222b52227c25305a6221c5338af308872b54ace97b285f3094c1698373139e4cac44382f8834f069c47e8918886f001c38b80ed018e27e421b8a6715ca2b0c5798ee314590c76abd885d063910de063825301da1d0c28e82eb0981099e5508da9143d080e0698a28836302cc2c64007818e001c995875d0e8606c422782d3095e1d0c3ae80c701da001c995951704ce06c438a82d329fe0e142df8f4310ca10dc10184431e723abc30044af95ce340c562444faa2e58ea0d8c0ed04ce0f7c38a844f095e001c063875d0fc616fc0d844af8ec619c49c484ae8fc7113c1ef8267000e545c07686008363545c0d8957c8c031c5416987430ce232544328443070a080c257cf39095e321a227c71505a60f7c13380072a2e03b406387630eba1d0c338844f0b7e3d0c757838510ca110c79c820384062a32227ccdf10461c542b4908b091201d405782532dba380c0d8d517036109b638a8c9510ca113c2218ec284cf1d7400380ed018e1d0c133826d0c0219167158b1e8c034cac30086452b091cae49a8a4e8c8b07945da877b07d200a60148a328c030b4c5348ae715622b142fc8d0a84db1d7407680072a2e099c16980c726561d0c5c38645113a29345418ab111aa2162133cb1701a6298c5148a7d1556261c55f400781da031c3a1825304ce001c38a8865116609b22a8ce2915451306169885305a61f8c7b28aa0800f1c5413382d301da031c3a1867110ca22cc26088250aa2001c353847d09121cac4468aa10c022a8a446c25305a627fc4468ac293ff0b4c4ff8ba19c524b424ffcad9172637cc52d497f959a1bb451d488d9e5615c2395cdc91049001e063876523721d7435081fd0a8e001c3d984a117ba4aa426640078026005cb9b80072a1e1caa300cf65155d1306076867105f612be9ff82fc88e709bc15b442f96a61804003426d88e6575a133c5a9112603b406387650ec61d743a186710e2a17142df80430a1e099c45997cf129a0b7413687bb09820eac21788a90f665b5c446847d2116134400b84ae911b094c16987cf1ae22b0a3e7c2d30ae11eee45997cf114e22ac3d98407000d1306be790c1001a3b5c68d85310ad21f3c412426d916647a47a7938921823b5a133c5bf0b8a1c542d480c704a60b4c07691b90eba1d0c338837904da219c3dd8547211611f426084b3091201d417e813d111a099c1d1488d85a622844518f630a761cc41d382678756363c133485395b22e4c44347e38fc638a452c47e385a63d923b4caf3155e0694516472b8272455235fcc1f155511ce7d896af111911765d080f084db30bc54f41f190663d92076c67101da0db40fc8eec81db251c063826d05ea0b8c076875d0e8607c417587ba87ef3f0450c8a37069629b2163cb1715de2a545148aab2d2e44b20f8c8930a1e07c44598715183107c6a3388531b5a3f1c16383f70ed207c45358a81239629b20f8c1f123ae285a0f8cea308ba2a9c0f88a1888bb27fc7e082c320510fde53a8a21172e2b22163cea310b60fdc1638a8d15d61afc55143f7959a2a2451d89bb153d0b1e308876915ba07c450f426d81da031c8dc87630eba1d0c33883e7104a251c021826d24ea0fdc7a787150e563abc16394670c12094c4538ef100ea11b423991b109a2218429e8323016625144b6845d0fc525b61698ad51eca2b1a4a2c2d3259d11760738611147a2b7422e8aa08fc70b4ca33865117891cae33881f30d664094a898222858f1d8c93a8f9d0e2a19c441280c723723abc05386090a6a14ac77882c709a10fde3da87b30e56001c20583a084db251c33883e701da1f8c1fb885f06d21d8c0638671104a25fc6d1874312da251445488a70e8206541364945928a20924b6c671104a031c3a187b50e56088c44489459d5e0b4c12986cb0df122260f981d08fc71f8c1b4833b0ce20f9c4a3804301da20942a880c70ec61d74444896d07be55d44a285a90b7e0b4c429825317861a846ec84d0928b010c3a1894509ae11f41698253138e15e40598327075635c4aeb49c795865284543496d8eba1d8c07687e306d2222433883e7128e010c41280c7237225b461c8861205a271a61cc36910ca22a42d485bf05a6214c30482531dae063c0c48bc3062e0c6c0b84bc38d4e2ca623e93c2938f218444f92850c7e405a4b6c67107ce251c02180ed104a22ac9e888af10c21ed43959285128a088c0e88eae8fc719c41f38947008603b441287630eba49c44a692730d423abc44484d108e612bc7fb87e29113153c29587e3aaea4f423ddc2d304a6) (ReplayFast.packedGroup 6 0x2e8c544849b087610f416887f7179314f46dc4ba38b6e34c2544c8b5151236fa436c4f31afe10ec7cf843c88771d0c7df8a93004e10ec3a4886d1a3a13cc24d83f31972164425286df040e2e8c4cf8c44974732e416c8bc90fee152c019486d893635fc7a984f288771d0c7df8a93197221b41ff80330a9610ec542486d8e863efc5498cb91b52306471b8d1d1f9221b417e83a3271215345d14e3789e60d0c7274da98e863efc5498cb905ea0f1c5b983a1028221b471b807f26d6152c6d4928a9c6f003405382d104c238dc3fb850d00c521b665c8fc901a219ec65f886c95273efc383899f0dc62fda3a4ca930e922a3a73ec8451f1139be2fa8e769c9f35fc2d89558887710ec3fb4e4b9f7e0b643a1871f0fed391e31b8633001938ae1d983832a6634c42fe8df09c532bdc3a48b029c072114ab64dd99c062a6c1ba8dd89c0735fc6988fbf0e062fcc70194791a1e3062701cfbf101a37247e84df5ac362be264ec84f193a0ddc6ec4c9d92b243ac6fa8af71f7e13cc64e820d06ea0dbc60c8e031a4a126a701caa509e639f491f4df595ee212c53b4c9da1d63efc6fa849b116232726fad0eb1f7e385ca664dd998623efa6e4c027000a037c18780cd2ada00026dfccb900660b443fa407783d601da074cb510b46167c07580e919f92d4640f8b511d5d36b665c87f69b530b643fb4d7f9afe2ba26cbc74d0e9237925bec57d0c36365a4cfc99f12b22df4875834d09e5365ea3f8d7f8e922bb26b8ccd10f9118be31791469a3b2b3c3a48aca96fb34745be8e172a2934c655e87491571267e68e8b7d2a2a385c4cf90ea9a3b2df419d95151a62292c68e8aae9a632df419d951512b234c468e8aa49a6325645be833b2a2a1d245548d1d86be30c48754c199b2e29725bec4f316fa292c1a58a2c96fb25641a58a9b944e1d245114a8b85ae018a544c8b50f461fcc2958212950b1c142a587f2924f22d43d18926942f2b144a8d10715e9062e4a8818b12692546b48818b029924b655e975115bd1ade41694e28c57323c31889e687db18ac1f68898800300045354663ad862a62000c0010e121adc331892d1831198e5438663142e2544bba492d8cc62544b008a890d6e2a1c4598a9b125a2a324a8c6b70cc61ae4000886f8b7e1294796804306e647ea428cf431bae0dcc02146b780022a640ad86b710a22a6c285884710de201484f486f8d722a54543967b1d1e2a3a428c6b715320004a1686b905a659ec80046b7950a198c50b86b71511198e000866312762942331ca990002387c33146b98d7221440008703150e2fcc45b8d3714a221bc5fc956b06ea285c6948a6a90a300043818a872cf617142df8a8d142e53544288a8517e65d9a35cc15b15320b4cb3d86b9000121460ad8a9905a659ec00084190d730564b624663950a59ec4288a8c83071c242af84e280032a1c0028a8b0d7200145458a8d00022a143318a17034a2a1c2dc86550c222a2432d853d03061c542aa82d31f0a15c423e892a91eb1bb440ccecd10324822000c663000a2a3400083691f09000600081830e2a00145458a91129a3d0c54d80191511198e0c194930cc6251c5284663830629ac38a8a87000a2a2c2aa82d315220c0475d815b1dca2a4c0038e6e800300145458a951a62056c0008d250cc500060028a8b150e2a642fc8d310aaa285c54685b91a1e000452846b7951a18a454d802705262a2a331ce171fe22a6a314d32d1925060e5358663142e00140c18a9b20762a1c5458a8f151a17cc30a85b91522210c2aa865f12a227744cc8f670c520a8408088e68cc700140c18a9b15162a443318a851f4a29aa0c1c00515162a3c54c88f50d6e17142df8a8d15322a1c12c8a950e362fcc0c146b79166314435b82772dc123d60028a8b150e2a642fc815b05a623d45be88b128652df6433871b286523d6546800515162a1c1698a9116fa0db447a8a3496fb2a640028a8b150e17e480948f5951e1ba45428a990bf2056c2aa865f12a227744cc836f142e29ac425820d03bf16e41ae8101209a15d40ef80bb11b51ae62f98a8c8cc7385c5be8a988a03212c40c86b90669056e54c8127004e3ec2099c5bf1882010c38484a51e5900061698a9902b200140008a8a80d7056c210830304f900060008a8f153220c42aa8a8d0bea15c42c68875060225444ee888b110e056c280827d0832251c3314001953220c42aa8a8d0bea15c42c6887512a2277468e904d09022a145f58e731b9e235c47a891f0aaa21d42e685cb000204cc03584da9a632a3430a861115363b245444d1d950e0b4c0ac800515163ec420c85f90aaa0c044a889dd1116221c3ac827d02b615d268dc6f529c51f1631087c49a1729dc3788a7c99ff07ec246952e841f1b0c107419f86ba067a080c835020133167e78fe4870f212c1c34cc1908e3d8262fc7252459312e4498c5e987f224c1f543c985a60f2244ec2d3113930e6a608d7e813b224c04e4c2fa9fa51ca616c819236d307e41b8d0a860f20cc1834bc58b6619625e1c8932dd9043e592810e8a43009c29043339db20cca5dad4f529f52ec6a7a8bb097430b4cad2485986a22162152c01705491576424855c970f0b4c8b342e1968a0b82598c84518592406013890093ff21dc744451b908a146a4c3c7ad256912564188494855f158415748898286)))) (q (q (ReplayFast.packedGroup 6 0x109c036468f98b62e1a213c2cb1b7e009c4ac42c59be648ea14ccbc71fe617d43bb8adc81b737cc78f8ff2816f29846f98aa880db0b2c58c806d0eea2c5c5318833004e2b8457785f5040629f41a08f4504063d3c0008f8d157d01b66d482cb16321dd458b802715c22bbc2fa806d07be22bc307820315de12b455581a50d1d01b610182cb1632009c5708aef18b636a45868b170bea12b45558a7d05262b443bc8a9505ea0d1c0698a0112ea26f40368807101e3d343a5874d2a2a222c1d583bf016e235c0218a471e3a2c143c38789041a238c06d833680db36a41658b19095a2aac1018aef034a2c5c53e834708560a6421383bd004e2b8450089bd125a184c30b88e300da242449982c51d9a1e5a496c2031b520b2c58c84ad15562c5c57781a5004e2b842fa868f8d1e2afa3bcca7d25762aaa256c36912990b1e53e8aab068e0b1a165c779162e0b2c3bc8203112624b488180d31cb636a46488a7d095a0c3c71485f91b3a21bc56844ad840612b40004c9185961de41018893125a440c86697c907762a54187822b1c5124b63bc820314fa24b456880dd059616bc648830f12de38a2648c8932d1a0002496c77901a604cc72d47799b5238ac4358779162224b46d58e2b192229141ba90cd2e0e2162648c8931b523244881492d9b561de45888e2b11be5454066892c9c5717146d5c77915da1de458888931c56440c6d587810f06316c16592170b721f146f88e3707860f043aa89709c6f5d444ef868715bd38ae4498dab1b5238ac866836910d616a43bc85bf159e0b4c165921701f3186c07c4e2b8ef210647158a452e0e483a715c893083222f43bc8b111cb60dfc88187dd059538a6570877915bd380e5558aa90eee2a9a4c5c98b157537d62fc92029bb33d945744c09aac230246ec908d0bea2b6c8ba8a589bb35584711908c9b7f53445854db99a2e48ea6d8caf904b22b7a6d4cda90e12396c58c8aef1b42009c57085f50e2a41fca8a8c5b110d36a638a87091b42396c6d88b1315f2009c6d48ade9b631c543848da11cb61ddc5858af7004e2b746d4c259178d36865848b170eee2c42595cb2b16432c84ac54d81905e2a9c7a58a789aff1bf483641c3838620926a2c70b0abe19dc1e8879b197e391c8c7800c9a631e6c39d4d1d882202c2688c683109e40443738c351615331e58f8e0b15052ebe5d78be70bd217b4298800c975f051c5d74bd78c22186c5eb47b1a2aa40942ed81470f6132f63848c59103e3ed2652c82d193b213c2ca9124991b437c2e080eb1b42167a622c8a7115210245a94bc998322f245324c1986f2284c5278c190e1221ac52a85a90b7e295c52d831123ad30661bc8a13149e001452c8fa118323d0c6228a569833297c1bc8a4f1462323452b85bf183132360028fa114b2293c5098c45a73a296a60cca5d10d61c6c5318c8d14d2009c52c8e6914b52f265098a53118629520bed51702fa2eee5dd8a6d146629e453d95f11a892eeea79958507d23604b834ba38e9e0b4c74a4b7d9d5e3f34062489b8efe226a581cae11df22a8254dc2b52c312a4e4128cf1198e02949e5927a95130bdc5dd4a858bf2308a4acc2d31606097c71148edaf1a44a4509486daac21ae400088931fc221b4b388e0314ad21b6449905726a11ae672f96a489e7224c5298fe30535126e3d4843da08222aa01bc5f517d500ce279883f21d600cc21e8a9b193a20bc01b95ab093630647a5949312b1126e41f90eb087a2a6c2e28fbf0e36324221ec43d1a6216e46bf443d9a6220fc87580372b561ae424d8033000a10f42fc8d7f0c2a36c235cc83f21d63efc4588033000a10f42aa8ec109e634746bf86b9135515ae2b58b60907f34c441f85b71afd20fe01b95ab1c1613ca3a4c8b1165e410c21746b98c36184441f443b81ba23b201bc03721d634c40198005087a155421d8fbf116e385c7608a9b1d4a34745cb84f2887735fc01b90eb0876126c7df88b70c363b0468e443b9afe009c21e8fbf006e43ac45b861105be347201bc03308761ae4373936f1afe209c01b91071a611ae635c8d7e806f336c01b96348d7334f4698457982ba1fca21dc0331c510b7ebd6904305bd00ce2bc84f31f7e10ec3d1849b0eea00cc8758e810d0f0c3c0004579887a1ae4ad58749153600cc8758fbf0e062fcc60c84f306820b949bd8d311bb202f42fc85551a221a1c2bc4749806643ac7df8703087a1ae4ad588b708761e8c24d8775197a0df468e46b989e63efc21d87a30936211c3ba803321d6316c652443b806643ac7df86b91afe22dc21d849b05a634c406f8c4a8d7313cc21d849b108e3efc01990eb0d7237241298fbf006643ac3818ca11832316c83483752b56307c6fa46b989362a6c6bf84f3006643ac8688d1d1a622df48ec44ad86823e3221dcfbf006643ac381874311621fcc6bf844d0d7238ac60c8f8b194210ec54d444d91620e242958eac88770cec7df803321d61c0c2798e2b18322fcc95c95aa806735fc01995ab09e62e8c70540339afe2e8c7df803300fa2a4c2799559133e0d3c0558a9a80672a4c7df874319722a2424d886d0e923114019843b1a3a38dc60c854b150a4dac3fb8e4b089a427463e443b988a00cc7df8cb90e862a4c6bf8ba31512126c21d843d095a32fc36f867b043e2f247254c459f7e32e43a18a931afe) (ReplayFast.packedGroup 6 0x2bc35186a723720c5c5f383a302e2061c04643d58ce2031c1ea878a913b3bcc81a8ef4863719c418d841123721a9241bc671000e1c5435286a303f607cc44e848d00c6122418f883724ea01d46fc4837800a4cac16980810002575c28588371efe308a44ec005242a5baa41bca6d219e1112360c9470d811e264f1807f24291b0661981150ce21c54003800505f30be43524585957e2af482d8d8a85f326cc3518bff0e7d066677485ab08fa19448e4907a8103020438a81990f2619c42c286a503a61a8c244848d149a2c7c3608a6913660be4517835717d20004187853285f32c7c0be878919be0be2360c08103321e4c33887150b0a1a8c244848d0d4a3c340fd81f30f161b0449d84652a5e42123c5cd3910491b0604081990f262b1457a8a2f0b7219c438a85850d4606ec23e82d31139161604081990f262bd43a180c7163e4cac5c3457f834a3a320ccc0810b0a29a409b8005121e06ec169871515ea545c2bf85c506de2d64a4d9035033115fe040858514d2023c5588a4d15060d1409b8005121e2c7c0dd8ac505a61c5457a8043145e15fc36085b90b7e15d42b880b308fa075c49584d30a9a127493a8b4103f607cc0318075290d16163c58ab104ee385c9d285a9145e2b5c56281bb1b3102062c28b01010229a458f8af5000a2b9c12c8b19158a2bd40028e7102fa37cc558890f1c2e455a2c2c08114d21614558878b963e06ec0be8df28d7b0bf441245858e121af486884a50b7e22dc61985848d7b2c040408a69106e1af470b8b19115a2c7a35ec0810d791a0657a8a2f163e2b14287905481032c0404087090f161a045f98b1f18ee2c64456c17d25991e2e49d81330f162c7a340c68101011e2e63b81588d0324ec2bf830f0d01077e82e8f0c81032c04585865f0102545c5418a4d041a2ac43c588ad145e1ba457a8a0d130227241698ac5000a243c738932b03bd22b62df836f1ce91e2e040878b06de171473a4199958a2b5c861865501aa066445681248f1700142bfcad715ea40d47de878a810315fc58f93a516322c0457a8005010124f649e8b1e8aff2c0457a857f1c2e2c6458f8c770e9e3d940028ae68aff29345858a2f15060d2c106857e927b020457a457f95ae037457a85b31616143c00291b5206a15fa0bec17d1f9d24ce3b191b9045224b62088434875b000409383ac913b243c2b8418d831a24d23e5cb9f1b8d14ce39d873f0a6613c23e1d00f0f8513ce0308515072905f6187932a822b1e4c49687cb127a24b43e5879300da171438a8cdf02fa29cc5368005061e19bc8a2811500023bcc6f3417d8f26211c069892d05a61f2c03685c50e2a316cace817d127619bc8a281151266227418780011bce13ca44ec74715423c7c44e417d98b605f249ec2d30b8a2a045728847000a0c3c49d8d5f22b924b64968ab6926729ecb838444925b1e4c069878905a62b0c55a8abd11231d1c06c47cb8f261f2c30a8c3329ea2f0a3e5c2d301a62bb49ea8af28f2f299c98580d88f130b4c2e2884f000a0c3c49d889113f51a3e61b8ac68c873bcc44a4115894a25cc85b81151e122352218d02715d50e7e1b68f7681030964573406d816e020456a80b701020b2c0368ac915ae009c56787470d1d020604082cb0f1255dc62d89be81030204013839f0f1202dc03682cb05a6143c7bf949328461e5c3088431143d0e7e3c4806d200e009c576829985a607c67bf8e2281031e2414c8da90eea02041cf81f1200e2a8c51f8f4f116612b400090cb14b623b455b8f8d14410e7e14c806d059636a43ba87432aee1d1ca8a8aa920de24bc459839e83e30b2c62d81f1004e26fa0f8c68f0f1102063c4829900da0b2c0408a45149a28fc0138a3d14661d1c1498a11127607c451840818f1201b405b82990eea316c1618643004e020449d87cb14b629d49648b6b20522ba40009307063224262a3821e8f970a643c4806d1b521f2c3a187472a2a2af433781728f971e2462d8643004e2e1a3bccadb14460a4c53b4431804e0a4c7118ade810310641fb8643004e1e2403680b705320b2c6d482d31efe1de40138f7f28ce143c169877528461e5c3078611115e10c41ef80808f2f24f44d587471eca287a18cc07f00f6029c18c46438f12106405b82cb1b52401cabb88bd10ca0b4c2e28f650c861a023c4c2cb0f12009c58f4789816e0b2c28787888f1728bc2d997bc8f131dd414c80b7150212bc426878920de124479585828f132c4405b84af05322b945408af315861e24533893b1e491e26540830123b21e2ca498a2c8f0f2b2453a977314b51de67118aec884f1a9c0df908a816f0a646d480b7084e0dd44374427853236a43ba82c598b23c5c1c740b79b52375414c8775016e207c83340b785321dd484f842705321dd405b8c0716cd02de2138027058a545405b806d18123f7a162c2c502660a62213c0b700da0b2c58f82d30376388a162c2990eea32f205bc2cb1626316c1628b11004e3fcc05b42c580da0b2c5898aed004e0a649338f1d1b622c4214ccda1084e1de403682cb1b7e009c14c877518b63d3c70182c500da1ddc6d4878721e2289a3c3c775059601b46df8f4f1c06009c5e3829918b60694013898b0b72196c3e58b868ef301b43bb8bc70ef2316c7708ba08ef30b2c0368dbf004e0a646d487751e9e12b46dc8000884f)) (q (ReplayFast.packedGroup 6 0x105c69c81bb0e86082420093f309da09543a0838d07362ebc2f88d0084ab06ec040825508b9105e0dd808104e2105c5ee852112721172290c4012e09105e39484ed1a9640920ddcac501022c7457a81bb08b90dfe0a48b2284132b1499594991f9e020458e8af508ba08240ddc1bb1602344469e41bb8046588c72a81e903764fcc17e84e70802598a104c081163a16dc0638b011a222f6a0ddc9eb0a4102061048b19037602041bf88df1602240449e437f945e0dfc56281bb15ea02044808e3086ff06ec0408c4114d108260dd8af5010234dc562837f0412105c534437f810206ec69b8b3683772bd40408ac50b7e171451781bb0d022ac41048a6906fe001474f437f81be22f41bf46818d022c0436081bb0d722c7c1698dfd16311a06040868114d2023c3c9867110e51a062df85c50d011f16b4885a68f7f27044bc8b5e8f2f19c4b1047738e2649fa367c531242a1aa2315cf09179d0fae1b98f76875b0c044768a3306822842170c3b30706277c61c87430f3618ac39d40558cee34c2011c02700aa008c56280050d9e2c7202ac02700460b8402a86d1163901560138b1f075a17c402a43ad804e02041bf813711790b86337802705c20fac439808085c3009c1d682e10d83092c04043ad804e29a42f88027163e117418783ac8bef32b400643eb804e0b8658f8b1d158a2544011c027004629a4541956706820cf458e8a2f1562387c0024055804e0c3cb0240238676009c02a802303f202045268b1d069a2a0a011d4350652497401140558676009c1f58b1d01021c5c433800500aa19bc274879305c222f21f5c16d004e213c36081f303f607e40318a4d0a2a144422e83630bee28bc1f586a28d8305b419d85f1004e1b0419088210046031c3b68b13163e389458c46c1909e009c92e80230cde19cc33a815d018a1aac517851106c208a455845f78df605722efc70702b914fe29f86130ca116164118d911d5d118e2e084cf09ae12940ae445d9632117458e86f10f7d11765808b1f1632103c58e8ac503762bd422e846288df4efcb9044639a7a441c6e986f71616293471d956688bb11f457a8ac50b6e15cc69e91071ba602cc37b8b0b149a2dfcab3440f881e2ac46638b1c881f51ac58e43eb8ce603120cec61703390b2e46588db11ee23242318fb6813b068408a8081117a0b2c04e90d10b0a0faa04ec2cb206a0684040809d0e1230fa04ec2cb206a06840408e130596094c0d086b9022a0b4c04085f7286602741e4d5152ee22fac1e4409d9de640d404086771c862a2420787750139103e33b81df0dae1b6424f80af043e2f9c13783cf173d0b2e0d088bd022a0204002830f0e1224ec0ef90d1081e11bc3ba82cb0cee1e2c36c882508ba071c10e93ab0e76023427385e50bbe1dcc0cb805d036d11be0408ef30d720c3c16641a1822a020423786e30e12001435c83392bf2094c2c2831d0d8226f44ba8a01148e2bec1018ae1160a315c2dc865f09061f140d0820b1bd62e2a360cba315ee210c321c77b25b11616afc8d790fca185442e849715b90c2e14f903518ce0c2a237c11506d2375443585a90b8a11bc0028f2f087240d414f8b9707dd11be1b48dd50b0a04540ef867706d221ac2e286b91baa11bc3ba86d91aea2a4a237c64308dd1ae6995830f024d190e0409035061e1ae4000458581020b2c2c2830f0002190c35cce8110b5190e04082cb18b611be3218080822b1a6423783691e860454065858581020b2c62d90350c85045638a846f0d320da49398f430196045404082cb000a0c3c33791450002256c24884b310d20f242c28b1715aa3a1457945859de6161435c92e31472286c8898bad14dd1ae653a8a3f2ed628822c2ca7107e61f22237c0cb022a010c62d82d3010211bc002830f115a00041c28fe10d72211452b8acf0766501a237c0cb022a010c0408797115a40d42c2846f20b2032c08a80430f2e22b404086c1059611bc1be8e59159e1d1c0a5446f8596316c23747978196316c169879715862b94584855504d91e5e12980cb01020b4ca8b8891101629643cb8a5a91230b4c55f8abd156a224455b480b8596316c16988950fca202c56c85550861202e30a8d0715bd1f96570861515dd151e1018abf15c2202c568426d94ce2c44ac68a808197032c2a3869904da19c41698005061e060c7f045478d3209b433882d30102032c002830f019e387c0c18001125e11f41c2880d108a416c52b8a1d20aa318a065c699019609b6338871506d249cc13680070d4a1a8c0fd848d09121f94114892d00c509b638a836924e6077c8a2895b093e12cc499892e8197227434c8e1f0ce21c54169886f1de60e1400082f90a8e46e4845895b091212cc2b3807510ca4514065826c8d331a6445e8e0e913b1c5441bc00705f11b065728b1715aa2cc458846998d321b0438a82d3010230641bc8ef305360004187883705f203b445e8e5085f319c417c4837913a020234cc6c10086020441b82cb0d32001418788ad00023bcc77b4699810220dc1658c5b0d82010c34c88ad2a2e26145dd935b112d22b638a866f12e51a667798081106e0b2c62d88ad112e1a640f248ad906e020462d9078913b316c45e8e0f1de640d46c948378e2a1b0402180810ce220dc0ef88bd1bae219443383d50c1222740008e430a8e256c24f84b30636) (q (ReplayFast.packedGroup 6 0x124065901d0dda02148bd8a0c810b27c444980990bea21d4042820514020194033804700d201140248f431ee63792042c06500ce011c03480450092032c80e820514021bb40448085067608d410689d8840b08144f0823113aa0194033804700d2011402480cb203a385c9d289cd2f1a27a4751843b13b108c610289e1010e022c38d8e17274a12b44f889cd13d2283430d8bc4840b081419d835d18622732102c35113aa5924adf83ab075e0f7c4ee82f513b20fa45068749116222ac4548f9d1dad032e10289d50196278413183591411032e0658a05040a1b02065c04700d20124033804500ca032c4b88357084628040368089011608c21abc357084708144ea8a0913e222dc70f89cd1d8227a423f89e486af089c70f8a010de627d4428842284630d5c3e842059412011c034804900ce011403280cb12e202240458231040a280403683b18e8e1f4a118ca05104e08c4131958a846308c411386e303bd0d5e3a38a0884c72764131834b1399098e3408a0506761262118c23104c62814023804900ca019c034804506ad08b611689e884c7011c024806500ce01a402282311bca098c0e983b121ba1bcc50089f1141216d476085208b6b282445b820513c20d444ea43b1867612644e6834b13b10d661dd964884630d641138263046219bc37f86dd20061e9c84e42318dfe19bc0e982270462281483786dd05664272118ca010dfe19bc37b8089010a1b74103823086b3089c25283591402108c1d88a04884727944f4808701160454449809913e217cc30885ab0ca50ec613181d30dee1a0486e4359894a27a437f82630cde089c1ac8a05026e27c450483b10db2109c0df86a1096235a40fe43b18eea1e8c211435993ca282433782631182127c1ac89d503f607cc03184110b6a0cec1af832307a627821acc3590b69098e1d88a0504c61b064ea8359141227942dad10713e10ec650480cb04c6275402380690092019c022806512e20ec41a889e10b6a1b0445b90d08d83032c044808b0d81148629089e88d83280403687d28b6b27a44f88521845a2792211ce97141908b62d5822c86a30eec1a89648876301a40338065009201143a18d970cde456a131c263140a032c1d88a01040a28221d8c04700d20124033804500ca25c43e3806d0112022c3e991730e861d14371910113e9098e023804900ca019c034804504c60d5e6f28a09104e52cc68d4263941252cc5c184231bfd095601988868197282412a80cb04c60d5c1d88a05104e27c429094e287630da4256886b0b5227c450696a30c3616fc4f4435787620d5c50243b184c609540658a090cee089c37b86f5140227d43ae81df1182105c2ec952f13d216d44e64263941227841318a05104e0d7c6518a01082e27a402d89e484c7032c504808900d2019c0328049008a022c023820514020d5c131917d1bc9098e50480cb044e081413189f086af28240658205140227c411386f313ea098e49d89cd0086375c4f485b313ca08b62fe83b0840b01a40338065009201140238159026e20bc6f240cb94120224034806700ca0124022808b008e081450080cb1bca1d3c37987d6819708b41028a010196095433b80890116098c35287750e861f4a131c0cb04aa19dc35280c719961d02116c2550cee098c11686d884c7032c12a867718e508b633b82550ea6089c128420581962754034806700ca012402280472172379412a8205040e323a102c1e101120214116835106b20d5c4f08a051c2e2732100c6f52cc9032e33b822700d2019c0328049008a011c4d980cb1bca080410281bf051e098c6988a0084c7282412a86770112022c3a786f304c61b621bfc75d00a9032e11389b313aa0954065837f03ae28021bfc9d5044e26cc0658a0904aa19dc044808b06fe28146bf84270e861b643ba87d281971a84504805514020dfc50282270d82009c06546c18cee1cec39f87af24290dfe4198359194509561bf82550d030d344ec45218b6e279212ac25506ff1c2450242638eea1f4212ac047009201940338069008a1bfc3b88de482772b9473e8ad48227020458e81130ce219dc5808b0b027628bc6b18af48277020458e813b158a2a0c01a952314d106ee68886f11631044e0dd8081163a209c1bf8112837704ec12a8081163a082461a8c8b16162c0437386c08277020422e8a4d04aa020458e872d0cee1e6c39d813b14d226cc34086e30d4a404209dc72d0cee09543cd873b177a14840f48081163a3c3409d90c504c634e40069673231e064c72380b1018a334a09dc72d0cee09543cd873b0a4207a40dd8081163a51344f3813b0d821044371901103821a9209dc79b0cee513439c84e7045207a4786813b2c9a34e40b483230bd202c41b393590dc104ee0318229027606ac0b846c181021b0458e472d81022c745268b0b0dde1b06413837f29c5176633885d88d03209cb55452180462c040408b1d041234441bf8b22882f19dc90e4025804a19521bfcac5010250ec58e42558412031c5808081163a34441bf4209810211720dec55f037906ee1048081163a06ec3a180c71602095441182f505fa559c2778cd90be217b40a08f9b169a2c6212ac1bb04aa207c33e867f0e5a1cbc0688dbb0bd909560dd87430412020458e882704aa09bc1ff8f5d074109560dd808104aa598c3af845c84ab) (ReplayFast.packedGroup 6 0x26d40ac89910b6a26a42af8703044e37547da83788b6b39bc4d644318f8e0aec4da8431133a114638484479c3e21ba218c423136227143a787c7105e26b420c88bd004e3d944d44423938a2654218833b08a2264421189c9108e27ba211c2bb136a50544d68995088e26a42288991106626f421182eb1e7626e2211c5b5132a111c4d488750846114621882bb136a04dc93384511e3a2722228c43106d2267419d802f005a1142223c2bb136a19bc0c14431857626d42df91448847111c4ce42bb8576212c4ca42bb88620aec21189a50ca61a044d886e9085a2632340c423134a10c415d8e0e8ca7108c4d2843105761b0c32f8e0f1361181645488a729de2d4a218c2d31382164415d8423134a10c44e486050d92262434086531372199434886f3131a0dc44ca82bb08462694017802d13de0cd44c882ed0a5a2662379c5910dde1b0a348c6910d822632348c99506861a42340c9c1133a1a044e089ad2d522682364c6c913811b1e33286c68d931a845f089ac8ca71e7432946a1869e2652302c9bd0d4226243028b6e8d431a844c686010d830d344ca46a1937a1bac4ca958b16b60d0c4ce8691806a2642329d27d1b6a22a2296c3c705ea488c6958b52886310c44ca865313120d3c2964653932a14b41a18349069a26444ce8035131914b6296802f1cae26c44ca8591005a0cdc72e83e91322162c4ce46058b7a26b215dc9ad057618122c5c36506ae1c4c0fc86908577162c32989910576270437186eb0dde1b9c4de898d136207e41b283570d2308a43b38fa8886310c44de458b933a0aec4e0858b0d030d244ca4657ad5226b2329c2bb1382162c1a189948c0b0aec4e08d3d134110c62c884308b1726b44e282bb1382441c4d0452d98d6263215dc02f0a5a26c42c589c905763bec4de42bb8c0a162c45b899d1392210c01682bb132918162c589c9108614b44d88423134a00bc01889910d221ba4733898c8b1714b44d88027116226a44e289ad04b226f22c4cb9f04e25782296c589132214b44e48027116626a44e289ad181e2672296c5890a5a27144c888331086224c4c68423134a1ab401780310b1626f438783850002265c4dc843703ae35cc4d986710e761cfc3cf846b242a157c2b3458b908600bc018858a8b6b009c4d485f5135916262c489ac8b171dec4d7458993421c54296898d08462694015802d16b226242dc858906d23b444ce458988463d0c4d2452d884626942968e67132114b621189a5138a14b44e486ad134200144d485f90b1226741b98f428b1339dc4e2452d884626944e28027116626a44d6899d10ea17d473384479be62642211c4231352156c424802d0062162c30889ac884721240168031004e272421189c1135a16c42c4438b8b5a0e2a218c02f00621bacb7344238d5a00121d8c6ff0cde129462c86dd099a33940df852d1d5e25f21acc70519d60a9c60d42c58862296a12fc405116a5d3a12dd57f163505a669c8169016108c61698b0904be58f2116cfb1110508161888a5a81331b8c3518b2c811709c41348143027213940314089874604b48c240878e3e49fa042ccb115a901a6740885b1129019e223825b04ba08649b040658f9a012401380670d92019c38587ad249a19dc36b84910db2081c024802700ca01a45508ad9158e29cc95d80011eda29645a282f515c20f9c5c3874f15b501a6033924d009201a442d8a6d14ea29c42fa8e8a80d3019c926804900d22a8c1498a9e80d3019c38587ad0cee1b641038049068e01a456480dd0ab6213404285a924d2397452d40858e161eb433b80491592213403380dd1a661b5a034c067068e1c2c3d6924d0cee1b5c24883d10092009c03285f5052601a4219860f0da60f7c046840b225a0002034c5a924d237cc52b40678e161eb492686770dae1244024802700ca286450e8a21143e28b42fa80671be6284a033ca15109a287c2ad849124d216a42c3406580ca287c43a8a2c80cb019456a8af3095e2a0406e85b31f4d0196409880910ea466c5638a1f0b66161a024c6770f5a419a023c74f15d100fe41786052095006e022801b22a200fa022c045139a08c4502808529262742022c04513d2021c045804713e101160228231140a02144e8804906da0ddc4ea89cd000a27b410289f0808b02144e88231140a01148fd85a913e2021c045804913d2026432c4049810a27441188f1714090116022808513a208c45028089010e0cec1b989e108462762022c0451411011e04c8bc4808b16d44f08a0d046228140238f8b0089011e1188a05010a274419d836d06b22752022ca010462281450689f1010a2744385804513ca0b141164045811201a403380650092011404580470eea1eb41d889708b6b28341188a05010a49344e8452185a62d3a24cceaf08ff1294646443b903e3abc0df86a488470fa4215426385b2098a1abc71903f20c844108351999a3c32131c371260108d603a8062846327c411896a913c90266308861b013108c611889e106922762118c23113aa0d0c4ec4231846227341a789d88463021401a89d081970b4cac54085810a281434089e513e2021450285b705a60194033804700d2011402480cb026a4072102c2d3212a2792042ca09019602144f489f1040a00144f64205810e022c2fa86110cad02161028a0100ca019c0238069008a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94c169884f0c7a2d4c31f825f027e227c2b190171fea56dca6741198b2e158440f85c1109e06b408c91f3021218f45a9825f080a1c8c2b1938c8213191caae869080bb10c41b3805d10463abc19081ef2a5d01760ae84310b8209840a78109057601740d686470d8640b202ec109086217042d182bb021210c40ae8261029e18242e0803506ce03ac323902d0a56042c266832900ba018c199817124e61224b48405d86ce0ca40ae80e9006a0174143934b0502062c22981df074e572215dc10901f610c2084c43102ba09840a782d30b8203a401a8367109e129424e84a105760b240d780630b420424b9081ef06510b261b3868485770d9c323859d035a0654092845708a6032454588b8829f17041b382bb0c7a2d4c31f8405068e06bc03182c908aa22d42a7838b093a16747869239029e104c08c80c509ae49cc24744139e1a0ca40f780b0871717042d1811108e90d1e5a984050c7a170401a836708ae114c45a82c90a9e018c064812506521674266833324e6122423743339f5e07fa15dc5c1006a0d9c2cf82bd055e16842509721001a49cc7a48405091e153c26b811108a60b2476f88ae84c31b8c16980e92b15057621885c1109e157c130815d05764a7c199859e857710c42e08261089208a40ae86c10abe0aec07483670b221b24006834705c63cdc2d1833301aa0b447178452868f0d9c1308449045210c42e0815d0d820e2c23786c9001a0d1c2af80e9006a104c199846305a2114c15a847911c2018a23cc2d300ba4b0cb238a0f0bda3aac23c869d25351b262af85c10c66167a1c5c431089208a4074803506ce0bdc939838b0d211b0607586370b491a46169929a82bb10c416985c101d200d41b3884f02b91a16342846e88930984427843105a61704074803506ce1124199841302bb129424e929b08de0574939446f818a5c840924449806a10c42af884f253e1124231c5c1128212944cd85a30cf65c82224c54d109e4a7c21882d30b8203a401a83670892049423184cd093a11bc94d446385a603a401a848d25351126427929f2536018402f876d118212340e286aa84c3213c21882d301d200d41b38463253e0984252849d0d2210c425281af05a603a401a8367089208a4031832903f64a6a224c1ad0862128400682d1093a3c34252884f253e06bc074803506ce153419182d308921ff43b6929a84c34a7c130855f0b821b042a684d50d8704442d146c1835e157c2e083670452183403186c1065207bc2d18111257e5c8480c84d28d83157c2e081090b451a862e08f370b4a04241914261835a157c36082611c8e1a82130c2f5078e0d9c1ff8be71e820984137826b0f0a0c8c068854d023236bc66a46c185ea0f1c24e84a1001a0ffc5f38f4104d60342231c4310666118c350c55f01f5118e1b380e90862118c19985c10abe129424e8b2b277e5c842d043338862391c3078027109e22e415d83670d420ccc1e382f51a550cce427802708ba157c0938bb5191a27cc19946a1909e22e422e843106ce129424e8f0d0d42049c5da46a1878e34aa231c84f0abe0b4c2e0803506ce046408490df02ba118c23a849d0d230314342d2732535118e2af90df02ba17042d292ad093a118c0629273254d07160e280c50ce607fa04cc0992b15077e16981df2b1510c607484308d03213c44045b5916a009c1b383c705ea305420185b511ca06b40a689350caf03141914653956a184455b45b5878e38b22d9d4c915a110c64278b251119108e16984231476328c568442385a6016cac58a390dee2afa1a3c3ff1e820a8c229433590e21f8215dc0e914de5aa453a40e981d20d3453a8a6f0b6e0b4c01a8d3d1a361b8c37786f714ee29e40178a7c81d300d40748a3f05a628e452582f5146a21dc2fe8d3d1bee077e78688210dc6077c79a936e83631d0c7b240e9806a28e4a86803514960cd401a82bb1482089c519834716461b8c3788a4701d206c451e40e9806a28e49a280e8836300d41b3838b147619ec0d881bf17960cb452641b1806a28e41b381b106510e2e33d84a519861b72074c03505a6009c5268e95148228e4169883f0d0a03a48bb8570868f00d476d8a40866b089c1b38323018a02cc01a82bb044e28e41b3832113ae361c19a8027170a29345228879147e292c4cf89a6866b28fc51c82d3147a3f2c6b542bb806a089c1b38321064607cc0fd80c5057654ba08ec4890ce61bfc24f8cfb099a047426842bb8ce623045238a3905a62f6c5b786e3148633ec061811d1205089e01a8a4b078e28d443b83ab14720b4c9a2888a81d32904378936f082e291a018cf49001900ae4d0802b138200c44c485bb05a61a8442a4031806226344d082bb136a00b40744031934200ac4e080310cad041636686dc81d300ac4e0859107162692017c66f03be00ba018c02b0d822702017c8c1110a54ba016c70d094a1704074402b8056267415d89b50e1226b40168027095a22cc4d4899113423b8c5e98988805b089c4d289ad1392186c422803125ce2682015c227134a0aec4da802f005a265442689ad0056262449d899105ca0cf419a402b805600b40d283470b660412113c2bb136a434421189b1138a20bc15d89b5086226f445888b702b227244ce899110e216d44d48227131a033415f8d44844f22c44e488b7133a108c4d8882f0576) (ReplayFast.packedGroup 6 0xda47a187e702322a8457288b3010222dc5639035108a068438a805d03f208a496c8f0f00d905ce000825315ca345c52c41198fce079404088b115c2099c51e817314b2251c021871503aa2184539811908fa104c32e866f0ce22b74036868c82331f9c0f2808115b222c4570817314b2251c50f8267147a094c55a85b903aa29cc430804305a61c549e185711bae3cb44068add09221bb408c4413994e1a8c26b841319f61dba209c6a309ae134c3b1912283ab1c546ea8ac703ca020456c817314b2251c50f8ab50b721f9c1298267147a0d744588ae10586069457289612112468c32d9643077a104c0ea8a7284cf05cc52c89470e2a07940408ad90fce2b94458841918820db40fc85bf19d22ad4563881909921a9ca1a80b3134505ce0f2808115b22b9420c857f102a316c3388ab504ce1a3c38b806513f203b40b9468f8fce079404084190afe316c338813f060222c438a82f9000e3d6c3d68319121239222bfd05315c9079620c8893265621a457081e50afe04dc52c8a73108e20fc44b82070eea0aa22bfc86915c21c3c3fe857f147a2b743478b5910662962347c41911264cac56c81e50d1d21a644984190fce1f1c45e483f908e48fa419c843083229cc0f28e068ffb10643f38893117a287c56c8ae505a62ad412987dd14b2037c56e883303e62b943ee8a591846000417a841914e6079449f8ac714163abc3fe4833883235cc0f2896a903307e438b836d1e6233ca2bfc57f14b22b9455a87dd15b115fea498a1f0e2e224c1b6839f1baa16a456c82530afd1ff66438ade8fcf439c50f8a730ffa1f9c550883f15ca206424d8ad91066287c95d8a7289370004597849b114d20ce3f38aa1107e2b94387883318b632848298a58907f383c56c87e71542439c50f881911560f7c5708ac714e6483c51e82371d3a296240cc60f1c1e20645394833902e29cc7078832902f19c437e88171cc520ce56c87e715422b9456e8833114e22ac3d987670816000495d89bb143e5e5451e48338c1e206656390e7156a287ca3391d6902f18ac63247e78fce439c7078715143e2b1c2568a59156a094c6ce47e78fce29ca405c4a72dd51f9e56c90e71c1e2ad43f38a1e8ffb2b647078ab50fcf2b1c81a91d882e705cc56340f581ea0bf23f2c2f523a91f8603f807b014d1f5e2b48fd48fa72c6c81885ca8fa30d2c76647cd86e6273a3dfca1f0c2228823cfc67101da159c6b086a48f33298491d94dc8f2701fc3d48f148f1b1ebc3a04785a5da02c2073c0e715a10a1e5298a4f050e295a3b3c0a7001a57f445547459eea293a1bec77506f91cb674d8a068e47244454046f58cfe1cfa379c77521a601e603680788d9319cc33a80c48d87357466d46c195022bfc1bdcee7161109165878a61068629ea092c125024609141bd46af963a2c04a1e8b0a8d434e84aac407980f22c3a087c2d3021d1a7669c80d10bd91a463a6874b05911a165788ad328da18440138ae28caf40fc5248b7114fd19260f991968c8f324c557438790660e1a13cc0dd04f118b60f08629860e0f0403745a3956e0a4c50d459d9bea2bda2cbc34510310cde7dd822c844f089c57b42cb81ba0d2c19b4045808a1efa015c02b008a0b2a2b1c02b008a226a035c04500d501be015806e8a570114015879889fb00ac02291e2833f00ac022819e899b00ac27e44b7808a12da107c045041d0846015804504210406015810089270114015878c878b01141e24487808a00ac9dd43f1808a00ac1f8412f80560114097427d808a09f200fc02b008a007a23cc02b185911d602290b2889300ac0229050886300ac46e44138056408a202c02b11890fb6015804516b90f4e015804511cd0ec6022802b11c50e2e02288ca809f01140274347808a236a199c045118d0b2602288d6857724e480442878c52284a140caa317ae2a7a130ca71008a00ac438862d0c4a0df471a82a107da2334490907b0cbe18942fc88710d5e124c24184db0b95097e9918a56845b29745528e7715fd089e52f8a431b022c220ffc3c71aa507be59c8bf683bf22a41d4818f831e3b5a0aed695152d056e38f84cc82171d042988eb081971c3433b864880bb0d941ab401381d2032c0098229006a03a4218815d078e0f4c02e848d0c121704371810b0a9a1db40eb88c1099a145c33984a109ed04fe116815a821710c42e0803501d205740098229078e017424683b1044e1bdc04cc6ef160901761d582d300ba562c169941111f62fec9b6405d85a617042c8854d0d221294382841708c613347fa881f08fa4fec87e8775197203ac2d2860f112a40447f3401388620d9c04c8013093a077a009c36701320ca4009805d086217042d1810b027e077e7868320827f121c26785031acd0266009805d00c210c416980e9006a0d9c427813f03fe1264246814f093a19cc23d88c10a1202620a7cf0d0cad04fe00982f71b19046640b8d491f9504260d680eb0249004e02e815d08620b4c074803506ce207c4118eaf06420c8c0f98109002604643504013837e070402f813f029e101c0758d530026065a0a7c2d30b82053c94d4031916a410c018414f894a1b849de85a4827f06fc169884f029e1a4425293fd117204fa0a7c5c101d6169408cc4a52535042675781bf103e213c08c814f0212065422b845311721f9c87e8690829f)) (q (ReplayFast.packedGroup 6 0x40d4458828103ea1afc5b5820483eb0ddc0e980db0c3201a408c809f206a22c40fa86110f7a2bba1bbc36d00d2046443a809f206a22c414081f50c222bbc1bb83ab075e0c8417a800086ef1d3c9cc41f580d22b2404f90351162036c341820e81b7027c03490351162036c14c905f105e07d214cc1f905310cf629e851683eb036c04f8069206a019429188b105020cf40f581f503f254541c4800118be0c6417a83ab1e523aa484183a102be0284205814c867b036c1b6809f00d240d4032852311620a0414c95150712000462f82f51a7d0a663858c031e62132467240db813e01a481a80651162046443a82810d7e036c1024069813e0a0401388bd010221c4187800110b63bcc14c871d000a0f841028d1300d2081c3ba8c8f20ca033214cc30f0002216c0138ef30502020404f88bd0b120a641f08440853350fc10240ef9be6081204fc60f053203bc2918c97206a1a1c14082990c1e03bc2918c97010240d404f885b1de6186c2c48ed5040a0cf41bb80048c370a6430780ef0a46325c779885b0502020404f834506ee11064dd94a486ef323c1038db281df183c14c8377206a163c000885b050203bc2c48f83137618621bbc85b05320a04013808107d20ddc102962b07c30b4c0ac437781de0c041698027061e02040008385108a416c564910914ad03be14080ef004e02041bb800107c60a64392809f1de600146e4866f17f2394473687750b3212e42204377861e03be14c860f206a03bc2c7800081df216c04f828107060f84433833b06ee03bc296912d14391866575852d1599162651f852d14750e26b65905e85330a641c4828100020b4c6b6429987120c3c30790351156229c20587670f66148c2c4829915dd1626296896c8a472bb42968ace8713027c30787430a462bbc3a3874f15da2ba4338886710ca1a9435183890ce2162401380050d3212cc78c45898c1e1862291c28101ce1d1c29685230b11186681a88a71ac21ecc90a458980020b4c9e38c228a5b186c3088081004e0462291c60f159e0e2618790351156229c20587b30ecd027e1c490350c1e1624384809e8713148c3078027023221d430885f507121c3c64b8cb504a90e2614085230712000401381190bea184407389ff0e8e1d3c567905f102e1c5c7e24389804e0464308860f07122b3445588a708161dd453887670f521ecc0738acf0e8e199437192091eca28ec38b8cb48a47148c38d852c8b1f22ac453840b0f521d9a296c52d0b130c3c81a452d95921c2457588490dc6183c45588a708161d9c3d987212b35148e140860f0002148c81a809f0e061bf45db96d915d1148e00082d305022b240138119150a194a253c8ab114e1ea46da4117880e045a24bcaab069229f2240c4a71e250d666968aea853f1c7c2a684d684230894b8487a10e75083e56a8acb15a20a7c12c8c7083bb128c2a584d482a71c143d1835927d10466572821115c205f408c8adb105e1d3c0ee825302a629640c786ca82a7094c55a821115c2046456d8153027e3a3a0a9c49702fa07741088ae102a628f408c8adb1e9e1eb48b18adc83bb08445708ad902a628f408c8aa10586120409f820f143e07744db915914b20eac1ef82f507460e844eb9169064d083e1088ae102a628f408c8adb0e9e083c3ba8b02841f094c240813f10222a8424b821115c2046456d874f105e083c56c8153147a469c3458a5903a60bd41b79277064a0c8402f80b30a45120610884808a47148c5be84d38cfe162224dc2691d51125e1088c5b09032b8408c8adb0e9e2e1c56c418f86d222cc60a92230a5a063c7a7421182a628f41088a5909022a8408c8adb03c22b9475e8a728903084452c817d1162385c50f8481158e125c56f858f0f3a5b7c4544497842229640a98a3d02322b6c572820f12cd12060be88b105bd08460be82110e3612b2108caa10e362b940be88b115b232844328a1f14e616a495d800109361d243078ac723ae2ad2107c153147a046456d8c250dd22b8456e8ae505a6083c0ac8a58841f04640a98c2515c205f451e8adb11621ba456e8d25143e434421c8253156a343c56c417d95b205f455a420b86de30c20f2c82f2cbd07663c083ec82fb020408c8adb106a2b9412984d303b22b1c81a8ae504a60204539817d14b239dc8ec8aa11c2e287a0bec1d9206a0204572817d14e624446b78aa083b30204572825314e6046456d883502a628f44b081e5154239dc52c81d901be2b7432f86e918ae082c241821083b32b940be82530232076456d41e595ca05f4129811915b64e940ecce8f15c105ce68c890c82a7094c55a81532926287a0a9cae502e629640f2836d02322b6c3908c410b7e2b645638439092e25342b78aa115c2196c56e8dd10c32187442486e50cbe1d3c07b883512c24adc5f284831aee120405a80bb041e29cc2c381d902a611d232dc49702322b6c41a80650aff316c12a449782e6296408c8adb106a020424b8add168a134e9018ae0892f05cc52c8c410b7e020481a8ad902322b6c24b8ae10496374455041e58b5231020b9c1730b722b620b9cae5017a046456d88351b3a15d456388131e2e0dcc6f883bb1541046608c8aa1156a094c0b981e506e63c1452c8cdf1e2e287c6ce8ac684cf0fe48b641e58fce046455088b7116604520eac471101505ce08c8aa102e6) (q (ReplayFast.packedGroup 6 0x9b20f8c1e71c1e22cc4588a4b1502070c584820d1586009c12981d11baa0cec2df884b15e628b43b4804306f216e44c18f2d0922128469a81e705ea070c5848e0f11622c5c3768a81109607440f58eaf190e57020f5c2f50cea07cca878377297e22ba0f3c02703ce22c46928ec10df1079e0138a8103e228b40f385bf095e07ac56a41e783e228b40e8822f1806079a117c1c303a207c45848a8110962bfc58b86e5004e292c02186f9041a257479641f1838607442e2949310ca21ac459836f03e107ae0f58ac283870b8449d822f11620744a4982ab2a820b4c0e142ab804e19dc3d686d90dae128c24f8eb104a30aac12842e1845e22c41658133004e1be2165ca2d03cf079c5334273871e3d6a117c02721a22b0c2578ad5219652520faca8103d7476457941d18e121c8438d8b0914962c5c54081d1295e2c420e8c02703a21be43848b090e362c5c57986e30e2a2bfc3908a4b150207ac557822f0efe1df407b83450586083469383b1119e00f46d241d183ea1c84525871b03d62a043848b090e2a2bfc32f86e30b7e09cc0f881d116ea06ca0e8ca81155e0d14106884b130506ce0138b8f05ea06cc16580170cfe09c48128bdd1d621cec83b84e1126253a40e842cb9d5e11bc33e8e4283e3292c5408aaf068a2c5c584820d03e22bfa139c72114962a040f58aaf068a1c6c58b82c30e122c24106884b0e2a2bfc3718a2d0ed2260c139958111f909ce706890c845f197c90441f58e4207ac384871515fe1b8c42f81f514962a04584865f2bae48243ba8c4483eb1c845258a8103d62abc1a2871b0e122c24106871515fe2c5c01386f906de07c6ac08ea083d72a04579802702320bac2578ad503d639fc1ba8f2483d72a042e294911585070e0138ac304a619bc66f8f5b1e562ca43378027211633942b481c283cf2bcc013811904a60ff456141a9802e12a4a1841a19676108a0cfc7e1115d056633985611c8503be28885050bcd039e339846b0d45027e17b8d908097027c81a830f000201a4025808101ce148c854885a813f012c07382d300d2148c01381f080970b4c034804b013e224c81a8005061e05640008205076630e4067c8b71ef23eb204fc04b116e183c04080270b1e3dfc000809f011e345c102409f8102009c0348f7f05a615fa034c60f00961eec81a8081000a0c3c33b800100d222dc06f87030f36323c102863113ce0dfc17040698c1e012c3dd9035061e000400286770102213c034809f019e1bf4352811507a2216c4f186f31d01027e025860f0f76020481a830f000201a410280e72ce251fa034c0e70c1e012c3dd903505a6020443880691e1a0f54a3f874f1eba027a034c0050cee0c3c0348c0b1a2a031c37e92a30d45024633b86bd09de1e342e98090813f012c307809f004e012c06681a0813f001401380df061e0da433b80691e1a0c843c581eb034101a627f8d148097027c03490351162039c06d858902320a0430781f50712079c308862712ca08bc30c884901de158c3ba88af07be2164102804b075e0ef41df80010666216c9ab84f9059611943df404b813e01a481a88b101ce0a0406d8589023207d430780ef0eea22bc1ef8859040a0e2411781e70c46189c30c877f076223e43088965009606a4026819f04e506a616181a880970b0c02581a9884a10a41ae81a881df01a47bf80ee845f19c437e87ad255e41bc7248f57262e1ce49cb821e81df01a40fa83890ce240d404f88b101ce036c2c4860f01de08bc37186ed0c321eb49578e491e4e087a117c0ef03ce0e24034828101b61624117835d04e7251c3df422f81de01a40f381f5071240d414080db0b12027c45880e70586183c117842507560ebc000885b05ea4cdc47a86190f5a1b4c2059386845f046430889650c46189c81a85890c1e0f7c3698619045e216a077c06902320a0443a80ee845f48241f2847907a5079e1408069023221d413980ef0882027c03490351162039c06d81f508561eb44bf8725208a1dd408c8ac90c26185c1c4868305021624161830109920ef420d885b041a3d1c1f2822f03ce23a41f644c9858626dc4a38a1c888307d403490350856027c45880e701b61eb44bf8725208a1dd42c482810b2e216a215c06903ea0e243389035013e22c407380db0b120a0430788af07be2164102844107560ebc215800110b60bd499b840b068a23d400686190dfa39247b88bdd284d110604f8069206a22c4073828101b6162430788af07be0b0c212834510b510ae04f8069206a22c4073828101b6162408c81f50c1e22bc1ef8859040a2b2430986170e4a0b0c44983ab075e000442d82f5068a1104215864f034a28741b78323156602cc2cd44418ffe201c7c88ecd0a550e260349035013e22c4073811910ea417c417874f110e01a47bf41f5813e01a481a88b103ea039e0738aee83eb01a47bf82d31c46148a06dc069023221d406d861903ea417c38b82d3071218442ad8849088208141b681f9073e0ddc2d485230cca2074171832501663dfc4a2444185020eec06d86190712212403481190ab607d482f82d30e2e21d442d82e51bd220740e9866506ee148a1c4c0db00d207d482f8717023221d41408273071219c407691a901dd0e2603481191592027c81a88b115a20b4c79d852286ef19c407686a483eb01a408c8875013e) (ReplayFast.packedGroup 6 0x46430a80cd0e4209e47ff83731ba909e604085bf1a6e147c125c5550bfa0aaa0e7c0cd0602002c0a980811062021420b824b189503e6000815322120336005808102a6524c07c8005061e033433b80010306012c0e7824b01be0a1a0e7c5fd106227cc53e920314ed03e6a49800b0e42054c04086b90232185407c824b06e63754779889907be0ae413c81cf058b096452e42b98102185400089f314fa096453b427996e60f1c17a9169086903e608c94930e42054c04085fd04c235ec07c88bc84c318545098dd114a503e60a980810232524c005872101be300ca8b85a90b7e03e450c8a6d04f22a7a07cd517120e254c2aa826114ed002e0a980810bfa567407c824b05620ae400581190c2a254c6e88a148017002c0028137050d0ae61258153143229b452985b901be0014733843900962e5c54f42b182a602042fe81f5001604642aa82ab8fba01ca0fac6b902a617f402581c281f3567435c808102a617f407c88bd1c1e31840258287038737cc71f40f9ab3a1c840a980810d7210640e883730b5216fc0258ef3038603e40be8f05176903e60028ef301021ae42a380f90ce22f0a0e1c4190cde06dc0e780f902f906de1ab8e3b091a08a20beca1302cb295c8fc8a4e81f317f44188165142a03e453841658bfa059405e80bf143a3a5c7b382a10f0210c432a41658bfa20c40b28d77143905962fe82b882a720c40a98aef036e1c540e18a5b02fa0454ace8a21176629d4172834116c22a8c0e8816510a216a4292907c82fb070c52d81b72336009c0be87cd03e905f601381190aaa070c0db919b106205f41628237804e22720bec1b70e2a079c0be8aec83eb414c551417d82a62bbc3a381b7004e3dfc0e18a5b02fa337c2a8417d804e3dfc0e18a5b036e05f42a841c3836e054c4a38a75046e010c0e18dd703ea2b220e1c237147e054c0db8715038612b4551894714422bbc57588f30dda0aac1bb81d311f90aae53a8aeb10962bbc51f86ed2b3508de0db8a75128e0e7c2df81f519dd070e0db89470e2a054c577809d046e07e41b68357117a08a47838164836f2ba40db8005038507d6510804b23f106de57481b703873dfc0e141e780ca0aaa0e1c15315de1d3c8cd8e86836f054c0138085004e0204187804b1b81054e38d81531baa16fc74d8081274a2a8c8cd8a75108e0fa40db8a5b01be499c1b68aeb147e23cc0e181e715d243ec44b41e7908e1a0c374895d1209070e53a81c305da000438d81531baa06dc52d836d147e16fc74d80df15d62d6404081e715d24b744868b791c860f3c3ba900b1d5d079e53a81c305da000438d81530b7e3a6c0db8a5b01be37541b68081274a2a8c1f4884703ce001c6b841e79e7e1a920e1c71b02a616fc74d81b714b6037c6ea836d147e2bac5ac8a2101024e945518a7507d21f420dbc71b02a616fc74d8081274a2a8c53a83e923360c045b0883f1766524c479838f1981054e0a98af5009634946f0415382a600147bf81b71c2e30c4551836f1cee296a0dbcac90a4a012c51094672f95054e564871b038604640a985a928d224ec70b8a5b15463a6c4a4808082a7070c7bf81e7036e2bd44588c55219607d425c81530ade5e9a0fac8b10f46432c94b9003115219ec1ef82b10f0e318410f41b783ce2a8c0e1889301be06dc52d41e78386046438d8e1717e62ecc2c641c38a4a012c5648027061e02040008845214e385ca338e172f9906e645b90c6836f466c8294165800a04642fc816515ea05f645987151c1e12b4bd3416595d61f1c44990a3108604540b2804b25b105962be8cef07d504ee4a9808081bb05940db401980322bcc06e81c30c1e217489f94a680330bdc0e1801901ba2b0c70b88b7145a434456a94a703e903760e180190e361ae458f8af301ba2b5409d8a6717e6191461b413b958600140e18af310ba094c0be855500322c7c8198e17155e332454040dd800a070c561817d0aaa037457f8b090cbe55ec35c82d3103a04ec2df801914ce39ec0dc413b85ca2a0200cc1c300322bcc0428005063902162288b3c80330064187800103862c7ca538c468033070c58f8ad5108a2c5c35c8ac302fa02140f387211d7e0064584813b09220b2c44a41e783862c7c56a8845162e1ae456180dd013a299c17c8a2d017a0c2c0e18ac305f228b456a96130b5e2c7c04288450b06124438482cb15aa070c58f8085108a079a17cc32f05f2070c58b80dd163e2bfc70f835d9df62c22197c1c302fa2c7c56a86b915862bcc75f8a81186e0cbc4b742f983862c7c04282f7955e070c58f86b90e450b860a183a285971dd464f806c84db094c2b8422f98a60ec449141f1809e24a20dcc1c31e3503760e180dd1c1e16fc0e881b91179002e38a855f001619bc27141b981ba1c540e185bf03a22a0439689472926070c58f884715e603742df81d1155e0b4c35c838515320c3c42e891081bb0374b0981c3294e3cac0f88e17037107c60e18af315021ae458f864715a903760e18a8115aa0454ace80dc83cf1ae444a40dd945a037496041d184ee0fac08a41c3804e046457981e7150207c42578ad50ab6070cace89ab1459070e01381c303ce07c40e886f9128e08bc26082f883e316fc0f88d5f1cce0b2a0f8c1e70386074401381f1128e08bc21b82f8845f009c08c8ac30aaa0b4c0e18b0918b6)))) (q (q (ReplayFast.packedGroup 6 0x3b1c8218b530879019e028800b004e04640a98a5d04b23b245314051807e002c013811902a6012c751805101ee019c06787c7041e0b1443a85fd1be609644b480be819f01440698d250015019e0338a5700a2002c013811910ea054c2fe8cdf2279019e0338051007e3a8c025800b019e349406940cf81ee002c013811902a6033c05f8cdf12a902fe2d585550bfa20c42ba85fd017e413c1e0822a819f21d4829406780a200fc0058cdf14a63494069949300cb297c51882370dda0b0c3cc4051809601440b280510016009c08c8ee302a5014601f8ea30016009c08c88750aaa20c450a8a2514260b940288dc3144501460288a130096002c013811910ea054c2fe87cd038501465098a1d007e289450a8ea30016009c08c88750aaa20c49208a2300a2199411b8a2680a3009c08c8555142a3734509403f8e1200fc03280510016009c08c887502a617f44188255004e1eb433b8139019e1b6201fc051001600fc013811902a621d4a3385550bfa20c42b8847d189a24ba032c03f00a2012c0058027023221d40a985fd00ca1f340338e3f1be605f2033c13705310196005806500cd014607c8153001601940c1802700a204620c1cbd901f300fc00580430e1243442df84a511623cb201fc00b12761c242e28e9b01f200fc0168272807f002c07c9493007d03e64598bd2807f054c005870903ce009c08c88750bfa20c401f815300161c240f3893b01f2009c08c88750bfa20c409c87b70f7200340c18803093e2224b6241838016054c49d8027023221d42fe88310ad251d4b624139804e067c36c821f12863822028c87500a103e60058027023221d40a985fd1062432c4508709197a524c0f380cf260e0952067c1c9284d02e643a8b86815f080c6e88aaa81532aac12c8aa4810b21d47b2888b1be64a34a8d406f8016019e013811910ea054c028c5fd1062095201fc66f04a9002e0a9808100ce0014a8b81190c2a014477a800100a202bc0a9800b00ce021404080050232185435c822b007e1f1ca8b808111322f44ac2806f04161caa01fc067000a04640a9808104560eac35c80af0bfa20c412a8051007e1854a8b81f5050e2264a1482f507be130c1d1826922d23aa2028c0af00ce001401f864102a6002c042871b0102046430a95170d7217f44188bf3116e385c1c294670002225444c877507be420416b82d11d2a08ac3a183ab0fe602a42a6854b0896014400640a99d2a09543a18f390fe615342a58063001a04e40cb83a301e202a2057c03f02a6002c03380850e36020400281192a2e1ae441880af03a22fcc45b80cf037200042d486150bfa20c444a88990eea0f7c84082d705a210fc7af81b123ca1fca057c03f02a6002c03380850e36020400281190c2a545c35c80f905620a1c05780b9112a22645d882f50eea0f7c34980070ce2176477f901f04de0b6a057c081000a046430a9517192a02e444c8bb128520bd41ef86931ae6321c2448317015e0e8a07cc0850e36020400281190c2a1ae44a38182807f054c0058067010a1c6c04080050232185435c85bf007e074407c8b59030720dc5d84101949e37cc53640f98b7e00fc0e88f4300160de40a980670102001408c86152a2e1ae47f2861505ea2ec4a148f00807f16fc0a9800b00ce021400281190aaa02042fe80f9007e29dc51181011a1e2972080ce7b12a62a9201fc1530016019c2df80850102001408c803f14f209dc4a98aa6807f054c005806701f216fc0428081000a04642aa95170d7217f4418865f030639ec0cc895312aa286451b85b918ae00fc2ba810101760d1a0ccc1530016019c07c80850b7e39ec0408005023218542fe8a151ba229b20c1c1530016019c0428081000a04649d285fd0496098207cc0850e361f1c04080050232545c35c8e1716b2089c19b861511321cac115806f87760f045368a3705ca0cfc0f0806e819b185496c40858102001408c86152a2e045404e8dfb010a034c32188310b3902162aa85fd1a1e3cba033c0cd00ce4e94042406781f21c2400580810d72012c77980670556027433b886d061e052c251849f112a50a43ba86d91d6209bc10f414b8cee15b2033cef301f21c24005815301021ae42fe883101be0e14000830f00ce1244251849f02961d0c0198cad191e1e6c10f8677038e3ac20a5d2e3029503e606687090016020435c81150cde074406f93a500963bcc44a87750dae1b642598426819b1c24005815301021ae42fe80cd022a19bc06f80f900963bcc12f8cc50b560c3c08c88951eaa146a07cc66f0e12383c252909f12b61b743ed86cc819b1c240058153010220c4066838f094a02140c1891d023200cc06c40cd8e12002c0a980810d7217f4418804b019a50cc04e830f045a1afc12c8118819b3bcc04086b90bfa20c406f825f198a16ac18781190a361244033c91d04a9002e06681cf04f206640e78ef302a6020407c830f02321854066830100161c8435c837305720aac33b80cb10ce21ac200889528521dd436b849f097e0bf40a1806707450aae0a985fd079106660e78ef302a6020407c830f02321854066800b0e4217f441882ab05722fc46ce8ded0b8a066215cc1cf1de6054c04080f9061e046430a87210d7217f469b82d9116e16a465b90808557073c0668279a92607d20e7c1cf2a2e054c04080f9061e) (ReplayFast.packedGroup 6 0x2e52036c82b0b760a2a032c4530fda115a028c00b1539010e1f4883e807f19ec33c80c505cd005600a9720805723b41d68a3080530884111907705664092005c83102a617f40058027023221d401f802900ca014401580d3145216fc620961d058e010c0b982548087034c2df8a7d160a3104523820d0086212c38a80671e5a01b458684910d8d019e73380ed0ce23c4413886b30e760acc111402b80ce183c0a9805100ca00a401f800b004e04642df8c411e6e58740158aa714da28dc12c884b0dda083455289470e2a010c796806f092201b4362402b8016054c013811910ea17f4418802b111501be33883770a3a2092015c1530016009c08c8259001600fc014806500a2019c30783af000216fc79b83ab266e01bc0a9807312d200aa039c60f0b7e3cdc99b806f15ee310452086ed2c3a542c2dc864d144601cc3ea406f8b7e31044a381590e2a010c79684a1001a07ac97c87de805700a4033860f00a216fc79b83ab00160ebc000933700ca009c08c855502a617f4418802b0aea15c4059847d064e0c8c1b7926714461c5404f81fb082614a43ef96191ebd00ae0058153077a0efc1d780270232019c30985550bfa20c42ba8571016a21d42aa85fd092a517c1c582c9005623dc48f800309b63eda033c1530bfa01bc6e8806f01ee01442df80291882010c0a9800b00ce063c0328027023221d42fe8259154a1c5479684a1234a08e417a8088810b45a46e3406f80de014401481530016009c08c82591446019c17a871501721d0c3a38a27190e2e9c757406f82a6002c013811904b201ba039c36f0b86063c3ba81b3016d01be037802900a20dbc6ef85c300ce0bd400580270232357c11583ab1b6e0c844eb83a10fb2228c748818b11a901be4a3802880cf054c0328029007e002c013811910ea17f4418800100ce16a42dc961d00e616a450a8a251432310445240678002054c0058027023221d40338b8700520dbc00580512326170c01f874f21da357c870406780a200a400580670b7e5872033c1530016009c08c85fd0ca214fc0a9854100020144014803f0016009c08c8831150a08c47ac8d4714da25541998e6705da0fc41fb8ecd146d0146042806f02a6012c0288066810b01bc41881530016009c08c88750052019402885fd00e70dbc876943280df002c014961d0b8a00a400584ad02a6009c08c8065009601bc38a80a910ea25dc3bc406f804e04642aa8ad114fa034c51485ab172d0146014800b031e0bd4025803f004e04642aa81530bfa20c4028806f128e1c54a3385750ae202cc23e80731d4617f404240738086499c9a1405180e60194014800b05ea009c08c855502a617f441887d7015e0144a3380cf0aea15c4059847d06463aa4193926700c209a4147873d25524c5c4318638815f002c01380290fae01cc0c782f5007e182408c8153128e1c540768671190e3d5c06785d90e72018c0738da3014a01d403e896280e700a400582f5007e009c08c815300e61f5c3da87b3001a102c057871501da19c464380cf0d4637e42368142815f002c03987b50f660034205802700521f5c0c782f50232054c02880cf1f3a0e84057849a819f21d42fe88311a3102be06e9169032e03c49ba40518016009c01487d705ea019408c81530b8a034c1b78d5f19e202cc02885ab0153096456540518016009c08c855500a2054a039c0290016009c08c887502a617f44188073128e0952039c0650052002c0c782f50096009c08c855502a617f441894670aea02cc039836d064a07e432a80a9034a5cec9708a2280e7002c01381190aaa519c41881530bfa00a40c7857108fa1dd401f8ea30096010c0398085a8ce1944219853d1b0a41ea039d46700ca012c00580270232054c2fe88310dc61c540198915015e067429f923d099a10ca032c029007e002c458856f1a4a1c6c7608043095a01cc17a858f1d8e01947ce819524ea0f3445481df0a9a0e543ce82750a26005c7fb84d080e700a400588b11d82012c38d84ad1a4a054c033c00123962452032c8b11d8e163c38d87ab1dae152c9f440518bfa20c42ba402980160144033802900ca22c483187490b860b7c95e4065807e00a403380510016298c03985c32326237c0328a5280e7054c014803f00ce014400585fd1062383c7a188b306f24b5c1568f430e2a16fc01380ed0ce20ddc35181ed049a12347578f2d262e1e7a014c06700a2002c067813701f2019c028800b0052418c38785c300e60212014c13701f2019c01f800b004e046443a855502a617f4418871500520404039c2e5007e002c013811910ea15540a985fd1062207477180731d7a19940e98377144d00a6013811910ea034cace823700da04e453695f1005104e66f99060826f00fc0058027023221d40a985fd026d03e601f800b004e046443a81530bfa03e409bd40d00a200fc0058027023215548c98ffa81f3019c028800b10960214067c8b31c1d02160058027023221d40a985fd0201019e0a9800b004e046403380cf01f222cc09b85fd1062021455240f981f210b402840f981f2014403380cf0016009c08c88750aaa20c409b8a77214a29047728af905d649f455289bb000231143da842e826f002c01381190aaa054c2fe825901a6398207cc0cf007e002c013811902a62bdc12c8b04819f0144764800a817f)) (q (ReplayFast.packedGroup 6 0x3660138081108a012429680071dea0002046c3e100310146b968fd2809300640058ab6800f006400580d9147200640058049157604e4067833f000e0064005805105ca01240468ea3041a385c13240d981be023406c828115462a74a498e3e8273001c00c800b00a235bc52a40518032002c06f8a9c800f037c00380510031001e00c800718b60234024804b0272072209dc1c1185104e60468049000e22cc2018ddc81bf04e400380df00322af4187825317d5037e09c813b109e037c0db8abf004e2adc0038abd05a603f462d9037003104ee42780df036e023401380fd019e00640058ab915662adc790906281bf006420c8049011a001c62d804b1761036609c832a811b0c3c07e82d30092001c62d80cf0032002c55e8abb156e212c81b8abf0e9202044fe8e3c809304e400c8049000e2af418780fd05a6316c0468ab7038e1c0c3d18f8311622cbc756844d27d23e2c3fd853504821b7a046c13b009301240468019061e094c0408d83019e211c0038abd18b62fac55c809d996e427a046c40311663172033d0d10e1222dc2234049861e033c21c8ab30092385c82396808093033c195804914aa2acc1878a39000e2af407e8abf22ea2ae466f85a28093063c06f809c800f0c3c07e80cf0032002c43a804908320cac51c808d1096001c55c806714aa0e44172833f22c62afc61586290101001e04686ad0032002c024832b0ce2001c0a5808101b21dd43bd873b032e2afc134808f03fa35ca0a5c08d0d5a006400580490656063c11b40d98032002c04680cf10960c3c07e88751b062252046c01900160124195830f019e2aec06c8081108e360c04686fd0296132c37e86771c923d5c12893170e81023618780190016012455d80d90102360c067884701fa21d4a14801900162aec024808d01b31eb47a7408d8032002c55d8ab900920cac046807b043e0364559830f0cee03f4040870906fa1b6206cc677009200640058ab7061e03f416982eb1d5e020435e93f90f3603643a78abe811b19dc1878709011a01a633b826f195a332c2e940678032002c024832b061e0bd41e38f3d086a275c3ec83a103fe45a40af814d031a0312024c0190016079c034806700922aea033c1eb0032002c0f380690e922afc55b830f01fa1ab4033907083d700640058a9d061e03f443a825303d501a600c800b153a0c3c07e887504a601a40f5cdf314a901a600c830f04a603f443a82d31a320064005830f08722adc03480cf156626ac50d836f0fae0bd419180c50cfa390c23b81e70032002c55b830f01fa0b4c7b287430e721e7455f825921da2ae20f3c019001604ee54e8ab7061e03f409d80ce83bf0944a1383a4838720840e141d193ee48ca0e7c16f07b907268158080807319fc01c41c7a06e2afa0e1c67d0e5e01d41d341b980022a5a0dbc081163906ce4148855164e16f40168a2e833f5314720419d866636220ccc75d1915065e33f8d2e831716f41b0888c830f0f8c2c8864b2285060e33d830c82fb100c36941798cee09bc65686bd0ba624c40a685091fd105ce1579720823319fc33e87370a6214bc3e287d881fb04645724031916a00c407e8b52806322d4928803082cb0b4ca7141539d5e09c46094143918249d2004c3bb107e0b940044137a6a614ca092c2b5032a14e4006408b84de09a4045800d09c24c5411a412387fe352a07cc07501f104861b281b6823304645718121104e2ad442a811915c616dc56c412182322b8c0908a3d069a29ca090c12114e604645718349069e2a8401a8a1e8243296408c8ae3068629ca08fc1f901521a2208ecb272ab10406593885681c3038423a40a586d61c646cf409795b6009c580408385fa4e244778235074d00e617d970a801f1bfc33780270c56040404b87a301060644203840b0146003c59f81f923523c9c2448f0d104a029419382910d6a0f62007c66f0dfe18ac04b80830322028c205840707be003c1a988930a1e009c08e80cf1a12213408f8491097a00e208fc84d28ce161c41c411d804e224c287814281473fbc2528eaf0b4d003e37f866f012e020c2058407030e06443db87a307be56740169459166a047400781210082102c337811f01da0bfc412400fab3a1e8c37f866f0106101c020802d164a1edc15a94bd08b2028c36a8257001e1a9208ec041005a009c37f856902420294061811d0a9d0486016959d166a516402092d505a61bfc09081230b52028c67284b30072081c42a9459066229fa051c2d3047600e4248885515a62b04342907a812f040433786ff004e224c62c90650dae42b49c3850f0432127c0c88187080e102ca9980a31046029404b81372b3a0104092409785a61bfc3378b3f0d120f9c23e859504da025a051c6ff0cde1b5c24f817920ca1bfc33786d7215a4e1c0c88187080e3164080840b2a6604dc020959d093e086437f866f104a028c092c121024a08ec2598ce482873e543a28ca5273d04de203840b1126143c01381368273002c00c413786a6519c81c82531c3237cc3a241018dfe19bc3d680cb20ca1b5c205821916c503e61d280f18ea609d2057c365015d03b60f6870125c903762488e44819f29bc0058a80817329e45b786c30b1629f205bcb1b150231e451640b598da0032057c1f906a24d72054c6c9286902263da8b5280e716f4aac406f8f2a) (q (ReplayFast.packedGroup 6 0x52443880808047009c025802b10e206dc2b284ef0bda008c58081bb02922f6c562404b8002009c09382fd011a012c0e683a3074e371c1348d39175e036c0068c21164a031c03340db9a7206540c885ef29ce02c2063c027024e0bf40258dc71a722ebc5c68871036e008c5628b010b6e06ec591404b800202340138127009621c407a80c724ea0f3c27384d30d3a49742868bab1176117433b8578818f009c093808d009621c40db8a6901b6065c0638335160206ec7eb40db804e049c046804b10e203d430580db01e6155c5ca8d39004e21c45348ab105fa202419a80df00c605ac05880d50326003413783a907be131206fc02710e229a40db826905221cec33880de81e7012c43880db01e503d6013811281b7009c0258871036e036c08995c481b7009c0258871036e049c1e380cf95620d24541404b80022c6c0258aaf0bc2000458d80919586033c5a5404b811a009c093938909ce2f74067804a811b0004013812705fa20544008775011a139c27687330e6a0ea41d38123153604941d59275166a036c2f4816f039e518c04880b1016603cc438830914cd03ce01381b7004629a406fcb01037632ea048c00101b6009c0939547040e037c438802301221aba06fc001040e2cd440a8b1f155e326454040db80022cd4013855f04b621c419a81b7158a2b5c1ed8ab0811b009c093808d0bde17ac69c82710dea49746e3408d8002009c09382fd0eea2024307853912be34e434e85f1024a0ea41d1826f1c8e310c59381f7016202344388113158a3c2c5588b4b018a0d84517402b89de15942f6802b019f000458d8af30b6e2b0a056c027024e05042ee80ad01a219f406c80cf20123daa067c001004e049c05680d101b219f42ee8147163e200458d89392232033c00882b52d1e1454ae594df1ea1033e0008027024e02b406880d91636051c49c911915fe19f42ee81411022200429b89c308fa14440318ddb2c6502b62ee8027024e051c0a08b1f05f609c433f8bdd0dea24e428a925d018e2c5c031949715fe0a3caa3820700e2176c1ae40678056009c093806701a217745ee4067804e049c01582fd015a017c0b7816d17ce525c6e3816900ce0c7c00640ad804e049c05682710cfe1f2a056c00100962abc4008581163500ae01381270cfa13bc0158141028e0aec0008027024e00ac06c8b68805700040678ad50aca13bc33e8027024e204c58d85911816183c0158195158602b41d1875117ea11ea015cc0b002e00ac05340cf89de19f400b8027024e033c0258c0b0c6e391c137968f0e8249740e883a4819f13bc33e8027024e05040a380d90576033a06cc14702821594277867d00a6389cb47806309ba0032067c00116d1023e0008027024e03440a08b1b03d23e6c0639119164602065618001004e2c7c58d85b71721012e01381270096019c69c85570bda048c27384ef05fa598a033c0011586009c0938b1b00ce0204091840118422a040798ad500b60d0c0098a6681030004013812705fa34e458d8b730752598c533826f0a0e17bc723808f15a9019e01381270cfa13bc605802b0326048c06780108097020402580b30be2204c40085751585012e69c8027024e019c0408ac3004e049c33e84ef181600ac091804b019e391c0568ad4819f09bcb4785151fd1012e0138127010200ac0918c0b00960ea41378e46815b000458d82f514ce023e0568a80809700040408d3915aa009c0938813163616440588c0b0056048c1d18751009500ae605867d004e00ac14b80c71ef502360008ac316362b540598a028103000469c8027024e200458d85ed09ce13bc17e8baf271249d4557913714cd019e17e80b0809734e430785d50b0612444e180f5016100ae000932b024e2c7ca608b1b00fe588c005802b26da01265938b228057000458f94c12656177c58d812700fe002c69c84ed0bde2c9c29a962315fe000458d891d00333574584400b9a72391c61087f90cfa0342003c001027e198ca7e800710aa002cad48a5280170d546428a18800f00045788aad145629948a58b1a800b2bd40db958b1b7a1b9c0d98b0a8003033c02480011166019c384808d000e58748df80190b52002c0258004800f000404080670e420124459800721de00aa046c049000216fc73f80010102019c02488b30b7e3144390833b000f001c046801880cf01244598d4d182e019a046c00b02c1019e449850f00cd020602480011166224c66f8e0f0a1e033c033c01928ce002c025808c80030b4c02480070002020403380cf108e036408a808f07090366003800100920dcc7a18019009627ca033c067019e00640058ab30102001c0008f53156d00160028284811b2e64559406781020b4c0248007000216fc03394f5011a34dc73d8384811b0124033801900160ce2024c0df0032002c003808d00923eac06c80808093020402480d9908e033a024c0810032002c003800110ee02340248a55153a0f8c2bd888f228603f406d855f14de170c60840d3804e03f2046c08d00320364005898e811b023401380fd06de012461890ed01a60064005907081bf0b4c0038001004e037a046c0070002020443e808d0092001407e86151fe1036600c800b000e00047c789c6811b24ec06c808d0265036600c800b1566001c00082d301b2037e00c825300165eea01fc821007d) (ReplayFast.packedGroup 6 0x417c3088d5b159903a60538031164e1e7445a808b004e03f42fa8b230dc64dbc16c9080814f00c445a879d042632bc9d680a681cb022c0728aa701d2022c0728aa70cee009c551879d01fa1b8c36b8491082e391454f40e981162c8c20b8b2681cb2a945518a9d0dce34f206fc6e7297502b600093a114fe18d4556408b81de022c05680e501be2c9c074838d072e2ccc44640e981d21e743ae86710e72009c90a853127a1022e056879d0eba065c33887390116009c20188b50ee6305418294550d9d03ce0b8813681df19c43ce875d0e7202b401387110d4a1e240eb40df8ce21e743ae8739015a037c07740d9971e065c137800d1d5e2d4c06c40ef8eba1e7433880310e7202b401380ef115e563c079840b032e0e6c1c6800d036a3abc275852f09c2169c3048137267205c2079c79d01de22bcac7875d0ce202b44f1911c81df1d743ce86710e72009c31e921501d31c440eb40e5800219c43ce875d0e72009c0748605163640c407280ef0e221fda077c0010ce22c6c0088031015a0a8c13f82db03325232072c0270a06149c3f780e481d319c43ce875d01cf1ce426c80dc81bf1c44013803101be140c29380e581ce13c206fc5c10fee0a8c13f82db0082135426b84a124290376000802701fa2b4c2ad868500221f4a06cc4eb0a5e5c842d340c78022222a056c75d0f2d025e9f7888a811f4464590408d924e39e43fb408180021654aac404b80022c92024c02701fa00445618253230900ae00088be802300447fa8027221d006617e82e080230004008932b00321eb407e88750f3a05fc5848b1b089e374c5c94019802204fc02480190cfa1cec137802a80330044995813f00320bf4918802b800200ac008932b01fa21d458d8b53164e04fc025880129c6020488c8c2b0cc10066000801101fa21d40258aff0092006458d813f00a619dc58486e72a49014e39d808b0e7100ae000801101fa21d40258aff163604fc9958a8100a619dc4578b0908061b9c01540538022014c457932a80a7000400880490e7204fc39d826f2656102c00680fd10ea2a0458d8403155e0d2429783df0032014c040c00101fa21d458d880100cf574442a4053902a202475791330b4d012e00080490032004407e8875163604fc99588010ce21cec39c826f00962abc540834900a63abc5c7800d0a5e2f8c27a40538002004402580fd10ea2b545578b1b15020d2402d844e8097004409f80490ce21cec137932b00a62d4c02540538002004407e8875265604fc02486710e721cec00c808b150230545338403163605f41828b0922f205fa025c001002203f443a8b1b027e4cac02486710e76006439c808b182a299c540834310021a02024c011265603f443a8049098204fc025817d171a0064029909f0631014e0008b1b16a650c406e8ad48097004499580fd10ea0124260875d02fe012c0008b1b0dee292c00780668097000400880fd10ea2c6c55785e11002562a024c001002203f443a8b1b00964464540804900a602040468343069e299c0748a2c811b000400880fd10ea2c6c400810080a70004029817f002203f443a8019163604fc9958801188a3abc5c7800d04de22fc3f2817914ce387458440498096004407e88751502014c995807f00922d4c45740498096000400880fd10ea2c6c88c80488103000400880fd10ea012c5408b1b223200ae400802a80cf00048d64057800222fc63240538002004407e88751636446409f932b1002100c015404b8002004407e8875163604fc99588011502012c4938677155e0d2442a90fd2ba1012e00880fd10ea2bfc000801101fa21d458d8b090dce2a0409f932b10022d54015cb5b155d0066000801101fa21d458d813f26562004138867f17ba065c8128a810a12100c55780191b8e2e7c93a802b15fe24c4a3d818306f500ae0088017027e09c433f8eb117ba4cac81284030032371c07e8875032e142493a8a67155e14bc1ef8a811012130402b8f328033000400880fd10ea04fc9958a81163640942018aaf06922f7400b82710cfe3ac429784090216065c40080190eba13040bf887b0047328c525401980020044995813f0806063407e887516362abc4008aff126200643f48ccb06f50066000801101fa21d458d932b2086398c59380188023009c0938023028e004417e80d104e219fc01587411dfe065c5ce84ed02461052015c001004e049c0118147127200ac0118027024e004406882fd028e0504056804b00a627ac2f2808c8097008c0568027024e051c49c817f01020044068867f05fa05042e488110096019c04687430e52179c9f885390f621f0c0e98b7a811b19fcad6829d00c60034072900e80cf009c0338081800206dc4388b1a80cf157c2e4804b004e049c0118147127205fc378806710e25482033c5c90096009c0938023028e24e40bf86f10379004601381270046172406c804b00ce06dc0dd808100222c8a040c001004e019c09380230282175c0f48f9b08b9019e4388023015a005c047404b95fe21c404b40118002009c0938023028e0044b23893909de15942f380ad005721c422e401180021594277867d004e049c01181470282018c00885e701de14545d58b2508f624e425581d48023000401381270046050403180d90aca13bc33e81470bae07a47cd85131ffa004413785d32a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b042fe8007036e106400882d3004e183c30a80fd0092002c3ba893907262e0402c400b8022009c0008af1000e06dc30a80fd0c1e005c58d8ac10bfa25e400882d31be6308c4458a6503720ef417a806f0f2a37149618afd03ca121c14a800b001a01640a3803b01b501260008007082e54b2013c001000e06dc4888a7e802f00045788b1b1582001c00882d32a6e2c9434285fd000e06dc44c841d1115001e00080270f3a022cae780a700a201a40038253164a005c04a8ad3158258dc024409580022c9401382532b9e004407e914f00022c941dc809520be184481040958caa2154210888a80930004592802704a603f45788b0715a61a14560871f000219446e8853d145601042688491129d005e0008b25004e094cae7801101fa005c4bc8af116362bf434280dd1582012404b8df31b9e0d1c8e588eb0372065c04a800115821a14578810f1ba2030200bc001164a005a073c6e71645037633e80e6812f068c32a40498eb23d9200bd36f1645001e04b879d00a203740cb8eaf017e022c00b80070cfa4a4c24040178002009c12982f5171e573c0088e1b001a22bc918860f025a005c02440078a961e7402880dd032e3abc00384a109e9001e31e80270c12001c06e809704f61e74028819701f6018c208927505ea2d04191824f04921fda07dc4e10a2e12cc29d40978002025c03480a70832022cae78b3502022152079c35915d10376000808b014e01a404b95cf004e03cc06e40f595d62c242fa963c81e703cc5758a7907ea2aea079c1011ab9037600095cf15fe2a3c7dd8c22812f00040538b1b01ba022cae78027206200440008419012d03760008027163640c404580a72b9e58940038051014e10643ce8027032e2e3c13d8eaf01ba183c4578e1b0942152c157807b0b4e182429d81b526ea5a44270806324ea05c206ec0010f3a004404595cf014e014458d8027206202fc17a8017032e22bc70d8eaf15fa1f1c44588871b9e0efc3ac800112f21464578819d09422ea4328407b894203ea00bcd1901b9001e02880110f3a009c07e8017000e22bc307807b04de1cec39e882109b248c409682530b9d01ee03480a701160004ae7841900f6023659d929a80f700046558a96800f000400b807f00a21e7403d9667202e029c20c802707be1024a7782a72b26208433e84f12a3a140c9fb87f7114656e4b90937504a60e042ca8323000d005e0008069014e106404595cf0f3a2d4c45780170942386caf1808d0dc607bc074c0012d3502363ce8b53115e005c250800d032201440538419004e023498b80610a063c52046c79d115e386c02887390e7a4c8440f827f19c61fda00bc0010f3a2d4c457806900a2029c20c80110116005c0748197171e386c75785a7011a208433e969126ea5c840da8e33179230bc079873d0a760e34134854900c60afc0b840f3811a208402880a708321e7429387370fee0a243c9408d80a2029c20c879d0e72085404640e98f3a2d4c4578051014e1064045840d258e55d4676902f1d6a207c4eb80e90e7102362938792802f1e745a988a700d20144053841901161fbc04680170cfe065c39d873913c603a65a988af07be009c20692c72aea33b43f184f10b521704129805f2a3a3594003408d80021b8c5a988af0832573c0138eaf2b72167c67685a90b8206d400682530c1214ec275969126ea103404694bb161251c4525408d800213ac27095cf00222c6c57e8c1f111629941d5811901e501a6028879d004e03a40cb8cad011a2e3c9f1806918d23cca046c00100a203a4656879d032e04f433b80a70832009c64d8bcb0e0a400c4c3849f1c36485498b82fd003222bc624860b0a06023475b81890486090414f85c7018a3a62074c051027a1e7433b873b004e31bc4f38061262e400a028c0a70832009c3b080e901ea01443f48ccb191e279c5ea41018832164c2db8ae914ea3b9c57540f58002029c04595cf01ea1b0458d40f5800203a43a180a70116573c01380fd01df35b47b28a8c81d31d7c7cd80a701161e7401380e901de2e3c05f87e90fda1fac080806901ea044c70d800d0216409413788210cfa01d41d44113971e18f42d484a1055e3dba085c5a90f3a2e3c0138e1b001a22bc13782b702161d04014847108d6056a034c67700d1040600080ef017e1fa43ce8b8f01d2029c04595cf004e2bfc54081011dce01a45844101800203bc05f87ed1f3603a43af80a70832022c410867f0cfa19dc39781c300ea0ea493a93612f0a1aeca3d40ef800203a43af8f9b014e106404595cf164e03bc33f81c324ea2cd442a40f59c1629dc6ae8a7881df000407787430116573c01380f501d22c9c045914e81eb00441eb40ef80021e74013831901de1b5c24880e90e86022cae7801101fa0f5c5798e4515a903be3ce87070fd2229c75688a9032a14c45ee8bc081d300043a1808b2b9e009c07e8af11eca2c6a034c069197e003206ecb5311462dda053c0010116573c0088027014e2c6c06e8743000240c444340dd8002029c55680310f3a22d407780e92306037426c854b2d4e5cd439e8283001903be00080a718562ab2074c001014e2ab4018879d116a037426c97350fc24eba072cb272975029e000808b2b9e03940188b27014e03a45758d5b15d103a60728001014e00c4593808b2b9e009c07e914f01d2) (ReplayFast.packedGroup 6 0x17f408685750176026c34884b705e6245c0018484821b17f42b840c1808a01d4069810101ba022c08785f50e961d343a38049034a042c02c81690b1a02ec0f88024817f45a4113407580b20114171815b004e1d0c06085a900960a1c06980db02ba0b94028811f02b2022c13480ed0e22081405f828900ea0434b90809f0cea050a03ac0750b4205cc40f839880eb056406988a316a618f4130807504d607aa03aceaf032a031485880b100ea018c95889d2851349cc160846f02e6017c8e04287836e1d0c0ad8027018216a402581050002203c40a8287189e05ce75785a1057a05ca143c15b004e19d40db87430182012c087810500760b8c06e88251cca091a082c66f0dfe126484f84a5020909e60c680a504ed0306060808a8487091c90640c184860304022810102b6043c3a180ed0bfa09140db880f004e014413c828580020a0e09f87c884f342ec0f98498848705740ad810f0116071402880d304d203b42f980c110360b8c40380270e8616342b880b308fa49640ac97211d5e02c403a80bf04f2228c1214279a4b23abc0ac80d32162018c121860f0c7a1944130833c840b4d54721871108750306060808a838b0b9406d40c182fe01bc0228101100e205408780dd02161d343a59563071623c406083bb23cd03062fe88072ac603dc06d82f1018235da022c15d01b60b94028815b004e01148cb81fb06ce0f1c17183231e0a07143a18649029e0b0424586a30226037404580ed0b6a06dc37186fb0409011602c80db05ca01440ae8283011603b40ad8027078e0124142804504fe0b8c0878031241a06dc0008278808b043c172805101ba056c17882ef05c6009c06981b7241a00ec71a860f0c42187c505825b07f20112142c05905ca01441e38049050a161413f428580b2043c04585fd02d2206c4038ba48507012406d828300b209a4123827e8507036c0ae82e500a20f1c0ad82e500a20bc417782e3004e043c06e826901a606dc906803b1c6a188430f8a0b07be0fe46fc8045808a45a422f809f01a109fe037817f23f109e640788151c79056e341815a844f1f645f3813a840b421c01d41cf82d206f6382823a8353095c127800c82a70374505803a822b097cb2d80fc820f1f8412d40f182d20592076c0dd0e8e029a061c5911ab1003e028800f14b60634b548a54816b3abc0a98e1b1e71020e38c86aa801f014452d915f00a2296c16980b514c6034c13c8b6f29c60cec47f818914be1b8c0e7804101da00b452b8a550be6030c0418a6110fe003a041c0cb035a4bb46cd8e98801f02d40288a5b05a6298c5b78a5f29c61b8c0e7827911fe062402080c3112600b42878a55040a295c19d8bb90cde003c07681ff149e034c53080f1022a020c52840c38cde06a408380c2810701040418889091a04c622d800c822b17cc02881150cd619b40de81310b9906f62f980511296101448d8e450a7e119a08ac2ed28f902d61698051016a297411388552b161dc40de81150dce28c40168a5e844f02d445a8051067623fc0c482d900821c7c66e91af254a4bec1468454816b0b4c028871100622c9c11380b510a909ee52d915f00a109e64468050816b01440c687e1116a23fc0c482d9022e02d213bcb3901b60d1408942738e0a3abc11d403f8cde00fa136cd5d154d00be37f802e80a7065c02941a98f6e06a20a6c5c9029905462e4815084d3172430442658b9213c2130c5c909ed03f62f680fc84bf179c07e425b8bd203f2068c0d101f905060a080fc828f051c07e42578c6e03f2129c4ed01f9093e31980fc849b13bc07e424b89ce03f2124cd3901f9091e2af80fc848b00446f942438b822d92120c8450c5d038e0f2849281c3038c070423b805a118a017c11f005d08de09c82cc846b180c02c423182723f92116c713191106a603f81a8844f22d4253406b8a1a13ca00ec01d00d5046e382811a828b1c640a240ab8e1a02aa010c02109f9088e0308fdc84435494045421f9b7a06da03dc63d00f5077638281dc842719e49fc420f908e36ca105c7a51935080e33b891283ff1c6447740c38dfe030a0fed7130115047e1b5811e83ef125c05341f5acfe036a0f7c7650bb107ae33a86da83d319ec7f741e79a16036a0b6c00702d90756600805883a319bc27441cfa3b601420e6ccf5021d072626f806e838f1a6c08041c39db206e20e0d119011506f6b8b8050837758d401341b59dfa01620d9d567036d068ea08810e833b17bc07e41998fee1fcc1688094832b5c845cd419380222a048a4888681734494361885501720d3c51240018002445205bc001016d063e0008244831b000459a41898002195a0c1c0010d2905fe000868482f30004207415d80020572022c001008905be000913482db000461a4169800216520b0c0011711057e00082e882b70004875414b800244420a4c001048d04fe0008d22827b00049f7413980023ae209bc0012b4104ce0009526825b0004af14127800257d2092c00121e504660009458822b00047c9411380022922087c00115e1042e00089788203000455640fb8002171a06ec001161d036e0008a7e814f000458a4097800222e204ac0011175022e0008b1a80df0004569406980022d1a02cc001158101460008a6480930004515403b80022c1a013c00115f9005e0008b2c8017000400b8af11636)) (q (ReplayFast.packedGroup 6 0xc33889f70e76036439c4139835a065208bc06f1d2e043a04bc0f7012e063c04580a7036a517c087409781ee022c04b81b50bfa043a04bc0f70116029caca8097240606ea04bc193027203dc0b9809b0312063404b802d02fd025e338871903fe022c05388932b2a00440208051067600ec3bd86970372225c1ef810f012e05fc30a85c1022e06bc0a280630a52097612596ea822f115c1e58116832703dc05381390022026c0c48245005a064a122c0f7021e01bc0459595002201440da804b0aa617f42ba8303111508b6b84970e822f17040208116842b3d4c0dc41f184a6048a0f6c26f0f6a1cea01cc1ed043200e20ecccad0cee065c39c8253049a092c091800d271200620e4c2671ece076444a416784ce3d9c44a8781086104ae33b87af02cd03de038834314b606d4038834301360624095802d14ae16c4188818d02e602ac2a2870d14ce56542c885fd19c206ec07b8d8e815702ac03e80c2825701c41a18a5f039204ac2a241c980e20d0c52f81c9075605cc04d8189031a0cec16c81f10dc61b9c0dd8041026207fc11f89cb0fee06bc2a6806283e301c41a1827b03e1081639c82150496018a0f8d59529c507ae0988086839306d416980710686296c00891e714cd069e44a8d950ca106961fc83fb089105d6020871f254a0a3c12e409b80e223fc04d805082d73d4c037415b964e49b2032c76d035e0f2c032412b82b6296a00ac5c1008205d40ca812b001a00540b589ca832b03ac0bac5c11e0505ce3a1817302e905de70281b882e701c4007834301160b4c0b980d282eb06cc0ba8177036a1d0c1ce808a8327319c01d417780e20d0c0ba81b30e8606d41ce8a6682eb568c08741739eca043a0b3c2530e71039e3378cbe80e3036c47f818902ce29e4016885b03922c9c073854514ea01c40d98a4f06b616440c68419036a0044540876b25b21954b3e87830f0205dc218416781b6039c2a28a7502b7374c0da4117a5663c0a00acd430029039e06d88ff0312039c527882d0676063408b87430325045e0ff81310e3e098c02082d904ba06fc3fb854b0a9a2a043b580ab00c65e140d784530796345c53540e7831a062406d88ff02620cec38f804105b2045c0dd80e7254904c6131871f05b20acc11f87a50155039e020871f22c2152c05580e714f1045e53a942501b5039e07380da81871c7c16c807f0a9636b411f407181b623fc0c4818d0676030c16c871f04c622d408b8cdd23323df4038816724fd030e06d8a75284a036c47f8a81031a030c0d781ad0a8a06240208a4f067633840dd81ff0e32051403186b70dd629e45dc81308187036c53a80d3149e20b406180b3036a15549db40c394ea036c0c4833b1a9e3a642e080d50186072207bc04101ee106423e868308c2430c83d849109a214f427d86510cb212142ff8175034d056637686eb02250556066810e8287048c1d1409b86820122001c09b0292000a03acee300a1000e03a81b70006034c06e887f013600ec3328bcd00b102fe759806e81770a4c024409d821e034c02c85f30089026e0ad802700ea06dc0698743125e043c23e82d300b2043468f407582b6009c3a180bf0cde02740288075028607cc37f86a480eb056c06e80bf013a014403a81b9004e026c3a18f0d02aa02ec05341558cde1bec15286a28287056c02c80bf02861d0c013810d05a623643a1815508fa24ba0aacd8f00dd050e0ac810e80eb056c04e8051017e0164013810f0e860bd403a90bb03e605540a181598bfa022a0aac55311b201ba0a1c15b004e02fc337874300ea1bec351847d021a1f3c02c410d82d20414025409d80ea224c09b80bf02b60374001809b021a06e401386fb0cde050c087809d0c2a266c12386bc813b050c01388790139050e449805905a621e4037817f1de6154c44a87271039043604d82d3112604dc14d409b80ea056c0138893017e043409b874301ba050c1ef87010cde036c1f981b90d46230424493890135050e43c814302a705fc44c4143804e39b43ba909e821b02fc0ad80270e86074402887010cde0374080814301b6043436c414391261dd409dc137027e39b2086c207008503e6380866f0f4e086c16786df0fee12c435140bf817e224ca8b80010506022a05fc15b004e02fc06e8059007603e47828051021e022c06d88790216282c6f58f6707f20ec4659869081f30004060c0c1037102fe00080dd10f202fc449813f021902fe08980dd0076036c1068d5501f200ec08986ed014e1b8c06d815307f20fec1ef805901ba21e4087810b017e014404585fd02760f0c6f8413b90f21a446f583b0817f10640dc80dd112601640ad802702161d0c18083c705ea02fc0a1809f064e07ec3f28df902763bac04581990e9615340318155028209f4115414386ce45a45b940bf83720bd41e3815b004e31f419180bf05821b2446040f981ba000443c80f8821b111406d40f996da036a060ce8101b5026e37d866f013608b407c86751da502ee85480da813719bc3808fa2808b09140804003808a030402c800300a206dc08781010fba022a001c00300eb03b4045400382b6009c03a816900b2043c40d88070e86000c33786fb0d4611f4086808a800703040db80dd0076282c06081b702b60c0403a816900b20114080810f00920374085808b07d20f8c40d88070e96) (q (ReplayFast.packedGroup 6 0x2bac6358a3e80870054aca8e212b2a097a00ac043011601440db810f00b200543ee8100802b0164087808b00a2006c00a804d00fe048e001839c80ff0b64087808b0e2619c43ae80db05ca03f403f817f02a6076c01ec3df0eea00f207ec6150bfa069a03fc75d0ce2091c03283ab27120c1c07e81d30a221aaa032c2470136050c6e3824f0352084409187a108e50136087808b0bfa049a00ac2d90e2616a4025816906e2098c8d78041037e089403f8015091a0a7a021c6d12b2a01340218aeb14b621545518af3156e078c53a4043809a565442a85b717be29545618abb14de0fa40218b430d622fda026d5950d0201341958203041e3344579801b2b2a2d0c1ef885505b21c4c0b48371047e04c4032807f0332153400a420f80361c4caca86710eba083c42a403d8136455439d8739040a025c1378253079600f2107c2d902d208fc0988e3884075654710414381360674126825305fa050a026c2032b2a2bac546958b009a29d2101d5950406083c7108ac2841f441c55d958b009a29ba101ca87220e2a620d2c74302ed05ee0bd81a482bf49f46228e1b0112057a0cdc00704a9038e071819a83bf1ce426c81a4809b3a04358820e803319dc0ef86e10406084c9f1812300310046008804c855b00445e842678022099a155c0111a05059e0088166839300440e440bf802202fa0d3c011034d0aa60088c7482a700440a9422f802208ba153c0111d8909560088254854b00446ab42a3802237aa120c01104810a860088976853b00441504237802208da14dc011092905860088160853300442ae42978022111214ac0111ce50a4e008924685170044912423b80224032119c011230908c60088230845b00447b3421780222072100c011186d07ae008891083c3004464941db802222520d9c011112d069600885ca8337004444c41778022221a0bac09b07462f9c09181a904a60672095c1a90339015e065840b00ad040e3b88a4a81b304ac2fb400987d2002205ec73b0c621fd415182da81571d0c0ed8032807b0064006402595fe51946ec401b80220094013808b0036029c3a7805928ca35f40874037802e24da012c071004a2ae400d8b4d157d0096012807105150096038802500362d348838aee804b006c0e082208043060cac5401b80e200dc0458059021e17f40288045006e016400d804b0062004401b805100b2006c0b4804b038a1064045810f0bfa009c3e39465036e008401d951701b60094089871f05b204c40ba804104c60dc411f91af0fee08b410b978526c2036412a4025802218b2010c0110116043c2fe9465082e000c443401b8116043c2fe8051004e02ac01d801b01a6001c45a85550006343c0248de3022605d40f5401b815600ec20c808b021e17f4028802702161f1ca8b81b7004a044c38f82d901b6006c024813102ea01041318371047e46bc3fb92a5042e5e149b0853d1f2e54e200dc027021e519405e801b0022022c08785fd1be20f041478021004d0096008865f0bfa315c0f086e909060a3c1a3833311a6242c4928e1521ae08cc01283ed033600f2055c0110116043c2fe805128ca02ac003892702ed02ae008808b021e17f402894650206044c06d80ab0092069413f40ab82ea02aa081c0110832022c08785fd004e51940f0813701b60b9414783070782040c0d2c41704a9040e00881b70116043c085817f00de154c49f904d034a226201bc07128ca080455c81030366012c0b48ac3156e1c1411d8417048e00dc55e4201851651941008103052316dc1ac420190a6040c0b4804b0b6e06f40168af315ea080451f41db8f3607620bac2d906e205d2010c1db0ab200842b9428f802232ca146c6e71325026e0a08f9b0135078e2b5838682ef000c0bb4103a8ca215206bc20f0371007e0098168803702f468785fb0bfe15dc69481e3003e006c06b810285175aa45744289a13606e2143c0491dc6028e33b80a30e1a129412b8cfc809b435c3288655045e0134218428380e2051a140c16910a9051612381a9028909f60b4827b85a609ec53e8c79145109ee0b482d319cd051e0b4888c8147091c0f486770146032c4ed92f9049a06720a2c14504b6051c0064279977e2bba0dec1bd103e4fea13bc7e301121692128c6710f5a074439d8251260d09b6132834917bd03e61bf80f913c509ae3cd82a884cb29bc2db8a7484c309b455240938bf6024a12fca3918d62aea122c5f30c2a333c32a841f10a907fe3778a3e839f1bbc51c41bbad5209e4892413b827606da0dac04b048e073a0d9cd2d157506560c0958a83275a748b48f9881fb092c07e809b8136051c49c418f802e562a0c6c2650e8106260bf82810692216a0c0c277167604020b9c18121690516129825e827319bc37f84a5100501d603a8048825325ec2cf40f784961cfa061c3c7025632b4091800d028e37e204dc141012e402c068407180e2091204bc24d0cfa1ce2043c67b1c9901c60c4818d012e0b6407b805102e6026c038833b01561c7c0988263010e04e4087823f235e1fdcb8482172f0a22d4061854d03665654045801526c20364001928f03690366757873d187606e42bd824d2e4204a467140158e3e07fc03181af0029025e07b805102e6026c0c4818d014e0044aca808b012e06dc06981b50bf2043c1228259004e04e488488870372) (ReplayFast.packedGroup 6 0x1bfc121809d1691031e039801517ee060c051802d0101028e41395592b1616cc0ea8b4d0b5a2b2a04ec02d0145026600486ff125e33fc3524097801219bc4424073802a01cc08e81bd0101021e01980ef17f901ce08e80310a16005420b97650102011e3378705094a039c60e85910b8203ac2d2860f2ab239aca35401b8666234200ac0150036011c5848b1703fa31fa032cc270011011e040801b802a110c00a80250036209c30080868047011c577401b8012209c00a811f031d005600a801b05a604b200ac01b15e6008c00a8a2d03162aba00ac009023e006c00a402380360024584802503fa008c2c58a4b05a604d2011cb09004a07f44208afe803702045fb80730046002400d80d3010e047c0324087904e006c07a80d280cb1bbc51a8a37075e019203cc83b001101ce03c8025010e1bbc512807315d5021e00480230b16009451f8073142101e6012882702d2215a012c0130011008e00d8007004600cc0698aeb0bea0a92011c01b000e00cc0698bf70dce009200dc07900362c2458f964105a6002400d8b1f00f2008c0968c832a8608da041c0090eba19c404b8f0d104a09240f9911c8037285c03c88270036264c3778087147228dc0418a34810f002401180a50101020e6e58a3e8037209c548801b154d01e60188b0900f2148458b4079804600c40048b090b16292c377822080eb183c0ed4071801207e404140698132291a018c009104e00c2028c009048e018c30681ef217a096c25a84c72c5100f630383b7018d008e00a803d0a16008c5808aa5151e0ebc5748aa505260ab2011d465004651940288abb1c422baa028c28d002900f601e8ab90012519442a85bb0026288a01ed46500465194146885500122aec2dd8013144900c600f8854804734b45854015a8ca005200dc3af15d6061c6114015961234b457f400f860200260388023021e008c00481b701a600540808051181e022a004c023002a0404028808b001e1ab4aca80db00361a0c004400f807a003c018808b013a00560388014808b0964013401580f2034c00a8023011656540878075008a006c03c87ad00d2427c08c406980f201143d6801b0cde034c011806902fa183c37f909f0dae03f4037407581da3d92022c1490089013e7a38086808b006c341802300f2034c00a80a700a2022caca810f0bea01d4022804b02fe01bc02c85550116043c2fa810b1ca65e1c70887550eae013c48c8461090901d604580152b2a0352022c07901a6008c02c810f00ea008c045805900d201e4069810f003656540d8823900890356076817680d301e40698023011601a4087409181aa41d2043c0e10d8901e609b80150046043c0db80a700a2042c045805900f205fc06d8091039101e6aca8015004601e4092810f0116016401e801b036e035c1d58087213e04e46a884011e710066682801881af17f406340798046043c04580590bfa00540db80a700a2106403c817f0096036c13f828f02ce195203cc03d0036008c0db80db00f200b40458051002a06dc38080590cde043c84f84a503d22fbc5a8821b050e1f0434f80cd00fa3dc468682af2d220672043c0ed073901e638080150eea021c75787010eea01e47e490650ace081c06b40bf9d2e01ba01ec0230116042c0288015014e06dc087803b2a2e016406d8091045a099c15183ec804701c4aca8681007a565401180b783fa02da011c03100e200f400a8b172b2a00b4011403d807a0a0a05acf6502ee17e455b403d807a00c4aca807100361a0403fc6ff0932427c25285c119f21edc5a9906a807b01c409880712b2a0a04018801b0b2200f400a959510aa562c0d1847f00fe091a01ec071007a00c2048c23b05360a3c19940458ce207b420180b516a622bc15e89f6806301c400a959504f201c4aca8855002a56542db8edd157d005603880310232011400d9415002901160a48031802a001c022808b006204f4001828b001d01961158064808b02440188015001e034c02283bb0456303c55b404597be3bba018c015001e006caca8031008a01bc069817f017e1e8c2cc80fd8922012c7c340bf81a6001c06e81c50076199405f40f981fa03e40ff40fd9576441c57540f9a20e01960e78bf6806300c400a404d893a3eca022d595002a00c43404043843634ea00ac13700ca022c028810f008617d4022804300ca016400a801b2b2a03f402680f881fb019402c8043021e06dc045801b002a1becaca82d901f21d7408680fc81f3022c00182aa80d317d4093404380ca043c028808b00b217f402280650116043c02c81b700360054021804d0245010e045810f00b2006c021812280cb01a407c8a5b15e62a8c0328e01156d04c6aca868080d3005400d959501f200f41c28a8d00d219bc42a85a902d2427c25288c11282041465c938910463fe43b6403d8036565401e40f981f204aeb548ac281f3005400d80651dde012c03fd46b213e1dd40664065802a56540da8854809b0dfc4d990b8807b00f442a40438f361d740ec80f9217100f6025816903d2126200ac01b2b2a00541c28043011601440db810f00b217f40228059021e022c09181b90eba19c4087808b0bfa0194026806f02a600f474b40658aaa18540ed877503bd0136123809b009a0f2c9c4820504961e84095404d848e01940a182d10351010eaca80150086)))) (q (q (ReplayFast.packedGroup 6 0x2209cccd7001104d6324800882631f94004412d85820022093c14f001104962c2800882472dcc004412183de002208dc31b001104567218008821b3054004410796920022081cf0d001103ee0e8800881ef453400440f582960022079c6b3001103be79b8008801f003c1e240e7a1620022070cb410011037e114800881ab54bc00440cfa4ea0022064d277001103167828008817b37e400440b19c760022057cc7d001102b6064800881530c54004409f8642002204ac3290011023e1918008811b0bd40044087878e002203cc313001101de0fd800880eb07cc004407183f20022035c3650011019e1b5800880bb0d9c00440378012003401982f5004a209c02181948067519401280330cc2019c0198005004a198457f94651a5a06f45844033a8ca001400380d3006602d200fc03328ca02d2002c037004a00145798b1f155e254c5404005801a0014012801e808f0024123809505ea19c404d94c7017a067c0d487350339010e004836b03f202a403c404194721bbc55d40378012001408f80251676285c0048025000a047c59d811d001200dc002811f004a2cec0208a9d147229bc37783e9008e2aea020c009006e0094002811f1676209c0209559073a2f7c1328a3f07d21bbc0238aea8083002408f87431c42041451f86ef15d500de0048005004a047c59d8bf6803f002404a811f05ea007c3ae8671006e026c02d80bd049203143c28938803f002404a8711023e0bd400f881f0ce619d436480d1044602c4a4392ed2e4249d42f1806b020d007e00487111182221493a80630282032404f9486800b0094002801f15fe039c081401f800a009400f821f1601007e01280051676007caac8705004a16445ef8b2704ca09cc25283e919ee20140e5401f804a5194046401581c228ea002c01528ca009400280250086007c02e8041005a01c45518ac90a8629d2038cb2728ca22341228a9f065a29b202ecae90c2a0ab2020d4650dce010489d4043804a519402e8bdb164e09b42db8ae9005a0d62020c26d0521005600a8af3004a2b0c33096a8806f002404d8076802b51940128015000b2c040678004802b002438f836b00820b540128095001a0bd4038801f002a00dc021883d04ea046c7204037a8ca00dc12a40158012003404d80770012003404d82f5049200543ec8be71bf230f420a819d03221cd439b824d0e6201d4102401f804a2a7455b801f14de00b49d981ea80e3009402e807102c901de1388dc70cfe49d43af80f680e351942db81b504da03ca02ec02528ca37ba01bd4790dce5a4a00ac009001a49d42a6800d0b22026c3af824b0fe606743ba860f25b1004e0048247078e0bd40ba400d802a004c0568013002a2cec004811f002a004c0068055002a004c1368164801b0054009866128ca00340698007010d007e55d86e71571004e00a801f001a005401a812301aa004c00480d304720172009c015006a56c400680d3024603542fc82d302d233840cd8d20801b00540098b3b002a004c0568009023e00540098661001a00dc07794bb00ab07dc0f386f10c7500de0168009023e0034018c037067100be37593da80270054009801f804a406a009c009005e0484004800d0026007c13d402f801a082400a833b0b2200d4091806d005e00240fc871900ba02bc114881f0ce250d42468e5b00e2142428a80cd022900be1f7834f1e5d003600a800d019e00bc00a8b3b015a00b406f400d8012023c004802f00e600c400a833b002603ec02a879b0019015600a806d024603542fe807c801b1c1c0068055093e247202ac00905b21c1c62482290cee01dc8018c8f097608f43fb832908223e6a006c00905b21c1c62482290cee01cca0e804305aa07744f3800d00c606ac6068055093e1cec24787eb09ad015626a87eb00a901d668e80088063002400a8075006101f6a32825480eb002400a8035024600bc0398d41067601dc75787070b22129420b807d1042316465f8c1d0eea33b403a81251a1901f6004801501aa105c252812300e60cec03b80f500fa04340c88125830a31ec08dc3ab187101f600482d900fa082c9b59339286a576c11e811a81eb3abc07a8d0c82472a041a78a2c81eb105c252803301ea0434ba88256821b32e460240f5882e00ccba8824e80ef002410c8076814b292c1b18a2c805f00bc05240ef83ea0d240e340df831208c2052c0150cc2037c0048015015a029459d40df802a09b4130834914f2037c53b40e7955e0d7c52540e1946e28fc3f88a38817b1c4405e402f801200bc5848015004a28b41b18a4b0b162bfc37382d303fa538a06aca6f069e286a047c031002900d601a8008805f002400a8031001200bc2c580250012209c05c406d94ea0d3c510405b8e223cd2018c013203500be00f8008802b00c4abf801501aa00bc03f8146805f00c458f8015005e2a04874957f213e1dd414b402f8062023c00a80d500622c7c54c8591158600bc557805b15aa595c84f402f801200c406a8015158601cc0178a4b00da28b206ac031158651947108af2818f0944004407380121bec33780ae806301cc06a8015018e00c403f808081af002406986ff0cde1eb40f78f57260e1b5c4f384a3093e0632018c07301aa005406380730062164484f87752ab208245ef8de7038503562118009018e047c040409d8012) (q (ReplayFast.packedGroup 6 0x133c031811102e100864128eaf00ea050c04f848d01bd00762aa82a68017005c338800a8033321c08186710d522d5c23480890b3d005e00180050012001c008c0d3008a043a007c0870ce2017409a812d024e3abc272804c8017001403580f4800f000c0048005007606dc3bd9517021e033400280090006043c01d81b70ef6002c00380be80170004004800501da00aa003c003000a00040998247007606dc3bd8007001600540d48145004601440b1801d03e20672005c0050181001e0028001048e04cc0db803b00ba001c00a812d0352008a003c00500060a2406d400380020014053400180120014000810100b20b4c087800b0bfa003a000c0050002001c337800301a61e8c9fd8599023201bc0bf80fc800700140048059021e17f416987c7036e000c0378ef302fe012c2a9829d04823a0c049822e8007001400481b700b20044ba880050002001c03986fb012e1d0c001837f0f3609ac00b89e68023000400380730df6041c12140078012001400c800500620164010855505a600040088007124e05bc0b081b8802300140048031009605fc087811900de106406d8059004217e42aa87c7036e255c0b983f923f20042010c009000a0064002805901b60084024827f00630024002800100b2043c2fe82d3082e0952010c005001200043828059021e17f40698137036e0b4c02e8035007e0084037817f0096154c6bb8583016612440188087012a1b740df88028063001410a80da8043170412384a50251000600480050002034c003800305a602d2009c2d300b2155410b400f800605da000c005001e040400981b72a2e043c00586150002076a007c0050012004c0db9517001e00040aa400f801e004c00280090eba19c402c85f905a61c4446080310242075c08180d508fa05a484c401d819e02f40a0916901ce018a009c005002600cc0db4013800a00743ba8013036e00240028116803b020c00740138012001400781b72a2e091c009801d00420a12009c005036e00740098032803b00140db801d0067000c017c10f005700140048025873a016200ec005037206dc06d8e81001e1dd4041400f800a002400780198202043ca328059001617f412a400f8012003400280190832009c0db810f0bea185400e838300b20e740f2822b0eb6003c0ab8232803b006400281b7021e00eca8b8009019a00140dc86150f1e00140138009001a038a00cc005001206dc087801d00b217f400280250136004c091801900dd009603e8008803b001401d81b72a2e06e406d8005021e01641f98ca9054606cc3c883b1000a002401381e5000a0024006802728ca00f41da82c8801b001408540098116001600680050056002400e8b1703821bdc0b48a4b018a4e84446401d800a0024516803300120094002800d124e2c7c00e8169018a02941698c80803b00240029465016d0026002800920360202004c025000a0034046801d005e01c407d80b1241a144c23680cf01c200e435a8008805f00bc00e800502d2010c020806b006d010e012800d011a015c06580871f3a05f2017c827000a00340178169018a449201cc00d00e2009407d80b10a260384046813900561b8c01c811a8083556402a802a805f0074002827c803b209c006801d018a001464e401d803a00140b486a0803b0034195800502d2209c01785f904aa17e42aa8827004a0014006838302da556403686150caa024c2c6822b003a3a52017c00d004a209c055802f02ed00de0068087000a0234057808f22d2051a017c005001a0cac0b488270bfa01b442a4025805e00ac002800d004a28b458486ef14960314019caaf11862b0a012c00502d21a840178025000a0202018c67300b500be015936f28ca00140b480b8805b3abc08a402b800a03c2012c005001a031480d40238ce2092c3b1825d13d6067426e80d080431d7433894c7027a026c02381450352067428380ce803f018403b80c880330f7c10040178cee021c0298197003100561ff826f02610016006808d000a005458b801f0382005c37b802b1495007e00a8220802f001400f801680370a5400d401f823e00bc034401b8036369a00ac827002a02d401180210062007a011c015104e02d400f80210e860412010c015104e02d40028021004a008c0168055014500b60028021164e34f411a4021803e00940028827005a2cec0104015904e005401981768057019c09c4015801a007c046802b048619bc002802501a605e49c180370dc61bdc07b8014806f003400f808d0056090c0724033801a007c046802b048600c600280250e8603ec0d0402b904e00ac0bb800501a651e49c1815b28f200149c186f1004a034c0bc882700622cec7a84031805a007a015c005001a007c0158031048e03ac86f4031804a001459380a300aa2c8a015c74301b2545200fc025000a007c0d0811f003e2c9c00280172975007e0158827004a2cecac5801f000a00940158827039a01045f685b7037500ae08f801f804a0014015800d006600c40af801e806300140184033800a005c0698937067100160028af3004a0034046803300862cec0954005801a0094046803300862cec08e8005006601fc0068033011a00940218b3b01f200da004c1930011051e11380088287496400440c38186002201fc03f001102e605c8008827b320c004411f823e) (ReplayFast.packedGroup 4 0x136400783b080370014004800702020a5402c4019800a0024001800d022600ec0ac800703021d543ab805901b6006c0804017800a003401d80db041a001c080814907ca4824362804f0a0100560048005001619c402c82d300ca1d0c00880138556034a008c0050006001c0a4803b036e04fc3bd81b2801f00242fc855502f61742005c0010012001400180110265001e002803b000e002c00b81490006001406d80dd0eee1994069800f000a03140ae8012801f044c0ac920880170014003803b0016005c007800501a6036c037810f01760004069805d00320234043810d0806005409a812d003e023c05082dd00be114c0d6814c80330014004810f05a6036c0dc815d016a0014006800300120b4c14c80590bf21d5c3aa801d0cd204bc154400f800a005c01d800b0226052400380050042034c134800f00320122010c671010e100c79c802c8033002400280db01a6016416981b902ba02d4001800d00120d2c0698671041a1d0c3ab8755003a19a4333812f00323abc6438103009a13642e840198ce201d40a186a5098e12d40488276801f034c02e85c1001e00643b191b90eca037c0d780ad01aa05c4084815102050066000800f0b82017433880d30042208c08180ef00f60064244804d093a139431f854f00ee02a403c827702a2))) (q (ReplayFast.packedGroup 3 0x1648fc804900ba04b43b180988023001c0028009001a030c3a18025021d003e003800d010e023400588d9241a049409a8084801b001c00680d70015003600280db036e06e40878f9f000a043c06d81b70372001c002800b013a05aa005c0050006002401380590542043a003c001000a002402c82d3001603b40098003000a00ec06e8777000e04ea005c0050012016416980150022034c2fc8177000a00340048003001619c400380e9005203cc008802d00de034c08081130586060401d815900b2036c3a187570eaa00642d7801b0592003c00b858d01fe369a007c0050006002c338805900761dd43be877f0e72) (q (ReplayFast.packedGroup 2 0xbc0db4007800e001406e4001800e0024000800501d9001e0048007000a002c00680d305a601642fc81a5018d003600280db001a06dc0078101000a01bc0f0810e801b001c0028009036e003c006808d0016090c46c80f304e2016410e82391c81003e0038005001a02340058677001e01bc06d80110c4a) (ReplayFast.packedGroup 0 0x1c0048003000a000416993d500b100060698001000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476684 : (runProg 6 (evenMask 217) (s2476684,get4 s2476684 0) p2476684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  intro h64 h91 h100 h106 h112 h122 h123 h125 h126 h181
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2476684 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2915 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z4007,Z895,Z895⟩,Z1563,Z2343⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3123 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),(R (R Z4075 u91 91) u126 126),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1701,Z2537⟩,⟨⟨(R Z550 u140 140),Z3489,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1269,Z4152,Z1269,Z1269⟩,(R u6 Z1924 6),Z2677⟩,⟨⟨(R u7 Z706 7),Z3937,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1426 u91 91),Z2188,Z2814⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z948 u91 91),(R Z4024 u112 112),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1599,Z2392⟩,⟨⟨(R u65 Z399 65),Z3246,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),Z4093,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1777 100),Z2586⟩,⟨⟨Z574,Z3670,Z574,Z574⟩,(R Z1317 u122 122),(R u7 Z1973 7),(R u100 Z2693 100)⟩,⟨⟨Z752,(R Z3957 u106 106),Z752,Z752⟩,(R Z1476 u125 125),(R Z2219 u123 123),Z2836⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u57 Z3003 57),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z982,Z4041,Z982,Z982⟩,Z1625,(R Z2429 u112 112)⟩,⟨⟨Z442,Z3317,Z442,Z442⟩,⟨Z1178,(R Z4120 u106 106),Z1178,Z1178⟩,(R u100 Z1836 100),(R Z2617 u179 179)⟩,⟨⟨Z616,Z3898,Z616,Z616⟩,Z1378,Z2025,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z824 65),Z3973,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R u100 Z2258 100),Z2856⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3097,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z4058,Z1032,Z1032⟩,(R u1 Z1644 1),(R u57 Z2493 57)⟩,⟨⟨Z490,Z3380,Z490,Z490⟩,⟨Z1215,Z4136,Z1215,Z1215⟩,Z1881,(R Z2646 u123 123)⟩,⟨⟨(R u70 Z667 70),Z3921,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,(R u121 Z2104 121),Z2783⟩,⟨⟨Z860,Z3989,Z860,Z860⟩,Z1535,Z2315,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2919 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,(R Z4011 u126 126),Z902,Z902⟩,Z1575,(R (R (R Z2376 u106 106) u112 112) u126 126)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3180 u64 64) u190 190),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z4080,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1722 100),(R Z2562 u178 178)⟩,⟨⟨Z554,Z3545,Z554,Z554⟩,⟨(R Z1292 u154 154),(R Z4156 u126 126),(R Z1292 u154 154),(R Z1292 u154 154)⟩,(R u70 Z1941 70),(R u100 Z2681 100)⟩,⟨⟨(R u71 Z721 71),Z3943,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u157 157),(R Z2195 u171 171),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2948 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,Z4028,Z952,Z952⟩,(R (R Z1611 u64 64) u160 160),Z2396⟩,⟨⟨(R u65 Z408 65),(R (R Z3259 u123 123) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1146 71),Z4097,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1784,(R Z2592 u122 122)⟩,⟨⟨Z578,Z3696,Z578,Z578⟩,(R Z1321 u122 122),(R u71 Z1991 71),Z2729⟩,⟨⟨Z761,Z3961,Z761,Z761⟩,(R Z1480 u125 125),Z2223,Z2840⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3013 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z988,Z4045,Z988,Z988⟩,Z1629,(R Z2433 u112 112)⟩,⟨⟨Z459,Z3321,Z459,Z459⟩,⟨Z1191,(R Z4124 u112 112),Z1191,Z1191⟩,(R u100 Z1840 100),Z2623⟩,⟨⟨Z625,Z3906,Z625,Z625⟩,Z1382,Z2040,Z2758⟩,⟨⟨(R u65 Z832 65),Z3977,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1509,Z2276,Z2860⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3101 u122 122) u123 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1039,Z4062,Z1039,Z1039⟩,(R u65 Z1670 65),(R u57 Z2503 57)⟩,⟨⟨Z504,Z3386,Z504,Z504⟩,⟨(R u57 Z1225 57),(R Z4140 u112 112),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1889,Z2651⟩,⟨⟨(R u70 Z674 70),Z3925,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1414,(R Z2112 u106 106),Z2792⟩,⟨⟨Z872,Z3995,Z872,Z872⟩,Z1541,(R Z2325 u125 125),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2923 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z4015,Z913,Z913⟩,(R Z1583 u91 91),Z2383⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3184 u64 64) u190 190),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z4084,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,(R Z2567 u178 178)⟩,⟨⟨Z558,Z3610,Z558,Z558⟩,⟨Z1297,(R Z4160 u126 126),Z1297,Z1297⟩,(R u70 Z1949 70),(R u100 Z2685 100)⟩,⟨⟨(R u71 Z729 71),Z3947,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1459,Z2200,Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2952 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z974 u148 148),Z4032,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1616,Z2404⟩,⟨⟨Z417,Z3295,Z417,Z417⟩,⟨(R u71 Z1153 71),Z4101,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1826 100),Z2601⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,(R Z1344 u155 155),(R u71 Z1999 71),Z2736⟩,⟨⟨(R Z787 u112 112),Z3965,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1486,Z2229,Z2845⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3073 u64 64) u188 188),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z995,Z4049,Z995,Z995⟩,Z1633,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z472 u106 106),Z3352,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1198,Z4128,Z1198,Z1198⟩,(R u100 Z1848 100),Z2633⟩,⟨⟨(R Z631 u69 69),Z3911,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1386,Z2064,Z2765⟩,⟨⟨Z840,Z3981,Z840,Z840⟩,Z1518,(R Z2301 u173 173),(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u57 Z3106 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,(R Z4067 u91 91),Z1048,Z1048⟩,(R u65 Z1679 65),(R u121 Z2519 121)⟩,⟨⟨(R Z524 u91 91),Z3417,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 Z1232 57),(R Z4144 u112 112),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1900 u69 69),Z2658⟩,⟨⟨Z682,Z3929,Z682,Z682⟩,Z1418,(R Z2138 u170 170),(R Z2804 u126 126)⟩,⟨⟨Z878,(R Z3999 u112 112),Z878,Z878⟩,Z1546,Z2329,Z2903⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2927 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z4019,Z928,Z928⟩,Z1587,Z2387⟩,⟨⟨(R u1 Z373 1),(R (R Z3234 u64 64) u191 191),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),(R Z4088 u126 126),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1769 u36 36),Z2573⟩,⟨⟨Z564,Z3641,Z564,Z564⟩,⟨Z1307,Z4164,Z1307,Z1307⟩,Z1958,(R u100 Z2689 100)⟩,⟨⟨Z739,Z3951,Z739,Z739⟩,Z1466,Z2209,Z2832⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2956 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,(R Z4037 u106 106),Z978,Z978⟩,Z1621,Z2422⟩,⟨⟨Z433,(R (R Z3311 u112 112) u126 126),Z433,Z433⟩,⟨Z1163,(R Z4116 u106 106),Z1163,Z1163⟩,(R u100 Z1830 100),Z2610⟩,⟨⟨Z609,Z3866,Z609,Z609⟩,(R Z1348 u155 155),(R u71 Z2004 71),(R Z2747 u125 125)⟩,⟨⟨Z792,Z3969,Z792,Z792⟩,Z1492,Z2236,Z2850⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3077 u64 64) u188 188),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,Z4054,Z1001,Z1001⟩,Z1637,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z478,Z3373,Z478,Z478⟩,⟨Z1207,(R Z4132 u112 112),Z1207,Z1207⟩,Z1852,(R Z2642 u123 123)⟩,⟨⟨(R u6 Z644 6),(R Z3917 u106 106),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1390,(R u57 Z2074 57),Z2770⟩,⟨⟨Z852,(R Z3985 u91 91),Z852,Z852⟩,(R Z1531 u126 126),Z2307,Z2886⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z3116 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1055 u69 69),(R Z4071 u91 91),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1685 65),(R u121 Z2528 121)⟩,⟨⟨Z528,Z3469,Z528,Z528⟩,⟨(R u121 Z1252 121),Z4148,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1905,(R Z2673 u36 36)⟩,⟨⟨(R u7 Z695 7),Z3933,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1422 u91 91),(R Z2142 u170 170),Z2808⟩,⟨⟨Z886,Z4003,Z886,Z886⟩,Z1552,Z2335,Z2909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2916 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z4008,Z896,Z896⟩,Z1564,Z2345⟩,⟨⟨Z315,(R u57 Z3124 57),Z315,Z315⟩,⟨(R u70 Z1091 70),(R Z4076 u91 91),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1710,Z2541⟩,⟨⟨(R Z551 u140 140),Z3491,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1281,Z4153,Z1281,Z1281⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨(R u71 Z714 71),Z3938,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,(R Z2191 u171 171),Z2815⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z2944 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z949 u91 91),Z4025,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1608 u160 160),Z2393⟩,⟨⟨(R u65 Z402 65),Z3247,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1139 71),(R Z4094 u112 112),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1778 100),(R Z2588 u122 122)⟩,⟨⟨Z575,Z3689,Z575,Z575⟩,(R Z1318 u122 122),(R u7 Z1976 7),Z2695⟩,⟨⟨Z755,(R Z3958 u106 106),Z755,Z755⟩,(R Z1477 u125 125),(R Z2220 u123 123),Z2837⟩⟩,⟨⟨⟨Z188,(R u57 Z3010 57),Z188,Z188⟩,⟨Z983,Z4042,Z983,Z983⟩,Z1626,(R Z2430 u112 112)⟩,⟨⟨Z448,Z3318,Z448,Z448⟩,⟨Z1181,(R (R Z4121 u106 106) u126 126),Z1181,Z1181⟩,(R u100 Z1837 100),(R Z2618 u179 179)⟩,⟨⟨Z618,Z3900,Z618,Z618⟩,Z1379,(R Z2033 u36 36),Z2753⟩,⟨⟨(R u65 Z826 65),Z3974,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,Z2259,Z2857⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3098,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1034,Z4059,Z1034,Z1034⟩,(R u1 Z1647 1),(R u57 Z2497 57)⟩,⟨⟨Z493,Z3382,Z493,Z493⟩,⟨Z1216,Z4137,Z1216,Z1216⟩,Z1883,Z2647⟩,⟨⟨(R u70 Z668 70),Z3922,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R u121 Z2106 121),Z2785⟩,⟨⟨Z863,Z3990,Z863,Z863⟩,Z1538,Z2317,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2920 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,(R Z4012 u126 126),Z905,Z905⟩,Z1576,(R (R (R Z2378 u106 106) u112 112) u126 126)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3181 u64 64) u190 190),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z4081,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,(R Z2563 u178 178)⟩,⟨⟨Z555,Z3546,Z555,Z555⟩,⟨(R Z1293 u154 154),Z4157,(R Z1293 u154 154),(R Z1293 u154 154)⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨(R u71 Z723 71),Z3944,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1455,(R Z2196 u171 171),Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2949 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z4029,Z958,Z958⟩,(R (R Z1612 u64 64) u160 160),Z2398⟩,⟨⟨(R u65 Z409 65),(R (R Z3260 u123 123) u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1148 71),Z4098,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1786,(R Z2593 u122 122)⟩,⟨⟨Z579,Z3756,Z579,Z579⟩,Z1327,(R u71 Z1993 71),Z2730⟩,⟨⟨Z768,Z3962,Z768,Z768⟩,Z1481,Z2224,Z2841⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3014 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,(R Z4046 u126 126),Z990,Z990⟩,Z1630,Z2439⟩,⟨⟨Z468,Z3327,Z468,Z468⟩,⟨Z1193,Z4125,Z1193,Z1193⟩,(R u100 Z1841 100),Z2626⟩,⟨⟨(R Z627 u69 69),Z3907,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1383,(R u100 Z2043 100),Z2761⟩,⟨⟨(R u65 Z834 65),Z3978,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1510,(R Z2297 u173 173),Z2862⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3102 u122 122) u123 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,(R Z4063 u91 91),Z1041,Z1041⟩,(R u65 Z1673 65),(R u57 Z2505 57)⟩,⟨⟨Z507,Z3388,Z507,Z507⟩,⟨(R u57 Z1226 57),(R Z4141 u112 112),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1890,Z2652⟩,⟨⟨(R u70 Z676 70),Z3926,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,Z2121,(R Z2800 u126 126)⟩,⟨⟨Z873,Z3996,Z873,Z873⟩,Z1543,(R Z2326 u125 125),Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2924 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z4016,Z916,Z916⟩,Z1584,Z2384⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3211,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z4085,Z1105,Z1105⟩,Z1760,Z2568⟩,⟨⟨Z560,Z3613,Z560,Z560⟩,⟨Z1300,Z4161,Z1300,Z1300⟩,(R u70 Z1950 70),Z2686⟩,⟨⟨(R u71 Z730 71),Z3948,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1460,Z2201,Z2829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2953 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u148 148),(R Z4033 u91 91),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1617,Z2419⟩,⟨⟨Z421,Z3297,Z421,Z421⟩,⟨(R u71 Z1155 71),(R Z4113 u106 106),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1827 100),Z2604⟩,⟨⟨(R Z601 u5 5),Z3824,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1345 u155 155),(R u71 Z2000 71),Z2738⟩,⟨⟨(R Z789 u112 112),Z3966,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1488,Z2230,Z2846⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3074 u64 64) u188 188),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z4050,Z998,Z998⟩,Z1634,(R Z2457 u176 176)⟩,⟨⟨(R Z473 u106 106),Z3353,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1200,Z4129,Z1200,Z1200⟩,(R u100 Z1849 100),Z2636⟩,⟨⟨(R Z632 u69 69),Z3912,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1387,(R u57 Z2067 57),Z2766⟩,⟨⟨Z845,Z3982,Z845,Z845⟩,Z1519,Z2303,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u57 Z3110 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),(R Z4068 u91 91),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1681 65),(R u121 Z2522 121)⟩,⟨⟨(R Z525 u91 91),Z3427,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1237,(R (R Z4145 u112 112) u126 126),Z1237,Z1237⟩,(R Z1901 u69 69),Z2660⟩,⟨⟨Z686,Z3930,Z686,Z686⟩,Z1419,(R Z2139 u170 170),(R Z2805 u126 126)⟩,⟨⟨Z880,(R Z4000 u112 112),Z880,Z880⟩,Z1547,Z2330,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,(R Z4021 u106 106),Z931,Z931⟩,Z1588,Z2388⟩,⟨⟨(R u1 Z376 1),(R (R Z3236 u64 64) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1126 7),Z4089,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1773 100),Z2579⟩,⟨⟨Z566,Z3644,Z566,Z566⟩,⟨Z1309,(R Z4165 u126 126),Z1309,Z1309⟩,(R u7 Z1965 7),(R u100 Z2690 100)⟩,⟨⟨Z746,Z3952,Z746,Z746⟩,Z1468,Z2211,Z2833⟩⟩,⟨⟨⟨Z141,(R u57 Z3000 57),Z141,Z141⟩,⟨Z979,Z4038,Z979,Z979⟩,Z1622,Z2424⟩,⟨⟨Z434,(R (R Z3313 u112 112) u126 126),Z434,Z434⟩,⟨Z1168,(R Z4117 u106 106),Z1168,Z1168⟩,(R u100 Z1832 100),Z2613⟩,⟨⟨Z610,Z3868,Z610,Z610⟩,Z1375,Z2005,(R Z2748 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3970,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1494,Z2239,Z2853⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3078 u64 64) u188 188),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,(R Z4055 u112 112),Z1002,Z1002⟩,Z1638,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z480,Z3375,Z480,Z480⟩,⟨Z1210,Z4133,Z1210,Z1210⟩,(R Z1875 u5 5),Z2643⟩,⟨⟨(R u6 Z650 6),(R Z3918 u106 106),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,(R u57 Z2076 57),Z2771⟩,⟨⟨Z854,(R Z3986 u91 91),Z854,Z854⟩,(R Z1532 u126 126),Z2309,Z2887⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z3117 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),(R Z4072 u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1687,(R u121 Z2529 121)⟩,⟨⟨Z533,Z3472,Z533,Z533⟩,⟨(R u121 Z1260 121),Z4149,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1918 6),Z2674⟩,⟨⟨(R u7 Z701 7),Z3934,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1423 u91 91),(R Z2143 u170 170),Z2811⟩,⟨⟨Z889,Z4004,Z889,Z889⟩,Z1553,Z2340,Z2910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2917 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,Z4009,Z897,Z897⟩,Z1569,Z2346⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3129,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z4077,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1716 u36 36),Z2553⟩,⟨⟨(R Z552 u140 140),Z3495,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R Z1290 u154 154),Z4154,(R Z1290 u154 154),(R Z1290 u154 154)⟩,(R u70 Z1938 70),(R u100 Z2679 100)⟩,⟨⟨(R u71 Z717 71),Z3940,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1431,(R Z2193 u171 171),Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z950 u91 91),Z4026,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R Z1609 u64 64) u160 160),Z2394⟩,⟨⟨(R u65 Z403 65),Z3257,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1142 71),Z4095,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1780 100),(R Z2589 u122 122)⟩,⟨⟨Z576,Z3690,Z576,Z576⟩,(R Z1319 u122 122),(R u7 Z1978 7),Z2700⟩,⟨⟨Z758,Z3959,Z758,Z758⟩,(R Z1478 u125 125),(R Z2221 u123 123),Z2838⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3011 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z985,Z4043,Z985,Z985⟩,Z1627,(R Z2431 u112 112)⟩,⟨⟨Z450,Z3319,Z450,Z450⟩,⟨Z1186,(R Z4122 u106 106),Z1186,Z1186⟩,(R u100 Z1838 100),(R Z2619 u179 179)⟩,⟨⟨Z619,Z3902,Z619,Z619⟩,Z1380,(R Z2034 u36 36),Z2754⟩,⟨⟨(R u65 Z828 65),(R Z3975 u126 126),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1502,(R u100 Z2269 100),Z2858⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3099 u122 122) u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1035,Z4060,Z1035,Z1035⟩,(R u1 Z1650 1),(R u57 Z2499 57)⟩,⟨⟨Z495,Z3384,Z495,Z495⟩,⟨(R u57 Z1220 57),(R Z4138 u126 126),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1884,Z2648⟩,⟨⟨(R u70 Z670 70),(R Z3923 u112 112),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,(R u121 Z2107 121),Z2786⟩,⟨⟨Z868,(R Z3993 u106 106),Z868,Z868⟩,Z1539,Z2320,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2921 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z4013,Z907,Z907⟩,(R Z1581 u91 91),(R (R (R Z2381 u106 106) u112 112) u126 126)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3182 u64 64) u190 190),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),(R Z4082 u112 112),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1731 100),(R Z2564 u178 178)⟩,⟨⟨Z556,Z3553,Z556,Z556⟩,⟨(R Z1294 u154 154),Z4158,(R Z1294 u154 154),(R Z1294 u154 154)⟩,(R u70 Z1946 70),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z726 71),Z3945,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,Z2197,Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2950 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z972 u148 148),(R Z4030 u126 126),(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2399⟩,⟨⟨(R u65 Z411 65),(R Z3262 u123 123),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1150 71),Z4099,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1789,Z2594⟩,⟨⟨Z580,Z3757,Z580,Z580⟩,Z1328,(R u71 Z1994 71),Z2732⟩,⟨⟨Z771,(R Z3963 u112 112),Z771,Z771⟩,Z1482,Z2226,Z2843⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z3015 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z991,Z4047,Z991,Z991⟩,Z1631,Z2440⟩,⟨⟨(R Z469 u106 106),Z3328,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1194,Z4126,Z1194,Z1194⟩,(R u100 Z1846 100),Z2627⟩,⟨⟨(R Z628 u69 69),Z3908,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1384,(R u100 Z2049 100),Z2762⟩,⟨⟨(R u65 Z835 65),Z3979,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1512,(R Z2299 u173 173),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3103 u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,(R Z4064 u91 91),Z1043,Z1043⟩,(R u65 Z1675 65),(R u57 Z2506 57)⟩,⟨⟨Z513,Z3390,Z513,Z513⟩,⟨(R u57 Z1229 57),(R Z4142 u112 112),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1892,Z2654⟩,⟨⟨(R u70 Z677 70),Z3927,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,Z2126,(R Z2801 u126 126)⟩,⟨⟨Z875,Z3997,Z875,Z875⟩,Z1544,(R Z2327 u125 125),Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2925 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,(R Z4017 u91 91),Z921,Z921⟩,(R Z1585 u91 91),Z2385⟩,⟨⟨Z368,(R (R Z3232 u64 64) u191 191),Z368,Z368⟩,⟨Z1110,Z4086,Z1110,Z1110⟩,Z1763,Z2570⟩,⟨⟨Z561,Z3632,Z561,Z561⟩,⟨Z1303,Z4162,Z1303,Z1303⟩,(R u70 Z1951 70),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z732 71),(R Z3949 u91 91),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,Z2203,Z2830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2954 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z976 u148 148),Z4034,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1618,Z2420⟩,⟨⟨Z425,Z3299,Z425,Z425⟩,⟨(R u71 Z1156 71),(R Z4114 u106 106),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1828 100),Z2606⟩,⟨⟨(R Z604 u5 5),Z3825,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1346 u155 155),(R u71 Z2002 71),Z2742⟩,⟨⟨(R Z790 u112 112),Z3967,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1490,Z2233,Z2847⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3075 u64 64) u188 188),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,(R Z4052 u106 106),Z999,Z999⟩,Z1635,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z474,Z3359,Z474,Z474⟩,⟨Z1202,(R Z4130 u126 126),Z1202,Z1202⟩,(R u100 Z1850 100),Z2639⟩,⟨⟨Z633,Z3913,Z633,Z633⟩,Z1388,(R u57 Z2070 57),Z2767⟩,⟨⟨Z847,Z3983,Z847,Z847⟩,(R Z1529 u126 126),Z2304,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z3111 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),(R (R Z4069 u91 91) u112 112),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1682 65),(R u121 Z2523 121)⟩,⟨⟨(R Z526 u91 91),Z3441,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u121 Z1249 121),(R Z4146 u112 112),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1902 u69 69),Z2662⟩,⟨⟨(R u7 Z691 7),Z3931,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1420,(R Z2140 u170 170),Z2806⟩,⟨⟨Z882,Z4001,Z882,Z882⟩,Z1549,Z2332,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R u57 Z2929 57) u185 185),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z4022,Z937,Z937⟩,Z1590,Z2389⟩,⟨⟨(R Z391 u137 137),(R Z3237 u191 191),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u7 Z1127 7),(R Z4091 u106 106),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1774 100),Z2580⟩,⟨⟨Z568,Z3651,Z568,Z568⟩,⟨Z1312,Z4166,Z1312,Z1312⟩,(R u7 Z1967 7),Z2691⟩,⟨⟨Z749,Z3953,Z749,Z749⟩,Z1471,Z2214,Z2834⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u57 Z3001 57),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z980,Z4039,Z980,Z980⟩,Z1623,Z2425⟩,⟨⟨Z437,(R (R Z3314 u112 112) u126 126),Z437,Z437⟩,⟨Z1172,(R Z4118 u106 106),Z1172,Z1172⟩,(R u100 Z1833 100),(R Z2615 u179 179)⟩,⟨⟨Z612,Z3872,Z612,Z612⟩,Z1376,Z2011,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3971,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,Z2242,Z2854⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3095,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z4056,Z1003,Z1003⟩,Z1639,Z2488⟩,⟨⟨Z484,Z3376,Z484,Z484⟩,⟨Z1212,Z4134,Z1212,Z1212⟩,Z1879,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z661 70),Z3919,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1392,(R u57 Z2078 57),Z2780⟩,⟨⟨Z856,Z3987,Z856,Z856⟩,(R Z1533 u126 126),Z2311,Z2888⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z3118 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),(R Z4073 u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,(R u121 Z2531 121)⟩,⟨⟨Z534,Z3475,Z534,Z534⟩,⟨(R u121 Z1261 121),Z4150,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1920 6),Z2675⟩,⟨⟨(R u7 Z703 7),(R Z3935 u126 126),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1424 u91 91),Z2170,Z2812⟩,⟨⟨Z892,Z4005,Z892,Z892⟩,Z1555,Z2341,Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2918 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z4010,Z898,Z898⟩,Z1570,Z2348⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3179 u64 64) u190 190),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),(R Z4079 u106 106),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1720 100),Z2560⟩,⟨⟨(R Z553 u140 140),Z3498,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R Z1291 u154 154),Z4155,(R Z1291 u154 154),(R Z1291 u154 154)⟩,(R u70 Z1940 70),Z2680⟩,⟨⟨(R u71 Z720 71),Z3942,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u157 157),(R Z2194 u171 171),Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2947 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,Z4027,Z951,Z951⟩,(R (R Z1610 u64 64) u160 160),Z2395⟩,⟨⟨(R u65 Z405 65),(R (R Z3258 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),Z4096,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1783,(R Z2591 u122 122)⟩,⟨⟨Z577,Z3691,Z577,Z577⟩,(R Z1320 u122 122),(R u71 Z1988 71),Z2701⟩,⟨⟨Z760,Z3960,Z760,Z760⟩,(R Z1479 u125 125),(R Z2222 u123 123),Z2839⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3012 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z986,Z4044,Z986,Z986⟩,Z1628,(R Z2432 u112 112)⟩,⟨⟨Z453,Z3320,Z453,Z453⟩,⟨Z1187,Z4123,Z1187,Z1187⟩,(R u100 Z1839 100),(R Z2620 u179 179)⟩,⟨⟨Z622,Z3904,Z622,Z622⟩,Z1381,(R u100 Z2038 100),Z2755⟩,⟨⟨(R u65 Z830 65),(R Z3976 u126 126),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1508,(R (R Z2272 u106 106) u112 112),Z2859⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3100 u122 122) u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1037,(R Z4061 u126 126),Z1037,Z1037⟩,(R u1 Z1656 1),(R u57 Z2502 57)⟩,⟨⟨Z501,Z3385,Z501,Z501⟩,⟨(R u57 Z1223 57),Z4139,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1886,Z2649⟩,⟨⟨(R u70 Z673 70),(R Z3924 u112 112),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,(R u121 Z2109 121),Z2791⟩,⟨⟨Z870,(R Z3994 u106 106),Z870,Z870⟩,Z1540,(R Z2323 u125 125),Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2922 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z4014,Z911,Z911⟩,(R Z1582 u91 91),Z2382⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3183 u190 190),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z4083,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1744 u106 106),(R Z2565 u178 178)⟩,⟨⟨Z557,Z3602,Z557,Z557⟩,⟨(R Z1295 u154 154),Z4159,(R Z1295 u154 154),(R Z1295 u154 154)⟩,(R u70 Z1947 70),Z2684⟩,⟨⟨(R u71 Z727 71),Z3946,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,Z2198,Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2951 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z973 u148 148),Z4031,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1614,Z2401⟩,⟨⟨(R u65 Z412 65),(R (R Z3263 u123 123) u125 125),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1152 71),(R Z4100 u126 126),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1798,Z2600⟩,⟨⟨Z590,Z3794,Z590,Z590⟩,Z1339,(R u71 Z1997 71),Z2733⟩,⟨⟨Z777,(R Z3964 u112 112),Z777,Z777⟩,Z1485,Z2227,Z2844⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3052,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,(R Z4048 u91 91),Z992,Z992⟩,Z1632,Z2442⟩,⟨⟨(R Z471 u106 106),Z3351,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨Z1196,Z4127,Z1196,Z1196⟩,(R u100 Z1847 100),Z2632⟩,⟨⟨(R Z630 u69 69),(R Z3910 u91 91),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1385,(R Z2061 u112 112),Z2764⟩,⟨⟨(R u65 Z837 65),Z3980,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1513,(R Z2300 u173 173),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3104 u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,(R (R Z4066 u91 91) u106 106),Z1045,Z1045⟩,(R u65 Z1676 65),(R u121 Z2516 121)⟩,⟨⟨(R Z521 u91 91),Z3415,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1231 57),(R Z4143 u112 112),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1895,Z2656⟩,⟨⟨(R u70 Z679 70),Z3928,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,Z2135,(R Z2803 u126 126)⟩,⟨⟨Z876,Z3998,Z876,Z876⟩,Z1545,(R Z2328 u125 125),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2926 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z4018,Z925,Z925⟩,(R Z1586 u91 91),Z2386⟩,⟨⟨(R u1 Z370 1),(R (R Z3233 u64 64) u191 191),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4087,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1768 u36 36),Z2571⟩,⟨⟨Z563,Z3635,Z563,Z563⟩,⟨Z1306,(R Z4163 u126 126),Z1306,Z1306⟩,Z1952,Z2688⟩,⟨⟨Z735,(R Z3950 u91 91),Z735,Z735⟩,Z1465,Z2207,Z2831⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2955 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z977 u148 148),Z4035,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1620,Z2421⟩,⟨⟨Z431,Z3308,Z431,Z431⟩,⟨Z1158,(R (R Z4115 u106 106) u112 112),Z1158,Z1158⟩,(R u100 Z1829 100),Z2607⟩,⟨⟨Z607,Z3854,Z607,Z607⟩,(R Z1347 u155 155),(R u71 Z2003 71),Z2745⟩,⟨⟨(R Z791 u112 112),Z3968,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1491,Z2235,Z2849⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3076 u188 188),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z4053,Z1000,Z1000⟩,Z1636,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z477,Z3372,Z477,Z477⟩,⟨Z1204,Z4131,Z1204,Z1204⟩,(R u100 Z1851 100),(R Z2641 u123 123)⟩,⟨⟨(R u6 Z641 6),Z3914,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,(R u57 Z2072 57),Z2768⟩,⟨⟨Z849,Z3984,Z849,Z849⟩,(R Z1530 u126 126),Z2306,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z3112 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1054 u69 69),(R Z4070 u91 91),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1684 65),(R u121 Z2525 121)⟩,⟨⟨Z527,Z3446,Z527,Z527⟩,⟨(R u121 Z1251 121),Z4147,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1904 u69 69),Z2665⟩,⟨⟨(R u7 Z694 7),Z3932,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1421,(R Z2141 u170 170),Z2807⟩,⟨⟨Z884,Z4002,Z884,Z884⟩,Z1550,Z2333,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2942 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z945 u91 91),Z4023,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1593,Z2390⟩,⟨⟨(R u65 Z396 65),Z3245,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),Z4092,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1775 100),Z2583⟩,⟨⟨Z569,Z3661,Z569,Z569⟩,⟨Z1316,(R Z4167 u126 126),Z1316,Z1316⟩,(R u7 Z1968 7),(R u100 Z2692 100)⟩,⟨⟨Z751,Z3954,Z751,Z751⟩,Z1475,(R Z2217 u123 123),Z2835⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u57 Z3002 57),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z981,(R Z4040 u112 112),Z981,Z981⟩,Z1624,Z2427⟩,⟨⟨Z440,(R (R Z3316 u112 112) u126 126),Z440,Z440⟩,⟨Z1174,(R Z4119 u106 106),Z1174,Z1174⟩,(R u100 Z1834 100),(R Z2616 u179 179)⟩,⟨⟨Z613,Z3897,Z613,Z613⟩,Z1377,Z2019,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3972,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,(R u100 Z2257 100),Z2855⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3096,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z4057,Z1004,Z1004⟩,Z1640,(R u57 Z2490 57)⟩,⟨⟨Z487,Z3378,Z487,Z487⟩,⟨Z1213,Z4135,Z1213,Z1213⟩,Z1880,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z664 70),Z3920,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,(R u121 Z2102 121),Z2782⟩,⟨⟨Z858,Z3988,Z858,Z858⟩,Z1534,Z2313,Z2889⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z3122 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),(R Z4074 u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1698,(R u121 Z2532 121)⟩,⟨⟨Z538,Z3488,Z538,Z538⟩,⟨(R Z1263 u91 91),(R Z4151 u126 126),(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1923 6),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z704 7),(R Z3936 u126 126),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1425 u91 91),Z2185,Z2813⟩,⟨⟨Z894,Z4006,Z894,Z894⟩,Z1562,Z2342,(R u57 Z2914 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476684 ok2476684)
