import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2466980 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 208915598770268) (lf 548869) (lf 548869)) (node (lf 89464347826477860678582308) (lf 16912523388) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 864796144299327646) (lf 15101321435)) (node (node (lf 1695903) (lf 3522835) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 14630469656) (lf 7449485359) (lf 7449485359)) (lf 13893181639) (lf 13208364209916567371846)) (node (node (lf 120409073868947) (lf 3309887) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638441930791) (lf 123158724870216) (lf 34638441930791) (lf 34638441930791)) (lf 15906513101) (lf 61030211084331)) (node (node (lf 6644097059) (lf 3375473) (lf 6644097059) (lf 6644097059)) (lf 104466222637226) (lf 1622166) (lf 7449960527))) (node (node (node (lf 73733) (lf 210014103650366) (lf 73733) (lf 73733)) (node (lf 8560118009301034123400) (lf 13422878792) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171361) (lf 141302345490641)) (node (node (lf 5570224147) (lf 3227941) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 126455112319016) (lf 16040583343) (lf 16040583343)) (lf 110514274869385) (lf 62129454243941)) (node (node (lf 14832345243) (lf 3490121) (lf 14832345243) (lf 14832345243)) (node (lf 1515577) (lf 128657893703776) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 1941613)) (node (node (lf 88255274378863047984037892) (lf 3473785) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311925) (lf 52233044189211) (lf 1076488969238724782))) (node (node (node (lf 1122313) (lf 1157563658807279808) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 196625) (lf 129205167055019) (lf 129205167055019)) (lf 5570617411) (lf 6913024067)) (node (node (lf 810733704834072708) (lf 3309867) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030849705) (lf 138550545711156) (lf 132503030849705) (lf 132503030849705)) (lf 58829979639883) (lf 66528037642313)) (node (node (lf 6375858207) (lf 3391835) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119897) (lf 136355548954736) (lf 66524279119897) (lf 66524279119897)) (lf 101553310987325458780586000) (lf 68726792429613)) (node (node (lf 56628003282983) (lf 3473791) (lf 56628003282983) (lf 56628003282983)) (lf 106115557138605) (lf 122060489179290) (lf 141303419363505))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (node (lf 7315365933) (lf 15302008932) (lf 7315365933) (lf 7315365933)) (lf 125907840311491) (lf 13134550210374361710628)) (node (node (lf 1269787) (lf 3408183) (lf 1269787) (lf 1269787)) (node (lf 3691405331) (lf 125356808634426) (lf 3691405331) (lf 3691405331)) (lf 5436448843) (lf 132506789388457)) (node (node (lf 53330676293661) (lf 3359079) (lf 53330676293661) (lf 53330676293661)) (lf 1116998273120780468) (lf 679955) (lf 9298240007368016167116)) (node (node (lf 127005338427555) (lf 13422362629) (lf 127005338427555) (lf 127005338427555)) (lf 4362592303) (lf 123709890977997) (lf 203416228479026)))) (node (node (node (node (lf 548899) (lf 1711436585126035516) (lf 548899) (lf 548899)) (node (lf 89464347826477860678565896) (lf 1105944) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1581121) (lf 15101321375)) (node (node (lf 270353) (lf 3424537) (lf 270353) (lf 270353)) (node (lf 4228243495) (lf 15704342552) (lf 4228243495) (lf 4228243495)) (lf 127007486173379) (lf 13208364209366475784230)) (node (node (lf 1946378261) (lf 3440961) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579666835947542) (lf 131954818023496) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 8707854109071898132676) (lf 61030076801067)) (node (node (lf 11476967587) (lf 3482023) (lf 11476967587) (lf 11476967587)) (lf 104466155389082) (lf 991329) (lf 110620845065368920025317422))) (node (node (node (lf 1122437) (lf 141304224751841) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 15301640199) (lf 58827831877675) (lf 58827831877675)) (lf 106115288670369) (lf 123709890896033)) (node (node (lf 10134659219) (lf 3211559) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688745) (lf 138549740404776) (lf 62125695688745) (lf 62125695688745)) (lf 128107132035269) (lf 66528037642343)) (node (node (lf 14832345237) (lf 3293515) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136309) (lf 126459138850916) (lf 66524279136309) (lf 66524279136309)) (lf 13893198023) (lf 62129722712109)) (node (node (lf 125905692565667) (lf 3219847) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810909) (lf 12765570287955625001034) (lf 62129856913489))) (node (node (node (lf 756683911430455428) (lf 3195139) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053944579064430763) (lf 12080021521) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624713411) (lf 106993846205060452603936802)) (node (node (lf 30238650343447) (lf 3326257) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607917) (lf 119858981978166) (lf 132504104607917) (lf 132504104607917)) (lf 120410416455883) (lf 132506789404901)) (node (node (lf 14966595743) (lf 3318163) (lf 14966595743) (lf 14966595743)) (lf 66524279021593) (lf 132505178595529) (lf 139104396091627)) (node (node (lf 56628540137507) (lf 196613) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472861) (lf 53332555816989) (lf 141303419347121))) (node (node (node (lf 253969) (lf 3195149) (lf 253969) (lf 253969)) (node (lf 15906218155) (lf 16107044881) (lf 15906218155) (lf 15906218155)) (lf 1026930679425286276) (lf 130307766132933)) (node (node (lf 50031738740763) (lf 3178809) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 136351925076026) (lf 1482805) (lf 1482805)) (lf 5436448837) (lf 136905372803273)) (node (node (lf 87046201075363972919820304) (lf 3539303) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 34638710399027) (lf 679957) (lf 9298240007367613317292)) (node (node (lf 8486285992611741450374) (lf 15033475168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4228341791) (lf 139103053766813) (lf 2072805)))) (node (node (node (node (lf 1597573) (lf 16980484317) (lf 1597573) (lf 1597573)) (node (lf 101716705222821) (lf 12080701492) (lf 101716705222821) (lf 101716705222821)) (lf 11806208975238779568176) (lf 1843297)) (node (node (lf 1319057) (lf 3490077) (lf 1319057) (lf 1319057)) (node (lf 11879702695) (lf 98967321215016) (lf 11879702695) (lf 11879702695)) (lf 1646665) (lf 131407143297191)) (node (node (lf 6241394717) (lf 3391811) (lf 6241394717) (lf 6241394717)) (node (lf 105015777091735) (lf 125358956118106) (lf 105015777091735) (lf 105015777091735)) (lf 6376005711) (lf 131407546245323)) (node (node (lf 29139809902627) (lf 3473779) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311931) (lf 991257) (lf 132507192058063))) (node (node (node (lf 73735) (lf 141304224555201) (lf 73735) (lf 73735)) (node (lf 10994736874783114616866) (lf 15704342535) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 9445746397716005126304)) (node (node (lf 1220629) (lf 3408169) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 109963242962996) (lf 62126769446953) (lf 62126769446953)) (lf 8560226109437932765320) (lf 66527500754985)) (node (node (lf 2214846487) (lf 3342673) (lf 2214846487) (lf 2214846487)) (node (lf 31339772715033) (lf 138553766936676) (lf 31339772715033) (lf 31339772715033)) (lf 16040714439) (lf 68726792478797)) (node (node (lf 8412490009117514285188) (lf 3441021) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557187757) (lf 122610379350219) (lf 13577312605488510795824))) (node (node (node (lf 630801) (lf 3293443) (lf 630801) (lf 630801)) (node (lf 3020251173) (lf 12482723857) (lf 3020251173) (lf 3020251173)) (lf 55530236715075) (lf 59930162520133)) (node (node (lf 12282159251) (lf 3277107) (lf 12282159251) (lf 12282159251)) (node (lf 8855301943827497320592) (lf 128655075131446) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129207314784459) (lf 136905372803303)) (node (node (lf 12819095703) (lf 3514795) (lf 12819095703) (lf 12819095703)) (lf 136901614297269) (lf 132506252353741) (lf 130307900350637)) (node (node (lf 88859811120685952352403462) (lf 12080021509) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9298023808194401697948) (lf 68725718605901) (lf 9445818464107210014896))) (node (node (node (lf 385055) (lf 3326221) (lf 385055) (lf 385055)) (node (lf 12684992677) (lf 16912449553) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 15906676933)) (node (node (lf 102815008792731) (lf 3506491) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782372) (lf 123158187999296) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315497029) (lf 9150666052579048063176)) (node (node (lf 864779649745649808) (lf 3457387) (lf 864779649745649808) (lf 864779649745649808)) (lf 11584834534455804051498) (lf 761925) (lf 7584211047)) (node (node (lf 31338833174565) (lf 15436128358) (lf 31338833174565) (lf 31338833174565)) (lf 106115691405495) (lf 1135030266232406172) (lf 2039929)))) (node (node (node (node (lf 1335443) (lf 7449862207) (lf 1335443) (lf 1335443)) (node (lf 6789194545579406164104) (lf 12483354682) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208974138999439392) (lf 12986944728738600452128)) (node (node (lf 1543675923) (lf 3277089) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 109962437656616) (lf 12819226795) (lf 12819226795)) (lf 4899512329) (lf 127558852591782)) (node (node (lf 85837127663781805736280084) (lf 3162439) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104465954168982) (lf 136354072559706) (lf 104465954168982) (lf 104465954168982)) (lf 7449731147) (lf 130857723322538)) (node (node (lf 55528357437477) (lf 3375481) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860077) (lf 8120770585) (lf 1080995317913796814))) (node (node (node (lf 1122439) (lf 141303419248833) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 16643981319) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 7181475939)) (node (node (lf 1946361877) (lf 3162411) (lf 1946361877) (lf 1946361877)) (node (lf 91882494649641645356941328) (lf 126455917625396) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1663051) (lf 62129454227497)) (node (node (lf 4228112411) (lf 3490133) (lf 4228112411) (lf 4228112411)) (node (lf 35737953542169) (lf 138553901154406) (lf 35737953542169) (lf 35737953542169)) (lf 62128917192783) (lf 62129722662957)) (node (node (lf 1368103) (lf 3359103) (lf 1368103) (lf 1368103)) (lf 103916399665309) (lf 122060556427466) (lf 132507192107217))) (node (node (node (lf 630829) (lf 3449251) (lf 630829) (lf 630829)) (node (lf 4094042157) (lf 14630469649) (lf 4094042157) (lf 4094042157)) (lf 6778626117) (lf 59930430971941)) (node (node (lf 2214797335) (lf 3473717) (lf 2214797335) (lf 2214797335)) (node (lf 3557187619) (lf 105565599039546) (lf 3557187619) (lf 3557187619)) (lf 129207314768067) (lf 136904835915945)) (node (node (lf 1318945) (lf 3424613) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 8855446076609906966672) (lf 132507057823949)) (node (node (lf 100617059377319) (lf 12482723845) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244535) (lf 6510321693) (lf 9445818463007429755056))) (node (node (node (lf 1302663) (lf 3260687) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 12214255640) (lf 1433647) (lf 1433647)) (lf 12027736546106405347334) (lf 61029942616163)) (node (node (lf 120409073885339) (lf 3309885) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608667668) (lf 131954281152576) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 9150666052578913616040)) (node (node (lf 2885984291) (lf 3211631) (lf 2885984291) (lf 2885984291)) (lf 11584834533905444192282) (lf 1531274456344330260) (lf 7584210991)) (node (node (lf 57727649128485) (lf 16107217008) (lf 57727649128485) (lf 57727649128485)) (lf 106115691372703) (lf 6510338079) (lf 16712016057))))) (node (node (node (node (node (lf 286727) (lf 208915598770236) (lf 286727) (lf 286727)) (node (lf 89464347790445215167578120) (lf 139271) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 864796144299262110) (lf 123710025195727)) (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 15033171992) (lf 3154468903) (lf 3154468903)) (lf 127007486189767) (lf 13208364209916567371814)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638307680295) (lf 125357748158536) (lf 34638307680295) (lf 34638307680295)) (lf 14832738501) (lf 59930565173323)) (node (node (lf 3422904355) (lf 3408241) (lf 3422904355) (lf 3422904355)) (lf 104466222637210) (lf 14899789974) (lf 7449960495))) (node (node (node (lf 172037) (lf 210014103650366) (lf 172037) (lf 172037)) (node (lf 8560118009301034107016) (lf 14630469639) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557105825) (lf 123710025113761)) (node (node (lf 3422773267) (lf 3309861) (lf 3422773267) (lf 3422773267)) (node (lf 8781505959783715651750) (lf 128654135607336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107132035271) (lf 66527500755045)) (node (node (lf 12684894365) (lf 3162443) (lf 12684894365) (lf 12684894365)) (node (lf 35737953558581) (lf 131956428636256) (lf 35737953558581) (lf 35737953558581)) (lf 14027448519) (lf 62129722712165)) (node (node (lf 95119098552483) (lf 3506553) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311917) (lf 51133398278171) (lf 1974385))) (node (node (node (lf 40134926082057) (lf 1157561459784024256) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167022243) (lf 1187864) (lf 129205167022243) (lf 129205167022243)) (lf 6644392003) (lf 6913024035)) (node (node (lf 98966516703364) (lf 3178801) (lf 98966516703364) (lf 98966516703364)) (node (lf 132504104607919) (lf 102266795671606) (lf 132504104607919) (lf 132504104607919)) (lf 58829979607107) (lf 66528037642281)) (node (node (lf 10805829787) (lf 3440987) (lf 10805829787) (lf 10805829787)) (node (lf 35737953443865) (lf 138554572243056) (lf 35737953443865) (lf 35737953443865)) (lf 101553901283135817486237712) (lf 110016382146554406048989228)) (node (node (lf 56628540153895) (lf 3506559) (lf 56628540153895) (lf 56628540153895)) (lf 106115557138589) (lf 1810525) (lf 132507191877809))) (node (node (node (lf 1679517) (lf 3211529) (lf 1679517) (lf 1679517)) (node (lf 11879686315) (lf 15435874321) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 13134568224772871192612)) (node (node (lf 50029859676187) (lf 3424567) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959840803) (lf 126456320278586) (lf 3959840803) (lf 3959840803)) (lf 5167996997) (lf 136904835899593)) (node (node (lf 53330676293657) (lf 3408231) (lf 53330676293657) (lf 53330676293657)) (lf 1116994424628740264) (lf 6107586627) (lf 9298240007368016167084)) (node (node (lf 127005875298467) (lf 13422862408) (lf 127005875298467) (lf 127005875298467)) (lf 4362592287) (lf 139103322218715) (lf 2072825)))) (node (node (node (node (lf 9518817198302440767492) (lf 1711436585126035516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 97318121824421) (lf 11274616839) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260913) (lf 14967070927)) (node (node (lf 401425) (lf 3162395) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 16107044888) (lf 7449468967) (lf 7449468967)) (lf 15503777987) (lf 131407277777095)) (node (node (lf 4093878299) (lf 3473729) (lf 4093878299) (lf 4093878299)) (node (lf 11437233557518980268054) (lf 136352864600136) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1695823) (lf 13355938164705535475786)) (node (node (lf 11476983971) (lf 3359091) (lf 11476983971) (lf 11476983971)) (lf 1548349) (lf 794649) (lf 132507192090855))) (node (node (node (lf 1220741) (lf 141304224751809) (lf 1220741) (lf 1220741)) (node (lf 58827831894059) (lf 15301927012) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 1153045214564942032)) (node (node (lf 10403094675) (lf 3227943) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446959) (lf 100067638165556) (lf 62126769446959) (lf 62126769446959)) (lf 128106595131529) (lf 62129454243913)) (node (node (lf 14832607389) (lf 3342667) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558569) (lf 128658162139236) (lf 35737953558569) (lf 35737953558569)) (lf 14966972619) (lf 68726792478821)) (node (node (lf 99517413531813) (lf 3375485) (lf 99517413531813) (lf 99517413531813)) (lf 95507501207548606221221916) (lf 12765570287955625000986) (lf 13577312605488510992464))) (node (node (node (lf 900799099506311300) (lf 3219847) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053944578930204834) (lf 12080783412) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624729795) (lf 1876069)) (node (node (lf 10256524826167014998022) (lf 3162419) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132504104607913) (lf 123157516910646) (lf 132504104607913) (lf 132504104607913)) (lf 129206509478091) (lf 136904835916005)) (node (node (lf 10671579287) (lf 3342687) (lf 10671579287) (lf 10671579287)) (lf 94300641436780481776779288) (lf 132506252353743) (lf 132507057873101)) (node (node (lf 56628540203047) (lf 1089560) (lf 56628540203047) (lf 56628540203047)) (lf 139100905971885) (lf 6241869901) (lf 132507057660081))) (node (node (node (lf 385041) (lf 3244301) (lf 385041) (lf 385041)) (node (lf 11879686309) (lf 16107315312) (lf 11879686309) (lf 11879686309)) (lf 1026932878448541828) (lf 15638241477)) (node (node (lf 50031738707987) (lf 3359035) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638579237) (lf 138550948364346) (lf 31339638579237) (lf 31339638579237)) (lf 6241787981) (lf 136905372803241)) (node (node (lf 123705863954589) (lf 3359083) (lf 123705863954589) (lf 123705863954589)) (lf 34638710399019) (lf 6241804357) (lf 1957999)) (node (node (lf 8486322024707362447494) (lf 15301640197) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4228309039) (lf 139103322218701) (lf 2072757)))) (node (node (node (node (lf 1204359) (lf 16980484285) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 12214255623) (lf 101716168319113) (lf 101716168319113)) (lf 11806208975238779568160) (lf 53332690051153)) (node (node (lf 1450129) (lf 3522845) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 100066832859176) (lf 12819243183) (lf 12819243183)) (lf 44535120453701) (lf 130857454854342)) (node (node (lf 4093878293) (lf 3178821) (lf 4093878293) (lf 4093878293)) (node (lf 101717107859607) (lf 126458467762266) (lf 101717107859607) (lf 101717107859607)) (lf 7449747535) (lf 130307900137643)) (node (node (lf 55528088969251) (lf 3506547) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504365) (lf 8120967241) (lf 132507192058031))) (node (node (node (lf 188423) (lf 141303956250849) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 15704580202) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 1153045214564843680)) (node (node (lf 29138736029715) (lf 3424553) (lf 29138736029715) (lf 29138736029715)) (node (lf 91880723694654925561987088) (lf 119858847760436) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1044945627757707400) (lf 57731273269289)) (node (node (lf 4228128799) (lf 3375445) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136297) (lf 128658296356966) (lf 66524279136297) (lf 66524279136297)) (lf 16040845519) (lf 68726792478765)) (node (node (lf 8412526037914533249156) (lf 3473789) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557187741) (lf 122610379350171) (lf 13577312605488242360368))) (node (node (node (lf 368645) (lf 3326211) (lf 368645) (lf 368645)) (node (lf 4094009387) (lf 12885426193) (lf 4094009387) (lf 4094009387)) (lf 6778560579) (lf 59930162520101)) (node (node (lf 12282224791) (lf 3375413) (lf 12282224791) (lf 12282224791)) (node (lf 8855301943827363070096) (lf 131953610063926) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 120410416439491) (lf 132506789404873)) (node (node (lf 14966579351) (lf 3162467) (lf 14966579351) (lf 14966579351)) (lf 106115288719529) (lf 132506252353737) (lf 139104127639757)) (node (node (lf 96218610196643) (lf 12080685108) (lf 96218610196643) (lf 96218610196643)) (lf 9298010295745849426076) (lf 68725718605853) (lf 8892402629997261095088))) (node (node (node (lf 647199) (lf 3162383) (lf 647199) (lf 647199)) (node (lf 15906218149) (lf 16912621692) (lf 15906218149) (lf 15906218149)) (lf 56630151028807) (lf 130307497435301)) (node (node (lf 120407194837147) (lf 3522875) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782356) (lf 125357211287616) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315628109) (lf 9150666052579048063144)) (node (node (lf 1008894837821505680) (lf 3178861) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 11584834534455804051482) (lf 761877) (lf 62129856897103)) (node (node (lf 57727112241189) (lf 15704342533) (lf 57727112241189) (lf 57727112241189)) (lf 106115691405487) (lf 1826911) (lf 206716307046456)))) (node (node (node (node (lf 1597587) (lf 25636487262) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 12885426183) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421873) (lf 123710025212113)) (node (node (lf 1812111379) (lf 3293473) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 119858042454056) (lf 16040452267) (lf 16040452267)) (lf 99135754491495030974873608) (lf 1071984270166769830)) (node (node (lf 10805813403) (lf 3211591) (lf 10805813403) (lf 10805813403)) (node (lf 101167352037526) (lf 138553095848026) (lf 101167352037526) (lf 101167352037526)) (lf 6375989319) (lf 1071986469458493610)) (node (node (lf 55528894308389) (lf 3408249) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 1549304248956157976) (lf 1080995317913796782))) (node (node (node (lf 1237127) (lf 1157563659344281824) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 16644104312) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 6778806339)) (node (node (lf 3556974613) (lf 3195179) (lf 3556974613) (lf 3556974613)) (node (lf 106114751783085) (lf 128654940913716) (lf 106114751783085) (lf 106114751783085)) (lf 50032947060803) (lf 66527500738633)) (node (node (lf 6375596059) (lf 3178841) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023605) (lf 131957099724906) (lf 66524816023605) (lf 66524816023605)) (lf 62127843418185) (lf 68727060930637)) (node (node (lf 30239321546787) (lf 3383707) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021045) (lf 999920078253801626) (lf 132507192107185))) (node (node (node (lf 9887797121271134814212) (lf 3482023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315267629) (lf 15033171985) (lf 7315267629) (lf 7315267629)) (lf 97926681079912863791333380) (lf 59930162274341)) (node (node (lf 2214797333) (lf 3506485) (lf 2214797333) (lf 2214797333)) (node (lf 3557187603) (lf 109963645616186) (lf 3557187603) (lf 3557187603)) (lf 981897982156300482) (lf 128108608430249)) (node (node (lf 35736342749209) (lf 3457381) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184565) (lf 8855446076609906933904) (lf 132507057823917)) (node (node (lf 127005338443943) (lf 12483338298) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244511) (lf 68725987057693) (lf 811091))) (node (node (node (lf 1433735) (lf 3293455) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 12482723864) (lf 3288719403) (lf 3288719403)) (lf 113812943986883) (lf 61029942616103)) (node (node (lf 102815008776339) (lf 3162431) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058213) (lf 136352327729216) (lf 12685058213) (lf 12685058213)) (lf 15906480331) (lf 1925227)) (node (node (lf 6644080675) (lf 3285391) (lf 6644080675) (lf 6644080675)) (lf 105016045559963) (lf 14966907031) (lf 7449960551)) (node (node (lf 57728185999397) (lf 16643981317) (lf 57728185999397) (lf 57728185999397)) (lf 105015911309487) (lf 6376087631) (lf 140754200363192))))) (node (node (node (node (node (lf 286739) (lf 208915598639164) (lf 286739) (lf 286739)) (node (lf 89464347826474012186542088) (lf 1105937) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 864796144030826654) (lf 123710025195679)) (node (node (lf 927837191354318982) (lf 3277079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 15301640216) (lf 4228243499) (lf 4228243499)) (lf 15503794375) (lf 13208337187768711561254)) (node (node (lf 981871590655615122) (lf 3375425) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 30239992635415) (lf 126457259802696) (lf 30239992635415) (lf 30239992635415)) (lf 15906480325) (lf 59930565173291)) (node (node (lf 6644129827) (lf 3441009) (lf 6644129827) (lf 6644129827)) (lf 855787295844155546) (lf 14899789974) (lf 7449927759))) (node (node (node (lf 303109) (lf 210014103650366) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 15033171975) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 141302345490593)) (node (node (lf 5570256915) (lf 3326245) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 131952670539816) (lf 1450033) (lf 1450033)) (lf 114912455614601) (lf 57731273498697)) (node (node (lf 14832378013) (lf 3195211) (lf 14832378013) (lf 14832378013)) (node (lf 31339772813353) (lf 136354475212896) (lf 31339772813353) (lf 31339772813353)) (lf 14966989007) (lf 68727060930667)) (node (node (lf 99517145063587) (lf 3539321) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311901) (lf 52232909905995) (lf 62129856946281))) (node (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837765199746654370) (lf 11274616849) (lf 837765199746654370) (lf 837765199746654370)) (lf 97322144410151951708749891) (lf 7181459523)) (node (node (lf 1237015) (lf 3211569) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 105565330604086) (lf 106114751766697) (lf 106114751766697)) (lf 12175256455500821782594) (lf 62129453998121)) (node (node (lf 10805829783) (lf 3490139) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023593) (lf 138555109113976) (lf 66524816023593) (lf 66524816023593)) (lf 114912858317001) (lf 110016824881924623630434348)) (node (node (lf 30239724199971) (lf 3539327) (lf 30239724199971) (lf 30239724199971)) (lf 139101174472885) (lf 6510321755) (lf 141303419347177))) (node (node (node (lf 1679533) (lf 3227913) (lf 1679533) (lf 1679533)) (node (lf 11611234469) (lf 15436226662) (lf 11611234469) (lf 11611234469)) (lf 918844288368394372) (lf 13134568226422339960868)) (node (node (lf 32437539397651) (lf 3473719) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840787) (lf 128655343566906) (lf 3959840787) (lf 3959840787)) (lf 6241755211) (lf 136904835899561)) (node (node (lf 87045020344130017658339344) (lf 3424615) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1116998273120764072) (lf 6107586579) (lf 8855504637150434525356)) (node (node (lf 127005875364007) (lf 14630469637) (lf 127005875364007) (lf 127005875364007)) (lf 4228341815) (lf 123709890977949) (lf 2040037)))) (node (node (node (node (lf 1204357) (lf 17249050845) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 11275395112) (lf 128104984289447) (lf 128104984289447)) (lf 35738222010417) (lf 14967070879)) (node (node (lf 663569) (lf 3195163) (lf 663569) (lf 663569)) (node (lf 7449600047) (lf 16643981336) (lf 7449600047) (lf 7449600047)) (lf 15503843527) (lf 131407277777063)) (node (node (lf 6241361947) (lf 3522881) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835849238) (lf 138551887888456) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436465227) (lf 13355938164705535475754)) (node (node (lf 93469629776035) (lf 3391859) (lf 93469629776035) (lf 93469629776035)) (lf 35738222026805) (lf 991305) (lf 132507192090831))) (node (node (node (lf 1351813) (lf 141304224686305) (lf 1351813) (lf 1351813)) (node (lf 58827831861283) (lf 15435874311) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 1013431976714698912)) (node (node (lf 10403111059) (lf 3309863) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672361) (lf 102266661453876) (lf 62125695672361) (lf 62125695672361)) (lf 1044949476249747652) (lf 62129454243881)) (node (node (lf 1302559) (lf 3178833) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 131956697071716) (lf 35737953558553) (lf 35737953558553)) (lf 16040714443) (lf 59930565189709)) (node (node (lf 125905692598437) (lf 3391869) (lf 125905692598437) (lf 125905692598437)) (lf 95509714830349899919622172) (lf 12765561280206010400794) (lf 13577312605488510992432))) (node (node (node (lf 237585) (lf 3227907) (lf 237585) (lf 237585)) (node (lf 1417261) (lf 12214255633) (lf 1417261) (lf 1417261)) (lf 111063963566275) (lf 59930430972003)) (node (node (lf 100615985488019) (lf 3195187) (lf 100615985488019) (lf 100615985488019)) (node (lf 7084346957107568115856) (lf 125356540198966) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410282221763) (lf 128108608659657)) (node (node (lf 12819095707) (lf 3408225) (lf 12819095707) (lf 12819095707)) (lf 106115288719541) (lf 123709085556937) (lf 132507057873069)) (node (node (lf 88858040197222780681601030) (lf 11274616837) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7084401006900703232156) (lf 8389369947) (lf 141303419314353))) (node (node (node (lf 647185) (lf 3260685) (lf 647185) (lf 647185)) (node (lf 12685025453) (lf 16643981329) (lf 12685025453) (lf 12685025453)) (lf 1026932878649892996) (lf 15638241445)) (node (node (lf 10404224882845128286226) (lf 3391803) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 109964048269376) (lf 33538661834789) (lf 33538661834789)) (lf 7315529805) (lf 132506789159081)) (node (node (lf 123708011454623) (lf 3391851) (lf 123708011454623) (lf 123708011454623)) (lf 34638576115755) (lf 6241804309) (lf 62129856929895)) (node (node (lf 1384489) (lf 15301910628) (lf 1384489) (lf 1384489)) (lf 4228309023) (lf 139103322218653) (lf 1876149)))) (node (node (node (node (lf 1335431) (lf 16980353213) (lf 1335431) (lf 1335431)) (node (lf 128105521160357) (lf 12214919222) (lf 128105521160357) (lf 128105521160357)) (lf 11806208975238779502624) (lf 6510338129)) (node (node (lf 1712273) (lf 3178785) (lf 1712273) (lf 1712273)) (node (lf 16040468655) (lf 102265856147496) (lf 16040468655) (lf 16040468655)) (lf 5436416071) (lf 130857454854310)) (node (node (lf 6241361941) (lf 3195205) (lf 6241361941) (lf 6241361941)) (node (lf 105015642742935) (lf 128657491050586) (lf 105015642742935) (lf 105015642742935)) (lf 5302214727) (lf 131407411765419)) (node (node (lf 55528894275619) (lf 3539315) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504349) (lf 6510157849) (lf 131407411994831))) (node (node (node (lf 319495) (lf 141303956250817) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 16107044871) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 1153045214430625952)) (node (node (lf 3556941843) (lf 3457321) (lf 3556941843) (lf 3556941843)) (node (lf 91882494582086001678942224) (lf 123157382692916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1044949476249747592) (lf 66528037642341)) (node (node (lf 6375612447) (lf 3391829) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136281) (lf 131956831289446) (lf 66524279136281) (lf 66524279136281)) (lf 8781650092566125297862) (lf 68727060930661)) (node (node (lf 8412526040113556504708) (lf 3506557) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472891) (lf 121510733373595) (lf 13577312604388730732592))) (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (node (lf 7315234859) (lf 13422362641) (lf 7315234859) (lf 7315234859)) (lf 55530505183301) (lf 55531981545509)) (node (node (lf 819742003734659206) (lf 3391797) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691421747) (lf 136351656640566) (lf 3691421747) (lf 3691421747)) (lf 129206509461699) (lf 132506789404841)) (node (node (lf 14966841503) (lf 3375461) (lf 14966841503) (lf 14966841503)) (lf 136902151184567) (lf 8265082710607389065360) (lf 139104127639725)) (node (node (lf 100616656707747) (lf 12214255621) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808193998979228) (lf 6510321741) (lf 9445818464107209818288))) (node (node (node (lf 647215) (lf 3211535) (lf 647215) (lf 647215)) (node (lf 15906349229) (lf 11274616856) (lf 15906349229) (lf 15906349229)) (lf 56630151012419) (lf 1062977070777794724)) (node (node (lf 102814874558611) (lf 3178813) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363446580124630417428) (lf 126456722931776) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 9150634525732254580904)) (node (node (lf 1335331) (lf 3309933) (lf 1335331) (lf 1335331)) (lf 11584834534455803985946) (lf 565269) (lf 62129856897071)) (node (node (lf 31339370061863) (lf 15704563818) (lf 31339370061863) (lf 31339370061863)) (lf 106115691405471) (lf 6510338139) (lf 17249018089)))) (node (node (node (node (lf 1597603) (lf 25636487230) (lf 1597603) (lf 1597603)) (node (lf 8560081976655523119240) (lf 12886007872) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421857) (lf 141302345490653)) (node (node (lf 3422724115) (lf 3178789) (lf 3422724115) (lf 3422724115)) (node (lf 12819226791) (lf 123156577386536) (lf 12819226791) (lf 12819226791)) (lf 114912455614661) (lf 130857387475110)) (node (node (lf 10537361557) (lf 3227975) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552431766) (lf 125359358771296) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731143) (lf 129758144315562)) (node (node (lf 55528894341157) (lf 3424633) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977645) (lf 1794139) (lf 1080995317913600174))) (node (node (node (lf 1368199) (lf 1157563659344281792) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 16912449543) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 6778806307)) (node (node (lf 3557007381) (lf 3244331) (lf 3557007381) (lf 3557007381)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (lf 58829040083011) (lf 66527500738601)) (node (node (lf 4228112407) (lf 3227993) (lf 4228112407) (lf 4228112407)) (node (lf 31339638497305) (lf 136355146301546) (lf 31339638497305) (lf 31339638497305)) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 56627600613411) (lf 3408255) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021037) (lf 122060556427418) (lf 141303419363561))) (node (node (node (lf 1286289) (lf 3514795) (lf 1286289) (lf 1286289)) (node (lf 4094009381) (lf 15033573472) (lf 4094009381) (lf 4094009381)) (lf 112713432342723) (lf 13134568226422340206660)) (node (node (lf 3825410069) (lf 3522869) (lf 3825410069) (lf 3825410069)) (node (lf 3959873587) (lf 119859250413626) (lf 3959873587) (lf 3959873587)) (lf 1053955576194228418) (lf 136905372803301)) (node (node (lf 53330676293663) (lf 3506533) (lf 53330676293663) (lf 53330676293663)) (lf 136901614280873) (lf 745555) (lf 139104396091597)) (node (node (lf 127005875314855) (lf 12885426181) (lf 127005875314855) (lf 127005875314855)) (lf 4362592315) (lf 8389369933) (lf 811059))) (node (node (node (lf 1695879) (lf 3326223) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 12885426200) (lf 3288719399) (lf 3288719399)) (lf 13490512067) (lf 61029808365607)) (node (node (lf 120407194820755) (lf 3211583) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 138551351017536) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432133) (lf 61030211084387)) (node (node (lf 2886000675) (lf 3309935) (lf 2886000675) (lf 2886000675)) (lf 103916399583387) (lf 1818822) (lf 61030076833871)) (node (node (lf 57728186064937) (lf 16644087928) (lf 57728186064937) (lf 57728186064937)) (lf 105015911309471) (lf 6376087583) (lf 2072701))))) (node (node (node (node (node (lf 548883) (lf 1711436585126035516) (lf 548883) (lf 548883)) (node (lf 89464347826477860678582280) (lf 196615) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 860289795624386718) (lf 15101321423)) (node (node (lf 139273) (lf 3375385) (lf 139273) (lf 139273)) (node (lf 7449468971) (lf 15435874328) (lf 7449468971) (lf 7449468971)) (lf 13893165251) (lf 13208364209916567142438)) (node (node (lf 1286173) (lf 3408193) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835947558) (lf 128656283091016) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906611405) (lf 61030076801099)) (node (node (lf 11208532131) (lf 3457393) (lf 11208532131) (lf 11208532131)) (lf 103366643761306) (lf 794697) (lf 7449927727))) (node (node (node (lf 565253) (lf 141304224751857) (lf 565253) (lf 565253)) (node (lf 32438613270563) (lf 15033491552) (lf 32438613270563) (lf 32438613270563)) (lf 141300197728417) (lf 141302345474257)) (node (node (lf 82814444134824463330082835) (lf 3162407) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416622121) (lf 136350717116456) (lf 35737416622121) (lf 35737416622121)) (lf 128106595147913) (lf 57731273498665)) (node (node (lf 12684861589) (lf 3244363) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813337) (lf 138553498501216) (lf 31339772813337) (lf 31339772813337)) (lf 16040730831) (lf 62129722712141)) (node (node (lf 125905424130211) (lf 3187075) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810925) (lf 52232909840411) (lf 62129856946225))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053937981860438178) (lf 11275477032) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 7181459491)) (node (node (lf 30238247673875) (lf 3309873) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030833321) (lf 109963377180726) (lf 132503030833321) (lf 132503030833321)) (lf 12175328513094859710530) (lf 66527500509225)) (node (node (lf 12819112095) (lf 3211615) (lf 12819112095) (lf 12819112095)) (lf 66524816023577) (lf 123709085573321) (lf 132507057873125)) (node (node (lf 56628003266595) (lf 1089553) (lf 56628003266595) (lf 56628003266595)) (lf 139101174472877) (lf 68725987057755) (lf 132507057856689))) (node (node (node (lf 918828892453732484) (lf 3178765) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992683) (lf 15704342545) (lf 12684992683) (lf 12684992683)) (lf 8412634141899923931268) (lf 15906709733)) (node (node (lf 50031738724379) (lf 3522871) (lf 50031738724379) (lf 50031738724379)) (node (lf 92484965266054652776169490) (lf 131953878499386) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7315497035) (lf 128108474212521)) (node (node (lf 87046200935750735069642768) (lf 3457383) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1531963) (lf 680005) (lf 9298226494919463764140)) (node (node (lf 6715398561535624495238) (lf 15033171973) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4228341807) (lf 139103053766861) (lf 2039989)))) (node (node (node (node (lf 1335429) (lf 17249050813) (lf 1335429) (lf 1335429)) (node (lf 128105521160359) (lf 12080021511) (lf 128105521160359) (lf 128105521160359)) (lf 96716463925156082222497824) (lf 1008928926708908190)) (node (node (lf 1187977) (lf 3277083) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 16912449560) (lf 11879702699) (lf 11879702699)) (lf 8486430125394151096454) (lf 128108608413863)) (node (node (lf 4093911069) (lf 3547567) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579116744491030) (lf 123159932829786) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436465223) (lf 13355938164155175485482)) (node (node (lf 1351717) (lf 3424627) (lf 1351717) (lf 1351717)) (lf 35738222026781) (lf 598041) (lf 132507192090799))) (node (node (node (lf 1613957) (lf 141304224686273) (lf 1613957) (lf 1613957)) (node (lf 10994520702001000833058) (lf 15436144742) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 1153045214564941984)) (node (node (lf 84672462880915) (lf 3326247) (lf 84672462880915) (lf 84672462880915)) (node (lf 62126769446957) (lf 105565196386356) (lf 62126769446957) (lf 62126769446957)) (lf 936859236700815496) (lf 66527500755017)) (node (node (lf 2214846491) (lf 3211601) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023607) (lf 136354743648356) (lf 66524816023607) (lf 66524816023607)) (lf 14966972615) (lf 59930565189677)) (node (node (lf 6641602578041397330052) (lf 3416479) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557187765) (lf 12765570287405265141786) (lf 111225344864161882050265136))) (node (node (node (lf 368657) (lf 3260675) (lf 368657) (lf 368657)) (node (lf 3288703019) (lf 12215001142) (lf 3288703019) (lf 3288703019)) (lf 1613893) (lf 57731139264549)) (node (node (lf 10671546515) (lf 3227955) (lf 10671546515) (lf 10671546515)) (node (lf 8855234388183685070992) (lf 126456051843126) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206375243971) (lf 128108608659625)) (node (node (lf 14966579355) (lf 3490145) (lf 14966579355) (lf 14966579355)) (lf 101717107974313) (lf 132505178579145) (lf 130307900350669)) (node (node (lf 88859811084653856798556166) (lf 11275378728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808194401697964) (lf 6241869853) (lf 9445818464107210014928))) (node (node (node (lf 647175) (lf 3293453) (lf 647175) (lf 647175)) (node (lf 15906250925) (lf 16644186232) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 128108474179749)) (node (node (lf 10404368998033204142098) (lf 3440955) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 29140480991253) (lf 119859653066816) (lf 29140480991253) (lf 29140480991253)) (lf 6241755205) (lf 136904835670185)) (node (node (lf 123708011454621) (lf 3441003) (lf 123708011454621) (lf 123708011454621)) (lf 34638576115739) (lf 5570600981) (lf 7584211051)) (node (node (lf 26940786663461) (lf 15435874309) (lf 26940786663461) (lf 26940786663461)) (lf 96111964126363120197550110) (lf 1135028616763637916) (lf 138555109966004)))) (node (node (node (node (lf 1597575) (lf 1153060608667254972) (lf 1597575) (lf 1597575)) (node (lf 128105521225897) (lf 12482723847) (lf 128105521225897) (lf 128105521225897)) (lf 11806208975238511067168) (lf 6510321745)) (node (node (lf 1204243) (lf 3211553) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 105564391079976) (lf 11745452199) (lf 11745452199)) (lf 44535120453641) (lf 1071984270166769830)) (node (node (lf 6241624093) (lf 3227973) (lf 6241624093) (lf 6241624093)) (node (lf 104465954168998) (lf 131956025983066) (lf 104465954168998) (lf 104465954168998)) (lf 6375989323) (lf 130857723322570)) (node (node (lf 29140078370853) (lf 3252619) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 8120967193) (lf 131407411994799))) (node (node (node (lf 581639) (lf 141303956119745) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 16107233392) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 6913040483)) (node (node (lf 29139004497941) (lf 3522857) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494649641645491191824) (lf 125356405981236) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1044949476249731208) (lf 62129454227529)) (node (node (lf 2080595991) (lf 3424597) (lf 2080595991) (lf 2080595991)) (node (lf 35737953542185) (lf 136354877866086) (lf 35737953542185) (lf 35737953542185)) (lf 1712209) (lf 62129722662989)) (node (node (lf 8412526040113757855876) (lf 3539325) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103916399665325) (lf 122610245001371) (lf 132507192107241))) (node (node (node (lf 630813) (lf 3416479) (lf 630813) (lf 630813)) (node (lf 3288703013) (lf 13422960712) (lf 3288703013) (lf 3288703013)) (lf 6778593349) (lf 59930430971973)) (node (node (lf 1677910037) (lf 3424565) (lf 1677910037) (lf 1677910037)) (node (lf 3959857203) (lf 138550679928886) (lf 3959857203) (lf 3959857203)) (lf 129207314800843) (lf 136904835915977)) (node (node (lf 8191210140627843104918) (lf 3391845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297257) (lf 8855378520966094717072) (lf 139104396091621)) (node (node (lf 127004935774371) (lf 12214902838) (lf 127004935774371) (lf 127004935774371)) (lf 1564735) (lf 8389402717) (lf 9445818464106941382832))) (node (node (node (lf 9961593105864873607174) (lf 3244303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8707709976289488486564) (lf 12080021528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027628456416746422278) (lf 1892455)) (node (node (lf 120407060603027) (lf 3277117) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464594523139899412) (lf 128655746220096) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 9150666052579047833768)) (node (node (lf 2617548835) (lf 3342701) (lf 2617548835) (lf 2617548835)) (lf 11584825526706189451290) (lf 6241689621) (lf 7584211023)) (node (node (lf 31339370061861) (lf 16107044869) (lf 31339370061861) (lf 31339370061861)) (lf 106115691372719) (lf 6510338127) (lf 17249018041)))) (node (node (node (node (lf 873787397950718084) (lf 25636356158) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118005452542083208) (lf 13422362631) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171377) (lf 123710025212065)) (node (node (lf 1812127763) (lf 3195173) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 125355600674856) (lf 16040452263) (lf 16040452263)) (lf 128106595147973) (lf 1908841)) (node (node (lf 12684861595) (lf 3342663) (lf 12684861595) (lf 12684861595)) (node (lf 104465886920854) (lf 126458870415456) (lf 104465886920854) (lf 104465886920854)) (lf 7449862223) (lf 130857655943338)) (node (node (lf 88253503491431971867082756) (lf 3449251) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738221977629) (lf 52233044189259) (lf 1080995317645164718))) (node (node (node (lf 1630343) (lf 1157563659344150720) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 16912539772) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 7181492323)) (node (node (lf 85771907383428) (lf 3260715) (lf 85771907383428) (lf 85771907383428)) (node (lf 106114751783081) (lf 136351522422836) (lf 106114751783081) (lf 106114751783081)) (lf 58829979623499) (lf 57731139051561)) (node (node (lf 6375596055) (lf 3359067) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119913) (lf 138554169589866) (lf 66524279119913) (lf 66524279119913)) (lf 62128917192777) (lf 68726792429645)) (node (node (lf 30239724216359) (lf 3441023) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021021) (lf 120960977551514) (lf 132507192074417))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (node (lf 7315234853) (lf 15301640209) (lf 7315234853) (lf 7315234853)) (lf 125907571876035) (lf 13134568226422340206628)) (node (node (lf 84626873552489231146975240) (lf 3359031) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3691405347) (lf 123157785346106) (lf 3691405347) (lf 3691405347)) (lf 1679437) (lf 132506789388489)) (node (node (lf 35736342732825) (lf 3539301) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184553) (lf 680003) (lf 139104396091565)) (node (node (lf 100617059360931) (lf 12885991488) (lf 100617059360931) (lf 100617059360931)) (lf 4362592311) (lf 8389369885) (lf 679987))) (node (node (node (lf 1433759) (lf 3490067) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 13422362648) (lf 4228259887) (lf 4228259887)) (lf 127007083520195) (lf 61029808136231)) (node (node (lf 120409073901723) (lf 3277119) (lf 120409073901723) (lf 120409073901723)) (node (lf 1499191) (lf 119860189937736) (lf 1499191) (lf 1499191)) (lf 14832771277) (lf 61030211084363)) (node (node (lf 3422871587) (lf 3342703) (lf 3422871587) (lf 3422871587)) (lf 105015911211163) (lf 1818774) (lf 61030076833839)) (node (node (lf 89462576903014139050622984) (lf 16912449541) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 864796144299327662) (lf 12913153249393756454942) (lf 68726792364093))))))
set_option maxRecDepth 524288 in
private def p2466980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbd267dc1c30d05017602e805f0fc629ba42bc1c30fc21a0c42b898c99f30f7c6368cf7860e33d64df88e3933e238a679c9bf19e3267c4b24cef83360bc45fa8bc090c31f844c5886111a6255417a85750cc1017e2c88a4280bb017c02e85f10c0217ba676c38b100933ae15887ac99d31dac3e94ce78ed61a02672c76f1035338e5d1865e99c3078c34e4cdf83c61a6266ec4dd0b71336e26e85c0921b2714209885f90be243266cc4dd0b7d335e5ac8cc099ab0f7c1834cd385ba0c22668c1ef0f592d665ac8958999f0d3421a4ccd88aa1972665c5f30b7133263958808998f0f641844cc58bae2002661c6390e5a116432e4cc18e56200a65fc307186a238a65ec6390e461ad432e4849935221225c8c53f0ede1eaa425c84b08a62e425c3cb8700ed32ee16a830899731c3c38684e7098932de05b82f2996b1dec3414cb386760b5c1c682f09963077418f486790ce016a5adc3d7103926765ad899c995f0b6c4224cad87ae0e02423c4570cb92116423884499570e844024ca985ae329e05d82f2994b115c651c65d19432d6c4ac497d80ee1e2443d894912f9327e114822d0b5616a407380eb098612fc5be482187ba2082491c9a712450f4622484f708d50f3e1e88061079d327631b8639166e1e2c59e4c9b900a26ac43089b916d531462a88c5092730f2449c4c998f26078434a4c9786a60c5a64ac16f0bda18ba63fc48d18fd1d9e28380670bda1d9a649c50308c932462458c910d2616143c9879101a60212648c01d09161a4c34c879303cd323e281846a9917322c6478a990d722c0a647c6c50d6e2a7a646c7930fad322e5968b090d7e2a92644cc89160a1afc5504c898d4a1a9c54c4b8f8bd22e3a643c487089925ae40489ab10c225ac4c5870b0b4a1f82642c4830d2531c663882f4916b181c315485b916a216c4d087f291bb1dac40d487d91ba21f43f94c838fb20a543e74c818c0e12042c14c7f8f221a4a63ec4850b0131ee0dc869c98f30f7c40e4c7792aa1dc443089b9104931d64008c7397de26aa634c7e313fe1f944f5869f004e009463486650e6a27da638c2d513a931be4dd895498db0f7c40f4c6b97862552634c69f0da21b74632cc6513dd319e40e885b138131965f489ea91ff01dc1f7887912f623fa47ac51111e9300e1ac8c0290fb217c4d2485580ee215443e4c63872e0dca630c2d513a1317e2f98c5d88de161262dc10107111d663ac8066916f217c45b4c598f0a206a459c99f1165315e40f8c5597de2552629cc4f10092fa6013802517d131463ac87d898731d7461c4c4f96b2235a626c7710c6e1a02625c6370d09312639a8664988f18dc3b886a10d0531161f883189887077434a4c41890a1a4a61fc29d010930f646a890691eb144c40d43ad91ea0eb246ac9af11a930ee300857e92af26bc4ab4c398ebe019a61bcb530ee22f3a61acbdb103930ce24285828d131dec3444c3190b22672445c9a7111530be4ce899f121130b640f851f103921d603b80ef10ea22364d4888c98571cd43508bbe97972f2c4694c29876a0e0a613c54b0fa930964d089670d05308e1c88804984323641028c1f90b622d260ec7e111a626ec4c54c1b8c16135c2e04c1991a621844dc881a982f17cc40d4c15900a304e4cd8c11935e26b2607c6090afd30365ba88d298171dc44ab868310af215c4b14c098be615fa603c34d063130162a9863297cf2f9c45a4c03859610d2600c38d06e12ffe1ab831a97fb13642e04bfb90be23725fcc9bf177a21644c74939878e019a42ec85d12712fde42b89570cc124d64d7893497eb256c46c4bf38c7e1dec3404bf193322fbe4dd89b897db2f0c4cc4beb933a267c4c24be98c6e19825f3c98913412f962a5863097c70f7420848ab932e22aa5f0c37111d721844754bdf85ae2f76012802305e9248642e892097b7267c4df4bd98fca27aa5ebc4850d312f5643b891d932e24725e9c63f0fc12f462378680979f26645e6c861137220725d0cba111a92f2e43089b9103d2f2644788bf92f622fa5e3c2d7072e0bc25e2c2d5064a070c17a868511a62f0e4dd89609783115c3304bbf8c6e197a5dec55d0fc109ee13d822e975714c45d54bbb84861c7a5dcc6390e461c325dbc1d70db21a625dac78b0e3d2ece31c872b0e152ec631c872b16ce1c2c5d7c9ab175b26ec4b54bab854202125d4c6390e1d2e9e27d85be974b08cc1c24ba392ae2e864d7899a973f2a0c05d8ab4973b0c1c34188e512cf26244b34b9b8392072c5afcb5f00152e6608085bc972f0fd41c1495b90b6256a5cac19b15392e4e0e18306972321240054b7b801606745bd4b8f8bce019a5c6c3bf16dd2e2e38c871f04ea13ec0334b89853a06325c3c875170b016c434c84b10d12e0e3b686829703211c05a8845908a002a5bfc4d90e392df60058b7b80b621144d3886696f30c1c5bbc99916eb26ec46f4b738d6a197a5b8c0770a8221cc4d3892c96df1d543a9806696db0ebc1c14b6b87ca20725b4c73516cf0e844014b65890a15f25b1c47b16c3134c2264b5f80ee21244d4887496bb21d403b4b5b90022d6642c89b096af112438b4b5588de1a125a9c6a90fe52d460ee8698969f1ad43f94b4d95721aa455e4b4b86762b125a4c329065e2aba5a3cb47165e2cdc3508b40968f2d1c59486a916592d1e35186b51669) (ReplayFast.packedGroup 6 0x7a4cbca1d003d265650a801e932728fc00f4991944e007a4c7ca3b003d262e519801e92f7288400f49539422007a4a8ca09003d2526517801e928b28ac00f4941941a007a49fca19003d240e502801e80f701ec00f407980f2007a01fc03f003d00f601e801e807300e400f407d80fa007a01dc03b003d016e481805a8017240c00548c992062322452c903114922be48188ae80ef252403b485192922142494c9491251226e4a4889a90db25ec436485392f6214a427c97b109d21ee4cb887a909b265c426493d932e24f2450c9971141220e4cb888290cb265c432488193522202492c9a9124922ee4d488ba913f26a444f4649934e192243fc9a710fd23ee4d388fa9173269c45c48a7934e229a465c99f119524464d78d64888b26bc222490f935e2502476c9af11d9224e4dd889291e726ec49f4119921e0462053c90f014d234648788f290f3254443c487192a221c2467c95112891f864ca87e0919b264c3f048cb931e1f82449c98b0fc122464c887e08c93254c324444592221112173c8d105cd220646682e690ff232c173487b919e0b9a08cc893023121e64488118814f2204053487190fe029a03bc87b00ed21b643c807680b721c402d486b90d6016a429c86d00b5002e429800a90a32144005484f909e002a426c84d0015352e3508d4a9ae318e45de4cef8d7e33ba635c63718d5324600b8c90973700d45cd4d3f8d5634fa6a0c0171a811a2631f86889ad300fc6b84c6f8d4e31ba64ac8311929032e01980ca856f022c15b42b581160ad215cc08b05710596044816482d302240b441678112059a159c08b0565067e012819e834300940d041cf806a073a0e6c0350399074601a81d088ef00dc23b4479806e11e222dc02708b515060468540808b00840224543811a150a023c021008d324e1328d9e991f02546b4455b805e324a2acc02f191d155e04a855a891f00fc2474469805e11a22aac0950aa90b3e04a8558817f02542ab402b805602fa049c093059d0b3604982cc85a7024c1694171812205c2024c0390091012e01c804a84f7093c13d4173812205ca5d5c03f1755035601d80d483d700f40f541e7807a079a232c02f08c9030e01580c285a3024c16841b7805a06da0f4c03d03d111ae017846a88cf00bc233446d805e11b20dac02d036906c601681b0836700b40d941af805a06ba6c4c0911b11030601580c09abb13dc6ae43d1805e0f426eac1630672104a6e9c12b0be2374603283d49b9f123434e4bd3937220724c6c9af131a2f4a6e6c7d10a4e1f62249c4930f55372e34c81b9197d372626b87950e2d262626b853492e326244b84dc7890a12b26e2c29b0701370e1f5881c9b831c4c2df4dbf85e2235e4cf88d692db26bc4b64dbd823610ba6ddc14f070536e63a5874d00cd36de11d838090e721cc03b4db5875220126d9c28d05160c1a6d8c3ed1b5f17e440f4dad822a0bca437c05b129221ba6d5c725100536a63e885010fad369e0b78430909321240054da5856621a602d88691189245e4cb89169b4709041c04da187160e0248ac9a912290306055811d0181367e0c481b49b3b062c1c04d9b93721eb26ccc5c71001365e292857c9b2b072432186829b271dec40d4d9184860e026c7c47d0b01363628084ae9b1717cc2be4d898286046c0b94d0f82360e0a4b0cd0f12c1361e37787fa9b0b121c2be4d8389aa11326c0c8390aa61f5a6bfc537096935f63d688030ec730444c1475b87120e0408f8b8a8eb31d6c3ac47618ec201943b14919934e24626bdc1dd062d35e60ee8c969aef1ae46754d7585ba0f941b94d7396d6207461ac3dd15891d960f1831e8803018c030876487ff100403f83fe92cb30d44b24be3953a2c8c56f82b117c535c61fe8baa9adf17ac2f680668427085410984b6879b018c03283cc9adb14fc3b686ab0e4a1eaa6b5cae507222bda6b4c5010aa9359e19582dd07b20c1a6b2c98d0fc12e7631f8b9c987f00f461f4d6385ae0b545614bbd88ae2ef432e895b1321357e0cd8d5f18dd358631b8639166521ce4d388729abf2fd41784d5d88921372635c68118d619726adc2d705e1356639588009aaf1c844004d558d4219726a9c095012218ca49bc99f126d35463d589ad1305353e63a8ce494c31f945304d4d96b2197a4acc99f12b1319e4b883dd18cd22264cf88889a8f351c4e04d4b8e6a313468888009a9318fc3bd8cfa98f71dac63d48e7921e239a6a3c9670d01336e00d80ad19b535161f283089a870d4c21a4d418036122c06a85849a7f18dc39a88469a7b1cd44004d3b8ed61c624d6c9af135934e6237857c9a6f066c17a4d3597e2206a699cd2d103d34c631b877117b71f8440d8bdb131d34be1eb8316935b26b44004d2d97e21fca695c48b0af934a64e087b3130f26244c34d2787ba2072692c7231a41348e36f87d89a4318e432f487790ee01da4a7c951129d347e39288009a3b006c0808cda9a372ebc3864d1993362d4a68bc355086534561cb88049a27062c1234d11978626aa4dcc9b91a1f26ec4c04d0d8f3e1c5a685cc73100934264008d0798e6206a4cec99d0fe52536608894c9a0b1db431f86809a070b541784ce788de339a637c19b177d237e63788de90b3259442c8d01937e206a67fc7210cb92f5623b8bd500ed023e04a808f090a1b5c25a4cfd8176)) (q (ReplayFast.packedGroup 6 0x65c0778ed5816a0bda769c2d7072e3b3c6168e45937e26f446b8c1111da39d47128d1506e61774722888b10cd3b3e16b839710da21cc4478ecf1a2a200c2ee85df10ce3b46712825517c32f844694ecf85ae26c44d588d711d639141b94eab8b3a0b5c1cb85d71a2a26c44d588d711d62fbc1b98371103a207c14385f30bf217dc72585870b163aac5228a0b153221b4447857d1c8a12141908aa10ff61dc43748aa49d570a1c4d888d712b226ac2ce82d7072e3b3c1908a41140e27247308b5d03361fec17b869f016a3aaa767c28711ae0b5c6ad8e2505e639140c88569111e232c45f8ecd8e1208c2763c0bd05ed391616b8e7505e602d40774c498bb20f941ee8e4518922a745658ec71d970cf45414ec992ce2242763caf106aa2a7416b83970ff61f9458e8a1116461ba43688b01163e3b1631b8cee9d871f9458e4ec18dd21fea624cc491d7f162c53a4ebd8fca2a7a624cebd067a0c842eb8d151362235c4ac82d7072e161c7308a7f03361fec17b869f0dd215d46248a8a9d7b175c68a89b111ae0b5c1cb89e305e63aee05d8e609d731f945794e618fca2a12722ce611c8a2a72730ce611d6f2c9475ac59115053ace11883769cc33a542eb8d151362235c16b839705e602ec2c48a8c8bb317647304eb1957a1dc455c4eaf95761dbc55e4ead8b122ad2755ce5510953aa63698c409d4f121434e484b9d4a224c33082e310953a9631e863b10913a8631e81d08bb317647508b269d470e341ee82d711a623ac5f7837306e2207440f813b050e147c4a5c855129617fa750ca9d0fc61fa458e819b05ae2c9419f86bd0fe6266c46a82f51d3f02ec5414e9d96461dbc5904e9b8abe15844244e9983160912604c8e1137a0c2440f80c5181137561c68dd49d2f224c4aa865e9d2b0cfc749c33d15193a460f1848d1cdd392e2c48e4a9d1f00c401a82049d1b021c04582089d170a0414582009d131fa452f4e878fd22cba705c3091b66382c0654e8581760bd40cd87e915e53a0e73b82309d03115c3324e7f8ee22bd273ecaf719ca2be273dcb2d0ede2caa73ccaf70ede2be20fcc7ab03f21ec273bc55f0c8a232a6eac0bb1baa30f4179423984721c6273ac2d7072a39ce05e82f29ce305242184e6f802e004c01e4e6d8e1a139c3874e6b911a22ec1188377013603ba71ec19b0c6e31bc3c38e3c9c2b18e43c18e149cd3059430c487d83361af443e8d5a9ccf066c3324e6596861dc459c4875850e21d2731c52b1ab9398655a8ac10fc6397e2c48abe9cbb19043218b5e9cb712143698e4d8f161a4a2ecc5891c9917562ec85d51709396619f8e2585ae389272bc2f51cab1f6c2b786609c9b3934729c58b151d39463b88b6a887b10f422d4e4f8fc62c62726c7e31c97162c5464e4988862f2c31c863d1092002c44b892b02ca1864270850d098d391e2af8561108939162c48aa69c871fa454f4e41817629d271fc565109934ce1ee83451a6538f63308b5d09e22e1271dc74500b625da71ccdf915261fcc5f88a3e9c6f298c5168b869c6b1914719c563122138c60e081bd16bd38be36387f29c5b1dec69acd350fe538ae65981f9082138a65538e191681389e15884109c4b0e4c711c19705e13886104820702ee07424ddc2b11375387e2b2856301d22d7a70ec92310cd386e42f89c49c330ac419b841097b718fc3bd8bda9c2f148c2aa4e158cbe2d743968b849c270fa41f38b869c230b747024e0f81d62df2706c2d71221380670080ec9c17220c43b4e098fc62aa2703ca3f1c0b24444de4e038c6e24426ffc63b1bfd2f2e1ee8bcb13b538064468b5c9bff18f45af4dfd924a131a6fdcdfb068a0cec5484dfb952e0cfc5574df99bf20ccc19f8aaa9bf32a441948a9293b70e344ed4df785ba0c1a6facb250b8e2c626f9c5250a5e12d229ec2430eb514e629e8539170d37c66f88a93069229e26f8c335066629d26f7cad10e562b326f6c14902e537ae14d829f031937a60f0869c9bcf2cbc6608b3c9bcb090c6dc87189bc736e438b4de1810614ac38f89c70489377e01f803b0b01377653d8a3f14f132d631f8cb49bb703542c04c4d986a31326ecc3dd07ca2b1261ac81f147e30d26ebca3f15a633945684d9f8eda1c2a6b2c14f0205357e6b08c938e561972626cad918da2b0a614c6390cb928ae5158b3b0e562cb251fc3e5103d28ee5198a37946e164c2cc8a82946f2c042cb8a7e94672c945468595161528be35c86c3165d28ae39287351655289e58e8597150928860688318943b024c1378a1984c61c6250acd1510021cd455b4a11872e1cd44f18a0d989e200a504c0630205281601f803d0d3927e638b89c70ed127d656a898f03160c5a4d7c189135d27c636187f293c7066c5e349df8d422a824edc2d7066e066c17849d789b211324e3c71704d21c7a4ddc163068610624d7c265035d26a60cc8bbe934f1a9c6af499f8d42313200fc9f9003d265e4ef8996932b275c4ca49939402264a4c8c9e91321263e4fe898e931727d44c5497b93c625ea4a9c9d312a525464e58950929327c44a4494593da25124a0c9cf128124fe4ed893e92070fc46144085938e240a01cc029007100b60168c92809300a4024404b8052012a022c0870089011e0438046808b00c402240478062011a00bc0170109005600a80848027004c042401f946e) (q (ReplayFast.packedGroup 6 0x3b0a322c19b1daa3a9230ac86f11820e5c16b8ee88b9319047184539953a296c51282d706ce20ac4138af116460f741c6833717c62424483890511ae23b45f78e251ab60dcc1b8881f0a2730b440e819102760a1c25ecb5d0ede3c0a0b2cebf1e423adc1a581651dea0e5c79a8c690bf217dc2eb8d1513562fbc40e8a0714820b5c4d588eb06e20a1c1b989b111ae3ca403b886d16ba23044478ed70ac23a6c07781911d8d10f66278d1482cb0e5c16b83dd02ca175c68a89b111ae29f40fdc33d194d059641a81651e6a175c5208a0715160b5c1cb8d151362235c4d588eb136625c44c38819087a07ec25e873d055a18543d844bd85ae34544d588eb072e0fa405e85f71dee22342fa80b501de0ddc4d888d71e5226cc4b884bd030a15a446541fb85ee07ec0fb819b0c2a1ecc79b443d85ae0e5c79485f5178e0bcc7128e75032202d425e4227989e0bca0b2c3971e6a3c8c4d889ab136a33c45f7894f10361dac79381650b8e089c01b8a351de6267c2c38a2d1e3e287a113c9ab17de206c16b89b111ae3ca44da894f11e60f741f383e90aba17246ff88cb0b5214e479c84430e0e01646fe8ef682cb3c8c16b83971362235c4ac8165146a3bcc39a819b0d720bdc2ba8e6682cb3c8c4da894f1e4e26ac5f7881b11d626c446b88b307ba0f9c1f283e9072e0b5c0b2805500b2065c32285d7016a161c21e8ef710aa21dc788888d12622194455861901de01142a183770ee20ab43d4822703a2080a21ec7771515059679189b5129e3c9c4d58bef10360b5c1cb89b111ae3ca42eb816500ae02f417b81910336161c21e8f391ded10f649b89151d36232c21e857882cb206c16b839711ae3ca41ee83e707d214e40cd82f7016a15a44658ea5112e3bdc0b285130c3114e679c85391e6d3c9e2eb8f269e731ddc79bc7e516593cd61cb82d7067a3c8c799c9b11e63235c6534f238bae3452774cbc71dd23c8a6a3c78508e6351c62c4f2f800a026c32282309e5b30446044f2b855a1cf43d64f298046009417b4f27811a022430c4f25844a1dac3bc8231118221bc38c8a669e470ddc0c882309dff0ce477f4f219d6e1f8c7294f1f8dae310278ec8d912ce267a2eac5871619033673780cd063114e65ae886d0baa226429c4cb7867a32dc7128b849c330f741c68e189e370f7440f464585ae0e4c3224f198a521372734ce690b713c5e7258b249e27304c68a4e87937e235c05d82f503363a1a2e4c5c91e253c5659e8639165d38ae1c68e2a9e27039c2d54e69829e16fa29cc5391cd13c460b28f0f90da2262786c1e50d393c2e0ef83169b5b0b5c6d64eb79c963ada784c6cd188121d616b82f306e60dc405a813b10e936b61ca8dac9e0f13cc5c24f0596ba3c0e45d82309e03064417a4cb785ae0e5465b4eff85ae375277ec377044a1c6277dc9db1d0d0d2e1a58c489df30e64401825506e13bde1f483e716b93bbe3a089a89a8b0b746a24eed87ba37d25bcc6b103862de43f94dff936226ac47985ab0b5203ac1b785191bfe232a74fc5871561392627a85549beb0e440b184129893225455a48e99496004c00b801512a522562c58a7689c31f9455b44bb897616a21a5cc490bb222542708a9d148a282c54d85c71dea34541f483e507ce0f744d588f317de17d440d855d0b1616a428c858910e623a41a544e1912a31242ec833d09c22a0c77a8a8098d3175c77744e1912a0cf45418895067a0cdc19f83211892176427085d71a2a26c44d589b511e6253c54085f512b20fa416b855d119616a42d580e701d6161c3fd8c691cc218dc7248a2d0dae287a270c3e707d20b5c58c8df5147229b42ae85f51a2a26c44d589b5119623cc5f7894f0b5216ac40d85190e0e110c073885510da24ac44c84c702ca138430c489598920b5c2ec8397112a2a7452289cd14162a6c2e385f51dea34541f483e7136226ac46b88f317de356c179881b0aba02d446585a902f63bb244acc490bb2225458782d7072e173468a89b111ae3a7c17948959892176416b8397112a3bd44f28a2314b2175c68a89ab11d62fbc1b8881d103e30b414385f91d9d3bd62e385f51ddf3454501cc73103d225677783dd07ce0fa416b83970bae34544d889ab136a235c4798bef129e2f746ad8e751c4a0bcc4f18191016a02ec77885f50aba206c2d488cb0a321c1c2218895098e24ac02d8a030015225602884e10c32059444a88731de71f945144ef18fca2c42777c3e707d20b5c1cb85d71a2a16244d889ab163227ec51c8a6d11ae23cc5f785f50aba356c179881b0b52232c0c880b51ddb14642218b5e826f04dc04f80ee9dd718dc35386609dd304e47224ee7802a2502772c015131d3b4616b8ed09dc72d644014ee18ef62cda76ec81b18b21dac59b86d30fa21a5438c82910592078c1224645832e0bda25ec3e707d20b5c1cb85f7103221dc5ae884d170a39ac25e87310c8a1c2a76dc70504613b666ad8e251d9706445be4eab83020742722c2d71c4a0bcc429809b111e03ba624c5d918923aac54e8eb71c8a3b2c76c881f1db626fa76cc2d7072e04ec76e83729c8b3adc54e859d1db23b2c52d89e705ae0e5c76f8e4510393b7e16b8397050e0dc476ec8ef1db7235c4f18ec29db32a7452d89e7144a16747658ed29daf0b5c4d889ab11ae232c475837306e20614384823100aa) (ReplayFast.packedGroup 6 0x2462c68b0280bb354c048809500ba18d2617cb410bb3163458440e58c7618f479b4045808a3c840728b4315fa32dc1ee8c2f1c4d039679080e51e063a1477d8f0f1e21039679080e51682386c57d40e59e42039470d86c313e227745298a1b133626644ab88d517de396440f881b0eee1fa4579887d072a3a3c70940e59e422be41ee8d33103e26fc4e288d71c5501161a582d7019a0d9c07285f30bb201145a287e9165e3a1c58c855d0afa11bc2428b37134718dc764899e90c718e44494045808a397a2e4c4db13f1011619f89f11336235472c82d717ba268460f89570d8612440668e750fd217240cd8e8f1d1a0bd45c280bb1caa218c48880450c7618f410280351e6d172619f89f11336235416b8bdd1342259c4d186c30be60d9c7438b110bf617f42ae891114be28a42be857f08de12140628b2910e21722743cc950bc63cf42de816d020602b461d45c98ee2172434348718aba0b5c05a80eb10e138d63b7881c8bb32d045a1833f0bb2266c71a45d9867e27dc51a840909220b5c4ab88d51cb21fa4596819b0d7a0bd43f980bb1caa02d44d089991096307c43188c5008a0824102827d056d039677a80e5147a29c45a28cb7133626645f7881f10360fa41f3876b0ee21ddc5ae85d9167103960728e8715193cf62f186010c5d3cee2a0805b12613b1e16b83951d8d3cde16b8e251cea0bd45c0cb8110cd3a3e22c87371ccd3a1e16b833f0d8627c44cd89a11332255c46a8c1f17de2f7440f881b0eee1fa4542819b1d1a0bd472a80b51d1e212c77b40e585ae0cf42c880e51d0e207a072c591067a0b5c0728e8710350ab6391865c81cb0f941f383e914da28e44fd833d05ae1dac3b787710eee2cdc77b88770fd222ec45580bb165e28bc0cd82f511b2234c4ad8c1f11d60ab4242869d037208043d38e670cbe116431e8ea51c2608c4072839506ed3cd619e82d71a6d3bd67148b409c6b1fcc35e8ef49c531644545434b85ae03341a58f351e42144e79b8e351c523cec51c8a6d15f60f742894f3b93e2269442f8f0f1c4e3ce62c68aec9c5338d479082d71e7228e45368afb16160f741c682b10d8a010c7148909120e241445988d711da2fbc10482071c4a0dcc1b88c2d103a0644145813b09793ce64f889a510be3cec7138f389e770f7479c4e359e420b5c5a08a3513ee29a457c8b0907ba0e3436387f31336266446a88ed17de389465982f306e60dc4616881d032204ec04d8109050e01dc4368b5d1092230444782311c6a03ba79bcf211e6e386c57d8f3b14f9386e1ee8e271c36207a79dc6c31a663ce62cc8aec9e6f2d0457c8b090d8e34ca79ac8311dd13c9e26b84d1017d3ba65868b450b322a3a1a5c0cd06963ba441e8f031d0a3c3c7908efb1e232fec46a89a5120e3c42790c33f066e2bea77dcf031d0a3c3c77d89a510be389c53e4f1193e238a277dc9f11df62bea787c3dd14f93a1678182d7067a3a147878f110fe628e45368afb0a2738a41c68909120e241446b88ed17de38946ad83730a260dc2788c99b11aa3c42713c38d1c4d3c4619e82d70fd207ec05d838d05ea066c5794f0f8fd228ba742c33d05ae0f7457d86c30fe6266c46a8e849e072d0419f8af9071a21f477ac7e9165938ae42f8e2a9dd320c472f8b449d4305f41184d37817634da72fc591151d0d2e1a5881f137e271446b8c3110be32dc4188e29067e1fcc19f86c31c5538a657d838d1c5138ae5a08e2b15f10d2e1ee834b137e30c465b883115f637ec4f88af8996f2d145a1833f13e10d2e1ee83e707ca0fa424882d7103632dc57e8afb1bf62be44ee8a5314361b0c3b887770fe63bdc43b899b13421fa443288ab12ae235460f8af31cb2066c43e83951c260d2c39b80450cbe3a841024cb790361dac4188a3d14e22d145a1833f0d861dc43bb87f316723bdc4cd85d9951e23544ab86c3067e27fc5388a3d05ae32dc1a58f0916610d2e0cd873705ea197c0598ea4819b0d2c0b28a91156a176472f80cd106a2abc2eb8c23136e217c53b84e186863bb2066ce5f0bb21ff40b28ab50696210455e80cd0be6138474f4d298ef20aa46944edf8bb63b5e1cd880489c315f42bf846f090a120423e8ab90ee213841eb83e515560d5406980d111d23c2c4a940cd869617643fe884102ca397c55e8ab50b0e0332668c39913a71cf440140cd956203344e9881e9497311c39a8cd1177d03361eb83e515560d54066881b13a726f460885d70fca2852066ca4b13a61dac3b88ab90dae1a5434981e303ca11fc24180cd00793b5615b825b0732200a75fc733100534a6694881c89c320744df8cf1133e138272fc1651cbe2ad2755c1c31bed3a8e32181bd0d050ab6156873903320804755865e9bff112427b846698d317d4559494d929a18625f1c55d0b512456432886a8f530264065453984fe081a0b2c2d706963adc0b28a2513ce296c54e8539164e0e5c3d4883515e20f7419b8be3103e30b440e8edf122a31a44d889ab136e235c475885f1cea0dcc209813b1bfb3c3c0b34c6994b6289468a85cd1d46276c7614be3866e0e5c16b89bf137a271446b8c1111da217c73a8d1506e6104c2e685dd025e391248ac39705ae0cf40fd88d317f623ac4db83731a2a04ec2e68ece9057061476d482791ae0bca3d4c34b1d6e059429c8b23164e2a74541833d1422)))) (q (q (ReplayFast.packedGroup 6 0x3bc00386490d5a1a1c50084950a81061646b8191030a0bdc2b688ca8c8b01cc03a8f2f01dd00c67048e1b1366261c018808d01161e9435c87350f6900c67048031067a281c70d89ab17de206c3bb82d7072e26c446b8f2912b20f9c1f48b5d0f4e066c35c87350c8a197a70fc6411195386e1cb88030e6a1e9e01884bb867a3982018c3e707d20e5c16b8a111de62f643d28031136226ac46b88eb11e62fbc5e382f31c4a206c67281910eee2d7445d823106ee042404d8b851cd621242e88e1f09751e963f28a5e80630e5c40187250e7634546688a1117b23bcc1f380311c261ddc40d89bf137a235c47685cd0c2900c61f383e507d20b5c6d6810d11b2234c60f88eb17de0ddc40d87710eee1e9c3d28e1b0462230445e803100ed386e0c8817d040138261cb82d70b42207c4df89bd11ae304468a87e5165a066c2b982f68b4329a44fb83d707ca0f9c1ee8ad315f20d5441b87fb0fca1a7c18b8b2d03721684434c33d151516860cd839713c623645fd8c1f136e080468a880304b63b542ef85dd10d112f602280cd1c1212f470d8eb31d2512f677d8e1b1d6629b451c89fb072e0b5c78785fb0bfa16844d889ab11ae23ac5f78bc71c4a0dc4715881d032212f22d0c5fd0bf60e5c16b8d1519a216842e885d306e62e144688b5d138a38aa787ce1b1d6629b451c89fb072e0b5c76788d31db53b3e1cb82d711d62fbc1b98e2b185a04ec76741fd8f5607f43d84f058e6a1eaa77dce1b1d6629b451c89fb072e0b5c78288d317f623ac4db8d151006334439d87251e1e2c642fd8efa9e1f170c1f28ad507ce29b44fe89fb0be6177c43388b9187615f42dc85bd01a2112c070803b06ee05d41184f059d660e5c16b8eda9d670e5c16b833f0d8627c44cd89a11332304446a88ed130e2fbc68a880319a23ca41788e2b1b5a1c8439d872503223acc1b88f2510393ace6d682d7072e3ca440c8e8510ce185445c85a11d653bf61b887011039386e70d8b409d2b0b5c1cb8e458ae60bca70dc33f0be6386c5fd89a50fe61b1c3588b0916ca2cd270dc39705ae07ec5454e09808a0e5c16b80cd1dea382440f89bf137a235c6188c1111da34544018cd106e20dcc2e1873b0e4a038470d833f0b9a2c6430085bc9c37043416b83971e522f1c4f8819114da219c45c82310b9a01c47224e099d2a0e5c16b8e1b1c123b6e0fd8a8c9c130f9c1f283e913e226645f7881b19ca1dc477e8edb1c113bf63bb87711c4a0b5c5ee83e707ca0e5c36189f1133626846088c1f1a2a200c6d6873b0f4e21ac7098031915600c47104efb8ba2174c7094ef79822173468a4edb94da27c42e68f129c7326ac47985a89c132f1c0c88e2514da38244f881d1133638e44544e4391a226da71cc2d7072e0bcc60888ed1a2a36b47354e1b872e0b5c4698bfb11d62fbc4db89a5103e206c6728d15100633444f8876b0eee2cf4390873b13f628e45368e13021a3bf2704c087011629b4097c6c313e22f9c1034045808a04bc7044ca78672329a097c0451c3604ba5e6cbcd1209386e2f982d70fc62d0c3f28b31033615f42378a8f067a02ec17a88d912ce267c59c84851a53163c5864d25893e111c2334a0196ba3bdc694489b8d72226a097c045025e1f8c5a18afd066e386a097c045019a1f8c09787e516621ae40cd89ff14e228f416b8a01137e26f44ac88d71d1e349431d863d19de3cda692c19b122219842b782f519df0cf45474a0194e6280441b8367103e28fc40d8ce507ae2b5c3b58771167e0d5459c831703ca30be50e8433085a05bc1e982671715226e0cd8d2486d7206c6728771166504be3f18b42808b03343088045155229145058aa7154a0dac54b8dfb07ba04bc40f8e2b103a30b43b78e43071a0b5c5a7899b11aa23b4659837106e606540ce813b1e0904be1c682d7137e26f44e288d7186223b442f8cb305e62d3c1b88373082605e41288109025e036c0d081671136228a1b5c045154e0dac289c58d15310dae0228aa9019a20c45528aa705ae0d9c1b585f31d0e2a6c3f48a9f0aba144c2be49a3925a1502289c46f090a268c550436b954a03343f48a9f0d6a38e41b5881b137e30c45a78395868229d21b5c9cf148e1dac3b88aa1090a1a740f281e30afa0d2e30486071cdd039665e809598aa3392022c045012a3c8416b8512812b01141a58c2f1dd20b5c066809501ca2c2c3628e930fd22cbc37c819b072a2cf43b78639178233bc4aa8bad17de2ee41b5881c872b2c2c22b82d70d8a29b451c8a6f13fa27ec2f98efb163217f42ae8f0f0bf63c4446c88d312b623ac5f788931d1e399c715881d0c7a1ce45ae8e1311760e540738edb06ed3c460cd82d705ea02ec5464f0f833629b451c89fb0ed6147c3b88779166e1a540dc8b5d1e1e23644ad8c1f1cce1e9c1004f0f83360b5c7128e7505ea2e1405a8e8f1d4a3c0e4ad88909df7178c77d85b90c6213440b7893916de205a77dcf270b71039619f86c313e2268460f87e91aa6266c2c680e49d9300c401a8a2903360812072c2d711aa2f744ab8a1f1606066c74782f51caa03944884e85811a022c3d94e2b87ce389e3bc881c9aa73a340cd8a5e812b025465bcb0b0b1e2a3204ac33f13e2266c4d0899912ae235460f8bef103e206c3bb87e91cb20cfc16b8bdd0d8639d4048819b1e6a3a3c7468a071c25) (q (ReplayFast.packedGroup 6 0x57c20c4c9d92b2235c32f89b98fba0bc2410c821137235da617c14902e13066781865c97b3297400a801313212e862de85c1025613e40334b838c7a0b644654b7b832a2dea4c0c3a70c271d0440144938c7a0b6448844558e6a18dc35087710926206c22a868118d6352c4b18cf1004e13bc4ab8c11130a2efc4018e850f56045c12e805b11ea184c49884570a81115635086370e6a11544c2898312b2304432e85711001258601b8b8288ab1dc4249881b0a36115401b881d12c2050435086370e6a3a143d5887310aa24b448f89810cba256c4d98801149713ac30985409303146c21c847689271dc435086370e6a26fc4de89c112b233c46088987177e19745f48c47149620044018e850f5a09740bb84ef04fa045c5c2886f118a228c1598b67033d11563b886a10c6e1cd422a881b137e27044ac89870926197222ac7710d421154742898512b234fa22ac7710d421cd422a84950f55115601b87710d4218dc39a8985130626044ac8c1117de2efc32e8be91002200c40e825d08aa045c4b08b83970a28024b0c7710d421cd4144827f188e25843d64a4796ea224c18483070c82031c0648b9a9423052c06a4a018a36273e0a08b5c927702cc16d82f2913f18fc5c148698d7a1fca338c015002e00ea322c5fb18b108163228397008a03343388869072e0f741f383e50f460b5c1b3859103f627ec51c8a6d15aa2bec59788d317f6081441c8bef136e154c68a88031bce170c2ee85df0e421d043158e130be63b72338c89f151a19c445ac58d14fd19c61ee8a7d0c8a0334022883900ba272c0248670913f19141ee8045019a16444fe8a6f15f60124338858f161521f6232867490d32a34542884b867e21f23e5c78b0d2919c641c805d0aa61b7c25b867108c61f3c3ec876b0592019c0b786350c66170c2f98d071a29081619e839705ae23644698bfb183e23ac4db89a51a2a200c27987cb13f629b45858b2f0086066c66086bf0e8208141048ed51186231445c8b85021a3a841bb47cb872e21f47178b028f4f152c45a46498d621fca322c045019a05ec3f1883307ca2b5c1ee8afd151e0d543fd86e91a5107462fd881a82f70f741eb804505ae03340bd89fd14de2d1457d882d03a20e2c49c85eb0aa21d7431586350be6108c3ea8a8d0ed630640fd41d1905a29bc4fe8a8d067a02ec3f481d1165e178c4088d6f03362c6416482f50aba10c44698629112632743ea46158aa218d20bdc33f02f621f42c88a8f0fd22a120bdc17b1cbd0e4e223846482f71e8c1f283e707ba0e4c0bd87e90b43164454241d1905a017440b8c3902de07420bdc33f05ae192c0cd86bd0fe6266c4d0899912ae235460f8bdd05ea3b2405a8e551096244445488c50c7a18dc0bd44bd8aba16aa25dc2c90fa9074621887cb0c6906463008e8682f7074415b8200808b03340228003154a05ec0c841fd83f20dc20c8ca0b139a29141cb82d703222a9c25d881f1c562074616876f03fa26c44d588d711d60dc41b9813b10da01dc5ae888f118207e417b8ec7016a03bc2ae88cb1d4a3af20fec39703f912ee1cb89bd182207f640187351d7906465058a45072e0b5c0fe84bb136226ac46b8c3111d62fbc1b883731c5630b409d8b5d113e064225dca0b139a29141cb82d71a2a33442ee85df170a12ec46b83951c8912ee47789bf06e638ac616813b16b90a1e5d082f283fb2734522839705ae207c4df89bd11ae30c460888ed1a2a33441b885dd0bbe21bc4518191872a06420fcc17904a208c20c8cb4f05e205e412881a082f70e5c1b383d707ca0f745498a9702f620dc1aa8aa5139e291c3fe87fb0fca1a7c18b8a9f03721cd440189b112b233c46238aa10dae07943468a9908ae197431c8c2f154505ee0378aa680e71ad454f406f8b2229d2018c17b0341000e02280cd097a00c414381f9072e0b5c001819b0d721cd440189b112b2235c332857505ed000e25d8a110f4a28445ec839705ae01bc0c88a1117b2000c4698072800734542ef8cd10bba21bc460839710061c942e682d711d62fbc76783711c56000c11840739d2a3452037c07300de01d42fd8ed2832326c44d588d711d62fbc5e38e2506e20dcc715881d032204ec3b7823111823bcc03b41f980622064143839705ae18440fc85a1136226cc4d5895911ae261c5f78f290c2a066c35c87351d8e3a147478f2b03fa399c5c288f508ae24bc2a04615897607e22d0c39710061cd42d041f990320f9c3f8839705ae18445088bd91de61e942d089b1136626ac46b898711d62fbc0fd8e75178e389432281f90e761c9470985fb0c2919161f383e911ea21cc709893b0a76166a2d0c3e507ae17cc1b38d150b8617342d083dd1d71168641b862f02da05bc3f28acd16220d542de8a2102050a1e01885a114d227dc51a8869072e0b5c32289b11356235c4758bef178e0bcc712837106e620746168191016a04ec143887700ee21344608e828c8b0e5c16b8d15100617742ef8ed110de2e144ba86450e86278c46988eb17de0dc41b9881d185a04ec1438b5c8c8b0b5c0c288d71cee0bcc05a8ed8830b23bc4df8efc80630e5c16b86111c1200c440f89bf137a235c6788c1111da3ca468a880319a20dc41b9873b0e6a1c9408687a510a621bc5c28867111e23044978ef30b9a19140c282311c8e01c43bc82831196) (ReplayFast.packedGroup 6 0x401e3c3881d05123ff2309c7770f650e661cc8612a00b342c40e50038da21a4a800c25905693ffe1f1881e9ffb18dc3414ffb836e06327fcc34510d13fde39c88669feb0f7c31b86a7038625943414bd38ede2f4c6bb4a5d8bea31b2521c44b091d0176521805d0b1629727f9c7790f65370e088841297430e94539c5df100929be4fe8c6c94d70cbc1864a6585562e82047c5a9100212e40474a618ef2370a52bc3e100bf1e1c40e405d9486017c537805d14c1023e390871680bb01744198a6b14e62994047858f14ad3f767ee899a9fe30e444014fef8a22147c3d54fed89b216e25a8c6cf16a13fae34e8693041e1be27f4c4b90b713f9e12d84109fcb0c7c10783189fc7056c2094fe182020e1a7efc72b0cbd328e39a8ca29fbb30447edc5cd10013f667b6841294e720a422a8a72908f1adc4234fd7820216fa7eacd6d0bae260c6088d1e9fa714fc22b87ab1a9619727e8c5d719493c066ce81e6909f0b6478042e7909e0b9a7e7c6610fba0bd27e6c7170a6211327e5c3f11f9604745b64fcb8fda01841f8834d05fa0c5c1c083830316046c0d8820b08553f2616587d09f8f0f245b743bb87760e027e2c7230e153f0e5618d4915c93dc618d8f71063138fe121871c9c4f0edc1dc806697131c441398b890eb5380613f8e269b8f0a8420380810f39211e3918846949f141c09580668ac7158c71f469b8236041201cc5530da6293c2428dc700723f0c700846b07a2141434d8fc51f6e182431681450b053f163c886070a691a6e3c9869b05221f4a7e1c039149e1b4c24285531b8e38042ac4039949e1b4c24285531c0212d47848c7f0d321e4c7db86090b06033c02481d70071380600e86930afa1a643c9834a8b5f16bc2d48139021a38027e0c95911ae26e43304fbf8daa3ef60ed8694999b1cfc6664fbb872e0e9c1f788fb10cd3ee64d588f3136216ac2d4836f0e0e232a7dbca4f002a004c00b89949f6b20746168f7305022d727d9c553107218d2332c027004a19924bbc05b12ee1d0a7d8c653137132f65a78ba3197925465218015002e004c4a84faf85aa0c8c1834ba1855e2e1a006c00d17410d2e006834a8ce30034338474f801a1d3a748c00d1d2139be0068e6e9bcb00346f2453d801a14f203dc00d00f5378e0068de280f3003403c403b801a00ea03ec00d00f900f6006803c9bbf00346ef403f801a00fa502c00d14091d6600687589adf00346b7475b801a1d6a6dcc00d1b711d9e00687669873003461c4939801a24e25c7c00d171d019e0068066971700345c54b6f801a2dba5c6c00d17193eb6095812107093eae08f81029f531dac34e4fa5801a3e924e7c511139d3e963b58771140a2522405c3a110152dee22c845316f52df631b8fa516fa3a2c7d44b7d977e26a45be4fa99c622d74100825b17093a2e0e08e8b0d053e9e0ac86309f4b06645bec19316f93e8e0ca82d905e93e861a9831c9f3f034c18c4f9d8dd61fea21ec43d178d3c3e3cb8f0e9f371d041d188029f331e2c38b4f978daa310a7cac39d033a0be27c9c48f0b093e462ae88929f1f057c05c81189f1b0b5c4d34f8b8bfa207a7c4c0bb05f13e1e1d480b705f13c0e0f4829f1e053e16217842b0f9a20ea7c1c77b10393e0615287d288a3114431d86609eff152c3e74f7d805e219a7bdc3e3170d3de626b878d0e2d3dde2dc8f758a661c5a7b9c133026a207a7b8c29d03d13dbe15883a11af93db660889069ed70b6c4884f698b8620027b2c2891ec93d9e0bf817705e13d9613e84109ec70b842b089109ec302645be4f5f8b9a2012711c39d1c453d761ce82f11eb7095c20840a7816a029a7acc5d719553d5e12083889eab22840d04f3d8a361a0279ac907182232aa781c2970e313b6645581ce9d97090438f4e73854210124fec3a107be0b5419189bf138a27b646b88e310be0bc418381ef13d30e8420849cb848e0e1a0cbc1971d9500be1cf8e728053207c616894a801f0e8405d85d7001d004614d8388801f0bcc46b89b119550036008800f001a3cd44fe8f3d1e6a27f4008800d001e272c4bd802f00521f944f689510b1627a47aa84b31e06121476c4f558022003c00686e90dae3b624e5c58f13953b0641a8ec09ea70a5c34a4f5183ce1a7262fcc5f0d0d3d3e1c585c310093d363c088729e970fb41848f49827e207a7a3c4ef10013d1604d80ec9e870e0414b824693a70e9c4e94f4187da03241844f03805e00a47814f3f8bea207c2d583d701c20e0a79ec7e313253cde2ee88009e6b16444e54f2f88761312676cced070523de42988f707553cae3f98893133130960e18333184a27c2794c7ab092a1a02793c3af07013c9614a80929b5f0fa46d7410f882e043c2084f13857e0a8a788c3eb1b662072787c2410e313c0e2a984b69dfb1af40cd8ce399c61fca77dc63b0c7a211276ec7711af93b6676c801e941b28341794ed988aa252276ac8ed0b7a03846ba4ed388aa007a768c735003d3b3e05e8ebd88b2114c5be4eb38bae2012750c893135534860ce8d208e9f1d443a780669d2b1ba425b4e9387b239841844e879362200a741c553096939ae2a986349cc324444704e458706099c1c44c0b8d4218dc63781c318152fae3d58beb0fe53896141817d045d386e15886c30f6538261d08337033632726f3cd771a97255c4c14d29874a))) (q (ReplayFast.packedGroup 6 0x2ebe0aa87e706062aec38b87190a560a64474436f844a1c32181d08106060dbc3f38f1f157a15fc2be848111d205145d78ab5106630125d7c36f210215fc3f383030afa1204474814b16ca2ae43bd87e315821f9455b85d71f8a2ebc63450818fce183e3078ab0a0ff349c6398ff0975f17042de84b90b862ecc5d78d588c1f1f9c307505d819e03f405743038fce3c7c55e87e315821f9455b872b0c7241fc55a85d7100226c44ac83031562115c6af865d15721afc5008a9086070c0c3f38f1f157a3aa455c87e706061f8c56087e5156e1cac83f8ab50bae20044d58bef136625c44d88cf100fe0dbc3bd8f8317663f141eb84b90bea15f42bf8ab308fa16e42e08121015a17c4827803f00ca4172181c7e70fc62b043f28ab70e5641fc55a85d7100226ac5f789b312e226c4678827906de3c7c55e863914922744507876b0f261c3455c8f831f8a05042fb8b5d10ee15f4455846f17e61a24353817d039a3a6c1819054a0ff0dbc3f38f1f157a1f8c56087e5156e1cac83f876b052a0a6c1508793157242045588d3918d5420602e87e71e3e2af4419836f0df61f8c56087e5156e1ba42a9905b0c561f6455785c30ece09d46ac838113562ab45f78d26a0ff1f9c78f8abd10660dbc3f18ac10fca2adc39586fb0afa11bc83f8ab90ef631ac55885530c561ba402e87d70f9e0af43b34c6b88ae31aa83fc7e71e3e2af474fcea91562183e2c78a7686df1f9c78f8abd0be6420483f877b15721b4434a869320e63a7c03f8a0119320a5c30788330c022acc2ae836e8c1f14bc3f3860f091603344a98c5b15593a7e3f3907f0ef62ae48408f1f157a421455a8ea91d3d42163f386090c0e23a2841c1e50d2942063b5907fa0ee17cc3f387e315821f947e28ab6a0fb0f9483dc91120f326f441250778fce1f8c56085d720ed3f166838d589e3f1bec3f387a31e3e41e429987990f3a41ec14f8fc50d32121455850799e3e1dac3f287e7156e18e43f18ac120f22ac422b88470d6e25546518bad20ea12e45d950798df63c7c3d18b650f313c7e3f287e7156e1f8c5608f1f20e3115455c4f1fa0e21f9c78f8fc58fca1f9c55b86390fc62b0422b8fc50d6e41e283dc7e50fce2adc31c87e315821a7c36b8ab108ae3f1483ccca320ef2ad42e68601156541ce0aa86950d2614bc61f50718fce1f8c56087e5156e1dbc8398bb3097241d46ac89b312b641c283ac7e70fc62b042e185cd0b722aca839c7e70fca2adc4b7895920e3211c78fcf1f156141a63bd8abaa0bb08f43f287e7156e1f8c1c083d51e26063482e81b903a62ae48348cb49e27061c78981b6a0df017408080f901fe135c26884d911d2019c4a9823f17121c641508deb20d709c41c04fb9830608c25c4c05d09b2134407c810100ce2e2403d4f5380ba1f9c81c8aad147e3c6c5558aaf06aa0c5c14b8291085a10cc0918b8a86df09e43f387e31582292450785cd20d641b44d58bef11e6207c40d85a90b56146425c80e102722d741b78abb0ede1dec7dc8abd15722ab43688f5307110dbe3f387e3158217344e887e5156e283c81c8717155a1c841b780eb1d4a4152836c7e70fc62b042e687e5156e20046ac8f5f0e421cd455d838b157a40e438c8aad051e308c3e88aaf0ff210b2835c7e70fc62b043f28ab707ae0a6440f89bd182220046ac87210e322aea834c6a71521419e1c18aaca0cb3fc4831cc731e3541863bd8ff4a0bf2fbc479881f103616a4146851912f941760f0818c992718e4649505b80ba1ba42a98ec10c560d7c0248e95096a111c2ac4c6b8d4a31aa82ccaad05ba2aaa82bc4f909b9331e1918cc6a0ab3a844004c0b95ce2b8454a8ae318162b0a829cae103362a52828c323066e2a4a827c5c10b720484081504d80c217c2825c0ad020541265578aab14ee2ab419683d91be9411e02e80130ce1355631b8d54a08b2c7c821c58b150d41062eb85cd161d128625084a50a1140fe11e8380a07b0f442e085b90242140c2f8503b83b20c5a81cc05d04821d6a81bc12707a940d6240857ca067017400a80170026264a818c4b3096a13f4235502f82a22eaa805c29f1cdd3f46069857e9cdf0174737417b85d205ea7ddc3a11f75302e39a8c0a840b0ba41024ca58d4a3292001c1ed0005357e3528fd082cb0ba40b24d218df6357a3cdc72f1a411e663cc80830f353eee1d48fba840b07b41024ca58c6e32927e9c6b71fa53f1635b900a96f700945bd4c258d623092022c2e9008938c601a8e309dfb0cfc77e4e3793de38da7dfc6391f89003e19c800e9c470cdc7114e8f8d723a3a4d4c6a7135137862998de09ddf1a9c77748478c72211a500c7931f7d273e04689ce905700dc500425584aa20aa74cc2971d31290e2948a42942302b4508502d80ba00540098017129140ae02e80150026005c4cb4c85990a40a602e8013002e0054502502782a60c7a812cad70fc62b52811caa703ba2cda61fc05d187d39be00a8e6e9fe70f946fb4d038646340a610ce011fe5010e0218c2119f9408600d810297231b145c8501f872e283280ec0bb064e0bca80dc5f718b140661cb8802a02f0f7c7d74fd18c6e3f425e8cbd1095d40561218718a0270e847048e86a023075418b4cd387b2334a13fc413083209fc15a500f803a11aa806c2d50615402e22b85d71945402631e81770cbd) (q (ReplayFast.packedGroup 6 0x1741a5467180ba19c23a7c05d0e9d3a4602e8e909bcb01746f2453d80ba14f26f1c05d1bc5005602e801480270174009401780ba005a3acc05d0eb135a602e8d689adf01746b7475b80ba1d6a6dcc05d1b71324602e8c908ecf01743b34c3980ba30e249cc05d12712e3e02e8b8e80930174024404b80ba012a5d5c05d1755019e02e8066971701745c54b6f80ba2dba5c6c05d171942d68598b310fc62cba859c7e90fca2d12858c163157e1fb459750af8abe15845cd50ad80ba0e041c1823b01f2019a855c6a3033a2efc13082f0a15301747378013002e005401f8696a14f18dc351865ca14b0cec5a94fdf8c723f7a851c271036924ee19c893a9dcb017400b8ee4994b1cac65250a187be2be284fcacb03862c7a84ec62f0c6613fc05f4e2780ba389a84dc27504e60bf2817c5d71ab13b9e02e8b6f0e3136ee02e80171dcd102e02e831b0d3240bc34a43ad8242412a12cc0a901a904f60aa8dba82270c940e186a70c6e066c330895512be2f0c5ba88b717f63ff4342830706163a2c10082f105ea147409e82590816044c43983aca1330a7c0f3509799e63ff2671c6b519c524fe02e80150026005c49f5095853209127cec35f106a3e7226dc5290896136a849c01d09aa091a848c6d90d292f5e36d8bd6a11f034418f508d834e37aa825c14b2095422e36487eea1131b2434a508581f20e1a840c23b0e3141d62378d8aa0e31a8c55c506f8c0e40d27a9c3351555229e453889c9e8b22e44334e9f8b5a16a409d8f449c231bb43ec4baf8c3e10c2307c163157e10562c88a76861f017440884bb1add0c0e2c68ab0851701743e887cf059215446b78939102d033e0678078849f054405741638fce183c55e83031576058c3c58e9e82c71f9c5d7860f157a2ae43f28ab70c6e1f8c5608a4913a2283c84086e90afe15f4062848108fa3844187816311d204b4069814b019e054455583891bbe2ab40ba828a82c701743f3860f157a1ba45d7857d090211f4708830f06062aec3c787190e3e1d343a584db02c62ab4837800d070d058e02e87e706062aec3078abd0dd22ebc2be848108fa3844187878f0e3e1c643a584db1b7229dc0b185bd0bca162c55a41638fce2ebc3078abd06062aec3c787190afa11f453b874d04f215fc37487e31582292450787e501c202b45088ddf03be06340db81ed06ae3b043fd8317155e20cc1eb8ff10722419455a89ab136e17e42fb816311d6217c03b8375082a231c12782b4861f2ebc2bf87e706062aec3078abd0fca00b47a9830f11d2090411f8297051e2ab44a980d1015a2aac16e90710e261f443fb883321190c3e5d7857f018a1f9c1818abb0fca2adc31b87e3158229244e88a0f025a034c0a580cf1556377c0ba8243155a0a2e1f282dd0516170c2e685bd15650a2e4009055136226ac2b0855f11c62fbc426830f103a30b41458876a0e31f9c5d787e5156e18dc3f18ac120ea170483890549ea72ebc2bf87e706062aec3f18ac10fca2adc3b58f530e2a23a483a80d3019e20045558ddf1356090c5f78b6b155938465d7857d08fa12042bf87e706062aec3f28ab70c6e1f8c5608721210a1c5c38e876b1ea623a4069814b019e2aac2e08ddf1566090c2ae8aad1c222daa842c721175e15f423e84810fce183c55e86e906062aec3f290890e3242140168ec10ff620cc55a908b11d2090414b828f155a423610d80cca1171f9c3f18ac10bae2abc5d7857f06062aec06980cf1bbe090c55690491eda308a844cbaf0afa12042bf80c50fce0c0c55d860f157a1f8c56087e5156e1dac7a9871511d2034c0a5815114ee2aac1c48aad07ca0b745b589bf11c60c24190832d1d822aba842c05d0fce0c0c55d87210e321f9455b87e315821d0439f8baf0afa11f4240857f0c1e2af437486371492274450783210fee1f3c3e8854f051e098c26d806711d2041c07980d3019e0544433800d1556377c1c18175155a391c1f282dd12223022724c5211c9141de4de8b6aa0e31574559460f8fce1f8c56087e5156e41c43f38baf16ca183a5f1c7f50c552ebe3f387e315821f9455b85f320ee2ebc3b58be3157a1cd46845067900231cc6364f538f2e1e3c55c8c6988aa2af2624c15302aa0c625f1cbaf0fce0c0c55d878f210a31225d7c7e706062aec3f18ac10fca2adc63487210e6a1c5c38c8baf157a14ac7a988e902a6419c5f18aab06321fe41aa83570fa241b613182cc97c7419c7a990850fce1f8c56087e5156e31a439a8abd0e4241dc2f98be3155a033451f86eb137a3f246088c23155d2f8e02e87e706062aec63487210e2e14ac7a988e9029e12e45d787190fc62b0483b85f3070608ec1c5880513562fbc4798c6d155e0ecc03384d117c62aca833c7e706062aec63487210e2e14ac7a988e9029e054c3f18ac10fca2adc39a8abd175e41dc2f987f7106a0c645578aab18da26f4608880518460e2c8334f538fce1f941818abb18d21c8438c802d0fc62b0455b8735157a0a5c1478241155a3d4c06686eb0fa21fdc10d4f538fce1f8c56087e5156e31a439a8abd0e422ebc2f98303157620cc7a98601137a2acc608906ca10f0174311816f1b721f52634c7e70fc62b0483b85f306062aec40089ab17de207c1eb8c69156a421481c8f53155a20dc1ee8aae9e3f076464b4c698fce2252602c0a301d9) (ReplayFast.packedGroup 6 0x32ec56a5151a3324654227869f22a217cc300869d22bd45463ea87f522fd315e62b881f137e30c43f99150a26b45a41e8917b22b644d4504c017002628242355169a32a0f442df91a922d1464641787d4a2d345a43f1807f07a211942df91690b720ffc8cd8293054246648ca844f232218044218581102e047c8255191a2e60f5c34f87d50da61bb44168d610b020c448258061023e06c417e860f019a2b84829917ca2d301fc1e885bf233616e42f983d7089e1a7c8d5916907ee468436b86ef2321468614e82a1232a0f5c227869f234145ce0559172a34317cc8988a2b0c021a746b0914f103e26fc4ac865d144d45a61e885bf0b7201fc8cd85f305260a7415083d7089e1a7c8d086d70dde358440f89bf137a256460882ad22d2058a8bbc7e702c645dc0b28aeaa3430ffc1e885bf233612ac8ca83d7089e1a7437991a10fdd46ae03f919b05260a848cc91950faa1ba48bf91a987ee469e5088580a2bf358440f89bf137a256460882ad1456457a156cb31167e0ab45a151a59456200a8d1cb3708aa2d028d0c69f229e35841a78219031e15f48be8601144d467e2c48b26a33b1634583519b88d211b400d8a08a33312a427e846ca32f13f43ea5195893e111c234518b92b219728c0caf307422ada8aec9bf1862454a89cc2b115e53fee515918b1661119689c801d22ba3fec3379181002a03fc0aa85bb1aba134412184650e321b3436f879ea3030a74877c23d03193fee8ae9139003a0f5c227869f08d60f44234806509fa38fc255849f0b7205548778015187e08f41fd8de923021bbc37491930fd63fea8c9c5f3232335848c4881f137e256432e8a2b23172cfc3918b42a303055400a829307e608f461f91810fd606340db86ed2315463e86787f2a31b35844cd899912ae2fbc330914b1045462e30085bf10860dec40b51819c7e35842f983d70d3e453c8c0881f137e30c43f9858906420864300818f22fa2c728c0d0ef2301462654f8b2916562b347c18cf31a914576335915ca30f0a8414c8718a30b2a9c5748003157d457600e846b07a2018c8ae518390721f528bec5f322f9460637987d522ff180441f517d98ae19828aed15d22f705540a685baa2bb00648ae5179a2e245de066917595c22b8c22a8ae6a2e704740815171819a2baa8b7c0cd15d145b65f78f82a2d70b5c63151699456406454a8e6715c1459e31f8682a2cb2b9c57c8abd16463bfc5455163968a2d0c59f8aa915ae2ce43b6863f1849427e84f8a9ca2c3127c2be515f8cba44cc400515d820616fa8adc3d10b7d45664df881ea2af35848aac6611a422aec0cd8aa2a2a737e43f95151967a2cbc6498b44a29f2cf45978b37168a3e0c62a8d20a29b452c40e4ee19dc22cf28a5cb2b0ef62ca28a4c6e90dba11a28a3c2cd107e1f528a2c1c310b1450e5988a3d14e22ce45548ad71582044e16a8112a2832cd442c8b3aa27f2cac42c8b289ac33584595863f165144e63359138a27b38fc3cc8534a2772cec5528b2d16822af431c8efca2730f4489a513788aa2c7a89ac60b0b7144ce2eb8b1ca2632d0c5a28b3f01ca2cc2897cac715a62b445678d6d159544b616a8b78a2572d9c40085d715e144a655f8aab157a2aec55b8b491979449e335846aa24b0efc033512389fa119272ec32106520c6c7db4a47948e224c1f58e5c9da73b4c4a251218a0e1c5a88fc0671bc713446f1511d82a2052c1c4511b96721734589511980c601941e94bed8d463ff45f687f28eff07043bf86828c2b20e430a5117857e44561fb8432878f2e3c1e385e90bc6240c1f880ff02e610c2889c78d0f1e411a888c7d50f9e0a3c13186e10599443e1728892a21b06ac17e510b8d9e1a52707c0e71c1d435e24290d6a2131c947b7510791361c8c6f35105829e0e2409e8267048d440e54e86c31645440607f902ca1ff0e5c6d550fd83b20c7a87dc57b063d43e6245803e916b164445a50f7a0161a62874c48d07f20fdc87450f587e20e0a879c2930fa943c66f3865ea1df14cc0aa82a1002943b60688584a1d70fe461f834d07ee411c18d50e9802a437a873c7970f2a411a872c7d70f9e09bc16650e3914221aa1b7c36f070143861a78d7aa1bf122c2468013007d4376091817085a3088410f826b05a1436e1a7903aa1b32c0c5868cc1160d435e36d869684a31e3c16087d2839f05dc1418251039d435614880929e9b1e0c7a64fb58fe60d0454247cd8f9a1f1413b4f6187860f040334f5d8b7a16e407c84d100cd229e1d08f6508220bc47ae81ef039f073c45381a09e0f0f7c33e86411ec1096e1d08909136226fc4f4841316ce32ac12d8fb502223c1a61ec411187a0bc2869c357009143461de8db6a19f433c53e832f14f1433e1a3833515894336544834715ed30be31a8c2f0c553d861d0832305aa20744df89bd138a235c4718c1110be0c1c1848cab16ce3d741798f67022a13cc7b050cb97ea278a42cc77b10b232d211fc23f002943260f181d50ded431e1d983b100cd43163668c84a1870efc1de8066a18312fc5c350bf87e20c5a4bec81d185a25f27f3c2611fcd3d6e12e8f5aa17b0cac16f81bb19a942ee11b838097e31fcc5f88d26a1731e343c78012a16f1c5c38e829b0f1a36ea7e3cfc7153e1ac45944fc78d461af4550405d80ba3f1a527c05d149d003602e800c8697))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc9089146a43b03cc07e921100cd486e1b28316a43337ec69a521799e6349a90ac7f317472e8c77551738b7245cc2df52139bfe3e6437a5211847201e282ccd6320b1483e18c83170076077c8235173829e45ca8d5cc5706420bf46fd4c5798ae1fcc8f191fd133626644ab8bef1a4246ac40d520d95d22cbc59e8b4515aa1cac51f8c551851324e62b87f32406266c4ab8c92a41711a424f855908d60f442df806320961602904d193241237c43f94b4996922d2c5555209933626644ab8bef240a324c40f4593819a2ba456d859315bd480e57583e515ad324e90183e5192548165758b39167e2b5c3bd8b6a9927324c5705203a4062b32649cc9315c9480e5688def185147fe5708ae5236a18e433051fd95c20f7457944679bfe119c28185b8a3f32bac1ee8afca29f2ba457d83dd229d478e57283dd15ed464e5748ad507ca453a8bec19b158145ee16187d4a29b1624590480da2f620146ac8d6a8957412455a41038cd6040a232c4650ee21dbc5994465966a1dec59d4103820647e48be84ab088e112400e880d08ca140c2e1844f0d3e11b48cc86e90dde1b5c3cc919300c21f8c2f891e307ae0fec8a651e3802e476e3018534a29b3fec6b0914d18ee258c8e6519387ae2e3c03380f9025617044e59192a3131b743748466901b19ac40649cb87f6272a406c10323f220348bec4490e3a461c5ab837f0b8205548ed480d88ca466440691f9088e112408184ab22fa46243cc91e323fa0fcc00b860b0a6947f65c783bd080a0a642be85b3070d478e1fd91fca313478c2be517da3f21194281846d2332111c227917d0af90c465978b3d0c720c42406d1f90892040c2329203171e2034830c23b0e392036901810308ca2e3c1de85e30a0611b437686d3233247e42238449003a113c255906107e6203400b87eb0a6606cc2e0837f240941861de869f23fe0f5c14c829307f609dc0c79189165e2cf45538b3715aa418457d51899ac24624330895512b62fbc4d091b91ff2481e2c48a9ca40747e422392030af948163e6827721e61efc29a8016a40747e4223919908ca140c236844f02aa45f48c38b570f1a005a8bec1550c1645f400b52018dc21bb423344ab82aa12aa8ffd1fd080a05440aa8582a3fb0ff42be860b23f700548d951f988ca47de3358558a3eb461c11d87190e3a135c3cf51f3a3d62d128f8c37f0b8147be0a89046a3af2cf45538b371682475c56a51ed95a21c9456951eb967a2a9c59b8b4115f62afc392876d1edd040e3358102a3d316c438b85330f3d46468c691911a29479e5748d15157d47962f28066a3c705543058c3f002e0a8434e44078102101a3b1cb3d168a2c945858b37168243fc3b18d6ca3bb063403d5109954e2d0455f910915f5476e29980168207040c23291e30b62476c0aa8559003a378400b51919c860dc28c6c39707222aba8bdcae118462bca755c8e318621fcc5748aa7166e3aac56a50f3854243ca203c083080d31de7fd917a895702040a68d5d0b810c465978b4519462d02081c4650a06113c1e8919523321564236801b0956040c63b85c10fc6055418891a0901b0b248c843118bc62e3c34f82a1053a0a4c34e880d0de617cc150829d0d3a3584149829907ae0c441ff893904ee063c0d5918d103e26fc4ac8661165e3ed455b43118be60a8414e869d1ac20a4c1eb83f70b020c4410c87eb031e45941b589bf12b219845138b2e901b20343ea4c7788ca140c23685592332465422791e302aa46842f985c307ae1a7c8be86e90dae35848ee8b43055a31dc59c517d8be60f5c34f91e516622cfc89886390da61bb459c8aa910b2315c0f8917ca3cb0a4c14e82a10be6170c1eb869f0c021a748a6914f18ae28ac37687d5107e0fdc6f851e388ca0f442ac801b020617028eecffb07ae45366b08801136226ac4ac8bef0cba45328bdc9571822200415641038242053408144658cd6119289ac32f0fe511968ee913508ca0f448bd8fd70b72478c38b8533002e11a403e91e51dca18042c48bd8a3cb1ba436b879ea3c70a845ab807aa3b3004c8ec51dd8cd611948ee9134a3c3209c4df51a3965e468c5a251df959a0cd454251dd87a245ec8ed91dd1bc216e28eec3d1141216fa8edc2a10e2d44d63359134a3b301f44c785930c022f628ebd15923ab33cc7c151b7973246dc2dc51d3802614ac7eb51d19ece229a87fcae9167a2d145a090ff157d473e7c18ae305ae0e5c0c29018a39b2cfc56b8b391a922aa28decb3d237a2d127e1cae31f862a528e5c79d205146be2bf91af0af94726571877115cd471e5918b1f16422b2c8ac8a9ca38b37ec3f951c395d22afc16b8372a3832bac0228ac0a37f3bfc54751bd96162c9459b8fd5168146ee16b838d06e52f7e5ef89d8a3732bdc7c18af4a36f3574224807ca36b414c5564b9196062cac54f8b1d17222cb2834d069157146ce30591b1802e004c6ef51af81a2121c01f51ad967e46ae3bd8b38a2a32b945708ae9197a2b9a89ad13507a216e48a8917b08ca46841e885bf235304046ef4f518db23d428d0c60b002d45a62df81010ff200ec7b8515b93162514072801ea2b3070c44f5151a26a0f441eb82a1053a0fcc14983fb0b7245443f587e30c1e2d2c2f991950d3e4564062858096972d2c56a832315f52d2e5a48b4aa2b345644718c310fe6) (q (ReplayFast.packedGroup 6 0x16f47ae84f709ae08ec7169201070208ec07f8b9904e24772716c66b05f634049058f5d047616f407f85b909ae0f44081844f0d3e0e045cc83b104e22e8c29e8deb00292e8e4c78953128a25244a091c503362e8a680d1a70cd648a4968920b2456398c73483d11c5a19ac17d81030d3e34041c08d9d135e4b62680c5f3089e0e2c1da92bd157e2cf45538b2f1a022cda95ed1c51336255c6b09219257a41a4330819b15421dec55152d18cd60bec3f7522ba34e482c716866b0206119c2dc85bd219212a491580ff01f208dc1c083bd04da0ec43ea883f02e218b28d3c3d10cd6482c71682fb02064b447318e69234e0e046ce802d25b3182c87751a7a416040c17d83d10cd638b49688e630b7e1bc41be849f0de6469c96bc1d5062e08540c652d5870208f43058014a5a7119440d52d1a19208dc1c083bd0762468c379869f034606e40ea9212a55b2cf45a28cd7165d43262dc85bd09ee03e40334fa58d3e08dc9648381037243241c583b124263e9456a521396921fcc4d0899912ce2fbc232881d256e459c8adcad107be2bda7d2cb3d16824ab45a24e2d87a2482c17d81030d3e46dc2f98e631fae263c4a98949131638b418ec03b007a0c84194831d13290f46905810322b63724787866b1f4a0f441218015224f03fc1c44fa58da61b5490943d18cd6482c17d869f1f4a17cc1e886db08d13e962dc84f7224d0f467d283d11fad3e964c78953003e25047d29290a2b719ac8ad86d308d1366e672876f1b354b3e29785330d39456e335920b05f6113c235846907a2019436d8fd71cd216e40db85f322b6182c96552cd8b222a22965d0ef03c200528add15b131d4b2611b818ca58f11946834d1b8e4a346c6d552c58d961b5c2344d0183363c843bd8fc11a014b0e2f98d34a2fb45f455452c180f601f403c91caa57f1dbc5a152b995fa31e456b50a1a1422b4a95bcaf507be2b3a959c96d0e194a661d08daaa4bf090c1c45195a4be1c6a8a6caf30e562bda17dd1f705f531de00a81d321dd0bee3f382fa932335847fd89910cba256c4ab89b3130646945548b3916862cfc57e876d1aed26466b08ffb16522cc45968a9f15e62cac899876d056231dc94c42fb8cd64654234920b02064aac7eb914d0da64ae44c88e3f256615f430582faa567020403f80ff0f3a0e240c5869c85f700540f0823d21de0bec1c0514d8cd6482c3f5846902064aac7eb844f0d3e4ae495b86ed132238fc2dc8e690be6182c00a823d07020e2c1d792bd229a4acc66bccd71a414ace5a28aa916722bf43bd92b2a29b453459e52bd965e2a7c579914b25654aee00a81df21dd26464c7858913214ade335920b0fd64aac7eb86f3255206942dc8e690c164ada95cd2ab25154ade87781d31da54ad66888daaa1df43bc00a52b3868a34d2958ce3f00fa4abe38b92490f3d4ab66d589b119e230c444f8b37226a2bd2955c66b07a14aa603d807d00f23b4a953cb3916622d0c5548afd15ae4a963b88ff4a547115457052a1808a2ada67bc1e5062d302e82c8cf72542302a67bd05915d62ce45a18aa915822b5c90181c30ee22dac1928cf6a543011455e8ab9152229dc55581c30ee20cc41f28cf716d534369248f771a194a7e1cb81fa9817302c556529d96b2197294dcb0722b22a6294cc9830f594a5e5a185d71645492e9258b38a41719ac9055063a0c6308a94acc2318e6349a949c7711a4d4a4619f8d349acf070c6b3528f900a46345568cab15b1494e8c69253155935ae40288011ad61c945738c2315f14a36066927924ee2a54556876f067e332c69a528b8c0216e2944cf1b1cfe206a943cd27155d48168e68cf324094a166798b6a96f32b945518b7915a14a0e3bd8bf3196a206c01b92818512146c0a0894aa4fb2b6c1ee8aeca3c7207c93e91e2a4ff39bc823831ca4fb1dec937527b8e4a1eb2933c32105f9375e6eb926715c945863009160a4f32b9c0228abca4ef2b940228abaa4eb02b401d5273819a2b7a938caeb0bae2b7a937cae307ba2bd2936c3df15b149ae5f79269a482206a933cce515cd47668ec897aa4c701149315225a44a207210bcf85042e10c2932c39724c72dac5554f7789ae3dda15dc2bb04ed2de616e833316f108fe11f91dc9f4300ec01e8fa09eeb135c7ba4e7f9cfe2be2930c3211a69497e3b58d34a477020491d860d0b79497692d8605247616f292dc4d70c0616e28eec719201647743cf525986e204e4077525780960d8410c525586ee0dcc1428230a4a70e8456c4dbd823e36f2106c20d08554946871819ea49f2be41ec8ad2a27344e454f524d85ba2b526f4d0291bd22812143c2870fe502a6054803aa497175c58f52498e2e0a6c38e5247852e1a72922c329068229e2921cae116d62b32920d23f0ee22b4c51f8ae6a47f2b8c51f8ace9da7004c819902d002a3b4a91ec1d30319068e0d1818ca47701fc3cf921ca47301fc3cf523795ce345455e523581fa01e2919c735203108d611a8e98a46318042be4c5798ae453a917cacd08aa2b4a916c45515f144a65a59128a32717cc89891930b1244de58e9137164548ae2968d5ca4531bb4234522795b248961ef8ac29d573aac4df522382da3eca90ac0cd15d22b8454a91b5155a2b8c19f9214a4430e5c1bb4b7987ca2de290fc23f0e31484673484d100fe48742de81530c0a) (ReplayFast.packedGroup 6 0x161c5914c939ff626fc4de8959182228245988c93165928265048c291575324e5958ab725322bca504cc291cce2a8a337c381051e10b2230c66f08c20aee86382bb00cd12a61618430863b0ab4224831d042e1ba436e801b095123763e680cd137e25648ff44a988da018c6b285be863b085c3f182170dba1ba42368065055a112473485bf01f2040c46e860b002e1fd43f3831d0951237630082170da21b74156844905f639a437591991ac216fc07c83670be6040c227869f106a1f9c305801705860c743fc87d507021dac805838b062e450c40d89bf137a256460891552266201241dd19b0b7d1ef6581858f150912a61ea838087a3206c3bd83d0842f0ab422482170b7108361a9820d192d092e16583530855085e1568449003a006c08187bd042e16fc73482fb1aca3eac030811b102e092c33587eb089e39a42df919b095217cc34f8601108620ec36d928d012920ee3cc86f311ba182c50444a98be61a7c417882d0da61bb495e916e842f0ab422485bf0f7a006c6b2811b00c60bec73485f30206113c34f866b19263fec8988217107a11b425486350c16005c41d86db258e464c8958cc521b62ad241dc0950b122b7c54e8d3315e1085e00d8d65023601847d58447089e085c37986f922c220ec2188f2521aa1a7210bc69f1c5a20ec10b4e2d8be6180c00b82bf1c59324e08182ad0f7a112417d866b0b7e006c6b2811b00c239a47d591730be60074227869f0b26324c36986ed036246ac8a74c93855a1ef422485bf00363594335806308d9164e2f9869f22d23e142c986d30dda48541a692088b273e14190869f22521b542c98ae9168a2cf45978aa7241a1cac1a68c2921962afa2c9c32119260d342c951699072180c21882c3002d44a634f86f5059638b6215832106a6324c90648dd857e10ac10782a28f9b478c40d47bd855a11243e6866b0fd60bec7348447003a040c22788dd00ca11743de86f11c5a0ed43009129167a2cbc5858b41164a1c8c8a4c6390ede3f4a894c5f30df21bc434f860b002e076c34e876b225249846bd5129a25234d2716c38118ab091c407c29705361a723dec2ad11ba019422487cd0cd6466417d8e69088e00740818c550daa1ef471687930d3a0a4440787d49c5b0ed44078e2c9e872abc1ef8aaa8f7b205c3de8f430d39237615684490b7e03e43e68e690206019c1de88dc812b2cf45978b410e46025262ac2ad18aa117485bc6011475315615684490b7e03e43e6866b0fd60bec2f9844f0d3e019c1de8817105e11b437692bd167a2cdc5978aa7157e1dec0cd881b18aa3baa3e6c2ad08920bec2df80f91cd217cc227869f0f9a19ac7fd90b708ba02549458a36a16f19ac30580170206019c11987ef1c4e0e0204acb3d165e2d0404a8c28a1170ec415d4fd7903e0f4467290a0857708cc15d48dd9fae0e023e6c2ad08920bec73485bf11ba1f348a490b7211545263e686d30d921ef4223801d02060e042368065248e091a86ccad507be2bea864caf318da2b323e6c0f90f9a19ac3f790b7875e45fa3e6c103070208943e68d61089e1a7c85b8b45167a2cdc5978d210e561dec4aa8bad0e1942de1c090b708ba45fc41c8a36a1772c0c2c38b1ca16f019c7ebc2332341398e834877b16720e8457a4dff8bae3422680c19b154d1f3633784610c16019c00b82330f992376156844905f616fc07c8e69088e040c6ff86d511ba340471383b7075e13f471687930faa0a4434e4e2d802e0b342334d018702340418ec28f0639340600e82471a02005a6ffc2ad089216fc73482fb0cd603e408188dd1bfe11740338e27070208cc1318467002d37fe2f98103089e1a7c37a860b002e0b0418e83810716389c95684fd0faa1dac40d89bd1822163486c4d0188ce098c1c048dd8cd61fba38ac2330701119e29285330fa90f4657b8c6d15a10c76119829b232e019a17dce691eee492400b42ad855a4aac2dc42ad863a1f8c18e83d105f60e2c96285f3089e1a7c233866b1ac2119440d89bf137a256460891a505591b9655c885915750f4617d831d2416040c3f183d1236e42ec86443d19cc639a48a492d51cc63f5c2f9898b07a23f5c34f86cb0dca25244a09169228a265217dc2fb24164aac8ee4467a2920c7217dc31d2416040c3f182fb1b6e3d7217dc2fb0206482c6c8831d0cd648a47eb83d1a58a4aa217dc1032416364418e86dd24161ba46ff8fd7128a1bac4a086d11292113c17d895303363bac4aa8bef08ce17cc8c4806500c6237218ecd0107a2482c17d81030d3e38b418e92d11a023ddc1e8831d0206482c9158e2c863b040c9058d011c5a2e8c2f982fb0d3e42dc38a920109ee3f5c2df898f12a60df418e91948e2b42dc081920b1a0238b45d1866b07a20bec34f86f509521c525d1ce3f0b6e497a38ac44f23ba13dc86191dd0b6e0e2411d82410e2a019c1d98127174648448e950b79c5a17cc680920b05f6040c34f8d91216e4804031806509ee3f5c4c78953063a1fcc4cc8bef11bb237488f50b79c5a340490582fb02061a7c2f990b709ee42b2968d1dd09ee469e8ee85b724be17cc1c4823b0482019c09392d1234e474a968c98f12a6252400f831d0ee234d2915d2af245316dc1c150b79fae39a438b90b7131e254c3b59290a3bb16fc1be871ca34f054c0574e2d9a020f4490581030b72))) (q (ReplayFast.packedGroup 6 0x46f407c80ff225a019c2dc84cd099231dc4c74545841e2cdc59e863f02062d045a2872514da0aec373846506ce1a7c12681ad1f4a391408080ff131e19c41c0838b076236ac6be8d1b15f626c44d582ab19e22fbc3418d0525a620742a28e248ce30894119870d22c225c426989b31ed216e2107c66d041e0aec37380951aca03e407f80671692321c0c681d30ce1321e07c806701fe08f4338c015099219c25a4c0f900ce03fc3728b49190e01f47c94c87899a321c00b4b4980f61334338c5b9225a28da107c2bb0dce040c04a869f035a3e94722810101fe44f41c5837d076209b4338820f007a3ba42328b4903b2450493f467188ca1e6434f82a322ba2d247f28671228200ea5a4cb490fe6266c4cc8c1117de20748508dab22b544f67228381046603fc080913ca2bb40cc4c9914189a6321a89ec58d12f636147c94fe98b863fa237bc321062d1b960808b991c8a0e0c2e0912d025613e42f842bb8d3e040c15d85f325a626f44b68c110dee11943728b3716822d1459e863f1b561c941c5836e8dcb4b4c4df8c3119e2119469a915306420c5c0dc91410dca0cfc550889f15450aee34f81030dee0aec759c0ff1acb39148bf46f788ca359475991f2857719b415d4545917620aa213d12d0c5d0aee08186f7012a1a7c2138b3716822d1459e91eb1d660aec894917f01f2019c2a290ef0372367444f838b256944a61d88d9d25910aee15d917f020203e48b9898e857701940308e45057604045b191609d670f5c1f891d6884f1bdc23280950d3e35948ae917f01f2019c894854521de4aec0dc8d9d22c6454c909838b133626846088967100a3acc2e191c70a9a18ac213862c8a8b15142648481227944a62328d6522fe45dc894517f801a0e0a8bbc10101f201ec8b9c067099a45be23e844ca25344a41238c5aa2bb1a7c2328d650dee1e6404a806500c23914080915d010608cc15d838104da0a8c0dc9213257600f423e857ca2bb11946b28e45020244a481a8014a25307a45b1902d002e411c6dd801f13160c7c31f8c251f6d2d8e5b1807c9acb0f5c6b2881d07e24572081c103216e3de4894916f0c1a45828b7d12902061b7c370869f0fda18347bc90b722de090c00b801323b145be5bf87190e3a1dac2db916902aa0e228b4c5f3002a004c47492911281457e0a8915ea2c3004c772515f825202ba894d1290205453e8968f5ca2531b7c8945149891e15f2898d1871b4544b62f091e4a2533de485b8f9301fe435669285c0a16f461c826c78f20713e4e00b90471f2512a61f984a89d7f0e9c75f41038dbe42dc08142b790e6230c15b4a338f0e1a02081c1030dbe28cc08186df146d3a7626980169cc701948264ded9a4a16e26d0d2831f05010e19282d50386010a6b2cdfb0fe626646188bef237220748348d651f06298c51689ef04b62ce26b2ca67146227cc12d8b3e8207040c36f928b1a4b290c2be4ba596722aa45a28afd15ae2b041a2912c972309c41ea4103972217842f280670dbe15f45218c570cda040a5c8c6df1dd21fb434f86e10dbe17842f280670b8615f42378a43174a26c44df880508da34941eb8b909a4b315c2378ba5136236844024c578b82040411b8233007e121c3354ba599e230c48e288dc9723398c40e48dd966e2fcc59e483b936226cc4ac898714122e42335c01701fe1702089ca3914da2cdc5538113165d085e57d83a1157d025610b85030cd60254692857c8dc723d43d946dd95d24a5457d449f8c5210c2236cabb19562bda224c03f0076160a188d0c7047636440d981038592431c13b4095812a085c2d9850302060c44300860b0c1a11b424f86e30dde1b5c2c0904708921f8c8bb44498dba11245c746dd8be204ac1c1446d842e140c335846c8b272a9459a8ad30386450218ed0c707090c4604a82170a061b74374846c855b066c7e040e5964e2b7c8318af0812b0c7410b8311055a178c227869f0cd617cc04a85f30b122c7459180e516410ab618e8103042e16cc1888b8f055a432c22482bd0bc617a42f98503089e1a7c335846d0da61bb42c987eb11b9164e41789391bda10c2224c3bd1749044e0898ad486230c7410b85f30b86113c34f8601089219ac7fd8311226220044d58bef0b123a7440d4449842e140c30085f1025604940948061063a0ab400e85b30be6040c227869f0c1a19ac23686d30dda06c41c18593242a499c62b436b8ef63f1218ec2ad042e16c492490ca855b47dc10bc2ad0892085c3f185b906d60c741568449042e432c6b2866b10761bbc36b91769e4b3fec7928b429acb112400d866b233216fc6b2811b0fea18d241dc07f1075432e305860d002d353e299879c9323180c302801688c3394c593436b86d6180415684490b7e03e4734831d0be60bec10b8103089e1a7c230866b13221bbc36c8d4f06ae40ea6a7cffb22be428495b8f2508aa353a4c8c4470036113c34f90cb08ba1b5c033899104663682865c46d00ca1fe43f3858107aa0e0406a8297062d11862248e6923410dae30082ad089216fc07c8e69063a17cc17d82170206113c34f91a108c23fec86586ef0db2358464b836b1e4a26fc8c58d4ea1971184227869f0fea1fe43f3866f0716431c22e8ffb192e3c946a791a516b22822792cb3f161a2cc48a48b269c5b175c5904d4f965644cc6a74c979612) (q (ReplayFast.packedGroup 6 0x2d140bd866913ea26f4608901923ce1c842e18a371a1a3ddc268923b22c2461c612ca21241d27d633685450ec60bfc01d8b3702f62d043b8807d15d219a440e8d2710360f5c57d85f3144230944fa92d71f41309626c8a371fda1704090874e8ec700ec0bd807d0d3e16742a286e70fda2c2c59b8b410ee22ba45368a3921fe1d8c4d889ab0c2233c45f788dd25a62074715847307d2252a5eac64b216119b601d8b3702f62d043b8807d15d21a7c56a83e516d626fc4de8cf1182223b46ca87ed15d22d145a08a6d13f643fc55f91e719a21bec80c916b1a4a13cc390810d044a1c6438e886f09ae23043cf82790461151601d817b00fa2ba402287ed157d00ee3f6803a861716244a5423f9fde146c4c28cf117e500ee03e817b0cd21a7c185823f09221b9c8e0854517aa033430086670cda28dc01d4bd58d3e1244373854524f219a45718a95155a1dc419f8d350fe617cc4cd8c110cce19b469d803b807615fa2a2d27920b237e48a989a11332259c5f78b750a8a011475892628a8b285c5288ae3152a2b0c3b88c25038629847a5881b0c821a1c28d8bd4847f01f42a2403b81a2034c01d823f09ae3dd48274d3b9fda28dc2e18d56861701f40bd830b0dce15162a2857d0afe290c51d85b90b821794825451388e62fca185c69f2382144c17f830b09d7011420a430ba4ee49e4392846513b229445718a95155a18fc19f8b5317d634d44cd89a1179e30444b381411b56347c3bf84eb1f7505ee3f6807d02f61d1c370830b168a2afc57482d7072e2a9c1028d3b11ae3b6a69dc8ef137e0dc440e82251a750c2e03e817b0e8e3de436f86e10d3e0c2a692c39705ae0dc262fc591150d0c2e1858c5f019a18040378d250ed61c5c26c8a4321da1614069921f0075349669687f313322fbc40e82051a4a2ac2696c33f1a593496102859914ed317e2c68ada8a73070429c430ba2a626645f78c5f06162b8a62fc0cd0c02317c3b58d250e2d317e40e8b6b15260814555430ba0b237e48a9899916ea26844b38a951586070c18580c518be1dac38b8a430b01317e0628c5f1a6935b60af8b8682f71fb40bd4c9b89be019a4d6c58d158d19a6334809482f71a7c03e86e10dbe16740bd8a7116722d1459f8aa9158245c419f861119361fca0bdc17b135a2cdc59e8aa7157e2ba410280cd072e3e0c30089bd0b7a23b407091c2935b16744d68a49155a2aec55c8a91019a184464d87f31a5b0d2453b4c9b934226644b38bef1b4126b64d687f316f30cfc1ca49ad8b3a266c4d089991862304446a88ed12ce2fbc5bc80cd1a2a18444d68c9b148a36845514c9b872e081419f8f83103a207c6168dad14ce28c443a4b799342259c5718a9515ca0cfc3bd8bf320ea34d2289d153133626844cc8c311822259c5f78fc30a262aec55c8aab1a922a42289c513135b2a8472e8b328a272de43bd91cf16d60814549417b8a262ce45a28aeb167e2aa4560817b067e34b47c145138b86144c59b8b3d23ce2a9c55f8ae9135608148b6451399360bfc2e1859d0a26266c6b689ac8a271fcc181833f0a2535b64cd89a1133230c4608896717de20146b68aa116662ae45718e5d840a473a6b6cd6d14922ab455d80cd0c2236826b6c39713b2294454a8ae5067e1dec6d0863f0e621dfc7c18d350bf23eea64dc5c3240a35b48a98b37167a2afc56a8ae90ef60e5c64d4d6d933626844cc8c1112ce2fbc4028fc324ca0e5c834407d8cce01f268dc81f103642843b892b69a0b119440e4269876209a41c04c87930e35b263acbef1fad085610a8b0c92a703e41ea46718b6e113403d42158bae2c0203ec7e900f9083e1fe83fb0029040e1c482a301fe005203ec0950d3e040c107895300fa08547ba92af09a216dc4c986711c4e0e0a4c9d18702aa45824a9ce3f04862d2426884d70e3206a4033879f01f2461c92f4215946e08544c7407d8fda083c081869f00fa3dd495785b109b219c48c38155205a474c00a801f0ee245a437391d88ce33dd495784d90b6213448d3922a80fb01f4081869f0fe6083c04a8a37042a19b495884d71692254c03c807b007600f472e407d841e040c04a899917de19c451b821500fa264c9588b391686090c0d484d10ee23d74033881d07ae3eb203ec0950206083c338899917de266c6088a37042a4ac403e84d109ae090c0d487191eba019c3cf91871f59085608086e5173217048fa918709a2135c033915f002501f604a8a3712a601f403d92b11292007c3cf84d10ee21c6440e823b135e0f5c7ae8067225a08542e1812b024a32ac7c289968ce326645f78b490ce22ce45a18771103a0f5c3728993146f136422687170a624aba338cb49146e19c25a4ce3f0486063426b8719053e1e7a51bc99917de266c60881010dca2e642e083d7230e183c2e184d7103a004c65583f51cfd19c633884d71f9a01f2338d2af06f7136422442bb98ea2072107c7ed05761b9c08184650d3e19c410783d7103a26fc4de8c31182225b41bd8b3716822d1459e863f0e4a347c7f4870a86f70dec51b912d1bd90dee3f981ad0c1e0cec1a090d506f60dfc13b82c514f919c62f992d31382261c2a28b3716162d045a28b3d1ada180459245458c0228da107c2bb0dce040c10785450ce2069c5a48b99131e31de2de85b901f213340334b49a25a46f2338cd650dca) (ReplayFast.packedGroup 6 0xd1443fc34914f9001e2f9812d13361a7c31b89a112ce00dc4d2885f13322dd42ce830b000e21fa7a3c5531072109c25dc74d0975109e033816f084d3ba67b083f11f960e044d4c23b00cd21fe2f989a91cb1001e4ab8eef0d3e18dc01b8be9182212445d0841708262e14433839112361d14723891110fe025c00384770d0a07bc32f87210afa120423e921f007d3a6e3a584d10bc21422042c08b01120f5c1ee841914a20e2c1c08d91070608ec080912d1fda02126e1c9a510be266c60883a51b862012745cc1112ae1cfc7a390a690571a7c31b89a112ce00dc4cd895717d2307c2f986fb0f4638544158ac11b162df43b589a915f920ae34f86371342259c4158037806e00d4342482b93322fbc2ce861116c620743b585f3135237ec4154e1d8c6e266c4ab85711dde2fa44d089671822066c5398661170a219c435845312361d147238f6b109920ae4cc8bef1342259c803899b12ae2fa461886371056387472c4e6d9a721a1272cc59114f9387612d841496c718dc4cc8bef1342259c803881902823ff4340803516c53856524833f1aa534ee01d85a099ff1fac0664caf971e3d725d4c4d10a112d8e28d894a94e70ea453949a99072154c7e6862b0e9a44b24b9c69f089e33fc04a482b8c0220aa480cba11ef507c60f892cc91033f9c4d4482b9072154c6088fa50e423da43154745801206f423b86848ae3116439f865c8617070c186813f061507c63a2803b0d3e07c45508b29110215c441548818d3e266c1b7457192ae30442b8482b8fd62ce21b7c7f306922a1a199c5171e5d07c63a2803b0dea1a7c2ce877b12e607c44e68a450666206c4df8cf117e60da43f58aa886d3206c4de896d182226fc4ac8fc51fbe34846608bb309de097408b85151c3a3cba199c7eb0be61dec5548edb12c634e45f941f19ac20da43f583330ef607c42f9836f149a20ac53841f18ef6206c42c89bf03e22564440436f86660d143bd8d61092216744808963137a2fcc7c18b6312aa256c5d6836e9203255c6088d3b0ae334842b88d5886df146c1b78285175239b421f8477098a249448d436f8a3600dc0a0807710ee240448e83ef06de11dc448843f06da1c3a5b1ccb503e222067ef8d3a90573b6c69743698fd61fcc4cc8bef1342259c5f9899b134a217c3bd8bed06d234d21b7c51b088211da1b4cf8302820f5c28d895717d206f40e181c103721dec661836908120dbc526834d062d0dbe0a0851b12da06f40e181c1006a20ac03b8e9b120224441f782e506da38c421f8ba886d30f5c4b6803505d216741b48b5d0112022c5298a710832349c395838b06de29421b4c96d182200d474d891111020d9c1b48cc123f1220649288bb110125ce01d8a9f0d3e16744b98349150925ce5148a5f0ef635843f98d35134226644b38bef17e61dfc7c28f828e8b00ec6b087a30d3e39743fe8b6314ce28c44f98b2b16662aec5518efd03360cfc39087f31336255c46a866109e2114c5be8af7105e1d141268e59171e2b94427c3b5102d1d1619f874512e625d443780bd109e32bc17a4b7d83360cfc3f9899b12ae19842298efd09e226844b38c1f1d16269442f899917de23546c5878516fa0f8c70a4b7d867e21cc4b9874500aa42ac16d8b7c9c2b3f9c3a2897312ea21cc4378f73073e104a6c5c19b067e1fcc4cd89570cc2114c4d08967183e3a2c19f87f31342259c75186810d0626645f7899b1a6a207428d8141105638c474d8f6a96c700ec72e8d610dea1a7c6c58aa115722ca477e833f0e421cbc3f9809513322fbc70a882f1dd2413c40f83d7040a2b8c1da881716c60e0a827c76b105e17cc2c48b1f0bc6154c8c18817084618c2774c33f0fe626645f78d35103a17cc1eb820515c60ed46b2881716c70e0407f8101171e08cc11b8b632059385655c8aa1067e2ca40cd8af50fe626645f7899b11aa255c4f78a2d14c6413c3c08ee9103e0f8c70a80bd073e0be2774c7810f061fcc4d2885f13322fbc2ce88191dd23dcc2fc8413163e0e2c2f1882d102d413e57a87f313322fbc69a881d02820f8482750758286046e08d8170a09f17cc2ce8ee90bee2c7c7f4c5e3105a3ed62a9862a9dd328b4531830a9b1700ec6b0869f1b1610243078fb50b3a3ba40374fe585aa2442774c77b067e1fcc69a8bed133626844cc895712da307c4b38bef17e63ba47c14fb58ef6297c5148a9f156e0cfc7da8d35134226644b38bef17e61dfc6a48fe49b171a7c6c548819102001c262870b0e1e1cbc7124ee98f360a2428d8d53040a3bf40cd8ee89b1747144d0896717e611bc3bd8d8b24313f967c1851b0282081447f4fa58b3a3f343b58fa49f9b20e42a9860109763f0e896862a9f4b1fcc4cc8bef1342259c69a8681103a3e1628d8141061538f63c28e3c9a5f258c4cd89bd196a1fcc7c181b9064234ba7bac3f107013cc60cd8fde9dd320ac330872d1176249421c8e25098a2ea276dc96d182235647f48bb29cbb00ec3f74da1996a06e490d45778aee0be26abc0d108fa00fa69dcaa906922a3a668cb35196a2cea4fad0eb08591d8e1a2866d868e29d22a2cae30ef62b9201dc7e9007505ee9438aac80fb25c44e0403b8fda00ec2a28b4500fa2ba43368abf02f60e5c16b8a6d147227ec190835315f62a341ee86699e62096a0bdc66d00762afc3b1807d15d2)))) (q (q (ReplayFast.packedGroup 6 0x170c0f885c101c2176c57483dd0722308c94a89ab0ed623ac38d822506e9176e71f8101131d13862f98b451a76025431b8a6d147227ec34f866d164a175c2fb85f903e236ec2ed8de315d2308c4db885f09c22a326f1cf6b1bc62d6a2edcd3b137e26f46788c111f0a176a6f1ca6d147227ec3b5878716ba2e1408380670be208e45cc898e9b771cfc2b88d3396b23312336c5f30aee2ba441585df0bba16d433689be8b6b0e441ee85f30df629b451c89fb185a20743c38d3311c216d269dceef16b23e6a699c95711da3bbc4378b8511822d7409d888186ea3ee41b9482b95d20e442f98805136219b647185b59ace04d456a45779c4e15dc5cc8fed0b72263c26b8243216e0e1c07f8ee48aef44b411d8b7f1fc20e1c4c785b51c7d07c626c916e810b431c856400783e200ec37a8007010a2a8459485771e9e1d242f1882d0fd63fa440b8ab90c0a180c1c5884b205a42dc57145778aee153c74d8f4e8aef2ce434f857715ea20ac7a74577868a3fe4699899b13322b8c4ab8c1111aa2fbc40f83d7215a0e2c7138803100a2ae47d8819b0aee1982042c007007607c437a8085110219b45134979819a2b82336c749012a2d8c2f1882d0aa63fa440b86050c0624e4336878f2172264400a8944910322044bc920696fb004c6dd497991021d2404a869f12f12736287868092f32d8c4bc8fc513322fbc4e649798c6e3fe44cd89a112ae259c5f4803713ea25e25b1c74909a2153c2f38508939b207c1eb858915e224e43f590ad24e525e631b87fd0df61e8c5be858912f126a685690d1224922063a4869f0bc620b42a987eb1fd2205c74d86050c0624e48e289a11332259c5f7866d0ed61e3c85c900b10463ff44c880151b760f5c0e1921b132919b63ea8719051e09b4166408580761684003803b03e21bd40428aa9240e1a7c2a98e9b0cda2a5c415c5910c0220aa336ca451416273433687f31a6a266c4cc87850f0e30445f78f9b1a76207a042c08513ea02145b1869f000e34d43b581f11102018c6f148818d3e00ec37a8491000e02144408f7b0fe634d43c281f1233e26645f7881f07ae18dc4d08967006e266c4ab8be918223a2c7778e1d0b122ad44d48adf1c26177c76b4f7b8b122bc2440c085000e00ec0f886f50d3e27d4204883f1ff20d143d18d3511021dac032874b09a2153c5b6d1470faa0a3c38d4085807607c437a8085068a0d243008b6c9c2b05bc7d94b6d8aa63a6c4158a7c810b180404249a99ec226a45b64d8b8f1e0b0c1f990870861220620486371342259c01b899b12ae2fa44cc8bef0df6207c7bd8eef1b15021601d869f0fe6269442f89a1183e07c437a8007010a220434f87f30aa63a6c69a876b1e8e2bf44cc8bef103e0f5c62c869f0c6e26844b380370aa63a6c24881351c3a31347b58aae93530e0407c89a8810b154c74d869f010a3852440c4090d3e18dc3f989a112ce00dc4cd895717d2154c74d86fb0f463f0c7778d8b11013f0e34f87f30aa63a6c3d18f7b881226844b38f850c6e00dc4cd895717d226645f786fb18b2207c69d8d8b9ef62df45604d3b98223a2c4804007807607c437a85f31a76001c7f48d8b1f8633fc5714fc38e9232bc11d83bd1ef244c488083869b1717cc7f48d8b1f8633fc54a4fc38e9232bc11d83bd1fc23de4898838701fe36ea6c5c69f1f86362c3f94fc3867e3e963f5860e9b17268460f869f1b161fac70a4d8b8d3e18dc4d08967006e266c4ab8be90be63fa43a485890fd6033455a8adf1b1632bc3b5908092f31fac55a436fa1a22e3a003cd3b007607c437a869f000e2a8459c836f12f23d3e2c48b1e92f317cc7a78af5068a25e27a7c99917de266c60885531d3620e47a3876b0f7e1e343c7881d205a0f5c0b684311e9e18c274dc74b012a3a6a4bcc99916ea2fbc4cd8c1112ae18444f78a2d14c617cc37d87a30d3e16742048ba11f3604d456792b7103a30b44bc80711b6617fc3ee8fa5128d25e64cc8b7517de266c4ab894b0f123d2c4bc87dd1f4b15c45c24007800e01ba09ac5531876034c8898fa50e9a1f147e140078d3e001c09a8fc596c61fca09ac0071a7600ec0f886f5026a2d8e1a4830b8b122a0a09ac135233e27d434f89a112ce3e1431b803713322dd45f785f3092216742c48af116c630b4185894b159638740968ab50afa30961a6848108fa43ac6124fa58afa15fc240847d01a2487c2244135881220fc8cf813513eb162452d41358d3e17cc09a84a3894615f22edc5f70bf22d745c285db074a201209ac99b12ae3bbc74589a112ce3e1431b803717d2269442f899917de30442f9859d174216245c28b63103a30b43b58b5d026a105c20982a507221f5456f87210e9a20042e18f5c800f34ec2f9803b03e21bd434f8553000e3fe43f9834914fa20e441585e10c5520ae2a988391e8e18cc3c6878f02da2542003c03b0dea154c69d86370be607c44cd89a1134a255c60f885f12e620ac1748e9b13ea001c72f4f8583821e1c7fe4f7b87ae47e47b5ce27215922064d2885f1336255c4404f6989e61972003c5531d36001a4fac08506922902042c08b010e1a7c10381c3149a02145298839069a3d847a387bf0f1a27d2042c08b0112021420b400793363a2c4cc8bef0d3e26844b390070c6e00dc30885f30b3a2d8c40e8c2d0ed6252c7b98f47000e) (q (ReplayFast.packedGroup 6 0x16f42bf8d891422411c8c3820c8bcf20c40c8cba9102e430c0c845b18076001c378809503e233cc2538de30d3e128c421881719da34343b884d12476430c2d885f30bce34d41a0833b14f9179e5578a77068e34d22d8c5bd0afe02b47d544a3812a07c45d4860124ba16f408d84a30c59129e00385b119e6179c01d80070de2178c6f1869f19da392c25389729c971fcc75683411c962a0a6cbc23b1fc116c630585b1255d129e253857c9997266c4cc896d17de3efc67284b9199525ce4cd89a112ae259c4cf897308de365c16744418ee218dc55f8a3913f62ba41ee82d71a4e26fc4de88d719e2232c4768c47133e11048e18371014a05f41418851115a23040e681f91a05370607c8dc121092f465f78d1a92e71a7c31b877112e62f4270ecd73244a2b6270acaf506762ae25d4c54d1751378e3f58cf399e600ec00385a1234536ee2be847d06a636865109011255133ce01d800719e6317c8d14d338a6e1eaa67fcab906822a1a679c00719e600ec72f91a299e7001c01d91a308aa38a2676c5891645333e138913097b31fcc5e5c59114fa0cec53b4b8f828a05c25b6c4a30c552d8e53d8a7d25262a2a4e1c5e10a9a18aa4d4ce47221e21124c9c3e91049263e0aa8e7093130b5431b819b064a35244158962929f421407c892f85320e0a480c2d711252376161878f210d20fe00b8bd89057255c46a8e5712211f161ac81ab04311ede45c8e248deb2c146c98b068c33154431545f9a186205a2edc353202228847d045b5871a0cec208457795be0b5c55a4111822209fa1e0c2c7078115d6165835910723d8421643c186b20f0441c842c86d31e6c5ac8980800f0da400386ed196d150e7b381cc884f3de41e3c0150f1e487a1e1c83918050dd656f8d1515690da600386ed11690c4609d894a85fb2b8c6118af4849f2b6c6118aec84731b941278012846313647bc90b70cd504d609482fc822703e42e040078076001c59b8b2f154e044c39081350e922cf43bd8231103626fc4ac8c6f084d08c609a81130ebe2e3c61c8749000e00ec37a85f30472059607c85bc826b001c01d8b2f0d3e16745a28369000e04d45748b450076044c3db87c70f8a1c845538b2f166e29b44fd86f509221e8c34f874d1b721d2c083816520ca2bec1888b25019a08c40ac8637198a175c6dd8375135626d45c28bef129e24bc30c8c590a850c46574906515f644b470a423195d20f0c667843508622b5419083d71d5628fa0b2c107154e17cc5748b450c6e29b451c89fb09221a7c0b28b250bee17e46dd83751c2608c20b2c5f315d23d1c57d8ff1105626ac2ee8bef0b6904d60038b4500762cbc34f859d06d2001c08987a30e9a36e401d86f5166e2cbc5538b45026a041c390863714da28e44fd84910d3e05945928cc50bae36ec1ba89b1135626d45c28cf117de253c4978f8518b215da0b2c601229d04d608387210c6e29b451c89fb0d3e17cc8a78b250bee17e46628dbb06ea26c45c28cf11f0a2d72089c00700761bd409a811302ca08e45538ae9165e15d457d882f0fd6064406642398be62ba45538b2f04722bec41787eb019a178c7da4239966e2cf43bd8d27137e235c4ed842682cb001c59b8113167a1dec09a8aa700761bd434f816510b2206c0e189bf15aa33c411c882f076a205c5c782c9078d08e659b8f170fd63fa430286030bb636820b2c5f30076001c09a86f51fd23c5a089c03b0dea04d404a8b63000e044c41789390fd6205c7bc8abf171e178c0b283108227001c01d86f5026a08e45538b2f15f6044c57485759796109e3f58abe822700ec37a8007026a02545b187fd06ce1fac55f8427022626a40aa83fb1ef24582213c007026a00ec37a809516c61fac55f83670ffa044c41f89a882272a9c7908b2f03362bec59b8ad521b2044c0e182d51f5e238446a857505e908e62f98fe9084e02545b18239105e24e43f58817019a2e3c188c31115d108e62f98fe9012a07c411c8cff15d108e665783bd04763f844c78d91047220fc1c380ff1ce504d6003803b165e1a7c2ce8b45026a0da64808b37167a1dec53689fb06d2206c67988dc920300ec5978b450be61a7c59b8b3d0ef63b6c2be896308de237241fc3fd07f6458426b878d23e21c6a3a2c1010dca306c1c4860d0482004a2bbcb5d0a863dcc30c4135826a3972270ce3f1b221344863431189c20c420aec3e1120104d6003803b165e2cdc31b8aa70dea04d40ae8f168a9f412c2bf42318c6e08c43c389651f0908c65ae8877123a08c21baceef0e8234ca118c8bb0df62e140838edf073617c44d889ab0b7a33c447580e10e8a08c41ba44e187e60fd48b044278f1a1524240898882bb154c2bb883915d20574302860322c21e3c8bd415d8aa63a6c7b088390d3e109c7a382c90ed61e343c7916102da333c56a928519f504d65a28aa715f613840ae8ae91e36418c4df85d711c62c946b38ad50c0204d20aecaa7168a2bec69d863709221e8c34f8577164a175c6dd815d1ed60194268854f107e1dac3c6878f103645844de80ff182233b241fc83f16d905762eb8a6d147227ec1eb881f137e26f44e18cf11822253c7c28ba100b62e14498815d0a161e147fa8ad50cdb0ff42edc3fb22c105765ae854302ba18622bbc5531d363dac2bb8603132513865a280950be61384268854f0a12) (ReplayFast.packedGroup 6 0x2c9c58e8adf156a2a74565909f13c60f946068df6823b15fc50885bc815720d469787fa805702ac08e802a81cb0dd441a85c30b3a41142b78b27144a296c56f8af101ca04c41c883dd252a147c4d5878711d60c443f3857686230c441b9456f86ea20d42e18d2f0fce1fdc0b18cdb0afa15fc81a847d075a13e426e85f1020e109e7b480cd1db618dc2138dd91c96376431b82d70df616749479191136226ac11288cb17de23ac2b08daf1ae6318c077876b0f0e223c38c88bf0e4207e42b744278afe03440698449241e100c61f842707ae0b0410d8721031e15bc725d1bf15f915be16b928f231a41544d8895911ae198c2b782f690eb1a9c7ef43759c96058c3f385c31a5e1fec1908ba91a5e1fec19085c30b3a15fc1d684f90be2041c0c88b27144a296c56f8af106ea03948c683dd252a26c44d5851f11ae23ac43a41918b3a3da419080cd06ae3b6c31b81909d5b2bb42c78a7c9c97058c3f38d2f0ff60d7c1aa8ead0afa11bc0668ae120a62a5453d8ac30c6e1a9c7254ba995c62ce458f8af524de2a1c17e8f6d1be906466ec8191151e2bf477f8ac08323376482c928f231a26c44d589b711ae232c5f788eb10be15847c18daf103a0dc41b9904903221e1c0fc8e7517513dee58e8ab5153a2c8456589898d4e2622095cf77025617c27bbc5071eed04ae095812508693dde27f87d89ed703347b4c58b14f53d1e3598a9e9e772adc3918aba9e2f2adc5488d77155d34be00387e31a5d3b96850916492f325e40668a9515862b6475692a524f13b6e5798ae1156e2c7454283dd1dfd3ab60668ae297a71c8c5e94d3d856230f2697cead1a5e2ae476d8ead15c634f400380450dde33b276dcead15c634bc0038b1f019a1bbc2c38b049daf0c9419e8a789d5b001c3f28eac9da3115c5844ead800e3ab43778cda990f321c94b8f2508aa44ca756cd3d1a5e378e93c91c11b3e11549504c879ff63c944008de313662cb45818b1d190e2caa755c77116853a6e3b88b2c9ce3020491c4e5f95d62c9c72eca8f15fa2b048fc8efe9caf141c3b44e4b81762f126f1c4551612357c5914dc189a217842dc4d9fa5462b9a67accf50619350e16b929e93b7234c4ed4d3d800e1ba466dccdb0afd34ce0668adf0b0e2b6a697c7e7000d33ce22b915699db30ec66dc57d14860eb2665c77b160d32be1358271086132561928abe875b16e41d685c098cf06b413b4c1791de0dca5e4cabb19662bda5e3caaf19fa29f25d4cbc901dd2e365658b6d8b1629e2277c4ef1ed12d8e320845a944f02b466d85c109f216f24b9c4b9128b18fc6cf490d89ae271a185c30b056510e621c86809087004c00a8ed112891bc659a8b29249634f22f4c4d12241129e2538b368b6313e42e0450f9b723de2253cd6715a9128e16e891088830cfc4f143058d0a0c1444944019c5a2cfa17dc80d24e244cc716872b1fe240bc578424f82de18c210ad18d1005083626c82fa83232f1c2554165961a0854127413195e2308c56f405d92ce261c3ba8ffd04fa1eb201dc13102cd001e01d80070de61bc46798165165e289c5948b2d0ee228a452f869f0b3a184402e8b2b150a1fac55b83410fe634d44d0899912ce2fbc5f9889f25023e0a02ecb29165a1dc434f87eb156e2a141a087f3134226644c38bef041a2bcc41881910e422dbc253805d0f5a05bc92182a51a85064641885e3012a0642106c5e316522cb43b88d2715c208343aa8c171eb908362f184a282cb0834546816508810c2e49488c682cb33cc0b28831000e00ec37885e30b6105961068cf30bc6001c01d830b02ca10045a08b3d166e1dc434f850e8bcf24347c1450f95f64a2c28784b915d2319c7df4165841a1a7c01d80070de233cc5a08de3157e0c2c04a8f17167a1c8c59b87710c6e28e44fd85e302ca20c440b8939076a15342848ae909720b5c7df896f12e225b44ac88cb1cee27044c18bbf0ac238ac40d881d0f56065442489ce82cb2a3405d8b370ee22bec19c816515d20b5c1c691e11a4d05962f18b3d166e1dc430081650a1f1c8c9458601097216f47df80ff12da05c44c18d330c59129e5b785e910850c2e1068a8d061611062c58b248617083459b80071682378c679803b0de607b41858b6f0eaa1bec55f8601195e32545748afb071a1102185ccf30bc6001c01d84a30de1083662f830b0d3e001c01d86f119e6378c248820d094e179c23284150e421844714850f0fe642941a08a7d106216c63008b6c8a1f266c4d085b112ae261c4b38057214e1eac4cf850f0a8210e4496891908ed179e2f3830a90872e346e045e7800e00ec3788cf31bc608343908b6f020e1054248869f0c2238a42d887f3214a0d0453e8601192916c63b8899b1342255c4c3896717d22efc8538e850f56267c0ce84e90a1e3cea106cde319e600ec00386f10d3e025410684650b62179c59a8ab9150e2ccc1a08ccb0fe5179e1858465082a38a42f388430a9a142425c92cd19963efc3f9896d1a5e4912421ce291272430c421899917de16445b145e79c52205c41885e710871fcc852834114f9179e714846519964b322d8ccf3094f178c185c591061508361068c5e894702542f384a2841b129c6f18cf30076001c37886f30b6208342688d0c841b02542f381f10d3e48ec49c8ced0ee208342f98ead1a6a0d04185420d9eee))) (q (ReplayFast.packedGroup 6 0x1f946ed8d8706ae343488b8ddf048644dc305860d002a074c0d1818d227a1da42808505042544f68c38ba2a26f15fc81a904f01a9445e3a28101183644dc3069117002544de0808c1b0afe2e648278dd3210e44c48234ddba20a1f943fe8d0d224200647999087226e37b4305860d091e376a89bc24306ae36840ea820f0346182c7ae4d0d8ffa136468690871fda16fc86580f904821c7c1508381224b09d41ea5121a5521d140808c1b091e15f42c0860d208e445e12091871fc2443e13a8ba6998b37b42f98bd1998a2f444d54f33848638fc38c84d714861e7c1508ba30af9333e6868f3304862d2471f8719036e135c667879e9e674aa46978f3307f61d12882c7e50fc6394c1885101886610b409181729feb089c4024d7da35a3fd23b6cb2915e62a7c5988b2b0d5a0ac43b68d7c9fab3f5459650ff85c221327eacb29163a2cc45818fd516553fd659c8afd16622aa47fa8ad69caf0e2c6854ba78ed2395c5d34d0d89b2343451b924923d240f2876c297043543ae722824693770e844dd50b981f20e22783c2d506463c1c5d850ab85aa232a6f3cde718dd31a655c8ab718d22b0284fc4d90cd5424e26c871ea10f398c72b5085827a391481b80ae98c7207c40d83d70ed614f25d8c2d507be0c8c6314a03940644aa287c5c31c5a16e43bd84b91761044e26b81130a1d416e16a9054929f42dc3a68db91eba374c4a750539abe1c8485b504f80fe03fc2de85c109f2374c73185f1070e04a411c904f09ba0074123504f89b2090c03c5049a45e2b5a816c7b30e6e150280fd22d15e5381e16e8e069fd30d7c6c34f079e0e33527e6c35f0ff5320e41986e90aa6320a7e5caf3194e2a12647c7d7191e1f427e2c56d05e53f0e0098017002a25ea7dcc7e315d53ec64b888909f5726f46934f9b88c6019a7c2c51f0a221ec27bdc86710d6211445080b505e60bdc19b81a09ef30f6c8dd4f6d8e7206745df4e3d8d4e38f2334c3a10cd13c4e78981b49e6718348d94b8982aa2e22645c6ad22b1029e16d80a687730ee47e5483b991620ea11cc10104713c1e01a8f069e2700b4789405d8d42017215bc08b056d19be1f9866e9da7005c7694b8980fe4412389c71317110c3e41c830e9e5f20d482d48dd8d46401a001c2e90005071e32181c69087005c42146258c4a2372776c6a71f091dfe31f877e851720e41454ed585ae407a053c561014d1f1616287c49d230b5c9104e6d86a6445a72ec1e51d21220620488808667138c1994b4b85d22d2a725c08321251a6e2718f2e8287050c34d4a4f84ea293a6eac089011610620e3c775038e1a0a6e0c7751eca1a0a6ddc7471ef102ae3f180aa9acf49f45808aed15623bfc53f4cdb99b62b9a6abcb1f166a2ccc65c8b049a5f15fc6ab857c99db2bc457b8cb915d9336e57c83dd22c9335e2c58a8a99731c8c7e94c0d9ef62c7a605c2f31202234a5e2caab1596375453c40ab8fca02aa5d4cba90d661aac5524ba996121ab454c4b8f845a32e2531c3dd171d22061ad832d14ed15be4728c1f0401046e0928156815734bc055811b16722cc431b857d08de15bc41b87e70ff62a3c0b1835506be02ec56b8aa922fa15de3538bc48adf15f4237857f16622ce4575856f094a33b22b7cafd16863aac90b899e894b20cc2b7411b815634bc2bb811b106e1f9c3fd835506be302a08dc0ab0aee45d408d89eb16522cb452f8af307223a6c8fe929520fe349c2e185df0bba1c8451587250e7a26f47f6925b1b8221bc476923b108616f4460827901c2220208dc0ab023633b21a8c45719ad046e08d8af524de2a1c5318a2d13de2ea208dc0ab0afa11f4240857f018a15dc6978c0d06a2034406984491da6483c3f381df05260a646f1822103461294896862d023616f2606c45513ee28d45348af915a6493c0b182dd0646303264bc7e715792ea60b18b8f87220b5c334435186ae0d446f14577815620cc2bb905b19d915de05588330afe33b42b7c5530c6618ac0928b8e86eb238c12d435b86460c9c53e419195c615bc58f40e585ba39846b340ab8156039408e8191023a0c441ad8aeb15fa47e41ba835106ba4a9a1adc11d0622367c1ad8de306ae3b9422a8eda86b70c841a8835d19b5039669780ab0622039442087fa862344dc593411d86b60d7c8bc40e5a086394c3f380ab1b3e175c072811d0ee2285422a8c732485047682c8abd15a62a2c91b8397064e3cca072c0ab22f2039464b84550f7903962bf857d1b76034c240847d07ee3b4a055c0e501560c440c8811d164e279c5128a5b15be2bc41ee83910aee2bc41a8835d15962a746b38ed511c10646190924b1751047618880ab023a2bac5988afd23f20dd431b8aeb06a20d7456b8aa90d4e359c0e188e512ce39b208ec3110156039408e85d7032104761a8811c9ae728442bf4cdb8bae331c61189b1136e238c42f8eed14f2359c53a4cc78b1629f2631c8cb04b50c460558311164e279c5128a5b15be2bc41c883dd0fce15de55a85770cd22a0a606c25b11c6331a334c3390cd1209e413825a862302ac3f3831115c62ce42b7caf515720b5c0078a86884f0c8c60443118fce02ac1888e5d15d50dd68df8ac086231f9c05580e51a5e175c2bf857d02c616f42dc904b089614a40318107084e1372098caed194a2bda055c7e701560c841af83551ed6) (q (ReplayFast.packedGroup 6 0x18dc7e94841990e04ae41a82cb0dd604aa29ac08100fe03fc03c866b048e13e418e44d3a07a003c6f69087146e4aa41bdc74502020fd41f98c1b1f250b4e2f880f906f617020b2c7e7001e0fc43f18355188a034c51083170fca0594305857b24fe402c9078291052e40e41c08389218e16dc6c4844d0866117441a8c8682cb059400783f10fc61f941aa8c4501a6134c230831705a635846b28d890372321c41a842f071610044d8895919e214d45948b05191233ca29ac7fb0afa1a7c5aa44d39a5e40d4785801485a7021403284d11eba141c71f8f0282cb003c1aa8c4501a60fc45108317198a40ec8088e6f1f42134c24385c10b7203e43f185f109fe140c283853513ae1e6441a82cb0dd61f62007c00f015617cc3f387e302ca1f9c00782d30a1f3dac93942d38fc61f943f38163001e02ac306860b0be60d5c16981d9062e143c72f8e5705f5143e1eb82d31cbe280c8c342d3880649fa0efc2c103b208820b2ce5f03be31344de8c110263175c947400f82ca0b4c3f181630fce1f9453781310be6143c6be800f1819143e306860b0be6329437d83670f46414c420850f0bae3bfc55a8ac5152e2bcc4cb82d503360c9431b86a718c620ac4de484195fa4144420413194de1f8c3f3813102ca253c5e84a6f8fc61f943f3816302ca04c41698a6f1c7617cc2308e57080244ac1d087ff15ee35645794e5793562fbc8228d931642162c5444e3b8fca1f9c3f18d2f206a413c10792bb005a41ac0db4a6f94de44f44a74e2398e610024bcc5d712f124be4978386994b1364865878f1d952ad63a2801307ae090440f8e571fc1210659c89ff15822bf45548a7115ae450c59882d50386116466a88e112ae2354637802f1c4638ea098c2d302ca1fc43f181630fce1f940988f7d194a17cc305860d06ce0dac2878fb720a504c63f187e505a605942308ab502621f943f1846102c60e8420089b112b241144208a9d16422c743958c6e9083175c2c58840956b1f9c3f18ca5227a29be1fd904c826304c457a48238fb21f3c14a82cc8a1f2bc45658a9d14de2ad21b5cb31161a115c8a142d38fca143c3f388230fc63b9416985f303be003c72942d38fc61f9c169400f9ac2175c0078af515e60dac57b400f8bae003c5b6914720ce44de3958aba9047059428787e70fc6058c77281df129e17cc305860d1ca6208c815904d216e0f5c501494f929e40d42bf904f208d3b961ab8cc51dca40ec81a913381a6411a6c7cddf01aa363a411cb6d104631b2287c7e70a1d1006402880308021cac899450f8a1e44da7becd611efa2bd4567914716713df66b08f7d1abe451c098c13115e1451e16a83a107be0c8c6048c1111aa24447e288049abf2b345658ac71bde357a7bec9ff216a2bf456b8b0d14e228f48d68b3f0d4a0f7c16a8323197e302441589110392255c46a819d1c8e330c7be497988da40bc4bc8af2a26f1f8c33481dea0a72bd459c924b1dfd280e3908a029f6f175c77f8aed15e6414c8154eff995626ac5f78c6d103e3edc1eb904c994b253c652400f959a2a140078ab68a1f41140b2835720761f8c3f38cc5194a1f94334850e9dcb15fc662c357207644f2652c113209e3e4a287caf1163a2c9c5808ab51642143c652413195e6175c0984979900232ac236872b156d210653f8a89194a2a121e8c3d1256e207a411c9bd1822162c53b8f59151d19a62c384b38b1629fa167c57d0afe290c66241df93ce289452d8af1164e2b2c5418ab507be0b54334400f85aa003a0c8c4b5096613f4167416582ca06440ef87e50fce25e20b2c19103be02ac2f981650fce41647728823137e235c4718cf1186a1f9476d8eff064221046c34effa0b23bfc4cf846f0b0203145c69105861235149364c3595be2bc45418ab5071a329a411d241186a489c41148418fc621020b2c7e303be02ac2f981910fca0c4468d89bd1822161c0b246f18de22ce26b3cd6715b53bfe77f8af496472c745918b01108e2c826f1c587158d06460ef87e3220a1f9c8b881910fca378a882c7e31082077c055860d0c160d5c3f28d571da6321c0ec804b062e0a6414982a1230e1c7c10c82730b6e2e9a77fd26f150e2ae477f8ae2a0af1f946434ba997522cd455086c51609164e88285929fab0f7c16a8cbe97a315f42bf848108fa2844109c5c120ae16f20efc2130fc61f94643831103be1f9c16985f31ff62f4472942d38afe40d4513913683bf084c3f188410f321f9c3f28311190e355c0ef85f31ff611948a38dff167e2b0457e8b43220e2aa20efc57d0afe34bc24080d3041e005411e81df07020b4c1514d5786ae361a643cd611faa321c2328d56a2a7335c5915147963a45062c58a8485a709b4169513d8c1618348fd503b87f640ea890d1d517e5445e5948b2b12ca2fca676caf919da2bca79dcf3b157932ee1918cbaa20b161c94d8b04999f15f42bf844b198b28442e042138fce084a280c3fb07fa3b4a109c2130fca44143fe8311198a445c28092a9199e44842f9860b0c1a2f4400a87212279448688b91369e672d248988d0d84e206da667cccf210e34342bf90350b7216f40698713208d376e84385bd0b7203fc26b87131f2533163f28213220a1ff4188850122423ccc3909087198a37b4686c60b0c1a4aec3b4c273036d14063f28d0d2209084e88287fd1082) (ReplayFast.packedGroup 6 0x1b940c884490f32358411e838102060e2c0e980a91afa451c3cf447b81fe05446b243158fce1f8c6978ee501a6083c95d89af0de20e020d1c00d0c020b3c00686010afa290c2e080ff1bda44b462b85e50b8611bc2bf87e50fce1f8c0b881a310662544319854b1f260dec1fd8381071617543428d61100a26c44ac8cf1062a33cc58289890d010c566b08b2922961a020d1c00d0c0215f452185c101fe37b48968c570b8611bc2bf87e50fce1f8c23d83d70a022eac18a91af138e06340d18d611ff6063c342876d100211946a6911688f71f8c300857d1486170407f8ded225a315c2e1846f0fca1f9c0b1838103220e2c7fd894f100e26c44ac847b0d0a02a43cf8cf31c122a6223dc35706f6121c6d04085a18e35943728085070203fc07c87990ec211ea042c95301090dee4bd837a9317152c319498999962c121bdd04706f525ee1ab903a8edb3fec8d6876c8e271c4c497419192a6359437280f9215a06448928b9116924aa24a9c0650bc23d724a8d1131b721c6a081c10307020e241368952929f46b45868b3918d62cc223dc02d00ce44a484592a908f63b4a4a4c1eb151d143e739850f0809250631f870c90831ab467547d796622d0c57e8aa917a62cfa3cfd22d15e91db659c8b3116862bf45608de715511d3e16a8e0488f7151c23d8e9d23b51bd630281128de326bc377d0b917211a166448b031e8e2ca22eacb0d0b1e2a3a2c9c9510b1e3f0a29dc2cd04c609b41c0450f85261f5a270c747216d01ee5cc823d046631dc03d44d395c22b8c573845515d5123e11d874f0e390dee1ab8bff187e0c621b5c8d31a050b4e39d853b1aa107c616a901c83d72a1c54584551509064626c8fed225a293c8304165a03e2bd2095cf73082504768248ace8227044c07f86e524be01e2089c07f0102427a054cffb0eda2cb2007c081209d0036007800d0156182c30687e70152044c7ce850e82271f943f387e30be60474769811302561bc4639923e82570c4493489bd1822394c2eb8d9f142a48da089c3f706320c5c2bd81d9052201240c887f5220102a63f3800d001e02a47ce8d3281531f940b187e3001a02ac306860b0be6003c08e8ed3190e02a41fb8a21062e483c14b829f212502a618885d50bae02a43788d151b3d02a693589aa801b003c3f8816502561f8c054800d03d617cc305860d02c61f9c3f28113106a1ba402481f11b1e005411e83f305860e0486383b106f636a20f8c60d0c16006c0808013206224bc2bd8a6e822730347fd81130bae4b1c40041eb801a02a40b28bd082272ce485a8aa9167e262456b400d81521f8c095816506ce003c00685f30c16183408988350fce1f941b5848f03d6432c1f982c303e2323c3fc866f08660ecc0b941f18ed60a6c0f8838083d70b4c0f5448f86ce0dac089801507e60b0c11e838107160ec40db90ef1bd606e4647869f1ac2100489f89b1135625645f7915508ae1bd2169c8350202004c49783f305860ecc1c4829b191e1fe40b9843283e30e2c711881a83d725ec4a0898b12922654359914482272ea496989bf138233c44c391c7239a164c897400d8fc604ac0b2800f1bda398c3f387e5036e003408983f303d606341bf90d48227003400e80a90fca0d9c09581650fc61f9c1b58163001e044c41a8ded1aca03e42be85f108de123c298852309be141c28587cf0d3e30340f88b2916662c148178b5919e507c66068d5f03e20b4c1d483a707da0fac1188351205e34445f9435193e628c45338b86846327ac5148a5f170d00363f18ded1cc602a4007823107ea0fcc7c98247001a3614224400d820200347f0423181521f9409581650fce0d9c3f1836b001e044c41a8ded1cc61b9429a8d65089203e42be85f108de121c00b82c31eee1a7c3fc866f071608c2169d12104d3161c583423183e22ca45998351160907c66b084011abe26c4678868517e6070c55141138fc6415c054c7e302ca003c08981f105a615fc81a8ccf142202a46b2801907ea03520f8c1130fc604ac00782690c16183411887e70fca3b4c1f9824120720214805806509a206dc38e90ef0a0a07c46ef42698afa15fc240847d0152090c88e87e70fca3b4c1f98f33207209a41bdc1b71bd502a622480a90e8a0fcc11c41138fc6003c269811305a7182c3068ca50462377c00a83f3209908c6306860b0e8a0fcc009411386f608c400e8113229108c6169874b0afa08c401f44d38fc61f9400784e10fc6134a169c2d31bd904ae3f3800f0fc60d7c0b287e50256182c306879f10821bbc76087991da60fcc15f894f047a074c081494f9b1e04047228389036a43b2420cf9d190d1e7e095860d0c1617cc3f2800f0fc60d7c0b287f10f3e1bbc76083111da60fcc15f8241207202141c4876b2016134410d92af031e2844390858108de37fc59c90b516863c7451b479f82561f9400787e31f3a1386306860b0be60c44769899707e640e44a78ba282571f9400787e306be13846f6812b108113863f2800f0fc60d7c0b290351d8215fc5088d6507ea0fcc769412b801e1f8c1af8ded0256134e3f2800f09a6376c1218e3f09c21c6426b83f30f3d29be05783b3018528de5608ad705aa2b0456b8a8f14070c9c67e499786223b4c1f982410e8a4aa426c8b7f0e3e253e390876b129e2ce49258d08929f37fc5988b43161a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c40538997024e03fc4a9807909b239a48438717012a1a2c4eb41278026005c47440a7801a1294365800f0ec202545c4800d0fce17dc00791cb014e43e42bd8101015e24bc09380c2814f029c0064671801a129436586d90d3e1f9c2fb800f0ce226444cbcf0f0f2e090438f85b7221e24ba4c8c6051322004c474d02b11d240a48198b7d003e1dac4218f6e8ce3003c302800d094a1b5c36586d90d3e1f9c2fb85f3239619c434786e50ff20fec18b46e5859e1b948d291810b622af455d8aab155e2a441ef8bd28b630b3c37291a5230216c47eb4671894a00343658761012a029e2fb800f101e029c62d86710711029e14e80a6932b43e405544a58bee00342528995015613fc3a290f8932b129437a800d0fce003c07f897b82aa254c01e84d91cd2374c1c1495382a6055484247d79002201439a9180894b17dc00684a50fae01fc33584ff18b643e23ebc00d0bee003c8e5879981fe05543b4d0eb071100fe3cb82410e3e316c26c803e8deb180400746f1852a0a4434a46e598ea26aa335c29705361a522fbc60b001d16c67fd89bd1926304422b8b6715d9164e545853d8b1e2c22007c00d0e26003a29ac837096a3fa4024412992b2198c17788ca80f714047e5400f801e003409486d10a6a01ec00e8c99002a03fc109407b801a04a4007807b0a6b1e2c8a7852984761d3438c44f9830e062434a829d070104a627c801d001e1f8c094800d0fce1f947fd821301fe0054965823d031e14d434f86d90dae1fd43fc81b700ca09c405f83810cde2f8c1eb85c30fae20044d889ab12b22fbc40e8e7b1fbe14a229ac01d042603fc00a823d25961f943f387e309fe0e0429a8271106e3f340db4535803a074c26e85b90b82179407f86f089f304a4006807b80f61db2167c2cf15ad0c56584876f160d0b3e57e83df0fad04a6007800d09f204a436b87e3059e453c3fa909d028e005496582731e1d0b3e0898314825313e4121800f0fc600343f8914f0fce01840b182cf07ae13fc1fe83f501fe16f41c385c307162e2c138876b031a075c09442cf82260b3c13992ca89f3003427c86d70d96003c3f18953229e02fc29a85b10a7a1e5c2c945b19732365c0098a4f1e1d14f650284d913f114d63f186f5028e1fd431944f9801e1f8c0068953229e13e437a8151187513e627f86e5059e00f43a884d9002e1e5c4fc4129a00a42d45a1902515522bf48be82d5064634f203dc10102522e62007c00d001e1b4463f807a83a7018c6e8407b801e1f8c03d800d0da2074a1bfc4d706fd003e00784498e2600321bfc795177508e611b8386825316c468e400f80f6003c09483f507e60052094c7e3001a08e436586d9001e0dfc00e800d0fce04a496581b700ca398c66e437f801a08e436586d9001e1f8c00687e70252005496587691e1d08e603d87e3001a074e27f83f502531f9c827400f80f6003400783f507e613fc09491ca801f0034007812900f60a740e980ff020230fc87c869c83a700343f3807b001e04a414e87e30b8216f427c8e631ba613744e5844b014e074a094c00d0d961f8c03d812902020dfc2248fed210e2dfa094c00d0d961f8c03d85c10b7a13e426c90870be2461c09482390891003e3f1807b001a13fc3f3800e89ff02ac61f8bab0d290a76150879c82eb1dbc391863900fb1c2c03e881c814f0a7434e407b801a01ec3688c7f014e13fc41a87e30dca00343688175007a14f473185350156005c23f82c30f26323a053c00d0da2029c27fcc991d660052053c7e30dca00343688175007a14f4053844b0cd617043c980f90d2a17c4148850709fe1f4a01ec03d007e1a6229ec5b90b7a03fc055844b007d05d637282cf0f1636e450280f917f9029e3f18e63001a1b4434c86930f26402c12380ff0fce374c1c2407b801a1c4c006807b0fc61f9c3f2853d1ff61e640ba81631aca038407f91cb259609e411e81e1031e0e041c583b1036e3c4c6bc8bd70ed63c94200857f136226cc4d589b7018a25644b88bef014e09a44bd84b90b72170c85d86390cc6009c22b84531602287c52a8ac7109a36c468485f710ed25ee5d990ba92a3161c581426984d22c823ccc00d0fc61b943b6453d8dca00343cc90870b723fb4388853d0891253e3fa842c900f12245b0479f86be076c15f821a80f70034389800d0fc61b943f2903d00f6421c3cc879f0fce413c6e9903f23951e7e73192c121f2113427c85f118aa3eb23ccc6e502263c3c00b8015089101ee03d8713891a15f203dcb990b7a1f9c3f180f901fe1c4c8e5807b07022e44965876da1f215f2389c5bd01f203fc2dc8b991fda134422490ad0de32e4496545299d022c1a280cab705aa2b32167c6e502263c3c00b8015007e0b3a252c6990d260a7c3ce447b8db2076c34c43158a7a1e5c00a42cfa1ee37a20e9c79d1ea1068e34a81e10316449c8544191998e2bc2081caf315ee18e467640ab8d32402c34940a98a5a14a434940858d2a14c434c400d801a021430080aa810b1f943f387e3001a18042be857f08f602a441b8103206a3cbc4e1904707e60212081c6011bda290c2f0912d218e315c1c083f1059d02a600686010afe068c252800d0c02068c81a857f08f6411c18a857d08fa1f943f381630fc602a47398bd112a6453c8fa89f900c2449438940a9823a18042bf847b208e) (q (ReplayFast.packedGroup 6 0x32da388c4fb09b61c42332c66513d533ce1fa838099db1e543cb80148533425414c8cd987ea0052667cccf19b210b415f820b19bb1a54042879c99b3051c20384fe999f10d4217820b1b8e1a524bdc63912f5332e3b78b408e231c443494cc58e9615443e74cb9a18e0fd42184ca583ba1b543e547938f261e4400a4ca38696161264ec831127210ba64cc01f1689324e58886b91535323e59886b915513236131809299131dac6e54c878d463caa2d7c2df05c2213426185ae98ef157482a40358e0616a2019c033006a4034509428d90360a3440f4c75906e1fea631caa306ae2b4262dcca703e22b1262bc6371f21315604184049893115c53f4c4397de23cc79f4c3d8e6a366260dc5dd0e62200260ac1c3181b31643c2851b0d0d2ffe1f8831e97fb0cec12d427f9186057c13f4be385961bb46c0482787be0c8c16a882697a3066c0e18637040220ac4584bcf8dd23a0a00ac01523612ea62a984ae974f018411d8ee697471d448404b999f52206a27ec4fd0a0618c22aacc8f0aaa43925c4c57b02a602aa5c0c4850dae2dfe2be8b7d814e02ac0a9858083770cdc158819b07be31b416a8cf9137e30f40dd895911ae232c1ce839f1d1e0bd431d8b8096c3426434c403d96a2122c0ee86cf010a16cc847803d0eca423489941718c5618cc092817096b314c425a477d89821df43854b55906e3fa25a4cc150fe52c064008b591ccd2ad664e8e868aab155403282cc94df2fbc52e4a37870e0e040a68e72945f37649134a1d9bde2b5a50ccb1116361cac58a4a1595920f7c57746f18de23232502ce45206e0e0a4f6cae715c2267c57149d78e6e3fda4e5c1dd17ad095e0cd86b90e6a32720f7cbbf0f5a402412b81ef24a117168208b1b0b8a2c9a334c6691602163c54149c391aa244424982f905b6265e422839f10cd26563238910904f0e8441349918db204024bdce7b24850a9e2088413054e35b24a9cc4316a20fe45d5494f88aa2c5a44fcb41166e227c59e490d8f8a019a474cf61221a019a059c34105b602cc17a48a58a4e14cc319487f859a0a3c149838090970e841588f350821210e1d083df1956096c4f689b6907f2ba476a8abe90770f7c5e79134901715040cf88a51261201e4cc8bef1bad0cb61968a8c8ff31d3450c87d08feb26cc4c389b112b21a7c6758aa70d9e1b6c597884716151f2653d81f115591e6643f8a968eeb1cec79b4745856206fc6fe84168e53150437ac2b3119224c2377c44f0d3e19d2372c6c90d250dde077817906ed16de3ba85b68d77062c0f3468b961a004c598467181de0dda132c265048d17de15787290f5916de0e58ffc8b67077488544a58d821b0c54c437f83ae0212039c073168212945964073945e01cc553437d86fa2d0459686bb16110df61bf837d16150f4e5858457165d0dfe35a837e84eb06b403341278db2049a091c42d0866431c7b0827502460f4a2d8c213160a1aec5944557871a212a297c89b15e514ae48089988a1318e4480423d8db608f227cc7c9051e1c62266cfc70fe512ae5248d531489129635e8aa489432cc47758aa886c30d8410d4469a48a3d4c53b40f39fda16e42de84d101e636e490e440b851e1f4a109c6a30d5e2c0a07ec0fd04250eb6508858486ff1b04581437d8d6e2cba18ecb3d165e1cac5a24269875a13741098063209508f60ed8696844f2b1c55882d50742089c40541e18d72328a0d1d059136226dc46b885f09560e8417841278f2e3ef2080c1dd06ae102c6bd40a98152112c055409595ce37dc569407b80f62ada009c6391971003e007860d002500fe03f87688027003400780130da2029c01f80799932005201fc00d00261b4400780a70156122c27f81a28027003c3068012803f342c40d401784c6091a009c0790fc6003c00680950d96265c009837f0029004e006800f007e01e43f18601012a1b2c4cb86d70d3e040441f90292066005c0098fc30ed6175c421801f0a7e3542080c7e30d96265c36c92cf0a5614cc6e4890d03ce1c7c50e8ba707e20d541be894e812b029c27f80ab09161d146ef87e5132e005203cc7e3001a01e436586d9007e003c3f380950fea1fe430591cb259634343374095801a1f9c03c86cb0ec202547fd86d70db200fc00785f30dea3c9409392c10202182c8e5892f071610044d5883b17de09a440d8ce51da239ea093c01b100e005c87c83f3101e11342db84cd063901e6006800f014e13fc8e5866b0de202ac01f87e700f2007496581e107120e043f285b30b6e431c3b08d0d06be088425084690c02155c2844079801a003c05384ff239619ac62d8994807f003c00680790da21f8c053803f003a326400a860501fe055409e925f0fce374c0e98cd8807f003400780790da2029c3f187e7024e1e2c7268529223e03e401f860512f5083e57e83df15ad00fe27f803f2151049e006800f00f2049c03f8798824f1b4405384ff024e068e01e80130cd6316a093c6d1014e006c4ca40a78a5e14cc34940798fc617dc00785f3001a1f9c03c87e5014e1a7c36c86d70ff2049c07f81551892497c3724127801a003c2fb87e700f21f9405386d70db21a7c0b185f3002a4b2c11e89971a1a0e0410785b0814f029c03f80ff02aa497c3ce81a2814f13fc00a92cb047a265c37784f880f300343f385f7001e129434f86d90d96) (ReplayFast.packedGroup 6 0x48f2056c3f11042240c1da866f085a10bc6de8c8d04c6019c6229011015a377c12381430ea60dbc106426f8fb620042b5865c824b141c217842d024a09bc03342698b8e280a100c6a7038622c44708963137a08047a58eed181a0ada124cd5f1379088e0748b8684430dd47d7420b86560b54105421f9d9e0be2108c04502c5082e0cd810283b70b540cd889306d506d616a819b1d2d063662982f082e7391c488410384b60e846df41018dae12146448c4081fb0d6c53c8aab06722b12061c6d9003b33ac620401380263e74009800d020200745b290d70c1a1e4a00ec00d00261b6400e82c101fa007402580c30422004c160800f058e0924080818c803b012c08087e7001a264400986d90442040c00e837f00f2183400782690afd040e00681730c0230ec081876c82e70c840078a2f20b21f8c72f82fb1e5a2f12080c00d00261b640eb81db01f9030e00680130db20b04061821f03ae03f600680fd18fe43e41a540c38026003436c820b21221f043fd40138186004c3f3800d0202180461d81038e26289a080c7e31ff600340078cdb1db6397c5c082fb136226cc4ac8987164612cc29f86b70f5603562c582348187004c00c87e7001a1b64007835f0202035408180c304461e7c02580150c1a2d92061c35f00321f9c00686d9214606d403080c320ba13fc0b9842a81ab0d7c36c883716aa012c4c880d50445040e305844882030afc009800d0db203f600c80fd002a437c053857c81fb183400d808101f903568518cce80270034009801d0db243e46e9847b0d3207746a04013801a1b646ef837f03ae2edc34a879d052a01fc06a84850fc6003436c837f03ae1a543ce82950ed61f9c007804b1e4a088410e810106420d7c0c790590206336c76d80131c5903560068ddf03ae1b645eb8c3b009603541ab822080271dbc6b38013108e2fd461a4dd389161a4a580c6c508ae2c02421c2d5066e210a12bc33716d20e8412b89b096031cd45804dd194f6163c56d416582ca2bf26e7c2a1002922060a3909c8e7b241c70c43a38e7a0e8c76e468b8b9a10f20d1c0f10711040e08181a316862cfc3458b268347068c6b5404395022c4c57f8ab31592010c54d435b91020d6c5574d4f83ae2f5a6a0cd4f0f3a02046a0413195fa04c45784dcb898243026e3c58f14e936866d08b049b8317ac49c4da987b234ba6d0c58f150d36662ae8b129b2f15745884d8f8aba2a6a6c6ca790b1e2b1a6c0caff0b1e2a024edc90113b535f6040807f0f4135ee57783dd15b902be0578dde978b41645628bc515851f263e48ac29adb163c5764d65853e0a443e84ceb8dae283e2428b650a660d2a0ccc6b90e4633ac4c28c311ff2441c55f8aad0332003c5594199a20e2f4c1f083e3141e292435c872319d6260c4b68bb91f7e13045ae88bb1aca06640c9822e9253145c11788c1125201dc2fe83329acb18e439190f09abf304448788050b560e2c0708384884b1f4c21287ce95232a8c3958a9e872b0e545484d51808a2a526a6c2c32229265e7d18f95132e0be25b0cb610d251e3e1bc878f0b590f161e28d3d9062205a478c26b0599127624e9122812710bc21a829301251e3e46788f08f1b1e343c7801493873e5417a8fa305f20b6c1cf8ebc89e30cdc0cd86a70c6e255c46a8c6f0cc23e5417a84f108a61f7c4e14d33828e051418f49cd9c7220023b9c6a10ee627343d54c558102315246fc32511bd0d86376836091bf0b5463788df172534be16e8e611bed347638c852d0e3934463ca8dce8e9f1d3c6364d0b87423e2267cc35318892e261fd8f5696ff0ac435c820085db0204041840284f718dc2298459004e33c42ae8c470ee2267c4658037103605fc4de89c1121e25b44c384bd0b523a140518515109a22f449384c70e46366c5dc8c9f04f50bae0bf86a10c6e172c2e781ef10d63af4455866124a20bb417541ef8d423db439c81ee85d705fc92882d505d637040e64a3b96122c345818455160928164ac893711962f04177c2ef0af110162c38b08829b0e1c1c0814d0809280e2fa8d0890430ed41c0480f85aa280a060c0c11409201e12183868feb1e1c1f3881c849f20e412747618c8238ca20ec41d21b91b7636e8b448b93122c1ddc57d0c0e0d2e2c08b890af90b3e0a2862c846b1dbc54440ab9d6e32dc67c85810afa17cc0a985250c02181c11a801501aa02ac40789cb1e1a1a7c369876b0f2e0a7467b8321069a34d45a08b2f16322a9c57d8b3d0e4620843fa8ae91fb60eec5a24235996e1d8436d8cf90afa16040a985c90696034429285f3018a08d45978a8d16322b54553858b06622c9430380150fd62d045a287350b9a3f6c68489b10ede238c59e8d451e1e2ba211accb70ec21b6c67c858101a237c434f857d02a617241a580ad003217cc3f9899b133230445f78235059e203c497880721ce1c62167c01503ce4b3a11ac57d0b02054c292838b02a61fac11a83af1c4e28ec8d282ce9477439c38b8f0f0996005211ac1530be6375c8738de10e321a7411a80148ec333e45bf45c98da602aa292c6cd01550d2e67c85810afa054c65b834b009202ac36685250a0a3632292c01b02a611ac3f584af0ec2149487385c88157029c055434b80321fac1a587ed0ec10d2e67c85810afa054c87386930d3a1b6c0ed834b147533e62428cb7916a))) (q (ReplayFast.packedGroup 6 0x5243f3868e9603119436586d91946325c59f8b1516762cac5518b070fce2aec2e68b00992f4afc23286cb1ff61b6434f8e7b0ede2a9458b8c9712b626cc7ed4c979e62325a651c6d708c931f61cb81f081e71b64093878b18fe44f4079801498a71e2c38c4c3b8ede3efa0e8ca0310e63d340e84bf58eee17ec69a4bd78cd641b43e94b7d890a2d943668b7c978b115412b8aa08d1f01143474bb78ba621aa440c08111012dc61c5839707020522515c2a123dd28760b6801492f3173461147c39dae29dc1988aaa8d1f058c3f745b78b6e345203ccb710ffa1f0c50e8979229a1a3c18e80791ac2451c0b147c38f862f5c51587fd0d1e0c7437480790e42162c5fa88330aa6320c3fd87cf21a61e842988bce96b32d643d04b87854a1f52548c6091fa104ae1f1812a93fb3f64402406380c615442818c2e92f325e45fa858b16e125e63fe868f063a28ac7ce87fd0d1e0c7403c8a2b106a1c845b880490b1e2f5c374855319063cbc3e78df30f41203641c82cb0b2b154c70845558ba636d2280c2d5183a07c203ccb710ffa01e450e868f063a20348a687e7176e0b542ca89bf11ae15540098b87152234dc280480d8b2a1ff4347831d0aaa004c5488079143a20344fe8bb68b2b15543fe8079143a16543b5868f063a2dac00781488aab1ff403c8a1d145616543c9812d0ed61a3c18e8555143225e48a687e7176e2dc45e289b1137e206c40e85fb07d629cc61d4bc591ae24dc3fe868f063a1f9c5db8079143a0c9c16a8501017617342ae8cfd14df196c2bc49798ffa01e450e85950ed60f7c40e89bd182220344c78bb6901b1ff43478bc48b2b1ff4347831d145616544198bf5106a453403c8a1d0fce32244bc8a190fff29bc4d545958ffe2dc45fa880d0b2a2f5a406c7fd0d1e2e0418e47ff8ffa1a3c18e8a2b0da21c843e7855317ae1f0e2c78b708d1f16445b8459982da20e43e185511971155639f8731165501e665187ff00f2034c18f81dd0d1e0c6403f848d18fa314c2488a2b0aaa1ff42cc40798ffe328c6298a2b0ffa397418f80790da216622aac355181e1fdc2aa47ff994612343ff801502aa3f423ffcca321d20f5c63e827903ca0fec34a8a2b0ffa1b543ff86d106391ffe3fe8b871522453463e8c531c5e266c4cc89a51b8630445f7885f101a30b43ff84f3025630ea66dc6070c120052651ca2b18fa314c3fe90030b33166418e469799c2374c06886968b3316645b84c7d94561e4c0698b71181e162c5fa46978d2e07946514c5397ae28ac369848519be31f40698c5298b31f446e687a08a0314045fa8b810b0e2f5a280ca2b0a021b4462c450194561ff46b08b71001a28646cb85cd0fce2edc05d8cdb0a02224c49985790f7a113c7ce855300923a5266dca2b06aa3b043de4ccf874242c2644c7e7001e004c63cc0cd0291310641c87931efe310262ccc59090a1ef262cc7211456313c2be4c538f26374c0684c4f9072181c3048c418f26005416187d080f3122c24680d300f203424cac2df13292fd65fa8b1c987730d4595874106a130d6399872b04612fd63958b2097af2c1c3958b02978b1f9c18e4b9987ee0fe400a4b8797322dc45c38a90976f44dc55b4b9995522a3c5c3c33d0692058c18e4b7195121cac5424b2390723d84217842d02de0b2403345498da615243e74adf95be052c00c4adfa4ea052c00d480d9ad642244064add858e384255fcc590f0a3cf2513c32905aa3d2a510c78b142f1f2c3fc8e98941f0f7c5fe4a038bfa3ffa3abc8130ead263e1d08f5e92a705244158ae8927f283c62043bb890a0eea3e4c55310721bc43c98c848f3b0d5463a4149829229ec2c78b8115b51d9e0c381ae857f121491841498fca1f245618a7b15c6163c56d82bf0fce052215fc3550fc63b043b3414994f62ab405d858b15be163c56d87c9158600345718add15c227645288a1715b21e7454a91b50d4e13c44b18983137a3bb4322814915ce0afc3b882b11aee17f43d9873716e105265568ad906721f8c0a48aeb1a16313c947479d9aae20cc3ce47c994f600345718add0aba2b8431b82ff127e163c56d87e7155a416444988d3101e1f248da8b5524a63ee249fc58b15bd1d160ca8745092523763b88c789097147c14088728ecf367c57547578596154c3768be30fb21d243ab875f18721d9c127816f0a66263c6e784309057164453d47c19d1623745c3439d8e720e740ce89b916e51e7e3bc877d87c220720a4cac30fc62bac2e68add001a26442e1877d0da220cc0248dd1179e154c73584830c561bc40a4893e8f3b1f8c57587e515c2058c5738d9f04ae2b8c4c88a948efb3da456f457b8be615ec5cc477381a216123b6c6cf12a635e23a9c2db016a0bd23a2c7db0fbe20aa35bc13b0282470a2dbce431a4915ae46b8ca68a7f25142cf880086570cac3a242a786860a9a0f7c05903dd0886191822089ff18dc3b944f9866e212a259c7f1040911ee19c8d0a889318fc3be4295852a13e201fc0fb007d10ae3508f6c820b1a842db40f581ea377a07dc0fb1bbd03460688dde812f025c6ef401b8036041200cc01902090dfe5408f5f151d0dd60ac862c86df3aac95c436b8a8e1204256435b867210f217dcab3008a2b7215fc81b2512472215bc55d15dd08360b18abe834f28848088dde81ef03dc6ef4143834e) (q (ReplayFast.packedGroup 6 0x13cc12a825f004a342c47682d710a610044478911021a0fa41ee8a1b056e02940028376821b30441cb880504aa23b4692916b02f2168c05240ef982204c40039019072e2014279825504be00940018d0b11da0b5c51c8afb07ba34948b58179021a21bc433897502e6097c32987050e85029612a8c112032097c1cb880509e6342c012886f118221ac4508853111e23b416b81a11982495405280ef00e204e45af4007800604c477a812318220e5c00388050bae3ad2091cc110262001c7918b24800f04c41f38a8d044604c41f38a8d027a001c3fe82e906ce2a9c0918ad5064e1102091c83906a6048a220c3e702622a3446a839719510f9e09e800711aa30441cb87fd06ce20140c283e7040b36b410243e790720ba4190924502460e52102c2d71a1609540128c11072e201480c84f30802244446a8fc4830b0954608901904be0e5c40284f3004a000c68588d505ae110419f82f31b5a25dc2b68204827b095401280031a162354608839705ae1a7c09e9019100a13cc12f83e7088212cc19f8dad0fe625dc618818487cf04c42c88a0714ea0adc64b8a80856f0954608901904be0e5c40284f3004a342c3e18bb6827b1a7c12a80250262342c4768c1112ae0e5c16b8a39151a04f458c8223154e1b8437686d5165e2c2c59b819d032a1d8431b8911199a158c70788bd10d649542e98cc8844723546a1413d827a325c6808b2e800f20e42a583e7056e04c451c850b0102095401280031a1630441cb9019100a1c84279825f000e2c642e98e1304462cf44bb878d03361f541658aa6856f04c46089019056e001e390813d000e372403c43e78a9620e460883972032201439085c30f9e0dfe299862a856f30441cb87fd0b220dfa091c2cb173210cc091816d101a005402581de840b304480c813111da0b5c48882050e0a349212ac8d505ae0e5c17b8c110ae62012001cef718221e8c80c873513a60e5c6d5880511da095400182b7021a3a4459081791eaa22f215bc0251822406439a8397100a13cc4e98dab1a1623b416b885310de100444788a3118224440d08b21014a05e492c425598220e5c402901909e6274c68588ed11aa0b5c17b8023022a214c437888f118215b405a8911056e0f9c1f482550ce10ade692916b056e09523e1cc11072e20142e9901909e6342c47682d70f86285a5afc1f91a492c861cb82d706e63a4414281f8942f10044884123885a446409149e3947227ec5af49798dc23f22111c13113f628e468588ed1a4a45ac11580e704451f0e2d1856302f23a42200c25f21c600c21afc2e90f862a4c1938a74856f01c4077413198220d7c0988f231d8504c61af8131182248cc200883518220d7c91982b708031ff494b8d14856f0b5c1cb88d5056e0034608923312f2192c1af83970ffa0d9c80c84010e4220263c58a170e310d7e0988837056e003446a8c11072e0b5c1af880924661fec4bcc6d10db22a2c0fd8aa4901304c415b800d11aa0d7c3f282e918ea1b4436c92a086bf0e5c16b832106be0bcc4048eba82630adc006897911aa30441cb87fd05ae0ba41b381311d7248cc57c86d110661fec19082f3017629f2404c39705ae0bcc4f18e40856f0adc77b88d5072e0b5c5408c7d03f62b244c88a9a856f0adc77b8ef0856f30441cb87fd056e27bc5168b1322363664404872b0e7e1d0468588ed11aa0e5c16b8e0d092618ec3298e0f24aa3b1c7a242b792f20e5c16b84550c6e244415b855d162e2c847ce8d8e964323544ab819b0d4e395417b497991da30445b383dd0e42349411289791642192c03c88d5072e0b5c6538b6918a600325b4cc11072e1ff41bf4b21881223541cb82d70fca3f2a4bccc11195623b41ee916b021a2d9c2798d2505ae3be468588d5072e2c84011809b10de219c460888b12f215b4077807104aa2442590c2f305ee0cdc19c802502f22a2c4378b69164134de2d189109a17304468a88d50b9a29646758a6d1a1602ec5204d0b872e0b5c1798a41001a0cf463e8a4513222932675c591148100c6329803099c3174c5a44ca39d3e15e2650c391169113867878014827b1b2400341139b76138400a83f5027a044a64bc6d5000d31ce28a851b0b51318e31e8bcf85c6224a590c8a303412c06548801492cb3bb43c383e112c915c639f8ca10ae1299e0af83a513f907862d58735100226ac5f789b1126e206c40f828d0eee04e45ae892503c2138c22984c683c307842bc809b1d4928c66398fda861b0c3406b8578896f153423184b6843f066c19b83a11956404c0c689b10e820b6c16c88d7043e3f024f9c1490f930e5c7fa468f82da32e2235c6d700c6154c3f2853500921f2423f84b70ab2488a18ac38107fa0fec00a4235896e12d4223823480c7154c41986e900922f3c25b844700c608d63f2846a81ab035454584651702163c18a40d58fce1dbc11a87e3167e3abc05d80d50b9a2c5400781490fca3fec0098ed5067a2a8a06aceaf0ede1f8c59f89f301aa39e412b87e51cf5035675789f30ede035459082350fc62cfc34788370ff61f941aa8ffb1cf62b44400819b1362235c40749f3846a02ec3b780d516421f8c59f84650d1e2a8c58089f318ea39e24f9c0bb14ce27cc518882713222b42580c76f15461f8c59f8a6713e628c41af8c63104e39e2347c7e308ca1b2c58086d9001e) (ReplayFast.packedGroup 6 0x28b45c08a1f0b1e281a019c087010a19dc01b800d14461574045808914521a943538a1f1416355c7f48d8706ba058c50980fd00da00ca045c08b010d00de0438037011718dc7794037806e25a445b8089011602bc5058ec9067a281a057c08b006e0224514896911ce258c4ab8087010a02bc6c38a1f0fc628f43fd8d3f0dd628d2057c32106ae00ca045c163010d02263f28086810b0214043ca390b22281a042c7e51452021c0428a34810f20cc512858b140d021622a87e3147901b616a8e6080d70b7c87f40698ef6448421f807c80a3090c11d80fb01e2133c033404f80fe020418a814c803b013c36c801d1f3a01442468127002a19a40b68609106e4272028c6d900a1013e36c804f00a31a4c3ca834a809f049c36c848b091a007400a804b009e01443048c0f019e05140eb909d0fee0b42028c6d9003a19a2027c127002a26443f186d90f161f2c0eb80cf181e013c007860d01e648d41ff85e9023617c2027c7e3019e303c3c587e701fa1714230857f0fce058c3f19073029e02bc05880c11ac627ca010c04d00422454023404d99d629b40438085148a33ac536804d06ba29241ab8a4d05aa2904190820314a60e84045856b121101366758a6d025e003452c804d14b6080c52987e302c629c41d08088809b08146758a6d00d201ac027806d009a01440978e37105220cc5388a690fca1154118420599d629b4034806b009e01b40268051025e38dc0428a450fca08c43fd86eb0fc629a422a8a708407080c5388085148a33ac53682051f3a29a2102cceb14da01a4035804f00da0134028812f1c6e11543d2412f99d629b40428a450db2081452d83bb025d08166758a6d010a291436c893f0b0e2952101cceb056d07fe0628c32836f182431941b38eae203207ac0f500cd02360cf86608113022404685f50b8e253440241af8dc23142042ca41010a16445364085810e02140b1408b87423752042c1af14d21e94034806b009e01b40268051010a38dc356808b011a066c39a8c2b1a961ed20d7c06900d6013c036804d00a2021471b81ed035e294c3f281630fce08c40cd86a703662954520833d095622c446a8ec1101e0d5452641b38b1e29020d7c16300d201ac027806d009a01440428e3703da0ba419b83a11baa242445987e504621a9c2554187995e06ba042c08519d629b20c2c5f316c9021604280878fc629c2042c08714920214089cb810cd10216027806d00a201ac0268069010a0d4408981ed011602340c28a6901aa1ec44c2895911361e920c2c46b025f29042c78a54822701b4035806900a201343f28c34810b0214043c1850fce29b44fa858d07762952042c20714e2022c036806b00d20144026808d009e044c534812f04621cd435c87b5040e29c4524811314d2013c028806900d601b4026812f0462066c35c8735030a022c0438985116638246a9820314a60c8419281b9149a02145cc8316825f044c5348a49030a1f94536833f0d8627c409789a10372261c1028694825f022c043833f025d044e0c38207030a07b43c581b304aa06dc52f87470cea4224726866b0e2e2d5c0c584f7093a136c3e98bd702260b2412241b784aa06cc524820714e206140f687cb0cd606e40c581e7036e07fc52983a104cd07fe1038a71030a1f2c0dc81b71162342c5288c1f13420fc487a81ff14da003c1aa8835188a09ce6de8ade84cf307c48583371ba909560d98187149206140f6806d00d601a4028804d009e099c12a823084cf1e2c3a386751c9a2d5c24e842517ad095613381850f963a640c2820714e20e2c3e581b9036e307c4d088b1182207fc536800f1ebe29620ffc33f10d106ce3c58a49040e29c40c2806d00d601a4028804d009e110411881b303fe09540db41ff8716022c04488b1183e342c4858a510eb62e2c1eb83b314a60cdc20741b3809e0144034806b00da01340c2844104621e2c524820714e206cc0dc81b71162342c5288387176a1c646dc80f90e2106de0cd808b010e07fc19e8a40836706143e54187949207b4036806b00d20144026804f031e26bc1f38231036606dc686818704e60ddc6298a6886ef081c53881850116023439a86b906ee29b434a80850ed61e5c3d78015130a260c704813114a633cc52843e783da26bc1f38a6908831d1c62943e79492063c1bb87e514d90dde19f86c306ee27c2103c2071d110dde5f38e8c840f081c15bc7e314d9081e103833f0fd62922103c20714d21ae432581ed0fe6268460f87eb0955081e0c281ed0fc629b435e8223105e294c1a281850116021c3f989a1183e081c12ac1b90f95088e3c587490e321c5c3e887cf0ff20a3c29084f5059a005449c8067102e04845cb8a20830b013c028806900d601b402681850462088c12a80ab14910956027805100d201ac036804d030a08c41118a6d0d3e0cfc42d8d5284471a7c0458087011a058c36886d70fc6066c5348a5514e21cd422b8e6712ba257c4ab8921116e260c24d82030f5e11bc63d42058ed63a120dec0d321cd06163668a550d96163453641739c020aca09ecea3037a312c28e8476824705b4314878d2305043611d838681df03bc2e985d110dd03be4028801074a1cfc43740a5858a019a003cc11000e07b453980a4800f03bc6088397000e201446a82e91bf6061410240a59822001c80c8397100a)))) (q (q (ReplayFast.packedGroup 6 0x216458d87e71566030410580fb10e62c3c41982a9010a36e40b784a910da3c0421882a50f8e1a3c3e58b12810b216458d87e71566030410582a910ee021436b487790b22c6c3f38ab30182082c4398b0f01f620cc154878d0f160fd40b68b1308620a9434746d78fce03ec42c8b1b156603041058873161e20cc33582a50d1e21dc589468f8fce2acc4368a9b01822b2419282d510e62c3c07d83690fca2f44588466ba306152c2a8868f002903064398b0f01f60da4419886d15361f9458887e715660aa442c8b1b04e62bbc80987210cd60ff41fd878d002a152c29480c08cd720cc6c88381070608ec120887f08fe07a418f814b0f1a309c00a447f8da21e2c3e840fb8fce2acc42c8b1b10e62c3c4368a9b0fca2c4458b825715de20dc07d827386aa31141f8827321e903ee4368a9b10b22c6c3f28b110fce2acc58b82a908aa2c4c39a8c9303362b241928ab5116e0f5c6c88d810dae2d845b88383090611fc33580fb002922de42c8b1b0fce2acc4368a9b0fca2c440cd8b170e6a324c564832505aa1154589810115fe30244ab8e808553058c42c87e514322c5458d8873161e21b454d8b1105522c5c1b48f3112b626cc45b8b6715dd22de3f28b1110b22c6c4368a9b10e62c3c1548b1706d23cc44aa8bc309ca2c4c6a48cb5159206e41aa90be89cb21b4235c46b1b010da64368a9b0fca2c4435f86a715fe11ac58942a98fca2c4442c8b1b06ce21b454d89e519261dbc44d836912aa256c4ab8bad1366260c5dc8c3b1a3e36ac93d8f0509ca0ea4154850d025e22e4491822f00121312105caef0fca2c444368a9b13ca2b2450a820a91671ddc122487797023602439c58b150121b6540886d02c521be84b881c90db1f9458889e50176163c2c58aff161e2d543f18aef163619c45648d57132220cc4a78b1290b31fc4727484b848622ac0e647c386622e4a394c7c3025d1ae649c8d3c8c2f1d7440b4515845608a43fb449581a23dc2206c3fb1e150c063918af285670f5c890423f847e1ae44ef423f954a1a9c59a41f58462268a034cc7f0f26420c00a40018d5201f431f877100d207d4672800112de25b467889831e5107d635489bf138233c44c38f2880fb18fc3b8823f103626fc4de8cf112da1a0428a894480d31aa43b8806905663394000897112da26cc4c1880114961eaa000c6a9109601f40a082431156081c49582450ee225144a08001136226cc6788c31130e32d43f987ad060205f40fa81cc8003200c400811704a613942cf81b100021312159c6a9137a2704608896d130e20044a287ab09ca185c2a0406980fa1aa44258771125a24c403482311192206c69a88591b360f8c4de81f5182225b4159880304a6250203ec6a9109618fc3b8881d0576448461b807d137e26f44e084e50a2a33c4608896d130e32d440189410f5a1eac30b8253081a07d424a872880d318fc48c8231028244840348476909718fc3b8886d138238d47008285109649ea436c771130e259c3d6827d196921ae3b889a11332261c5f78e010f59214e06a885290d3389c49748679a0e215242dcfc71339215603c880090a7332c59e4851815e224a426c7330e6204ba425d2b3130521266fc8aa7192a2b522e3c32304b6238c2e3484584aa04ba421c96312ce30444e08ba1140603be118812e80d72a8422a8a9e806700cc035404d809a03ba414c04d13c510060268400904f01344bb47f98066013450740298066013401441d1806601340e8421f809a00cc10f47f7809a00cc6e547c3809a00cc4254201806608023e0c033009a23fa3d8c04d00661f02105c04d0066082a110c033009a0882081c04d0066040a3d7c033009a210a3d2c033009a24a20f7c04d03dd16be02680330b5d0bae019804d05d51d5e02689d68e8701340198996832f0134019819689e300cc02684f08e23013401989c28db301340198bfc8d9700cc0268ebc8ce300cc0268826854f00cc02682a68377013401981ba86570134019832a8ca700cc0268f7a8be301346d245e9809a00cc5d845c78066013478345c5806601345324589806601345314573806626a22b1c04d11ed1486026803312950576019804d02b9147e026803312f91476019804d1c1d096e026803304b513de0198efa89b700cc0268f4c899f00cc0268a468967013485744ab8066013482f449b8066158a220c04d1f751096019804d16f50ffe01989ce87cf01344b043778066391a1aec0331d490d4602680331c790d2e02680331c250b9e019804d1c150b460198850801700cc00542b780662122133c033109909560198844848b00cc0268b5c848700cc0268876846301340198872840f00cc0268854840b00cc026886c80ef00cc02680768407013442941e1809a21ba02dc04d00b5075e026886a836301345c2412f809a219a093c04d1c61046e019804d193d03ce0268b9a81cb2a8454f84551549033e01982e6816302c459740c18faa43cc16640b1966e18dc59b8ae915f62a9c0728ad4815f493457440a18dda12b204fc5f30c12181c969881f002a0904656408ba01e06c2044c04d006623b416e8b6b147e0f946a28f111e96147c70580770142027c46089111aea0de41298ecc810f0a3c646408587e6368a036c589159500de02680330b9a157439a89cd100226ac5f788f319ca0782019c0870066) (q (ReplayFast.packedGroup 6 0x2fbc479881f051a280c2d485ab1e7e0f5c28c80e103a608c41228e45122622344928067011e041c2bc80ed0b0e10ec27182db08b6218c26341098292003c021855d05fe102441a827307163d7c00f89ab17de23cc40f828d0b5216ac09c85190f8103360b180c30f4600dc08985d702623c8c4de89ab021223cc0b182d70fca1f9c0668daf112626441b48d6100861bec2fa85a90b5612ac146844301d6406c31b8643048627ac13341098fce1574066836910e5030e08980370b16030c0a487e70fca03344c881ea8187044c01b8109135623cc3fe87e70fca058c06182ff0bae0d9c007804319ae15742fa85a90b5612e40f38311103e206c14681390ed61ddc4fc87c10812074a0f3c00f1e7e010a084ccd702c63c8c0a4800f00861f9461e91408187175c4de8c11121e04c440281490716003c0218cd70aba17d42d587d701c243d204dcab1017629fa01bc7e5006d023e04d810901d900de061811304020aa402180371bc6044c2fa855d0812175c04789bf137a30444878801100a16a42d584e7021609844a8858713c22c140f0863711f2232c70382d50755023e08985f510361dac2ae85d703ce09a44a189b1011d09a608989510aba161c582863711960b540b141e78b0e262201bc1130552010c2fa855d0402030c2eb86770fce00dc3d18405136226ac5f788f30b5212e40f380791bc636c451f8269103e0a3425585190e0e090c4658c610b5d079e41a86d1003a1e2c72687cb0e2e1d2c70b86f103ce2eec63c4405906a1b4440088550e4200743c587cb0f9e359472481e703161c6a01bc5f50bae0c44202858713c22c0c01b801d15310c4606a88668403044c061820110e60aa60078149001a1f9c1548c88840308042c38ac714ba2bb2100c5d7137a3044402858715da0e840b140c38fca044c8a081131702410c3f3811301862e0429f87a3001a010c2ae831108123b040b18321171a18dc2eb82d5122241542c5874114ea066c10043118622225229fc7e50ffa162c4a440c3822614fc00780430aba058c3f285d7018615dc4df89bd1822162c65581eb1f3a2bd45628af30c6e42aa2bbc0c3022614fc00780430bea058c40d857722a61dc482245779f3a0c461888cc68a7f058c0898149026226f429f85f510e62e04006453f8a7e3e74626453f970249a2188c5d719561ffc5b641138fca14fc3fe8113062114fe33486e90fca058c49f8b1d001a2c7c31b80430aba2a0c29f8acb05aa140444983a111a62bc440788351fd22e5229fc7e70cd21ba449f800d008615745cf8a8320821f9458e81630f46279c29f883515e20e8419c8cab1fea26c44db82d905b624dc46b885f0af211ec7ca84530336109413fc25504fd14fe33486e9127e00348208b1f0fca2c740b189e71aae1fec54e83550d4e087c57845358ae624b2080c7e30201143e16b8bf91a4d13966e38a9886db0b941b682b7104a17f41224487898612fc114884488d7099c45e436f975a224c2d28c3a8203121c2ea81010dd21f945988b390c6e11842a98a8f0fce058c05d836f1f3a1e7429a8aa922fa2b5c237857686df118408085d51066058c37487fb151e154c00680430aba1f945988b390c6e2bf4031835715ae083c16a850112220e344708aeb19760314640857f181e17cc00a850f20f641348d6410188c217545a187e516620afc021855d08d607b45aa87e715fa2b0408082ff13222ce45488a8f01760ce419182d715d641bc1bd43238d4218dc488889312c626f44698abf188e1e7c5018fa3109504062ea846b0fce2b045aa8afd057e010c2ae87e516622b5c10782d506460dbc0808b3886df18dc702836e88d7175415f80430aba2d0c3f28b3115521f9c6478ac108d62b5c16a848716723994250c63710ad121e5c085d488d717545c082ff0baa1f9c56087e5166245f45a18c8f15520afc021855d0c2212444ff8b391cca011431b847f12ae124c250842b1d1e114c07d84f115fa20dc677846a88ff18dc4b18983137a2afc776881b103a17f43e082311aee0ac4496902c88d7010c2ae88d51c1a0be4575838b04e50da64c8800c85f70bec0b343378ed62f320dfc779037e32fa009c01d00250bee102889880b7150402d8930857f0afc00642f1852e1aea154c01d0199095e45d824484171c944b789b10a7d03ee05a80bd108903062438d82810b07844634043808605244368a9b0fca2c443f889e51c9e2c6c0428aef1af61f9c559819b05ae0cdc081408582c6021458b8873161e03042728b128183010c0a487f1010a393c58d839705ae21b454d87e51622102458b820b15920d547608aff01823b12042c7a30fce010c43682fa8087216458d804315de21b454d87e5162221cc58787e71566095c58b80631b01010e042838b10da2a6c3f28b110fce2acc0cd88591636010c58b8c930e6a2ad4060c33d1501010e04283b3218e21cc587883708120e2c3f38ab30552216458d886d15361f9458887a30182010c20f80fb198a37943688b1304160b0c0f490bf1591082e0cd82d5064a0bc44d388d50e82080207dc8370f7e1fea021c74b0aa20da441b886d15361f945888ab30336460c23f87d90f1a1ba40b68d1700850306863874b07ea0fcc20d878d0cd502163f38ab310e62c3c4368a9b0fca2c4407d80c115920214390820b07ae237c2358b128417) (ReplayFast.packedGroup 6 0x26f2087c909137e043c20b8c2d14060bea0c4c18904c9095e12b822e87471edc344437b952e14bc57b436f85061fda1b4c2d701d2232c60b42f98046009417c414982922ba21afc4c3097e211204ed1310e3a1c640a6852d0629007604e801c800b30b416e8089000a0b9a1abc0c519a50d5616d826686a31a0c343864108ed0c9614487c080bf0fac02f431189b62daa001c0031a310c2e2a9817083ff07fc65d42f79ece212a167c7d10c421f4a110c3a104420b548e842bf96a6266c4ab842b1342259c4c3896d0d52226c3918cbd0e161eb427f805d06161a6a154c73b1fdd0a663dc87bb10721d7461c89390bda05bc2188631054205542998014835f0b2c0d740f39a8a3d0406380f2852f0b54788428d8aa61b7c3e7427f8d621dfc31f8abf1a923e0c6c981410f810146028871681eb20e41878817049e30e2028c2410476014400a84cb1c9603d2052c83112723274216816f014909ce7a58db3005109a641888170c6205bc5b7423f87e6336211accdb0afd089e16583590859087e39f81b08423362412542018c6e2afc3d841e79db2090a0cbc7b30f5a097c27681b08323190c133404380862c642c88a8081531b3424280d301a2117c054844c831b054c167416584820052080c637189628cc425400d801a04020b1c45908a6255c278842b01f504e62ae898c82671d8c3cc4131882204cc20c41298a96154441c85751ec2300c0a3816f187e2432084c3450d62070c3f98b7714d5035624286d319be17240688580819f0b2465c409b897e172c2d44099869a15442a58b991645023e2a9830f1f6501ee0478ff505b603b2035c15b07c6179a031c3df044100de5018645046100363f3800c80430abc1d1401d81320c22009c71920da1f52007c6070e2500363f280210f7a1f940068013008617340b180210ffa003c031806b1fb626ac2c78037161228ec00e899101aa2c1c5638d090c720b541b740378fca004c02180370b1e17340b1802110663e743758aed0ff60ce41ab822680d71f9400980430b9a15740b180210e6a01ac4d8893711ae163c2bc8b090cb63e7423d8aec80d71f9439a80130086058c010898f0a7a3e746b64063801e1f940068013008617342ae8163004231242bc89371362263c7ed8a7d0e6a3e74545400f8fca003400980430aba058c010809b0176115c0078fdb136204a431c863715120074543400f8042026c22b8163016a02ec05e80230fca003400980430b9a157403c87350e821cfc00e8a8b025e2a1c7ce84f70d4a29f4502806a801b058c3f28021006e033c00680430aba17340078943136229cc4c08d151fb6215439087350e7e164c419807b06be363416a8109139229d4097819b1116044c05a8e9f09ee12e47cc80628227044c17a41098176044c67e819b0211044e46988db112621743288578801f256449b88d7019a13940cd800f01760cf42bc8fa305f21d4c7c383a70d95003e0cd80cd14fe312435f8e670af22f042288130801b033c0b18021001e052416b8397001a26c44ac88d70226272453f8a7518921afc0cd8e671782114417b81318e821cfc31e80fa8227033c00689b111ae058c0078149072e0b5c01081fb0213163c54c400d801e052400681630fca00dc919901924f21c8403c88330da22022067c7e500421ef203dc0430b9a008468a8cab1ebe05241c582731d5901ae4d8898e80c729cc3de8d8d05aa232c44988910fc226fc4aa896711ce3d2c27286851b422fa41a88cfa80431f94010401380260032010c03700d6018c15f80210085018e374855316aa3cbc024860700c501ae0358149006e01ec5aa821080f701ac0a48163008a01ac0a4816305ae00dc15f80430ffa1f9c9298f5f13562fbc4d888d700f6059465381ea80f7052416b8b65132217cc62d8ddc80d7003c021803700d6154c41986e920de00847f48f2f0092018e3048e95046a00542828c82804300dc4198b81019e1ba43fd832102c61e8c3f385cd0aba1244308806303da01ec57a8ac513ba2bcc53e82d50c6e02ec280889312220e9c1d4893311a6221c4708579178e3d0422c842503620084063889702d2037a03dc5cd0aba32ac1d089b1136e304449b88d710be027c066807b14f22e0c05d847b127615e47ca842508a609fa067c6e910661fec6ab835500c501ae3fe80370fce003c02185cd00d62d545c08c6902ca32ac608906f013e0474548837a813f0b541ef842680d72e040b1800f0086173424887fd006e18440358165021227dc5968aa5047e087a035c03720de058c00780430b9a15743fe8837022604c408e82d5019e01ac1928139013e28444038383070e08ec14c409f801e010c2e6855d006e15fc60785f3013e00544de83f30482357a09cc38b218e20147fa818d09be26c401180bd016a066c0cb88cb0c822ca2098c35507e209cc18c831707662b7c92f8b8903d1044e01b883702c6003c02185cd0aba044c1aa83f104e60c6418b83b107662b7c1c482971a25044e6b080790ffa416c08e4109995626ac5f789b3130e01ac1588bc509f22ca474d83e307c21ab4420864504621ecc39d89a2819f0b5459a8a8b165a2a940cd8637183a203a066c027004615e2061c51d019d00de06180370226175c3f38163019a052400780430bea04240c885f50aba175c3fe8cab074226c44d5801f126e))) (q (ReplayFast.packedGroup 6 0x1b24620816d006a033c033403586be1edc2df80790d921c84620816d107204dc2e684f90e56157427b85510fda42c437982d5075202f417988d30c6623cc44985f30069153e2df87b7107201e427c85150e421dac00686c918821f443e7812d0592154426d8067020e21321afc1370a5e173427c872b09ee145428287af216109d61af8e9e826f16fc03c855d021613dc3db84f90a2a1b8409b800d0dfa1fb45008c7f041a00542f4822d0a0904de2df80790dc2173408587b7026e1fb45008c7f002a08b43348217200908b63708839059605b46288cb8826f16fc03c86e10b9a157408583670f6e13e439084bf026e20e4165880d18a2316486384a90ed205bc13a41378e6613dc28a85050cd2401440e83a5137a213444582e0821713e408584e30e621ccc057814909ee14541f281370b9a08b44df81cf07362dac51f8c2d109a1e0c2fe82308a3b26f400390b0826f1edc1ec81370bca14742e085bd0b8e112a28ec5e51072153c0b785e30c5d11d63de852e864f0c9c265444b8afa0f262258f18862317942de811f0a9d042e09b87b707b220e4057814909ee13e4390851d09621ba408585e1102e0f242f2854f0b79042e1f2855d119626fc3f088d10e5e1cb428a847506f20dc408580e9062204ba28ec7fd216511d646589bf0e022daa1ecc5ef0b7e42ca116c55d1cee232c32387050e0614743c741cf91de26fc3fb41378ff603f410684f7029214141ec84f9026e0c74271864b000e241c4de84e30a0a13dc28a825b1f06235c1104137829214143fd820d071a03f427b83d9015e1edc27c87fd039e17843f490b50dd21cb4397825f026e06541168be11a05097e10682f311a623ac31085e50fe104de0a4820d071a0f6428a80bd01f604bc73b855f111623bc20281370c41073e3fe81490a0a1fec106838d01fa13dc1ec80af09f214542ae81cf097e18fc09c86f106d20ae44658d2f12c6234c05e88ef03960724681837104be1c0485a872d0cb203ec097868108ea08c20e7c80903da15740a485050ff608341c680fd09ee0f6405784f90a2a19dc40f8e0d1202232c69789bd11a623bc681837104be073c39687f6903f1fa437448098ff608343f487ff8a5e15740a48505071a13dc25886e903b51fee3f687eb06391fde1b9837101d2039c380822b025e20942fd82308fe303842de47ef87ae0d8c216476990721b8416589790096316414f821c8917077466e414f807e1da4245814b029e16123f3cccf0a091f963708c590fa20a846e247e3840e1bac4958b8e84af0a1412b47d782ba3e0a388c71102911ef634f86c90f791f2e38787c7897216e200bc3f1070242fc337842d1b3a005a3decd49097d1eee07f83828f7320bc42744d98c0a136400a47b78a32162c265479d83e2132a392c33d09951c4616b86c78fd60832350c0af20f9196e106865b0a7e3e5c297460d921e183426185a88c1b243c48884bd05c61472180caf906022bda252c4a5154a1b1c58445ef89f2139c39184b08b7f13e439284e6856f11dc48d891f056e071c10342e1921e26544c682e106be1142276c55d1d423d7a15cc2d7181505ce3d684ed0f65058e8378014804f009c0b1405582e60ae2029c05500a504f6353813c88a31f7c2284051a02a0142000c7250001123e030848e8b3b16742f740198b3a006200dc59d0035010e2df80428b7b16f4021460ba352010a07bc0f7008503e607c804281ff03fc02146058c1a010a301c6050085180630180428bcb180402145e38bca010a2f0c5e30085171e2f0804289af135c02144d98c16010a264c4c90085134626c804284f7134402141ef8d4209ea029c05303dd0ca61ef85c6827b002409e430597860c1214bc329052d065e0128196837f0fac0df439d804e1c420ccc76f03310cee19d839c8137157404d40fb804603ea027ccf3009d1e660aa88808d97009c3654777979213e23b1c3f71e3d100601284008a931e442a44125949e04920d9c83103651d761ac88e88073035401c403184be00c23a5ce2909cd1cd670a84be8e3b440c28c471ba19a13e224ecb4d0419111e223849c883b051c20e4395872a14ba2dcc5b9008516ee2dd80428b831704021471387fa0c62383d14f00851be63548682801b003477046f3801a2122039c00d00e51bc60068850815f003405746eb801a20a2374c00d1e291ade00686b68dbb003436e46d7801a32621bec00d06f902ae00680aa8da3003465b4361801a0d8235dc00d113d1a6e006883e87a700341e9468f801a44ea18ec00d063919b6006866c894f00342534685801a2e92334c00d21b1085e00682168cb700345a54651801a468a310c00d2385175600691508b5f003492b45a5801a486a2c9c00d2309161e00690228aef00347f5453f801a3c821b2c00d06c914f6006883c8a5f00345534519801a2c9228ac00d13f514160068afa89f3003459e4363801a0d8a27bc00d15a9139e0068b4089cb00343f744e3801a2d1226fc00d1615132e0068a8c897f003459b44b1801a2cba255c00d0df1116e00686f288af00345a344518b5216b409d8c04889b003475b40b1801a02c2196c00d219e2b541968afa888700346788c310fe6227a21dc54d0961109e0069109167901460288718884b081c4bf40c38146130c25f80c2880b0b7474943ab8e1a14543854265800e) (q (ReplayFast.packedGroup 6 0x2dc3db8839005a1c840fd803b06a60b2c406804b03be31620fdc3f70836316201dc0b7005a1edc41c872100761f3c3e8854b0586107c0edcf9f002900ee39087b7005a07c432590b105d214bc00684bf016e0e2c41c8d7d00760b0c14f87d918a2076c26585530d72052405d833d09be138c16b82f30d66001c46981fb137a23ac35b8992807707c404c802d0f6e1c8400a803b054502de05b81f083f714bc16b81fb11b225c44b384f9097e18fc26f827d0aba15842af85130efe00343f142a38292132c27c84bf0c7e14bc1c588390a96093c318841d0842108c18c9183209614b42dd855d17aa09f605d833d057107c604c87b710720c7430c893882171edc2a588390e421e4418787cf0d920c7204cc7b7005a1c8404c831d0dd2042a0bbc839102e35bc30f861b061e0b242998127973210c2085c8390bca336c2ae83f70586042c5d7881682171fac10683f7099602ec41c838b076a24e40a4855103e21bdc15c40998fd2026405bc6df0da102663db84f90e42313c25f877b005a1c843db883902162e6427c84e3189e12fc31f87310e6617cc28a8609002a0b0c3ec84cb0aa6026430d862309be083401d8e6d1a9a10c40a4852f06420e2c00386b312c626f48b38bf30a26209423883e90696179409380b70aca0ae2085c54b0a661f3a01dc7b7107200b439083f1021605dc3dd90f5070203e413e8067059208cc33580150a6600ea13ec3f102ee0e043dd88390aa2062c00a8601099216e20bbc3f11072431c2a88177071203fc2f281db0b7207c42648014835f20e40d7410b8e4200b43db810b218e154441c81db03e209d666d862a83e30b0c14f87d483b7431c85f84210c2905de8638551107205dc0c5c2c305361f520bbc3b1048e336c0c58631084242fa085c7b7005a1c841f8883921ea0e0408582c90586091c6ce8017063e10a40a5801519b62f92085c3f1107210c40b7816d00320fc441c842d086205b40b7810b02ee460c2a8806704660a8c18986230afd05de041900b05360c7c1c2801b24e9042e41c866b002a149c1bf402d83b61fb4016403b8a5a16e2016c03b0f6e042c01681db0fd2138c2df88390a9e13dc27c8721041a0b5417081770b8e178c8638067059207c434f86c90dc212fc29781c30fde2e720f8c8391b9a1f6411f849e82ef13dc106802d00761edc08581db0fd2138c2a784f90e6616fc1b385150e4205dc26581f111b2259c4b8822d04fa310425f863f0a0217942de827514220ad662e868884fb1b8423a422d81fe180c2de417789ee05dc1f683eb07ae083401d87b70216076c3f484e30b7e13e428a872107160ea442682310a1620e413e8015045a05b41b1842e84fb0b0c216836314021f920bbc7210f6e042c01d81db005a1fa427185bf05c213dc10682d50a9e13e4399851504fa0ad41d4881d197e21344df88e31cee0c24265880f018e05dc12a42e1841a0c9c27b42b585aa1fa427187330e421e7413ec3670a2a2364469897117de2dd44128307061217cc0628275112618fc25f86c9188203fc0b683f502ad09d63ed85610abe16e425c870f1c4a05f423541db807600b408587b70e420c742f785e10f7100ee27c802d021613dc3db87210a0a19a43fd820d01fa0b540ed831d09621ba42f785e10e461cb4397882d102e0e2c8618551007600bc4698b75061203140e2c5e50afd00ee16a86110a2a04bc0d88897118a07141bb88cb1222224c48488e111a60c1c01d8308838b0b540ca8d0311a623545ba8907060e42f40e282b50bca3e9c20741db89ee1fec07e866909f2192c859820d05aa141428a87330e62085c12d80630ce2235c73b8f67017a194a01ac279045d00b601a802d216617ba016c2e10a0a042c01a84e30aba13e427b87b70c2214543d187e90fd612c43748669041a03f4396872f05aa244444988e1120e234c80b8cbb005e06c444b88c5005a0e2c01dc1f10076076a016c4f70fd60834282855d05aa244447088cd119e224c469895501fa1fa4258882d06ce145439088170b8635bc0a682750a5e09f42ca818f005a137c5e08a370d3e1f4213ec51509ee1414258820d01fa157416a891111c2224c46988cd119e09d4297901703720d842d742758e5a1cbc16a802f025e222c2ae819b217a044c3a98274829b098c15e814c83b7076c207827d05690b86085803509c6157427b87b70e420ed441887e90fd6205c25886e9041a170c16a88931266234c26580bb14de203a09bc831076a205c6b782c905161f646e685990c5212a400a40358aba042c1b384f70f6e13e428a872100f216fc39985cd026e14bc1af8839006a2134445843b09fa05bc0b68c41097e070c1708963196a1a24359846f09be154c3ec84ad05923e6a2f4c58f09bd13f6231835f0f6e16fc27c84f702160d9c2ae80790e66173409b852f006a1454426888b08761c841dd84f909ee0d9c2ae85cd0a5e10ec41c8515097e13f40e182e1218e258c2548cb50d66137c14688a50f4110ee28a86c90f7a12fc1708962806b0d7c2df87b7026e01e43908107006a17a4033843b09fa1b7c23144fd8aa220e43ec87cf058635f400a85330a6213f4256846389be163c265443b8aa220e40b680490da21b7c231828d0fb210ec1618531002917a641c82c90da2033e2a98d22806b041c2df87b706be20e403c810b0e42) (ReplayFast.packedGroup 6 0x4374317407f8f6e0c7401f84b1007613e43f58721105a205c1c5872f0e5a141403f90c3077e1544617407f899608340a482d707ba145465380bb0672235c0e7825e80d320b42a990f300fe16543ea829f00d101fe416855321e60b0414880698fd61692032c03b01060c74034810b035a14bc36487ed041a14fc13580650e421edc016814500fe0624040818f016e138c01f814f0792051c18a814b0b71051e36484e30a0a051c167414f81060c7403486c90e421edc016803b028a01fc0c480b709c614140a386e482971a2c0a4410b80d21c843db802d0076020c18e86c9028a01fc0c480b709c6141408581478ed6020432590b1062a053a0a2c7931f2e420c00a854b11e21f4a034c083063a00b40348083063a1c84271803b0fda085c10686c90cea00b4282814721121b9432d81e3088e05143e98149054a0f7400389070821051e041831d0fda083405b84e3005a00ec282876b02a61a440a3814907fa0e0c0a5831e82a7020c01d876b063a1b243f6820d09c600b42828cdf028a053e0a48147800e3eaa0a2c07f005a0ff40a740b781060c74364803f007600b43db8721016e1fb433a83cf03a6051403f83fd028e054c66f814e82a7111c348818d063d051e3648f970dca14ec22387d2828b1b243c986e5210632141c940b781060c740168271016e1e4c085cf9721121fb43b340b7805a00ec041831d04e201fc0c487ed01020f3c1ea866d0345020e01f87210f6e20b440b803b010615742f285bd20ea18c42a890c30621020e01f87210f6e20b440b802d0cee00ec04183bd04e20f2c13681490fd2083425886e9016e14bc2c385950daa012c10e40b793b61412041c7b70106154c36840838e4200fc3db882d005a020c3ea87d90f261a34699863102aa409a041c7210f6e00ec416803f102e020c01680b705820054085815502a632c2085c631028a051c65840b78e421edc01d882d007e00b441182cd0f7e43cc0f2862b21f63c32041c0830a961e443ea87cf04da1b54166403f8f6e1c8401f80b7105a042c2a4846282171edc01f80b702d600ec416810b0da1026e2ae83dd104a26f4487809b0c1905ae27c84bf0c7e00343db80b70bc235bc126882d007e170c01d85050e4217cc233826304da1fa4258872d02d626f441283d707ba0e040a4416b8aba1454487860d097a05240708386816f1edc01f854b007600b4390831d02d6020c04087910d92431437285b30fa6122405b82cc830f34e4344416b89f212fc31f800d09c61cc4399803b063a1edc01f850b0b8614143088515013205ac3f682170dae40141f183e10a4105ae2e1850b0aba232c3f684e30a0a4a54106821719560b6c16c86d7200a26cc2fe83e112e2095c37584c30e1d042e040830a813326c44df87d6807f1edc04c861b0c3a17cc2e1803b0a0a13e428a87210bca336c304855d02d635bc12682bd0faa1dac3c984bf0c7e042c3f484b10e5a00fa0b5c72121e600ec01684f9063a138c03484bf001a364c36e89bd1abe0a6c888403f807e05241ee860d20f1044e5e7857280c30194030859c807f13e4397872d0076141401685150cda0ef43f58e4507020834070823704660b6c16c84bd002a250c01f814b126e235c21b831901f60c8453787428217232c4a185ab0b52038437f907b07ae0f747228148813300ec01687b701320c74548882d06161b4207ac0d50da102663f4802d0b8600ec28287b709f21c8427187330e6202640ef80f5002a01a413c84bf0c7e003436e866d0996044c14d828f0afa11bc085816b0c4e1f42089c5151a72044a0b5c63f04f21cc439985150e42042c089829b0815044e94a863f0aba1cc439981130d120484124881a82431ccc2fd85fd00ee08c4460884d1c4a0e945d080b902be26cc4da887912e2169c38741138aba258c42185fb1abd042e28a869f0dbe1a0426f88430bf6351a07ac02d0076170c06980f5097e138c27c800d0dba19b418f81b9021620144d88cf10569042e32587e681eb00b4069812d00fe1edc390803b09c6170c28284f90a2a03d4083816b024221340ab83d70cda05241c884db200903d6364809903be138c32585c30a0a167428186750fda42c40c7818917220c54265835b029102662e1861100ca01842ce84cb1522026205bc55b04d619d204cc06509c6141427c801504f201a425f800d0c7e1b74336823307020e2c1388e27003e4014402820d07c626c405d83390a4224dc46b8cf105e61f7c28d86810dde15e2034c6c900d100ee3db803b013220e431584cb0aa617a201dc03b01321edc41c802d0e42170c05b85e11ade17b42ae82c90216061c0b68629099603d43c981f1085a0c841a9834d0a5e083405d86d10dbe12c40cd811305ae052448188210032006c11981e924ea2ffa0f8c16d175615f20c3c7b7016e35bc164802d0076026441c8431024f262c5cc410b90721f646e68629024d02de01d80990f6e20e40168721063a02dc08586c918822e640b6824b085e0d340b686c9107203540698c910eca156c0c38674816f02dc36841df8b8e178c03340b7863a1edc39086df1072154c3ec82c3101a01245ac828c807702643db88390e4200ec6e0831d0da2154c36f87d9084618ca01dc02d01321edc41c872103e202dc01d80d500d20fe40b680d3007a18c46038765192215440c3887c8077))))) (q (q (q (ReplayFast.packedGroup 6 0x30dc4cd89a110d60ffc4b6898712ce22ec38685f71c4a1a0a14fc465053e2bd45e58aaf057e2d4c2ae827c853f184414f89bf18622f6214fc465041320743cf83e3179607d65f58cbd11ea11640fa404186ce12443088485052201cc0cc802d06023cec8e28dfb133626844cc895711aa261c60f8bef045e0a4c5958aa30e721cdc158819b16fe08240dc80410d3a1dac70d8537095e113c3308fcf0c7a18ec07d42938ede1c8c3938e350f3e44e41f187b311ea07d2117c8d512ae01cc59d8b2d154a1cbc31c819b0e8a1d4c33086cb017a0e720ccc0730d1e08bc28284f909620664297422fa38a37ec4cd89a11332255c46a898717de08bc57b8b2b15762a8c504833b1dfa066c74784530fba18f407d82f4845f25b44ab876f1e2e1eb41bd82af22721d141174291890a2d946a786db0c12336c2e48581047a49d4068829b1ce60e22147c63916e50a2e4ab89111852114c11c427d933626844cc895712da124c4c38bef0f3608ba138c92d04e1079e2f0824b04c617942de814709a20ef411d80ff002a182c1c082a1243d054e5f78b75185a1e7c50181e7202d01fe2f0807f04fa180c3008ba702a600541df80f9125d0a0e3cb879500ca00541b280d3196109f63cb879504fa180c00a405b80b61eca03fc5e104fa2e9c03f427d8f2e1e5413bc01501fe16f2138c75704db15042e287b482a72dbc0a9426b802a09041fd875a84c7179403fc5e100fe09ec26890c300ce020c07c880684bf10943c442558d9e16cc01e82a1091504e64b68139128a093625c824b8bca01fa124c5411c3508be6728e350ede3fbc0a0822e84730b641aa423781d23de2119c27b00a2010a027c067218608dc02783810bca315426e85b8845f095c5dc404f846e08e4027801883ab1f7c2d641a59e3639f20a8c1a503aa404418d821902a20a4c201421d85a222b210dc6fb005a145438584870e19046e2ae86fb005a145444888cb20f625c44a183e90e1a0eac2e7811a829b13dc3508148826f17cc7da409b87ba209404d89bd045225b44a04097812e086c07a84be812f1fa404b821b097e17846b786c70aba02bc37d86e91126234c465896f096213dc0a4802d0a2a0ba40be80c31cea04dc3b58793025a0eaa09bc75f105a1f4414582c70ffd025e10d84bf0bc215746b7875f0bda17ac2e1882d0df600b486187e90fd612c4374820d043a030c27b82d5119624444a1896f11c2025c3b5817d0fa204dc0a6417d8d3e1b540da852e812f1bec016870b0e1a13042618225009e0e1c1c080e1003600641eb85ab012e0c1c2fe817d05061baa10ecd6f0ebe20b42f590c3097e1b4436985530a921f641318314843735bc3af824d105a1b442a98add0a5e086c38887e909621a9c3bd863f0df600b428a83670fd6083416c82db18de25545e18bad1dda2fcc3858941045e10fc235421b8da235bc3af882d0aa62b74297863f0bc2157437d802d112625543f487eb096231bc10641fb8d4a35c2035c06b08c5023e26f84b10d4a1bec016863f07a63062035c4bf09961bec01681fb00d630e414c816f011d01ae0d9852f105a0f1440b87b90fd201ac106838b02923e3425841fb897e06cc024852f0aa620b43bd86fb005a18fc28a85e11ade370418785ed05921d7c6be855d0fb21fa434f84b103f61e8413c82a1053609dc0c78bbf12aa2fbc5e18bad11262fcc751870b1282112421f836d104205220fdc4b10aba1dec37d802d0c7e14542858531095e113c2ac8c29183210dc00d895517de2f0c5d68eed1a923a8c4a084f706da240c0a441f18b8e077c7b082c90e9a048c21a41e98432086c376804a83cb173463b41e389a21c5a0edc3eb0f0e072c43741d3800e41da0e7c93711962d8c2bc41a389ae08fa0c6c49b1c3e099a0c4ca6110360ffc40e4187858a0ec411d8c66830701d42ff416b8ef222ca085c7950215054e0a9871682ab1c5c294815384f6019a028c0ff0f1a01420a7c8310bc2205a0a5c7f11ae9030e0618469064e08320a3c4d70b71051626b86010b71048612a87568217135c38b40c388d213da05bc8311ade18d204cc6ad0d5214ba001cb3b00062b92016c02d07b101fe2f085b880d70d0c19e8505078a0832032ccf703b500fe2c2831f03ca336a016c065001a1c843db802d007600fc03f87e909f2138c39980c309961cc425f8505021602646788121030e14540a2897105fe02dc0354145936627040ae881c80d716e425c863f0a2a051438788c1117a0a0c0be81e1115601dc0e683a5068601aa090c4f9005a00ec282803f00ca12fc03f87210f6e1fa427187330186132c006810b013233c446b863f0a2a04844de8c1112da2e8442688b91a721a2405b81459c4a1f2a090c50b0c9613e431f8abf0d3e16e46ae8675031e11ec85840998e621ccc31f851512de26c44df80991742349c40e881b0a1601d428b884d02920f9c38788b9044a389411783150d12060c1c5896311aa329c5ea410b8996042c2658a910afa005424085e88217138c28285cd252a1cc4399863f0a2a09e408585fb0242210c0c3410b89c617343258505199e1b5a061c7e909c612fc28282ff09f214542f98cdb0bca00346c989bf137a33c4608890f027215742e6898f0dba12f42d483fb0186357c0bf828f0536459c34f82ce816f192c28e8d268107182c2de40819522) (q (ReplayFast.packedGroup 6 0x139c28a817f092218441b381a50aba1fac1068027119634c44498985137e17ec2fe895511a61e7c0178058804f18dc3b882ff0c220b64071847f004e066c5fb40e385b60b642ae82ff0a2a184426580bb01c6311c4b1896719e2255c49a89c1130a280c322879f00b21bac2e7817881c70b6c16c855d0ee2038c4df89bd138227144ac893719e2243c4c3885f0856267c1758c730af2065442585fd03dd038e50186450f3e212a046c0570962139c28286d1008219a427b808d029202bc07184bf0c6e39444df88e319e2232c669899f0aba031423785e50b05038e057814909ee038c40e8cbf137e06e4471835702a5038e3b5818502e9023602b84f70cd212c427385050a2a1b44020817f092206942ae81f5103a26fc4de89c1138a2564678890f130e217c0dd84bf0c6e4a940ed899f188e36544658f6305d6014c16a8c73011a17f42d484bd03de10fc07181210cb9023631b8231056e2274229808c8377015c3348041034a1b440bf84e7096213dc0fa881d138a217c4df88e311ae157428285150c220a443f5852f041a066c0dd82d5005e405c40785fb0bfa0caa0fac5050ed61dc425f82910fd63a9c297820d03720ac40cd856f202d015e02b87eb1795075663981d50bfa03a425e41d585ca0b8c42582b7055610fc02d80e703a9015e02b8e5883cf050419241078bca15f203fc10700fe079a0a9cc331d4e01fe3cb8cda80af015c36880410e9601fc0bf87f313322fbc4d0896702a6349c40d85f303ce34e44f641e7820e06f461941538ed61dc40838c5e80ff05fc3f9899917de28bc6268e1d0be630dc0bf87f313322fbc5ba899b16ca2b8c56782dd1e961644002405780820694368817f0e961244308807f02a6168417f87f31336255c632899917de1e7c5fa8a03046224b412188ab1342259c4c384910c22079c2ae8c5f0c6e015c62341e78ee2317a0bcc4530af1054e3f9899917de054c56688dd1651054e3f9899917de346c4cd895718ca1e7c5fa8a03046224b412188ab1342259c4c38153103a0f7c95b8637188e157402bc05900ae24420a9c7f31336255c6328bf513322fbc3cf8a030486247412289a510be2dd446a8771103211e456787eb15720b543a28179005e32ec80b815306ba031c195407f80821b440bf87f313322fbc3f5807f020e1dac5ad8282820f121478681f480ff1fac368817f0fe626645ba8bef00fe432455b8acd0be60f7c0ff407f8da2010414887eb090a1d2c0bf87f313322fbc0d2879f17ea280c118892d048a22341b389a1130e266c487893512ae124430881070ed6206c40e83df1e86275403f41078d3a0bc438c8ee70e3e1c8408384b90cca09b42ae84590b96328a0bfc69f0776115a04acae713ee2b4c04a82dd1e9605fa0d2c2630eaa079a0ccc4172002104a0bfc4b312210166118817f00b209c20cac2ab1eca0e7c02d41758fd6164a02bc17500ae09220b9c21d0a09016e0b9805a82ff091411881b10eae11646aa407f92ae235419d89350d6a19dc03f855d17ea09141038243123e11e40bc87dd06ba00bc3a980b5036219542e5857882f3157449a8957122208e422984450cc2167c177417582fe073202ec60100290106368804100ba141427c84e710a612c4374814902f208341ee81750a1e09320bcc6d100820174282814907ba1ba4258885309ce13e401684910c220ba40ba8bd302f212e4297845716ca065412585f3015e046a0cad0e1030a0bb414e417987ba349c0ba8bd3137e26f44e0895912da261c66181790cbd061624281f680bb06142d081990922184402e89dd1cf22bdc57c830117962abc56c863919c62fac3f98d35197a0654288899909d2114c29a854080bb01741148209034a2b92104c05d045212443088209137e30c45e58b4e84131c8c10442298ed611943b7848524ee07de11e81f599b62d9202ecae700ba06965e58bf0830b16840c281998d6a1d2a0c2c4910c22061473c8af715f20c0456c8199137e26f44e08959186225b44c38cc3051e2d3c61d8bb90f561eb4286822b045215040fb86f4833312443088e1d1c6a38ac1eb83e903ea0c84099831921b6034c0b141858922184471492cd05d21dbc3918185137e26f44e08959186225b44c38cc3051e3fe461d817997721eac2fb850d02f2202a0c2c7230ede1e7c6938e3507c607d41a38a7a80bb06144df8c3100ba1fca0c2c46515ce06140d2405d95f20d1c54540418da2124430887eb0082358422b846500ba00b41808f3b1796066496687f31336255c632899917de26844b389870e4620ec69a881d05261e7c59483e303da1a0c55f85210486212c2ae898d001208e20ccc02d08ae1fcc4cc8bef1342259c4cd84651ac22cb459a822f19a220ec40e874514ae07b455f83e31095017636887eb0082115c6b08367092206643a5829f0a0a12c4106805d043b0ce4265405d89f212fc28a81ed051626fc4de89c112b2110c09c874500ba197416a82db039a114c10e428b89f212fc03e85050a2a07b42328611103a33943cf83e307be1484121855d09960a2c05d896306461aec16c884a853f06640f6846508ae358414f8af716562ccc55d8bcb214a338c5f6899b134226640ca8957130e259c02e8bef0cba267c27f88dd08a611dc0e688af123d0a7e23284571ac20a7c5798b29156e2f2c8528beb1a6a) (ReplayFast.packedGroup 6 0x6444884013889a009c416803900ae141402087490fd21fac258820d002612fc31b806902920b5c1c680810aba1f845fd8ca70995004e3f5820d0fd214143c580130cb605241ee82d7009d010602b8505004e20b427c8097011e12fc006804100d2052402e85f300fd010627c80970a0a01640208148811f009c07a803880bb157427c863f07ba00b428a809b20f620942e782e305ca26f44b6821a80b313e425f863f001a00b43f5820d05ae0e3412584b90e16132c2b5896e808320b4020805d00b2205c2a885e521ba18c202bc59114fa163406a85910fd21fac02b8bcb01221fca02bc0270072015c2c680d5011e02742c887eb0e921bec41687a3133626644d28c3111aa23b45f7885f1406031452b8645048a22ec071895307ba032a071c611155a2ac40bd83dd1796154c3b58b87021d02763a4882d0103178440b85e50101023e01380570e92023c6b7881504760272047c749216e20b404740d5804e015c3f487eb007220b40098ca504461b4c4a98ab116062bb42ab8a9881970b5c1c681fd196503169378ae31572147c40e82810b69023e40b90c30aa209d202bc7e900ad02361a2864880af3964034808d00ae1fac047809f8b22024654386a31509023e2ae8d610b22023c5ec899b01222aec7068ae481231dec4cc8bef1a4e29ea047cab90e6a2b8c29587f280d300e401386d1152220b42a9906f002a0fec047863500d230e44098d0e811f35bc40a8714811b009c41685e10bca01fe7da86d080bb178441680410bf1015e01c802701aa22d2020c0590bc230e440980f9125e01742de4039804e00e433480410fd213dc3f5820d05aa030c37d85050962013c25f863700ae05241c681210aba232c3f08da9080a14041b488ef17f6072c31083711ab603ac06581f9117e221202bc4b10c6e1fac10682d50e9201fc85b855d0fc2239c18480c50469013e25887eb041a1d24282882d0f16004c38c8149044a28841c683710d3e1b4c36a88ef07a60ab429740418fd200e427c86e90082003401c84bf004e025c27b8669105a1fac10682d502421574047813720f5010601c86e909f200b427b86690a0a14540138041029202bc046855d1222224c3f088cb11c2234c468896f0fd60834061838d1cea46ec11b8c5b075603ac3c082e6808300e425886e909f200b427b85050a2a009c3f5820d01860b54027855d02fa244444988cb077623844aa88d312de0f4c66a802f0cc606e40ce86950ed61e4c385870d025a0dba01cc7e91cb2009c048812100721fac06187490df620b43d18057145e416404f8041159a315c567409f818624144cc84cd0fe616342c8817514f616d4152859504262c12020cbef16ea010470e9105060e19fc33e867b0aba0c1202bc7eb01861d2441690b719b6027c5668acf0d461fcc02b83d721a235bc7da89ac813f1d2485b8cdb02421fac06183df00ae1fcc2c8855d02ea0b5404f857f1222031418488e3137e207433c8a8680af1d244168999134a2fbc42f881d0ed614a46b780568123009c01c87eb0e921bec3c580131cb61c6451782251e72254c82c867701861e8c071899b133223b45f78b7506e20de470e8c4d185a0e3409d825f1e222aaa020cbef16ea280c788851e80731fa401c8041145e02445668ad1159e1a8c7c189bf1862463a048c0391ac2009c0908041145e1fac06190590122277457b8af315b22abc57a855d12021dec3518d2f12aa234c83d879b1986072c73a85fb0bfa03ba048d0590186358451780910fe616442ae817514f62444449874f071a23844de88d30bf617f41798e1d016a0b9a048c99b13322fbc70e855d0946151201cc041145e009c3f4808d0fd600e482c80c30122054c46a87f30aba16444888a850c72193c3bb8ae482a741640618c088123416406186770f4626645f78b751c3a3d2c788876b0a3e3aa40488af315b22abc2ae850881230cbc33b899b13322fbc5ba8a0302a61f7404841538aba244416e8dd0811b20b43f585e10bca092c22583cd0c2d010601387eb0fd202340908d61018601045798ac5155e2bd42ae82d5190d01066b080c302a62b344ea8ad1159e2aac2ae877b0d4634d402087f30bf617f44b28efd133608c4397872d09e202f409741539ac2030c1ef81530fe615740ba82d51222027a0bad071156d054e4cd899917de20742ae8fe520d1048641685e10bca092c7da8a43020d023601387eb0fd2013c06180e3133600e40468af715e62abc2ae86391fc902361ef808c807300e44d640e38fe61a7c49f86d0811b19dc06187a3133626645f78b75103a280c3b58ea90aba023448880919e22147c31c8090811b0b54181404f804e20b42f085e50b7a34ac07c860b0c32013a03fc749105a178411985f880271e2c3a4882d1e1e14a46b788172186154466286d5002501662f0822c80af205c1c590c3082215445c340278fd2009a029c5910e9630dc54340418fe634d44cd89a1133217ec2fe898d12ce2fbc16c8cb514ae212a013c057004e05cc363402780ae12c427385050a2a1b44020817f0922184404682ff00fe12fc3b88637004e052469389bf138225646788987133e311c2378053020e1574465805903da0ac422d80491afe1eca02cc2e50aba1dc469389bf19e2311c4cf89c510be27044c389bd121e256417581d4804f12c403f84bf0c6e))) (q (ReplayFast.packedGroup 6 0x3c29e4179801e2cfa0bbc00f15ad05d600784e282cb003c57e4157801e2b020a7c00f151d051e0078b42827f003c59c413b801e2c9a09cc00f161904de0078b30824f003c5544123801e2baa090c741043d04460288383125e08fc26c84d70b81021635187f313322fbc4d08967200e266c745863712ae304408d89a510be04447b983e31b8602140cc41118d4618dc55f9007040201dc1d288c702222d2208dc7411006097432f410f8d461fcc4cc8bef1342259c4cd810f07363382087cc1107321a8c31b8abf1d161ec41a58f8a820b154c5f18ce70141029e41c878d0f9e1f442a580a681ff0b5c60040cb83ba032c6888ced04d503e60c487b281eb1cec2e8899c81e308b4075c10b09c1038e5788acb07be096a06acbef07be31b440e8c2d027e0b9a065c0ff01a618141fe8d3302ad02fe1ef8220815b280c05640b79072362c66d40ad89b61df40e8401182de0042053c2c300290276122816b11ea3c12013c55d004d01d60ae81b1157e23d460688a90c86386c0e6405b80ea380402d4097842243d2049c00f09c63b8c331409185962f8c41c8353010207a40ec900b19b640d203fc5dd0ae101ce1d485df017a3fd2035c5c30b9a015a034c3a916920454143405181f236e402840598ad219c202bc5e50aa63ed431685bd107241d2020c5531f6a18d43128cda8073003c27240138bca2d92008c3b30071003e3f487eb002201ac007852f041a1c94048806b001e12c4106801100e6015c007844d00b201040a482d70bc2004c008852f0336132c0348cfd0fb623644ad824b0cbe09ec39086b880d3113402c800f0082052416b80110a5e066c2658cfd11a6224c31b8069097d015e226809100d6003c2ae80970292010402b8d6f102208ec68e405780260ed400784b1041a0044297807309ce20c402b881709ee2dbc16a80ad02de12fc03f80410f2a004c41883b5102e2dbc0b780110eaa024c2558577014e148c134409780d6003c106801100890246035800f0962083400880730dd2003c27380110a5e13e444d8955175a00b4226885318762ee425c8225012215741254091802214bc44d8955036a240427b80bf029101ae035844d00261d244188011012237046b782c9024610d42188363002620c40bb812681231d240098831102e1ae42a886150c5605b4312842308ce0052035c09109621ba4035809d089901ae10680110a5e1c9427c855d005a00442978013089a20c40358097016e05241da87b9053230e40b784a901ea13dc0da817d0d7e1a4c34a84df090608fc78040b783360b5c48088d319fa132a048c44d01220272052c76b25850246008806f0b42029417f80c3259a3e9416a8090814b004403792cd089a029400880890b2229dc5428a7b05ae0242052c013076a20c42c88a79017e22d42a980a50952062c0b78c38815b1dc42504087810e13e2048c55d03361af431c8860810f12fc006863f02350046008844c80d7004c03584f88023004400981b30da102060b683f9086500e611f843080231fac3f480cb0022020436840118026032c05b800f096212fc31b84e701961dc4008820d09ee024416a855d1222258c4cf846f0da215f483785f300820532008c039001e00444e58462802300e400780cb09f21ba4429802d0962083427384f705aa004426f837d108e2ef44aa824b175a12e461d4011890a041c5b281850b0215742f98cdb0c0e28445158011029900e600780cb09f200b425880131062083427384bf00720d4c056814905ae035404384de8073003c22b84bf019613e43748853005a12c410684e70a2a030c27b82d5027223844b18105133e311c6ca846f09963d04083855d0072232c60c850112de114c1298449128a03cc3d2825720f5035642381fb12aa092c5d689728197003c3db40bf80260fc4410409b89b2051c13b400f801e1132027c59114f1003e3f4800f009e1fac04d86d120de01042758952816f1d8c052c6d100a72a440b1404f8e961b44007809b013a01cc17f80130812029423287eb0112013c0298bf51a6a0d9c0a087c120de09e458040a58da2003c04d8073002620c4055848501121fcc4cc8bef009e02b42c083130af62d92027c0890e9613ac027409b8da2021e04d801306a620c4043862b0bd6029481a8b988137004c3b18cda810f004c1a985470a9a021a044cd2d0729021e5cc80a4801f1fac061800f0122115c3f9899b0b2215745438a8514ee026c53c407f802601043ca8547174e02da007c7eb0186021c03f800f00d21fcc4cd899917de2dd402089530b2215745428c63011229e2020c013106208fc86888211ade0102043c74b0fd6030c0439059013a013c2c8855d150a2d3c4cd8999017e2fbc5ba8c6301122b4205fc99b133224445f7897a809f2b845568ae50baa1ad45a78567009d027600988310bc2092c2f281070c5613d41e4408780260d9c1da8591010e15745428a770d6a2d3c0278a88810f004c1258107029e13ec1e44057802620c41da83f1015a208440b8353010e015a020c04102c9026e16a8e0281231784047c5e51ae616f201fc697037a00fa040c6db077501fe0bf837c80d3004c2f0824b0bca016413d8b65017e24e4134405d80e6272c1be40598bc2051202bcda716dd013e391827c8083004c1da83f5102e0e0c0788b6e80733ec438640278ec2) (q (ReplayFast.packedGroup 6 0x3e40088001186e000c1eb85db09a216e42e081df0bc6408473889c6828708b40a2801481ff15fc2be906f00a611bc23e9039048203443b58deb062a1a040c7838b137103e6008874a816707840eb88a3034202cc13340d3836217c407c40a7827e30dc0a340919a5a0242050c39501231c94106401180221134050820d02e6083400880c309960cf4048852e814300442268bcb01860224048c0390da2154c4068087012219cc050408788fa12045cc85da803f304476f8daf04010046008844d003e18245b286d0803f00e43c98f090da1004600f844d0072021c0538175041a0044282821701a61d1c85b84bf0a2a05d466d855d065213dc07f8a91216e1e3400a90150e2e290c26a877281ff1d1c85b805281a712fc28a817509f200b4006863f16ce26cc4d5897117de2504224870b1406364c7c182850986167c121823912d50316518881a814f317c0fb860f089a029c008801f018a3962067c0d30e250316548855d0b2227241948a78814f1b4420a844d00721b7c2a98011010e007c62f80c506ca012425a848108fa0054067818b089a00e405385910fe61ac453a40cf881a1252062c1f702aa07b42e6855d0b2229f454489c90742263c3bd8329136226ac80288d719e22fbc1f083e30c8a364c12185f3115615f423785430d11029e2e68367133626844cc8c1112ce2fbc6558a9704fe055423640118da2113401c8087003e02340538049019e1b7c2a98839096a12dc24081b3002a0b0c00840a7819e20e40d782cb17c606cc0b788a50021021e2268611010e083425f8149014e07ea043c1f71056029c00f844d0072192c3d19253010e274455c8aaf07ba031455886af0fe632844cd8999134a370c2e88c1117de217c0fc8214818b0f7401c85530dbe17347af9295136e1dac834885f0e8e3e0420840879056029c043812d003e494c3d1859101fe001c4de890705ae494c57a926f018a17342768d270e1216da07fc007137a0b5c32285cd1ebe3fd44d889b50046055a053c087089a1b44046c16d1072154c0db4087811a052401c844d003e08343688175072e0b5c25f86110dbe17340fd80a709f200b400680870c7e25aa046c6d103ee113404685c3003e105401c882b05ae001c1cb8d15087a3fd44de8b49136226ac4da818f004a23ac0a181550f9a17f42c885fb02ae2ccc57a926f09da4a5438480fe82af001c4de87f50486220c1cb82d70f5221c427686430319055636f85530e8e1e3414687d320de0a5400a414398be1ac40da804f012201ba046c6d1089a00e42a9801f019e050c0ab8aad155e494c2e683dd20c602344fe414380721134067801f007220ac16b814324a6001c62f899b0fe617342c884ed14fa19e494a414385ae1b7c2a9813f02ca05f41c6855d028616d420982a502b218b42f98bdb02f21d1c3c682ce828724244828c3111962fbc3f986791a4d033e2a988391f6618ac0b78cdb0eb20b0c067408d8be60dd200fc44d003e00ee00986d0803f007c0ba81e9042e141425f820d0076113430880390bca023427c802d001a18fc5b3806b1366241c4de89710256207440d870b07c20742035cc1112da200438585c30f8d007e20a8c5f03ee1b4401c844d03d205542f286110aa61b7c03587f30b221ac453e83a100ae2a2453a85c30bc6077c3bd81f5003e1d6416381ad07ae0f7c1f083e30a421f4c33a8a790a1635f480587a10536117c18f814301a101ae226803b03d205541b38611133626646088bef037a0bfc035846d195620140298c1b1f06364c4ee8279028211020dec99b182229cc4d2885f13322fbc4d0896712da235461883d1039a0e845b38a5702560be40148521037a206428b851b0c7e3afc42683a30e1d07364cc8bef07a2266c6088a7316ea26844b389dd158a2bdc8dc82d5052e306c75f898d07ce073409741f583ea40120aac03b089a00e4046c74700a217942de85e303be055411d878d223a15fa01dc44d0c22023410684bf029200ec0fd41d18a2e148201dc039041a05240e88175072e0b5c30881fd09ee132c05d869b1fea1c8401d81ff8b86079a0fec007137a238416b83e504e6074a0fdc175000e26f4483839705ae145428280730b120f74693812b082630b43c382fa83f33f9c7c18826811b07dc04686d083ef16440a7408d811a10520fac5e703df170c1ba408d811a11342f28057020e15fc2e385e30792412c2e0408d83d2494c3d186fb03de1fcc0fa808d000e241c4de81f715ea04ac06241f78d6201ba046cad915c6023454a41f583d207bc3f980390df6494c22686110f46254c00388e1120e26f40fa8a2f03ee2b3c57a8a27018907de00389bd120e06d43fa8ac5025600a20fac5530dbe1d1c128805283df11344cd8c1100d64a3a0f4c039089a1b440e8c8390bca3ed40e885e30eb1079e2f281450b72290c268858501a60f1c06841dd8b1a04e20eac99b000e254a0e8c8390bca3ed406782c903bd029e3a380a68317066c0c5405980b20ca20e6c37703921a2204bc3f1012d06f655d915b0db22bda0ddcf831b26079c65a41b5800e23840e9867b1fe5018667c87632265003e00780608367003c2ce41a5801e134a0cec00f1291066e007820e832b003c36e4191801e1b5a08ec00f0239062e00786848313003c2304185801e19420bfc00f240505f600791f882f7) (ReplayFast.packedGroup 6 0x22841ff86811c3600c44dc4059800603f40088af5158a39fc35481d3019a034a02ac047000603f4013801900222cd44fb8af900b22b4a029c5e501fe026c0418ba3035237aa023c1f700062f2c17f80470022000c4e8849d15722abc55e8eb10fe6008461b83e1133626844cc8c11130e259c5f78775174201d2023c00301f201540a2899b134226644d28c311822261c5f7885f13a6011c4f78af51542096c1d0812b0eea05e415886c302ba05ac3714047933630444e9899917de26844b3898711aa1dc43548c37008e0e846558b6705f213cc0ae8ba111ea2afc70d805280ab03e402a8b5318bd015607c8c5f133630444e9899917de26844b388d503da1aa461b8047074232ac5b382f909e605745d08abf00a710044dc40478006396201dc4f70cd20ca4338856d2009009e00180110336029a00cc00300222ae47a18c371579000e01d80190186000c01380388077000c01d84bf0022139c3b88019012214bc36880190186000c226820d02ea055405981490b9a0e5c0c885f300bd00ee00180110309009e3b680a08033006401c844d02821b4200cc6d10022000c27384bf004e0264297803b06ce1dc40c2864b089a08340ba84090922011c2e6805309ee00642df84f9018a0aec03e820b0bfa1f04678877e80a715743b8851502ea0b540e181bf00e6215c65f86410c860fb402985fb040e091448f806902f1014e0ba85cd0aba1dc428a881b032203144df83a70e7603ec0eb8917039d0066001801109ce12fc3b880550be62a442bf857d20de014c23e82411712034418a811f003101560ba85cd103606444de838b121e43d407084bc808f0d9c008800309ce1dc40ba84090bca011c2df84f90c7e01f40358963137a322c0dd404781fe011c0d1848e808f03fc1d88db6804f00ec001801109ce12fc0c2844d041a05d426580470b7e13e4368863f017607b43b886110a2a05d42048155004e13dc2f282d500d601cc0ab8a0d11c2258c4c189bd074e3d0440d85211f0a146c02a85f10d12230c2ee81c906ee4152023c4cb011203fc36880278aba02ec0f687710c2214540ba84090922055427b82d500e6009c2fd85fd02ae08141218245113221940bc8169008e26c44d58889099e031c06f415783960fac65f41558dce01841f8836b08be176a07fc5e50e0d009e0ba85cd0aba01cc3b885151036064406289bf137a0e9c39d88d71196075c2008753004d00ee001801109ce12fc3b8820d02ea164c0a4800703a626f427b881b103a0d4c2f983d70996069c05d803b0d36170c2e685bf01eb13442dc40898ea2061a034c9b119e20d4201dc2d70f91000e01d8003089a00e40a081dc809f0fa47c5403b8076030c04480030eda00e201dc03b000600e42268141060500ee01d80a901ea000c01c844d009e050403486c10b2229fa034c2d50fe601a44cd8999182223545f78b7513a6009407f414196ca121430485248077000c01d844c81ff29845138086819b17342ae87f317ea266c4cc893518222fbc5ba80cd02f22984513824481eb000c01c80a90b221db453a86c3014a1b42054c0111c51029678480a5090a1b3466f80a90b09021e5fa80f501dd000e00181f680bf021c2be400380be33fc001405f80be1052059c087020d017e001805f16f2000c06183f102aa113202fc05f00060d0419f80f901861dc435482ff14f6001c4b189bd10361fd432285f30bfa15f423780b280bf017c00140b38d0e1a040c0884a80bf2de4061844d020e021c36840038006105202dc1430476077a012c023004a31c2001cc5f089a000c07f80b306ce03e4308840900b62d4c4cd8c110aaa274c4cc8bef11aa1aa407a877117ea206c2fe814105aa017c5ee80ee82832d4c4cc8bef1342259c60f898713aa2a4c0d888fd02ad016e0f68b53133630442aa89d313322fbc4d089870d5203d41b3861108121dc461b8bf5103617f40a089d50f82163402d414196a6266c60889d313322fbc4d0898711aa056207fcc5f089a000c05980f906ce184420480d3986e1aa43b88d3502822d4c4cd8c1113a626645f789a112ce261c46a877514e603fc16a83eb17ba148460a80d282b30b545ee80d281ff27540bc816c8167317c001844d00720bfc1b3864b01f2184420486a916a6266c60889d302b203fc2aa80f516a626645f789a112ce307c4c3899b11aa1aa43b88c370c8a34d42fe87c1038e0a2437c87dd0c822f7409788fb02ae02cc53a40ff889a03e40018b531342259c4cd88d50d520fc400080fe82f3274c3ba8a73036105b60a088fd128e060c1f740ff8bca1b4407f92cc82b30fc40aac5db0ec6018466d8d848007105407c800302a9055e3548771186e34d42fe83ef1842070402d8539092e1a1a0aac1d5028b27c45a98aa0800703e40f68003028a317c82c84090d522d4c07a8069133626844cc8c1111aa001c4c38bef13a62f7c56180d38d521dc453080d2828b000c07c8c5f0d522d4c07a899b182215545a9899b11aa2f7c60889d3036223144cc8bef1342259c4c380070d5207b401c864b08121dc461b80551a6a0f5c3d98a7b0bb60ffc21b81c70165000e0f680f9089a18442048003028a2b3c0fe8ae2828b416400886a916a601a44cd89a11332304446a8007130e2fbc5ba89d317be2b0c5309269144e1dc429082a901a5000e62f844d0bca)))) (q (q (ReplayFast.packedGroup 6 0xbf40f78412800b00740098021002228bc35187f3133626844cc89571822259c5f78b7518ca0e64002801f007200c45624011945e2b8c4ec8ad915861a8c00887f31a7604244cd89a11332370c4b38bef1e920802009c01d027e048c09b801302ee18dc351861105ba1fcc4cd89991222157401c40218042168201cc3e505ba2fbc5ba8039147d00860108c5e80733c4461680388043113400e86370d4611543f9899b134226644b38bef16ea2afc4158021012a0f9408e40218d461fcc4cd895718ca3a2c08780210da2000c2f280791072154c04680410c66009421481f080733d2c290401d803a07da017c02f00ae178c6dc401d8b42007462f403187221fcc650899b133226946e185dd18222fbc42f83991e36349c09587290821007600e844d0d4611543f9899b12ae3a2c632882b004201e43a5810f0d461fcc4cd8e8b00421c8401781e70b86328479c402f9522041c0e2878d090211f490f80d0803b168400e8c5e804f02340b140258e4201e43c687d4803b1a8c3f9899b12ae319422684551d16254c0878021003a1d2a011c00315223094083401d800601e41a68839003a07c402040218d461fcc4cd89570c6e304408d89991006429c1cd8453025e09bc089401d800620e41a6872100f207c40f3401987221a8c5678a8705ba006447089071a8a03642094019872230444768c231fe20dcc3268d36800b013c0878645159a490c16e83e51fe600143b080f2802704fc0918137027605dc0bf86a30fe6266c4cc8bef16ea20746d78597000900460d28ae313b22b843d18084800f0ba4001c013041a000c0b9800300261414106851502ea006433b801d000e13dc33482d500c6096c08181b911ae07cc29780390c96442c19b80be800f004c0088003003a1a7c2738505041a05d400c8025004614bc362800709be052401084cb120e26ec1dd8518804b0064008805c803b004400984e700061414106851502ea006433b801d09ee19a401c82d50ce2096c32588d711c602fc483890518222fbc5b38cab13a61e7c6168f4b0e76045407740078022004c27380030a0a08340ba80070e79008e00c8011000605ec0098505041a05d42d9803d04aa00ec4e584cb19da0f5c0a48007120e37d43cc8518803b00e417f80110026139c0ba8003042e141410680190cee00742978593008a0ac401088b1120e260c4de89e9026210643cf83d7004600942ae8f5f0b9a26c449b802f0486009c455893d02c202f46948e210b3612642bc402f8022004c27388f50c25009e0088003002605d410b8f5f135623cc4d888d70b9a15742738505041a0814122888f1132009c2d585f51032059c0cb847a804f004c0ba8003042e01ec1064025800600640108907002614bc00884e70a0a08340ba84cb06ca26ec0328519091a042c333803e8047004c0ba80030022214c21340218006004c282820d02ea304465580270bae146200ec013041a05d400c85b3007a00ec3b583d70292099440e40138c1e004400981470072006400e86c1027205040c4401d802600740bb800302ca0f7c00c8bcb00721fcc4cc8bef103a1dac78481dc803b004c00881470032007436186c1024e272c09c401d8006004c5e5802103b9004e00e80130062000c5e580390c96006433b805300461b0456389e105aa0f7c02f40238046007400980310742000c5e580390c96006433b80110fe62d24017899b134a30c42e18c1111aa217c5b38f59004a02fc390804723d9014e00c80130062000c5e580390d9a3c24242876b0d3206e47ea814100d9008e00e8013000600e400c8023145e1b042268141158e2b6c0038152808f03c4071401d802600c41d08003179600e432580190cee00444fb90a115a6096c16a867100c6235c4718f67114e32ec00e890501ae0352011c01320b2000c517803107422f2c3f982871862008c12d40138152004c01c8019005e1b0c023806f007716cc5a88d69007900be01883a100062f2c3f98b49133626644d285d3182223545f7885f13a60be4095879f010d004e00c8039002200ec07c86c3008e00bc252801314ea162c38e4047808e00644e588b4808f00446a8403b803200c40018bcb00721fcc4cd8c11000e2d9c390803b2532254c0178365019e03ac010919c8077000c5e5801100421762018c003007200645be8eac805f006400880cb04a9008600c80a5007100660088003003205d428a820d0a0a085c27384bf0ee200ec00c820d000605cc00c8011097e0614001820d089a18440bd81fb02920044273877102ea000c10b8505041a009c4d889ab136e24dc46b8cf117de217c40d881d025617cc1eb80210d56026426f84cb152211ec0b8818f0a8e005487e857d08fa4aec06840218022000c2738771103614143cf82ff02ea085c1068515004200c42e6855d0c8a09141218047036200bc05e87dd047210e42bc40478486247439d82d31ede0bdc1a840318c2214842658abf0fba329a013c1750006085c282820d0022200c655898f0b7e170c2f280f500a50066001804701fa11343088019004e015402c8055008e000c07e8027003200e4325803113de2b3c95b82d500bf1fe4338859111ae238c05a80bf1976035448240318742000c07e87710d5242940108c371a6a2d244cd89a107be0f842ee85df182223544c3896713aa075c0d883e716ce) (q (ReplayFast.packedGroup 6 0x14840ec81a7025a100a00dc02f0bca01740f385bd09a203dc6dc40178002001c22684bf0962000c0f684cb002a14140a4800b005e4194831872103fd00560038019000214140a483dd072218dc27685cd0aba3d7c17282e3032a418c4d889b70f0a1e1c2fe893710be007412182450dd622840908453012615e403780dd1eb5003e000800709ee14140a48391189a418c4de85c311da052a005c001000e00b4006907e8007000c226800b002e1b4400080070032157425f84b10a5e1a9c1b386370aa60234024800f09f200b4006801b09ee352442b896305be255c4b68eef1a421c342278453095e00cc24088bd006a005200dc073007d003e046855300d220e403d80b700820054319800f090205bc03385031751005e0348839012a08fc83786d080170004005852f000615740a4844d097e12c431b801709ee0f940e180231a5d005e039804480170004001844d097e20e400580170be61b445f1880d1f6a141c02340178002001c00c855d096218dc05788cb128617340a4814d097a1dac3c2878701ce03a45f1824509be04843528bbc80170b2c0318038800700040038019097e12c431b844d0006001427c802d001a005c27b801b0a5e1a9c6a4896312ce255c4b68f63138221d4690870b0e1a064c22982250016022c49583d70666209200dc001000a003401684f900d220e404a823f0002001c25f84b10c6e41bc26f83d300961a94690895517862eb465a870b037212e404381df00b9005e0028069107201cc00b4003800211340a4801b09ee02bc001852f000212fc0e184b10d4e0f9401084f9001a2e74011c3310995008600084b10d4e0f9431b84cb0f8623944b38cfb0ed61b4441c8553008212ec0ef40038002001c00c8003001a00b427c801b015e13dc22684bf096218dc2f2802109be0f4c02586a518d6024460c8d2108e611c42b0895517862eb465a8d950e1606e41338087124e077c262824f193500862f2883917c63ed42e380468007006c226883900c6000c047401b807a113200cc0010a29001e0ba8001803e004404f8011000207da002c04300da016a000c01f003600141b3802500f2358401180010076006442d84cd022e266c4d0899912ae30444b6898712ce2fbc632811b0cba13bc0d88007025e248c23292d31a0a008419983e307c22ecc04e8b3a8047008c0128079003611340188fdd004d008601080ad1665008e00d802500f2113436880570b86216c09980231be1009602a8025005600c600d81330b9a2d2442d8261099a266c4ab8c6513322fbc4d089671cb20e942d0802118bd00ae0028051089a03fc036810c804f133419080451be10096002844d00f6009c36840219406080200dc055003607b43d18021065a463c4cd895718ca39642c88a85010a2a1a010c00500be40ec06780310899006e031801b089a1b442c880250339006e204801b00b201540028d6100f2014c8ef804f004220044d8895919e21974227844d020a1b42010c00500c601a42e185d7004220e403e85e500ba08b4337816f0b7a005401584c9011101666b08079000a0d9c3f9899d1336177c2ee8957182225b46328803000e046c1298b291656452c4a0405380c601a41f88f75012e40ec8088083048d006e002801b00c601a403080590b9a1574400899d1356014c6218021004a1b4202cc00500f6016404d80530b86267203dc3f30482022a030c7210b2207ac226880d0da1006e0318069019e020403083f100f6176c87a903b0182006c281809a80032cb459480011655000e0f88002813305440014095844e000a048c1290005022e793800281131d740014007800e158a043c7c50005020e1e0800281033ba4001407d8786000a03dc3b9000501d6003887a80e70d34001406f800e067a036c3b7000501a61d7800280cb06ac001406386b2000a02fc34f0005010e0ef80430005016e028892f00b60e1a021c0510086050c13d886880bb17942dc405980060ebc088403b807607ac1a480e4800b000c05580030fda001402ac5910339014e08e83350339001600180ab000900ee0938349029d001601d8053065a0012029c03b000a04cc01d800500a605941a3814e80a7000c3f680050076014c02a8005007611340298059000a07b417f8e59068e29ec54283dd072218dc2e69005100a13b4831878513620b8c2f985fd19e234e40804059800a014c00186d11522041c017816308de1c6c15990da80ab1a8c542834715e5014e543834715e900ee01d81f6809f2a1c19a8ace808f000c7b085750786101c1508a1c8077001401d8df1007611340028321007a0044022c6d1007f000c024808d184a2ea401f800f0a063d840d9808b026900fe001808d184a01245d488391f6a1e9c66d8b991e162c8c22e8494807b008c368403b8006113400283210fda00ec45a80258b9a0b2c41c855317c6023440680250ed6031415d85f307ae04947da403b8076113400283210da2000c2f28839038a02347da880d04b2426c0ef403b889a001419082cb007320e404087630063058c368402195960cd45414005800602ac002401f8156000a00ec0e70b9e0e3c7c740198fe6304c8d2401387b63f8a002c0030fda0012008c7ed000500162d0801d002600845178011000a27bc5678af50062115c2d88f4f0aa600643088af50722179401c89ab120a) (ReplayFast.packedGroup 4 0x1a007c007003217342ae8c6d20ce26fc4de89c50e821cfc49b88cb1822243c7b1885f05be01345d084bd118e1b2c1018579111e036c07680710331003602f8a912076058a002c00700021134308800b0006141425f84b10c6e1794002800f09f200b400683d70cd20f8c1f0806b12c626f46c985210a362afc34486a7037214bc02f8316801f000400384bf0bca001427c802d001a3e0c03589bc80170004003800f0a5e000c28284cb068612c425f8965089a18440a483dd0722002c27b84a7016223844718c1111da24244df8c231aea004c2d18028801700040038019099612c425f80030a0a003c2978d3b0d4e05241ee83910c6e01fc00585cd1ebe065483189b70f0a17f442f82a68017000400384bf000614140a4800b089a003c29784cb068612c44b286a70c220f741c88637005e0f4c00a872103ce170c0ca802120c50056003929d1fe1003e00080070006005c19684f70a0a052400584bf096207b42658015089a18441ee83910bca003c00d84df0d4a076c00e85c3032a00864fe878502b6148200ec5e500ba16f452183ac803700042a980570dda170c0ef81950e9a0b1c67440178002017c25f84b1000607b42658015089a18442828149001600bc0258099002e006c2e181df032a1d3403282c70ed61e143c3821903c6))) (q (ReplayFast.packedGroup 3 0x33d2004c019000e18dc353855d0b9a003c03f834312ca34ec00a8013036204bc0eb82451116248c01b85fd137e26f44658c11121e12f422880a300ea00246ac84c6802b00640038d3b0c6e0f8c0ae8245048626c44db81b1123a33c446583a502be02e408c858f014604f403a400f8c8a1e144df89bd19e2243c6398680801b0004002844d0016000c25f87a30002001c0f684cb06ce141425886370aba1734368800d09ee0cb4334800f0bfa17ec00a81db0f0e072c15d881d0cae26fc49b88e30619005600380190b9a004c2ae824300ee0914463812103ca3f6c01989b1136e114c49b885f0af2036c0cc401394ce) (q (ReplayFast.packedGroup 1 0x4400080070032002c1b380030a0a12fc258863709960014006852f0d4e34ec4b283430aba173403f800f00120f7c0e18013036204bc12280370192) (ReplayFast.packedGroup 0 0xf8003000200440c24003803e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466980 : (runProg 6 (evenMask 217) (s2466980,get4 s2466980 0) p2466980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h42 h44 h58 h59 h61 h63 h64 h76 h107 h122 h127
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466980 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,Z3936,Z973,Z973⟩,(R Z1583 u127 127),(R u107 Z2409 107)⟩,⟨⟨(R u71 Z312 71),Z3410,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),(R Z4023 u76 76),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u107 Z1777 107),(R Z2615 u59 59)⟩,⟨⟨Z625,Z3611,Z625,Z625⟩,⟨Z1327,Z4105,Z1327,Z1327⟩,(R u70 Z1947 70),Z2704⟩,⟨⟨(R u1 Z808 1),Z3826,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1002,Z3956,Z1002,Z1002⟩,Z1625,Z2469⟩,⟨⟨(R u1 Z383 1),Z3491,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1156 71),Z4042,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1829,Z2648⟩,⟨⟨(R u70 Z668 70),Z3658,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1375,Z4142,Z1375,Z1375⟩,(R u71 Z1988 71),Z2753⟩,⟨⟨Z868,Z3862,Z868,Z868⟩,Z1494,Z2280,(R Z2858 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z3314 u127 127),Z141,Z141⟩,⟨Z1045,(R Z3979 u76 76),Z1045,Z1045⟩,(R u1 Z1655 1),(R u57 Z2502 57)⟩,⟨⟨(R Z472 u106 106),Z3524,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1196,Z4061,Z1196,Z1196⟩,Z1866,Z2664⟩,⟨⟨(R u7 Z706 7),Z3735,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1391,Z4162,Z1391,Z1391⟩,Z2033,Z2771⟩,⟨⟨Z905,Z3884,Z905,Z905⟩,Z1518,(R (R Z2328 u105 105) u125 125),Z2894⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3341,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1077 6),Z4002,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1725,(R Z2565 u58 58)⟩,⟨⟨Z580,Z3574,Z580,Z580⟩,⟨(R u57 Z1232 57),Z4083,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1909 6),Z2686⟩,⟨⟨Z755,Z3784,Z755,Z755⟩,(R Z1424 u76 76),(R u57 (R u42 Z2074 42) 57),Z2800⟩,⟨⟨Z937,Z3915,Z937,Z937⟩,(R u63 Z1543 63),Z2357,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3183 u58 58) u61 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z977,(R Z3944 u76 76),Z977,Z977⟩,Z1587,(R u107 Z2415 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3434,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1127 7),(R Z4027 u76 76),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1784,(R Z2620 u59 59)⟩,⟨⟨(R u6 Z638 6),Z3616,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1345 u59 59),Z4109,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1952,Z2713⟩,⟨⟨(R u65 Z824 65),Z3830,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1480 u89 89) u125 125),(R u44 (R u42 Z2235 42) 44),Z2829⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3302,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1013,Z3965,Z1013,Z1013⟩,Z1630,Z2476⟩,⟨⟨(R u65 Z396 65),Z3500,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1170,Z4046,Z1170,Z1170⟩,Z1837,Z2652⟩,⟨⟨(R u70 Z677 70),Z3668,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1379,Z4147,Z1379,Z1379⟩,(R u71 Z1997 71),Z2757⟩,⟨⟨Z878,Z3868,Z878,Z878⟩,Z1500,(R Z2297 u61 61),Z2865⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3319,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1054 u69 69),Z3983,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1673 65),Z2511⟩,⟨⟨Z480,Z3551,Z480,Z480⟩,⟨Z1204,Z4068,Z1204,Z1204⟩,Z1880,Z2674⟩,⟨⟨(R u71 Z721 71),Z3756,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1395,Z2043,Z2781⟩,⟨⟨Z913,(R Z3903 u76 76),Z913,Z913⟩,Z1523,Z2333,Z2900⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3373,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1093 70),Z4007,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1743 u106 106),Z2579⟩,⟨⟨Z596,Z3581,Z596,Z596⟩,⟨Z1269,Z4087,Z1269,Z1269⟩,(R u6 Z1918 6),Z2690⟩,⟨⟨Z763,Z3792,Z763,Z763⟩,Z1429,(R u44 (R u42 Z2121 42) 44),Z2805⟩,⟨⟨Z947,Z3924,Z947,Z947⟩,(R u63 Z1550 63),Z2365,(R u122 (R u121 Z2977 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 Z3201 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,Z3948,Z988,Z988⟩,(R Z1609 u64 64),Z2435⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3456,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1142 71),Z4032,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1799,Z2639⟩,⟨⟨(R u6 Z648 6),Z3623,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1354,Z4133,Z1354,Z1354⟩,(R u7 Z1967 7),Z2729⟩,⟨⟨Z847,Z3839,Z847,Z847⟩,Z1485,(R u44 (R u42 Z2239 42) 44),Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3306,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1027 u5 5),Z3969,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,Z2485⟩,⟨⟨Z421,Z3509,Z421,Z421⟩,⟨Z1181,Z4051,Z1181,Z1181⟩,Z1848,Z2656⟩,⟨⟨(R u7 Z691 7),Z3696,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1383,Z4151,Z1383,Z1383⟩,(R u71 Z2003 71),Z2761⟩,⟨⟨Z894,Z3876,Z894,Z894⟩,Z1509,Z2304,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3325,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1063 6),Z3987,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1696,Z2547⟩,⟨⟨(R u107 Z516 107),Z3559,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1213,Z4072,Z1213,Z1213⟩,Z1886,Z2678⟩,⟨⟨(R u71 Z729 71),Z3763,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1405,Z2051,Z2786⟩,⟨⟨Z924,Z3907,Z924,Z924⟩,Z1530,Z2337,Z2907⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3380,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1100 70),Z4011,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,(R u122 Z2584 122)⟩,⟨⟨Z609,Z3595,Z609,Z609⟩,⟨(R Z1291 u58 58),Z4094,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1924 6),Z2694⟩,⟨⟨(R Z786 u76 76),Z3806,(R Z786 u76 76),(R Z786 u76 76)⟩,(R Z1450 u61 61),(R u44 (R u42 Z2128 42) 44),(R u63 Z2811 63)⟩,⟨⟨Z953,Z3928,Z953,Z953⟩,Z1561,(R Z2381 u106 106),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z3231 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z3952,Z998,Z998⟩,(R Z1613 u64 64),(R Z2459 u64 64)⟩,⟨⟨(R u1 Z370 1),Z3472,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1150 71),Z4036,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u44 Z1814 44),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z656,Z3642,Z656,Z656⟩,⟨(R (R Z1371 u89 89) u123 123),Z4137,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1974 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z858,Z3858,Z858,Z858⟩,Z1490,(R u44 Z2243 44),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3310,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1037,Z3973,Z1037,Z1037⟩,(R u1 Z1644 1),(R u57 Z2493 57)⟩,⟨⟨(R u42 Z434 42),Z3517,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1189,Z4057,Z1189,Z1189⟩,Z1852,Z2660⟩,⟨⟨(R u7 Z700 7),Z3713,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1387,Z4156,Z1387,Z1387⟩,Z2019,Z2766⟩,⟨⟨Z898,Z3880,Z898,Z898⟩,Z1513,(R (R Z2323 u105 105) u125 125),Z2888⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3333,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1071 6),Z3997,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u42 Z1710 42),Z2554⟩,⟨⟨(R u44 Z534 44),Z3568,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1225 57),Z4077,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1895,Z2682⟩,⟨⟨Z739,Z3778,Z739,Z739⟩,Z1412,Z2061,Z2791⟩,⟨⟨Z929,Z3911,Z929,Z929⟩,Z1535,(R u42 Z2342 42),Z2911⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3386,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1110,(R Z4017 u76 76),Z1110,Z1110⟩,(R Z1771 u43 43),Z2595⟩,⟨⟨Z616,Z3603,Z616,Z616⟩,⟨(R Z1295 u58 58),Z4098,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),Z2699⟩,⟨⟨(R u1 Z798 1),Z3820,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1454 u61 61),(R (R u42 Z2142 42) u58 58),(R u63 Z2815 63)⟩,⟨⟨Z964,Z3932,Z964,Z964⟩,Z1566,(R u63 Z2392 63),(R u122 Z3093 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z974,Z3939,Z974,Z974⟩,(R Z1584 u127 127),Z2410⟩,⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),(R Z4024 u76 76),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1778,(R Z2616 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3613,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1333,Z4106,Z1333,Z1333⟩,(R u70 Z1949 70),Z2706⟩,⟨⟨(R u1 Z809 1),Z3827,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R u107 Z2221 107) u108 108) u123 123),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1003,Z3961,Z1003,Z1003⟩,Z1627,Z2470⟩,⟨⟨(R u1 Z385 1),Z3495,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1158,Z4043,Z1158,Z1158⟩,Z1831,Z2649⟩,⟨⟨(R u70 Z673 70),Z3661,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1376,Z4143,Z1376,Z1376⟩,(R u71 Z1991 71),Z2754⟩,⟨⟨Z872,Z3863,Z872,Z872⟩,Z1496,Z2283,Z2859⟩⟩,⟨⟨⟨Z161,(R Z3315 u127 127),Z161,Z161⟩,⟨Z1048,(R Z3980 u76 76),Z1048,Z1048⟩,(R u1 Z1659 1),(R u57 Z2503 57)⟩,⟨⟨(R (R Z473 u76 76) u106 106),Z3545,(R (R Z473 u76 76) u106 106),(R (R Z473 u76 76) u106 106)⟩,⟨Z1198,Z4063,Z1198,Z1198⟩,Z1869,Z2665⟩,⟨⟨(R u71 Z714 71),Z3737,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1392,Z4163,Z1392,Z1392⟩,Z2034,Z2776⟩,⟨⟨Z907,Z3885,Z907,Z907⟩,Z1519,Z2329,Z2895⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3352,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1086 70),Z4003,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,(R Z2566 u58 58)⟩,⟨⟨Z584,Z3575,Z584,Z584⟩,⟨(R u57 Z1234 57),Z4084,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1912 6),Z2687⟩,⟨⟨Z758,Z3786,Z758,Z758⟩,(R Z1425 u76 76),(R u57 Z2081 57),Z2801⟩,⟨⟨Z939,Z3916,Z939,Z939⟩,(R u63 Z1544 63),Z2358,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3184 u58 58) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z978,Z3945,Z978,Z978⟩,Z1589,(R u107 Z2419 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3441,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1129 7),(R Z4028 u76 76),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u107 Z1786 107),Z2626⟩,⟨⟨(R u6 Z641 6),Z3617,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1346 u59 59),Z4110,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1958,(R Z2721 u61 61)⟩,⟨⟨(R u65 Z830 65),Z3833,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1481,(R u44 (R u42 Z2236 42) 44),Z2833⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3303,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1019,Z3966,Z1019,Z1019⟩,Z1634,(R Z2482 u108 108)⟩,⟨⟨(R u65 Z399 65),Z3501,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1172,Z4048,Z1172,Z1172⟩,Z1841,Z2653⟩,⟨⟨(R u70 Z679 70),Z3670,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1380,Z4148,Z1380,Z1380⟩,(R u71 Z1999 71),Z2758⟩,⟨⟨Z882,Z3873,Z882,Z882⟩,Z1502,(R Z2299 u61 61),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3320,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1055 u69 69),Z3984,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1679 65),Z2541⟩,⟨⟨(R Z496 u43 43),Z3553,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1207,Z4069,Z1207,Z1207⟩,Z1881,Z2675⟩,⟨⟨(R u71 Z723 71),Z3757,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1400,Z2045,Z2782⟩,⟨⟨Z916,(R Z3904 u76 76),Z916,Z916⟩,Z1525,(R u42 Z2334 42),Z2901⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3375,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1095 70),Z4008,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1744 u106 106),(R u122 Z2581 122)⟩,⟨⟨Z599,Z3589,Z599,Z599⟩,⟨Z1271,Z4088,Z1271,Z1271⟩,(R u6 Z1920 6),Z2691⟩,⟨⟨Z769,Z3801,Z769,Z769⟩,Z1430,(R u42 Z2122 42),Z2806⟩,⟨⟨Z949,Z3925,Z949,Z949⟩,(R u63 Z1552 63),Z2369,(R u122 (R u121 Z2979 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 Z3202 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z991,Z3949,Z991,Z991⟩,(R Z1610 u64 64),Z2437⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3458,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1144 71),Z4033,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1800,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3632,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1356,Z4134,Z1356,Z1356⟩,(R u7 Z1968 7),Z2736⟩,⟨⟨Z849,Z3840,Z849,Z849⟩,Z1486,(R u44 Z2240 44),Z2839⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3307,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z3970,Z1032,Z1032⟩,Z1638,(R Z2486 u108 108)⟩,⟨⟨Z424,Z3510,Z424,Z424⟩,⟨Z1184,Z4054,Z1184,Z1184⟩,(R Z1849 u108 108),Z2657⟩,⟨⟨(R u7 Z694 7),Z3707,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1384,Z4153,Z1384,Z1384⟩,(R u71 Z2004 71),Z2762⟩,⟨⟨Z895,Z3877,Z895,Z895⟩,Z1510,Z2306,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3327,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1065 6),Z3989,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u42 Z1701 42),Z2548⟩,⟨⟨(R u107 Z519 107),Z3563,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1215,Z4073,Z1215,Z1215⟩,Z1889,Z2679⟩,⟨⟨(R u71 Z730 71),Z3765,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1406,Z2054,Z2787⟩,⟨⟨Z925,Z3908,Z925,Z925⟩,Z1532,Z2339,Z2908⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3382,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1102 70),Z4012,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1752,Z2586⟩,⟨⟨Z610,Z3596,Z610,Z610⟩,⟨(R Z1292 u58 58),Z4095,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1925 6),Z2695⟩,⟨⟨(R Z787 u76 76),Z3810,(R Z787 u76 76),(R Z787 u76 76)⟩,(R Z1451 u61 61),(R u44 (R u42 Z2130 42) 44),Z2812⟩,⟨⟨Z955,Z3929,Z955,Z955⟩,Z1562,Z2382,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z3953,Z999,Z999⟩,Z1615,Z2463⟩,⟨⟨(R u1 Z373 1),Z3473,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1152 71),Z4039,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1822,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z661 70),Z3644,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4138,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1976 7),(R Z2750 u125 125)⟩,⟨⟨Z860,Z3859,Z860,Z860⟩,Z1491,(R u44 (R Z2248 u43 43) 44),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3311 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1039,Z3974,Z1039,Z1039⟩,(R u1 Z1647 1),(R u57 Z2496 57)⟩,⟨⟨(R u42 Z437 42),Z3519,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1191,Z4058,Z1191,Z1191⟩,Z1857,Z2661⟩,⟨⟨(R u7 Z701 7),Z3725,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1388,Z4158,Z1388,Z1388⟩,Z2023,Z2767⟩,⟨⟨Z900,Z3881,Z900,Z900⟩,Z1514,(R Z2324 u105 105),Z2889⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3335,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1073 6),Z3999,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1716,Z2560⟩,⟨⟨(R u44 Z540 44),Z3569,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1226 57),Z4078,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1900 u69 69),Z2683⟩,⟨⟨Z745,Z3780,Z745,Z745⟩,Z1414,Z2062,Z2792⟩,⟨⟨Z931,Z3912,Z931,Z931⟩,Z1537,Z2345,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3388,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1113 7),(R Z4018 u76 76),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1773,Z2601⟩,⟨⟨Z618,Z3606,Z618,Z618⟩,⟨(R u122 Z1313 122),Z4099,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u70 Z1941 70),Z2700⟩,⟨⟨(R u1 Z802 1),Z3823,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1457,(R u107 Z2214 107),(R u63 Z2817 63)⟩,⟨⟨Z966,Z3933,Z966,Z966⟩,Z1571,(R u63 Z2396 63),(R (R Z3103 u108 108) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z975,Z3941,Z975,Z975⟩,(R Z1585 u127 127),Z2412⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3427,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1124 7),(R Z4025 u76 76),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u107 Z1780 107),(R Z2618 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3614,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1336,Z4107,Z1336,Z1336⟩,(R u70 Z1950 70),Z2707⟩,⟨⟨(R u1 Z811 1),Z3828,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1478 u125 125),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1004,Z3963,Z1004,Z1004⟩,Z1628,Z2471⟩,⟨⟨(R u1 Z386 1),Z3496,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1163,Z4044,Z1163,Z1163⟩,Z1832,Z2650⟩,⟨⟨(R u70 Z674 70),Z3663,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1377,Z4144,Z1377,Z1377⟩,(R u71 Z1993 71),Z2755⟩,⟨⟨Z873,Z3864,Z873,Z873⟩,Z1497,Z2287,Z2860⟩⟩,⟨⟨⟨Z163,Z3317,Z163,Z163⟩,⟨(R Z1051 u69 69),Z3981,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1661,(R u57 Z2505 57)⟩,⟨⟨Z474,Z3546,Z474,Z474⟩,⟨Z1200,Z4064,Z1200,Z1200⟩,(R Z1874 u5 5),Z2666⟩,⟨⟨(R u71 Z717 71),Z3739,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1393,Z4165,Z1393,Z1393⟩,Z2038,Z2777⟩,⟨⟨Z909,Z3886,Z909,Z909⟩,Z1520,(R u42 Z2330 42),Z2896⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3353,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1089 70),Z4004,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1741 u106 106),(R Z2567 u58 58)⟩,⟨⟨Z586,Z3577,Z586,Z586⟩,⟨(R u57 Z1235 57),Z4085,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1914 6),Z2688⟩,⟨⟨Z760,Z3787,Z760,Z760⟩,(R Z1427 u76 76),(R u57 Z2083 57),Z2802⟩,⟨⟨Z942,Z3921,Z942,Z942⟩,(R u63 Z1547 63),Z2359,(R u122 (R u121 Z2974 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 Z3196 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,Z3946,Z984,Z984⟩,Z1598,(R u107 Z2421 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3443,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1130 7),(R Z4029 u76 76),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u107 Z1789 107),Z2627⟩,⟨⟨(R u6 Z642 6),Z3619,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1347 u59 59),Z4111,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1962 7),(R Z2722 u61 61)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3835,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1482,(R u44 (R u42 Z2237 42) 44),Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3304,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1022,Z3967,Z1022,Z1022⟩,Z1635,(R Z2483 u108 108)⟩,⟨⟨(R u65 Z405 65),Z3505,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1176,Z4049,Z1176,Z1176⟩,(R Z1846 u108 108),Z2654⟩,⟨⟨Z686,Z3689,Z686,Z686⟩,⟨Z1381,Z4149,Z1381,Z1381⟩,(R u71 Z2000 71),Z2759⟩,⟨⟨Z884,Z3874,Z884,Z884⟩,Z1505,(R Z2301 u61 61),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3321,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1057,Z3985,Z1057,Z1057⟩,(R (R Z1687 u105 105) u113 113),Z2542⟩,⟨⟨Z512,Z3555,Z512,Z512⟩,⟨Z1210,Z4070,Z1210,Z1210⟩,Z1883,Z2676⟩,⟨⟨(R u71 Z726 71),Z3759,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1402,Z2048,Z2783⟩,⟨⟨Z919,Z3905,Z919,Z919⟩,Z1528,(R u42 Z2335 42),Z2903⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3376,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1097 70),Z4009,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1745 u106 106),(R u122 Z2582 122)⟩,⟨⟨(R Z601 u5 5),Z3591,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,Z4090,Z1274,Z1274⟩,(R u6 Z1921 6),Z2692⟩,⟨⟨Z775,Z3803,Z775,Z775⟩,Z1439,(R u42 Z2124 42),Z2807⟩,⟨⟨Z951,Z3926,Z951,Z951⟩,(R u63 Z1553 63),Z2371,(R u122 (R u121 Z2981 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 Z3203 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,Z3950,Z992,Z992⟩,(R Z1611 u64 64),(R u44 Z2440 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3469,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1146 71),Z4034,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u44 Z1804 44),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3633,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1365,Z4135,Z1365,Z1365⟩,(R u7 Z1971 7),Z2742⟩,⟨⟨Z854,Z3841,Z854,Z854⟩,Z1487,(R u44 Z2241 44),Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3308,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1034,Z3971,Z1034,Z1034⟩,Z1639,(R Z2487 u108 108)⟩,⟨⟨(R u42 Z431 42),Z3512,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨Z1186,Z4055,Z1186,Z1186⟩,(R Z1850 u108 108),Z2658⟩,⟨⟨(R u7 Z695 7),Z3708,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1385,Z4154,Z1385,Z1385⟩,Z2005,Z2764⟩,⟨⟨Z896,Z3878,Z896,Z896⟩,Z1511,Z2311,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3328,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1067 6),Z3991,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1705,Z2551⟩,⟨⟨(R Z521 u76 76),Z3564,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R u57 Z1220 57),Z4074,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1890,Z2680⟩,⟨⟨(R u71 Z732 71),Z3775,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1408,Z2059,Z2788⟩,⟨⟨Z926,Z3909,Z926,Z926⟩,Z1533,(R u42 Z2340 42),Z2909⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3384,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1103 70),(R Z4015 u76 76),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1758,(R Z2590 u113 113)⟩,⟨⟨Z612,Z3598,Z612,Z612⟩,⟨(R Z1293 u58 58),Z4096,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),Z2697⟩,⟨⟨Z792,Z3816,Z792,Z792⟩,(R Z1452 u61 61),(R u44 (R u42 Z2132 42) 44),Z2813⟩,⟨⟨Z956,Z3930,Z956,Z956⟩,Z1563,(R u63 Z2385 63),(R u122 Z3089 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1000,Z3954,Z1000,Z1000⟩,Z1616,Z2464⟩,⟨⟨(R u1 Z376 1),Z3488,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1153 71),Z4040,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1826,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3645,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1373 u123 123),Z4140,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1977 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z863,Z3860,Z863,Z863⟩,Z1492,Z2276,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3312 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,Z3975,Z1041,Z1041⟩,(R u1 Z1650 1),(R u57 Z2497 57)⟩,⟨⟨(R u42 Z440 42),Z3521,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨Z1193,Z4059,Z1193,Z1193⟩,Z1858,Z2662⟩,⟨⟨(R u7 Z703 7),Z3727,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1389,Z4159,Z1389,Z1389⟩,Z2025,Z2768⟩,⟨⟨Z902,Z3882,Z902,Z902⟩,Z1516,(R (R Z2325 u105 105) u125 125),Z2890⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3337,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1074 6),Z4000,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1720,(R Z2562 u58 58)⟩,⟨⟨(R u44 Z543 44),Z3570,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1229 57),Z4081,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1901 u69 69),Z2684⟩,⟨⟨Z749,Z3782,Z749,Z749⟩,Z1416,(R u57 (R u42 Z2070 42) 57),Z2793⟩,⟨⟨Z933,Z3913,Z933,Z933⟩,(R u63 Z1538 63),(R u42 Z2346 42),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3390,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1116 7),(R Z4019 u76 76),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u107 Z1774 107),Z2607⟩,⟨⟨Z619,Z3608,Z619,Z619⟩,⟨(R Z1316 u89 89),Z4100,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1944 70),Z2701⟩,⟨⟨(R u1 Z804 1),Z3824,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1462,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2818⟩,⟨⟨Z969,Z3934,Z969,Z969⟩,Z1572,(R u63 Z2398 63),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3182 u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,(R Z3943 u76 76),Z976,Z976⟩,(R Z1586 u127 127),(R u107 Z2413 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3432,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1126 7),(R Z4026 u76 76),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u107 Z1783 107),(R Z2619 u59 59)⟩,⟨⟨Z633,Z3615,Z633,Z633⟩,⟨(R Z1344 u59 59),Z4108,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1951 70),Z2712⟩,⟨⟨(R u65 Z821 65),Z3829,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1479 u89 89) u125 125),(R u44 (R u42 Z2234 42) 44),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3301,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1009,Z3964,Z1009,Z1009⟩,Z1629,Z2475⟩,⟨⟨Z391,Z3498,Z391,Z391⟩,⟨Z1168,Z4045,Z1168,Z1168⟩,Z1835,Z2651⟩,⟨⟨(R u70 Z676 70),Z3665,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1378,Z4145,Z1378,Z1378⟩,(R u71 Z1994 71),Z2756⟩,⟨⟨Z875,Z3866,Z875,Z875⟩,Z1499,Z2291,Z2863⟩⟩,⟨⟨⟨Z164,Z3318,Z164,Z164⟩,⟨(R Z1053 u69 69),Z3982,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),(R u57 Z2506 57)⟩,⟨⟨Z477,Z3550,Z477,Z477⟩,⟨Z1202,Z4065,Z1202,Z1202⟩,(R Z1875 u5 5),Z2667⟩,⟨⟨(R u71 Z720 71),Z3752,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1394,Z2042,Z2780⟩,⟨⟨Z911,Z3901,Z911,Z911⟩,Z1522,Z2332,Z2898⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3372,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1091 70),Z4005,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1742,(R u122 Z2578 122)⟩,⟨⟨Z590,Z3579,Z590,Z590⟩,⟨Z1237,Z4086,Z1237,Z1237⟩,(R u6 Z1915 6),Z2689⟩,⟨⟨Z761,Z3789,Z761,Z761⟩,Z1428,(R u44 (R u42 Z2119 42) 44),Z2804⟩,⟨⟨Z945,Z3923,Z945,Z945⟩,(R u63 Z1549 63),Z2363,(R u122 (R u121 Z2976 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 Z3197 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,Z3947,Z986,Z986⟩,Z1608,(R Z2432 u127 127)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3446,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1139 71),(R Z4030 u76 76),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1795,Z2630⟩,⟨⟨(R u6 Z647 6),Z3620,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1348 u59 59),Z4132,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1965 7),(R Z2726 u61 61)⟩,⟨⟨Z845,Z3837,Z845,Z845⟩,Z1484,(R u44 (R u42 Z2238 42) 44),Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3305,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1025 u5 5),Z3968,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,(R Z2484 u108 108)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3506,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1178,Z4050,Z1178,Z1178⟩,(R Z1847 u108 108),Z2655⟩,⟨⟨(R u7 Z688 7),Z3690,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1382,Z4150,Z1382,Z1382⟩,(R u71 Z2002 71),Z2760⟩,⟨⟨Z892,Z3875,Z892,Z892⟩,Z1508,(R Z2302 u61 61),Z2882⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3323,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1060 6),Z3986,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1693,Z2545⟩,⟨⟨(R u107 Z513 107),Z3557,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1212,Z4071,Z1212,Z1212⟩,Z1884,Z2677⟩,⟨⟨(R u71 Z727 71),Z3762,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1403,Z2049,Z2785⟩,⟨⟨Z921,Z3906,Z921,Z921⟩,Z1529,(R u42 Z2336 42),Z2906⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3378,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1099 70),Z4010,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,Z2583⟩,⟨⟨(R Z602 u5 5),Z3593,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1277,Z4093,Z1277,Z1277⟩,(R u6 Z1923 6),Z2693⟩,⟨⟨Z781,Z3805,Z781,Z781⟩,Z1440,(R u42 Z2126 42),(R u63 Z2808 63)⟩,⟨⟨Z952,Z3927,Z952,Z952⟩,Z1555,(R Z2380 u106 106),(R u122 (R Z2998 u106 106) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3208 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,Z3951,Z995,Z995⟩,(R Z1612 u64 64),(R u44 Z2446 44)⟩,⟨⟨Z368,Z3470,Z368,Z368⟩,⟨(R u71 Z1148 71),Z4035,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1806,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z653 6),Z3635,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4136,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1973 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z856,Z3854,Z856,Z856⟩,Z1488,(R u44 Z2242 44),Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3309,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1035,Z3972,Z1035,Z1035⟩,Z1640,(R u57 Z2490 57)⟩,⟨⟨Z433,Z3515,Z433,Z433⟩,⟨Z1187,Z4056,Z1187,Z1187⟩,(R Z1851 u108 108),Z2659⟩,⟨⟨(R u7 Z697 7),Z3710,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1386,Z4155,Z1386,Z1386⟩,Z2011,Z2765⟩,⟨⟨Z897,Z3879,Z897,Z897⟩,Z1512,Z2317,Z2886⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3331,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1069 6),Z3992,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u42 Z1707 42),Z2553⟩,⟨⟨(R u44 Z531 44),Z3566,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1223 57),Z4075,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1892,Z2681⟩,⟨⟨Z735,Z3776,Z735,Z735⟩,Z1410,Z2060,Z2790⟩,⟨⟨Z928,Z3910,Z928,Z928⟩,Z1534,(R u42 Z2341 42),Z2910⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3385,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1105,(R Z4016 u76 76),Z1105,Z1105⟩,(R Z1768 u43 43),Z2594⟩,⟨⟨Z613,Z3602,Z613,Z613⟩,⟨(R Z1294 u58 58),Z4097,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),Z2698⟩,⟨⟨(R u1 Z795 1),Z3817,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1453 u61 61),(R u42 Z2135 42),(R u63 Z2814 63)⟩,⟨⟨Z962,Z3931,Z962,Z962⟩,Z1565,(R u63 Z2390 63),(R u122 Z3091 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1001,Z3955,Z1001,Z1001⟩,Z1624,Z2465⟩,⟨⟨(R u1 Z379 1),Z3489,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1155 71),Z4041,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1828,Z2647⟩,⟨⟨(R u70 Z667 70),Z3651,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4141,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1978 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z866,Z3861,Z866,Z866⟩,Z1493,Z2278,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3313 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1043,Z3976,Z1043,Z1043⟩,(R u1 Z1653 1),(R u57 Z2499 57)⟩,⟨⟨(R (R Z469 u76 76) u106 106),Z3522,(R (R Z469 u76 76) u106 106),(R (R Z469 u76 76) u106 106)⟩,⟨Z1194,Z4060,Z1194,Z1194⟩,Z1860,Z2663⟩,⟨⟨(R u7 Z704 7),Z3733,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1390,Z4160,Z1390,Z1390⟩,Z2028,Z2770⟩,⟨⟨Z903,Z3883,Z903,Z903⟩,Z1517,(R (R Z2327 u105 105) u125 125),Z2892⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3339,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1076 6),Z4001,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1722,(R Z2563 u58 58)⟩,⟨⟨Z548,Z3572,Z548,Z548⟩,⟨(R u57 Z1231 57),Z4082,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1905,Z2685⟩,⟨⟨Z751,Z3783,Z751,Z751⟩,Z1419,(R u57 (R u42 Z2072 42) 57),Z2794⟩,⟨⟨Z935,Z3914,Z935,Z935⟩,(R u63 Z1541 63),(R u42 Z2348 42),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3408,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),(R Z4020 u76 76),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1775,Z2613⟩,⟨⟨Z622,Z3610,Z622,Z622⟩,⟨Z1322,Z4104,Z1322,Z1322⟩,(R u70 Z1946 70),Z2703⟩,⟨⟨(R u1 Z806 1),Z3825,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1468,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2819⟩,⟨⟨Z972,Z3935,Z972,Z972⟩,(R Z1582 u127 127),(R Z2404 u43 43),Z3178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466980 ok2466980)
