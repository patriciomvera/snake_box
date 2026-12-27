import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2464014 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141303419363561) (lf 155655) (lf 155655)) (node (lf 93469629776035) (lf 3506547) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472861) (lf 1540278906820018198)) (node (node (lf 1302673) (lf 141304157569248) (lf 1302673) (lf 1302673)) (node (lf 32438747504683) (lf 12886007872) (lf 32438747504683) (lf 32438747504683)) (lf 97322144410151951708749891) (lf 139103053717661)) (node (node (lf 711652314142883974) (lf 3211559) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62126769446953) (lf 123155503644696) (lf 62126769446953) (lf 62126769446953)) (lf 128106595131529) (lf 59930162520133)) (node (node (lf 14832378013) (lf 3359055) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023577) (lf 119860189937736) (lf 66524816023577) (lf 66524816023577)) (lf 14966972619) (lf 1071986469458493610))) (node (node (node (lf 1089541) (lf 9445818464107209818288) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 3441023) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 104576584825608357357961242)) (node (node (lf 1319057) (lf 3482023) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 16107233392) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 69825364451415)) (node (node (lf 101715631349909) (lf 3277107) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827497287824) (lf 125355600674856) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 120410282221763) (lf 129757943210148)) (node (node (lf 86441664369572614550798358) (lf 3424599) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638710399027) (lf 14228062292) (lf 34638710399027) (lf 34638710399027)) (lf 101553901350691461298487312) (lf 132507057873101))) (node (node (node (lf 1630343) (lf 8523849851) (lf 1630343) (lf 1630343)) (node (lf 11342766243) (lf 12885991488) (lf 11342766243) (lf 11342766243)) (lf 35738356162593) (lf 68725987057755)) (node (node (lf 84672462880915) (lf 3260687) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906250925) (lf 12886089792) (lf 15906250925) (lf 15906250925)) (lf 8412670172896167501956) (lf 53332555735073)) (node (node (lf 10404224882845128286226) (lf 3522875) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638464533) (lf 15704948788) (lf 31339638464533) (lf 31339638464533)) (lf 7315529805) (lf 57731273498697)) (node (node (lf 53328528777241) (lf 3440993) (lf 53328528777241) (lf 53328528777241)) (node (lf 103366643761306) (lf 131956025983066) (lf 103366643761306) (lf 103366643761306)) (lf 5704933395) (lf 9298226494919463764140))) (node (node (node (lf 9887797121271134814212) (lf 140754468831452) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582280) (lf 16912449541) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197728417) (lf 105181121517887267174711324)) (node (node (lf 99516339658901) (lf 3424537) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 16107044881) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 123709622460577)) (node (node (lf 2214830107) (lf 3195205) (lf 2214830107) (lf 2214830107)) (node (lf 1515687) (lf 138550948364346) (lf 1515687) (lf 1515687)) (lf 5436465227) (lf 62129453998121)) (node (node (lf 8264866511433774596240) (lf 3195245) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570810925) (lf 15301853284) (lf 68723570810925) (lf 68723570810925)) (lf 1531274456545656852) (lf 1974385)))) (node (node (node (node (lf 548899) (lf 132507191877809) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 3187075) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697964) (lf 123709622493337)) (node (node (lf 1433735) (lf 3162371) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 704519) (lf 102816082665643) (lf 102816082665643)) (lf 111063963566275) (lf 9298167940976408625308)) (node (node (lf 31337759301653) (lf 3424553) (lf 31337759301653) (lf 31337759301653)) (node (lf 97318524526761) (lf 131951596797976) (lf 97318524526761) (lf 97318524526761)) (lf 8560226109437932765320) (lf 57731139018789)) (node (node (lf 8117414157133615939732) (lf 3211601) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953526453) (lf 15705112648) (lf 12953526453) (lf 12953526453)) (lf 16040845519) (lf 68727060930661))) (node (node (node (lf 565253) (lf 1007699) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 139269) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405471) (lf 122610379350219)) (node (node (lf 1543675923) (lf 3178761) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 16912539772) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 69825364418639)) (node (node (lf 6789122479188201341064) (lf 3473717) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 11275272232) (lf 3959840803) (lf 3959840803)) (lf 129206509461699) (lf 61029942616163)) (node (node (lf 14966595743) (lf 3391835) (lf 14966595743) (lf 14966595743)) (node (lf 94905178124558541550665770) (lf 15033172054) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 132506252353743) (lf 130307900350637))) (node (node (node (lf 79791760605864921497911300) (lf 8523833403) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 704517) (lf 1384489) (lf 1384489)) (lf 11806208975238779502624) (lf 51133398294557)) (node (node (lf 29139004497941) (lf 3195157) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 14228267092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56629748359235) (lf 1585320401457250336)) (node (node (lf 120407194837147) (lf 3309887) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464594523139899412) (lf 12080627764) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432139) (lf 62129454243881)) (node (node (lf 87046200935750735069642768) (lf 3228003) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738222026797) (lf 125359358771296) (lf 35738222026797) (lf 35738222026797)) (lf 6107586627) (lf 62129856897071))) (node (node (node (lf 1417373) (lf 1153060608667254972) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 139271) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545760) (lf 123709890977949)) (node (node (lf 6641530511650192507012) (lf 3244315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 16912449553) (lf 12819226795) (lf 12819226795)) (lf 57729796874309) (lf 9445746397716005191840)) (node (node (lf 2214830101) (lf 3227975) (lf 2214830101) (lf 2214830101)) (node (lf 1564823) (lf 12885606464) (lf 1564823) (lf 1564823)) (lf 5302214727) (lf 132506789388457)) (node (node (lf 1335331) (lf 3285391) (lf 1335331) (lf 1335331)) (node (lf 106115557187757) (lf 16912449638) (lf 106115557187757) (lf 106115557187757)) (lf 121510330671253) (lf 62129722695761)))) (node (node (node (node (lf 1597573) (lf 141303419347153) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 3416479) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808193998979228) (lf 123159866671256)) (node (node (lf 1695919) (lf 3227907) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 15033491552) (lf 129205167038635) (lf 129205167038635)) (lf 55530236715075) (lf 69825498701915)) (node (node (lf 10330320810210796666888) (lf 3195179) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132504104607919) (lf 98967321215016) (lf 132504104607919) (lf 132504104607919)) (lf 1663051) (lf 13134550210374361710628)) (node (node (lf 4228128799) (lf 3375445) (lf 4228128799) (lf 4228128799)) (node (lf 12953526425) (lf 13422805064) (lf 12953526425) (lf 12953526425)) (lf 62127843434569) (lf 68727060930605))) (node (node (node (lf 1613957) (lf 679987) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 10201636888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819325087) (lf 122060556427466)) (node (node (lf 1812127763) (lf 3195149) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 10201735192) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 123710025195727)) (node (node (lf 7969822190145161576584) (lf 3211577) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286643) (lf 105565196386356) (lf 33538930286643) (lf 33538930286643)) (lf 1053955576194228418) (lf 13208364209916567371846)) (node (node (lf 12819095703) (lf 3195229) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124557991190806554) (lf 16107044950) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 132506252353737) (lf 132507057823949))) (node (node (node (lf 7379454313395251101828) (lf 1711436586065690716) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31339370061861) (lf 15301910628) (lf 31339370061861) (lf 31339370061861)) (lf 106115691421857) (lf 68725987057749)) (node (node (lf 83417800140907063963435012) (lf 3326229) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 14630920282) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 123710025179345)) (node (node (lf 102815008776339) (lf 3440961) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 12482953274) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 66528037642341)) (node (node (lf 106113677910169) (lf 3457381) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860085) (lf 15033368672) (lf 68723570860085) (lf 68723570860085)) (lf 51132995625029) (lf 69826438291503))) (node (node (node (lf 253969) (lf 1720444884832075838) (lf 253969) (lf 253969)) (node (lf 128105521225897) (lf 10201653272) (lf 128105521225897) (lf 128105521225897)) (lf 1597507) (lf 139103053766861)) (node (node (lf 47830433718291) (lf 3178785) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 92369177608216) (lf 16040583343) (lf 16040583343)) (lf 12101532526851584983048) (lf 6913040483)) (node (node (lf 6241361941) (lf 3424585) (lf 6241361941) (lf 6241361941)) (node (lf 35737953542185) (lf 12885737536) (lf 35737953542185) (lf 35737953542185)) (lf 7449731143) (lf 131957033566376)) (node (node (lf 2886000675) (lf 3408241) (lf 2886000675) (lf 2886000675)) (node (lf 103916399665309) (lf 16913350780) (lf 103916399665309) (lf 103916399665309)) (lf 118761551593620) (lf 13577312605488510992432)))) (node (node (node (node (lf 1335443) (lf 141303419314353) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 3539325) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956091) (lf 52233044189211)) (node (node (lf 270353) (lf 3326211) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 1106022) (lf 129205167022243) (lf 129205167022243)) (lf 46734412161093) (lf 53332690001951)) (node (node (lf 10330428900450345582600) (lf 3178801) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132504104607913) (lf 116559507521576) (lf 132504104607913) (lf 132504104607913)) (lf 1486237360290627659) (lf 130307766132901)) (node (node (lf 6375596059) (lf 3490133) (lf 6375596059) (lf 6375596059)) (node (lf 101716973658265) (lf 125358553464916) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192781) (lf 13429788193594314162220))) (node (node (node (lf 581639) (lf 991288) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 12080685108) (lf 56628003266595) (lf 56628003266595)) (lf 35738356260913) (lf 122060489179290)) (node (node (lf 5570256915) (lf 3326221) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 12080783412) (lf 12684992683) (lf 12684992683)) (lf 7822338331541218279556) (lf 123160269275294)) (node (node (lf 50031738724379) (lf 3359035) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834773) (lf 119858847760436) (lf 33538661834773) (lf 33538661834773)) (lf 6241755211) (lf 13208364209366475784230)) (node (node (lf 1318945) (lf 3318163) (lf 1318945) (lf 1318945)) (node (lf 105015911211163) (lf 123159932829786) (lf 105015911211163) (lf 105015911211163)) (lf 8855446076609772716176) (lf 139104127590605))) (node (node (node (lf 368645) (lf 1711436585126035516) (lf 368645) (lf 368645)) (node (lf 57728186064937) (lf 16107044869) (lf 57728186064937) (lf 57728186064937)) (lf 106115691323553) (lf 68725718556749)) (node (node (lf 117108257235091) (lf 3277079) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 15302008932) (lf 7449468971) (lf 7449468971)) (lf 113812943986883) (lf 123710025113761)) (node (node (lf 837756402579759250) (lf 3391811) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366241058964) (lf 12483084346) (lf 103366241058964) (lf 103366241058964)) (lf 15906480325) (lf 66527500738601)) (node (node (lf 123705863938201) (lf 3424615) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738221977629) (lf 15705342052) (lf 35738221977629) (lf 35738221977629)) (lf 1531274456545771588) (lf 131957436268750))) (node (node (node (lf 385055) (lf 141304224686305) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 12080701492) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033746499) (lf 123709890928797)) (node (node (lf 10256777031044682629126) (lf 3178789) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 62125695688745) (lf 109961363914776) (lf 62125695688745) (lf 62125695688745)) (lf 128106595147973) (lf 6913024035)) (node (node (lf 12684861595) (lf 3195211) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119913) (lf 138551351017536) (lf 66524279119913) (lf 66524279119913)) (lf 14027448519) (lf 130307900137643)) (node (node (lf 6644129827) (lf 3359091) (lf 6644129827) (lf 6644129827)) (node (lf 106115557138605) (lf 16107159664) (lf 106115557138605) (lf 106115557138605)) (lf 52232641372183) (lf 132507192107241))))) (node (node (node (node (node (lf 286727) (lf 132507192074449) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 3539315) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 1540282755446259734)) (node (node (lf 1433745) (lf 141304157569216) (lf 1433745) (lf 1433745)) (node (lf 32438613270563) (lf 13422362631) (lf 32438613270563) (lf 32438613270563)) (lf 13356277955) (lf 8265136760400524181660)) (node (node (lf 1253401) (lf 3227943) (lf 1253401) (lf 1253401)) (node (lf 91880723694654925561987088) (lf 125354526933016) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107668971721) (lf 59930162520101)) (node (node (lf 12684861589) (lf 3457359) (lf 12684861589) (lf 12684861589)) (node (lf 66524279021593) (lf 123158724870216) (lf 66524279021593) (lf 66524279021593)) (lf 16040714443) (lf 129758144315562))) (node (node (node (lf 73733) (lf 9445818464106941382832) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 3473791) (lf 99517413531813) (lf 99517413531813)) (lf 11732417495893935505438) (lf 104576584825608357357895706)) (node (node (lf 1450129) (lf 3514795) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 983047) (lf 3288703019) (lf 3288703019)) (lf 97926681079912863791333380) (lf 52232909938719)) (node (node (lf 119307817394325) (lf 3375413) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959857203) (lf 11275124776) (lf 3959857203) (lf 3959857203)) (lf 129206375243971) (lf 127558718357668)) (node (node (lf 10805829787) (lf 3473751) (lf 10805829787) (lf 10805829787)) (node (lf 34638710399003) (lf 138552693194836) (lf 34638710399003) (lf 34638710399003)) (lf 114912858317001) (lf 132507057873069))) (node (node (node (lf 1122313) (lf 8389615707) (lf 1122313) (lf 1122313)) (node (lf 11745435815) (lf 13422862408) (lf 11745435815) (lf 11745435815)) (lf 35738222010401) (lf 53332555816989)) (node (node (lf 1220629) (lf 3293455) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 13422362641) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 1585320401457348688)) (node (node (lf 10404368998033204142098) (lf 3277117) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 131953475846196) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755205) (lf 57731273498665)) (node (node (lf 53330676293661) (lf 3490145) (lf 53330676293661) (lf 53330676293661)) (node (lf 104466155389082) (lf 14630715482) (lf 104466155389082) (lf 104466155389082)) (lf 6107619411) (lf 9298240007367613317292))) (node (node (node (lf 1286289) (lf 140754468831420) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678565896) (lf 16912523388) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115288670369) (lf 123709890978005)) (node (node (lf 117108525703317) (lf 3490073) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 16107315312) (lf 12819243183) (lf 12819243183)) (lf 44535120453701) (lf 141302345441441)) (node (node (lf 1946378261) (lf 3227973) (lf 1946378261) (lf 1946378261)) (node (lf 1515671) (lf 12483280954) (lf 1515671) (lf 1515671)) (lf 5436465223) (lf 66527500509225)) (node (node (lf 8265006124671624773776) (lf 3309933) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570810909) (lf 1917030) (lf 68723570810909) (lf 68723570810909)) (lf 121510599237829) (lf 62129856946281)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419347177) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 3219847) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697948) (lf 119311307448473)) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 1106006) (lf 129204361732267) (lf 129204361732267)) (lf 1613893) (lf 1826911)) (node (node (lf 18143619768329) (lf 3457321) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783085) (lf 10201530392) (lf 106114751783085) (lf 106114751783085)) (lf 8560262138234951729288) (lf 59930162274341)) (node (node (lf 1302559) (lf 3244369) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 131954818023496) (lf 12416622761) (lf 12416622761)) (lf 8781650092566125297862) (lf 62129722662989))) (node (node (node (lf 1122437) (lf 1007667) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 1187845) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12953575599) (lf 122610379350171)) (node (node (lf 1812111379) (lf 3211529) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 1032199) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 69825364418591)) (node (node (lf 7969714099905612644488) (lf 3506485) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840787) (lf 138549740404776) (lf 3959840787) (lf 3959840787)) (lf 129207314800843) (lf 57731273482311)) (node (node (lf 10671579287) (lf 3440987) (lf 10671579287) (lf 10671579287)) (node (lf 94905178124558541550665754) (lf 15301640278) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123709085556937) (lf 139104127639757))) (node (node (node (lf 110512261243017) (lf 8255135803) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663461) (lf 1089622) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238511067168) (lf 68725718605901)) (node (node (lf 46731190542357) (lf 3227925) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 704529) (lf 1433647) (lf 1433647)) (lf 47834058006599) (lf 1585320401323032608)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608667668) (lf 105565599039546) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13758980293) (lf 66527500755017)) (node (node (lf 87046201075363972919820304) (lf 3375461) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 68723839311931) (lf 15033221216) (lf 68723839311931) (lf 68723839311931)) (lf 6107586579) (lf 69826572574799))) (node (node (node (lf 1679517) (lf 69827243532351) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 1187847) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595480224) (lf 121510733455565)) (node (node (lf 7822122132367603810436) (lf 3277083) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 16912621692) (lf 16040452267) (lf 16040452267)) (lf 12101532530700077023300) (lf 9445746397716005126304)) (node (node (lf 4093911069) (lf 3342663) (lf 4093911069) (lf 4093911069)) (node (lf 1368215) (lf 119859653066816) (lf 1368215) (lf 1368215)) (lf 6375989323) (lf 128108474212521)) (node (node (lf 2617548835) (lf 3309935) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187741) (lf 1032294) (lf 106115557187741) (lf 106115557187741)) (lf 120960776315076) (lf 62129722695729)))) (node (node (node (node (lf 1204359) (lf 141303419347121) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 3441021) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 119311240331416)) (node (node (lf 927837191354318982) (lf 3260675) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 15301640199) (lf 102816082649251) (lf 102816082649251)) (lf 46734412128323) (lf 53332690034719)) (node (node (lf 10330428900450345598996) (lf 3244331) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751766697) (lf 102265856147496) (lf 106114751766697) (lf 106114751766697)) (lf 50032947060803) (lf 13134568224772871192612)) (node (node (lf 6375612447) (lf 3391829) (lf 6375612447) (lf 6375612447)) (node (lf 12416524441) (lf 14227783764) (lf 12416524441) (lf 12416524441)) (lf 62128917192783) (lf 68726792429645))) (node (node (node (lf 73735) (lf 1666398938913718322) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 11274616837) (lf 1368103) (lf 1368103)) (lf 864796144299262110) (lf 122060556427418)) (node (node (lf 3422740499) (lf 3244301) (lf 3422740499) (lf 3422740499)) (node (lf 7315365933) (lf 11274616849) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 123710025195679)) (node (node (lf 7969822190145161560200) (lf 3227961) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638579237) (lf 109963242962996) (lf 31339638579237) (lf 31339638579237)) (lf 1679437) (lf 13208364209916567371814)) (node (node (lf 14966579351) (lf 3277149) (lf 14966579351) (lf 14966579351)) (node (lf 105016045559979) (lf 983126) (lf 105016045559979) (lf 105016045559979)) (lf 8265082710607389065360) (lf 132507057823917))) (node (node (node (lf 237585) (lf 1711436586065690684) (lf 237585) (lf 237585)) (node (lf 57727649128485) (lf 835589) (lf 57727649128485) (lf 57727649128485)) (lf 141300197744829) (lf 53332555767837)) (node (node (lf 83418980732527781374738436) (lf 3162391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 15033171985) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 141302345490649)) (node (node (lf 120407194820755) (lf 3522881) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524836) (lf 119859250413626) (lf 103366442524836) (lf 103366442524836)) (lf 14832771277) (lf 62129454227529)) (node (node (lf 123705863954585) (lf 3539301) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860077) (lf 138553498501216) (lf 68723570860077) (lf 68723570860077)) (lf 51132995624981) (lf 13503521126143398363182))) (node (node (node (lf 385041) (lf 1720444884831944766) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 11274616839) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4765294659) (lf 139103053766813)) (node (node (lf 47830836387863) (lf 3211553) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 98966247473176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101532530700077023240) (lf 6778806339)) (node (node (lf 6241624093) (lf 3457353) (lf 6241624093) (lf 6241624093)) (node (lf 35737953542169) (lf 15705047104) (lf 35737953542169) (lf 35737953542169)) (lf 7449862223) (lf 128108407095464)) (node (node (lf 3422871587) (lf 3441009) (lf 3422871587) (lf 3422871587)) (node (lf 139100906021045) (lf 1917054) (lf 139100906021045) (lf 139100906021045)) (lf 120960574849172) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597587) (lf 9445818464107210014928) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 3359103) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956079) (lf 51133398278171)) (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 1916935) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530505183301) (lf 69825498701903)) (node (node (lf 88520954929301) (lf 3211569) (lf 88520954929301) (lf 88520954929301)) (node (lf 7084346957107568115856) (lf 11274993704) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 113813212455107) (lf 128108474179749)) (node (node (lf 4228112407) (lf 3539285) (lf 4228112407) (lf 4228112407)) (node (lf 106115288604825) (lf 14227914836) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192777) (lf 13429788191944442740780))) (node (node (node (lf 1122439) (lf 8121024568) (lf 1122439) (lf 1122439)) (node (lf 10846892702916925472774) (lf 12482723845) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 35738356260897) (lf 1810525)) (node (node (lf 10134659219) (lf 3162383) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 12482723857) (lf 15906218155) (lf 15906218155)) (lf 8412634141899923931268) (lf 122610177917086)) (node (node (lf 50029859659795) (lf 3391803) (lf 50029859659795) (lf 50029859659795)) (node (lf 29140480991253) (lf 123157382692916) (lf 29140480991253) (lf 29140480991253)) (lf 7315497035) (lf 1908841)) (node (node (lf 35736342749209) (lf 3342687) (lf 35736342749209) (lf 35736342749209)) (node (lf 104466222637226) (lf 125358956118106) (lf 104466222637226) (lf 104466222637226)) (lf 5839167571) (lf 139104127590573))) (node (node (node (lf 368669) (lf 141304224653533) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582308) (lf 16107217008) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197744801) (lf 68725718556701)) (node (node (lf 99516339626131) (lf 3293463) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 835601) (lf 4228243495) (lf 4228243495)) (lf 109964519030918) (lf 123709890961617)) (node (node (lf 981871590655615122) (lf 3424579) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 15704997946) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 57731139051561)) (node (node (lf 123708011454621) (lf 3457383) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311925) (lf 131956697071716) (lf 68723839311925) (lf 68723839311925)) (lf 1531274456545771540) (lf 131957436268718))) (node (node (node (lf 647199) (lf 141304224686273) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 12482723847) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570617411) (lf 139103322218701)) (node (node (lf 10268893331) (lf 3195173) (lf 10268893331) (lf 10268893331)) (node (lf 62126769446959) (lf 116558433779736) (lf 62126769446959) (lf 62126769446959)) (lf 128107668906183) (lf 13060754226330580041762)) (node (node (lf 14832345243) (lf 3244363) (lf 14832345243) (lf 14832345243)) (node (lf 66524279119897) (lf 12885934144) (lf 66524279119897) (lf 66524279119897)) (lf 14966989007) (lf 131407411765419)) (node (node (lf 11208532131) (lf 3391859) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138589) (lf 16912449656) (lf 106115557138589) (lf 106115557138589)) (lf 1540282755446358086) (lf 141303419363565))))) (node (node (node (node (node (lf 286739) (lf 132507192074417) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3252619) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 12617996332616565440534)) (node (node (lf 1695889) (lf 141304157438144) (lf 1695889) (lf 1695889)) (node (lf 32438747488291) (lf 13422878792) (lf 32438747488291) (lf 32438747488291)) (lf 13624713411) (lf 9298167940976811278492)) (node (node (lf 18143619768341) (lf 3309863) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494582086001678942224) (lf 10201382936) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262142083443769540) (lf 59930430971973)) (node (node (lf 14832345237) (lf 3490127) (lf 14832345237) (lf 14832345237)) (node (lf 11511308765289616048152) (lf 125357748158536) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 14966972615) (lf 130857655943338))) (node (node (node (lf 172037) (lf 9445818463007429755056) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 3506559) (lf 125905692598437) (lf 125905692598437)) (lf 12953575611) (lf 104576584816600607743361050)) (node (node (lf 1712273) (lf 3547567) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 1106040) (lf 3020251173) (lf 3020251173)) (lf 112713432342723) (lf 69825364451407)) (node (node (lf 119307280490633) (lf 3391797) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187619) (lf 15704850472) (lf 3557187619) (lf 3557187619)) (lf 129207314784459) (lf 129757741613220)) (node (node (lf 10805829783) (lf 3490135) (lf 10805829783) (lf 10805829783)) (node (lf 33539064487963) (lf 14228111444) (lf 33539064487963) (lf 33539064487963)) (lf 123709085573321) (lf 139104127639781))) (node (node (node (lf 40134926082057) (lf 8389615675) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419427) (lf 14227767301) (lf 11745419427) (lf 11745419427)) (lf 11806208975238779568176) (lf 51133398294605)) (node (node (lf 29138736029715) (lf 3326223) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 13422960712) (lf 15906218149) (lf 15906218149)) (lf 43435608825923) (lf 1585320401457348640)) (node (node (lf 87421711769747) (lf 3162431) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608782356) (lf 12080578612) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497029) (lf 66528037642343)) (node (node (lf 53330676293657) (lf 3514795) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (lf 5839151171) (lf 1957999))) (node (node (node (lf 1417361) (lf 140754468700348) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 1032197) (lf 97318121824421) (lf 97318121824421)) (lf 7121298999747529801888) (lf 123709890977997)) (node (node (lf 117110136316053) (lf 3162395) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 983057) (lf 16040468655) (lf 16040468655)) (lf 57729259987013) (lf 9445746397716005191888)) (node (node (lf 4093878299) (lf 3342661) (lf 4093878299) (lf 4093878299)) (node (lf 12819161239) (lf 109964048269376) (lf 12819161239) (lf 12819161239)) (lf 6376005711) (lf 108807456308923179341512744)) (node (node (lf 8265006124671624741008) (lf 3342701) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 95507501207548606221221916) (lf 16107044966) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 121510599237781) (lf 62129856913489)))) (node (node (node (node (lf 1204357) (lf 132507057856721) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 3375485) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401632412) (lf 123709622395033)) (node (node (lf 1433759) (lf 3195139) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 14630469639) (lf 102815948431523) (lf 102815948431523)) (lf 42336097181763) (lf 53332690034775)) (node (node (lf 31338296188951) (lf 3506473) (lf 31338296188951) (lf 31338296188951)) (node (lf 106114751783081) (lf 138548666662936) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769480) (lf 13134568226422340206660)) (node (node (lf 2214846491) (lf 3342673) (lf 2214846491) (lf 2214846491)) (node (lf 12416622745) (lf 13422755912) (lf 12416622745) (lf 12416622745)) (lf 1712209) (lf 62129722662957))) (node (node (node (lf 1220741) (lf 811091) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 1187973) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12953575583) (lf 121510733373595)) (node (node (lf 3422724115) (lf 3227913) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 1106046) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161576596) (lf 3522869) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11289668610479358230546) (lf 11275321384) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 129207314768067) (lf 61029942616135)) (node (node (lf 12819095707) (lf 3490139) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124558541550600218) (lf 835670) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132505178579145) (lf 139104127639725))) (node (node (node (lf 6198790635083801870468) (lf 2072701) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174565) (lf 15033475168) (lf 31338833174565) (lf 31338833174565)) (lf 11806208974138999439392) (lf 68725718605853)) (node (node (lf 46732801155093) (lf 3277077) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 1187926) (lf 3288719403) (lf 3288719403)) (lf 56630151028807) (lf 123710025212121)) (node (node (lf 120407060603027) (lf 3375425) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447589) (lf 109963645616186) (lf 103916265447589) (lf 103916265447589)) (lf 14832738507) (lf 66527500754985)) (node (node (lf 88521357631641) (lf 3391845) (lf 88521357631641) (lf 88521357631641)) (node (lf 33539064504365) (lf 15705309280) (lf 33539064504365) (lf 33539064504365)) (lf 102157552558725185994768402) (lf 69826572574767))) (node (node (node (lf 1679533) (lf 69826438225983) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 1187975) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933327044768) (lf 139103053766869)) (node (node (lf 7822230220957683957892) (lf 3490079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 1032209) (lf 12819226791) (lf 12819226791)) (lf 12101424440460528091144) (lf 9445746397715736690848)) (node (node (lf 6241394717) (lf 3375433) (lf 6241394717) (lf 6241394717)) (node (lf 104465954029718) (lf 123158187999296) (lf 104465954029718) (lf 104465954029718)) (lf 7449731147) (lf 132506789159081)) (node (node (lf 2885984291) (lf 3342703) (lf 2885984291) (lf 2885984291)) (node (lf 139101174472891) (lf 16108044400) (lf 139101174472891) (lf 139101174472891)) (lf 990910679573102740) (lf 62129722499121)))) (node (node (node (node (lf 1335431) (lf 132507057660081) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 3473789) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244527) (lf 123159866572952)) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 15301927012) (lf 129204361715875) (lf 129204361715875)) (lf 55530505150531) (lf 53332690001999)) (node (node (lf 10330428896601853558792) (lf 3260715) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030833321) (lf 105564391079976) (lf 132503030833321) (lf 132503030833321)) (lf 50033081278531) (lf 13134568226422339960868)) (node (node (lf 2080595991) (lf 3424597) (lf 2080595991) (lf 2080595991)) (node (lf 106115288703145) (lf 119860995244116) (lf 106115288703145) (lf 106115288703145)) (lf 53331750395977) (lf 68726792429613))) (node (node (node (lf 188423) (lf 991336) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 11275378728) (lf 56627600613411) (lf 56627600613411)) (lf 1581121) (lf 999920078253801626)) (node (node (lf 5570224147) (lf 3260685) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 11275477032) (lf 11879686315) (lf 11879686315)) (lf 125908377215173) (lf 123160269373646)) (node (node (lf 1269787) (lf 3277113) (lf 1269787) (lf 1269787)) (node (lf 31339638579221) (lf 116560312827956) (lf 31339638579221) (lf 31339638579221)) (lf 5436448843) (lf 13208337187768711561254)) (node (node (lf 14966841503) (lf 3342685) (lf 14966841503) (lf 14966841503)) (node (lf 105016045559963) (lf 16912449622) (lf 105016045559963) (lf 105016045559963)) (lf 8855378520966094717072) (lf 139104396091597))) (node (node (node (lf 368657) (lf 1711436586065559612) (lf 368657) (lf 368657)) (node (lf 31338833158153) (lf 1089638) (lf 31338833158153) (lf 31338833158153)) (lf 106115691389105) (lf 68725987057741)) (node (node (lf 86321931657363) (lf 3211543) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 15033573472) (lf 3154468903) (lf 3154468903)) (lf 98530627489893313900199942) (lf 123710025179297)) (node (node (lf 120409073901723) (lf 3547567) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366442524820) (lf 123157785346106) (lf 103366442524820) (lf 103366442524820)) (lf 15906513101) (lf 62129454227497)) (node (node (lf 123708011454623) (lf 3359079) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860061) (lf 15033417824) (lf 68723570860061) (lf 68723570860061)) (lf 46734814781461) (lf 132507192090831))) (node (node (node (lf 647185) (lf 1720444884026638398) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 11275395112) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033730115) (lf 123709890928845)) (node (node (lf 47830836371475) (lf 3277089) (lf 47830836371475) (lf 47830836371475)) (node (lf 1450033) (lf 102264782405656) (lf 1450033) (lf 1450033)) (lf 12101532530700077006856) (lf 6778806307)) (node (node (lf 10805813403) (lf 3490121) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023605) (lf 131954281152576) (lf 66524816023605) (lf 66524816023605)) (lf 100949364644900102929465414) (lf 131957033337000)) (node (node (lf 6644097059) (lf 3457393) (lf 6644097059) (lf 6644097059)) (node (lf 139100906021037) (lf 16107110512) (lf 139100906021037) (lf 139100906021037)) (lf 990910679573102740) (lf 13577312605488242360368)))) (node (node (node (node (lf 1597603) (lf 9445818464107210014896) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 3383707) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956063) (lf 52232909905947)) (node (node (lf 663569) (lf 3416479) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 1917063) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042054213) (lf 69825498701855)) (node (node (lf 119307280507029) (lf 3309873) (lf 119307280507029) (lf 119307280507029)) (node (lf 8855234388183685070992) (lf 119858042454056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416455883) (lf 130307497435301)) (node (node (lf 6375596055) (lf 3359063) (lf 6375596055) (lf 6375596055)) (node (lf 864792845361676440) (lf 15705210964) (lf 864792845361676440) (lf 864792845361676440)) (lf 101553310987325458780586000) (lf 132507057873125))) (node (node (node (lf 1237127) (lf 8121024568) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 12483338298) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 35738356228145) (lf 53332555817045)) (node (node (lf 10403094675) (lf 3211535) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 12483436602) (lf 11879686309) (lf 11879686309)) (lf 8412670170696942895236) (lf 1843297)) (node (node (lf 50031738740763) (lf 3440955) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286629) (lf 125356405981236) (lf 33538930286629) (lf 33538930286629)) (lf 5436448837) (lf 62129454243941)) (node (node (lf 53328528793625) (lf 3375457) (lf 53328528793625) (lf 53328528793625)) (node (lf 104466222637210) (lf 14630568026) (lf 104466222637210) (lf 104466222637210)) (lf 6107603027) (lf 8855504637150434525356))) (node (node (node (lf 630813) (lf 141304224653501) (lf 630813) (lf 630813)) (node (lf 89464347790445215167578120) (lf 983045) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557105825) (lf 105180088500219139439820828)) (node (node (lf 117108525670547) (lf 3375385) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 1187942) (lf 7449468967) (lf 7449468967)) (lf 113263121064070) (lf 141302345474265)) (node (node (lf 981886983952629915) (lf 3457347) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819308695) (lf 131953878499386) (lf 12819308695) (lf 12819308695)) (lf 8707854109071898132676) (lf 66528037642313)) (node (node (lf 123708011454617) (lf 3506535) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311917) (lf 15301804132) (lf 68723839311917) (lf 68723839311917)) (lf 1531270608053633044) (lf 131957436039342))) (node (node (node (lf 647215) (lf 141304224555201) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 12483354682) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644359235) (lf 139103322218653)) (node (node (lf 10671562903) (lf 3227941) (lf 10671562903) (lf 10671562903)) (node (lf 62125695672361) (lf 10201251864) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035269) (lf 1876069)) (node (node (lf 10805813397) (lf 3260747) (lf 10805813397) (lf 10805813397)) (node (lf 35737953443865) (lf 116561655005256) (lf 35737953443865) (lf 35737953443865)) (lf 16040730831) (lf 130857723322570)) (node (node (lf 11476967587) (lf 3424627) (lf 11476967587) (lf 11476967587)) (node (lf 139101174472885) (lf 1032312) (lf 139101174472885) (lf 139101174472885)) (lf 12617996332616565440534) (lf 132507192107217))))) (node (node (node (node (node (lf 548883) (lf 141303419363537) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 3449251) (lf 55528088969251) (lf 55528088969251)) (lf 7084401006900703232156) (lf 123709622493385)) (node (node (lf 1302663) (lf 141303352131776) (lf 1302663) (lf 1302663)) (node (lf 1342097980676988962) (lf 14227767303) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 13624729795) (lf 9298154428528259072156)) (node (node (lf 13745439023113) (lf 3408169) (lf 13745439023113) (lf 13745439023113)) (node (lf 91882494649641645491191824) (lf 15704719384) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7969930299079227113608) (lf 59930430971941)) (node (node (lf 14832607389) (lf 3178833) (lf 14832607389) (lf 14832607389)) (node (lf 11511308769138242289688) (lf 13422608456) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 16040714439) (lf 1941613))) (node (node (node (lf 303109) (lf 1007715) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 3539327) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405487) (lf 104576584825607806998102042)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 16912449543) (lf 7315234859) (lf 7315234859)) (lf 117111478853827) (lf 69825364451359)) (node (node (lf 119309428007061) (lf 3424565) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187603) (lf 131952670539816) (lf 3557187603) (lf 3557187603)) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 12819112095) (lf 3359067) (lf 12819112095) (lf 12819112095)) (node (lf 34638576115739) (lf 14630469718) (lf 34638576115739) (lf 34638576115739)) (lf 132505178595529) (lf 130307900350669))) (node (node (node (lf 79791760533807327459983364) (lf 8523833435) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 783718705347707014) (lf 14228168788) (lf 783718705347707014) (lf 783718705347707014)) (lf 11806208975238779568160) (lf 68725718605909)) (node (node (lf 46732801122323) (lf 3178773) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 14227767313) (lf 15906349229) (lf 15906349229)) (lf 47833655337027) (lf 12986944728738600452128)) (node (node (lf 102815008792731) (lf 3277119) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363446580124630417428) (lf 138550545711156) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315628109) (lf 62129454243913)) (node (node (lf 87045020344130017658339344) (lf 3195235) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738222026805) (lf 14630764634) (lf 35738222026805) (lf 35738222026805)) (lf 5839151123) (lf 69826572574823))) (node (node (node (lf 1679505) (lf 139104060407996) (lf 1679505) (lf 1679505)) (node (lf 92919941079177) (lf 1089662) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545776) (lf 139103322218715)) (node (node (lf 117110136348821) (lf 3195163) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 1187960) (lf 11745452199) (lf 11745452199)) (lf 57729796874311) (lf 8302034753247350751392)) (node (node (lf 6241361947) (lf 3162439) (lf 6241361947) (lf 6241361947)) (node (lf 1564839) (lf 116561118134336) (lf 1564839) (lf 1564839)) (lf 7449747535) (lf 132506789388489)) (node (node (lf 8265006124671490523280) (lf 3162479) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557187765) (lf 983142) (lf 106115557187765) (lf 106115557187765)) (lf 119311307415701) (lf 62129856716849)))) (node (node (node (node (lf 1335429) (lf 132507057856689) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 3391869) (lf 55528894308389) (lf 55528894308389)) (lf 9298010295745849426076) (lf 123159866671304)) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 15033171975) (lf 129204227498147) (lf 129204227498147)) (lf 46734143692867) (lf 53332690034767)) (node (node (lf 31337759301641) (lf 3162411) (lf 31337759301641) (lf 31337759301641)) (node (lf 132503030849705) (lf 10201579544) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443753096) (lf 13134568226422340206628)) (node (node (lf 2214846487) (lf 3162451) (lf 2214846487) (lf 2214846487)) (node (lf 12953526441) (lf 138551887888456) (lf 12953526441) (lf 12953526441)) (lf 53331750412361) (lf 68727060930637))) (node (node (node (lf 1351813) (lf 811059) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 10200743941) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819325103) (lf 122610245001371)) (node (node (lf 5570207763) (lf 3178765) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 10200743953) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 105785658228184424664121374)) (node (node (lf 7969822186296669536392) (lf 3178809) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 102266661453876) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 61029808365639)) (node (node (lf 14966579355) (lf 3178845) (lf 14966579355) (lf 14966579355)) (node (lf 94905178115550791936065562) (lf 1917014) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 132506252353741) (lf 139104396091621))) (node (node (node (lf 7379382255801213173892) (lf 68726792364093) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061863) (lf 15301640197) (lf 31339370061863) (lf 31339370061863)) (lf 106115691421873) (lf 53332555767885)) (node (node (lf 46732801187861) (lf 3293461) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 14630469649) (lf 3288719399) (lf 3288719399)) (lf 56630687899719) (lf 141302345490653)) (node (node (lf 120409073885339) (lf 3408193) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447573) (lf 116560715481146) (lf 103916265447573) (lf 103916265447573)) (lf 15906480331) (lf 57731273269289)) (node (node (lf 106113677910173) (lf 3424613) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064504349) (lf 131956428636256) (lf 33539064504349) (lf 33539064504349)) (lf 1744981) (lf 69826438291535))) (node (node (node (lf 918828892453732484) (lf 1720444884832075870) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 10200743943) (lf 128104984289445) (lf 128104984289445)) (lf 9445602263833815416992) (lf 121510733455517)) (node (node (lf 1237015) (lf 3522847) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 1187966) (lf 16040452263) (lf 16040452263)) (lf 99135754491495030974873608) (lf 9445746396616225063072)) (node (node (lf 4093878293) (lf 3408201) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 125357211287616) (lf 1515577) (lf 1515577)) (lf 6375989319) (lf 131957033566408)) (node (node (lf 6644080675) (lf 3375473) (lf 6644080675) (lf 6644080675)) (node (lf 103916399665325) (lf 1917048) (lf 103916399665325) (lf 103916399665325)) (lf 120960776315028) (lf 13577312605488510992464)))) (node (node (node (node (lf 1597575) (lf 141303419314385) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 3506557) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244511) (lf 1794139)) (node (node (lf 139273) (lf 3293443) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 835591) (lf 129205167055019) (lf 129205167055019)) (lf 55531042021443) (lf 69825498701911)) (node (node (lf 10330428900450345598984) (lf 3309867) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607917) (lf 109962437656616) (lf 132504104607917) (lf 132504104607917)) (lf 1486230763086635074) (lf 130307766132933)) (node (node (lf 4228112411) (lf 3473749) (lf 4228112411) (lf 4228112411)) (node (lf 106115288703129) (lf 123159530176596) (lf 106115288703129) (lf 106115288703129)) (lf 62127843418185) (lf 13429734148748914294828))) (node (node (node (lf 319495) (lf 8121024568) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 12080021509) (lf 56628003282983) (lf 56628003282983)) (lf 35738356260921) (lf 120960977551514)) (node (node (lf 3422773267) (lf 3293453) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 12080021521) (lf 11611234469) (lf 11611234469)) (lf 125908377247941) (lf 123160269373598)) (node (node (lf 32437673631771) (lf 3309881) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661834789) (lf 12080300084) (lf 33538661834789) (lf 33538661834789)) (lf 5167996997) (lf 13208364209916567142438)) (node (node (lf 8191210140627843104918) (lf 3211615) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399583387) (lf 1032278) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609906966672) (lf 139104396091565))) (node (node (node (lf 630801) (lf 14020088513050138345532) (lf 630801) (lf 630801)) (node (lf 57728185999397) (lf 1917061) (lf 57728185999397) (lf 57728185999397)) (lf 141300197744825) (lf 68725987057693)) (node (node (lf 99516071190675) (lf 3227927) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 15301640209) (lf 4228243499) (lf 4228243499)) (lf 98531217785703672605851654) (lf 141302345490641)) (node (node (lf 120409073868947) (lf 3359043) (lf 120409073868947) (lf 120409073868947)) (node (lf 101167217803412) (lf 125356808634426) (lf 101167217803412) (lf 101167217803412)) (lf 14832738501) (lf 66527500738633)) (node (node (lf 106113677893785) (lf 3408231) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221977645) (lf 15301656676) (lf 35738221977645) (lf 35738221977645)) (lf 51132995510293) (lf 132507192090799))) (node (node (node (lf 253959) (lf 14093884496544365527102) (lf 253959) (lf 253959)) (node (lf 8560081976655523119240) (lf 12080021511) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644342851) (lf 139103322218709)) (node (node (lf 10256524826167014998022) (lf 3293473) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35737416622121) (lf 105563317338136) (lf 35737416622121) (lf 35737416622121)) (lf 119310502125765) (lf 6913024067)) (node (node (lf 10537361557) (lf 3162443) (lf 10537361557) (lf 10537361557)) (node (lf 31339638497305) (lf 12885884992) (lf 31339638497305) (lf 31339638497305)) (lf 14027448523) (lf 131407546245323)) (node (node (lf 3422904355) (lf 3482023) (lf 3422904355) (lf 3422904355)) (node (lf 139100906021021) (lf 138554572243056) (lf 139100906021021) (lf 139100906021021)) (lf 52232641470535) (lf 13577312604388730732592)))) (node (node (node (node (lf 873787397950718084) (lf 8892402629997261095088) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3408255) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 104576584825608357357961290)) (node (node (lf 1187977) (lf 3449251) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 16107044871) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042086981) (lf 52232909938767)) (node (node (lf 88520954912905) (lf 3227955) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827497320592) (lf 123156577386536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206509478091) (lf 129757943210180)) (node (node (lf 6375858207) (lf 3408215) (lf 6375858207) (lf 6375858207)) (node (lf 1531963) (lf 131955623329876) (lf 1531963) (lf 1531963)) (lf 101553901283135817486237712) (lf 139104396091627))) (node (node (node (lf 1368199) (lf 8121024568) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 12885426181) (lf 96218610196643) (lf 96218610196643)) (lf 35738356228129) (lf 53332555817037)) (node (node (lf 10403111059) (lf 3244303) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 12885426193) (lf 12685025453) (lf 12685025453)) (lf 8412670172895966150788) (lf 53332690051153)) (node (node (lf 50031738707987) (lf 3506491) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286613) (lf 12080431156) (lf 33538930286613) (lf 33538930286613)) (lf 6241787981) (lf 66527500755045)) (node (node (lf 53330676293663) (lf 3408225) (lf 53330676293663) (lf 53330676293663)) (node (lf 855787295844155546) (lf 15705260122) (lf 855787295844155546) (lf 855787295844155546)) (lf 5704933443) (lf 9298240007368015970476))) (node (node (node (lf 630829) (lf 141304224522429) (lf 630829) (lf 630829)) (node (lf 89464347826474012186542088) (lf 1089656) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728433) (lf 105181121531399715726917660)) (node (node (lf 117110136283283) (lf 3408153) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 1917073) (lf 7449600047) (lf 7449600047)) (lf 113263053914246) (lf 123709890896033)) (node (node (lf 1286173) (lf 3178821) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 12483231802) (lf 1564857) (lf 1564857)) (lf 1695823) (lf 66528037642281)) (node (node (lf 7084274890716363292816) (lf 3178857) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723839311901) (lf 138553766936676) (lf 68723839311901) (lf 68723839311901)) (lf 12544200348022960848916) (lf 131407344681134))) (node (node (node (lf 9961593105864873607174) (lf 141303419248833) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 12885426183) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 139103053717709)) (node (node (lf 10671546515) (lf 3309861) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446957) (lf 119856968712216) (lf 62126769446957) (lf 62126769446957)) (lf 128107668906181) (lf 57731139264581)) (node (node (lf 12684894365) (lf 3342667) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023593) (lf 13422477384) (lf 66524816023593) (lf 66524816023593)) (lf 13893198023) (lf 130857723322538)) (node (node (lf 11476983971) (lf 3473779) (lf 11476983971) (lf 11476983971)) (node (lf 139101174472877) (lf 16912466044) (lf 139101174472877) (lf 139101174472877)) (lf 1540282755446358038) (lf 132507192107185))))))
set_option maxRecDepth 524288 in
private def p2464014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c326c7c5c51115363643c88609b171e1c4334d898b7e17046174d8780162404446ca0b111936160e18c3b987601fa6c1c0c9068936060668cbc9aff0dd419183c7068535f645780609af716ec6bcc0cd0bb535de64a870c986b122c284488b911630d26bac4cf0bf535ce1b783c508de2b026b8ca171936176a6b7c3db10a935b606683449ad7127438689d10bb135a603f87d3118626e44f54d67941225da205c4850a9612fa204c40b00d21022658c87b1aca32743da8cb09acb2194431868119b5358e3788be69ac30d1c1a4836f078a11ba67fc5af19fd32762008c9c9abb35746afc67b0f7221826aeccb510c2218c33e8c9c9ab7310c29747c18ab601bc33e87c09ab3155c25c4d578aae12fa6a8cd4d0f721eec6a84d5594861d3c52a4d539a9a1edc3da8d51989201bc6a7c40110c93536430886307fe31226a5c377008a04626a4c691178531263398c489a8f0e6c0ee81309a8b18343764d3387fa0d52492cd331249350e18c84669a830dd441c489d913a26fc362497393ee25ca69fc7870e3d34f625a85f49a770b0c0374d3990a234de6438a0c9a6b1f1c64f4d339422241a698c69719e234be4b485fa9a5b281c4d04d2b98a217ea694ca1d133928fe63389ca80432974693838306f60e045198a37147e0084529494780fe108c46089e9128d349e41c8a5c9a4b089c3b487209a47133c3984d21844e1da468fc79d0e41337e2b28cde994f0e546534d1d861a1192659c029004a32ca68dc39506321192462c9bb113701fc44d88c49a330f441d54d178b861a343104d15932628444df489f913e25c2689c3f310cd34460ab83c29a1f1ec40374d0d87fa2192685c7cf10dd242650389089a1333f442a4d079436229c4e587109a0b3254631402186de0082654c029004e31fa010ca2b004232a41fd88350e761cfc3a28a4f14b2089c62f4d03896a1c7a680c7b5104933fe3d8882499b71ed466d4cfd983a249a67dcc1d132933e63e38cf78de21cc267ac6f10e6933ce37887c70e7a1cca678c69710e532a641a873f195133be4378ced990e26f2675ccdd11bd33a62b0851699cf0bb4049489f913e2702672c99910aa228c50b4c4d989a286a671c4c30e61338634d86c919bf159c4374cdd942224924e6ca111399336e3db806e91c727144714cd98cea335e25885ea91cb28244724cd590e615cc43848e79416239a666cccd1245334e28d848899a317ec2b8886e999f1f2c4374ccd914e286c4394ccb87fa0e242344cc9863211b2663c3f3077933161a88724998700a40128cbc9983089c3b58720997f12dc0374cbd8b761772485c3cb10a92286450890a997720cc4918a1d13f132e61f683bc996f12ac2f54cb58f7601ba659c6510bc132c633f8860995f28445074c6d805200946364cad8d1621ca655c69110e532a66428a4e994f0c642374ca58a5a18e2651c6630c6524b6452892c99430c6413d4c9f914e286c4384c9d87fe01ba64dc8a31331326644e89cd0e21325e3888c958bba27464e889f7132d324e1a38c919332323e4e2892a991b28444c94c8b990e25b2644cc571251321e50e8a1a990b089c1a94895912a050a641c64110a93206266873098ff1bc43884c7d9116243c1434903940a240a63dc3a91273229c49c4c79804e00941a34c778ece31d625a850e92eb228c4ba4c738f4a218a638c4d30bf615cc39849699342281c51048bd917e28144b4488f80fe223c45e4c6f8b861a7c26985fa922b0e2448a488f911e24441434c6d8b7a177248ac3fd08dd22564758895122a0a1a635c3fd10c531a619183d10685319e50e89d498cb155c0374c63893a1c42630c6f10e1d310e2a68c4298bf1c8c39085590f6601ba62ec2990f0930f661e8bcc9887153c43049db93ee276a620c0c30bb530f661e8bd4987f080c3924c3d98862f4c61f8c41052e0a641488ad5152229344238c3d177214b42958525003e024c03781570ce6316e1de81b50c6531660ab863298af22844e84c55893a1762629c5ff0bb63146626899c987f310414b829115aa2a445268c3f17aa21044238bd3177205540a78093184e01bc3be86710b1218c2625c55b0ef930fe6208291187e2b54526863717aa21045e98c4b0ce601ba627c0c70bb531364538990985b002c1088c2c989719c431b4c498ce201ba620cc4117a9311e1fb8c269883310456a8a4d10822f4c62383c1187b21045e983f71879311e3c18c2707ee0f02620cad5149a31040bc8bd5108230f45e98c270f0531163bf8785058e153c0374c4195aa293461f814f077631043bf8c2717a6310e4208bd4988306b456a8a91149a0bc4049858317aa1e0c420884717a62ee40a78c26987f2ee44238bd4987b2b545268841108e2f4c5dc83f50a4a01ba61dc8bd18730184458c88f116130de44580c7186b22240054c338a5a1e0a618c0cf185f002c616c061111228244574c2b94122222614c9771412261a613c7ad0f5601ba612c3e70779308e1ed88529843002c03f888d141622f260fc8bd00fd307644f8a12983712143be4c19872604c260bc745106d30563a88836982703942f84c1196e2303e5ba8c0d8e8a20d2605c4b51813089c3914c07967e1d145a14c0597361d145cf4c0398062f745f3873d17e9300e6018bd70e8a2f6a601c73f0ea22f92600c02d017a05dc0ac808100dd) (q (ReplayFast.packedGroup 6 0xc42f949e79412279a710c3230685387e2ec89d193a21c4270ec8411b3d386e42088509c331cf438648a3819a228c50b4e178f3a2b7a4caca071329273e50389ce91c3281c4704e0f9c1e288a70ac8310bb5375e37887431bad37b6420878919f237b44284e13942625c650389709c2305ac3624e0f93b61cc2706c38f08dd382e3e2877e9c1312742f04e0787361192702c8791c022b8a6f9c20f068d37562678dc38bf61cc46d8c9db13452b46052809f14da0214286850f094e137a55ecdef15cd02565738add012a370a507c7511069276639d874b15791a163e28870812b2bbc568809500c6019c4ec86870c76283c3424a1b940e26842fd4a0f878a2b343508aeb108621545068a1d143621bc5078c8f958a31d65738df31069283e63a876715ba1f1c57146858d9a029404a80a100c6019c4ec86850dda1a1c5078ac110fe2b8c57388350e761d7455ecc751589283e5668ad10d421b3405280950142018c03389d90d0a1bb43438aeb108618ec55e8a1f1422283c6b78ab91b622b9a55ec43515a22bac421808301020194031808500ce21cc437841308321f1455e83bb077a056c00c801b053a14bc3be879d110527666478ae713b238045718dd50ed221ec39d8ab51582380e1bf883e9c032b9c665c8350e8a2b724eccae7191e025456886cd014a028403180670c761bb43418ccb15c6276463a8dcf158937d61138ab898eb029404f8c74999702940518df493b31cec56e80a501421bb456a8aef0f8e029404f88470d2221bc5108a1f1436281c5088a1d13b226a44de8dcd158a12d428384c30e6220b430f8adf0a22332a6fdca230fea27d64fb89f4991f323c04180850fb9323e04a86cd014a028403180670f5e2b745738dfb191e1a0a6ffc7671a0537ee43c86ec991f20d439d874b0e3e12d45624095812a2b324ccc999191e0d126f2c48b0bb1377e20c8870812b02545734da18f4a2b7a629c7c7099e2676697886e812b2b4404a86a115dd25de3b38824917f22fc03f46dd899e180204ac83915de025436e8ad10c7625dc33b8ac9122a2ac43068ac506de211c2e180a30142267450389ab144218844398135082611b4560837518a62ae24cec995134217642fd84e589ca20d248ac38106f62b0448a8ab892ef0dbc04a86dd00c6019c31d8aeb0d0e18246f28ab107022b02457c061115e28244bb8516812b2b44050809f00c6019c56a86830d0a368404a899d02520dbc5778ae7159a182c5628dfb1bbe2b8a6fdc8470c76170c3468dfb10de1f146ea883d8e7620f26fec07f118227a446c80f69bf7288450d8a07143a26844de85fb107e139c361499d95ce2bbc2f1863b15aa1a445588acd0c2a170c6fd8a07138228844ce4dfb814a027c4d085fb098637bc284499d908e1a446fd40958c7603bc5778691108e02545588acd0b8617fc573899d134a28744e289bd144a37ea04ac8470d2229ac04a863b0206182c5668ac515ce170c2ff899f133a26945088a1d138a26a44de8a250c42373436286c319e221bc5718161031a337c3e282df1baa01fc39d88c1107e27a421f88f5038d37ee05180a119e21b146fb8413038a2ae456083fd071211926fccced0d8937de1bd88389beb1ebc4104df38e962b724e1c9c51385254e00d815712a5371642283d110a936c641c83811b8a2ac407d80e51b61242e422890a9be334a44de4def8e7620d2615c00b185623c2366c6cd010a020435c86630d7537b66338a0c9bd724b41a14de99436379e50e89ee9bcb210405180a108da11bc20983c510e6378e69b88549bc3214469b886e9bbf1d7441b4ddd8d8a21546edccaf137d36a62618da8887710ec3624dd9841e31826ebc20f0e21375605280a31046216c40f4dd384961fc26e8c7870e1922f645e807e9b9f1d7441a4dcd8b361b0a6e5ca211b93281c4ec4db3944a326c2ec4ccb8f4a1df248ac0a301422452629c0a119962b044398419198e2af2366c08501021ae43668c531b662b9c5608dc51071371e0b486c4914f133c2cd85fb133a229c4de86c29327267c50889fa913b22744c94c518b76133c24e85fb18a217626e2c0a1013e0dbc1c08131156136ce5648acd15ce314c345863b1b662ac4051809f106a20e439d836f06f60e0c55c8ab504fa2b741138dc39b2e2b626d9c5bb014a028404f813102560e6c1b780c3156a369c4c888a7133a17ec41d84c30e761d8c6d94dc1870220e26dfc3c510a936f61a3892b1147228c4cc8da69a5734ac6d34dbb841e0d2a63fc20f18fd36e64ce88a7137a1b126dbc1c50d89314e0778ac9159a1a2c31d80a1013e36dc55c8ae718a6030c0668ab11b2604ca6dbcdb715ce03bc56685bb0bfe267445389910bb2122c6d8801b01f62ac46dc8dbb158a127456c8357044e2ad41c18db49b77029404f808514da137c2834db9814a027c1b7838b10762ad439d87630a1e2b126d8c0a1013e02045368db1020136de0778acd0186314e2dd8c529b6b1d8c41d4db38a1a2b126d8c38d02650d76095835d026536be18087f09b5b1f1440f4dab8b7617626d4c7c50e61369e2dd85da9b4b06f43644da180ce018c6d04da38cce21926d0c5e50d05254e2988638914b22944a94d9f8d2e21ba6cecc950e25366e67d8856983b30744e74d998b361fda6cbc73f106936561c4846e9b270dbc41c4d918936) (ReplayFast.packedGroup 6 0x27a24f0ca4313c1272651c89c8938f28c44e349c594aa27124dcca51137126c651a89b0935b28f44d64a03884a32e24a5ca2d129500ee015803a812700bc73d405185c23b42027c02b00a10136015804c809300ac0274033812e00ca023c097009100ce0198046809300cc0244017802e024a00ac0150125004e0098092803f2a8400f4a019516007a4ffca81003d27f6554801e93f72a4400f49f9954a007a4fbcaad003d27a654e801e93c32a1400f49c994f2007a4e3ca71003d271654c801e93732a5400f49b194ea007a4d6ca7d003d252e536801e8113022400f4087810e007a020c041003d00fe01f801e807700ec00f408b8116007a01ec03d003d01864a580608017252c00548d19296234203fc9b900fd225e4dc889691ef26e447b48db9372236a467c9b9119d22d64f488b4913327a444c489393d2224a4bec9e912f9255e5028956918328144604891940a2242499ca05126523f650288fc91af281446b48cb940a232a456ca0511591bee50586fa9353282c4f049a7941626c24bcca0b12f12446505891091f7282c47d48c9941623222e6ca090b9925165048944921f282448748d39412234a4aeca0712b923b650388ec934b28444fd48ef942223ba4c7ca11135124ee508893a92b728744ad491f943a247a461ca1d1185255650e89a6834325540d0494192aa2502490c9c5124122e64e288b8930b27144d64983938a26922bac9f70ae912064fb84809067280c4194981940220ca4aec9fd1065256e4fc883292b327fc41946fb938e1bea4abc9c90df517364c785cc8aeb260c2ba4921930a15d248fc9810ae912064ae848091df256424048ed92b61202461c95709010cb6490832c9183247c19641a191de068245cc8ed034101fe461807e916b230403f406191720182459c8b300c1226645a8060801722640054897912e002a449c89300152246448800a9bdb1cf46f64e278de2389a6b5c7411ad53b5e41c8bd09aa721ec6a94889804e22226ecc7431bb10c1e04d8306860b026c18241c78132071a0e5c0990395072604c81c881a70094069430381360c0a109c02704250856013821481f300d407c40f7806a03da11dc037047508f601b823c89ab00e426a44d78072135a251c0290945128601484a08b3b02742ce40478046011a2d0c09d0b41167e04e859e8093008c02440d1804a034276ac84118453b4e42088709cf70adc73d4ed181463b426acc0311ab1355e0188d5689bf010426f44db8082136a26ec04109b912f601884bc80a300ec02845b9814a16e22d9c0a50b6516de05285b68b6b02942da40e9805a03a2075c02d01d503b601680ec863b028c18e431b81460c6a190c0a30641077e05081de83cb02840f2404d807601320f3c0a103cd013e01d804e83c302840f04101807a040225cc03109710c7e051831e83c702840f14247807e091a25fc031097d12ee01884ba898300c42604231805e08c2116c02f045908be017822e845700bc1154e69814239a273ec02d1cf938a62a58e28881700c420548898de21bdc37c800b042a222450488f89da30ad418f4ecf838a0dcc2234ecd830e1a2403684109d97012c0984ec98a5618c2763c52b0f053b1637586e503ba184a761c79f10c53b060eb846e9d7f16242bd88229d7b20742be88249d77138c3f74b7d884a2df275cc04b0a193ade295858a9d6b012c0994eb38ef218da758c343124f281c4934eaf82ea11a2756c79d17393aae25987269d531e9c3be854b0e3d3a9e0d783bc9d4b170c5c94ea38f421e8c0374ea1984e218a74fc291077522ee45d807e9d3b147c3be4e9b899e397a74cc5570e493a5e32b8e9587c62152749c69d10e53a4606483e306893a3e0b88344916f01844dc88b69d1b1a84745c5c30bf53a260c286e69d0f19045ca4e85903a15544114e83995e267a740c84110a52236446800a91630c0c03088b11235258e50289629cff26244b0ca0b12c1268650389a10bfd39f605e817701d939ee0fe82309cf3012c0944e7783fe0eea73ace1d1bd21fc2739c8430c822142738c203046609d2737c04b0a1d39b615b83ba9cd70a641dd4e5589161c42729c4a90e3d379e2618de696fb2b24523838f17362e84731873b180a1cfc3a58e5517322df472c8b351ca63992734c1a302ea0782729c3190096075c13e8d0f044a394a733c1b90d9139966fb8afa9cbf397c3984e63906a2e826f3c58d0a0d27566f389d49cc3170c5ca4e5f905a180272ec87f0b62208a72dc4d90952142a72cc38f07ce321272bc7f110a632bc4f84e5597362b24523873b180a1cfc3a6874b17322c645be831908ca0fac1f48d0f1ca701bc728c4b30e3d393e1e183bb02f23112687c7b31a1d259e50489669c9b01ac03487bc9c9719b44328e498c6618c41638179188601ba723c74b1069384650989c10cae384442a4e458d5621ca721c82b105e383c4384e41860210642224e3f8d0219fc0374e3d8cf619f403746958d2a1b242b185fa9c7701ac03684069c731cfc41b4e3786ae0d4c0c180ea9ad71bc46b549fb93f620ca71ac79f164938ce27186c29c63086c3904ce7807e339a717cb4f169a2d4c2de8c549c5b0afc2034c89841e32246ec4e2b8de22f8a45dca091175322664483429c5312142984e278e6228fc3864e25805a060c66d49939066264c2fd4e23805a))) (q (ReplayFast.packedGroup 6 0x3d3e6788ecf1e9b22945134f4b86020dc42224f459442287c5138927127622940c6c34507563b3c2238161015606340a180d3119623a279bc9a51e57287c4374f279e863c9c5a28f2b1df93c9e79d8f2717663cbe7178b1a9e4f3bd478f8f45105a3cbc5948f27144234b42fd88350e562c8a793ca35156a3c9a797cef51e3e3cbc7a48f371e493d267178bd09e6f38bc51388a51e6e24ec66e83230b9e3cd420c8371078e3b3c1a283ab075238842228139027e07b410582f718fb034c63e88c69e8f038c2fa4f2f9e3e3cba7a2c3231e3e3d145948b1d0b86264c4d28a1f106a21bc3968b229e8b0c8c78f8f37134a170c792ce2f178511e623c8f249e672b647738bd888f30e7c23c8f331e872d1c7a0cbfb1e7f38bc5954f339e662c447818b449e7b108420f8c3a9e772ff479cce2f16593cde50f8f2f90e610647974f359e5a2dda799cef51e3e3ccc5fe8d411e353cce7998ab5146a2ca45928ee71df93cce6668f2f9e5e3cc67178b769e5f38bc796ca5f15ce3b9c5f74f2b957228e47738b409e5304fc6174f2790e6106458a8ee716493c8644688d501ed3c6e5338aef17e63b9c5bd48bd8072107c4378571117a135a782c09d01321b22773cf1d0d0219fc6c9cc27193a218a23ccd93082611e24bec8eb12fa145a717c379107131b64e185fb14f729ec3614abb8946002c4b24a7b88fa158c2ed85d9018e138c29e8f1a88f33bd453d8f1f1dce21cc5108a1f132a34b455d8f051e4a3c9c2e185fb0bfe11e458c8e2f174111e64c78c6d0c7a176c30f85d9015211e429b849d1e413c9e5d98e2f16353c965ee8e2f16413c8601c8f209e230c8c4d24f05963a2f0c717cf0510712aee58f8bd11e0a3b5a53dcef516aa2d3c5b18a3b14f62d5c5978b5316a218f477b8873157616f45108c8d131e34b47178dab1b4e188430f84e1092e033c0638f109e133c240a04f118bf617fc7888195134a05041928f23912223a255dcb4f16aa2d4c2de8ef70c7a2aec53d899f137e287c2fd85ff0d861b14439886f0ac6063c16f889b116a25ac4c688eb1e4a18844d589951c5e176479184e1093e1f1c2cf4f25831e02c40b081409e472d3c5a985bd16aa18f471785d909c2125c26b4f218ad23c444d283291b793c4637886f51e213c7e424884b178d3c7643088650802309a78dc4a312be259c44586f909ad3c6620f8dfc9e2f269450f4f0f8dea1bcc37880390bb2369c24e80c71e1d3c5644c88f49e27071c28b897d11e93c4601c85691e1f135c005896a9e1b0c8c6468cdd134a0d1c71086f30dea033c06383cd111635f4783c64f1df3127c2ec4dbd8a2e22444bd4d939dea3b9c77b8d93174229745e88b2915462f745e18b5f17f62ecc5a2863d0b7a0c8c6668dbd1442287c512899512ba263c4e18f0d1b4d36f65af8ccd16ee0c8c31e820f15ca2a8c5738a5f14ba3be41b78391161603346de4d939dce3bd46c98f069dcf2ff477388349e0f3bdc7838ba114ba297c5738bd116522a8c5728bdd17862d7c5fd8bb3168a18f42de8323199a2ddc77c8a21143e28944ca895d131e270c2ed8f0d8de61bd431086c50156058c066888b027a3c2e47881c69df3333419185bd0c7a083c439886f0842107c77c83771e1627044df89951a5a25744c785db0bf61bcc37a8621015615c46104f0b8b7a18f436186c519be22d447a81c702c205a431085db132a26aa77cc8731e1627044df8927131e3be47104f0b90e6107c21083230d861b1466f81b9183e11a44bc83c5193a3884299892312aa256c30f86f30a2d333620c8ccd14793c1e77b8f0716263c0c5ab4f0991ce307a783cefd10723c1458f8b2b16422c645888b1b163a0c8c2e1863d1e0e28844ca895d0bb21bfc41a4f078c7a28d455a886f0f8a20d439d8751164e3c1c4e0899512ba1bfc2ec4f078d861b142c681b9103611a42008cda9e0b0de459e8f038eb220d2780c9790a2d3bfe2e185fe9dfb20e477dcefb06fe0dd45884efb962a0de45984ef98746188251ec3c714793bde424884716a53bd677a8ef717721a845d44ef78d221a5c5d34ef597aa2edc3468bc69de72f443208bc29de315ec2c2850c9ddf0a647274eed94ba2f445518ae517ea2c2c36286c3038206f4775c5990b2630ea774c0e707f60d52773cbe10eb22cb2772cd0f00de3b8e25b87249dc30bac17782009dbf0a64751877e9dbb3a8c3be4edb812216043c28a1d05353b663ac883e9da316142c084889cf7161426f4d5d835e056267cc5890fba32e604686b88d6f00bc01683568d6b1adc04786b49913022c04386b8955b2004405877c955321144208b62954b12c42834aa18eaa1d7c5ee4a9d813e013a54cca5f15ce01ba54ac4af0a5a17cc3be8a1d0c6e1e9c6004a9196522d7c5a28a7d17b92a2e2f881850bd5292e366866b14952a16421884516a52a0615a877e94fb0f444228789149a33f44294a79807a00fc1b64a7580d60562538c77f14db1c94505c1fd1415298e3af8836949b083c6344a4b8c5219bc50e806e94870d5c1aa82c3045928f61918371041e0d0a518c4af145b14b42444a1d8efa0aec3c24a11838a0df42264a0b856e08aa106c20d18c128263a18c88940f21f46ae4a058e7a33e200fca5b003d28065258a0093ff29044ff49fd94c627f24fdca4d13f527e652f89f893ef299c4fb49e994ae) (q (ReplayFast.packedGroup 6 0x8140638efc9e930e7c07c8aa91e913e964ed895899a31aa46684f9d8ae217ea7bbc6a91a5e342a7a4c419083e1084209884d073e3d2458f8ab314e62ca458a86511b8a283450b8c87138620e46fb836f0baa159a7a4cf771e913e5614383ae9eef106420f8421082621341cf86511b8a283450b8c8713863ce41b7837906ee2a8c5728b770226159e362886f0d8606e42b3846908da22ec15f88f1081e057c0e34f398ca2371450b89c3141a321c5098927132a107c210832307a238847c78f2718f20d1410280c710722a8c5728efd88f2124e34d8fa488f322ec2498c1e81f311e407c8efd16893c0e43288630f76312277ecb4716223c0c55c8a39167a354477e44939afa124c4464f19854e0eba787c6f50de622326c9c6971f2d03e607c8d4d9e922c7a07cc0f91e81299e7bf8d7913d716fc2e0888c915307fc14d47e788423c6237fc5bb176903e6533847901f221245fe88491e7103e607c8f3a850716ec5db40f981f20a0c5948d931df5175634b8b1a850703e41bc837116ee2b9c52f825b9f3a35346138bee81f33e546c988391f66104c210841f15ce297c7d785d5022621bc07c87cb1aa62fd207ccfaf0baa044c4378ae714be35447d68ae5154629741918617117601fc45f8c1f120a27ac7da8929124624ac62b88a11a52326c47189c301f216ec2fd895b0dea1bcc78788911efe031c12d40f992722b945518c1f11ce01fc4f58905117623c445f8a5d06463ddc07c805b079a096c2df85c10286224414183ae84b717744ad86f50de21bfc11e87d305fa096a07cc8bb130e22a460f8f7f1f5603e47d886c300ba00cc2cf8aa10fce098a7bbcae714be10d406780cd038e1b1431d88d79e3a2fba089c697176503e606688bf11ae307c7bf8fab1eee07042e080f902253ed65728ae714be29741918f8f1e4e38841a38d7d078a03342998b0b072211a423381d715320b046a64fb39f5e17546788bb29f6312743ad85d9105a318a2eacfad15ca2a8c5738a5f14ba0c8c5108a1f139e249c78685d5068d3ebe10788391f5b297c5738d5117b9175641685d50e261e1c6a64fab9176307c6be8f7f093e1782249c5bf092617627cacfa31f2a1a5c7d4c83917653e9e2ec848b0e493e5630b8f1b10e610647ca4fa599be1b0a78dcf9505ef28844938f271f1e0c8c51388a5143e24ec20c83c71f2211141d583a91c420d1417b8f1a9f4720e45944fa1818e17727cfc7c716e13e763398d4e9f371fc43f782f91dd53e66147877e9b2728d455a8d929f2f16ec2ff4f91878e06fc2234d939b262c927c7c323079e3e3606783449e37031c0f6889494cf11e45338849165a2ffc5d28bf30cda218478d8bfd0f4a0dc476c8be094cf11e45338f409f0f06a42354f45802e004c01f4f35868a058c1d54e4b91ce244414383af0156050a724c7a90e49300602284f494cf0e7c6008a6715de2cb45d28bfd0cda0de443288611c920b1c76c8be11aa21e947c68406980330047254f338f1616643f74e4b96323d1434b8b929b430c8c20c83c71f1d30067c38c0106f20dc479a4c019f0e19b44328861058e388c1cf8f911b421a2c72586330c62019c0428ae718023b642f98ad90f4a38a26d0cf870cda2184711887308323e547968ed91e6636846a84f338cda388c7994f9590722dda7c9c20f0e293e463368865078a388c30b8a21031a249c41c8b771c422b9c6a8820f17b93e1e336886510c2388c1cf8ab51652392441c8efb0802327462185590c6e3e1c2f9418d944e229450f893b1442249c1918419078e0632330c061136a19827c7c3450756111476784470156058417b80d3119622fa724c8651c9221827a2ca4715920c8c30b8f8f173235445b38419078e0dc47a288729f1f291c5648ccd16ce2e746c9cf1d0ce219cc6c94f8d82f2060c31b85f31f1716047144f899f060eaa7c3c0bd1ab93e161bc8ed88c8b191477c4f839282289a7c0c48b0bb93c361078f0c992718f42de8323192635e4102820b132232344aa895b137e188430f86c3027204fc23f8535185d3dfe329864f18713df61bc8f2786463c9a7bdc347105a17543884f79840a082c6c44f7786ee324e0668c931af133a623f8ccd0dea223400588f312fe071c363853519d13dd62df85c1111530ae61581c698ab16f431e8c548b97172c44847998f3201844f24f7395b62a5c61d4f718ec62e127b7c5c913493db611b823518413dae31f85958b2a1b0a7b4c2030e41094e6bf825308893d9e5f38e2f16453d963d7881a9ec72ca47a58bf49ec30c042224f4386f220da793c3cd1ab7082c1a1496792ce257a508c301142129ee3d28a7b1c7e218253dc7bb10c60b0c15c87250efe1e0c25785831ab522be4ae861f0c421bdc29a8561027222ba23cc4791e4e29ec7a14f1f9c5e2fea636c5bb144228944ca8d2d18da257253dca7b17fa2cb47178b4894f729ec5d98b1b1c5e2cda53dcef51e3e29ec7aa8b411e3e3bd453d8f551ebf2c947178bee9eb7270c3614a7b8e7629ec41a8b4494f71cec7ad8a7b1ebb20d45e84f5b8e763d4e41a8bc294f70c8c39d86fd14f621bc3e28f531eb320d45f74a7b8b86288451289951a5a25744e185fb106a00e452e8ba10c7a29ea7a9c7a50efa21844318c431ea53d5e3e38cef1b993d563d2886110c61c7c2ab8f53830e1a0a7a8c96910dd) (ReplayFast.packedGroup 6 0xd247fbc70704293fc65198ab306460f4479a85d510e6288450f8927195e24ec71083451b8a0eac1d482a503da02ac32a88b71132245c4758ff102853d9e19183d1073e2aa47b3837906ee044c4398a21143e249c696893b07560ea4657832307a20e7c5548dc51d2e214c32a82a71feb185c52e8aa315ca22cc44c88cb11d63fd45d94fdb802a27e27b3c8951e6b0c8c1e88f34912b185c19183d11ece284c50689271272321c7108f27068a0eac1d4887110e6081405582d90d3a22527b3c61706460f446e288530caa31ec7b38fdb10e6288450f8927127631e471083ab075235f41028fcd121e3fc603c82869fb71a5c5248fdb1fe13fd67e880d302860d240ca82050c0617fc23d88909e6b3a5c5098a0d124e24e479a4ff39d2e33f47484ff18d361a7419183d11b8a214c32a8c7b187222dc60f89e31fe221c45108a1f124e24ec7e683aa9fe30c8c1e882d90f9a0ea43cb893d124e293263dc32318f5139e7178ba084ab3d241cf80f9155209542738b289fdb285c4e186c48b2b19542ca4ce183da0a9414344e790720dbc1bd85d508322c545398ab3083e1084209884d073e1a545098a0d142e34b464389c3106a21bc2b386550cae2c6c05ac0b519c215c40e386030bf623c42e388d301ed02d620c841f084222d444d88f5131a071c36487e50b3e139c30185fb016a1f9a34ac5d514e628cc559832307a2371474b88530caa3fc44378a21144a249c69689c316361a544648c3905623fb234ac8d511e6307c0e386949fe31e1c74b85d514e628cc55987c5164a2c6c7e38c390f221e545938b210efe282c39087671646391c58b4fc791aa3f1c60f8d2d0ae23fbe30185fb016a03da7f6c3491fd2034a7f5cc1d10a53fa605485c70bfd1a5636486950ac6171c07b86029fcb342c5f3425581f20e7c5548f491a4e0de45d083771616044c20c8b7715ca2a8c52e836f083e1084209832307a221347e4892712e234b47f08a0d142e321c4e185670c76195432b8fe506f22e8412a820f06923f8e06185ee9fc30e7c554836f06f20ddc5d08fc91a5a25c449381130832107c210832307a2371474b88530c7619547f189bf137a24ec6438fe110dd3f8e1bb837916162b945518a5d17423f8c7f2c60b171a3f947e0c8c918723f047f3c20b06913f964798c1f038e163c3644fe386f20ddc5728aa314ba2ecc12a820f0f2a0d2461c889911e6307c46681c701a6171c34a425586f22e845728aa314ba2f747ee8fd9018617ac5c683490916095c1058255187213d42c78c1e9fc30e7c55483d110a61e1c6e286550c763a5c5d08fc91a5a249c585811308322ddc5728aa314ba107c21083230f8a2fbc5d98fe117ba2a54305877f0efa2a7413f8a0b0a560ebc39281350bce18cc35c81b303a204a27f0c20f0f2a0d2461c8899183e23342b880d30152180a54acba115ce297c5ee8fdd152a038c06c85eb0efe27e425b828f00dd3f26585811315ca2a8c5738a5d0832107c21084130c2e0c8c1e8839f127a284c5108e111f8e3714429886f1f9218ec32a87870f8a30e45f782a70f2a0ebc5ee813502862a543198637014e1dfc2c089f903fe0a541b680fd00293f4e10282869a4f3d9c6938a13124e285c4e18a0d190e24e469689711fa53f7e25a87269fa70f44191834510723f4c32b816902261b127e9c83907a238841028323068a3c9c30b8fdf0c7619547e94fdf9546107c210832307a2124c7258c1e9a4f371474b863b0caa3d9c693892712e234b47e94fdd8bde2e827e9cf67064631e47938899119a0f441a280c31872293420f842110722e845518bdd183e1a6c2f9848b096a2e342c78fc1018a01147eb84c509d93f0606980af015217fc5d94f6790722b92693cd2700423d9a7d4c92b11c604527b3cfdb1a4e28841e888530f0e371432a8e970c2e3f0449488a110723ea434b8e1d0f8a2fbc7b3820b0f2a1e441568bdd17ea1dfc50587210e761d9c131804517193d9e510841f084230e460f8d0b1ecd3f0649e8dc50caa3a5c20f842106460f447108f271f9a081445b8fc1075d349e7d48fdb1a4e3f4a7edc83915453f4e6e2865507a2214c74b86171fa53f6625a85ea9faf38847938fd5840a30ba7e9c697127a106420f842106463f247e38c391e4e0a9c49183af1a52050c7e8c5c7016217fa7e7c4af0bd53f361918f27068a22640558fcb91d6050a7e3ca21138223cc7e38c1e9f9328844e088eb11ca22d4478869b1f8f337c0e386c89e933d2479d4fc586f22ff27e1c1910d893ee641c8bfc9e9303e41cf8aa91e923ee46a64fc1922e0a1a7dfc32314262834493895d12720eac1d481f9050e016c10581431f7b031c1a44fb186460f447dd8cd51442287c4938caf12763e3c7938dc5075619647d888e51af93eee19183d1116a22ec4758fbb1b8a214c32c865b1afa31ee79382a718f6248a7ddc3231426283449389391f620eaa7dcc32307a23ed63288dc5141a24e464383ab075221c443982d91f693ede06783489f6b1a6c34e8efd0ba93ece0f682149dfb185c77e4fb186463e3c1a28faf818e050a77ec6511b8a284c493899506460f446598efd06f22a8c5728c1f11ce313c0a18fad819e0d242ed8fab840a27aa627c5c1189d3bf63288dc5142626546598a1713862834643892706460f4441c8e211f1e3c9c1a28aa315ca)))) (q (q (ReplayFast.packedGroup 6 0x26540668345068e0f1410788af17ba30ac6bc863b20722fba615cf790ba2166436148af8bc217743278f788cc33cfc71788391df621ec129c661164d06360c6869717663cbc0c6d027144627d45108927064603e40c6825316522fec52f8ae71786371c5858be718560dc45bb887b17ea22bc3a487c705420f3410582fd1c7e0d243fa87f10186166c3c68b8d17ba182c69e4c2b90922b945518bfb0b9e289c4528a1f1276288449383231e4e22bc43d8b7708320f1c7c88da107560ea4710834500fa04e409f820518f922be5728aa314ba2fec51189f5143e263c49d8849110e2fd421a87490f8e30ac4d28575115e2fbc37886f90dee18ec31f8bdd1afa22dc81c888b13c61e6c1e2813f1f3610841d54c2b8b862eca457ca251386287c4c78a21109226942ba8621115e1be437b813f027a30ac36345758c86413228acc391afa307c44587cb0a2a15d26f9c6c50d86063c0e385991e29371e5e18b29144e229407c88cf16ee21ec5f383231092288449383771b063c9c5fa87c717ea1d245728aa314ba288c4fa8a211a5a287c5d985c30bfe269407880f30df21bdc6e3888b05f235f42cc87f49b8f2fd41bb810315ca2a8c52e8a25138628844938eed1dd618fc3648d7d020a40d444548cf88320f1c76742539e7e409c0c68df70b9e03e47178b1d04a619866068b2284a7289c4528a1f12762884493884906462c9c43d8b151df610641e38d7f07560ea42228345055204e409f82cd060a034c467891c849f0f1c129418d9e8203e481390510b9e185c594818d16ee21ec5fa8e23161619b451189f5144237244e78bb317ce1d243e386611b8e2e342cd84cf0fea093c39b4dc78c1631fe2f58fd9091631fc5ee46618e922c2c5728aa314ba185c2e78a21124e0c8c6f98b8d0b36133c51089271e4e28944e18a2313ea34b46e386610d92063c3014df38c1617bc7ec80c31be62f720c6c84906e20632330cf9b2042151c3304dc7944a270c510892706460f3c7478dc70689388e07c902720a22ca430b85cf144a270c51189f51442249c4e78a1f10920ddc0c68b7710f62fd4594866d1c46185c49d8be70e921f1c5fa83771e4e360c0818ae515462b9c52e85cf10920c8c82a90531f361e1c43383c5193a0eac2998fcca0ab2fd40818ae514ba01e40de8eed0d921664330505395ca2b9c52e85cf083e3bb433085330a86151c64e8f9310ce2f743d28beea0a319b47178df715e2350441a8b1510f62c9c3ae8751162e4064590504f896a1852826c1390c4114e631085390c4d412e02284f0a09306bc31b5047838e22d447a50458d9214fc362504386f2298a820c5110ef940fe0bb80bd01d13a3e1918e8e9e5f1a5c7974fd39fa60eba813d0271a9940f67178b1e9e4b1a447928b1ca07740bc43750398f4a219a747c3cf1d1d40de2a38c38a06b08141a35033982e2c8a818c7a50e49360e19183cf1b05409e42480f9204e2cac2ea887310de106458a887b164e40be3e38b22a04f03e4813884910de21cc20c8e2f17f62ddc43d902d97ea40ae3e38be6a0530ebc13f877ea04f1a5c7178bb2a04b0f4c42982a70751408e210841f183d408636286c3038e150478a420d8f2a0832789c4191e2503e607c8fa2a03f0e0c41c501d81ba062280dc873083e108442a88510d86124c1e98541187540663058fd8a02f1a5c59b4fa3968a3e8c58850118a9216ca7d1c8350e9a2cfa789c3cb1daf07142234ab99572004c00b8015139103e607c8f3a8acf144c30f42558c3e188409c813d08fe1b0c2b08f1281f309541cf80f91552213476b8fa3163e2c7432090091b8a104c210841f0832283450b8c8713862ca458a8b1f163a1a445398ab306de0dec2b34fa39dae095407c83791f4640445e85015995e3712808c39f155240245e14fa39dae0de45e88ed706de0dc41bc837701f20954089841f0842104c1cf8aa9109a3bcc5518ae516ee37145068a17190e270c2b34f138bb21b14361853d1e253a1e3288e868a6b107c210832317422f0c7798aa315ca16f43488dc51426283450b895d12aa321c4e1861f0c4221bc2b6847f0272226c45a897f11ea145c0e385350d8d3b5e7d190111dad286e51084cf1435404e49d8ff0a02309541cf80f915524044804900c9e173c1424986c5117605a478550118832107c210841306460f44426839f201a19046e28a13141a285c4938955190e270c63c8e211e4e0d14102883915462b948088ff39fe6031434884930d86307c61c888d0a6a172430f501196ee2b94551869116160e442b3500f830204ca806c8391785402e39d8720a01319043488dc51a6e21ca6a4c6511b8a283464388391a9221ca803c51712fe0184534800aa00b14d43614f399e72400641c8ba084ab09545968fc52001400e0ca80b10285400612a8fb89fff1bc43a187109ffb065c7e64ff181560ebc7b3c2d7050d095612a8d4c98f70c8c1e88dc510a6151c63d8f4902ce05c41d58345124e24f2675c32307a237144298547124a3d240b681711d2233ac08c4f498cba22644d9492584163c9c156892504c509567a48617064603e41e8839f155209547b38ab314663fc42ea88731442287c4938caf1276371474b885307560ea432a82a71166232c47e8b291fef0dec7fb88349ff700544d84ff7854e3fe4069834903da3fda7fcc0050156) (q (ReplayFast.packedGroup 6 0x281a826d04d06ee2124191902b10de28844938f2d174203347868347078a083c5ee8c7317dd41361bb8a6285b3413482c8a6315462b945bb841905b141667b18bf520af36d45c5504d9ec6415c8269051909210648288f4d10e5415e5fa8b75171641563b18e02a0a7182433186310dce14ac29285b4a07b3cec81e894d929a3d8e1bc837116ed2536824894d10923d8c3e390529ec721c451388a514c63d8a829ca6317cd253620c904316ed0b667b183c712a2253c4a689271276321c7938e2107560b641d45051878e3d82826ca6316ed41267178bf4849f2294127503d90fa405a81ac1f1050d409e30390218cc63f627b1cb77078e3d8a127cbf5049e2dd280bcbfb20862fda7cfcf9f16e940262678ffd8e6220b42fd4f1386fa3c4a6fdc7cd05f237ea7fbc65707aa21527fac3d31fe71e4442941059a5a26547cb81051b4d374e67987891ba631827d1c48b1b553cee79d8fa29fcf0b4c16e82609fc30c1c15683d310a53f4e20f84211ad127b64f687d29bf737ec4384fc981ee17fa7e3c37d038a112a7e0c78d0fe13efe37c82350e653ef6242854b09753ed681f85f29f672cec7d5d01716913b5e20c8ed69bb7376c3634fa79fda37127cdc9c30d8d22b645688b29f2307140694ce999d213aa74cce991f213e562cc85450fdd3e46392872110021d9c60d84b89eff16f42ec4f3b816a3cea7bcc4c71c453d2e33685ee9e8307e41434f3f924e0d1279cc0cf09323cf279ac421083e22ec4c386590cb63cf46e3879105fa1d842ce87f29e5f083c7de8f0e9e4b0c8c1e88f0d0cb2196c79e818d018e1f9c7cb4eed916e245c1e883231dd93c6e1e88849124624b46438a1910de371442987cb0cb2196c3c88f3c9e2b107c21088491df9145620f842107a20c8c1bb83cd1d2231a41a290231e9222cc10280c50b222244262851485b33354438820503320b6444749eb8646283449c83a905b20eac50989271b4201fc45a8c1f122e23ac7df85c113d6050c1028fb699fb33f46e24f0d86ee35b2785ccfd06893bf672590229ddb31a47fe8fd29c1f1f3c2668e0f1a153bae25a85f09c4717142fd4df384a21fd26e3c2fd0f221fc26d0c025004e0d226a6cd2d0c0922f64248873084222f43f386049a9322dc1078d2793c61e5a674cd2912d9324e097813102fa078a44ac5bb0bf514d64aa89bc879b0ddc6c18f2718710bde1e38f4a84ab1064439418d86460f347f341618afe14c207cd0490c6102d642480f9031a21344428435016a2ca45e8825506ee05845d082f7178614d480442f797a219446e28a171386283464389391426249c4ca83d110920c8c17b887310e20eac1d48cd50d3a0b6477e42f795ca2a8c52e8bd110920c8c210841f02263c2c24983490bb63eac8114161816a2ca40c680f9109a221412a837717a210d41e8811305ee3bcc6e28a13141a285c4938939190e058234ac4b50ece19863ce871e85ef02d4594818d01f22134442825517a20ddc08985cf07a2212419182f71442287c4938d2d195e24ec6e28e970caa19848128ff50755198605a80f9031a21344428b2904aa0bdc50f8caf17a2173c7f042f7816a2ca40c680f9109a221412a8bd106ee044c21a83d105ee37145098a0d142e249c49c816193862124439841f08422b9455183231e16124c3628349204622ec102820b122223c40e381611f290bde05a80f9031a21344428b2904aa0ddc1b78bb317a2195c32a8849022621cc20f842110de173c5728aa314ba10d41e883231f923f1c4938d2d1f8109565e88b2907a22124191825505ee2e847da8d4884ab2b945518a5d17a22ca421a83d110920c8c12a8bc31de61a448048dc50842107c5098a0d142e249c4aa8c87138631a41a28f27040a3fcc78545d5911a408a05ad03d01f2063442688810fc2221421a83d110720de41bd8ab314e602d458c86511b8a284c5068a17124e24e464389c30baa198205ac83901f206344268881110a10d42e7837914662acc1bd83d110920c8c05a8a21143e249c657893b1b8a3a5c42986550d2a40941d583a91166232c47e8ff68d2b173c4248421083e1a5205ac3790baa0dec5398ab30fc20f4405a8dc51426283450b89271272270c330c84910e6107c210832309261b0c41a86c51e16408c45d834911f623c44c381c700b601740b0859f075e1d5c7d940b5909221cc20f842110de173c5398ab30caa195c58d86951426285c69689c3016a20d217bc8491e7109562e788491a4e3cd42e788491a4e22520c6cd4d204e03e40c6866116522fec17b837106ee044c5d08b77144a270c50f898f14422654424832319262f0c2de863d04aa2692649cbe715462b9c52f8a5d144234b450f8bb30b7617ec4d284cf0de22fbc5c68bdd18da1e9431d9039193a12cc2928c7d8e4a30ae5058782915f033c6d342f7831a03e4813866117422b945518a5d17f62ca451289c3143e263c5108927132a21241918f8f05ee3c945e185bd0c7a324c4d2861f0c42144409f813d19d22fbc5ee87a50f06282c7d342f781f2409c0c6866117f6044c59488491742185c78d887b17ea2f9c5d98323109228844938f8f115e0bdc7938ae51546297451289c3143e24ec69685bb0bf63e5c78684d31be62f745f7863b0c9e3dfc81c8d7d20460f144729003075522be5728aa314ba28944e18a21124e) (ReplayFast.packedGroup 6 0x212481183cd879a22fa246c93f17650f365728aa314ba0f443038609171a2c2c3b080c5079a22443c78597091a214c7098c00952b151c28ac8b71a4d11fe824847f0a290be60b3832307a23684424839f18d20d145318203040a2b945488c391afa22644c4890f119a1c84143873b00f201f417c8dfb05aa3f342ce82610c8e011483745158a2a0de45d9451594c62eca23fcf3b047a41241e8884906461af428a837906ee29745518ae51616077423f88731442287c657893b1b8a214c7fa83a907561e1c3c7827f02ce30e46be8bef11aa243c23e8f490efe16ec3c1858312ba07e445ec28705961f7223ecd2d0b8604f409f895d01ee07e4302847d111511fe28a837906ee2c2c5728aa314ba0f44424839f08fe248c4968f1b190e28644378dc510a63fd43e287cb17de18ec3c387891e4a2a545e1447f883e108428a837906ee2c2c5728aa315ce29741b783d110920c8c23f8ba10b7622f45108a1f144634b4657893b13ea37147fa86fb0cb619643e58899116e23ac46c89171f92191c7f883489f9316ec0638fc89fe30c8c12b820504a20a1c3fa83af0ac6400c30248bd8b762124191886f0f8e1f2c0c680c3018e04cc3f3804f09c21bec5098d2d12ba181423e88bc8df721246e28ff518f1063681183d110920c8c0c68349040a083c63c8dc5142626544ae85df08ee1bea63cc65b0cb23cf223fc51506f20ddc5858ae5154629741b783d110920c8c1cf85cf18f22f0c23f8a1f144632bc49d89f51b8a214c7fa864b0c9a1e1c3c48f251afa22645ee87cb121e2334809834901a600147f850138406095c12887250fea12d42c88b8c88ff170c424886f0f8e1f2c23f80c3025a03bc2ff899f195e37147fa8f2488ff408c1e88849064606341a48205041e3c946e28a13141a25744aa86fb08fe187a792c64b0c9a3cf263cc5cf06f20ddc58588c50cc6030c07185eb0692080c1078bdd204212dc54c8c79143e32bc42987870eea1c8263ccbdd10de1f145f787a9152914561e888490646159c63c83451e4e145449f88731442287c6968caf1276298c6e283ab15ca2e8432d86590ba6191c6be85ff11ca400a49fd073127e170c8388f25143e32bc5318dc50c8e2e82792c84910de1f2c63482051e4e0c8c1e8834518f2408c5318ba11f1e031c3238f3d111a37142898eed941a255430f493f883e3c9c1918c79109224fc50f8caf1276298c6e28ae51742196c32c8eec927f41cc838884910de1f2c20f842118d20814793832307a20d1463c9023127e267c5318ba11f1e3c947258dc514fb250450c493f86460f441a28caf127637147478e4a8acf0f444248323124624b449c8c87143221cc4378dc510a63fd453187c50f962fbc3c3878f14ba2a8c5728f3d02ce40a228ac3d110920c8c35e83450186231428a8873143e32bc836451586460f441a280c318d208147938c790b9e21241cf8567143e288c6578a631b8a2a8c5728a91178618ec747864b0bea35f444c84b5121e23345c690130a2a034a2b3c41f18d20814793832307a20d142e78a7d109221bc3e387cb0ace41ac2e1893f20e2408c839ca63154541c65318ae4927f2324488828720de0ebc49e893f12ba261437d847f0c4d41be09f813901a5159e424886f0f96107c2108c69040a3c9c19183d1068a31e474880c520d6170c8378a0d12aa298c5518ae5117e3cf4448864b0acd41be19183d1068a030c836cdc50c7617ba835ca63178541a63c38720a0cf1d345f2506586f236d27e9c4cb1fa5418e2ee90619936260282fc1dd0dd135b61b98d6ca0bb16ec58c5059858e101a81ec4f9090612ea80bc849183e408c6fd48c58cc617ba356c8c50d5928d633e8864929b3724696900885b332442ee423d847a2ca459382d91df640ca46bd02f10e10b6611e8b2b1e762c9443e8a35156a096e78e867d20c908f611e825b1ec6212419182d884b708f481e825b202e3cec4a6904311ae2eca82bcc5712b1235e5738a5f0d422f0c33388d6a0a3027404d87f49f27212420f87cd10e132d63dc8cb49e5b2bec61bc1dd072211a252bc031177e295c6a8494da08625345d94a5b82fa1bba4a6cf3b20862e348308bdd041e1d845728aa314ba21241918f2d174216ec24e905d1442273c4ca892712ba417c7c985dd1f6e1bcc37a878d186d00c682c87a5005e00c439246cda0c6028405286cd0ddd096e5fa837920ad08f611e894c849f3d8c1278bf520a22dda127cf6314c63d8c4248b750832380c4398a21144e249c127423da07a08f452d904317f6096c5d9506195ce297c830425b95ce297c350825b1785419678e8ea107fe38f2831c0a1014a1bb282dc039006a1802826c53d1e79296e5fa8bf717620de452d8ae30d422f046a88ed917b508f681e9049202e2124826904320b6287c5d98f3b20860c8c4248f2d174216ec585860d15ce297c27089cd19ba269482e8a21144624244fa823d20c341645f74d618b3a0bf6030898c847b2c2c0ee8ae515462b9c52f8a5d10920c8c35e8bdd1542083c37986f10dea417c830836f1f6e0bf461c8d7d115624044c4888b0066031c6b0834905ea0f1412e8469047a104c03e859d1bf50bf615082fd0f1a38f43fb858d0ddd3ede19183cf1f6d41861918f271f1e0d1c61bcc371af9417e24f878b1f254176424905ba05621ba82ccc730802))) (q (q (ReplayFast.packedGroup 6 0x1bba46ac1dd072204ca3f3cb6f186e2c0a1e6c87f1a1e076c1e646fb8b7a188230cc0bb01d1164618b8820891b16c463b43cd88d62054377423d90f221920fccf3b047a063459383cd165207e45398ab307a22124191848d0b22284c50689271272321c1d483ab1f2633540cc8c1f11ce244467083491f6e031c0a186a1163516465398a3315660f4442483231b8a214c7fa86190cb2196c44c88b7187223ac47f8591124e2c6c35586a9106a307c7c98a1f12760eac7fc81428b23212449e8a2107563e4c66a8199183d12360fc8a3315660f44424832310e6288450f8d2d195e24ec6e28ff50756191c32c865b113223ac8018f97163507e65948a331566212435e88d707a20c8c5108a1f124e32bc49d8dc510a63fd41d483ab0f1e1e240b38899116e3d2446688ff0c3625740fc821506860d241bd906e88fb1f2c265899c879b2c9c59483cd091a21b43458419162a107c2108b2714e628cc55983d110920c8c35e903306f62bc458d86a90d42226c58e896b0b222c642dd86fb14262654696895d08fa20d4270874511aa313c6d587e708ee135c30048d58df6283449c8a1513ea284c493841f0842226c4c6902311ce0f4442483230cb2196c63c859d0f221fcc15482a3111f0d247d783ae8b23077459386630dce16342c88853142a27d423e87ef20421d863a88b208b232c9c3c48b21164a408482943cd96522c9c1e6848d90720dec578860d08f90f365948b27109240cc1bd83cd091a29cc5598a331e3610841e88849064637144298ff50df6196432d87890f9630e445b886f11aa23fc5108b1b1a5a16ec7e4895d069207be0f78214879b2c9c42483cd091b2834643903a88fb373c58b43cd964e0f4442483231b8a214c7fa87870f1e1e24590902f10de288458d847d124e0f3223ec84910de28846968a7314662acc7928c6f16450f3658c8a3315661af458e8f49204205c43ba8f6906910be641b820320150a167978c1e84b334b43004257819a04520c6c23d07a2212479d818d2092410c52e8aa315ca095c12c83cd05f20ddc585860d0c122e345d98ba10d561aa41428a0d13d6327a142c5bb07a221241918dc510a63fd432d86590f1222644598c3911d6307c7c98a21143e34b44ae893b07520eac14281432006001c30084cf12ad0f36821847e85f3410c12c8ae5154629741e88849064611f45098a0d124e24e464382f918d20d141d58f9319aa2e841028199079a307a23ed043091a09665728aa314ba1af4436847f04b20ddc585860d0c122e345d98ba10ec21aa437d8a13142a26544fa8dc71e6a36ac79c8da684b32b9455183d1064609645098a0d124e24e463483451e4e081423e8ba11f1e2ecc3548f1488fb093c49f425995ca2a8c52e884904b2093c37d425995ca297435e8ba10c0e18245c68b0b0ec201146754257a092410c12c859108fe41248218ae515461a2c1e8884906462f0c5d986ab0d52095c5068939190e0eac438813513d6328c5d0425797863d8c1bb8b0b03ba2b945518a5d07a221241918dc510a63fd431d878f0f121b9c5ee8bef0b1a11f432d8899187223ac60f90171f26095c5108a1f124e24ec1a48faf0755164612c904920862b945518a5d07a2212419185910d4a1a9c30c8a13141a249c49c8c8718d23c9c1d48f93040a223a30cc6a70d4a0f4442483231b8a3fd430c864b0c9a0eac61c8941183e289c7c94591a092410c5728aa314ba0f441918bc30b22284c506892705f20d145d080c3118916468249043091b2b945518a5d07a2212435e8dc510a631ec3c7865b05f2248c24685678d562eca246c3d110920c8c7d88fcd1f123e4a17cc3d110920c8c49c8c8707563e4c66a81991f750966824904305f21234509892717661a84824904306ee2c2c2468a0d127228544fa8a1308322ddc0ee886d15ca2a8c52e868b07a221241918bc317661aa42c885670b76256c54882590f1e1e4479e8fb704ae37ca548c5bb15462b948118bc3132a107c2108a5d1092163437386690cca2a641508a9120460c8c7d68f3c9523239c191805d0a7a177c0638e4b028607e41d742598fde09643f945679742198c2b3459188322ddc5728aa314ba1af431d8f350acf1b9c2c6856717ba2a843c487ee8acf11f45f7448d95ca2a8c52e83d1109237144298ff50f122fbc2c8848d17b90be6824904315ca2a8c52e8849073e2a4417c892d143237147fa85670b232f0c3528f248acf2fbc246c63b08322ddc5728aa314ba1a2c23e824f18f111f65d08fdd0c66408481f81dd20a50be682183d118d2081417c8a0d08fa11fe3508bb288fb24e4191834501863c9c20f842115ca2a8c4248bc3118a2e847c78bb30d523bf217ccf2715ca2a8c52e83d1109237144298e8f0f1e3cf4127c6a91765063611e83d110920c8c79d86bd049e11fc824904314ba2a8c572818d10e6288450f8909124e34b4657893b1b8a214c7fa83a907561e1c3c78167187235f446a88e505f20ddc585860917662e8423e90031f2d06368218ae5154629742468377161618343048b8d17662e842dd818d1442287c6968caf0bf6132c37d418d9e3616ec424886f0f8e1f2c0c686fb018e284c3f389a0891b410c1e888490646159c6348345040a12343038609171a2ecc5858761008a24fc3e58591099621bc64584f2927f107c2108ae51546) (ReplayFast.packedGroup 6 0x5400b803c822f2e845d985bb171a34a430084cf17cd04565728a5d07a21064210884906461af41bb8117019a3c34491892b125a24e464d88e31432371442986470cb2196c3c38477171a01146a58115039623c447988e51872400c78c411786ee2b945518a5d07a2107c210884906461af45d08607171a2ecc02281171426283449389711a5a24e46438c691e4e0d146c18205018603143f38bc30cc617cc245825f09da337c77e425f898e132c2ea4117808a0ddc5728aa314ba0f4420c841f08421f8442483231b8a214c2a3825f124624ac49c8d29190e238c2468d4b022e032406284c50b861f9c350895b0bf61be47e9886e898b151c32e8f49135e0a9c4729003075d12360b681cb11e223cc45d89a70d52132c745865c84bf21241e888531b8a0ddc19183451b060314262404f891a07e479d839f127e21341e6840910fe1b34209825f009e31ea12fc48d073e24fc42683cd081207e479d825f148d12360fc8f3b073e24fc42683cd081221fc3668413091a38bc0278b0a891b07e479d839f127e21341e6840910fe1b341e88419083e108419186bd020601342468df7019a3c345518ae5124624ac4968d2911c628646e284e70c76196c5c68d4b0372072c37488f10d1622ec5d984cb112912360fc8f3b073e24fc42683cd081221fc3668103009a0ddc1e883231c5e2e842468b8d0c3a284c4938d2d18d20d1410280c3018a2492520c6a51a1524964628bc314ba2ecc3f3c5c3193d18765d0861d124634a442483d110a60e7c426840910fe1b34081804d174212345c6804515ca2a8c52e83770d7a2ecc5f3874f124a290230ecdc507a218ec1bb861c89cf0f440fc88491e763714429863b0f0e31da1e6c93f07a207e442483231e760f342738c371bee1f9c5488bdc986f10642098c7e8fcf173c1e888490646040c6fb80cd1e1a248c495892d193628646e288530cb21e1c3098477990e10645bb887f15ca2a8c37e884909c216c43b38bb3103616ec3e285dd12b621bc23b84a30d52258481144e7879a24fc20c841303f23cec273825f0fce3e1461b47e796de21fc3f3425f87a2106420f87e110920c8c6fb8f0d14ba2a8c5728b7717ba248c496825f10fe321c50c85b11b8a214c31d86590cb61e543728f3d0d163f92273c419082607e479d84e718ff38bc61bcb7710fe30da273c3cd127e0f4420c842103f221241918f3b0d7a040c6fb80cd1e1a2b9c5bb892d009a28646e288530c761e1c63b8c8b17190f3649f81f91e76139c1e64c7b96163e14581499d8832107c1bb8c7f0c0e31ea273c4191e62104c43f84e71c5e30da273c4e706ee0f4442486bd0c0e38bc5c68bb3008a26744968a1910a633ac492874f17cd33ae4968a19124634a45728aa314ba2f9c520cdc5008a0ddc424874f1b4233aa4cec04515ca2a8c52e837707a20c8c6c18f27068a0314520899d1b8929061e88f2715ca2a8c52e88490d7a1314429899d942628344b88c8717ce1d3c267899c898b3c9c5728aa314ba21242a38f491fae3cf45f385c3098a3dda1e6c93f083207e479d83cd1ec629045608b7716ce3b645b78d551b6a2d926aac767096a3f6431d86791b8a343c5098727124e080c63443cd83f23cec43f841908260f3452387e71aaa3b6461b4a479e7607e449f8419083e1f841bb8c7f148e31ee12f8a4d18f62f7212fc37707a221241918929124624b4450893914323714429854718f629745728b8d17ba0114107875b0f2a097c1318fe11232246c4878c3902ce40d41d74c7b9db236d45c24a47948e31ec31d8d279426371263fcba11db22e6263dc377124e293441c8bdc948f16c41bb887f07a22124372868b148e24a4491892d18ae321c50c886f10a61f143c3881b0e7620dc63f8be6948f0ddc693461d864631ea1e6c1f91e7621fc209861d1e5a0f345238d551b6a30de61b8b0a9aab0dbc1bc846903ba2c2a693c32307a231ee7f18344948f30dc57c43cd8ece16c443f86cd091a00ac02683cd03ba209437783170cf219d4037461d9e7607e443f86cd02060ddc026861d14be291c2468d55106d18761bb90011e7607e443f86cd0206013449f861d125a28646e2863b10920f44429878718ee0ddc63d884907a224b450c88531a4e37126d0cc6f1e49349e31d841908421af47f18c8b9c5e2b941bb892b11c6008402285471a9605b40e58be711e61d3c4928c3898f720e45c64c798e9a20da63bc87f0d9a16c43b3850d0dde209440d87210b0e07541888317002a08aa30ecf3b03f221fc3668103009a0ddc49f83d108260c8c6348da1068a080c10280c3018a31dc63c88c50c3a0f342f7863b1b8a2834390873b06ee21241918d2912b631ec6938c9f1915349e41b8bb2993f1a842fd8039099e131c2658adb0ba9322e1bb8837178531ee5c08ac315062e1c5bf86f718de17521e6c87f0d9a343c33c83cc98f30ddc800461d90fe1b341e88849064623142f7863b0cf219d46e28d0f00de283418b8939190e11ac16486df04fe209441083af0e761f1441b886f0c3a2f0a63bc767091a3ab4390493f83f23cec78f84191c5e24fa548cf0d12462a4454cc5bb17652a466b1895a93d71ebc430499d909213cc2788cdf2099255e3cf8bee927f2ddc43c8ae714be096c5f7404f83ba0e4423682bf081e061c0c186ef026616c402748d78b5e)) (q (ReplayFast.packedGroup 6 0x3b7e0068ede9ddf00347774089801a0222644c00d19113b760068edc949700345254087801a021a01ec00d007929e60068a7881170034045403f801a00fa020c00d008138fe0068e3e9a1f00346874e3d801a38f2727c00d1c9d3a8e0068ea29c6f003471b4d65801a35923e0c00d0f81336e0068cda996300346584d51801a3542503c00d140d32760068c9c9aa700346a94c49801a312262fc00d18bd01be006806e988b00346224c27801a309a623c00d188d299e06681c52052408408c8a671156011a838c8470d4221ba837c60b025541b62a5852ea0d70afc18f429f853e0b22824d049003e27e460689c4a0af0adc14d505387fa0604432504990f60ff48248862a09b06040f0504993d2410e3d2879f2077007c4fc8a0f1371096e006825aa06b1aac20e8874a0671a5c361502f893e125c23b456f8c0215bc2ff425b90fa096a814c209064a0d1a67ec38f06d9325667e8c688ffb06ac080475b8ffa1baa16cc75b093a325416c502187ae08441a55017899e404e2e1868d0bf5068609e841703414006386853b0a313fe635388729fe70f8c064834a9fe3199c4304fe58d52342a7f1c251003d3da612382ef1ed13f86234846510322202792c5c31e490b6610782d9105e318a379c4910de61c42792c6a10bfd3aee0dc8e7894bf107461d4a55908e1a844394a518b861a342ff400d801a297a35bc6511b5500360068a511b2e29520c9c6f70df22242016c631005716243be40118322064c439400d801a297a007ccaf129d0036008800f001a00ac4d88f25005a20da017c84510a500b61b783790d6d00ae008800f001a00b44ff802b003e3aec41a402b871e1da4015402d801e0034008802d1a822722016c02d005e3f5e1c583569fa70b6c7e94fd583e607ac1a14fd3859e11127e6c5630b413f263f6844c9f87125c2ec4fbb8c8e210c42a4fb18b7a191c2ed4d5b87ae356a7d7c3d706860aa42224fad878a0ef27d4c6511b893e3e14b83c29f1b23f410a4f898ade1cc27b4c2e70efd3ce61ed84449e6b0a741e04f3184163f52797c3d91f193cb635484cb0bf51ab64398cd50d59266606689991af50b66107875b05b13c9e78588529e4b1d3452a4f1f90f6218a78dc3e11fe5165e2cb8c3a9e331a4442388730c42104c09a83bc9a8721ec6a14f158cb2214277ecdbf0779250e34c8fc287cb22644a183e49d771d1452a4a3987da0eea35bc6b714713ab61f383ba9caf0b9418e4e4b909210847494e13889605ac2224dfb8a7a14fc6d541699bf6111c0b681691b4d37ee0b9816f1b4d37ce3e5869b10dd11f6354847c9bdb1a346e64ddf848610ac1b64dd3852e1dfa6e3c8491bbd1c066578851191a269438085d89b4321046b7402b805600bc6d04db1836a06bc1df4da1863209f26c1cf7511f2084a6aac6f30dea222a16cc49d18c60d1c41682d89a970c0469dc8410f8e395a675cfa9068d32fe099812f034a078a453c5bb114d32a60e2889d1af5327e39a80f31ed9326e24f8c8b892e30ba63fc95b141931ee0dc86c498ef160431b4c658f521e9c0374c3781ca0d52616cdb10e692a4626884d31841291e201840500dd275643188610806101463249a790c6218439081871a7526761fa83f71c7e01bc2ac8860927f053c31b492b8906137a492c2bb0781238e1de82b907851f9e0d186e68d7f089c390461d87b60dc410785d5939e249c38784ed905e0d0a273c1a903bd135629b84a0898f415c38644c5844e1ea43d3835306ae060c037448d8dea0c944ae4477841230b2155c3e10f2a214a142c6f5064a2692128c8410f121bc439e87c7091a21c4437819f08ee0a143988e271bda275c6e480290a86273465789f318c2214c82887ef0fe205cc15788b71afa337c21c891d11760c0c1288e3915450a163e38841091a21c423b886f0e7a1bc43c482ab13e627c44e78caf18c21c34654885110a6150c0b982af050a20d4572428580720a12155c8410f8e1234437856f055600e44388477033e1cf4378878920a21fbc45d889b130e25ac262870d18ae2854428853f0d7e1672262c56f08e614f426a86970b3912363e3873d0de221043c48a21143e288c4e78dc9195e27d4630870d195233cc6e9885110a641443f882af03d6150c1678173187222dc48d88ff06063b5410942ab8f8e1cf437888410f120aac4378a211446273c4fa8ebb0e190aae2678acb099e123452482aa891b00e43e3873d0de221043c489f313e227bc4e78caf190e31843868ca910a2214c43882af093605cc23b828598720a12155c0390f8e1cf437888410f121fbc3f8859709c61c344e58c57190e2854438885110a611dc1428173055630e223bc7c70e7a1e2416d82d119e627543f843cd868a32442ed42858ade067c60f425f818a0c9c1a241178bde17c40c38cbe822b1dac025850a809f24fc1e8884d083e108420981f906463cec1cf83cd081221fc02781151c5e297452f8ae715462b945ee820f04be31ec306860903ba0e4454e8b8d174211b424e875b057e0c442078183025203bc07e80fb022e072c4e589230abe0a14388425f8fc238bc5ee83d110920c8c548899c822b0e7c426840910fe104c7178a5f15ce0454585860d0c1207741c88a9d174211b415f8311081e061c0c1812901de03f407d8117141a37143238bc3039616a43588ec48397) (ReplayFast.packedGroup 6 0x2b6463a8ac50ed60214041808100ca2ae453580a5014628ac41c8add181a2b3457185bb103e1f145778e1d10821a5c5108c6d132a0cd42ed40a1810a020c04080651c5e2ae204fcc75158a43b46818ad880cf02940518c3510f62092032d0d315ce444455a806506fe2b02032d0ed15b2019c1108abd00c9019e0338c75158a43b456c894b09522af4877406795ce434c8888ab507062ac41b780a1013e03ec8614065a1a60dbc8768ad900ca019c1a9872107fa30d485587bea223434c1b78c75158a43b456c80a3013e089c3b5827c9c6f00641108e369ffb1a5c26784eb1ffa25b26c2c1bf1b09443e1fe8f1ea21b32346d5510594160eea877d0ed15b21c7c56fcadf215743b456c87870f4a42aa85dc60312d233c2074c01901d130d68768c34a157018c5754fa380360562031cae719962bbc3428ad515ce018c5648acd0ca243b456c80a5013e386c87790ab1426130c30789950ece3e8c2844095908a0f44793406395ce020c0408085012a2ae40318df71561413e2f9904f0bdd37d634d8d0a80c7018c88290ed15b237d410d894b01b242ec41c510b848209ca6fad10507264414051809f1bde09f204ad10521da2b64113809515a303944ecc39906ad02568768ad9012a2b744ec883494630e2c1a940958d0a43b456c904f0d0a43b456c9105044e28c2031d0ed15b212bc8828685012a17ac2f98063044e0394518c7230ed61852031d0ed15b212bc04a85f30bd6006c56e806301d2182c7238ac4812b43b456c84af220a02543b5872315a2182c5588df71be9025604a90ed15b2021426e8a3115bd44261e88852a20f0e541a95105956a441456e874d15cd441641a8ae6a15f1bc4857510383fa08b2671cce30a0d440630585eea1ff03942f950fd85321dfa87dc3990c16039475a42d1888e11341688304a1f3263c30f50f78dea07ac3874d879b0e08ea769c7d11da60b6c87550f59b9621d2879cde310e143c63288e1aa1df1a5c2dd86510bf63a0c70d50ed95ce365c56e50eb8de21cca874c1fb0459439e1bf8ed8a1cb1e346be50e38f3e219a870c27d04f607ec11846cd8f3e2182342cae70d0a2b243668ac50c0e42aa86fc787187d433e16e8c1e8d9b2b9c36686851592433c85550dd8b861a846ba46cd8d9a2b0443f8ae31b9e2b9a700c29b2199323e00c81588d9b1a1456486cd0c0e323a342c6851c02183464750db90e6066c2ff47e3908226444ca8c87142621bc41a87e31c3543661ef8e178cb6215224cc65909321762700d0ab15cd275617d89d49ae71e4417f87f0986b385c56c46858d0a2bba48ac70109451a163428acd014a028486c89150dd61a2c36685bb1442265469685ff0bf6130c2dd8ab10b9e029404f8ae70c2620e441a81090e7630d42ee4915922a2bac42090d91562028c050863b15ce1a1450f8caf1b8220e46b988548d0b173c86c86cd0c262b9c7008ae3122a2bac4208ab1014602846e08839106a2b041b7873b08da39742098684a1b32b9c558883907022b0443f8ccb99962b8a86bc0f30d5617fa7cec5731f3933466948c8719a143465108a1f132a32bc69f85d89c0b21141e58852922b381448a50cb8a5a18c248ac6cd21962b9c8698915156218345628dcf21a143563ab883aa1a720e457350d195be1e7c57150cba1962182867c6091b822ac2866c7dd0efd432e3338094a1931d5c41a4fc99f921b22863c1bd0d89431605f86329a1b21ec68650c381ae04a2860c2ad088942fe3cf8d8ca17b055c1e050bb8142027c1b780fb02510bf617e859ea17326242cf4f2d8f123cb438650b793b6288c70e50b58b763752007c00f088d42ce0ab8636a163372c43850af8ca212746b5870d10523cb662b8a1510a12826191837714113c5e2e18f1714a91f2e6948c871e5a1f2c856c82910dd0cb6449832c9a7f122c69f8850a1572b7441a80a5013e021439d874b12562b12854c0e50bdd0d1e388882f068d24ae286892b0a1d429e3d384ad0efa161c24450a587120d52851c319103942862008c26a13f0fcc1dd509d85321e0a84ac35706a6060c84a509b86a642661f783f100dd425e1ab83530e421c8c0c18559212b0b1c03750938e762b742628720a1230a5c1dd82f10efd423e42888550f1e0f546be508d877a0f0c0c382b900dd327e6338d291ffa17ec30187cf105a17142e38c9e9ffb319c6948ffca1171c0c3cb5089930a2892843c55b030e01ba2e5c5c90b9542164c788470c3e1bec439856d032e02ac0b182df116a22fc60f88eb11223c3c0a0832913494206840867d1c7a336c841c3f510c53c26313861f032e059c784508190ca21841fb8cdaa0ff309c2028864a0fb17cc38e835889db273c49384ed0e2141ee2d886070dc936463c98d90928b0f441f08423128a35f22c7c5950d861b142c7816b187541e643d8319104941de4388cd500220b4c60f50758b6221fc37747158052009c38a4c7798ee18ca68ac0cf20e634546d349c79562005400b8013138d16662cc864f206541ce0e186530d8940a627f8d589c4712746bb49d585fe30ea239c4731c45003600689d4933b00344ce4a47801a291a0e5c00d039532d60068cb498cb00346324ea1801a3a82773c00d1dcd131600684c4934f00344d34117801a045a781c00d1e053d160068f449dcb00347724f1d801a3c7253dc00d14f5))))) (q (q (q (ReplayFast.packedGroup 6 0x1844f2879a94fb0f444e28a7d075546861c8836ca33f0124139519d84860db2367c6d30d9e17aa8cdc30d04e5466607e836ca32f14b43be519587b6111a8c9c393153a04aa8c8c4250779463e1718820997705f40f0423d90c232ec11e518d8026005c4fb518b8b1206d41788014a31323f445951878a5a44828c2c4710a2d362e31d8d8a9f9b1d7c59144f589e23f3427a431f84f609e415e831ea30701bc25b85eaa30332bc739517f857a0c728bec609225617ba8bdc22106ad45e654e8130a22b1acc88a51778fae0c3c40f5175873607740964cef99de1b1a8b9c5bb132537e6070835488872104328917310aa20e434b8437088637e467851738ca2210434b8a0d142e321c4e1883919e210fc362507787f60fe403750378c6618c40a782ad8a4a01ba0b6c3db108225445098a211e72111c76a8d6f055a41dc0b690369d3f0fd474f5171960e0e045b944e78dde139c372516f90c6218433f8a46a2db0ec41d6832906560f541e98c2ea2d719e47514fc786023f1a8b4c21906a5459e432886119771ed45234a3d947a1bc465d5165852a00528b1c2410ee9458640b86e8a2bf0f040d6815aa2bb10bc00a515b87d60fa4037515990ce455e1fb915587ea01ba8a9c86510c20fdc65a4ee3996a3b8a8a8c48b0be9420643c9080a29f2c6c1bf8b68a29b1a846ea50fb967e2e6c5918b0521f62e1a860c2b32181452e14683baa2931f543eb801299071df43c182eb0faa3fea542c617150a320a8a3d14716421d345eb51478e7e1d64591514597be1d6459550a197a218f45e1406380c64282843c063210d4236031908ca12b018c84a509b80c6426a840c0632101425e031909684b7018c12d400d80c600324cec0631339291e0318a46996b018c65a4a5780c6295a632c06318c93a860318ea09dcf018c773403180c600c2262c0630989269e03189a6822f018c08b4f0380c63c0a772c0631dc93c760318f1c94f7018c53d4edf80c63b7a777c0631ddd3b760318edc802b018c00a401380c6004a00bc063002d38fe0318e3e9a1f018c6874e3d80c638f2727c0631c9d3a8e0318ea29c4b018c7124d6580c635923e0c0630f81336e0318cda9963018c6584d5180c63542503c063140d32760318c9c9aa7018c6a94c4980c6312262fc06318bd0136031804c8093018c024406f80c601ba622c0631889309e0318c26988f018c623514385660f928a0c6f10e7e1c3289fc0630cde19ac037513d86ea305a09bc8b3026e22fa118c2c3046144ee1b9825e9fb7018c00b8fdaa273223461c832515611c8e03182270d7e1c8c2ac9094a26f30345f5509980c6426289ac2c3030e1032899c0e1072e0d52898c063184e1dfa3fdc06307ee0fd41da806f1892149431a475b8ff61d6a7fdc063002e3fea897c063148e1ebc7284ea7836a3a9a896c5ef0be6181c25d512b80c619d433c806ea25321d46e590eaa24f19ac31b5125a24a2ffc4218bc6a24b21044238bc4a2472fdc4208bf8a087018c0098017208544863c1877d05d60a6a7e0c2ff1f8126b603180150026005c4d6511f80c619c43398a471d4141fe031907f10c144760c28354a237018c3d78e51134d446603184b51fb21c7c3918a8b0ab60b1403750ad93b6288c4ee89830f8e1a5c8568d74a22f0074294829ca22b018c292806f0cd2444e0a48632a223086c7704ce9835633a2884c17d03bd43be0da90aea1db191c70d50d3829e0f02861c73f167d2b8e3b68ae2a15f06b431950ab8eda2092853c31708dd415e031881d10360c5c2d78e3d193a21a2823ca13132a36aa817c1b1018140963c3858d10350bf6328869718a216ec4208a21143e28944ca8d2d195e270c6d58da70bf6386c42a9033093e05bc269879505f940462bb90109bc321046f04ff784a22d0a7fac2b506353dce05b81409edb371c69b8e049e8b269450f8876850f161404041f783ee0a1a7a0c6ab10e6066c3024edb9c0a3a6669b82549ad3321c4aa887310de187c16f856d1ad13a1e24e8e27899e1d047134e198a9a14c26efcc7f10a1356e034868899d302fc0ac41cb80c6004c0e54ce78de23862666ce87172e191c5dc4ccb8b7e08246184c758aee15242db4c35881618e4318817b0aae1a22577c18308212bae2dd873d099e12742cd8ce91ae927f60318015002e004c4fe4ae7809609f2571c04b04f52b7e177806580c601924a2c3db1289013e197804e831b09240c64add8e8242ba05ac32f01691f6e031817700dd1f663ec80910fb525161f18944809f09240274ad99092333256ac027205d2a4601c8a9083f30cbc0fc4acd908a4092564c79d1d312b1601b8f6c9583146c8534abd8132411a55aca531ee50956424825495630dc46ad4a6b908a3fda520c8451fe915d642585749457162476d49c5908a4422106c7430419252e4238a4091530e3c6ef44d588ea13523fec2a71e811efe17388a88d0b07f482b45798a1615e428740a180c6005400980171389027e03180150026005c4ff4085817e1ff2041c0d9018102060318ce680cb00547a24063810a020c04080651572018c6a08ae680c7018c573406787da2192031cc75158a43b456c80a1156a1dac0318ac915be027a031d0ed15b231d456280a1156a1dac560806315d6019c66540a5904e21ba051c20309161c9a031c0630f0e1a1456a865121da) (q (ReplayFast.packedGroup 6 0xbb42ab873b1aae356438d876b0ece0c84334806f1d6e115a4f4c28d13d13ade90d82910b731dfc3c1852b0fb9115e92a842523e90c862ab84571eb2486c2dc832094570ee431c43678362072a190c431084a0c841b483670d123b340a781850c720f04060852b0532470c4fc44578aae49a484d8689001a115c44347fb98920fd4781436798921fec14882c885db0ed48e8921b05da00748578a2b036a005a176c3b523a20bb43318367036a292c229c5890d710bb61da84db23a2114c90d871b0aae1cec6ac84fd0ed61d9c2dc92850cd2199c037924d24060bb494445b98c521df42c487dc89b7178c8144367a3a2114c38d83b50aae122c94284b50bd244fc90d873b251241943b485b923ba3b1c219838f0626136c1b382730076004c75b87c5106a2ff45c68be717ea2ecc5e8859b1ff94a2e70e8b50a0cb3cec5af8b13165e41945a6528986be0d5a942c71b0aae1cec6ac876b0ece49349019269110e4a12943cb5f1b8a2d12942d11f0d1142be00d852d215d4a0e334806ea503003490188868dff1bfc5d1527fa26e2ff2935c99524d549ee939885517f62d1c6fb8b0ca4e72834643883510e22ff2934c185030e0d62176c8830dda069c884843305da0ba417182c90812035c933c201011149761c68356a077162400b4453a3a20ed4229862924ba06d481d913f0cc606d47638a2b0d7140ee6ab801d1456005a229d1d1076a155c81e926709fe140427e92690cc619bc2f4866d227e129c229903b23bb023c046927d0fba3e6281dc88123ba0bc42198ec72076004c29587710c720c4c1c78ce9025e39a423791fb85721e0a763c28f1d8e00528eed21b24f5114e89f866d0cc61db422987d70faa477421689ad002a48ec79d51dda4e649f414791dd043a3cec5ab8b4b16be439c58944539d6e3e6493e9273085616448fd89ad08a60d5479d527d836206b40608086a4f73adc7cc8013207549e61e883cb166149de5ab890b16dd49d683b8354a4e710cc442918f85e2463a933c5571f7a499c25d4f2d906a2f745fd8f2d17e949be18b9230a4d720d45d08dab176549a66ab840b24cf006c857d0af0c71485641a8bfaa3af2dcc1bf8b24a15f05ec0d68158876b1cec8eb91d124de485438d921b215e12bc87783b524ae499a1dad21b18b240dc319808b05220ed43bf82c9100a1f72857d1d1242a486c93791d70e7642bc0da925724d212a492c5269a15e06d48e8921b23ae1cec927877d0b1249b2912d09906b1485690a90ef24de42bc912925723a2475c39d92691f7a18dc1dc8782a42b49bc8e891d708164854859863124e61df42c4801724d549ce1788c1b011149c60099258a4df474490d91d70e7642bc51581b524db004c00b9258a15f474490d91d70e76432c85792591d933b24009525fa49e497c25c526b8e764962934c4a724cf022c932c8351fb5498e31886331f7a48b4906526196be2ff45bb8b4504aa0c8c79f8a20a4572f745fe8bfb24562f9a92fc06d22414976178877ca4b7055c4f45259906a27e292bc0130b0242ca92ac35f2135494e5f187c717d949463288b9ca49f152c24284b8a49b20d4925cb5f17fa07e45a25249a0ee0d62923cb5f168a0c8c1d55245859201ba921c323078e0eaa920cb4103f22d6a1cecf3b16c504ae095839ca47f2214410876ea47b38a4242808aa47348e431a523b8712290a91cd22d0bdd48de36886d31041486690c8254a3d348cc8f4523587320d52919c4fd0aa216ca00fc013003d29d600b801314ea12fa918c87b104148be5f9884916b548b605e920ea45709445fa522989fa1544260522780d601b420651d7a3ae43bc00a9225a4364742911c9cf0e19488610e82c8a4333d3478951dba3b6486290fcaa910922d8290ec87310e2477c3e391e0a4370bc4174877ea43347f45ff521790fe208290ac1b5035a18d2909c0b516b5484690180e7043a01ba907c17702b1483627f85eea3ff0c8c68c51d78e76475c8ff520b86a60d641c69108a4132e7c2dd8bb0a40f3cec5ad51ff8e7647fc3185205993a219a901d07724030e241a951c9a3922e628ffc5890efa3d628fec84117e147ee22b8455104147e61cb8c36a3ef0dbc41f51f597de47ce77d883ea3e320d45fe51ef968e47b66a08b78a3d70c6c8f4c8851041479e41a8be6a3cb0d4c1ac838d01d5478e5ff8bb50d2e2f4a8e6d1cd175547865e586971759477e5fc8bb10d2e2f3a715ce2b17b147761b38200a3ab47545db51db90822fca8ecd09d1eb1475e2958f58a3ab2f5435b8ba4a3a72ecc34b8bd0a3a31cec7ac51cf90ce21841f68886a39b1a5c5e451cb848208028e4c6511791471e1a98359073203aa8e2c3f700dd470e00b8013007606040c28187039620e41b783550252271c6fb8ab89fc73f8c4dc51c180de149476e50d3a132434a8dfc4cf0b7613ac4ba8980946b01ac036840e940f21f451a8a06a31b00548c648d790fe235a8dec30d237710ac2364ccb98c6313c2f08ccb0bb146e662483ff0ce6199c501842502aa119c235839103c146de20187b710c546d663b8e290c6d46ce3368f0310c21e9465a8179030631dc31b8e290be546c63ea87d7039546be410881b05c20ad43b4831aa35b12942848549091146ae03790771bf146a61ba88369a8b16c46a251a78ed21c8a8d2c22306b53ca609c8f28a347) (ReplayFast.packedGroup 6 0xafc2074e03a49e12e492f877d0f063f8c0358019255a023c3ee4c4d989a02fc38d82ed24ce4a4c3ba838f24e628d4701903b0a561df467c86309c07023c0468e030fba18cc3bf81b305721efc1b652938e761dac25990771e764a4c9255267989a02fc38d92670eea49cc51a91dd255240ee81d919f871e004c12188a9061a03ec8cf52a9a3ba1acc7018632a4e741dc7eb854b252d499e62680bf0ed612cc83b8def2495477629586b10c6140ee8669165057240ea866c77f15be499c3ee4c4d8812489c05f871b23ba313425c87751fae4a5c0c180df0a56103415c92a92199313639d84b5106a2d7c5fd8bd117ce2ff45d08bf516ee211420c87c70ca249cc6df483f907e2d7c5fd8bd117662e845bb8255189a1ada951cb6716f22db435b8b68a3bb10249138883017e1c6c8ee84b90eea3f5c2f392970306039429585b509cd4776204871b05da13fc27e91dd0dde1acc358817f081a139c15c925d071a1dfc08d8adf06d94a561d49291832e050a7b3c3af1ece0eaa8d8c8452361498e1ed8b4a94f30e3c53c5139a272307a757c1791d5d4986034814d2077022414d4fc9975219445c94a7588ce11ac1cd8e688fcf462410940bfa54640ec05f8a75011e03e471485251f7a219c64e84ff09fa218444386b30fce18ca53ad2a3207602fc39d8a751f924a44433886124c6096c1e286d30d161ac446280c3252e060c2928fbd00de291c28082bf05860ae43b8913115be09cc1b7883724c14a4653a92a3207612fc205806b00da18dc94881589f9329d4951903b017e1dbc7e484b1250b21849028886817702ec01e4fc9a0764a52763c1c51f9129d6951903b017e0bb476392b10d6238a431b9285097e29d4035806d0ee233a4430886710fa101c1c5919ca50b4a143698860a5634a8c81d8ec70d1602fc176873b0ede1dc427f9285097e102c035863719d248bc7158861110e2fcc67e925310de08cc5108dc90e66479a957c65117954ab60ac91650b1218d2955cfe30a4a47a43bf828b25313f8e3be82eb0f0527f600989fd014200547f1918ca5530a2c95380889c03005470052a7847e0802951c0bf251b1cec91dc835245541be10b82009e5b41bc097839b03c5380e04687dd251d357604687dc93ff054c04349ad84460d4a25ec8830dd6068c0ef40bf85da26b481d89ff09b61db4035854b097a439c31b929710ce32c46ae80bf247238ea4ffd1d10ee613fc4d6903b0d9a354c43388011c0612c47a58a470306101c15c9130935b4744176873b13fe26b42ab8d570bd244fc79684db062e4a7483b923b10020e24233523ba53a3e6491d49ad93fe474439d89ad01f214942058fbd09b613fc94688050ef64a9494e92a30bdd4a960ea9074a547039c06f907700de4884043528da3a226b407c8fbd09fe149426d840b0e764a3c31985ef0d664a7407380df25194a7679d8b5f25272c4c7a18b2e935b47444d684db0eda01ac036854b2526439a8fbcf83075146c61e883ae935b4744176873b135a1f5c8a487d515be46c400a91f713f14a6e1b7836c935b47443b984fd09fe27fc70184b10efe17bc94b852b23d24a6414582b5056e26b490b92031e7547a68b2877e9c07102c3be49ffa3a21cec4ff85571aae17a489f8f2d0976136c27e8e0323d24a74316877b25364a8404380ff01814a8610e820106c20d5a94ed29d010e054c31c929f8366030294ec28f0f0547a644291e89c0722148f487d51c0547a6540882093ff47444ff84db0eda01ac036854b097a439c31b929701f2357400c91490f020a6c2f78091061e48dc8f4528981f21494046928f0c6606cc35980c1251247aa947c14902a64a36944806e93ff47443b984ff0e764a5425885ef252e4a3c4ff87c50ef6200494e86b32536037c64480e7251a01ba94ec4b10e7618cc8ee87db017a021c94d928d843a0804119883516be2f745f38bfd16ee43ac6e58dc69b3f2dec5b48b6d243e367a4ffc73b251a1acc4ff929b9e7647cc5af528fa3a21dcc27f92950bde4a5c29584b10e764a3c701c7d722923fec7ed8e03013d4a3e3bf89ff22ca4a64145928ea53301bc14d80dd011127fe07380df00de3e644ff89b11c0627e294bc63124aa18da94ac4bf081601ac0368631252718dc6ae929180324482947c0131ff63f6c55c8f8513714a3631992630fb602f4944cf99010d3d367a68ed6a50b46d47a59255835e48b291cc77307163f5c134836ca3ef47dc1b651dd89fe13f43724ec78c623b1c20551c38c6a1b9c0d19238a31f2d5c20c8b6ea1cf3ef425d90af8aae18c2832cb6108322de281dc66d1aad40a618888209e6b004c0ac4f2d8cc6355a763c63124c6023c71449c7861e090c1794321885e3cd2176c2ed0642474424287832436306c1dc8639036a40ea1dac2910f050d762c5801686430bb41da85570e760c8489f835d09b63adc7ac44db8ed21db425d435d86ba0c843b884b50ee9115e8ed8f2c86bb0bb421283b5064219b417685e908ae12d4331913f0cde136c39d888520522a7421881e306ba3d641488ec70f061dfc2959149013e271c6e089f8a0530244919918e88af0bb421283b50aae12ec27e8321227e19b42f4866305da1cec442918f08ae10c48fa82911d8e1e0c3bf852b2292027c7fd89b921ce27e222bd13f2132489415b821d0782055c92c4321876a))) (q (ReplayFast.packedGroup 6 0x3ff441b46d18e3643348e880b103560bb439d86d1247e272414c8e770401272664490b301f2320c4fc8f43139148fe8e886d1247300b486680b105da452e9338c898c5e0ef2368d0cd23a202c4176914b0ece47642a5862f249e0a4c8ec862f07861b4414881b3010e01bc0c180c08da3476431783c305220a5c3bd806f24ae0fac0c18c890da217ba8ecc637076e1e0a8a5d0cd23a202c4176877509fe13f42599157005a499c3178293005a0f0c148806f07d605fc0c188830dde322494f86b8a19b474405882ed0c6218cc81b854b0a560a448a584db07760a440aa8c59058643328a5c1ab23a202c481b82910c660554318852b05da1cec1dd8c5907d20b0c82a8eef1dc20052893c9cd1ffd41568f989f885e708fc1794e6da2c639b27fec03d007e4a6a736c28d040109a613482f29aaf3ff45cf49d9851a01ba149c299078506ae05882ed1aae06ac2ab85e9227e09ae84c8e6d244906ae0588d5704d613fc2f382931f7a42cc0d589d893fb0f9c8fc49d98e761dcc4ec821924b127663b989d90c2906ae6ab826b09fe02c42f382931f7a42cc1769109035648e2149c71b096e4892135c9fd1aae17bc06f80e701620bb4930854b0c6232240588d5705da344c85485ef01ce037c4fe914b24c2152c31891271cd212c4024877301f2154482a8219052616240d5826b1a360d4c138923e84d71dcc1f3834f247e09ac1b6514ba0aa1c6c25b8ee52132476282ac73b24c61dbc25892592132452c03749fd9aae02c468982ed0bde4a2c06f90a913fa4a647de87730092439c07c86b1052602241c590548527086400a8293047e0c3c1dd834f04e54a662f780df01ce12c493049fda516037c073876f0962426403783bb051a27f2945c0df01ce498e25b9261a13201bc8ecd2610775355e05882ed23b2155c6ab8d5921320ef40ab9262a47b0d640938352a3b302c4176923d21661cec8ec9258a50300541498245040149ce84e808b24cd49c67ac92678efa3f8c3ee52638e3612cc84c922507760ef43ed9261852227a291ec54b0816426438d83bb077a48940ab87db05220a3491e525f9b262eb20d5c1ab020132e60488cb893fb0224045808713f94936047922ca48b30743865233817e2e6a7fecbf70ca22f3a05fd2af17d102c639d80bf0e3602c47fe866d1ab21dac3b3924d0cce155c94042f7914a0bda7fec0b10aae18ec05f871b0e763ff43b387691ab217a4331883524662d7a50dcbd1171a2ff45d98283143633c2919cbd117fa2fec79d924916ee044c74cce99121547de55488549ffb02c42ab863b017e122c39d8def17ce2ff45fa87c723ee35645c6866317a2166c5e88b8d1ffa2eca8fbcbe717fa2fd43e38bfb16be1c6c3b5924b233e480c5bb519f921634dc6e3504795523d2e42a9279165e35bc5a54e03a4f2498c5974153a08e242a058d1d1017e054c4308867233e0f1439d91f704921da470184b7148e3274443883515462d7c5c68be717fa2fd45a28b77176621243e383230832133c6e38a21143e249c6968dc91276348c92383a9105a04d4319868b0da618147a580b101860d241528888a3ef2184433919f078a1c6c39d87751aa62004556877f0a96493c13f82b9148e3b940bc86330d1647cc5af8bfd168a2ddc4248419064647dc12a519f8e761dac2598767148e327493351098c1242a282ac06503960db27fdd1090dd13cd61bd8b06989b2d740fc8b4282a7054c8e849e196c22d543288b4e8db32d6420c8b70835706cc0d54283a3a62ff20d5c1ab0c69073e1418ba482a702fc626802d096e073c3b487670e360bb439d81530db248cc4f092031ff61dfc8f48f350d7218ca4f0c9e1110a491236cc02d20aa21fc9018ffb0efe47a479a8633233e164415c83170db211aa8cfc29b25320c4491b85ee9ff71f5c8a480151ff62ae471789f8a0ab00b44f0877f23d23cd431986d10bde4aac93846d18da61b449224f35a4c23b941458f3494f3053431949e18fae452404f80151ff63f6c82a89e082a702fc626802d096e073c3b4871b0e763804919815324064a720a9ce0101f21da43b3873b110a49143e2880502a629e48cf5245a35e1dfa0a9c0f90f8a1dec0a9919f8c661a2c8f88d9f144234b46e48835171a2f9c8048bb282a710240bc81531dca021c95080e523e2367c51388a5106a2d7c5948bfb17a22ddc7898b0a9b3f367c6e38b6125162d52700c6b30c664a3c0d1880110061baa626c0bf039e1d9c927925f0efa1e0c3ea80f922c929e694781490ef6491241fc0e30bdd00b6295802c897b0a2c185c30b0591073e62680bf0e360bb441f87751c0612f41c784b714f222047f08467061a0c4c0378eaf039e31dc7004a798eea4774954919f14f2458c8b28200897b12f441f848b0e7649ca015c52b00554a4e5aa869716a149ce41a8b8d17a22f9c5fe8bf51766166c3e38ffca4172d241ba8b7a897b220c41f8c4d017e1c6c17687751c0612dc8ee92a90b6a28c490585e70c1212f436a9273013e00540098ab91a8227e2939cfe30c5e0624037828b06120b2225ec8830c661bac0ba84bca41717bc37791090242036408d836d22c600fa41fcc4d017e1c6c245873b09fe13f425a876b096620fc901924c907f482c41f9267a3e6492a41fc35306de20d45fe91d3107d482e44186ef0dca1acc905924ca077) (q (ReplayFast.packedGroup 6 0x27d464387ef206a3f942cb523f829e426493492299d660f028fac3e905760eea8d4c1ab0f3a47428d0d15b23213ade89f86329d073a0c6b749e9a4ae31623fdcb8f099e2ed20d5c0b1035647443928dd30ff6457473689e9189240e41fb806f0a4a42cc93949e985863adc4f49038a2bb1da44008a0b0efd1fee3fd8860a29710c48ae5105836a1ae26e9cd1304523122644c62d078127ee11582c3220906ae058873b035647446e98def13f600ac81e8c88a11b42641de503da43606d45644dd3a13a0a646e985250a561dfc10f806f0fba053c90d829293f739b44fd89f8991300ac933852d0c521494644914a93f7055c61a8c590c723adc90d85250a5601bc4fd80129cdb14b4244877d0b0e499a6e9d09d05320804295877f05de1f726adcd3910e133a689f85f2986b055c62c88e3077a18e489f88a7030e15343444c1b96820de45924a75914e0d32317c0b10e490d3637585030dd106ae8e88953100a1da40588a750c5e2b240aa81b503660a4c12381ab077a0d3439241ab836a1c9450581ab045518be53a91d112a61da4058873b0c5e1c941108247183606d40d98ea7069b0d341b64c1b92a620149364a6d872e46aa317c953100a29b461987830c5e306c0da83c2983700540098ab91e8626c253ad1d112a620143b480b11bde2b2460d8725045229d24fdc1b113f5306e402895315921c940aa8a0b183608ac218829298370b0c1e04ac980263f6a53ac155206e18e42928431211927ee0c280c092a71f5c6e948a78cca4a0a402c52b0faa1df23ecd03f07851b4621291a089f3198c2f544c18bd617cc072861488af1f4445d432180da356a184c69713f50bb619083bc853f1644037426982ae30920d5c2c3077d056600b81550c7102c622b80b108161b442ab84bf24a206ac31c867300361cec1348159011e49c422b80b108161b442ab84bf035631248e88c330572498a134c4570162102c3688557097e49440d58639189248a481e82ed07ea0ed40aa829f0ee21f642c58017061209a214fc4570162102c3688557097e49440d5863902aa31241fa9229207a0bb414f886286bb2f9c5948bdd1bae2d1214fc80106ba0eea0d5c6d10aae115c05884bf24a230d4334840b0c72006c26084ff245206ac0ac808f03461bb48e88aad24cd06ae22b86d10aae02c42059251186a19a453a412b96ee0f6c5a240b1835602c436884f90cce12a422b863b0e7604ac93588a68257115c36884f90cce06ac05884a90c1e155c38d801d090a312400d867324a218e40ac808f011a0a7c0d18ce905da1da454e824706da2014076812a900b291c8f2429f9aa632743ba926706260a7a27ec855242913e60d580b1090a494431c801b0da205ec0ac808f0e7649c40d580b1090a494431c801b0da205ec0ac81a308ae155c037871b0c760bb439d8f591592306c61987c5100a0ae42359215106a0c2e5fe8b5f233e2dda0d5c6d10aae0bb40d5806f029e42320d5ce6d24a21b4417691a909f213f44f487d903564a242c541ab85da1b448d484a913d206ac3b580690e3649442ab873b12a647d4185926502aa48fc04351a988ae1cec92783b51eb139b622b8767249e1b442ab92510c7205ec53ac06f076a474226dc6f11a45115e368866d0c760bb4245873b09b639b43b784a7016229d471584569cdb136c368913f05da1c6c25a84af016227a4736925b11c527a694483b486bb0a241ae44db8da219b49308663227e17a431d873b13d2136c25387731eb2121460d8c33076a1f1415b8fd7235249ae41a828289b727a4368855705da1cec05881ab09b647d453ad13f05224a2a4f4c6d124c2198c89f925105da1cec4f48485094e18e43b98f59062e30cc55682b914e927a693086d1227e155c17680b10356136c8ad822f077a0eec0ab89e8845f456c1488e6b045e49aa930c6d1227e155c176873b0e361da425780b10356498493591f5251744fc3c192898c5a238a935c31722b60b22930c4af227e155c146829124b6423292cd15b077d229e41a8bd117422ecc5f38bf5114e2e32928d25123a118ae31588e3227d187630e8a12a4a3494400e86d10c52155c245873b183630cc0158fe30f8a48e492c9261224201a415c868924ce498e5568862a4c31a2c31d8291189247c490a884110de49ac51052598da218a4015926724a21b443148fe30056005c3368c33227e0adc15a82b90522129c25785e90352306c3e2868b0c760bb439d8aad0ee611ac7eb91a9a4b22fec5a391a916f149665549047141a321c41a886f17f94946368862b0aae0bb484680b0a47f0a341e152398d621acc00b5161a4a22f32185d15b061601ba8aad1610dcd433618c838f08c9415643384ab22a90c2e144830a9cef16ec6ba4269851209a41644c838af6162441046d18da212148e889c981f200b47f180168da3474405882ed0e76433473b86d124724742368c2ed01624744866923f0e76320c4e482ed01624744866923f0da206ac39d877309fa415291fd09d0c5e0a4a82ad1d90a96455c8ec862f07860a4414b877b00de0fac0c190552512495a4e4d1d101620bb439d8e6b1392320e26d854b2166320a4e4d0cd23a202c40d582ed0e762722368d0cd23a202c4176873b005a1b443b4914b1cef47642a58c89a3b218bc14983c305220a5c037818319064a7c92b4c8393f2) (ReplayFast.packedGroup 6 0x40f42af92d5886210bc564503d983e167c0df86c69fb716c495492ad1fb61ac481e41f783ee16b49548282a5a742740ab89f883ef2fec5d081f705054b463c99261049f307487841f78d164b3c4208ae51546297439d8fdb16be10641e592cd0cb6196461c85671442287c6e4929b049e07da2b3c41910822b945518cd510e21f442b38c1ea59f083460e92a083ef273449d820d116e30e448b8c1f03320eb40fb83aaa59b2d7c1e588410de22b945518a5d0e76185c8fb919f142628342b987d1139e49845d986ab0b76307c4ad897906560ca428c888d1522125c4764fdba1324b3462c90cb0c6227e4295829912a60f040aa8fdaa59b229c1488c33217a0f044fc862d21394b2e89f9036a4430a3c91052c9848e0db2963c14f07d64642906d13f19d2039c90652c5a2b6109495552c399d201ba907d15b255543163d085250b5a12c4335855c99131a5c5654a018c66432c86285f3251e483a184c41325550bde345909905ee432c62c90371f320c2450042f7a27e0a44644878083bf181c3318ca320f645548ee90cb1016200443f8175034602c417b81df23d217b406c8040a1c7455c87152c18f3e14942d686710ab94afe36286c3002222ec4c3859f093e150438652bd8b5a15728e2d2ab1d3e471295dca4710cd4ae639785faa56f29ac79e52b5930e167a959d1eb10420b843c052b1829e4682957cea3053d4ab684c92ab877a0eec0a7928aa5531e840589288a5431e541ee8e80a53f210434d869d183e30e432b83df10a94a760ea8d94a53708dc3e890eaa533151c38645918b6221fc53a87a30b2129d603781db14e94a2e148806e94030a447cc8c3314014a263d085250cca1572941ccaf139a1e4c8a085431c3549fe01c80370e6949ce4539036a4e3312481b50bf8cce42fa936c5250ab9385e1f18e16a4d719543c9885089f3181c27c4dd18e76122c6e880b0a2070adc8814a5fa1b2297a930c49f0f261c3211ec66710f208f28e8c87f21bf07746a24d51834605d40ef48bd88e60e764b284a085ef328c2d886070cc641ec8aa880b034605d405881df0a0e047c2f6424d86fe0e0457841ab85ee09346a588bd1aa221f486f87a503561c946c6839d044a086c62491210a4a481245ec2f717fa2fac1268d4b16f622f45fc90df0f4a06ac3928d8d227a2d2286fc2f717e5431606f85f29b1b431486f42f7849a352c45e8d8d23a21e943928def17ce2fd45af87c705ee1dac10d8225171a44846248525207248140378b77030605e46e385f30c6628845d0868b22bb34b4720ce7717650bde5af8b2905ee096c8ae8f3a85ef2d7c5fa87a516ee39046e38419218a289c17b8b44a2bb0ff486fc229189240e2862c2c30f4a088452385252241397e1148c4910cd39064338f030cce221a6c6c24d03561e948e848bd849a352c3d781ab117a474439282290442312489090390a4a291a45ec24d0b721ebc0d587691a96481c3d7872522ba218478182c3189116e63d786671b19165e93f8bf8849b0934181cdef17f90ab632d86591af909366a591d10b7209341c59264849b37bc2dc876b171a2f9c1268bf50f8e165c5af8bfb243e352c39d8b451c822ecc26782ad1442287c6968dc9195e24ec69187370df208cc45e841306da03bc74d42ad9bde16e43b58b8d17ce352c1268bfb0b2e2d7c5fa87c723a22d145d984cf04922b945518a5d243e1cec4388dc71f263f942109023116a01fc49a891d055a0f4419187c71d0234ec5098303124e34b46e482a918d20d2472f8109070d0ab63c387910f1e1c9461c821b044a057c15691209c830dbc1c78b771b8e437c50f45b98b2e37bc5af8bfb049a2fd459481f9168a16e451388a5218a0dbc1c48b7707963902862c5b9144e22946f7824d0b2e2d7c0fc8b45165247445fa8d4b24c239b43928229044244844fc852500de036c0a6835501820f141fd80fb16ee2c2c180841906fa11122dcd1d11bde09342cb8b5f03f22d145f38bf50f8e487c6a588711b8e21bc2098b770d160a0c1c492611cda1c942dc822904420db445390c513f122f65af8bfb17ea2b9452e8bef168a4a1c52089c523fe49442a3878702ce09fc3bf8783116e14ac48b88bc9827182c6095265844e1314392526381f600f2930c7190f4e425292bc6f70e6116e67b49257048a16e286fccdd195e271486f8c68849b1cec8f891d10f3a1d9c2cb8d4b049a1c94114822122421494296806f19d237bc5d08be7171a2d7c4fc814d01b60304077836317660d5426785bb07f6061c3008b770c6634b43458a2104a92be67238af899d3039c674424d8b2e487c8e8879d0ece1da43f08d4b0e7637bc5fd824d171930fe61989f894e3226c4c691f2849b2d145af832307a22ca45f386fd009e496c4938dc91766133c61f8a71168a2d7c19183d115ca29744388737143e0934657893b06924a1c5668e81152b05c454a4c3f924e30fc634525b927a28841d4887104fe382a92bc1ff1ed149461e88323075148fe1bc838315e529c63e28a70a3e713c4279853d0b4146a635588769a971c5c05845978e7606ac3c38719235247443d38c65029e48fc8d085970ed647cc8f38bf517fa2fec5948b770256352a2cbc14f234248fc0af8787106a29745518ae517ce2fd45fe8bfb171a2d145d98b7702561f1c4208ed51a76285450682ff05f6)))) (q (q (ReplayFast.packedGroup 6 0x3aa645c52d091236a476e495780da198c65190cb1c0248b48964217842e0a3c16444bd84460c54034806d072a21fc83b895714ea12f41ad8ec901d530fe1118633017a3f5a56cc1d50dbe452490b4a75873607742374a1d8a5a2872504cb5912162dc24abc87f03aa329a476c5252139203e0c2806e8ff330d481780128b2314b4402895302b1159e27e85250f0513f6869806e845f02c411783098b5e4a22117c22f04de09c484d41f787de0c540fb422fa13249cc0fbc29104460b220efcdef03ee255c6f78bef1bde08bc5af8bfb035607dc3fc880f10161e1c5948bdd17ce2b9452e877309c21f8439d87a31d461e840af81df1db62ddc27e8bd11e760c240dc8567241a2e822b3c8410de243c432892d1049e283450b8c39190e270c4c486c71a16167a27ecb5f1db62ddc5948be7114e076c83a860d16160c245a283d114110c261fd8d9483bf057c5af8b290d160c2490681df1e750c265fd8ba105061a2c5af8ae514ba16445bb92cf1c0a4b345068659190e30e42b3422f9bde2fbc6f78bfb03ee1e1c59481ab17ba2f9c3b987e10f463a8c3d08309241a2d149638dd9045e2dda184c1ab0ee62f9c5ee8b2917f60c240af88410f0e1bc45728aa314ba138439d8ba109fa2f44878865125a2093c5098a0d142e30e46e48c871386262494d8d0b11d917b60c886c689fb06ac5f38bdd16522fec184814f0e76229c1ae92c7168a083c27e8bfa86bb42649144309829e057c3c386f115ca2a8c52e873b0d163adc5d0927317a21a6c34e90f125a2093c5098c391b924a6c60f41f79bde07dc5f7423d98920c5c8dc41f783ee354c6f781ab0ee607dc18480b125822ca45ee8b7706ba2d7c56c8255168a289411e8a472576218c4e18bd10c7631244008f990bda28ae6db8b0a8bdb0e341aa835301ae0adc61f435d83561dcc6f781f701624b041ae91c5036a10bc4028ac886bb37bc0fb81ab0ee602c49608a2b23890c2685f828283ef37bc0fb8bee845f307476a41f79bde2fec42081ab01622ca45ee877303ee2d14107822f06ba29d46458b5f1e760f4419186070cc60c242f68a210186249c1a44c8b94ea06ac3b9822f218a4b1253ac1ab0ee637bc0fb8b2917ba2d14117835d01622ddc56c8b5f14ea30c465c8c8b0d7206d40aa8ea711c644fc20881830be5322e442852b0faa169c6418781056a47aa618ca2b186a304c3ea87d7159205544718eb698273bbc8cb89f8945710c42178ac90a561f54515878094eb02c427c435d8d16077c141422f9bde07dc5a28bfb108206ac5ee8be70de22ca45728aa314ba1dcc27087e10e762e84117835d17a21944968824f14ea26546968dc925362ecc2dd82fd1b2617ec627848d10e6066c5484a75908227045098a211d2e342c437806118721f444c688ed983e167c00886c686bb07dc0d587731bde2f9c11788ed17422d145fd884117ba1bc4594873b176616ec1848a21139e0834930835c861321cc184804f16bd0d765a28bdd17ce1bc45728aa314ba288450f89cf091a2574657835d064e385c64543098b624aa48ad830910e523b60d58def16522f745a2820f17f62f9c39d84fd96ee04ac7b192cf17422fec42086f115ca2a8c52e8bb30b7613f442086f111da288468588bc91db249c276848d12ba0d2c24b8327186108be141868b168a2fec4208b2917ba1cec2d892a911da21fc2c88a750f8a1f543eb822f15922d7c0ea83d1009e0d346a2863b24f508be77e822e91db2e845a28bfb10821bc45728aa314ba1cec5bb812b1ec62ecc35486ab0b7623b427ec65924c2307427e48eda59e083c42086f1117a249c6e484ed12ba0d2c94d8497064e033c89c48bd9082284c0b682f78836297a0fbcdef17f621040d580b117ba2f9c3788b2915ca2a8c52e877309c21f8439d81f7218a304c27c8b0b17a20bdc5af88bd176623b45108a1f144a273c6e48caf1386083494d8a6b1fb649ac0308c39131a36927edc7cf09a61cc26d2cc1f0b3e3692476cb2917f62c2c5e8921916ee41dc420887308260e247748fe106aa07840d29211011a4b2245ec4f905050bde86288410de24ab420982f710e628845128a27139e34b44e188a5041a22f47ed8b76917b13e45e88c131616173c5728a5d09c20df40e2844707be2ecc3629045109e018445e870c85ef431495684f905ee1f543eb8431159107de6f78bfb03562f745f38b290ee61cec5d081f711da40a45af903d17a2093c4208ae514ba13843f08bb305fa342c3788bd125a219444208ae51546297443788730fa24adc5098a17139e270c95f503d9bde2f9c0d58bdd0ee607dc4768282849f08343ca824ea0530f9c7ed92ad184a0eec29292d302aa0a5c40280169fb7201477ec42708522b22476c5b110fe23b435986b115921f5c81448ed8b624aa483b887f14ea164418b87d50fae4a7456441f797422fec42086f116522b945518a5d0e76185c5bb92cf03ee3bf45af8edb04aa3a643c98a21143e196c6e48061116625fc5d988ed0a3215a43e7873091db1bc42dd89a506560ca4448849709a223b277ecb2917f62ddc96788410de213843f0873b1fb62f4432892d1207a4ab403685250b5a4acc3e287d50fae21bc5648a1f02aa32bc77e52b3910a4aca81ec65110822b945518a5d082621cc5108a1f144a372465789c3253643640308c39131a) (q (ReplayFast.packedGroup 6 0x1bc47078ae515462974134810b1442287c4e78d2d1b9232bc6e88d910dc209c45d984c1201235d47bc8b450fa2171c74b82ab116635f444888bb03d2062c4fc89e919723162138c63b227e21543d18315078a085a085c1071bde2fec4208269045e077c3b681ab10de21cc3e284130216055c61a88e3197244fc4f484570366020c30a85ea82173bbc60989f90f463a8c296913f127d041e39d81df0eda37bc5c6822f17f621045f381ab17ba1bc45728a5d04d2173c30b86bd06122ecc267810716be042c5108a1f139e249c6968dc9195e24ec6e88d9119ea348c11987c5205e230c6ba8603168a4a1c41880ef1e923a3c0b3836f1a32104c1b6410b90de21cc12a87c5082620345bb410783be1db46f78b8d17ce06ac1348bb3099e198c8ee83090e7608bc5ee86f108ae0d740838a211a5a372467a8d230dc208cc3e2860301de4b5477785eb06da27e41388c352166393c3bc9236820f2d1426786630d7a2fec42086f11c1e2b9455182490fc221bc43987c50fa2104c2f5860907722c2c5bb812b06e6107445a889b00fe26cc4c6891d1016253c4b7899f23e635d4301810b020e20c416887951e4d202e35e8bfb1082173c30b89cd195e36446b78ed50cba1e1c0af8c31101601ba52fccf5140303bc1198cfc92af2cbc12a8b309187198c2f585f301ce3a8c0378a0110170c5491b46e18a5a322c0a7866f0c6d025e04e80971596133c279445781623ef449f8ea286bb07dc1ae43b9863221fc8ad846b0dc2076c957435da27e4ab427e806f077233a41ae80b084d308bc0d581df0eda1cec30b8def14ba2a8c5728be717ba2e345fd8ba10de221047078269168a115c4cf880a901b0e3c18c876d061221fc236846703b607540ee806f255e012416185a904e6090c032480b974239045c64457893a1bc44e68caf18c649841558e17041235f44598d671eea14644d2832711221324477426997f62e843b68b8d04d2202c5d086f116be1cec3b68b8d1082383c4e68caf24c240bc2e0884115ca2a8c52e887304aa104c95b8b7708ae2f42134cbfb0eda2e34134880b933e3902134c73b0eda2e3442086f11c1e12744e68caf18c6498438682b10f0e09a42e0d15d144109a64208ae51546297443788730f8a1f442098a5f182609a45bb45bf84123d9a2b5c33b0bb9115e1848456897b40bc95b445786320e5443f907708cd0c262d792a885e70f9c883422f9bde2fbc6f78bfb10821a2c0ef822f06122d1425e8b5f0646115c89f8eb7219618c409a85250a5601bc0a4814d159227e43eb830f052a0bcc76484130f0e29f222bc1ab0d16115a25ec68b25961e8c6184309845e1a2c0ef876d03560c2489f90cb0c62439c29292c2861337bc0ef868b045e0c240d584578f46255c14143b18caa1e4c70d430983ee4b2a117cdef17f621040d58bdd17ce1bc40ef876d171a1cec5d0849d045e0c245a283b105561e5492243b194ba2a8c5728b5f0646210437883b11426273c4ca895d1b22318c2e085bf04122244459865b019e38221d8cb5f06460f4424e86f123ee19641d887111396274c4ad892d0ba60d221d8cae51c2e29746be890f11ca0c8c1e8849d0de22a8c30b856b041226447ba895d127a3d9c0cc8fa102850c266f7822f16be2e845fd81df0eda2e340d58bdd17ce2b945518a5d0d16092439d8617065e0ec45e8880b1bde185c39d81df049206ac52e8aa315ca2f9c5ee876d171a2fec5d0822f16be0cbc1d88bd10d1612f470083088763127437892d10ca22b743ca880d08ae284c50689cf132a372449c83b0901b12743788a21143e273c4ca8dc912760ec663183b10bb10c2605888a7061112f66f7822f17f60a0c150832f16be077c3b68b8d03562f745d0849d10822f9c3788ae51546297434582490e76185c25e8a13141a273c4ca8dc91272364463183b10bb2257432d83290fcd0ec64208d830b7e07ac0f690eb10da15cc8b68199076112f6111831500d20a841978b5f0eda2e345d0849d10822b9452e82490e762b6486584bd16ee30fc70290d913f21e4c45b81e91f3223fc3e282131a0e371a117cdef17422fec0ef876d171a06ac5ee8be715ca2a8c52e868b0e7608bc5a28a7917a2230c405c80b101a1e8c6d48ea29187230c9394a79893a1bc434d869d25a2194456e8a790f2a284c4e78995199529e642086f10556385c6be88bb0fa229e44eb8a1f1b1343ac16d887094f312744e68c8d1995230e2c88b4503be1db45c681ab17ba12744208be70de22b945518a5d0e760a8418a821707d22ddc4618d6f1426273c4ca8d91199517862f085d9019e3622461c5910c76194462c8bd113f23e6476488011006055437581a711c508be6f78ba117f6077c3b68b8d03562f745f3868b03ee08bc3c38add24e62f42117c1df1bde08ba0fbc7a303ed115e420869b0d3a29ac95b8d7d08ae21c210bc291217a085c4fc4309861201bc7f08a7913f115ae24e86f11c2e08246be8f751ace256c193888b0992230c2b58518845f1a2c117828295b318ec6df890b15b22dda81ec3ef135940be3ca83d31d013f2e1118a309b53229c6d443b1906217046c181eb03da43ac43687d107620ea445a81651f9540a61558d7c9fc3444c764c8051b4b369400a4e01803a461a6d4c6e50dd607643094da58fae47a256cc39510fe329c53a835b15b2) (ReplayFast.packedGroup 6 0x318456a870c89f30d340418def17ea2f9c1748a7d03561dc4124888716ee37441e28e4108f5085e6f7834d174202c45f3808317ea1f1c37882e9168a29f40d5877109f2085c280cb5f23a62ecc2dd8eb289f30d340418def17ea2f9c1748a7d03561dc4124888716ee374463a83c508f50d366f78be701062fd43e382e9168a0d3453e81ab0ede30fc3c38c271aee181c46284f904b640fc06e8501094e2ddc65189f919c61a2c6e3887516be104c1494d779766309c0af87870d7a2c2c5728aa314ba213439d8617174235dc12d8b769aef033437885bb1aee127c3e38f7b133e275c4f890d719e61fc416782ff1afa3f6c45d4f7b86e603346468cdd1af6408432f4f2b878e11ea61fca7d0cce37bc5f3808317ea0ba40d5877104921dbc0588c3f10ce096c1e2915708f62dda793cdf716113c4659f8efd9bee2c12764cb411bee2c1a6c1cb2f06f62bd263ac67122ae218a1a6cdef17de37bc5f3808317ea1f1c37882e9168a06ac3b8876f14fa360c1a691d3176631d43d58c271d92182c5d085bb1d664ac45af4ec99b0629f46f782e9168a2f9c3788c75184e075c33987ad0f0e2ecc0d580830ee21dbc1a691d317ea1f1c1cd804b0e76338c099813110de030c071882910922e846e18b5f1aee130c81b848b0a0e15ec736c1b30d7131d65d981ab01061dc43b78a7d069a474c5f38bf50f8e012c39d80b118ea182c5d085bb1d662d7c8e7821787da31241898e6d042d31d65d991d317ce2fd43e38c750bd62e842dd91cf16be3ace4248da91e5531d65d991d317ea1f1c5e8863b0cda19c46248ba10b76370c26185070b1a31d42db90330afa26fc3c08da905222d7a368c2330da136a64248f109b0f364c5d8434d8736012c333887d03ba18346a3834d0d621acc8de81ca9b07360c6c38bee99c71cec6714d879b062f8c04182e91b062fb45a0913d16e5360e1748a7d0356020c3b882490ede37bc5f38bf5168a2ddc6d483c51b06221c23d8c471c8111ee3e386f1168a2a8c52e8b5f109210641918dc71442287c6e4895d127633cc502847b248e0ea405c81f105aa361a720d1571c4b19c44304d83809618347128d83184d389633387c70de202c461f84f922ae2e845af88490646371c704c595144136a60418def16ee29f46d488871ba2309c33988649ba3218c53e4da981062fd45f387c703561dbc3b8804b14fa1cec333860d1b521e1c61387ad1ba22d7c6e38ce39442288c4e78dc913ea338a6e8c14f206e1ac43598ac9052e0f026d4ca7d0cce219a6c1c1d903060e4c0994d67910e2192683c0e31189338e3f7858d0e761bc43e38dd119c5322e613886698272dc41ba8b3e8dc3212420c83c70646496a174ca7d0356020c3b88def05d21b845f7839507fa0d4c1ca82191ace34ca174cdef17de37bc5bb8be701062fd43e386f114fa06ac3b787710e76304c4438667191601ac17492bb16be1e1c6e38a21139e1c3c1018d069acf0ff443387ab184e1eb468c80db252e14b48244d19829e3acc27e46e18ce21b846244d07880a28c2665c77904010ba6333806b257601a48e284fd206e0ba414c86b10d66410a645c667184e02c4433866720fe291c42e8c3f8b5649b2618c867246a03846134c13a23e41fa56ec2992395280619d8710936b104c500423f847e466a32fc061136a197a56cc299040105f60be817f06a929f60d5873b010648ea53cce2510c1297e05780d293d32f844d9cd9717d524fe1f39190923b21ec434846f03ae336a467cbe111872fac6cb8bfc902f182c854480d8e760dec41d480b9bee2c3a401c06f0dc3088c901462986f62c3a041c0830605170614883c088af053c31b858108ad16460da8f8688af3bf41de43b985d20ef2184c0c31b4d09c63db83ff10d109a68ad842708d5041e4e68cdd1ef62692041c083020e2fba0efd1d308ad041e04181ab17b2432404181df0eda2e22041c10703be1db40d5873b0f3e02c41848def17ce2f745c686f104d20ee45af884904e216445108a1f144e372449d88a50c522d142e08ba11962219c5bb8e3b10c217cc20c9243100221e40c1813517a201bc64588cf1f3227e458580bb010518a63cf80b1257641fc40b926c8b830c8c2caca9912b916461dc859484e319b42c88ba084d3077c3b68def171a2f9c184810704d22e8413885c10b2b2d7c12a8d5316ed164631d845798a22eca138c27124e10ee63cf80b10772438c035806d24da200c8e043b9989218a41da435d8572219a184c1071bde42fc8e94271862a1e7c2c883f5042d09a63cf80b10cda18cc3188867219621842f9852510021f6c94783f5245908be04e80990d95041e0838bef03be1db4083810b97c6391c5c44107845e06ac0ef876d0e7609a46f78a5d15462b945f38bdd171a2fec37888411c1e041c5e8810b16be2ecc267830906ba288450f89cf1a5a3724657893b04e237446c890090c0640bc53584c10fa230e45a28c1f032a47fa1aec4cf10821bc47078ae5154629744398255082609c45bb899f13ae297c3014309899e18ec89f82a10612288450f8a251a5a372465789c32012180c8fb86c50fa2063c2c74309899e21043788e0f10de21cc72587d104e222d44cf89bf11b216543628fef03823cf2138c9cd195e364425e410b9bde041c5e8873b03be1db45c6822f17f621045f381ab17ba))) (q (q (ReplayFast.packedGroup 6 0x34b44fa89390ade18042fd8415033a1f1c7b644158ae615943f9419d833a1abc4db89bb11ce226c8018415248515be395872f1ae5105e42283c7064615bc32c8371082e248c20c8d348adf21141e383230b7635bc5098a0d132a34b449c8c4f112223a44898f672006050c0cc85fe882f21141e383230b760dc444c8d7d1246249c475890f111624e46948a131ece400c7e8856f082d467e5ee8b5f108a2ecc5d085bb17ce2a8c5728a5d0f3a2ff47bb86e1132a249c8e2919f019e196c2ed519f878e0c8c1b88659233e313c74c87d10d5611e28e2c79d16be085c34c8bfd0dc2249c5d08ae514ba2a8c8718b0b100a0c8c19782a11562380459484df18563ae630685b11d710dc66be88b3111623f4063834506920dc410a495f92be2dda791c8eb2005257e7918bfa882f0f1c42288531216151c191895f0332105c9214f2396be0f1c4228ba1176616ec191895b141a214c3c3895d17fa10648df8bee92bf1abc4db89bb1872226c20a8acc8d332e845af8be71766085c19791c50de22f745f78f23086a47dc34c884d0f4a461c8e18f3b0e3e12cc1128c4924091a665fa8bef0de22f7437c86f7104e2f445518a5d17f60f44328885523e6284c50b8c65132a270c0af86b7189e222c478895f0d3214f42cd84a2a3ef10d46a986f117ba2fbc3ce8bd1154629745fd91f38ca20f4437c86f70de2209c19185bb10aa228c5098a17132a270c35b91eb189e122c445872711e2257c10186990a7a3c8425151c597422d7c8e28f229a0316b468051eb819e194c2ed51c5976616ec5f391c517fa0a0c8e9c7c71d65472e3c6821118c147165e88bb30b7635e45fd8d5317e93c8e1978f22a3872fec89e8bdc9e47185c7918b5ea10b16f4842508f9482423a796c04b1e593c5e4238f16a3671af405a511b8ece446a897c767225d44ce1fd913289b71d0426d4a7ba36629ea6afc879236e38f48b34a0790fa281c6af8c9ca0373c1480d4a6786e6299a842c025210935a64238d688b1f3c142c742f790820bda8dfc84924b5423e422908e9a33346403747f982ae1fe2796c60b1e591f2e35487caa127089c8494f7789a63dda7c1c8491f050b3e39e82cea37b198c8e14ed38e7e3b4a68ac6531a290636197818ca3731d0c94d426b80da09aa655c8471955464e8c9812ca0af21fc82b4095864602527aaca7b1ea9341e3048d06a3631edc937519b864646c28cbc84523fd414e1c791bc88b7116c8294a5790fa295a138c87b04e1445e1c48d32a19f024488b403190fa00c2836c48520d9421e1639086847330e46be8c1f0472222a6bcc3230ca2211463f8dc498e321245fe4ae798e22b945518a5d040608241078211165230e46be831911161b2c2688b0b0e6a1cc430080f3219d1b2e1cd8ae68d3316ec6bc86c30d961a640e351878f4a1c828b6c6990f9306fc36242398f9208e4399515d88361f4443a4f2394ba2a8c5f38ba117a22ecc5a28b7717fa0a0c2dd8323078e212420c82551442287c5128d2d12ba24ec4e18d930dee1be4923907320063f4479148058f3a20128a4c0ab1ecd44f63d2871f2227444c39051398f4a36343904f838832371c7c192429d5721747558a468b67209475e85b29c4b38943d789a6a23f089c5184d8f8b8e363a84bc221212d44762ab871e9147228c6e24c2ba23a1e7438f8721249e30aa871c41921c544763ce871f0e42493c112821b22413c8626785bb124e34b44ae83491cee180437b86f9018e06747905113a49e441e7f186850f0507960c481a703c903ae2dd86f101d5438e1e5832321c5439e261858d0a093e96385834881d73e9407550e386e6033479fcf3f02d9409612a8da9143d03ae2dd86f112b2315c24e874109b646fc38687c5204902f605e817701d531064188c4106a9434e378849d20c143161fd911c9e073c0c7128a469b47368c3338c9d188618c2830d0610bb1387e24e8e1ea17f11a4237842b063942f67d28d22a15331345fc4d5d811e35723e1c55b0f85007e00a801e8aef15dc2a485b4a0bb1494332863088af004c22b504593062602682c49d06aa0d4c06182031a09410e0fd803e9a63133c6985037a0ba2c6a7f0ca131d013f5e332851d0c613e8615e82c308d538963dc8e24859308941644259836e284c07782589f0f08a43924cc5998a219a7bdc2271fad3cae2018fca9c830e045794dd1a07218cc161817900dd35de2a1929899d307643734ce38dee128a619c2b7186531d61128e488a0331942804c4b988a0ae42064c3f834e06c40984c15872a49d256ac525189529f61898464939319445cd49b9908a4942280d21b0efe1a14392447786f2293222bc015002e26e21a6c1db0dd500be93c802e860714b44e442e980d233a2167c9db13ea1f2487582cf0fe1085e031830283570e0460a4083a52e17ca031c1ab00c637bc5ee40639bde2fbc6f78be701062fd43e386f105d22d145728aa314ba29f40d5877104921cec1a68bd1042e1e1c61387ad02be1404031845716be21248e98bb31d6621bc2e385c51442288c4e789f518c23ccc23b44578ce6115c81b49f98de227e2280cb4517ea221c5bb85011e562d7a280cc270ce613e66238864842f0d3453e8083016213e410b866d0be6473c9028525252d085e1a68def17ce020c5fa87c70de20ba45a28a7d1742085c8e7850093f3) (ReplayFast.packedGroup 6 0x31943c14d5b9082356a6e8c011088d30d60ac8155186a0a4c0434159811a023c0ac4dbf967e2d245a38ff71679368e06683489ae7293c5498ad718750c3e1878d3f848609ea1dcc3b9078134d6412881b05ca0c6a2dbc50d0a1615442db431f80ca0c7a695c6391c3218ca654c8670aba455a638c2e504f53106163841098570b0c8484ae79e162152533c4250775295e2958636943716ec69549f78f6239424ddc0690452317a4dbd0b313ed268684c909b06aa08a4070806e89fb1e9c27e49718f4a374c058c72501621c824afc3251575237634b86510b7636846548a13142e265469689c3189e416c6c9916d1e0a37f2447c8e305391f0e26892568e5f270c81946e18ca61abe0e086c48d3306fc364456f932a23844938a6682b314b40ac43c98de216ec39e8dc309a627044f98a210b32457481a88bb1f8235f2190c3210f850a8e439886f08261f1477741df908a21245ff40a98fea1e2c2ce406381462e845d98be716be2d145e885bb17fa018c141884901521bc45ee8bef0c5e2fec328828121a2267c95c886e81532ff45d98b5f01462d14054828300c62f440ef869910922e842dd8be717f619441c490970ade267c50f8d931cee21bc43980ef171a1f1c2098bef06da2fd43ce80eb1ed1077e4248bb3174216ec5f38bdd0712077c5fd8d5307fa445c5fa8c0306a6030c3e3820310de28844e7899518c2362c2ed41df976616ec4248f7717a22a8c5728a5d0ca209440ef82fd10de392c43987d11176261c151899f137e17ec819872d25a2167a151cc8d195e3c1c25e42818ca232346578d3f0d6d03ae3b5872281532f440518b4516be2f9c5d98ba116ee2ff4031828301d61bc40548bdd17de44e45fd40eb968a2ecc5bb8bfd00c60a0c5f38ba10b76212420c8a1b04aa287c5108d2d0bf62f446c98a25138641cc51388a5132a185c0758bfb05023c0c44387af0e4244bc72f428189a224ec5d085bb15462b9452e8bdd1e0e26941958329111622446be88e90792400c1d682a3050211240df8a908c5f1e946c6862f22711a6689c8bee81531be437b86f1105a209c1e5865110aa284c50b89951a5a270c35b8cc31b4e39dc82d8f970d8602a46fd8aba8adf323465789a51b7e3102075c6510b7621144858a13142e2654696895d1386330c35b8da720b611cc195832920e61b1444581c5118e0342051c0eb0d162e845d98be716be16ec34c86b30d622b245fe80631092028c2b786f117ba2fbc2dc8bf50f8e07e443788a9144203bc4d045b990fe0c443ce87d7103915be5fe806317662f9c5fe86b30d622b242dd868b0ade474c5fa456f8b7636a44cf8e77171a0c4472e87d717dd028e075869917fa018c5af832317422ecc2dd8be70d162ddc1e3856f0de21bdc37c8bdd17de1abc42686670b721e948e1830310c239ec36986d703f21b842868995124e012c0518b0a8d5f2ff45bb8419078e0c8c5518ae514ba2fec76d8e9904aa151c32d8a21143e249c657893b159a0dc22b7cbfd204a2dda2b2c393233913c64b48e7688f7287c12a419d8aaa16da088c5c509a2264a075c21717ce1a640ce80eb02222fd45af86170de22f7452b8bfb07a22fbc37c86f7104e10d41918bb317422a8c5728a5d065e2ff492587c7031a11ec08184f10f0e27145098a0d124e321c7f28f9310e2108481188bf111a24cc0638387068913c61e88565020616ec5728a5d071e1f1c1918aa30ade2e343a3847d09e2284c8df88531c2e3c6c3c78f3c89e3133c4b88dc91e421cdc10182330e4e09e4245804309e115be86581dd071e183402586e71d6a351c2d280fd0176072c88891e88acb16ec31d8669114e2154632822514261c9c4ca8de488f70cbc9258b5f17662c2c451905d0c76432c8ee8633010a22a43ee8ac9251e052463241118de22f745f78bfd0f3a21fc5af861714ae2fec1e8882706462e845518ae514ba2ecc19781111246249c6438a13237e3f949438e170826013c8118659165230e41c783190542119c67f846d02fe01ba088c6f117ba2fbc5fe879d10fe2d7c30b8a5717f60f441918bb317420cbc08880a31616437c61541119322265449c8a13022103ae0ce869901d62f745038b5f06462ecc5d085bb17ce2fec42283d112b620cc4ae8a0d124625045f78bfd10a61e1c08844178626089436540a3819a36040518348822328845af83d1108a0c8c5518ae514ba0cbc30b8853250e385c7f291bf0cb23cf4811842105620a9c473888e81d7067434c8b5f042e03ac43e8da281d71bf41918be717f621141e8922b17422ecc2dd89a5133e25644ed895b11ba248c4c8887f01d62e3486f85b1161603347868d811af60d141a48b29093e18ec32d836f04061c2457383190dd603c413e81b9008604420cec69917ce085c197819d0cce105c3788bdd17de461c81c8e3b1ba1105e34c819d16ee2d7c5d98ba10b762f9c20b8bdd0b722fd45fe8da90f8e287c6e344178d3206745af8b7717662e845f38217082e2ff45fa8b5f078e0cbc0c6847a882f199c1e383230b7621e463880eb12b62e3449185b11ada1b943068b0a833b257c5fd819d16ed1056259806e833b2f9c5f786f90dee1bc45af88450d321af45d98ba10b762a8c5728a5d0c2e467c5fa819d019e196c6b890d8833b1be437b86f1108a16ec20b879105fe29045098a15141a)) (q (ReplayFast.packedGroup 6 0x9ec01f83fd023a035c0919043259a142c0ce403f81760e6c01f80c31cf206e47bd811d0c161834020873b0eda085c41a8f2d17ea2e845e18bfb17ba2ecc3c490a10d1a3fb4739419d894a005c26c92d8808300fc061836a807f0e6c07580bb00960e6c02081b90252035c0ce84c325a216dc1cd83190eda2b8c01f86cb003a410a0cec11d0c1618340ce4041823a182c306823f098601047bd819d833a2ecc27bcbad1b2e2eaa0cec19d17422fec5e882830ca2286a0cec19d06d32e646cb8b9a833b20d493d85bb033a267c64685db2466194439f8bde833b416c44a8d970d2e2faa020c11d047e13dc27d860d0736012c06b8123033a30241b4821906a2010426c80170a1609ec18c8881085a11a2285c2650a150da61b486ca847f08fc44ec76b233908fe08e889d0246035c2db860b0c1a0e6c025823f06d209ec36581fb06a200fc4408d94913b0474305860d1ef608fc1b545b781760e6c07081d71cf1142e2168e0686d30c64968423f8eda085c44e419d8176012c1cd8129061a4b341a886ca807f0e6c02591d300de0e6c02583190b5a2b8c28484a5007d047605d839b009604bc6a3811d1d96030c07281b9033a398c11f850b042e0da2285d1c706d324ac28585b70aa2474c037423f81763b2c025839b025e035c73181d1047e0da40204e639cc6012c08e928d042e46b4189806f0b461474857850ea35b02ec025839b025e085c06b811d04f61b2c0fd803f044613648d6806ea51b067405d8ecb0372012c1cd812f01ae03940618d47238e4a348ce889ca51b0e6c02583190b4e09ec365850d03f6136401f489d9e5a300c44e51c78e761dac3b68f2d113b20d45d08bc3176642848e3868d1139398e0ce804b1cc64a347784e63809602ec76581d11a8e1ae211fc219047e00520cec04b073602ec09780d701ca047469f90491d9607440ce84d906d322a400b419d80960e6c05d812f01ae039408e8d3f20920ff46a38803094a142c283876d0b4606742a98866823b0e6c070811b83ae3ad205dc39b017603ec731811d01c2046c94683fd23ca09bc1b48464a51b1db43b5928c94a31364283411d9cc602ec10b876d0ed61cec08e80ef07363ad40dc81dd14a1398e08e80e50be230542ab881694a3398c796883517862ecc850868d1b7229428e3d1a525ae176a8d2c5bd0b762e9a796cbd1179e283c5e44d3f84320ff48e340bb81fa04741cd804b0176469469f81cb09b203ec7964d3f8736012c69f40bb823a0e6c02580d701c2046c96d80bb25a6142c26c81cb1a7f0c3469f52db803a3cb2969c0bb094a41dc037831325a54b662d18508823b0e6c08e8f7b25b64b641ad83fd25a14b6e18c876d0d964b66113811d25b64b6496852db823a445a96cc76d06d54b5e666863d17894b4e13d836508c94b36048808d061a09ec0408464a34b0e6c0258eb50a1a142c0eb855120ee46940374f2d807a118610c824104f10dae1cd804b06aa0d5c60a821906d609ec186845d025203f40e580fb007a13648d6436b8736012c230836b025111861cd835704ca08641aa83fb07f20f9c60a8d330e46012c0ee81d108c20dac796824300ca168c96685090b0e3a14968d29924554b362058559224220947accc031eb14b2e2be85890dd94b1e33d8a46812b2d7c04a8b449c0331943928229044244842a6806e986730cc70052c3a1e62e82540c7a315022072960c2290e414afe2d28e6e803f005c00f52b982863d9a6b6c3231ad94ade58a838315ed4ace3e184a29e2b1e3c78a52b1864a08541a552af93061802695c1551a554aa66098838a11f050c0f683ae855b2904156908ea53b309c3c1529b95aa1a2294ccc0310694a460a183aea51f20e4944cb7306ea2d0293dcbcb1b2e2f22828c2b7053937ee113839906a52a868288cc30fe21fbc6fd89d48ec31d743af8b168eb31d845fa875917b51d86550876116511d5e3a88bf50ea72f6c3ab8b8a8ea31d443a98b8ca1e72e3424e8bdc8ea31d4487952798e7e2f6293acc5f24e30894037526f806a37f2936cb5d181a2d620c7c18f1bf949ae233846d22b641dc163817f081d2e0e5e5874b170546fe5c28b871b331d5c5eb44cb8b36132c6cc91bf0d9117f607785fca0b3219482c8860a4b747cc5c3875d17c9495e15a8780a4a3204c170877ea03b053480e52459072304c9218d971679490e6cb8df7160548ee1c9804b061d48de025892a8eb31d645934ecb87363b2a91ac2210e4948b62a1853d0d8548a61708684a41b424496552058e1613aa724c2291c9147fe6c789a482231bdc08851f7a5220eba82fc60920bd47ce3a2874b171547a637586091aa1474e18a822304f947162c68dac843f087c3904b858e7e1d2c5c251c3996a01bc43382c30e4146fe0df89d4a33f0c5413e82c5103d46761cc8722a27311a481d846ca25f20d4606875d170d41667269058a223267443250f38eba2e123a9c75317b9437e5fb875117bd381e0e88e06a1671d5c3ac8b1698e3456c1dd431f863e2b7c638509b811a223a6f1c8411bc621ba447c88f0785424614887a30efd417614683c08ff30ee43fc505b97322eac5f091cd112940962599156a007456c2344ff78f8a397a7e0c2e107753c863a48dae9e170f14782c84110e634dc7404f03852e393a72fc84121e5386615f83ba9bcb1e744a94dd38522) (ReplayFast.packedGroup 6 0x156c84391f4847b21ec11e42bf9cd60c0c7fe41f996220dec77d836f03f221fc12942b588ca0afc15a83ba857f3f0418e41f995e20774588844f09ca11b423482bf063a395c59684e503f22c4c7818b2489cb109459681f91625113e57881dd23761394227860922560c5c237846d210e10b400985a919061bb2227caf103ba13944a2844f163125168538e3c889f2bc40ee84e50c762c44595844f08d211bc2098425062e2cb458988a71b8a2c745068c8714aa2c6a227cb2b15e207748dd896b002616a4272863b078a421c4a28413089e2cb47fb9216928b0f145958af103ba2c445598a7308da0afc4538b1d0b7a210c7dd8a0d16362cb464389450d42421452a496b95e213940ee8b11156629cc0c5842d260611a42368b2b078a0afc4538b1d1636251459644e583ba46ec5888e3509ca004c21680fd08d20db44b5860d0c122a74094818301da0064123496b83ba41d48bc49458d42170c42086471f76284c50689951a5a321c6688c4f1f2e42846fe44e5965607745198ab30b524bf437786eb162e182434586b1163640dc58c8b1d165a449432384e51356284c51086210c3e215470d8a55214214ec0cb894489cb265469685d909ca25aa71ac1dd23764c0c00985a90dd616042c48e3522621ed498250a787fe429a71ace3510d2113c64153058efa2c92981c1dd085a44c433d87b510c146ee18891baa603256c4e5899118c60d042ee52ff83ba21ec1cb83fd08de44cc18b8cdb1c7a4be297ec1dd0c1a1bba97dc6f9134a07cc39a52f987fa4bde43e8868a5eb14b40434cd399a60952807c0e1201d4bce8448620a5e30c6c40f52ef81c24bb61c683549c033d443d2907f18e600340c38e00a5d7036c04352e98f764b02973c0bd06a94b962528352a5c7155c63e52afa55e26028ccc393233148a640d881d0b5241b49148780a5c31f543eb8012a22b445407c4eed9dda214224ac88d092a30e296fcd9717d14b763bf85830f053e3e2178f8ea5b7023c04884329b7b1bc424b849f005237242de884719e61f1c502895d24fe21bc0f98a1f131e1bec30f80b70ad236f2125c73d23961e3412552c7a0fe4b1c33e52d99322176a96bc7c720e125f62b0897c9bc31a446f051f5877a47d40bd806ea5a703740434c59a1963164043528d9cfa16da0f0c17d03c149a614c83c0a47b1f4420f8870a46719047768e72869b21fc1a64f6f8dee3dba185c30b17f5460e8959182a3f7069437351e58e421c7c11484b700dd475607386790bdd366e7d886471b35474e21483ba9a5f10a4009475397fa2ecc22b8bc28113170c6974087810e02223a8c8350ea21d4a045c3951dd241dc27f40898116022400945498a921df28e3c1490c6d46b68ad842908d546a60ee860d1d95349e2e7884d17aa26dc8ea89951a4d46965d086471785457e37586e90b62184a8a6d0232352307a898c87d193a11a281dcbfb1bc62ff2757c46908da3abc81d5111856a0c72886c0e700dd43de3038fd8a1cb2dc43a68b14954b18340258aa494b7296c27350b781ca42be3048014a15b29544b48f249a5f1a846978a54810744fc04150a190de0b7c43950858c8e104c0cb84690c420f144c28a171f7533261cd8cc892232444446813f1ecd41263b58d02a08716f48a649a78f4a218438f8557134d19f6432867d1d413fb62ac85ea9fc317ac2f785590fb53d6e1f9915f213d3c6664389551e313d461f9886310ca31cc65a87bb02f649a411082ec9e7f1a4412a4f2da45a1762761c0f1111934fe0228a7099431d3441a4c7d8f4a31f2564c3f3223d007e564801f1a7d2a962d8876d0a1928f618c876d1cb9004e0098ac893630c8c51e44579e4a1a847a840a18b86211c3508c5280cb19dc366403b8b562a9200ac6770bdd004e00b8015002600ec0328839106a0dbc39d801f013e0dfc1ba80a113622ae439f8279044e115a00fc8350e760dbc00b8015002600ec03280a1181a1d3400f8ca11361398e30386771fb1398603482912261351e43d8ec29a7f20e45644d33899e42b450249e58c123f3a049c09300a209ca4dbcba50ca22ffa4b2c0cb0bb52456423908510dd1e5e2c3850c86d7421c0c3836a890b421c0c3872506d7155c24291fb00dd02b618189b6800f32bc64688430b7a3eec42885d9056605bc2a28d7d11320184466896513ca1e5c00380d106720dac4d24007800e02b448a4797991a16f42ec8545093a1e5a669cf5b1449333642087c70e8e302434b882d18a5302685b8d228bab17547f04b938d223a62577d10d133d26b634b8cf112d222524b5c6a111291abe35791a517251abe8d28e608c872de43238b668b6f238c57783bc83c719dc88841a382fe068c0f1450ba2ae0ef227fc9ad00dd13ee3c590e4894b08a403742a98c861aba125cc610fe243dc154824b0fcd10566668bc517a618f45d1436b9aaa1e5a186c3db1e7d09be843916e847f12c42fa4123913625ac2dd8f970bf637f400384d6823b105c20a40bb89521422020c06f196a394201fc5b7023a182c05d803f07fa010427f84fb02463f2c0374123873634cc45480d71a7e412409183fd073647941378465085a334c00b4041807e0ff42db811d0c1602ec1cd804b00820c4c186806f047e035c69f9049033a48f4132842d06d908fe1cd8d32808300fc88b85b70d96088c037839b0096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3063d4831d01b6020c10b88a718ca1e9c17480e70e3a0304043909706b205e41b08ccb0c6d0306073814d212a0d8c0604aa9a04e34223f7d1f31069036e10b87a50f3a0c740ef87a918ca1e9c3c380db0fde2fdc5fa8be516ba2ec49048a4121522d0c4e2837506f60c8c5098b75161234b44ae81db106a1cac8f986010c1a03bc7654a4186de29043918b2694830dfc1c18b7514da2c223f7c0db06de085c3d287a9114e1af418e81df18ca057c3d387871a322fec5fe8a5d15ca2d7c5d08be71766028c3e38b451eda2ddc83b8d391cae2aa44378a1f144632bc4fa8a410fde16ec7bb90d10cb2358272bcbb30b762ff45548c529a731d243a38b2901d62e3268cc0db06de1e943ce831d18ca1e1c6068b5917362fa45d685bb23ce373c3af8b871646424c60392a9138a0dec0ed8a13160a2654696860d1d963ad407780c30c021774261848b02292aa634590cb071230f206dc79d01b620e45fa4295829a021a06dc0db10722f9a06dc0db182e2e8206dc31d01b6305c5af40db81b6305c5fe40db8f0e1e9418e81df052a319410b87a9114e1f1c7b68aa910e2287c6578c1710a627145bb83c5168a0e2484b835501b64bd494b4aa98f0e1e9418e81df052a1f1c7b68c65042e1ea445387a7182e2ddc5548a0d190e21bc34590cb01462d141c49077187b425c975835495532b9452e8aa302be3c545208f3d176616ec7bb4295982e2fea0efc1df15522d82122c2950f3a0c7412282010442492c854883901f621663af88348acf086c95340838a5a12bc041431d8ace31940a7831d0d661ac427ecf8f00250c762b38c650f4e1e1c72b8eb1063a2f445fe8ba121e221045068c870d16053c43984131a324aac0c38a56863b395c27e856718ca1e9c18e88390d16053c3c391a11a32482c52b87e5908221cc31d8d38863b31940a784131f5a1e743d38c650f5213f42b3868b0f4a220472b8eb1063a1e1c42c8a0d142e321c4e18f0316862d2459d88410ca220d43f2886e90b3214c7408859136e30f2781c79d0f4e159c3458e570f0e3c0c7add13717f13c0e4208e81141a321c437883906ea4b147cf47e58fca1b0a18ec14f0f0e2cd45d288411e063d6c2098fc11d022834643886f0f8a1e1414b84131bee2bec18e8d4116cd0c768ad8b7d03ae0c742354fc1829e3eb27adcba5166a3c141ed92c516cd3c2e149918b18b93c0e3c3877907860f042098f0a9d63159c632814f0f523ac272bc4fd0f4a31943d38e5717f53ac689f863718ee1de488283c29caf2d1c0a791a123d934660a78f8f00263a9c218818707861de48e3456798ca053c2b3829324d2061c31a87f98a56452a2b3cc65029e32943d487a518b2395c0439087030a1fe227ecc65029e1ea427e87790c721ea4632814f0f4e42641dc8ea71a32004a27ec4fd0acd346601587a718ca42649568d19030a0d7c1aa4e5798b214ac31c817b02ae01bc56080869c6b16ec66842e38c1a2f3c1718bb09bc3077430686e69acb061471f866d01be0adc7ad45398c4e14e428b4d4d8ab611a42338181058201ba688d067164d0b8e35e8d090c16355c8918bf724122e7c2708bf502062b8454f8bf923be220441a883906de34444c88a0d137a176c42a86c501860cfc1e281b9168636541ad8469007e0b8c8bf4d11990e34a46688e1d10e6428444a8d9303361cb40914d0997162fd47238be4997f1a842788a54985b039492e4b1b9a9a2882578c6411bc129e6310861f02c611d46174a33943e21ca4fbc96b07ea311c71f886092d721943408ea091ef34241a1416d82da0f6c75847bb81ca32fa0d3c46f08ce069c826458b83060b0c1a884068ae3454c71f87bb210513963c883dd1a75115e2678c2d1ae90b9e6b2867714f2005215fd213168107e6060808681ff2d8c1918b48807b03fc01e41c783ba21fc237418f8ece27da07dc1f901f63cec58940fb831e2c740fc8b1f16220dec1ba8efb156629cc1cf842516361a342e180fb14722cac320823d137e287c36281c7165908f64218caf131e215431083c5026a0efa07dc36f16220dec5788efb084a03ec15f823d05322c9211ecefb084a063c12981f916220dec578836f047a3ff215fc297164908f65918b1d1636091c1b680ef01fa2cb435a8e470026211c58b85a709b2115c3e2858b0a522c9207dc01901f608f20c7c1f916220dec5788efb06de3cec5898425031e006407d8d11047b0db41738246831f07e477d8f3b16261094129818f047a46440a784e5057e2c92272cea3164908f60c781f9163e2cb477d8f3b16262c6c34b8253078a0fac8ad83ed165608f42728e81141a285c64389c3106a3874364873b0f8a16342b88d0f228d15c640f845f103513962728525164913963c386310c6e03e435c8589076e1e04592423d96220dec0fc8b1f165a3bec79d8b1316360fb4595915b031e0dd45598a73038e287c65783c5165a3a043c38b250a4a47620e3c8410d2e387467890a10022108c4a488db11ee01fc0e385711c2234b47f7418f83f22c7c5968efb16223cec589837b16361a5c1298ab314e618ec11e8b2b108213941e2915b10aa19ac5098a0d142e2c6481b89951a5a321c66889c3189e3e5c850818f0d89139677d81f91e762c4c212844f0776282c2728557106a1cec393914689cb3bec0fc8f3b162610949078b24889f) (q (ReplayFast.packedGroup 6 0x155c8734d4b86de0d4c693d08701611a3e2f19099210e41dc89a80b08bc70dbc1aa41178bd2178c08b46899a960dbc197837b06f2482c5878b2d0d122e9489f866f044a317c2cb46899a961a244538417172220d43a58bea8d13173c2ab848b17fe165c3448319030e060423284251a4e2d8a2c9c5930d1e1b0a1e7c3cf1ecd44161fe9200a1ff14949074829991a32bc70b882923d5439e10b871ea1b7018c5f950cb82061852507c68121fd1a4e5fe8a0f17f10ba634982e88deb1bd4194895aa18f431c5fe4d598f4a31cc4d3903110c212143b58d58a18f482c41c44f989f2218285dc1870306471c29681f8a1630b0c0c1806e85171f5c3bf828b238142ae8dc87d1083642c280dc7932036498269bcd3721d9429e32386a11d31426e2d590958966143a4afcdab09161b0c87388948b3328944e18a211a5a26546d58cc30b3211cc627895f18d941b68c387a5220e1c7c83684b3095202443429066a12710c4009508581ca045a538c4cf125233744ed8ed314e1420e0ea91aca0fb311493450678efe1e0c2c1852ea0a7191c3508de29bd337a43fa504d877610c42178012a06f03cc0788c2095df2bbc44a5027982e25a486b501d883a06ec8ca41a181e6068280dcc1d1c353ff639f8bea98b7316c1dc86330c6e16040094c5b82aa316a7fdd03f0b6d045e1ab8229022e0d527fbc69716f53fc6069800522913f3e96b8dcb19e53f062678b64998b3314340ce3f08061a02662ccc5196a039c202907c998b3f3c7e08cc49f9f17cc7e0c4b725751a0671f82290d020d627cfc4af0e491a0671f82290d0232d42f487249f131934459436785e20d9a7b0c37d1ec136be6d78de99bd241c2788c5c30d4603cc2ff40078c8e001a787c44d05ea20823ddc3990f753a4e20e8e929e07012c23085b10c1a3ae4287848301ae498c0974ef78b0e1f7a769c73505ba1cc26e8c41d1ba130de1c68c36801f003c42a4ecb97de3b0e5f18eb1a4f220d2757c0d9025d3a5643f83190b6242aa741c64d1d2939fe5c48b85106920260ea887f101216bc8d64e578b86190474185fa9b330dd45b94b85970a3662722c08b182a06143444dfd903a3af43ef4dbd862e44aa6dcd1471069361e30690749b0b1aac86d442b885610b40094d6190fe41dc234846703b60c5c0374d3d8d861b142a08d849a73342c3e78f8880cb21e40324d1984121c42640c7cf1901333e353841d10e5332e0ee887f19911a761ed8fba8d331a7434c4b5d8d52333a57ac6410d1a36e480b426f92d609bc83f4a71899e170c4b7899f0c0231bc0798a708e7b1a4431e85bd0e7a4b5c51089951b7a17622dac5b5011e15ec7fd461d8c3a308a083c209020e0a12317c1dd072211b20d5c1df245e2d8c12d81ab1dee199c5ae886715ea2cbc665862f16ad332e6658b5e95eb0cbc71d8af496bb06ac7f88ef68357096c5af8b4b0f4a2d5c3cf8b5d0f56309c6a08b2f148e4bbc0d54ccb906a1cfc5ac4af5a43e3bdc333884916be4aec597887d1a822d2a0d5c1ab15e9328e33692848ae715cc16988ba8b23128c73f859e803f0c642d8876d147a20943cf87af0f6e336c3e0834d03b616242c8846b05e2007a61dc2251c7930669418ed31875305e20e8e448f9b1f3420d887095531a748634007991a001c7d84107905220b44188106892b3c3c387870d0412125210fd183043e03620a2c03d028a07e253cc6090bde3f3c06c4a418de2115a11cd27f047126de420901a8fdf009453c424b80be092a17ec25105f91f2e34b90ba8f93212491e42e585ca49420abc1512135037e39e91ca810f037c043414b8296021a0a2c145010d05460a8808681ab035404340d981b2021a06bc0d7010d03b60ab8086814f029c043401b803603b20adc01b02b5006600c815a82030064080456795f62bfc7dd8b0c86c3305c41b874d164d0ba631e87c884a7038c33c8d3c848b012c60c41f58e8e4022031c7a50f3a018c060cbf7048a2fea031c217010603043ce831d0f5231943d38063107220d41b78a410ebe1c8c3a28b22829b26dc5ea406397ce018c5fa8bfd17a22ecc17484b5199a2e32060c7a50f3a020c18e81df0f5231943c380c1029a07d454f8ae117ee2fe45e78be516ba2d0c5cf8d57138a284c5068a171bee26546968c871386313c91e8e4b092637f46c341f583ea303478841f583be1e1c0818c0d16b22e6c5f48beb152e2b6c05f8bcb167e43c45098a0d132a34b46438c4f1f2637cc7258dfd24bd053689f81f5029909166068be883eb07d46068b3e83eb07d46068efc83eb038c880912e829b2f945a18df71612038c88087ee81831e740608bf481bb2f4406dcccd176503060608083063a018a060c7a50f3a020c18e81df0f5231943c3913f11022fec5fe8b5f17ce492c5a287c7138a3db45068b77190e21bc438868b082618cc1c781751d5d020e3d2831d03be1ea4632879d0f0e229c06d90271a0e477455480c106c6004c1658083168a2fec5518bfd14ba2b945af8be717662e3458589c50f8e133c3a38a13141a34b46e48c870f961f0c39b8d231d3645340fa8ec281071ea445380db23ba0d8c00987a501821e74632831d0106341c1228087029a037465188c50da61b5480e8409107248fc8298252848b31943d488a723ba0d841b180130ace09121b1c8a722290d863bc91c722c9) (ReplayFast.packedGroup 6 0x231c47281430c2e2a1432e8afb16ce332c20a475390fe18ba32ec769073e1c8438f821b095e07e4931803d16022c1c57b92e110fe48a2171ccdd06460f441a48845127632bc4e282a7075e02ac566885502e238845fe8ba108320b8c06988c912621736027838685c707bc65789c50f0e0b5c6ff832312762b345fe841916ee107c66e83d10692211415383af015604d40cb80af018638841b7809702060ddc0248b2914d21da410d871f061e2f9c25789a50df21bdc60081f90abe00f400940af85ae337419183d1069232bc422885502e218ec4e285470f0e030c7108193012e24ec2e980af05c60a9c56683af032e186c0a188e911ca232c4d780d30cba040c1bd86bd17422f0c10b8fdd1a061852171c6fd02e2151c012851485af337419183d1069232bc422885502e227142a380251c42025c49d82d70ba602bc17180d306f604245518bfd17ba0aac45b8be7122e0be41d5919b1ece3cf400481f10f9e173430b87528f134b843bf45cd8f9e35f44168f490b9a37d42698a211b921ce217cc89911d618ec09a861b1e92050c5e186bd031618cc63b86b885c732bc42283d110aa27142a3809712760c8c46388cd11ca226415582a7159a2f841d784210c36050a16bccdd06460f441a48caf108a21540b889c50a8e00947108097134a0b5c1bd80c515462f746aa902885af211419189a5195e271466e83d1069221540b88547004a064c04b893b05ae2a4c5f08515054e2b341d78bd701561be437b8893112e23ac46689170ffa3eec06942d7995e21141e8885502e227142a38025012e24ec19182ab050a226445b88eb119a245c7f88f670c8e0be20f7c19307a233747108bf506f62c246bf8b7506460d246578845109a215431d839f065e42a4061836f03de355c0ee82d705c63ad216bc1931a1107be2f7860b1a11064e04b893b19ba32bc42283d10646271442a8f1b0f0e151c3c48a450b9e064c32681ef1c420d240128c39113222dc46689171fe20dec084837715462ff45ee8b2920922e345d985c308fa408c85641ef832624ec65783d10fc2211478d8855138a151c04b864d004e22dc48b82d70c3623fc191832f073e26940f78249031a492c3478a62832729142e78caf108a0f4442a89c50a8e3c6c04b8cdd065e30840c980271a0e09241bc8f3b1d1e1af47a44d079842064c65789c50f1221141e888551e3624ec6934c21873e0cbc65787e1138a1e1c3c4884507a2215431d8a450b9e151c78d8097127633741918a5d17862f749259049042e1c843ae82031fba0d240b88899116e3d2446689170d7a432c7f84a45995e025c6838a5d0fc22e84156890f11ca211470b8bfd148a0f4442a89c512763374191818d18420d242e980c705f226943fe83aa9a0f291465787e1138a1e244228f1b07a2215449d81931a0e2e940c68d279842059c8cd82d703da3e344894c21804e32bc4e28789108a0f4442a85471e36025c49d8323113222dc44f88eb11fe245c4d2821505ae02e46104d078326009c65789c50f1221141e888550a8e3c6c04b893b19ba0c8c70b82ad116e239448788ff05ae0be41a28379042a0014610c1ed25290be665788451c2e0f4442a89c512760c8c2e980c7134a050c0cb82f8832732bc42283d110aa27142a38f1b012e24ec66e83231c420d241bd802502e2226445b88b311d6233448b8ff10ba6031c4d282f90ffa2aac0c98bea8ffb107c21087fd25210be64dc919705f21ff2522ccaf108a0f443f08855138a151c78d80971276337419186171f7619348d28ba5148a2a1c44c88b71166233448b818d12ce38841a4837b1fe1259e657884507a2215432689c50a8e025c49d832312ce3082624cce113710b5e42283d106460eac8cd82d719c1308644f89a4946b119c51a926a98032a8c52e8c20958f1da48514a698ed20c64514c38f04f9259e30d85cb03da466a44fc2b1231207ba17cc0790285087e10a81ef0f122a7c8ff8bb0812f025c572409b92263d9a04bc05700a601cc03a805500e2025c6b9807500e601c402b805300aa365c55a409792ce2b1c66e8caf108a0f44191809b159e2bb44e288550f0e18ec10f8ad30eba025c17c8c68812f01d4039807100ae0264029809d00aa0dec557910115862b2c34b8ab50d921d2c44f80968ebb030c1a482f9840602c210fccaf108a0f4404d88550c7627143c38967158e2b3c17c837b155e085c30489e51a0e087c46242f9995e27143c382f8813732bc4e28967158e1e1c80a864115a628a417c8ae1013601d4039807100ae014c04e805506f22acc8248ac30eba2ad457687c71bd22b2a514c2f906f20dd41bd8ab3157e2abc3b4831910fe18bc75e842a85f3337417c8c6892cf32bc6e289670b762b2a4b3c32307a2191c65789c50f0e2b3c66e8c8d108a26944b380c70692080c3818ad7042e3e043934967908a0c8c4d28caf138a01cc03880531276259c474891302861ff48cd4967908a0c8c4d28a691452259c44886f915b5259e37b8ada83df1c0c0f74543896a181c2f8453f8a8a150c42b44f5808a300427a85410a7e215a26bc87d1dcd128e251896709ad1a269708bf28bc72ff441c90db0bc62d2434780b1044a31245fe82170d121c7a347cfc51659178e1b78d4b1a4e08a462482170bc61a3c843911c9a4f349c1ad4d4b830a352c114806f0ab6))) (q (ReplayFast.packedGroup 6 0x9c04b893b0646226444f88eb134a026c210841914fe08140018005211d026e657884507a22154012893b1372465c0f6809a80f332bc03b89c5108a0f4442a8547004a0ac40138193012e24ec1918b77083226e48cb81ed02ce22dc4f18079134a026e30d800280f30ac484540778326000404d8025004e025c49d8caf108a0f444e288550562151c03b8079137207b46a48caf138a21141e888550a8e00941588027012e22cc5518323113e259c00189a480f300940138caf138a21141e888550a8e0ac404b809b000201dc44c8935119a040c21a8cdd0646013c44f8387068a26942e98a5e80ef064c5fa893b19ba21141e8884d06460cbc1cf815f0cae059c7478bd107560dbc43f81dd082644e2000c09b004a080c49d8cdd195e21141e88323065e21540f780010cae19340b38e8f04c20eac07d841306321d4c5dc82170d962e0c41a4001995e271442283d110aa151c01282b1004e025c49d8323113222dc475891705f202d4124889f134a00041028003000a07b41d483af0842050a001c025195e2714158884507a221542a38097004e22dc48b889911d624ec1918f670172050c03c819718910006422839f000201dc0018a8f150a4ae217cc025004e32bc4e2884507a221542a382b1012e22644758d7d03de026c49d8323065e1af443f81dd04c2227c16689a501f6332420989b9232e07b405c861b1e92050c03b8f7483df32bc4e2884507a221542a3809b004a009c0c9809706462a7c0c6820503de0be42e78e17113e48244d242f983262f3c5e08a9f195e271442283d110aa151c01282b10f0e009c04b893b19ba0c8c5cf8f490c12059c8cd8bb103da082c5ed821f8eba2312105c2b1004e24ec42287031ece269448b85c70b8a225a0f7c193031a2a7c1028caf138a21141e888550a8e00941588027012e0c8c74b88b31afa23f40f78209043d07be5e08787040602c45ed409b8326026c7938bf4813732bc1e8839f013607bc05a824904160be45428a8f04090be66fb8afe8417026c0f780b5195e21141e88855138a1e1c0128203042e082c17c8e651fbe0d8e0248a6885f319446fb8b00841732bc04d89c50f0e21141e888550c763b2c18181ef016a085c18c8547004a0ac40138203012e0c8c1c782750482029c6fb8a6f16022c0c74b82090e0622cc44889a50b8a2bf20f7ccaf0136271442283d110aa151c31d802505621e1c0138203012e24ec1918ef317a2085c7d48e97174222dc48b81ef1652227c18c89a5071e09f413a804904823f7c5ee8bef04120c0c7b380a705f107be19782491e75026e0128193012e21141e88323013613340f78b0b195e080c1078bdd19ba3c341bb825f1d22082c83488570c962f0c5f7879d0161082e107820b15461af40138caf1e62159c7a4851510ad07be266809b06c62134197839f165221fc1c781ee899b026c1b18cdd195e21141e8884d073e215413084cd09df3a3c16644cd90fe0cbc1b781ef01f50b364228323012e00940138caf07a221544e28547113e269415888b7122e1af449d8cdd068a174c7a482050c36000c7b34261804a32bc4e282b1108a0f4442a8547004e064c04b8cdd0599026e01280270326025c66e8caf108a0f4404d89c510aa151c1588261059b11dc1bc8e8f0a2909864068a6f040a085c57f4205804a32bc4e282b1108a0f4442a8547004e025c4b38f8881371cec0128027012e24ec4e6884507a20c8c5518b0b042e2f0c1028b290ed21db45ee8b8d17ce08441048f6f0de226946c885cb1e52026a102c025042e2f0c39d809719ba32bc42283d10646083c1bb8bdd1d22097c3b385b9171a2f9c29f864b008a215c2a0853b040a133435287cf123e25b42774205804a085c66e832307a2083c5ee8caf108a2f0c04b83771d22097c2dc820b004e2a8c1028be71ede2244489893b1ece04f44458987111a1d9c5c680450a7e1cec35e819320462b1460089b9059a0984486897509e916e655180271e62159e7b78be686c721fc2d483630ace023c01280270326025c657884507a2271442a87870a8e0ac410b8bc30c9a2fbc28a92e1041e208418c8b288acf00940138193012e32bc42283d1138a21542a382b1042e20345378aff0c9a1454459820f12cd0d8e2d4887f004a080c657884507a2271442a87870c763af440d83170faa1624765834d06c61c9c03784b31d890d8e2d4887f06c63af43938317096e44ac1a6806e86c71ecc687912b06990b8e094812d0c1a2a7216bc1dd015e071a0f7c319085611b451a81d51d2a004c024830e815f16a475e88231d7e421c3ad402599ba0c8c1e88349004a064c04b8caf108a271442a854702e20b5c37e851519ba0c8c1e88349195e211442a8171138a388449d82a7159a0ebc0cb80ab05c6191c6d1814311d224cc0578bfd08321732057ccdd06460f441a48caf108a21540b8893b138a0a9c1d780ab159a065c17186470286239c6d186510b9e0a8405782d703de388404b884d065e0de46bf80fb0ed219745808b070ace2bdc40285b906c6004a32ec413108a0e7c32e8ccb16f629fc8118b691eee1b6232ec6510b9e21144268bd5151e408c05f8f771f910b8e66e832307a20d24422893b195e271415383af015604d4566819708260b5c42a81710f0e07bc0618e21109a0cbc1cf82e306f235fc1bd80fb01a6) (q (ReplayFast.packedGroup 6 0xdd453b40a5981a2a8a01bc03700721f1c0528738851737bc551426188ea3c02117c29503f1087e39d871f1805051e14c829102a2051c291806e842b023c82640a38f3e21ec6358b45043e08540518862843f1e7c43d8c6b17ba218463989a7193a1da42a692e2842b1e7c43d8b8d10c621ec7738ba1093a2f9c378879f18d62d141f68b5f1aa60c8c5e185bd1096087c10a831912b62ca44e58dd6843f327443d85531e39085600083ed16be32746a98bc3109621ec7738ba10b7a1e7c6358b45064614cc1e28be70e8212743788a5d154648c45fe87c51b52256c41989d71396250464087310e661c4426481eb04223ca448890230755028e64e887b0f3e16b488d8bdd17ce028c594876d20f1028e5fe8d6310f63b9c64e83ed0a660f145d9800116be21243a1820f06462e8452e87e1109a16ec2ca80a312b636a449e8bc31396248c4cf89d70d421c3c7db8f0d069246e47ed8799018e0a9c7cb83a9033649ba102c76d2145011e32c8ef88047000401188ad008d00060008ae483df0fb46a34193993a218a075c5a90025027633a88d680eb1a042f984b7148e0d62039c31900e5007e74a801f0f6a3272039c39b15c5019e1f68067089e218a038c14b00dd0006000883880af0aec7f0405583ba0e3c306876b2352012c75a841701fa426c0378183030a4b3400985a51de23782029c38b01d5000603a807300e2015c0298055156a20d439d8001157e0dd455b836f03262acc6cb872315ad02661139104800308140f7821f156e0dec557800115d221ec0c98ab3063201d4039807100ae014c02a88350e760854561923b156a365c56b80990f5e37f204cce251ea900060f78ad315da32240f78ad3043e2adc5768099013a1b24420837b086a01d4039807100ae014c02a89c1137e26f46968001190e21cc4378423156a2b2c4a488db106a1cb47f7421f95b62bb40c98ab306de07bc10f826115d22104569807500e601c402b805300aa08bc3208acf042e1c8c6cb8d72845f07bc569836f03262acc11789bf195e365c42a8ad7078a3212130c319222e0ff443d8d4308de10b465d421f83262acc01f821e83df07bc557837b07022adc55f820503262acc03a807300e2015c0298055063221fc41a873b156a1cfc56b822719fe480a12fc76919fd087e5618835042b1d2c56d41ef83de08165708205106907be1b781ef156e0dd455f81931566082e18c887f199610ac6f782d683df064c559820b03de2b5c6f78722841720d40c98ab30e763c0c57082058e8a2b6a0f7d0c9158506c60728ad1044645f20c9cae500e201cc02a807500a6015c6508ab48287129c2f540b99f4208aa058d18701624ba43d2871f220e41b42a5924f1c7e4aea058c9711b1901e615c8e3c804b02e403c8bfd004a27a410d80b0804b009403c8bfd23e23ff40588be0804b165c03c8025220e1494056802d02862d2405c8bfd0632064c034822505860a2c5f080131ffa43bc7038629106d064e5a48079015a0c0c0378295032606c458781eda4c607e20d8cdf717f9064e5fe80d51015050e05c807917fa165c69289e881732ff45968ca117d502b62f188ce8137075436f92e1242d025e1cb81c6810314b418183b5114d00965fe859700f227a42f188051bca00948c685250852483a03ccbfd00c627a203bc60719b1009e037912b19ad009684e80ac800701dc5fe800319ba0f44191868f068a00945968f7d08ee009c0c98097195e21144e28a9510a9000e03b8bfd065e092403c80030102482c166400380f2092403b8025004e025c49d8caf108a0f44191839f17aa2a144e288550562151c44c889f11d6269404d8003000a07b48fb4081832601dc5fc831900f22ff4012809712762114191887f01020dbc1bd8b0f199610ac20982d71372465c10b81ed054a2f1c09f80b88103064c03b8bf917fa00941018cdd195e273442283d106460d14102814317c20d8c0c9807717f2050c5f0876907a221144e68caf004a080c5fe8cdd06460d141028b91018621fc18c80790492009c04b893b191a07741cd8ccb05ae09d42098081137206c40f682a5025a085430488ff174a073c24c88b6828701dc1e88845004a064c5fc8cdd06460d140f780ab10fe0c6403c80970422082405c8143161e0e6c66582d70855050e1918845012e009403b819317f201e41048cdd07a20d140f780ab042202e44e68caf04062ff410283190206050a102c0c306323a543b687870d96215c587863b019a2e942a1860717c217d4245914117d507be66e83d106460d140618079032601dc5fc8bfd004a025c49d8caf139a21141d5919b082607b41528ccb161e097c0668ba5017207bc74a85430c0e1e1c5f0885717d618ec8a8914083df104c66583190406050e0248a28817309245558027139a1cec10b87690eda2f1c5f08b9117d622247b78d91185d02d6303907480f3064c03b8bf917fa24ec66e8caf108a0f44191832f10aa29ac0b38e8f17aa0eac1bd920b0826332c5874077995e211403b82490286385c05c407780f232bc42283d100ee215466e832f1df602d413084ee828701e4657884507a201dc42a89c50f0e009449d8cdd06460e7c12480b90cae059c747864d0756466c1bd837516d607b457b8b6714fe2db43048b690416087c8c740b9995e01dc4e2884507a221542a380250562) (ReplayFast.packedGroup 6 0x2b9c193814094d329a43c04a95944234b486e49438d421bc46338d2912aa20b48dc8fdb21ae187c268894289cb0bfc2724a93830a1bba548c77f1fea2082547c1d301fa04c2546c6a1190e25546688a6f0c42239c0a04a5b8ca2288450f8a25132a270c6598a5a951316f45098a0d142e26544aa89c30bb618846db907301560342543c691190e255443990a11bea18840cb88c4950704d48c84a7f944a270c6e68b7f006a2cca53bc0ab02c60502539c0cd000d296e36281c5000d16d61ea880a8aa3296c2a885b4917b267c6968c8d144236ac2ed849711791e5e5108797144929c60a883bc8c93287c4c78a21132a19242ed81630c4129be66790a10db123d647a81c894d314ac0094a6399be1a3c95a48f58c5223d2522ce13048f1674030898c83f707ec12347b18f62447251ac37d039128a6808878093f30a4453349e393c632c468491f113c627e451a8a29196230345d98bdd01420adc10b8bc2946b2f9c6e78b8693f3278c8f389e313f228a641a8b8c93f3135c7ae8d33106a2eca4f1ccb10e760adc3ab411b81c6046a15bc4d70f4a461c38f84b7095e3274651906720720adc71f439d905e0c94193871100160e7208dc39b023527560ba81f88f77012c1cc900f0f7509ee0258393057a004c121827b00de12c428785530bd5168e07e8244857b012c1c985a300de15e4253827b0482498c757427b84f20af413d45a38962168c28749b99de239b435c81a9026126de3b68f02935f485c2d485af2106004a3cbc9951a5a1e5a0facdc91a5a07d24d3c185080a0d52481c693120608ea2bac5750a6a0aa24b8cc9d25ed259e34586351de90a1e0da828692bf440c3c249439286145a4abcd5d086525263e38dae90b7021c2f7483f90b620fc61349478cfe1ed425892bc834f336c4348e3f062e069a4a1c9790db1104625b8410928315a42b084f2927b1da449ac38b0e45129625292029267039c7c3806e923f162c39249158ece3f7a488c9571691243630585f48c57156438e92028a6302441c7842b1a3910463d8872682b342641dc41578822055c0ac852d01f244fc14883b5058e36c2208c157003a05540468431111d0d3e0aa808d11c60ef444790bb0821055e0aa81571d6e10c447141ff97c238e45f5415782ae06d40d9862b11fe03e20abc08f1a5606d431580f90a6201ac0aa83c302ae07fc7538155236a17cc0d981b5121a0d3c1b6490d82aa46d42f585f3036606d4074812706d923fe0aa83bd11c6149414990bb00dd23f607686368fcf0b0c10e838d054d1e5e4e1895e8afb15f43cb449d8ea623aa158c49d18c61c3415887e691d31a3c2dc4599a2b6119a000c001180114560008514806b00d42cc4007806a000400348db800200d453848cf806a000481b46ad806a000435648c7806a000469e4495800200d424a4573800200d42b948c5806a00044a348bf800200d460c47ef806a00043f7416d800200d40b6424b8002092a27dc00109f522f601a80011229048e01a8001024522ee01a800119350c3601a8001061922de01a80011a7d1f9e00087e68997000401a84ca916b00d455042ad80020ab2459c00124dd22c601a8d8e86e300d400083708473000411c48ad806a2aea44fc0011161226e00091a2879300d400083c88adf00d4000856e913300d400089d4912f00d400090e2897b000401a84bc8cbf000432f4893800200d44fc43e580020f92448c035000222f217bc03500020bda446c001006a4a7a2f0c001006a1782445c03500023ca209bc001006a04da17ec00105f922260009142909700d40008d68908b00d40008f088b9700d42e5482d800200d464f458f806a163a411c0011521203601a80012045202e00080351e791ff60008f488f3300d455e4479806a000423c475d806a26da3adc035112d002e01a800a8ea700d44494733806a2232381c03511211b7e01a888a8db300d40008c1e8d2700d400088be8d1f000401a88ba8cbb00d4000889a8c5300d400088b480ff00d4000807e8c37000444c4061800201822e9c001116517360008c388b7300046be4567806a31b22a1c035111114fe9708edc8a0b2db47fb8b6889eb372c26d44ef9b0a37c44a144cd800200d44208f770d42191c83888732142333c44d897f099a286c44a8aef133e125c48a44cd800200d437886a10c8e210439684d12036145c776861f0f2a261450b82f68933133c50d44778e9e348a227c3e723a50cb601a832c884742cc7b88b20875f44ac886912c86c71db428242f98d262f8216bc39519090b366fc806e854f035c1aa42a585c24442145c1dd1b0d00d601a8a96814b1f547774035806a2a2201cc22714621da411383fb18bd00de6228299189500d601a8aaa801b089c0068726806b029401b8a8d0b860a2c01a80390d4218144cf8c8d195e2a6c55187450e961d3439f8a9f150629cc549879d0d7e37fc53b8a87054a2a9c88d887b10720dd453f42a5908e191c41c8fb1067e2152052c8351545020e58d92d6806f2a8c41a8aa301062a3c5558039006a1a5c3018d971526268c4ed8a9b00c634b45108037153e2014145874b0e9a2a0c53986bf14ee20e46fb8d4106de29bc53f804b063210ac534923b0026074407e8e071cf2063c858408395460a2c0528a9f1c8e2a0c41a88390e9a1cfc5398a931536020c74a86bf14fe)))) (q (q (ReplayFast.packedGroup 6 0x23fc85d8bb501f23a8c03785570aa6085c41c889506de268c1b689db04661df43e28738842f085c26187fb145a0d8c28481f9024a18424e3c297085e271a5ddc8470c4d10ce5bb873b0e9a2c541c9804b013e2ee4120821b04f1027e39d8b770e9a2c5491d804b08261834305809f08662d2c5bd85a70a0a2da45b3873b177a130c396850910ea122c510899525461ebc5dd4bbd96f602240f0880516e52eee39d84c30e5a142443a848b096628848ab899510ce18ec6d544338e7648ec1cf843297732ddc39d8b710e8a2dd424184a9096649d406a8144890719845b94365809648ec1b28bb90482120c6498131011e073449585ad24e9120e07e84829773012c13c836d2332086c241c09f1cb6498a1b2d23b009630fc04f8c930b4e15e41b2850d090609e410d9262974f182c88c4b9f90722e565ca8e4116612e561ba8df715ed1546441855094831d0452041f58f8e07d25c2c4cf0b86264a554c84908323d3a23dc00308f51a6e34d8e0e8b1f2aa42c74b83899e02220fec1fd20a12e062ad8fec96ff170c82285fe96db19ac89f915b0b812dae4b988b696a73a740374b399796497c5cd4a6f929629ba54bc84307b635bc6f18ddd141a1f3c0e18c87152e10fc4394b1d837e10742234b1b81a60d2257fce3f02852b8e3c1877f0b06413238ec3c522ae113429981c30b7101d62f98075096e1c7495d41479dde393c3ce8ae3028d2b862e690b895971e743bf8dff0efa40448d74ab790460c9c57041e1978607845b58ab7167240341bf8381163a2bfc5e188350e76467456544ff948e4bbc27f4ac5871a291c97792e48aab48b4250441590ce0eec1488e3e84170c9c38141e1977a082c5e281e1082a0fb46a38bbe882b10545e141e183c22eec5628bc283c3082c5e281e116a6155479d8b1b17021dac8368bbe9637391c5e14aed8efa404440f4ae98c16050a0f0cf53177a2f0c0f08745178107865e18bbd0e7e1d340f08bba95cb0a4471e419f8336067c7cb4ae3a13212dc39283510be52a8e39b86f9120527b6304838d2109050e0a18aa290b7050c42d455584161552357c65d13d915562aa8b6b17861abc5e2900d06ea2b8a357c6af17852b8e6af8b3895972b2c5e14ae18b8e269256fc06d00d618248c14adb85e206d42c4801284bf0c6412f4147828e1df256bc5b10ece206a038c0710ef915565df820b04b62f120a3c3bd00e30a5c14881470026147c86780708a9315542a4420b84164032569c4271a5d28ce0018a32959f0c641ca846691af1e4c2e641fb817a46420f0c039163906961c4842b08ca07840d2808d03f60db2228c08b0cea09c455f887f11ae1b940ea8acf08a22b44120810106d92b4665b885a959f022c18c846708563fb46414abf83ba182404e907723f10ab67c9868f0559082e55f8acf17022f0c1058dcf1781082e1058bc3159e2e0449e90c917752b3e1058bc300a62b2e5dd8bbd158b1cfc7a947bb9cd243322d1c03f04f7182c3dd881684172f0c59c837506f20dec58e8aff04162dac5e18ac51bde046e305811b04f607442d14ac5977a2f0c7238b80882b30345e0433d8e1e0cf4429420b841610545de420b86de2f0c1ba8b6b06f22c741bd8aff04161abe5e08c0d1779082e1058bc2882b1abc5ca884d082a2efc426912517722f0c5d38ac5132a1adc6cb8835181a122c5dd873b0cc22f02562cbc31426288442a833f0662369c4c8895b106a1ca470e8bc6958726544ae83351b4d2afe5e18b1d106a1d345de4abd937634d20b7c16f07c9227e3f88f95113d2aee3b59118956f35045e14ab592320c12231c45d08c60d6a559c6f90e052abe1cd80d502512aae3c1877f1aba160c56f4aa7836647ea551c5eb0bde12c4969806e921301d42f387248eab1bc467a8ed31205098e19380f1018a33aa021c6f10f8e1d545108a23139e24246e489f50e22098c50287f50916010c6f34aa18bde17ac07184b723851d7642089c11426288470886c310a221543ae85411111283e25b8a0e8e470dbc391824d849a4ada159c85110aa436415985450a292a7e0ee838d07ce1094234887f056925c62cd8cd2923b1d9c25a86070b621ed42878225009921a631d90f68be332d407185f08f6b181c8958fd88db7455c81c8c3b230d0afe1cd8ec084e30e242d785a908563582102d253040a09c454f8f1e84e32a7c92987c507fa32741f68b410aa619ec5ad9231179a0c648d94205a4a621ec3e282bf10d232741388319104216bc10242bfa4a62fbc43d8cdb0802081453a92ff164a2d041bc897084e3494c43d87b510d20ff41f68b4116b646cc5e681dd0db6235a102d25317de21ec3e28271164a0c641cd891d193a1ed474282050ed239fa138d25317de21ec12482710f6a21a41fe83ed057d09c6138887b193a01bc43487af17b23e148998b4092e3494c5f787c503ba1b6c4b88db5171125c62d89075236238f236dd2530f8a25c471e86db236125c69298bef0f8a25c43da85af20ae4be4918873b16820c6455049718c1a2e249298bef10f632744b887af170a4bfc5a08a7515433d0c5924a75863229d2409c465102611a254fd25317de1ebc7614a9b8386377254bc84114de23246d08a171386284c49383db152e001419283451b6e034a54bcda1141a25544208873083a42841ed8a6f0d26239c2e5862114ee) (q (ReplayFast.packedGroup 6 0x1db491d804b18260dbc01781df045e2a3c2d88eb910f22ae41b5c5870b0a206c7b2919f0dca1e7c3e0422f96620dbc77d802f1826077c905836b02ae08bc5a0436b966e2cec7d58b3100961db45978911109210645108a251a5a270c6cb8b3d069e2cd44d68f97098603bc28682450b1a399a0efcb4116623bec1b781df02ae08be3cf804b0eda461c330818f043612a48ab927524c6219c06a81810251077e3cf8b370c162cd4598860d1f661db44888a211a5a3e5c0ab80ef230e063c836821b186649d406a822e805f2cc4190920b005e18343058b3b07662cda017c02f24162cc40ef8b2f06d610640f08a55166d00be5a0920b16620c8477d876d2476304c0178b3b02ae2cdc3ce8dff0767110c59a41df9682482c5988321002e3bec025876d06de0ecc59d8b3713723eac2218e1d19e22cd43e28437087e37740ef920d03c10ece5a0920b1df61db491d804b06de2a3c2d88eb907662cdc55c919f09b216141df841314aa49cc0f0436b96823bec3b6923b00960dbc1b589110d163ecc54785b11d722ae428784d90afe3f5c40291bd097d0dae19080171662304c50f802f195e2cec7a586510c76055c7ec8b34805f0ecc77d8b3107022bcc609836f1442287c5138995195e22947238b33009618345478ab90b4a2cc41c08af30c1a3bec0258b41166e0c841b7920b06d63bc495f850d091613642bf802f18ba498c09780c301b232f459a43bf86de3bbc931812f01b24a32017cb31165e380c8238419005e18ec3c386e50dce220c0dc881f05ea11221d9cefb16620e045798c1306de391c599804b0c1a0dac547857d15710dae3b6876b1b7d0d3e6ff84b50c162a2c6874321968e2fec1ba8b7885672124439421780de4bac9248c15045907fe5e88bfb174219445fe8a5d002e1f845d982830b7603e474c8b5f03fe078418183dd042e14cc2dc8be71eee0c745108a1f05fa265465782b30d6d0c7674990a10d1d0c0e2dd865110aa37745098a0d038a06fc4ca8d2d190e33442ed85ff1fd20b1e85088b2842f194452e843502560f74956841310e626b45108a25132a270c35b922d0d86138c2b18ae083ff16ec3288bfd0fc2296c749887303fe212c50689bd087621520ffc65117fa3a645af87e114b621cc20990710f8a0a8c85085bb14ba3ddc53784cd11ba23245ee8a890f3a21540128fac83db293c6cb8a528333187c31281991ee5077e5a386411675055e41c8d9706ea2cf207cc3df153502b63c99181246626fc80240819dfe170c0598fd11302261431040718be6205c25d406381ee13443a988d8806f1db491b402d8eda012c306892a80570e4c3b6804b1371005e8ed801722490096038877e803708cc56c401783be005c00d80ed053200943c287f91c9d00960ef801702aa4b8401288410b2d009600b81df003603b40aa814f00c6009418e802a804b005c0ef815525c20204012402b91da00b4037801318563b82012cbfd10822fea00dc1df002e085c00d88c31082077c00b821717f6053c03183031d46020200dcbdf10822f8200bc017005621045fe852d004a18da00bc1df01f2006c62d801703be006c62d8841015900962f189e8803703e40ef801b1082009401b81df01f207b40ef801b108200940ab8c5914ae3e3c00981b503660d3a0abc01b1082055c00d884117fa07fc012920a83ff03e40ef83e7006f42641f88525006e2b5447e401b803603e40ef81ff21320fc42928037002e23f200dc0f903be456c2928c5d003507fe07c81df1f1e07b40ff81f9030616dc62083b3086229a20ffc1df01f207b47c7803d0026005c52b41ed98ba1fe414940f983be03e4295877b0eee0f0c90d909282af2ff42f181fe81f318e40ef80f90f8a1a2c2c48f0b11fa18ec453913f15b60ef41e2903b1cda07e449f8841004a3b345bd883901ae0e0458740f985220f041638782805714b4015863680c7077c0a7862d00c603e407640638c5a077c0aa8bfb053231743c192e100c6020200bc02b03be005c076862d18b9005e0ef802b17f6055c0c381850cde49a4117801716f2498c6e08b0c82af077c0ab829920f9055e0158bfb00362de46e08b0d127e07b2015c1df0a5a00ac0a780f982aa14fc0ef802b042e2fec040d0df106900ae5da852d003a18ec0ef882717f6006c6528b790d1600ac0ab81b5035206cc5d18dc1077a0d3c586836b0912130c50d883901860dbc1bf8129165603e47bd804b0ea100ae65281df0102287452588a700561ae2040c453114e48e40408291058e0bc41df421782aa053c296831d1ba63f8c0378ac10025006e0ef801b042e2db400b421794ae18dc56990fe802f077c00b842503be2fec6128b471bee498c586401783be14b4652802b03662b4c19080168037077c5de8b6d0036085a190c2971fc6156c92c4217977a077c5fd81f900562b4c6128839042e20d2015cca5145a1ac401580630641006e0ef8185127e329400d8c2515a62b6c358929a927f2fec0ef8839106a085c06b8b0d070224fc5bc421797f62d1c71780fb042e2fa43a28bf6977b077c5fd86370a4a316c8ad909923dd28b68928bff23fa2fec4028a2d228a20d2516cbff23fa085e41381df224a03e497089c700262fa4402821717bd23fe751881a842f365c5fd40f997d22fec218815702aa30d45d183bd0526238c34586b30366) (ReplayFast.packedGroup 6 0x2f06292806e977f21bc8e286c2857f0c6466d887b057d2ef6025876d21c20b1413e4bb98de21f1c79b433d939a32bc19e4813829e49a40c480d50a5a07820ebcd0f03ae0fac4094149829218ca5c9c04b0ed616943068eb51de23a22041c6a10b86133c04142bf88020afa5c5ca1b170b14ac5b6c6b103952da61f483eb23052d9e29281ca969710040204b31829e078208ec04b0952245408e4af78e921d145944af38cc643da56dcab91ebd2b5641c8ac1865e0de404f4ab995722a6c5f78abd90722abe41a80fb0a7f2abc29f4ab98ed6302a557c37b181a2c2254dc76b174d2a5656983bc9517134436f4a898e06262a537c667039524464888d6c94d311dc5c64a5b971a2ecc52b8a9520e1295e0768632949734942d88767157928ce0b8865e945b1a8473b49a1871a268250ec06d00d21a1a50dc6650cd201ba502c50d0b0e24aa4ffce9500920c3c6fe49d590fe16a42c1834d053d097e43f825e85d70c441758820937305543598632936f16a435886ea92ef199c68949658b6225da4abc76910fe0c640ea8cff2359121e2098cca82c3121c0b042ef8d1618ca13bc87f14ea1da418c8ac7009237f4177827692932f446db8b76928b063c4dd91aa927f0a0c5c68b85176514d630f85350d8924762548041122b075c55742f18ed237f440e82f105d60eea488c3c5078e447c5a24863a2a6218c338915691fb12bc38f43db878a0f6c4338bfa917b19cc45e48ed941e2b12474cc8719a20c72163c83110562ecc14182c70bfd2376348875c91b316b484a48cfa07e413a464cf9f01d9230e418882b0d224bcc43748bd8ce201ba0fec3c1077207f2046c08d03fa085245dc3f3213e331c05e835506b20e2c88148ad90c621843388c9c914f0ddc58546538ca6259242ac1cb24aa0782421cf8b1c52493431948418c16335a413c3f3186d070e0e181bf11d104e609c88e88f67134424b8aee8ec31d8459387631715094e3d982530f6b343c6ff47b3923a1ed43d98914900b1c7c392876b14151fe62de8c7f1f75190e3f885410fe9077e5b4802f1df62dc4598837b15ee30443fc836f100a2d943b6804b154a18342d8850f1256161c26c8e7b03be467c2458b7b1082209c32182bd225633a2321cb670c862bba413c60d0096209c287484195ee16c4306804b0eda143c3508827904e01bc41a84b30e7e2dba413c1d90cd21b9a402ce4716e10b9e30482e6800b1cd47698903000a22ca3fcc4c3154a3f045b447c1940a372c96b47b196de1e166cb8b708a0f086c56e41158c1a012c28381150b561694049915720990f2614b904c84971a5c1e4405b8d42092a02cc05b00b11a8e34686a2833320c40cc40f98cae03e235dc74912910ad621282b4834306ec0d04025a1fa009235ac0691ba5185e30b86ba8d0f185c34346838c2e1a0a00cc6170031056e30b815a8a5f185c297415d8c2e057231bc6170d69078631b81e08c6718cc0f0477b93fe0782076c0ed03c10a5614a81e08a4f149c0f0466b8cd60782337c66f03c119ce33981e08c5b18b40f04149829207820a7c14f03c105560aa81e08cdb19b40f045218a420782338c67103c11ace35981e08d631ac40f046698cd20782333c66703c1199633281e08cc7198c0f0452b8a56078228ec51d03c114b629681e08a4b14940f04777909a005c74b4753909a005c42a4715909a005c6b743c98f8e0f22056c6550159092e2e188bc80b3016412546a39086395a0ccc82b0331125638a8494856b0e4415a464990863bb225ec3b1097918e63208b928c6b211c53745b58b7a19221e9c3d30b6911461ca8450857b182c15e41a18d460682318c2f112ad18961b9901c85cf21e417341ed83da2972013c607004d178e3b4927480eb1a0403a45918a7a1642130c54504c1008601088ce8afb211c6674563871a26da29fcefd17cd141643e8944823b1dac08e4029805222ea27fc60d257d138e9368b5e897700a44564483871a13fa230c38b08c110de8438d4c84a7182c129401f90fa007a20bc76b082d00ee303803a88671db491d43c38f524b021b2cc1317cd0c866c18b5e845f45c45f741cd980a2e8207dcc071689027e07d8b28805f00bc1ba8b71005e0dd404f8e4716c906460c888c4839718c40f040bb8c6a078204fcdef1df600bc1ba837b15ee027c1218241017603f40e5926309b2012c60785a70a1212a411740bb805e0dd4607802f1df6027c120837506f62bdc1b78d9716de120c25484b324ea0d9406a89d4813f00bc1ba8efb06f62bdc2828b6906de303c91d80bb06da104c04f8013241607342188017064228cc5a5409f86de3bec017837506f62bdc05d836d181e012c0478c930786027c41a43c3805e0dd411740bb981e48ec025827901fa072c2d3822f0096086c93184d9017500be609802f077f391c599402f98262cc41c08af3005e30345a143b38c7207820e6c37516e20dd41bd8af71df60dbc9058e4716ca077c3058b67045e03f428285cf0b7607345108d2d1aea20d45b281df177210cc1b5c24106d907363b48b73230e198410d81cd0f623aa425684b30a961f1489e88fd20e207820e6c769230e086c33087af01fa49d40e68365227a183c8c99157030a219a1b2c4a901aa39e20efc76d03be0d94117cd9716dd077e3b6923b00962a3c2d88eb910f20dac009402f9df6))) (q (q (ReplayFast.packedGroup 6 0x7d45f341e397ea40ac6e340e997662fd45fe8b8d0cee03a45f385710142152a074cbb317ea2ff45c6867717ba03a430490af0bd6038c24581e317ce1f1c71384cf0f0e2fbc3e0886720aa1eac8ab40e997662fd45fe8b8d01d208be0508be681d319dc293822f10ce3934074435d8ea219dc30c860913ca42bc55085eb01b2038c38b871b22c6460c1ae82008c3301d45cf45718c121dba2a5c5710cee149c81c88670a96160e0a78cb480af219c02b904c8ab3060c0bc85f31f7a0782176c86707ee455c81f85e70c323e3c654851f00260aee21881b6845f27dc33b85270b06322a10ac37503bd03a610a806d0ab217cc81f80e905d9085603782bb0782413410a903f225a056c117482793ee210441f91588fbf3ef43c147ab8a4a30ac84e80d88edf17ac55084b70e2e4562367d1570f7a24944334681a07e1a040c183f501d22bfa340cc8b24d201a457f467fa5ba14ba2c1cb31029e3ef436786328a9718cc14686ce8a4f19dc8ab8c2f188626747da81e0884707840d78405a5c21df207bc0f70bdd100e838886f0d222ea21acc73f17c10a360f08f8b0c650066146905d042a006213ccd6719b6219a137c26b0d8503de42a88430bd501d603a80f7107109ae3468691176d08be2938b6c845b32ac52a8ba880eb03dc5bb8bef04de01d41e283f3148e217c117885d045a291c137885f047e2c2c5d983f316be101420183c517fa09ac0138bd084d710644248f4d19e108fe0728278845b09bc5fe822d00ca2ecc5fa8b8d17ce02842928855185508b65af8bfd083221245e88bb319e2289c4528ed7161630b407285f31f7a441a03acbef045a01d433b860723aa322a03acc3716162ddc5e881c517de09bc52e8bfd110e1e7c03a886717ba18ec3368e3f108e1a447e58b2917ce1bc43a18bb30b86409c36289c1137a34b4643894301023cfc02e8a8c845b2fbc5bb80f7047e09ac33b8867191640e43d687ab01ce0d641aa838b045a0074896426b910e09ba11fcb8d186e2c2c032879f17a22ff443381c50c7619b471f88470d223f2c3628b29138226f402288e1190e046479f887301862d7c209826a845f291c1f987b9096e068e48f85f282bb2b4403740758f5e1a0495d807510ce01ac03683511dc903de1b780f702ba0934117823f0346014c270806b03ce0cbc2e7824d0492108c1c087b088472c0c6cb90fa834719fc024861509822b445c084b70482086423082730ede20648b7415d847e19fc117806b06de30b40728827186e108c10c85f30a9612ac93181f9034604a4133836d24fa4b6c0ae86b90395108e11f867f01ca09e407b8a0f084620d21c2cb7b06fe2cb213cc4b1121908be85b838507e619dc11f82790b1617cc2a58559220e08ba13cc23f00d601b41b780f7049a009c1c28d5f04f21ee4484918284f301243b787df04f2090c83543858cee08fc0358c37191608ba11fc0f706de291c61b835506a6039c0378223049903de5bb886506de08fc0778583185a209c61b82c316be291c71f8bb301ee43a41b68413221221045f38bfd11aa2f445c688490b8634c207bc58301ca30dc61682c31c7e1014523882702062ddc432823f01de0cbc124881704320e142f9892f0956234c05381f901ee062c0ae88d48b072ddc1b78b0b06fa2ca47958583148e01bc07383548b070dbc5bb8b0b06fa2ca47958e3f0b060d5462083f311da2d7a2c1c06b0b062ddc585837d16523cac71f8c348b070fcc5af89470b0612c4476494780d6309c5f747df80921dbc13e458387e62d7c2c583c500d60dbc5bb8b0b06fa2ca4432823f1e5638fc0868bfd11da212420c8bb3004e2f441418cf1144a289c4e188a50d9211242c682f50aba2184443876d04ea207c12182410b06021c29187de91db2ddc5fe841917662ff45c68b7710ca2f9c5c188d490cb23b4585837d16523dec113911f01ce3b8c523423f96ee30ec4328b2906fa2c2c61680e5186e182c1618a471c7e08fa432cc3b16ee0dbc7958e3f17fa31045d980e7004e01bc61c8865110e251c2928bee90cb219462183f310a931061aa85f30962291a61dcc3b176530fe290808698772ff45bb836f11aa30e6856841308322d7c1f983bd06aa0d4c0bb8d65186b322c5f748d596ee0dbc33688d501ce0394585837d165230d461c885517de322c2928a469873039c33683f3207a25dc4328c1900de153c25586cf039530d6072866d0c2a13047de885503c240f47f08d1291ab19b41b783550bde17cc5238fbd0ab207840e58861035e1b4c229877d17dd02760ee860901391f6e21281dd0c5e182446a809d062e1f6c8d04c33851636f43174c2f985640fc0f086330a961b3a615c5ef0be61b4c2a581ca8f7b1ef40378e3f0bde060c43343a790620e9c3104c21805e20e260fc52b03952a4e0378a6d06aa184c5494c1d8cca286c83b83170f46026c237427584e609d43b68048983345a40434c15a20e21541ad4c138a4a1e0a607c0251849302e0a78c071dbe03b2603c52d0ef930163ca82110e1d30061d88c1d1b2118b696e83b585220ed4569862d24b10c4e2958ad285930c4c1f48291059129f60ee8bf715a630041f48a7c9803077450d8bf90a4a456c409806e97f33f8c00986b303952fde29586b517152f6e8ad8a70978f1ddc32b8dda978b1a2c0e54bc197821df25e1c77d2122) (ReplayFast.packedGroup 6 0x27346468cdd01be3cbc1fa82fb048e27cc6e487c30afe127c3c5870c8aff197c6278238848f190c12343f58db21a3c2e684fb093e339a160c6f1206a41c42dd87cd16ba1a3c34981f313ae27c43e1812512b626444918f2f07b507ce36c89790d261bc42dd89cd050a269455b8125092e400447740b38ae2005494c8ba1176616ec5ee8bf514ba0e7c7ac832f05820fd442386a1144234b46e48c0317ce33cc3e18bb903e60cb40598f248a73208c36c80b712f214e22b8d29920591566292855c8a9707cc11d43f58582211c43884131d3e38f41fa45278fea190c522447d842a20e2160c3f30cce25dc64587ad029e0b041dc8ea70d62004a21cc3251205105641c8bee85cf10e47ea4299930e0b9a0d1c01503460a645bb8bfd082a11f45d9450d87e6344c5728ae288fb2fd45f387c7171a1d1c3d28ba10b760284267820103ea06ac89e8b5f078a11f462987750832371c35582491c86288450f8dc912764bec39b83a905aa240a20ac29917ba00545d090f30eae2fd45fe8b8d16ee068c5d985bb082a104c20c8b5f1d3e38f41fa8b4517ce1f1c37884db216a275c43584cb939a32344d2856b18c5105600a829917422e345d985bb17ba43cc5fa8bfd14ba1af44268be70f8e32fc26d8e8713ae1e343c58c8d1b5628cc2ee429985322d946e78b7487ef053c03743f587e622ec9778c8a87b713ec45a43cf8d66004a1bacc27188e0ef409a814b230a189a14cc29903461d443d28dcf106a20e439d876106ea1afc599435d9bde1c7a177c2950c65091e12387f4835721240d542e789f60b9a176c5bd0c890b9e2ce88990fed0b166138bc08583199c53785250a5a455c0378a57029e49a214cc1a3002a0a643a88def22790ae611387748533068c41c837f07020dd45938b0916860fcc241867b186108be14c8a7084031e945fb866703ea2fe4292915683eb199c43341a381d22fba08fd0d7161503a692d883480eb160c4bb40578afe02ea00ac057002a01d408f87a514f637fc443407581d22ff400a8bd100ea2d145bb8057023e1e9453d888703ea2d7c19183c7109210640d18f3f143e24ec1d4827f0f061dfc96e880111fa1c7c25b852e834701d40748b7703ea005402b811f14f6221c3d2866d20722f9c71d81a3095e2ff45af841910922d141e387a5171a2f445d984cf155233c43e58b0b143e03bc49d8f3b248e1da42f181351c62038c0fc41f5802a03a45e88bfd023e07d4348884700ae29ec4438be70f4a2e3403a8bb3099e405c0448d2d08262884201822f05460802147c4b50c1617c2122c203230d082e09a82ee84031f141fa915707ee3b94754876913f50496192820a81ef0c8c2e5888b12260f3c2e9405780ae01d4863405780ea03a45a28b7704022d7c1e3841910920c8c00a8bd117ba015c1418bb31e7609547a78a1f161624ec9238135024a182c33680f703c218cc29586b91cda06a4122428d826a0a4a100c0750402431a117c87308261052100c01501d22f445ee8075168a2ddc52e805717660a0c08f89f703ea221c42386370b861e7c1178a21143e289c696848d131e22945f386f104f208041ed8b0b1e223b3c746841b156d09e64fb863b1c7e217c3108291026a0f02117c01513ee221c3cf81f5108e01d443982a30826105474f915707ee217c5748aff096216b40f382ed0be5080630588410bde455c071827883eb19b44fb88870f3e219c0b09156824f3ef442a405780ea431c02b81f500ea03a45bb8b4517662f745af8323083204966b18f1680af047c33681f500ae005403a86cd0f3e219c2ac84071c5a0ae416187df0be617ac30a8125024e3114400827d1e7630845af41f580ea07d408f90c71c7e19b400a884701d22e345d98bd10b863a7c5f384131a6107d602b801500ea047c3cf8867078a455c0b08c2116ee2e345fe8b4517662f745e88283108e170c0fa80c30be6122c5f390171a621bc47bb8a41127e267c20e841b03e6240c19d912683eb2ecc2e18847002a0a0c5e88075168a2e345bb8be7202e34c43788f77148224fc4cf841d083607cc4818cdd1ec636ea0f1c5230ef9058629281e10243302c0aa92e0823f2fbc074c075002a3082032c14f051a17cc2f580e30c29015e00a80750b2e0194074863b1842015a074c0650eae0054443859700ea03a44b588610f0e309c0af8559030605e42f98fbd12ce308452e8b77171a2fd45d98b5f17a2106412a859b0112288c5128cd313ea270c31f84ca81d301d482c4065802a221c03a89f718422fba02bcb77171a2fd45af8bd1050625c200ac01505ce0054032861917dd00661018e54802b19dc074860700ea398c00a85eb094e006402b8b5f24962ddc5fe8b4517660c8c42483c70832047c07180d900960e4c0138241012641ba08fcb4501862c2c81f8373068a248c6438a5505de21ca02bc07501d2006433b86070bd6129c00a8e6300ae038c06c8027023e322c613828f0b162aac100411f81d2398c03a8b411806366441b405780ea491200cc6770c0e17ac25384b1002a398c8ab886703c6209c07180d90d9e1ef402b8019058a0b042d286b103961b9c0b08121023e1434885877083c717ac2588681207e1b3a074c07506ba2ff45bb867701d22ecc5fa8b8d045e2d7c20c8b45078e21245d98bf5171a078c5108a1f1276491c09a86330d16)) (q (ReplayFast.packedGroup 6 0x2fd400c8bd116ee297405488870b2e2ecc14185bb0e7a370c06a84d109a62d1468a8eb304962d7c4e7899501be3c1c2e981251772068c67c81f51446289451389f513862294049841d08360fd2049cbf517ba00545d08a5d16ee092c6e48cf3046634b46c980ef168a34cc5c6873d03fa2c2c0df836f1ec60db459492d5009614ac60f80930ce64a720dfc24b1a5a364c2dd89951e0e273c06f8dc90de208040df869901ea112c3f688928403226411c844b0fea1b0462741fd9f8e15ba0fad03522ba0fd20f9c00d17ea40ac2cb41a3908e21240d18b5e83bf0b0c6ac41ab8f4a1dfc3be8a0b249e40c20d1ce61058a19cc27c41839986292206ad07f0ce619c45238ea0815300345f7408d8dfa454c7a8863b006a2d12006cc1100324a64046883524b61d143af883916460034017408d80322f9441a8839030647cc017800d164d01e65e78c0d179501d68a988630ce632d200cc015003201d45bb8bfd1742068c03c8bdd011a357c5a28b5f064610640d58be70de21e7c43c8bb30b2a16ec5108da91362267c59480d50151068e03a8bee831b273464689a50ad61c4a0adc73f160501d600c807502b601e63cf887900f101d603a928e83070dfc63c416997561cfc5d6415b9abe056c5b78b7103be38e20adc0191abe20e40ab8364827f14842ae407990c201e433341158d661e2206ac8470d4228b443b8b8d0f8a16c43b6881a80f3357c3cf8879210231cc43080791c76035471e407990f21b3403c867c81f7430c59e40d585864b743c184850a5d02a643c86670d990236840801880eb357c00cc01903460054054836f00ea02343d280fb16ee2ff45fa8ba116be2f9c0d584190f8e21c45108a23144e249c4fa88a5022a492c5a2876b122238c48c3871f16160894254860d0096010493180d5025d04563d2836f0162003439d8b2906fa0c0458587f5158a1634035867b0966322c81892350aba0f141a885230892498c0dc82e281f7068c00c80750152023407d87a506de00341268ac500d619ec2d584b3246a15747b4852324c60db43188500811b2fbc04680fb842a03c607d8834811b475c006c76b1ef6089c88f81831d5632d40064075815200640d180750f4a0454286809f1df63d8c5a2407597de02a400c928906de0fcc564835506a6093407081fd04420234153815b00e902a600c81a3002a20e45bb8bfd17ea2e845d985bb01522d7c20c8bef17ce1f1c6e38a21143e288c513892713ea22940788169168a0f1c191818d1c4236a47c18faf027e150a0b4c7c716be106452e86fd109a02c4029873b16520c0435d8e130c86430444d40f18f4a2d7c33381f501660f145238b4501e2492a054c01510722e845d985bb17ea2ff45bb8a5d00321bf40d184e10d7a213420a87a50402045428686a117ce2ca457b8b4501521f1c96b83010d76288450f8de9124e37244c785410f8605a42ce855f0ac21f745dd81351f1d05a64c4898b13520494558879a822b1e943b58e510db503c6710876b048902ce2d584b30ab102a63d28e610efe38f440290252071010e42386a50ad2187a00cc2f90346138435e8015003206ac94c8a5d16ee2fd45d08bdd17662d7c2dd85711b8e288450f8a231b9227d4021875916520c043fa864317ce1bc43e18fbf1fb626942ce832b1511010e5fa8dc7144627d45108dc9139e287c5ee8a5d09c209246018be70de233cc3e180591fb626946d4832906561b7c3ad88f9130e2414109823b18c20bec05440199eb2068c27086bd002a4a6452e8b7717ea2e845ee8bb30b7615c40598b4502d2288450f8a23144e273c6e489f5114a300c5f386f119ee33cc3e18fdb098608cc08a82990032211c142859501e20c9c3068733120208ec180820f008504565a28bdd16ee00541b783731ec62c2c594804b022a024c245840b0e1a1e1c3c1401994ba2ecc6e48be716ee2d143788fdb17ea33cc1198cf70986273c06f8d2d124e00545d084e10d7a0a640f9882b1e5e0fd412382f506022ca408f83930096045400c8272823f2e845d985bb023d07ce52e8dc917662f9c3788fdb05321f0c67989cf01be16ec14281f30b2a10741938733120208ec180852681e32ecc3508847144234b4493899517422c2c79285b5019a3604078902100510a6620d82fb1c261fc43c6824682d32d1400a8ba10b762f745fa8b7714ba3d640d18c0317ce1bc40b4836f06e63d8c5858b290c1a012c54782990abe1aa47ed84d325aa004c4ee8565130617f214cc1a31eb241c41b7860d00962a3c1608f631806199c27086bd002a0a644eb8cf719e6130c1198115081629bc59886b1184e499a14cd03520e2273466e829910560b9a160c66705960b048ae42e781be0dbc03f868f07ea24144c3805d07b2033c2ce83490406082411d8cf31b9227cc3fa82f5087a09cc43a824305831a2c60f801285331f340f9416997ce1bc42dd81690d52134c6e1416994ba2f9c160882b09c21af4426857f129e275c4f88cf302d2106c17d8fd31c260f5c1234169905640d483884e10d7a1a3c0b4887508263a7c14c89d3125a3cbc27d8f210fe20b9c48142998d1e261c378866709c21af406f83f500ba057c2ce8c2700de1fd42d585250aba0c04245890303d61c420b4c68f105621ac0b4829907b6017c4cb8c5707e905a67978c9102d115fe378903520e2) (ReplayFast.packedGroup 6 0x21bc5108a25132a34b44e18c0d173616f400a8bac856f010494c87a501d20a3e00584170ed6012c718871f123a12a4931421f843e2d0c1478ac105d90a3e10f929905822ae4684421f85960a3c60d821e851f4a640058def056d087e020929905f60a3c25a821f106d0bee3b0883685974a641608ab905950be61608ab924b50b2e6e78b8880830b2c58492990016010404c901f164d0b2e94c809300160bec0208099222e44141c480bd044208a416588bd03c218cc2c08e6d197210ac96442cb80160bec0209117017a280c94c9105045208841c48099012609cc42c8b2484e7002c1fe87a5207244844d3854d0d05010676482fb2532010417c817b8356002c1c7817b0ed6461c11288bd059505ee3d2800b115a01240bd9039030322f4339867118ea493c25c877d24ce35742c48fa3076505ee0058c9d07fe117c60985250f7e441c139404185f24a643d2800b01d21dac8c3871f044a12cc2548b4b008240e40bd8181140614c488386850cfd0bee94c8cc515790be606f883885db4a645f6800b107a0ada174c3b50a561ad2173c84708050b2e5a5903885831e94005904913c50a9e6068be2853338fc645428580160ff4073866d1915092e00584251471091607786d084733cd45a0421395f60dec59a41f5940640fc0058a03084a0fb47358e9f1c7e322c2f989e3094e052a0f9c5bd0c7a3c620efc66d02ad06fe60f863302aa004a0d5c157001619cc3388c2700de0a44316415780160fb44338c8b166214ac3bc8ad31471049e09385ee81bf48fc04f40d19b9e303441c8b8700aa2aba033c42500cd02c659a85bb166d02ae12d800a815316f475240938016281c94c4063940e002a02fcc8d011a313c24e40199ede2acc4d240158c7a164c2ec868d202637b423981a30945003673b84730975002e00a8019001a037c005806301622ddc5e88ba10c7a2ff4423869100be2f7405488470d223cfc0498b5e815316f43cf8a21143e26544c785d90c3e122c288871f0ed231f2049c79f10de21cc3e28413012602a202fc5bd17fa211c5a28bd114ba1f84068805f16be3cfc1918a1f1ac6269202fc63d108e1a441cf805f143e28940df80aa80bf0e7c31e85bd108e1a442be90a110e602ac4a789bf09261b14361831d0882298c02f82ed13223c6421f871c8157323462780aa81a318f42de88470d2231544c88997191a321c62b89bf0afa428424986c51ed6212c0e186f10e82084463140b180c6055a055cc8d0b7a176424b8285093a0232054c0250a15024e0c78ea90ed206aa031c0df01523804005801500c62e842de8bfd108e00645e8863d0d222ddc006809316be02c479f8aad143e144487c40a980c62f74005801500c62e842de8bfd108e00645e8863d0d222ddc197809316be3cfc6698a21143e28942da8995131e270c2ed85d91e0e1bec30f8949092e02ac2b0851701a223444bf4093801600540318ba10b7a00645e8863d17fa1a441f98f19132226f42ed894901864bb4585406381be00340318839070a34844f44063801a037c3cf8063106a20e439d878516de02c438f87231a26155c4d0406390720dfc00580df001a1f8400c801500c6024c58f8d210425024e2de88470d2218f405484191e7e334c41a8093143e14f4274898f0c3e11d42b085171852167a054c63d0d2216f442380a91442287c5128995131e270c0d185db0bb2187c37d82e90d8611d44be8a76815318f434885bd108e15f465590a110de02a421f86af0ada14d2031cb191a420da2005c0df001a006400a800b03ea018c0f98f3b03be2d7a0f9c1f50f3e1da4718913d230e1c7c0c79107044a12a42f1852b0ce60a5443381f3216207f60a286b883bf005400680df001607d4031815780323082031c79f1c0202c43b38aad0a4a493c95d8e4903bd002e06f800d002a055c5bb8bfd17422f740fa8b5f109210640058b450646018c5f382b30de23822031c15700320a0a005c157001a037c0fa8b5f17ba2ff45bb87e1003200545f386f1050607f42998419056628944e18a2117ce21245d08bd114ba2ecc2ca85bb135a34c47bb832b06521344005898d0b3e1a6436481c5056628846968be710922e845e88a5d176616542dd89ad0bfe0cac194806283fb055c5fe800d01be07d45af801916ee10641598a2513861e7c52392bb0c7619cc4a4806f16160e341a987e70a5a441a0abc7b10472055c11c800d01be1e7c41c837f0702365c5908b03090619c4292842303f908ee6cb8b5684730064610800d01be07d43cf883906fe0e045918b05090601b429288350e7646fc0258461224107f6338879f03f9084e00c8bc9003208066cb8bca83fb035495d41f58f3e04840fa867102c107d67c79157077a0f042188291002601bc2958673166107ce06a863303bf19cc03740df81be2fba0dfc9c305d1068e3278f2c81bf3b2c00c8835107200bc5b9873b06fe24d459240a98c7a1a444238cab0c6a15f4473808d137e1b1421f8838811b16f4646808c812716f4655863d1b6502364c785db14ee1bea03ad167236e22f2006c019002a165c44380a9001a2f445fa8ba103e62f9c04987a510c218ec06f8075108e1a444378f57011a2eca06fc0a90032221c04987a510c231cc0c38e01001a005492581df080d03563388b66812700345f38bdd0de2300c0f980151742))))) (q (q (q (ReplayFast.packedGroup 6 0x176a0bdc3e1042217520abccfb0bc1041e70b865b1ae103fe1f1865b019e0f3207dc99b132a24b4509834b0e16215a06bc00b002a2ecc2dd8bfd17ce1bc45fd8a5d1eee035c4cf89d7143e3614075868f01f616544ad8a1313960aac70b92610b7103ee2dd86f114ba0c941938823000218043aa84971166083c4e88d8081d700543e88d8881af00544e68c8d195e041c4d282ab1c2e0c9c0148a010bb9035603085b9131a1b7c2d08491099213aa04cc099056d026e0a78ea302410266049809917ae026c921409981320ada055c00b2429028e00a84ca8133024c04c809b9072085456091d1154a01cc1438cca8133024c41a873f1df9024e07d883480eb21fc18c838f03ea09d4970824301d6485a033c00316b5019600a906280c7072c2968a5680630fac049401f8cb600a200bc00b17e1005600b800b8016018c018400b801600c443e801f258e2fbc00a80311abe007e005803104b60194005803104b6007a02cc09b08d5007e00f8bee80832b4c00981d508d1007e5ec8031001601040ee801f16822b041c88505051643545c44041803e2c9400f80df1db22f62018c0310082002c1c48059001621ec03a8d0d221e269c2ad868280b3002c1fe887b23f23ba40d34041801600c443d80670082007c90340418082002c01881ef003e3cec56a8b2e8083002c02c8031802a2fbc00a804117fa00c400591050452088488b80c307120ff45e89039198a18ec45e8ba104e616f40f992d8808300545f78015168a00c400f8041249600545fe884705062ecc01887a50dfa2f4452e800b07da10945018e9f10ce009409a863b1c7e1f144618ba10ace100a020c015003e055c9254031802a2fbc00a8bfd0062007c00591052206092c5af88490406445c5ee875917ea2f9c3e38bb30de2030c00583fd17a2007c594869710de28844e789951a5a37248dc8fbf0f863f6c02091f9050a2c2c0108f2480832e846308d8b1b4d00c600a8bb3002a2fbc00a8bdd05f2005400f924b17fa2f445fa8be70356170c423800b07da10947358e9f0d2e280c09a87c717721cf44618ba10c762ba4020401f8016007c503800b0062007c3d7876920f221ec18c82cb1a02064a00fc099003e02ac5f94099803e2edc00f803100160c641c78bfd17c22fac39f809917aa09ac43d85c3014638ac06a83fd1b2a0b14567845b174a10ac66d82991d7a1db45c840d58062060491785c317d62ff4005831910f603fc5a48b7f132603bc267883b11522e441bd876d161e0afc6fe40a3801627a4051409981ae00c200fc099001600c41c780d5030205ec9178e2b03be007c8df80d701522e741478bd7175a2d645c386a1053209e410282a685330b04005428f81aa02640bd80310016077c00f80d7173a02a48df8e2b071e0a645ec820517120b04147429982f60a645d742c187fa341214cc0d5013205ec018800b03be007c06b8b9d237e38ac8218b8884f302a47158b4106460a9c2438f4483bf00c40bd80d500160e3c04c831910f6035c0ef8bd717962e6c5d691e10c7a432402d8b8716721db468080ef193a22a46a18dfd08260afc65586110f2d077e04c817b1d610606005838f07da10946a1417b813200c43cf800b071e0c6443d8def1d7a41e42158467193a16b415b40d5801632c40184099801600c402cc0a317dd00c600a8bfd002a2fbc00a8be700b2002c01880d5002a0a0c5e88ba10dfa2ecc5fa8099168a05ec423863d25ae028401a417b8f4a002c018818102f5035602c801505822fba02cc01517fa00545f782fb002a2fd45f387c718062f7452e8249001610d417c84d717a20a0c13c81df16be21244378a211446273c6e489f521d603543c38c27059e057c3788059113e1c3206ac66d0016219c64e852501aa12c42ae857b24cd09e600a800b05f6135c5e88bdd18060be42708bf517ce1f1c3788bb30b86211c96b8fcf0f82288450f8a230466134c26889cf131e27d479989a51766170c00584d705060e3c13c8b4507fa3f2c774829884f3173c52e800b06460e740928b5f040625ec1f6842515b209e41ba886685f700545f7801517662e842dd8bf517ce1f1c5ee86f11806297400582f901562f44141873d1b8606ac2688b5f10923acc4378bb9168a28845118a2506560ca401f89cf132a37244fa89c30e062c2c78390eb00b21b842e942ed908e0bb217cc01517ce2ecc5fa800b171a278c5d080ab17a20a0c57542ed8d422dfa165c00b10f61ebc2d9855313d50b16658800a856f46fc41a42a7a37e0a3e11c883a83eb0754216846c81af002c43d88ad0f6e336c45e8d4e81272b4c235406597de005600a8f5a808307d4005401580164a640208015222e441456282210f72035c256835c802b010494c8093002a01941538bed0f4a055c6268181851e0602153c0932532010400a80651b9e0a9c3d28157056e0a3c79d84e2856f055c5a68f3b03031e940ab818100161e9481c8c9d07fe100429282c524ce35742298c1e843f124c36186c514c601743cc41578f4a002c0ab88bd0ce20ba2032c0412532005433690190126087c032924125320be441a40658cda473c0328cb4843f19b400582c12072327425b852518f9005600a8bed002a2d0c02092990f4a20d47178b27051e496a00ac015181a21645914015843e211c94c86fd01260adc9298bcd0d22) (q (ReplayFast.packedGroup 6 0xb060058bd2857f002c5ff42af80162e3a153c00b17690a86005840e853300541d6428f802a0ea2143c00b08110a16005840c84f3002c5ef425d802a214211ac01510a506660058b2a832f002c5b04163802a1a44643887312aa1e4c3ca864100c209cc4bf86d9032e08d454340c5802a186c47585d30d221bc406289bf13ae287c69c80eb10e62b842f686d8818b00544b186f1139a03147b789a5094234642e540c5931e33744e6819906720cdc26a8346812b002c00a86f1168a2fec52e8b5f0646000c1e889d7143e34e40758e4b0d2601fc36c88cb122e031412e8853012a17545098a0d19c2257449c919b02c6297a12ec01507a20c8c3ca82730eee195c5068ae711ee24e40b185be818b002c00a8bfb168a2d7c1e88a5d04ba09cc42980950baa284c0628211139e1252139c79511ad097600a83d10646195c0648ae68357198c12d81bf0a4a06aa12dc6630395062674a916b031106e643f81b884af026c125831303c1092e114809b22b60ef2121c09b0452468211ac0150b92190428b8622845319ac3d08160840b00543208a868403026c8c841ef8d160eca0efd2e1138d06e690b89af0b5e06ae14b8c70834f00543ca8853055e1c3a0c6c015195e40bc39f86f11a724a0c45f880b1ff106263038a3d254a4b820b9c87f25c2206c40e85a900c905c600a85c30b8a171c331873320f620346564157a3a20a2c619912b08561e8c18b8c828293041c40d412f8efe2a0440e82e1063504860c486d50c65041e808877c81ff29c400940fb82e205cc1a540d78d660522051c1db0061026606c85f480eb21fc1c881dd0c1246ec4db8a8f002501961888012808f00546e8401f80164b44032804717ce007c5fe843517422d145ee800b002a1bc45fd8bd10ca229741418bb30b760bf47bb8d7910e6428427788c480cb002c0238b77003e07fc5f74057801600545fe8bd117f60a0c1818bb2808f0adc1b4800b1072007c0238bdf23922f2459e803317ae2f8400a8bab1792293c8e688350ace21bc396872922e5011e01489b31072007c049802f15820dec10080331b2e005432883190eda2c145d691e102ae16ec38089bf143e2efa019c0150ca20cd41988ce51c2900a600592de803f02645ee8be70de22e845a2801f171a4b0c3a0802900662a6400a930080672f9c00587e10d7a29745fd8bfd153200543a086f10146434c07f895b098e01944b789d70cb2272c3ca80c71902318c10480d480531d043788ba1006600a45fe403390620ccc19a8c968053002c3a086f1174220c405189d7190225bc1918b5f17f629743f0802905b2388c2ee8c9716521e1c5f787950f262654101889116ee109466580748053002c00a8327064a20c43a086f117422fec52e86bd019e0cec19c8e1f09da196450982ab01a9007e04c8be717422d145ee8bfd01ae007c54c800b002a0dbc3788ba1168a2fec4ad89cb00663014014403380160054378895b124628345fd8743165200cc03287050e123b541a48b77078a0f4443f831908ce10945af4033802a030c0668b0b0c1a012c552812f09862ecc07792ae8053002c00a8bfb17421bc44ad8991008e248c50689cb134a275c48384e1168a1f8401480650bb618ec019812b1f4a214a019c36f0de20a2c585837716521db474a8a3d06321e1c3e2870f1ce243aa014c00b0de22fec52e80cf019a031c1a085cd0e2222ac48d89310bae00a40198da1070e46e411a830704b9007e00585b117ce1bc45d08bfb10620c8c192832706660cd41988b5f01f61cec3a18b29003e1e546ce80570916041c5bb83731616183427f8036820f0a8450d8b2916be28f44dc810680af00546cd401f801600545f3874316522ff42d886f117f6297400f878717de1e4c3828e950bba2ddc5d98991132a3ddc1b98c8714260bdc58584cd1b4221cc3068aa5006e048431d868b00ad007e00a801f1426215c32d80291b39007e4e789950e26007c2ed40fb80160054198833506660c9c19288310de22e845fd8c9701f600a43ca8feb1125046651e8107a5c22fba07dc00b002a20c419a810717f5035e005801501322f745f386f117422d145fd80fb01ae1e541f08211068624a4491892718ae256c50987130ba2215a06bc0fb01322f745d0811901ad055e18c839b177904665f3874317422d14005801517f606045fe84e117ce1bc452e8bb30b2a16ec7bb8a21134a256c46f899f13ae26446c280470b9a008c44886d916ee1f4485088710d160b6c8e88739161617e412b40fb8016005404c8be717ba2e8406b874316521cec2d886f1168a2fec07d879507c208441558a13139e249c389834b09160334585860d1cdd03ee04c8b4517ce2f745d080d70e861cec005801514ba2fec5ee8ba101f620c45fe8be717663ddc08c40fb802a0c94418805d1c2e196c06780fb02ad04660058327064a20c45948bfd17ba2f9c3788ba117f62974014811916ee06342ee89951426224432c8da0831b002c5d9883117fa16c45d08bfb14ba030c0668b0b0c1a012c5528037072604bc28784c309b203bc25f86010a6634b4448411980160054192832700520c8c5af88311652138443f8e95063210941c787870c5e49ac236818d161614cc0dc88df019a008c08c40d7968a035c5ee41938cb2406a0c0c01507c6196c0678ae681f700541f1865b01f6) (ReplayFast.packedGroup 6 0x171c5c6849b0e06244c09b846080b320e45ee8be70de22ecc0118b4505f2007c3c387950f2603dc35085c3018a070c0f88b29041e01641d584fb130a0f14541833680b32ca41078bb30b861a8417c8a5d064a0c9c2128059016a04942e983e30ae2284c506892709da25542748dba80b321fc895831707d201620f8c8391766170c5ee86f100460c6474a8b8d1baa1f1421281b883872ecc2e186a105f21e4c3ca878717ce1bc452e863b109e193413985d31202070c594820f016a04946f5839c816b2ca45f3887f1766297423884d1016a2e3454e86f30fb6272c4168b0a816b21fc303907b0b6202d4952828b1cf6076c970804d00760a7a0e1cbb30b861a8437882491d2a2e3422b84cf1baa0b742a58374818b170c35086f1168a0be452e8b5f018a0c8c759864d1e2e1f3c40540f790720be45ee87930f2a1bc401186bd168a007c2e7866304ae2d7c191800313ae287c7ed80eb03862ca41078a4d009e325449182b301ee0e342fb8734838720e45ee82f9168a007c011866304ae2d7c00189d7143e03ac3788fdb12de1e4c3ca87870d7a173c18c8e95171a136c26787c50e6a485c2c680f7240a325207bc2f9168a2d7c1e8832314ba1ff47478167124624e41c6919b08da17142e381f108420002062cb4505f229745af9287064632545098a0d04120ea449c85c901ed008e41c8475018a008c41c8bfd17ba007c3f082f902562ddc5e88b4514ba173c5f387430386288450f8a27124e32bc45282ab07621ddc11a80950c361c1c48d88cd06860d2c16883271f21070e5f3874316520be45bb8bd1168a29742e7828304aa0c1c1a08b5f08261f145f78eef138e058c3208a9682c708a404d84bb11c60ef40378187037e0784296852b03f9031601182fb10720be40958b7717fa2f445a28bdd14ba0a0c5d98be70de203145108a1f144e372465788a51fb6025458e86d908361f447e99128818b1bc43f085310a0212fc062831d0d26135c1ed85d51232284c50c821104120c146e488a50eaa11342688823038604942e38655081103163c987950f0e1404298915d06820c740e186d90f8a16e404a8bc7143216344528f0e804720e40118474812b0aac1d887770b99008e04a8839168a007c5ee8be717de03145af874316521d0439d8bb305062ff45e882f914ba164c3ca87930e0e058c50f8a25195e263c4e18777004629742dc88e516be2e343f08bb305062f4417c811b04862c2c320858904c605042bd4163886a0c1c209816304961ddc32b85c30aca2832062c74316521d045c6873b17660a0c5fe8bd105f229741918003133e287c2988307097e0d0408d84bd0e5a2c2c50986030222249c010820918d1025641c847510722ecc1418bfd17a22f7400f8b4505f2173c5f38095018a2fbc2c9c39f086a16545068c87060e104c12586410b25165670d8e730c76095a062c39f086a0be452e8bef018a283464383070826058c12586570b27170c2b240c585f22fbc52e877704e61e4c3ca839f0fc2173c2128163144234b41218641202e03143a941638f261e542dc839f0fc210d429884bf0d1e00441258af502c5162603d81bd15c21b1a0b1c2730d2219043c987950a6212fc57081630db226f42c4458b9382288429884bf15c21b642c4c0110d8d087e4e78d910e1e1c342e982090922172c09283a8802b005410f405f802a017a00cc0150031023600a808c874f00541d34583802a1a6a07bc01501ed15fe00a88e8867b005419e457d802a2efa005c00b143914e600a85388af7005468b4571802a3a0a2b7c0150ff115b600586868183002c06041ff801607fa18ec015063903e600a80f8815b00540564081802a02022a8c00b0aa115ae00a8ac28ad300545314567802a29fa2b2c015150d156e00a8b5c8ab3002c7fd4557802a37722a9c0150de9150e00587fa8a7b002c7224035802a00d2007c015001d14d600a86ac8a6300546fa4527802a3612286c0152155142e00a90268a0b002c89a4501802a3a4a0a6c00b029913fe00a89ac89f7005447b44f9802a305a277c0150f9913ae00a8e3489d300543f744d7802a187226ac00b25190c2e005830a899b00547a244cb802a4aba264c01525f5131e005903a897f005485044bb801616da25cc0150f9512b600586fe8947002c93544a1802a3c52088c0150221127600a9060850300541404495802a42f2151c0150545124e00a8594891b005469844878016312a242c0151c2d120e00591e288eb002c915446d802a491a235c00b13c102fe00580be88c300547b3445f802a487222dc00b1b3d114e00590648897002c9134441802a45ca211c01519dd103e00a8f40881b00546f94409802a377a203c0151089100e00a90d88803005462943ff802a4342008c01500210ff600a8f1a87eb00547f243f3802a1232155c01505550fb600a86fa87b7005461143d9802a3dda1ebc0151c1d0f3600a8cd4878f005424943b5802a159a1d6c01512b10eae00a8980875300544ae439d802a20ca1c6c01512b50dd600a899286cb0054678435d802a342a1a3c00b14c10d0600a886e8677005443843398016220a19bc0150c410cd600a861e866700543134313802a0eaa183c01510e50c0e005888085f7002c44242f980162fea170c00b16f10b660058b46859f002c58642cb80162e8a162c00b17d1))) (q (q (ReplayFast.packedGroup 6 0x198c2d486b1069a072c687851d13a906a6304905f13ca17bc3598da501b100c618c825f10fe456c1788d0f03b626dc01840d78ed2097c331814b01ae178a0a5c79d02e5015e02b8ba0829301640a481a91e7620e45a28bfd03be2e845f78bd105f219445af8a5d0dfa07bc5108a1f144a26546578829138643c43a983c507c2052a0f7cb5f17a20be43288be7031314c421a81890b7a1a442b28307097e26f446280110d8906a60a4883917fa06a40efcb77038707fc5f741a997422d1402c81a917de2f9c006c79d06322f4417c865114ba1da437e8bb3050616ec0ba8a21144a0ed44ca8d2d13860c9419386b7034600320bac39f086a05d42be8205137906a65e882f90ca22d1402c876916be32541018d1f17dd052e3f085150a82151436185d90d1616f40a541898f3a05d20bfcc8d0c8e35ec0034175884a03fc04d87c523420d0429281ee81ff026c149877f0efa2f0c60382970a560fac07f414b81360ecc2958a948293016441c8b4517ce052479d8b5f02960bec5f78bb316ee2f445a282f90f3a37fc5658b8d0faa1f5c26792d50d46026c1498162829720e402c8b4502923cec5af8be717a22ff45d9828317de04be594879d025e37fc5108b8d1a5a372480b874f2012095c3e2866f178504be3ce8341025e0c1a0a4c10705f603de5f7879d209203da083cbfd020e02445f7410786321da45e882f916be000c50f8bb31c3a2fbc3e2879d103e412408341438cde01ba097c2a308261f14848802504563b941f583bc81ef1da43ce86610e42052471888fd096e0894970806f25a60512069c425071e1da40eb8e3111fa498c06c81f90e3e052c25b85e281231da43ce86611c6223f425b85e30296468203bc18917dd0166011801f107201645ee8be70e822e34303874316522ff45a2809116be01dc5f782f902562ddc5a28bfd1652181c0488b5f17ce1bc452e81371766170c350817b006e2c2c0a183db1e0a284c20d841d124e34b41f9913b10463a3203bc87f1d2a0c641c7842500ee128a048c5b10fc20be452e800307a2287c07b8b7710fe28f474a838f0f8a0d0419d868b082610dc3724059907211d441c8bfd00b2297417c8bdd168a2ddc09587e101ee10545d98be70de22d7c011801f0b9e04dc35085c3012205ec0ba8b29041e135c28692cf0f2604bc32682730ba618d44658a21144e249c6e483a9114a36ec7ed832701a6189436c417590722ecc00f802314ba0be45ee8b4516ee04ac3f080f716be105409b85c30d422f9c378824903fa05d20bdcb5f17fa0be431d912b0ea6131c3d18291142628343e287cf0fa21e041d48c8712aa14441938407060d05d612488391766007c0118a5d05f22f745a28b7702561f8407b8b5f082a04dc2e186a117ce1bc40ba8b0b02f6050c5c684cf07ae37541ba84570a16070a0bdc3db1e0a284c20989cf0ab2454438641438b6204dc3c38143011e10c455385590bea129c258852f213a05460a881f882871db42d8878725c243f440f8315028505d600f80231072297417c8bdd168a2ddc09587e101ee2d7c20a813717ce1bc401b8b8d01aa1e1c75183db02f6057c10f8a1281ab007c06a843101fa074c8c984bb035e009440386e681ab4b840ef80130efa03547de8f4681ab42445a940378b621db40258037057a3bc4674409190722ecc00f802314ba0be45ee8b4517fa01645bb812b0fc203dc5af8415026e170c3508be70de21af40b88b29041e135c9678793025e18ec04886090c0e0352097c75309f6284c5068325064e249c276895509d20d2a048c83917ba01645a282f916ee007c0118a5d17fa04ac3f080f716be2f9c378841502e22ca426b8787026e1af404880d50b6241ec27386ef02ea06a47c792e11521024600f813701221dcc0f892e1025d02462d8907b0dde074c9708617104202442c09257063505c65d981370b862ff43508be705f204ac5bb8b45049205fc0b881fd8c12181c1ec8b0b171a142c2678dd508ae0dd40e1c7d1087105fe31d912b098e1e8c1488e0a82e309245d981370b861a845f382f902562ddc5a28171161605fc5c684cf07ae3754285845706ea022416f843882ff16c43b6907b09ce1bbc0ba817f03520ef4970841310361e1c782417182e207c40ef81c283e310c407e81d323261ba40d784ba83874b8400985a90dde1b940ec85811db905c62d88aa520f6161401b41378cc604064dc809b170a13f207bc323000610644a78a1f05663ce419d816d008e15cc169820f04222ad2075c42503ba02741c8900281ab2ecc5c684cf0b861a8410786f105f2297458580451baa20b41ba88db04c61f3c4e5896d064a3fcc1068d9101a9031604887d5135d02d618c838f085618bc13a836d08ce07d4080823080b320e45f7883917fa11d4011887f10722ecc5a28bdd05f2007c5f386f100b202d45af80c50d42170c075864b04ba19245098537244503ae41c8bb3003e008c5ee8b4510fe2f9c02c80b516be03142e182f902f61bc421a8a5d01ee2ca41078dd90baa272c1f18c8718ce34a41c685d314aa0fd40758125118a134420740f790722ecc00f802317ba2d1443f8be700b202d45af80c50d420c640f88ea303b60fac70640c58cc6095a05ac2f902f61bc452e832300060f444e289d7143e17545098a0d1fb603ac10489cf075224e40b8870d0b8a) (ReplayFast.packedGroup 6 0x29c08a4017806200bc05180b917e600c401780a30172005c0188ac1086600bc03982410146105c05c829d00961384053876906320dbc3f08067084a2df40eb80bf023626fc50f80d3179902fe1dd888f22b605540ce80ec80cf028c37e803106f600bc21a87e100ce294c5e58bad173647845ac80bf00660ed425f801480cf00c41bd802f086a1f840338a1f179a2d6c3e48baf0d2e458400a40b9958201cc120876906321b2c0258417014e1f843ce80b9057e2fac5ea8ba5029a2edc0e780cd01d6046c135899f137e3e5c44a826f01de130c2c6811d0a1103365db82bf04821efc5b180cd000635e441a826b133e1cac44a40b98f3a2b043b483190d96012c0398417014e1bf405c834709060a9c16082c5059612b40a4839f01d618f40c48a21076a20bc2b5414985960d1c12083190f7e065c06683230c7a20d41da90710afa1ca46d489be81731e742708ac1014e1da437e831906f21f8405c8a5317962eb45cd91e10066194441a83b50eca38742be84bf13be26f44f384eb0fa502e65608769086a1f8405c839f16fa03ac323811b133e287c0c4894b05ce08b45d487d1033e231208dcc8d030606ca075c1df0cc102e63ce8ac100e609043b483190d96012c20b87bf106a02e41918003137e287c06682e701a608b4394872d17522e5c436844081a709ac320857c819b304c883806f0a5a498c48a40b98f3a2b043b486fd14762d445aa9293169e11ac01983b5050226fc2be40a7869e042c052c34f01a61da418c879d0cc223f43908075096e498c06c82250bc622a414d814525c228a402240a380622b041bd802f003e0adc02c92431609017e1628e47055d01663b6811a808b1e74970881e802b000c50f89bf1f4e004400a40318062052402c818510720be45a28bfd17ce01145bb812b17de1e745d986a10b86017c5d0864720a61a743e28a0d0efa2554288833480bf2ddc17c8b4517fa2ecc2e186a10f3a04ac1cf8253171a133c02f80a3161643741ec8089133e34b420d8cdd131e288489d9071080e1f1482040a38862023c17c812b0c12074c07e919301c612ec0128adf0f8a01bc26386b50c762794297405f9766094c5c684cf0b861a843ce8953073e07f49708013225643f43be855f0a2214a42c080a714b6437404487d1133e263c203404590722f9c5fe8b4514ba0be40c2839f0062052402c8bb30d42170c0228ba10c8e028c5c684cf1cee1264577899f13460334247898f13b62c2c19a81f10a222ca43a784c917de017c3ce818b0809028e17c8ba10c8e2ff45d986a110fe2d143b380a3161635ec5f789910f3a052c4aa8e9503aa0fb409a80a4814721fc8e881dd03e2028c0d78bef014b10a43b3879d052602e439384b309522f6a051c76703f1024669b8340808b00c441c8bb30b862ff43508be7030a052435e80590fc2094c5c684cf01d62c2c86e899f1346263c450897313b602440c5895708522ca43a78045209606d45f7848b12821e743928333051a27ea048c253171a2ff45f38bb301d643744d189731616133c0488b290e9e412c5f7848b084a1e740518725014a27ea107c7670b6218340168aa500960e4c2c3909b233e01bc0ec8b9283fb4b8484841b5916e011411b8fe70e6d024643f825f01220c648ad81fd0cf2076c13481b483fb097c687806f044a09da0dac3190ed2097c43f80130bc616a475f834c81d721fc07541b3991a29cc7d840a3a5c221fc0098ad30622028c68781b8830b00c441c82f9168a2ff45af8003143e084441c8b5f05f22d14001899f17ce2ff40fe8031029206141078b8c830b075443f8b5f05f22d141e88323011e01641298ba11766191c4cc8b0b05164744016800b036606d41c882e308d2061415041fd907207f45af421196ee106452a8bb283fb01640a48031168a07f45c682f90006267c5f38bfd041f43745d941fd97ce2ff435e876704a62e8402381f982962fba0f8c87f04be456c53a403182920164018883917de07be3ce809b17ee254c96a801311c6286c4dc41df896612a48ad91a114ce053c4ec80ec83533e3c00986b303a603f415d402d8b6200b207fc79d17ee2b4c07f92e1137219941748a1a80633ee401881490d7a20e45a28be717422d7c02381a917dd060643f8769063206020d4c0590f3a2d140d4887f05f2000c50f81df06761f14563877f0efa282c927872483bf21fc0278b290ed20c641c7818183ea052a023c2f90006287c4a783d1064629745bb8181112e10646e38047088e0f343e888f483532fbc0b6c87f0ece16c43ce814b0e420754359842d1f42286c37541158ed2035e3ce91130cc100c60a4803110722ff406b813717dd035e17c812b16ee01641298b8d17ce2d1452e86630d7a2d7c14383230832000c0b6830d129e25bc50f820301863ce40238dc70bde0b4c29a8bef0c12133c3ce81152016035a090c74d0e962c5a08ac7690cc61e74330807511fa12dc2f192d3052a04842f740758ed238c2018c1490cc60164129887f006220e45af82f9168a2f9c5c68bb30006133c4b7807516521d3c5f7879d170a06a406bc79d1652094c5c686631616412c24585f30e4a40fc50581150c6501d606b8bee8063198c12b803104a62a7443f81df0cc626e40098311014601d4212887f1a1e07bc2d784b705d61f642f941efa2b601bc144904c83bf)) (q (ReplayFast.packedGroup 6 0x1ea46328a1b07d6204a016c6ab08420aca008c00d01e20034008853f10710046008800d10722b040784011801a03c40068079005a00dc0188839001a165c074839f0dfa003421a8a9b16fa19440198835009e294c5f28bad23c20ed43f1845f081a12fc6d388c5067e00442ab404f8ca200346068a5923be2ec41da8e1d0e5a1ca42204037806200342cb8103009e2a6c01b8078809f00340744037906a0734271865100063ea44cf89bf143e284c1e38e4b08be265420f8c4f11662ce46c98c0d176100c60069298805b0034060402b884a393c148801f0f4e19ac25b85250a92157200fc3f72341005691f88a716890036018836f001a00ac5a2801516160ddc1b98b2916ee0c6443f801f0302097c3b489ff10fe343c25181db085602bc237401f801a00ac5a28031002a2c2c1b98b7706ee2ca45f38bfd005a2e345f78bdd00620dbc43f831903ea2ecc5a282f925c2007c0018b5f084a01643d081b8803f133c3a0801f10fe267c4eb90dd19ea198c1198b85016900b600f8b4500622c2c1b98b7706ee01dc594401580562ecc5f38bfd168a003401880151ec62ca4016820f006e2fbc5d08b8d0ed2013c4cf8a2d03de035a027ca5d05f21f84001817f03de2d7a01bcbef0ed21e7447e80750e420364112917c805b00ac5f7802b17ce2ecc018800d168a00547b18b29003e00b45c684cf17ba1d04378860905f204ac5bb8bfd006e2d7c0b881370b861a840bd83d701aa1e1c76a833d1e0a284c4eb841b083a0fcc4818cf4806f1bc430484190646000c23d8f1713ae1a2c35586a90cc6096c3aa8fbd0a5a07a404c401580562ecc018836f001a00dc00a8067153a01cc5f38b8d17fa2fbc5d085bb099e00c41b7801510fe07748dd809f168a1e74049899f143e22543008a2d0d1603bc07f82e316be39f4027833b0f8a1df42958013085606da049ca5d05f21f84001817f01fe2d7a039c87f03ba46ec304809d151e04cc00980e30b524b2c687829e80cf00c41b7800d006e00ac5f787670c1a0a2c12981dd029605b407e800b025a063c4074037801a077400a802b00620dbc00f8609006e2a743b98bef151e04cc0b980e31d4500de0398bee80570034018836f0056037c5ca8067006d00ae0158b3f001a00c404a8efb006e083c1df40378056024a016c609005a1db415e8679006d02560158b3f001a00c400a8ca1013d01ce43f815680570034018837b1582085400a8b0500622b0410a801506de00ac033c181047101662128598805700c41bd8ac1042a005400bcd971605005643f8319199629d40ee842b015e16a43b4801f0c124b2c3779087242d0036018801705f22d145fe8be717a22ecc141801516160ddc1b98b2916ee00ac0838ba10ca2228c5af800d17dd00ae5a2803106e62ddc1bb8b2917ce297417c801f17ba1bc40158741099e2fbc60483d70fa200bc6578003012a2d7c36c8243037a2bd2017c99f13ae287c3018cf5136a0c1a015cbdd0b9e0dcc5bb8a5d05f200bc378832300060f4408889bf143e0c1c1ae880d097a25845098555139e249c1d485c70e6608243898349019209ca00ac017168a0be4018802b002a3d8c5bb812b05f62ca407b8056802b00ac00b828317662f445f38bfd168a00c400a8b8d00b23cec5f78b5f05f204bc5d086511cee25a40c4405997ce2fbc267843502062f4417c80a5174216ec3288499001a13fc1ec833f019e2d7c210841f0f32155a00ac02b002e2f445f38bfd168a0be4018836f002a3cec5af842503ae37fc5d08bef0ca21d9c3f080eb0312046c50f401589c210d4081828317a22ff417c87e115362e843288bef001a2d7c1e880150fa2131a015c103002e0a0c5d98bd117ce2ff45a28a5d05f200c400f8bdd0b9e1bc40158b8d0e82133c6008bef0b0630243e287d100b2019c7b18b7702562ca4351847b01f22d7c4e380731442287c4e789271a5a372465781a71aea33d430d85b91062171c45881eb119a2c6a039c3070546104c0b14067899e2f445fe82f9006210d41c382491e762d7c1218af50322022202cc92f12621a3c04a8a13141a34b4643860303360c1a015cbdd003e0a0c5d98bd117fa2d1452e82f90062138430580591ec62ddc5948433005611ec5af8bef00ce287c65787150c7619040df40678de200c43f0850122ba0c1c1ae82a30db21a4c209843f02c6025432085c31426283450b83a912aa270c09283350d8e144c2b4405989c22f7400f8bd117fa2d1452e82f90062016479d802f96be2fbc21a86f10fc2090c2c986410b8608143c98795141a1ddc04a87530b160cc41d44017802e2cfc1df8031002e2cfc0338b491b2e2cf406f8769005e12d43308238805f2cdc59d8fab05b228dc0178435016218441098651106a1d743cb8d2d1c3a1cb42fd4067877e2d246cb8b3d167600c401784350ece2e9c2708b371f560b6451b803106de1f840588b3507b2194441a875d0e9a26546968b110d6e369c2ff85fb08e6164406180ef0e5a3aec2114017806200bc1bd80a3002e2bf45808b0f160a2be4018823909c21a5c018837b145e0b3c56087690dfa0c6421a87e10f3a37fc10985bb006619441da84bf02ea00541904017802e042c018836f005e2b040518017014e183c033879d0ed20c642128aed25c203f40e891990262099c39040678146005c018802f1582) (ReplayFast.packedGroup 6 0x2fd45f387c700222ddc5a28a5d05f2139401b8a13142a28344ca89f5190e13bc81a833b0ab610f434786430b72196c457402380362d140088b7700320dcc5858f6316522ff40068bf517ce1f1c23a82f9002a0ce45d980770046287c657871517de18ec2838a788033006c5fe800d17ea2f9c3e382f904a211d4008812b16ee2d1452e80150d7a00645d0804716be2ecc027873b0e8e1d2457b8b8d00aa284c50a8a0d1432265449389f5190e229427790350676156c01884130d1e1354478898700b214cc02e86591af62c2c0e4804b07261834226813305ea0764938827c80b3167402c879105fe1fca02cc8fb0b9a3cbc06792b080ab006c5fe80150d7a2f9c5a280111742011c5af800d17ea1f1c17c8b770256414c23a8a5d046a0ff425080730f0e2fbc3f587e900622fdc9338a25144e14444528f3905ee134c3548920809f006c5d98bfd001a2fd45f387c705f200440958b77168a297401b8a13141a249c6e48c870f8613bc81a855b0d26049424983450df2031c381403780360be40088b7717ce00345fa8bfd09ca2ecc3e3825102562d1452e8403094201cc2e980311442249c6e487c3024a124c37c8370806313bc81a855b0db1006600d8bfd001a2fd45f387c708ea00540088339176601dc0118a1f00321d1c57b80371719008e0068011068241c4345866315e6072c319857723d21b9200cc5cf00222ddc5a282f90d7a32bc66e83db0e2a1e1c5f7863b003215c407d8bf700ce080c4dc928111923e3a00cc2f9001a2fd40088b77168a32bc1ed878f0e2a337427287c7025629743fe85d30d42170c96b8a211a5a37243e18125068a3fa400c401b801a03c4008847c802b00342cb801508ea0be4008812b16ee015c0068bf517ce1f1c5e882f9002204ac5bb8b4500360dcc58581131bc6013c00fc0db1719006e5f3800d17ea1f1c5e882f9002204ac5bb8b4517660a0c6668e1d1bc62e3450f8a25144e013c65789c3114a2c2c76383da802b3084008c07500222f9c0188023001a2fd45a282f917fa0154585801516522ecc00d8ba10b7601645c680a100fe2d7c00f8bee80ff1d1c1ec87c70646000c24a899f13ae287c37b86f91d363e4c0104059802201545858b450062008c00a8b2900362e845d98be7001a2fd45fe87c700ea1bf4270805916be028c04a809c80b32f9c5d985bb07b21f1c52e82f90646000c451899f143e1964293833b055a20345098961132a124c6718d8080ab00340088bfd00ea2f9c0188bf503ba01545c68747176601649258083056a456c01a8bee80b300445f38055171a2ecc267800d17ea1d1c0818bfd0f8e00c40118b4514ba0be421a824900360e1c5d08931126e16ec03983d90802284c50686ab1b92321c03f873705b60cea02ac03103ba00445f3800d17ea2ff43e3807505f2015492582b5176601641e2915b1742414c018801100ea02645f740758022003423a403180222f9c5e8800d17ea0be45fe84750f8e094403a8ba117660a0c0188e1c80eb00340088bf517fa1f1c5e88b4505f22ecc1418ccd1c3a2e3450f84b500062d7c21280750c822bc42e18787100a08f203ac01105f22d145fe8bb31c3a287c0018b5f195e008c0068075002a2b6c594809f0f4e412203ac4b5009e01d2016c90f08c1008e006801117fa2fd45a28be70f8e024c5d08bb3005a2d7c01180958d420252011c011168a00345fa8bfd01262e840168b5f08ea008c5f7809f006b1994052401f806a286c00f80a58f4e14945fb8bf8814700445f7409fa2b627e400f40998cca026204ec035143602648ad806f029e0ee403340998f4e02ca016cbb317ce297417c832300060f4450f802d1f26156c1568a13124e124c1a286f70df2031c000409585f2191c5fe8341098e287c1e2898f232204d41f64093802200345fa8be700462ecc00d8af717de004403b8bfd001a2fd45f387c701262e3405080790d1610940d54093802201dc5f3800d08ea2ff45fa8af325ae1a8450f8caf0022003423a84b517fa2fd45f387c710d201d202cc00d00b1020e96b8a211b921f1c2678083048a1cda00dc011176601dc006847517fa2fd45f387c7006e2e343a3801b0142198c03c868b0c66053c81f85f317de12dc01a806e80f32534019ca210681006e5f38bb317fa2fbc30484cf0e8e1f1c019803525ae020c8958a2101de27946e4917501b21cdc10d801a80ef2ff40068bf517ce1f1c23a8b4505f2492c5af8249006e000c5c689d7143e1d1c2678d23005a3e4c2ad8aa2806b1ea4164403197660be4328800d17fa2fd45a2803109c2159a015c4370826356a011c0230dfa00445e8800d17fa2fd45a282f917ce1f1c01a924b17660a0c6668e1d171a287c0188caf174212d45f780750c76190402788cf005633e4319407580222ff417c84c71c360f143c3880514cd013e31d9018806b00445fe800d17ea2f9c3e380230dfa2f445a282f917660a0c6668e1d171a287c0018b5f00622e8456d90490f0e319457883eb029e19bc59886330a561de46d886b88063194401a4029805209e2008c075002220e459f8ac1009e0034068803080eb3034027407387fa128424285cc809f00345f28b43009e2b041b0406793722e1400940598c1207745b482b4809f00345a1801110720dec584803100aa03a201bc607157500ce1cd81dd14fa)))) (q (q (ReplayFast.packedGroup 6 0x5f400e80cd22f62a740648128803b000c41c824d186e30b4282844b01ca0dbc521801d00e1008e00180171072008c16282bf05c20b042298381059e017c16582a709fe20d42a1873f113a09e202fc003059e09ec02f4023802e20e41b780230006005c41c893d106a46fc2d180958f620e040ad8b04804720d40638023142628346968c870032116c0128bcb17362eb42218b70804b1cfc396905a8047008c39f802480734b847518820802f000c00b82c5107202541678383033200e46cb8278812b005c02f809d000600fc8a380aa8077000c1388607007644ac33a83f91ac2480c852842b043a17a452880868077000c43f907b00a2007473d803b20ee484485240758516077443f8d45237607d40e38013210e320a015c003157e41dc6b0856d0856038496e910306b5005e01580fb0056005c0598db8805b000c03680a710fe0c4418b802d143601bc8af80d508ba004c28e92e7017501b6001827110fe07748dd802d0dd6199450d9077062e025a016c6b1079d00ae00180390632005c43f883906de00b40fa802b00ea02545f58b63176e2f842e180af174a191c6b5806d172102be0018b0f17d600e45f0873f0b861bc453282710d7a1f841b784511dd2022c30385331722133c05784db1c4e375424a89dd09221a7c195832912ea260c39986dd1312043c2d084f2815f0c643e292171d462fca04ac00300720c640168095106a1cec8df8e5d0f8a03646cb8b99015e2eaa06ccb9b175a02be3508090812b000c01c84510c0e0ada03ac003007203aa015c0030072005c01589e880db1a2451e402b800620e41b78039063200b415b887f147a3a543e2806d0c7600aa036c003147a1f1474a887f00da153c03a8acf16da10aa03ac3c51d0228346438bc5068101b605388030005005e00b8db9015e03ea00bc003007227a4001801100da00e40768435107249ec135864100ea07b43ae84f70152005c07b89951a5a37242ba8f25021a04243628fb1137e26f45cc8b9b190e063203ac003011620e41b78ee900da00e413588350e7646fc2d68ecb0006190418c8ea301be10ac40f87c505ce378c51283c5138631ec68d406d80da036404a807501f7024c41a408f80061e7405183fb218a0d5404792ea81b301b46dc404780063a8c023406d800600e415b8003007203b441c836f01b23b2c292806d06321e8460991070f7e09d206cc003007203b441c836f1d96000c83b803901e2184407d852d0a56102c26f842b06c62b3c408853d01b103ee001907701f6215485240fb8a7a000a07bc23b16b103c6001808b0cd603bc30a8127098103be001808b0cd60c6425885f301e20d4413a824101de021a078c003011619ac25885f3183203be290885481db000c075c03f056d038e3b38e5281bf169c3ea881e802f005c582404b995e012a06dc61b1e4501760018e491266050c2f9400d8c9a192c2dc805d00190366001839520ee0d4c04782190446085a06bc003225608fc03740d590fe0754359915e81a727b400140d1a212000a067ccc10005033600180e50c163baa057c0af00e903262f984af24c5031e8d380028187000c4f6822700a63dec39285e70aa10306001873b0e9a1d1449a8b26817f286c177806e808b000c2d887670f3a026433083c314961c84254806f04424bac5c5814500260b9402240b98006026483b84a5214a19a40bb863280ef000c1c48ee900ee1292052c0a5012901de25b806d0f4e009c05c406b8cca01ac03b408f800614b460a407780ee14940478c6524cd023e04786b1191e02ea05cc00323ca0ae439240b5800612dc33585f30bd6340c91a8503027e021a059c00304e20e2401c8767013a0134059806b07f630f46b084a90856136428440b3800600e404e804d0ece09c443f8d0f094a2b5c4b284b3062214243308ef680cb000c43f838904e23ba468784a5096e19d491a85f30aba021c28d872508560d44234846703aa0192058c093015f000c1c48ee90f69029e001887f071201ac0ed86691ac226dc21540a5800609c41c48ee90cc6343c25284b7246a157461f85f28147000c03b84a480eb1d9c04e8611009a2364001809d009a1d9c1c49077094a480c61e84a90a1e15e403a871e813b000c1c487671289025600183891dd2343c25284b70cd637fc260409382422e1c3b18b22810714b414a407f80060e2403483fb02fa447c85f407780da3194292912080eb20540d2401580220052039c0030cc6096c2968525075e44b43d18f99010d017619586de80b3000c88480510b62181c013922109ce24ac400848680ab151c28a40518006181c42d404f8006198c5c2842b07123ba47518d61000619ac023404b8cb60f543a940478a4a21548838356806f00447dd816f1f6100b6001827110fe0e240fa87871d964b844104025a39249da011cbcb1392282200dc00304460864895815c80330d645f540158c822372008c32f00050036325864d0b72222c016400380362ff40068bf517ce1f1c23a801116ee2d1400a801906de3d8c1b98b291616008c5d980370e761d1c5c6804b0c1a426c5478003141a321c6e3833b16be104c26a813303b201bc112827d00a23862001c2f900222ddc5d0812b20a600345fa8b4514ba08d4039878717de00c450f800316be2fdc0d4831f004900de00d8bb300462e8400c8bfd001a) (q (ReplayFast.packedGroup 6 0x11c17e8bb2808f005c01f809b01f6069c5d9403f802e2fba01ec02902ee005c014808b04522fba017c12b01b210948c887bb02ed00a600c801b002e2d7c5e8843517ce2f743788bfd00522e84328802f1652093c5d982830b760bf400883a907b2392c25f89951a5a0cac19484790ca60b1a017c019002e2f440148ba10ca22d7c5ee8be7005e2e345d9828318a100be00b801b00322f445d08651086a2f9c5ee86f117fa00fc5858bb3050616ec17e801107520acc08283a10aad00a600b80ff17fa2f9c0858029007a005c07f810b0242048c0178bee807b2fbc751802f024604940379103062e4b740c3402f8cd6011a014c0ff011619ac01480f1002e2f745c6874117a21bc40a68113176604bc10184cf09163264017402981fe00fc077401b802e297200cc2f9002f005c00d8019049a20e200dc01b106a1cec0a540178352006c41a803d002e496c55c8068802f00a401e801b106a006400b810721ca3704583403d803620d439d814b00d21a540494029803620d400b8109016201a200dc01b007a20e200dc029003606a201ec8350032025200dcec3106a300c0579147237e006c0b485c3002e04cc39d80c70156062417d8637007a04a407580e7010e3a8c03784a703c6148c2d6855d104a17941368a04807b20d439d8019002e045406f84b10f4216b40f3881b25c210c40938087007a0542093c017022a0f1429184890aba1e0c261863b076e09643a94035806a049c217843117ee004a093c115077a0eec0a7928a80cf00d4331811500cd041e06b8769020e104468780e7024d051604d80bb04520bec565814508624b820d4c01701b200640fd8172817702ec07481a8818b21fc0ba80d9019203120d4c09b0b8202ea0d3c41306c9065e10385cb0719006e00d819680cf2e141e48066815f005c05780f6834b09cc36c40f78452026c08a83c1077a440c1af80f6832f05dc00b415b81b2056c214822e82ef0364533910302b9040606c8200818b040418c804103b63a8c0624175884e0a5c0bb4161818e02ac0ba80eb00c6039c0cb8ea700de12ac2918ed109121ae402884dc8037005c064810b02c2036400c84252322021467e826508ce119473486e3003506268958022815f005c00c80af026608a404d8115011601bc1de80e70cde079200cc8350032300c92d818900d301a4688419f81d2055a001ca930005067691a8002833730740014199981e000a0cbcc190005051e0a3800283233484001418d88c6000a0c5c5a30005062644e8002802300443ae4187834a000a0c2c2710005060e54f800283032afc001417f9c92000a0bec62b000505ee252800282ef3ab400141759f96000a0b9d0a5000505c600882b082df0b5c001405380a6000a08bc117000505b60d8800282c70044196416185e6000a0aed2010005056e227800282b30f0c0014157986e000a0aad2eb0005021e0438002829b30b4001414b926a000a0a4d1d50005022e0458002807f00fc0014145a11a000a09fc817000504de00883e4826707dc0014131a07a000a097c4c1000504b69328002825727f400141299462000a093d225000504969018002824741dc0014121a3f2000a08ece370005046e0088888822b42640014111a12e000a087c4c50005043600888c082173ba400141099cb2000a083cd2500050406653800281ff0e2400140e781ce000a072c0e500050386070800281f7309400140f786a6000a076c35b000503ae1aa800281d30fbc00140df87e2000a06cc3e70005035e113800281930e5400140c78716000a054c39700050066054801901f6000c1cc80c68183000c3ce895307864bc205dca1b020102a600c80170006063c4d0409d8006198c8844071800630b461b82c307e2035a00ccdb900520adc00c80258ac6000a00cc2b700060274038827b09c21f84081836903da20d40038169133e287c00c80a9045a0b9c35085271f3a0b7c0128122813b027401440af800607dc04d8a1b03c2019c2928158813b000c04e8563056d027604e82b68157000c10c8adc813b000c038827b0eda10cc1b4883502d2006417d809d179a110c5b9409d802e026c04e83bd082610c400992e10b4e14ac40d83b303c21e1c34587e4813b000c00b83c5213216b400b809b0f4214940b0881b076618ec3e2868b1bc501c6001801707ce01c46fd8a9f0006027400b83e700e237ec055409d800601c400b83e71bf6027407d40ab8606000c1cb83e7084a119c1528a6680e303b46dc4069981a3f3202fc003094a01a4536401780be01c400b80ab106a03047e640ab97ca030441a407180e2005c07440718006014c02fc0172531007600181dd1ac201bc1b380e105c5005e00b8839003a01c41c2805f000620e4055824d06de36e441a873b01261d3484b89bb0b6218340c78b15162601bc16680e103b2061c17186e724c61a2c07187871db502ae591837f16e1025e00180e5186e30b4161917c800b276c0024071802e20e41b780ab00e220d439f80c7012d02ae001801d10720dbc2b180c7056d025e581838116dd01c6582838116e1008e00181b10c0e216c8ea82410432009c18a8274803b005c41c8023003a017e170837f0331007641c801700460e148a7801d106a017c1bf874d16e1017e58a8b1f08862c6200ec003107209341b780e5186e30b41618505050a) (ReplayFast.packedGroup 6 0x196c2e64013802e02ec0ff400f802e000400780f717dd003e00080c7026200fc1148143045204540b04009816e04340048516801b252c3e78a21143e37244c780430e61001600d8019083a191c2de82f70db2284c5068273132a255406585df04c20cd2000c0170032006c0058b7717ce2f743788bfd16be10640028b290e864b3c286800d16162ecc00086a114aa3b6c74c8a21144e1e4c3268dc9034217347ed86d88003005c002800d009a2ca4007800b16ee2d7c01f8bdd17fa2f9c0008ba10cc600745c285b10c0e24ac0a48ea309ce206402c400d802e00640028b29001e2d7c0058b7717ba2ff45d980971742429c000c0190036005c5d985bb17ce1d0c3788bfd03262ddc2868b5f001a0c2c74c890b0f9e1aac5098a15141a1974249855312fe0cac41180010a32125c240400d802e006400d8be70e861bc45fe819317661434967865b0b9a00a435586a90db1001600b801917ce2f74005800d000a008c5d0800f16ee2d7c01f8bb300521a2c01792c30092184c009863b02a5004e0638b85039618cc2968d51010a4554015830f002500be00b85b10eda00bc31d8a1b06161e8c18a8dac805f1db42d880c7170a072c319852d017a0214015801322ee3a8c0bc80ea8057031c0d6836b0ef500a600c801700362ecc5f386f117fa095476d8e9914421e543c9865b1a5a124c2dc889506560ca454540238032005c5d08bfd16ee2d7c1e586f10ade191c2de8fbb06560ca41858e9914261f3c3e886a7132a3f0c0004005802e00345d0800f17fa002c5bb8b5f17ce2ecc00b80190b76040c1248bdd0de200945c68741099e064c1ec80210d56001419487550046012c4eb4005802e2f7437883ad000a132a011c01700362f743a086f102e228fc3aa402189e20952006c01b0032005c007800b16ee2d7c5fe841907962f9c5ee86f100422ecc3508f1714aa3b6c74c83291442287c3ca863b018e34b449d8023001a3de45c64021802e002c5bb8b5f007e003c5fe8be70cc600740638022803b005c5d985cf0d7a2f745c6801d0d1601cc3e284f51b8d007600c801b08320f2c12a8edb1d32288450f85470f2a1ff4696893b02ce35d44188312801f005c00d801900162ddc5af803f17fa10641e58be717ba1bc45e881ff003a2ca43a192cf0a1a00845858f13243207141be8951129e003c4e78caf1aee2232010c019002e2d7c5fe803f01ca0a0c76d8e990f0e18ec09f85f31f7a441c0a6401d802e006c00c824916be2ddc5fe8bd105f610641e58bdd0de21f8400e8b0b038a2ecc14183651db63a6407c8a25144e1e1c2a387950b9a270c452891b13121b24224858d05ea0c14412807d05a61cec604859e803b005c00c801b16be2ddc5fe8bd10c7210641e58bdd0de2062c5c6874118022ecc1418365099e123476d80f9143e12e4418879501b624ec189400b805e002c00e803710fe036407f84250306299c8c8846708d2440c05e818c803b005c0628bee8017005c00c802f00522f9c5ee8bfd16be00dc5d0864700722ca45d986a118a22e3401f800b0032005c5fe8bb30d422f9c5ee8743174216f432386f116161ecc0158dc309a600ec00e83ad05da276c7df80208077107c87a91b88057005c00c801b17ce2ecc5fe86a117ba191c3d985bd0de21f3c3e8801d09260e34176849d1356272c079849f07da083409c401d8032005c350864706560ca401080011e4a04f44cf898f07d9002e07f85b110fe4bf403a91d1001603fc01592e10faa1ffc07e842d003a0db42a687bf0f0500ae07f887f00563a8c21b908701c210ac076858112bd00ae07f802b0a9a1df201cc017003200a401b8ba10c8e00bc43f8be717ba2ff4064831917661a846288b8d03ea046201bc017005e00a45fe8bb30b861a8401b801717ce2f745948743030201345d9887f0de203fc0c2810b00762e343b98dd50f8a23fc5f74037805e005c18c80c910fe06140fa810b00722fba017c0190036005c014843517ba2ff45e8803d073e03640178ba103e6264450690f107621e5401b40159a5a005201ec01700522f9c5af8047002e00645fe843517a22e842de869117ba1f84056803c809f265400a404780521f84023801700322ca45af8bfd17a21a443208be717ba1bc40278b0b02ae2ecc1e285c3150a284c50683a9190e25541d38364809f005c00c801b17ba1d0c5af86910c821bc40348af10682378c3ca87931442287c51283c507aa273c6e4898f138605742e991b91f7e1cc410185cb00863ffc719804e80d3005c00d801916be1a443208bdd0f9e1f4403487950f26013c03682b3143e289465789c30b1e2a12036c01b0032202c1e981c10aad01a600b801900361f443e78bdd0e861a4432086f11ce646045098a0d143e273c4aa8e4b060e31841d381970d25013e00b801900362f743ca8793009e287c5128caf138629ac2c481a4809f006400d87930f2a392c1838569097a202c50b81c11f35011e00b802917ce005c5af84350fc2022c299803d802e006400d8bfd17a21a443208bdd0de22ecc2e1801507b234b41d48e8b010235d419484d10dbe1ccc4c3880d0b3e0d94676826e8053005c01e802917de00b607f806d030a029c43f819b01aa00b401c403d802e00a401e80bb17dd00f60148017009e2fba014c01b002e00645ee8bfd17ce2f44014803d1742))) (q (q (ReplayFast.packedGroup 6 0x2ecc35090710122378c5108a1f0f221e3c6e4898f1f7e002a006c01717de000400b84750012000404c812302de2bcc05c817b00be0494006807f009a1c640be86d30dae143a006c12301fe05cc0bd805f024a027c08e91070a5a0552004c001000e006400b801b17ce2ff43e38475086a2f4400486910c822bc41a087870f221e3c5108a1f144a34b46e4898f1386033c5948af71bc63efc0058ba1019a2c2c5d985c318de1f0c2bd82a9066a3f44803400b800e006c3e385bd07da059409b83a311160e9437b84cc8013001c00080170032006c1818bd108ea2f9c5fe87c7086a01fc0bd8009174219445d98283098e00441e28995061205ca004c017000211d405a87a717dd001e000801717e9001600c801717422f443288bfd17660a0c02b843b06c9000e00b828314562f42000c01717ce2ff40008005001600245d08003001a2ecc5f780170032006c35e8b770b7a1f840c88b29001e2e343a78a2d099e32fc1ec899f1346107420d8b6b000d003e00b8019003606443508b770c8e16f437e87e10ece16c40c78159018201bc3e2815f20a641c404883dd143e14544c7853b0669003600b800316ee00240e14003802e2fbc00580d900120014000879d02ea003443f800325c21f540ad81d510123a9c02080e30dda02a4309400390fe05d43ce80d90efa42440cc89af15ae2b4c22c84550b52147c001400d802e006400d80d9086a2e8432385bd073e2ff45e8869103e6264450689bd034643c47dd86c502d6046a004c01717de005c006800b0002041c594800517fa2f9c3ce8dff171a1d3c5d986a1099e002400787c500f1003e00b8bb3212244ac0a384130111002600b8bfd0d421e746ff8b8d17a2002480b87c51a5a00ca005c017003200145fe8b5f001e2e84323800b16ee11fc74c400b802e2fbc00c8017000a2ff45d986a10002003c5d086470b7a2f9c3ce800b171a28b4267899f15de263c245833502fe067428891208017005c5f38001000a003c0598017086a2ff400580170032006c5e884351742191c3b386610916013c7bf400d802e00345f7400f802e2d7c002800117fa2f9c5f7879d1bfe2e340068b7708322e0c5d9400d802e00043ce8dff000a2ff45f3843500ca002e00b801900362ecc35085c3171a2f4400a8d74800b005c002800b001a004c5bb400d802e2fbc08080048017005c5f78001000a02940a240058036006400b8bb300021bf45fe8be70fc22d7c0028b77079610640058ba1007e015c0c88b29001a1f146e38e5f1eda288450f86590cb63724657893b0a2a2b34022882f14d1003600c801716be00145bb800b007e00043ce83cb00ae2e845d98bfd17ce1df46038525008a2e34927802102fe067434580be8017005c5fe8b5f000a2ddc20c8bb300022f9c0058dc71442287c6e48caf12762fbc00b801900360f2c37e87e10f3a06446ff8b29171a11dc417890b1c0a2b34189816700a9002e00c801700362ff45af800516ee10641e58bb300022f9c3e28bef0f3a06443bf877d1bfe2ca413f8525171a01743a784cf0916002404e86631616412c4b7896d127620b4105829880130bec5654005802e2fbc00b80090f8a0014000843517fa2f9c016801b0032005c5d98ba10b762f4414186511c3a00441ff8d2d0ece39dc5c64009800a00043ce877d0a4a03fc047805f023900160528001802e006400d8bfd17ce2f74378800b16ee00041cf8bb3001e170c35080231742191c0028b290e864b3c2868193001a00245108a1f1a5a32bc4c790ed08060fb419a827300c21b644bf81950a2e134430240098032006c00b864717661a842e18be709f2295431a869305ee25e45098a0d092625541f680090669001600c801b002e002c5bb802317ba2ecc5fe800f0d422e84323803f03fe2f9c6288b8d00020e7c378800520a641c404883dd07be288450f87930c3634b4249898f11d60fb405b8141004a047a002c01700322f740058bb317fa003c35080231742191c2e18001073e2ddc5f386f10f9e1f440148b0b0a16016c3d986290cba3a34475897f0e5a02340c98a1f0a2e29543248795000900a600c801717662ff400786a117ce2f740118ba10c8e31445c6800b16ee00fc01281fe8047005c007800100162f9c5f7801b002e2ecc5fe86a10b860e7c5bb8bdd0de21f840148b290e861434011802b20e2288450f8a251b920ea44c784771f7e1f0c3988fdb171a058c29c8071027603d420e8b0b037622e2015c0170fc22f74014802317662ff435085c316ee00bc015863b225603a414883c1077604d4209833721122952017c0d1033e44aa011c01717ba2ff45bb8b290a1a2ecc5e880190d4203e40114029802e2ecc5bb8bfd0fc204cc014816d225600ac8388a211b92136c5c680ab00a100ae00b8019006e4a845d985c30f9e1f44015825d0ea60f7c017402b8032006c326864b0b9a00aa01bc01717661a845098a0d1a5a321c151805121ba2e32015c01716162ecc2e1802a805f005c00c801b16162ecc139802b8a161b62014c0170032006c5d986a10b862f44056864107b203e4011841b0fa2457472f848d144a0f74570872e804700642e183d90c821a8405680232302267c4df8a1f202e45b42b490328047006400d8795118e16e42bf89bc801f005c000800b16ee003c009c01317dd007600c801b0cb2) (ReplayFast.packedGroup 4 0x1c00b800917ce1f1c2508b7709ca34ec1ef85cd00622eca001c0170032006c00380051742000c35e8be717fa1f1c270800b00122ddc5f7879100a62ca457b8301176616ec00680350c8e1a8483890531bd2287c51183df131e27d419a8561048d003600b80190036001c5bb830117fa2d7c18583cb0832371c32d801d1446289c47989f5114a091c222844900f628d2002c0030016005c25a860717de05fc0a480268007001c00b8be709c2002c001800500a62bda002c019002e2ff45e8800917422ddc00690f1141a285c64389c3000900360038017003600645f3800916ee13945d08bd10f8e002c37e878f17660a0c70e80f91442174c4ca8dc912c64acc35b4003800e006400b8bd117ce2ff43e3800b00122ddc0298b2915ee0c040018e751765000e00b8007003203345858b2917a22ddc5d98e1d144a289c4e188a50006213c508400b8002005c23a4009802e001c0058009171a2ff45f380a11765002e00b8bef0032000400b800708ea0024005877502b22e345fe8be701fe04445d98ccd17a2286c03b8ba10b76100434580630c66072c04180a28017000400c8007002e11d406b810900122e345fe8be7024a2ecc0358ccd17a1002600b8bef0002005c00c8007001a00245f38bfd0f8e11d421a807700a62e845948af70c8e)) (q (ReplayFast.packedGroup 3 0x2f9c5fe8003003d000600380190036005c5fe8be700122ddc0018b8d0e8e00042728ba10f8e2d7c18583cb0832371c32c865b1442287c2dc8d2d1b9224ec5d98e77099e1aa43558e430e6e1a3c16a828e8003005c5fe800116be2fbc00c8017000e000c5c6800b17ce2ecc6668bd10142019a000c019000e005c5f38bfd0f8e002c0048b77079610646e3803f144e229400280d31616003459480c7021e0002006c017000e3d845bb40018002031c061811702590016003801700322ff45f3800301ba2e32001c017000e002c0048b7717ce2ff43e380051742000c0298b2906023c844f889ef195e321c57b80190036) (ReplayFast.packedGroup 1 0xb8bef002e001c0028bd100022ff40018b8d00162f9c5d980a10069001600c8007002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464014 : (runProg 6 (evenMask 217) (s2464014,get4 s2464014 0) p2464014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  intro h44 h53 h58 h59 h64 h91 h122 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464014 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2890,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3840,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1523,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 Z301 71),(R (R Z3311 u124 124) u127 127),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1006,Z3954,Z1006,Z1006⟩,Z1661,Z2374⟩,⟨⟨(R Z522 u107 107),Z3500,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1181,Z4024,Z1181,Z1181⟩,Z1841,Z2547⟩,⟨⟨(R u70 Z674 70),Z3680,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1394,Z4104,Z1394,Z1394⟩,(R u71 Z1999 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z35,Z2909,Z35,Z35⟩,⟨Z880,Z3883,Z880,Z880⟩,Z1550,Z2299⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3335,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z3972,Z1057,Z1057⟩,Z1715,Z2394⟩,⟨⟨Z565,Z3559,Z565,Z565⟩,⟨Z1214,Z4041,Z1214,Z1214⟩,Z1883,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z709,Z3719,Z709,Z709⟩,⟨Z1429,(R Z4120 u124 124),Z1429,Z1429⟩,Z2035,Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3106 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z926 91),Z3914,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1595,Z2332⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3386,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1099 70),Z3990,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1745,Z2450⟩,⟨⟨(R Z601 u5 5),Z3596,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1283,(R Z4058 u53 53),Z1283,Z1283⟩,(R u6 Z1921 6),Z2650⟩,⟨⟨Z752,Z3760,Z752,Z752⟩,⟨(R (R Z1479 u89 89) u125 125),Z4136,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u57 Z2074 57),Z2804⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3205 u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z976,Z3935,Z976,Z976⟩,Z1629,Z2354⟩,⟨⟨Z459,Z3434,Z459,Z459⟩,⟨(R u71 Z1139 71),Z4007,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,Z2479⟩,⟨⟨(R u6 Z635 6),Z3633,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u123 (R u91 Z1357 91) 123),Z4088,(R u123 (R u91 Z1357 91) 123),(R u123 (R u91 Z1357 91) 123)⟩,(R u7 Z1962 7),Z2666⟩,⟨⟨Z787,Z3811,Z787,Z787⟩,⟨Z1499,(R Z4152 u127 127),Z1499,Z1499⟩,(R (R Z2143 u44 44) u58 58),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2895,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3866,Z854,Z854⟩,Z1529,Z2262⟩,⟨⟨(R u71 Z309 71),Z3317,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,(R Z3959 u107 107),Z1032,Z1032⟩,(R (R Z1687 u105 105) u113 113),Z2381⟩,⟨⟨Z530,Z3510,Z530,Z530⟩,⟨Z1190,Z4028,Z1190,Z1190⟩,Z1848,Z2557⟩,⟨⟨Z682,Z3690,Z682,Z682⟩,⟨(R u91 Z1402 91),(R Z4108 u53 53),(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u71 Z2004 71),Z2764⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2924 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3899,Z889,Z889⟩,Z1563,Z2304⟩,⟨⟨(R u1 Z370 1),Z3351,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z3976,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,Z2399⟩,⟨⟨Z574,Z3568,Z574,Z574⟩,⟨(R u57 Z1234 57),(R Z4045 u124 124),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1890,Z2595⟩,⟨⟨(R u71 Z721 71),Z3735,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1450,(R Z4124 u107 107),Z1450,Z1450⟩,Z2045,Z2786⟩⟩,⟨⟨⟨Z164,(R u57 Z3118 57),Z164,Z164⟩,⟨Z951,(R Z3919 u107 107),Z951,Z951⟩,(R Z1611 u64 64),Z2336⟩,⟨⟨Z433,Z3413,Z433,Z433⟩,⟨Z1105,Z3994,Z1105,Z1105⟩,Z1749,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z610,Z3611,Z610,Z610⟩,⟨(R Z1294 u58 58),(R Z4062 u127 127),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1935 70),Z2654⟩,⟨⟨Z761,Z3769,Z761,Z761⟩,⟨Z1483,Z4140,Z1483,Z1483⟩,(R u57 Z2081 57),Z2813⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3210 u122 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z3939,Z981,Z981⟩,Z1636,Z2359⟩,⟨⟨Z468,Z3445,Z468,Z468⟩,⟨(R u71 Z1150 71),Z4011,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1811,Z2484⟩,⟨⟨(R u6 Z644 6),Z3645,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u123 (R u91 Z1367 91) 123),(R Z4092 u107 107),(R u123 (R u91 Z1367 91) 123),(R u123 (R u91 Z1367 91) 123)⟩,(R u7 Z1971 7),Z2686⟩,⟨⟨Z792,Z3823,Z792,Z792⟩,⟨Z1509,(R Z4156 u115 115),Z1509,Z1509⟩,Z2161,Z2871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2899,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3875,Z863,Z863⟩,Z1533,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R u71 Z313 71),Z3321,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3964,Z1039,Z1039⟩,Z1696,Z2385⟩,⟨⟨(R Z549 u44 44),Z3519,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1198,Z4032,Z1198,Z1198⟩,Z1852,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3707,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u91 Z1407 91),(R Z4112 u127 127),(R u91 Z1407 91),(R u91 Z1407 91)⟩,Z2017,Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3904,Z896,Z896⟩,(R u91 Z1572 91),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3373,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z3980,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,Z2410⟩,⟨⟨Z578,Z3582,Z578,Z578⟩,⟨Z1270,Z4050,Z1270,Z1270⟩,(R Z1901 u69 69),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3743,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1454,(R Z4128 u107 107),Z1454,Z1454⟩,Z2054,Z2791⟩⟩,⟨⟨⟨Z190,(R (R Z3179 u58 58) u64 64),Z190,Z190⟩,⟨Z962,Z3926,Z962,Z962⟩,Z1616,Z2341⟩,⟨⟨Z442,Z3420,Z442,Z442⟩,⟨(R u7 Z1118 7),Z3998,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,Z2466⟩,⟨⟨Z618,Z3616,Z618,Z618⟩,⟨Z1312,(R Z4080 u107 107),Z1312,Z1312⟩,(R u70 Z1944 70),Z2658⟩,⟨⟨Z771,Z3780,Z771,Z771⟩,⟨Z1488,(R Z4144 u124 124),Z1488,Z1488⟩,Z2122,Z2824⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3233 u59 59) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z995,Z3944,Z995,Z995⟩,Z1640,Z2363⟩,⟨⟨Z478,Z3469,Z478,Z478⟩,⟨(R u71 Z1156 71),Z4015,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1823 u44 44),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z651 6),Z3654,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1386,(R Z4096 u115 115),Z1386,Z1386⟩,(R u7 Z1977 7),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R u1 Z804 1),Z3827,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1513,(R Z4160 u53 53),Z1513,Z1513⟩,(R (R Z2167 u105 105) u122 122),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2903,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3879,Z873,Z873⟩,Z1538,Z2280⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3327,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,(R Z3968 u115 115),Z1048,Z1048⟩,Z1704,Z2389⟩,⟨⟨(R Z553 u44 44),Z3545,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1207,Z4037,Z1207,Z1207⟩,(R (R Z1876 u5 5) u53 53),Z2580⟩,⟨⟨(R u7 Z701 7),Z3713,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1415,Z4116,Z1415,Z1415⟩,Z2025,(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z3908,Z911,Z911⟩,Z1589,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3380,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z3984,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1741,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z590,Z3589,Z590,Z590⟩,⟨Z1275,Z4054,Z1275,Z1275⟩,(R u6 Z1914 6),(R Z2620 u59 59)⟩,⟨⟨Z739,Z3756,Z739,Z739⟩,⟨Z1468,Z4132,Z1468,Z1468⟩,Z2063,Z2796⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3184 u58 58) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z969,Z3931,Z969,Z969⟩,Z1621,Z2346⟩,⟨⟨Z451,Z3427,Z451,Z451⟩,⟨(R u7 Z1126 7),Z4002,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1773,Z2470⟩,⟨⟨(R Z627 u69 69),Z3623,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4084 u115 115),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1950 70),Z2662⟩,⟨⟨Z778,Z3787,Z778,Z778⟩,⟨Z1493,(R Z4148 u53 53),Z1493,Z1493⟩,(R (R Z2138 u44 44) u58 58),(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3304,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z3948,Z1001,Z1001⟩,(R u1 Z1653 1),Z2368⟩,⟨⟨(R Z500 u27 27),Z3488,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1170,Z4020,Z1170,Z1170⟩,Z1828,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z667 70),Z3663,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1390,Z4100,Z1390,Z1390⟩,(R u71 Z1991 71),Z2736⟩,⟨⟨(R u1 Z811 1),Z3833,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1518,(R Z4164 u127 127),Z1518,Z1518⟩,Z2188,Z2886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2891,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z845,Z3841,Z845,Z845⟩,Z1525,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u71 Z302 71),(R (R Z3312 u124 124) u127 127),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1009,Z3955,Z1009,Z1009⟩,(R u65 Z1670 65),Z2377⟩,⟨⟨Z527,Z3501,Z527,Z527⟩,⟨Z1184,Z4025,Z1184,Z1184⟩,Z1842,Z2548⟩,⟨⟨(R u70 Z676 70),Z3684,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1395,Z4105,Z1395,Z1395⟩,(R u71 Z2000 71),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2910,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3884,Z882,Z882⟩,(R Z1555 u27 27),Z2300⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3337,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),(R Z3973 u124 124),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1716,Z2395⟩,⟨⟨Z566,Z3563,Z566,Z566⟩,⟨(R u57 Z1223 57),(R Z4042 u115 115),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1884,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3721,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1431,Z4121,Z1431,Z1431⟩,Z2038,Z2783⟩⟩,⟨⟨⟨Z141,(R u57 Z3111 57),Z141,Z141⟩,⟨(R u91 Z929 91),Z3916,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1599,Z2333⟩,⟨⟨Z421,Z3388,Z421,Z421⟩,⟨(R u70 Z1100 70),Z3991,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3602,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z4059,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1923 6),Z2651⟩,⟨⟨Z755,Z3762,Z755,Z755⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4137 u124 124),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u57 Z2076 57),Z2805⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3206 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z977,Z3936,Z977,Z977⟩,Z1630,Z2356⟩,⟨⟨Z460,Z3437,Z460,Z460⟩,⟨(R u71 Z1144 71),Z4008,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1800,Z2480⟩,⟨⟨(R u6 Z638 6),Z3635,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u123 (R u91 Z1358 91) 123),(R Z4089 u127 127),(R u123 (R u91 Z1358 91) 123),(R u123 (R u91 Z1358 91) 123)⟩,(R u7 Z1965 7),Z2667⟩,⟨⟨Z789,Z3816,Z789,Z789⟩,⟨Z1500,(R (R Z4153 u53 53) u115 115),Z1500,Z1500⟩,Z2154,Z2860⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3868,Z856,Z856⟩,Z1530,Z2264⟩,⟨⟨(R u71 Z310 71),Z3318,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,(R Z3960 u107 107),Z1034,Z1034⟩,Z1693,Z2382⟩,⟨⟨Z532,Z3512,Z532,Z532⟩,⟨Z1191,(R Z4029 u124 124),Z1191,Z1191⟩,Z1849,Z2560⟩,⟨⟨Z686,Z3691,Z686,Z686⟩,⟨(R u91 Z1403 91),Z4109,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2005,Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2925 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3900,Z892,Z892⟩,(R u91 Z1565 91),Z2306⟩,⟨⟨(R u1 Z373 1),Z3352,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),(R Z3977 u127 127),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,Z2401⟩,⟨⟨Z575,Z3569,Z575,Z575⟩,⟨(R u57 Z1235 57),Z4046,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1892,Z2597⟩,⟨⟨(R u71 Z723 71),Z3737,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1451,(R Z4125 u107 107),Z1451,Z1451⟩,Z2048,Z2787⟩⟩,⟨⟨⟨Z187,(R u57 Z3124 57),Z187,Z187⟩,⟨Z952,(R Z3920 u107 107),Z952,Z952⟩,(R Z1612 u64 64),Z2337⟩,⟨⟨Z434,Z3415,Z434,Z434⟩,⟨Z1110,(R Z3995 u107 107),Z1110,Z1110⟩,Z1751,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z612,Z3613,Z612,Z612⟩,⟨(R Z1295 u58 58),Z4077,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1938 70),Z2655⟩,⟨⟨Z763,Z3775,Z763,Z763⟩,⟨Z1485,(R Z4141 u115 115),Z1485,Z1485⟩,(R u57 Z2083 57),Z2814⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3227,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z3940,Z984,Z984⟩,Z1637,Z2360⟩,⟨⟨Z469,Z3446,Z469,Z469⟩,⟨(R u71 Z1152 71),Z4012,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1820 u44 44),Z2485⟩,⟨⟨(R u6 Z647 6),Z3651,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u123 (R u91 Z1368 91) 123),Z4093,(R u123 (R u91 Z1368 91) 123),(R u123 (R u91 Z1368 91) 123)⟩,(R u7 Z1973 7),Z2689⟩,⟨⟨(R u1 Z795 1),Z3824,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1510,(R (R Z4157 u115 115) u127 127),Z1510,Z1510⟩,(R (R Z2164 u105 105) u122 122),Z2872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2900,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3876,Z866,Z866⟩,Z1534,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3323,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3965,Z1041,Z1041⟩,Z1698,Z2386⟩,⟨⟨(R Z550 u44 44),Z3521,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1200,Z4034,Z1200,Z1200⟩,Z1857,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3708,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u91 Z1409 91),(R Z4113 u107 107),(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2019,Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3905,Z898,Z898⟩,(R Z1584 u127 127),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z382 1),Z3375,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1077 6),Z3981,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,Z2412⟩,⟨⟨Z579,Z3583,Z579,Z579⟩,⟨Z1271,Z4051,Z1271,Z1271⟩,Z1905,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3746,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1456,(R (R Z4129 u107 107) u124 124),Z1456,Z1456⟩,Z2059,Z2792⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3180 u58 58) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z964,(R Z3927 u115 115),Z964,Z964⟩,Z1617,Z2342⟩,⟨⟨Z443,Z3422,Z443,Z443⟩,⟨(R u7 Z1120 7),Z3999,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,Z2467⟩,⟨⟨Z619,Z3619,Z619,Z619⟩,⟨(R (R Z1317 u89 89) u122 122),Z4081,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1946 70),Z2659⟩,⟨⟨Z772,Z3783,Z772,Z772⟩,⟨Z1490,Z4145,Z1490,Z1490⟩,Z2124,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3234 u59 59) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z3945,Z998,Z998⟩,(R u1 Z1644 1),Z2365⟩,⟨⟨Z481,Z3470,Z481,Z481⟩,⟨Z1158,Z4016,Z1158,Z1158⟩,(R Z1824 u44 44),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z653 6),Z3656,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1387,(R Z4097 u53 53),Z1387,Z1387⟩,(R u7 Z1978 7),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u1 Z806 1),Z3828,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1514,(R (R Z4161 u53 53) u127 127),Z1514,Z1514⟩,(R (R Z2168 u105 105) u122 122),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2906,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3880,Z875,Z875⟩,Z1543,Z2283⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3328,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),(R Z3969 u53 53),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1705,Z2390⟩,⟨⟨Z554,Z3546,Z554,Z554⟩,⟨Z1210,(R Z4038 u107 107),Z1210,Z1210⟩,Z1879,Z2583⟩,⟨⟨(R u7 Z703 7),Z3715,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1418,(R Z4117 u115 115),Z1418,Z1418⟩,Z2028,(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z919 u27 27),Z3911,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1590,Z2329⟩,⟨⟨(R u65 Z396 65),Z3382,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z3987,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1742,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z593,Z3591,Z593,Z593⟩,⟨Z1277,Z4055,Z1277,Z1277⟩,(R u6 Z1915 6),Z2647⟩,⟨⟨Z745,Z3757,Z745,Z745⟩,⟨(R (R Z1476 u89 89) u125 125),Z4133,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2067 57),Z2797⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3198,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z973,Z3932,Z973,Z973⟩,Z1623,Z2348⟩,⟨⟨Z453,Z3428,Z453,Z453⟩,⟨(R u7 Z1127 7),(R Z4003 u115 115),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1796 u107 107) u115 115),Z2472⟩,⟨⟨(R Z628 u69 69),Z3625,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),(R Z4085 u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1951 70),Z2663⟩,⟨⟨Z781,Z3789,Z781,Z781⟩,⟨Z1494,Z4149,Z1494,Z1494⟩,(R (R Z2140 u44 44) u58 58),(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3305,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z3951,Z1002,Z1002⟩,(R u1 Z1655 1),Z2369⟩,⟨⟨(R u91 Z503 91),Z3489,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1172,Z4021,Z1172,Z1172⟩,Z1833,(R Z2511 u53 53)⟩,⟨⟨(R u70 Z668 70),Z3665,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1391,(R Z4101 u127 127),Z1391,Z1391⟩,(R u71 Z1993 71),Z2742⟩,⟨⟨(R u65 Z821 65),Z3835,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1519,(R Z4165 u124 124),Z1519,Z1519⟩,(R (R Z2191 u44 44) u59 59),Z2887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2892,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3854,Z847,Z847⟩,Z1526,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z303 71),(R (R Z3313 u124 124) u127 127),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1015,Z3956,Z1015,Z1015⟩,(R u65 Z1673 65),Z2379⟩,⟨⟨Z528,Z3505,Z528,Z528⟩,⟨Z1186,(R Z4026 u115 115),Z1186,Z1186⟩,Z1846,Z2553⟩,⟨⟨(R u70 Z677 70),Z3686,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1399 u27 27),Z4106,(R Z1399 u27 27),(R Z1399 u27 27)⟩,(R u71 Z2002 71),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2911,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3885,Z884,Z884⟩,(R u91 Z1561 91),Z2301⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3339,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),(R Z3974 u124 124),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1720,Z2396⟩,⟨⟨Z568,Z3564,Z568,Z568⟩,⟨(R u57 Z1225 57),(R Z4043 u53 53),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1886,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3722,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1434,(R Z4122 u127 127),Z1434,Z1434⟩,Z2042,Z2784⟩⟩,⟨⟨⟨Z161,(R u57 Z3112 57),Z161,Z161⟩,⟨(R u91 Z935 91),Z3917,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1609 u64 64),Z2334⟩,⟨⟨Z424,Z3390,Z424,Z424⟩,⟨(R u70 Z1102 70),Z3992,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1747,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z607,Z3606,Z607,Z607⟩,⟨(R Z1292 u58 58),(R Z4060 u124 124),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1924 6),Z2652⟩,⟨⟨Z758,Z3763,Z758,Z758⟩,⟨Z1481,Z4138,Z1481,Z1481⟩,(R u57 Z2078 57),Z2806⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3207 u122 122) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,(R Z3937 u127 127),Z978,Z978⟩,Z1634,Z2357⟩,⟨⟨Z463,Z3441,Z463,Z463⟩,⟨(R u71 Z1146 71),(R Z4009 u124 124),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1802,Z2482⟩,⟨⟨(R u6 Z641 6),Z3641,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1365 91),Z4090,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u7 Z1967 7),Z2670⟩,⟨⟨Z790,Z3817,Z790,Z790⟩,⟨Z1502,(R Z4154 u115 115),Z1502,Z1502⟩,Z2156,Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2897,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3873,Z858,Z858⟩,Z1531,Z2267⟩,⟨⟨(R u71 Z311 71),Z3319,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3961,Z1035,Z1035⟩,Z1694,Z2383⟩,⟨⟨Z533,Z3514,Z533,Z533⟩,⟨Z1194,Z4030,Z1194,Z1194⟩,Z1850,(R Z2562 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3696,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u91 Z1404 91),(R Z4110 u124 124),(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z2011,Z2766⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3902,Z894,Z894⟩,(R u91 Z1566 91),Z2311⟩,⟨⟨(R u1 Z376 1),Z3353,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),(R Z3978 u127 127),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,Z2404⟩,⟨⟨Z576,Z3570,Z576,Z576⟩,⟨(R Z1237 u27 27),(R Z4047 u127 127),(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1895,Z2600⟩,⟨⟨(R u71 Z726 71),Z3739,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1452,(R (R Z4126 u107 107) u115 115),Z1452,Z1452⟩,Z2049,Z2788⟩⟩,⟨⟨⟨Z188,Z3158,Z188,Z188⟩,⟨Z953,Z3924,Z953,Z953⟩,(R Z1613 u64 64),Z2339⟩,⟨⟨Z437,Z3417,Z437,Z437⟩,⟨(R u7 Z1113 7),(R Z3996 u107 107),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1752,Z2462⟩,⟨⟨Z613,Z3614,Z613,Z613⟩,⟨Z1306,Z4078,Z1306,Z1306⟩,(R u70 Z1940 70),Z2656⟩,⟨⟨Z766,Z3776,Z766,Z766⟩,⟨Z1486,(R Z4142 u53 53),Z1486,Z1486⟩,Z2086,Z2815⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3231,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,Z3942,Z989,Z989⟩,Z1638,Z2361⟩,⟨⟨Z472,Z3465,Z472,Z472⟩,⟨(R u71 Z1153 71),(R Z4013 u127 127),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1821 u44 44),Z2486⟩,⟨⟨(R u6 Z648 6),Z3652,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 (R Z1369 u89 89) 91),Z4094,(R u91 (R Z1369 u89 89) 91),(R u91 (R Z1369 u89 89) 91)⟩,(R u7 Z1974 7),Z2692⟩,⟨⟨(R u1 Z798 1),Z3825,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1511,(R Z4158 u53 53),Z1511,Z1511⟩,(R Z2165 u105 105),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2901,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3877,Z868,Z868⟩,Z1536,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨Z315,Z3324,Z315,Z315⟩,⟨Z1043,Z3966,Z1043,Z1043⟩,Z1699,Z2387⟩,⟨⟨(R Z551 u44 44),Z3522,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1202,Z4035,Z1202,Z1202⟩,Z1863,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3710,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1412,Z4114,Z1412,Z1412⟩,Z2022,Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3906,Z902,Z902⟩,Z1587,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z383 1),Z3376,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z3982,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1733,(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z580,Z3585,Z580,Z580⟩,⟨Z1272,Z4052,Z1272,Z1272⟩,(R u6 Z1909 6),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3749,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1457,(R Z4130 u107 107),Z1457,Z1457⟩,Z2060,Z2793⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3181 u58 58) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z965,(R Z3928 u115 115),Z965,Z965⟩,Z1618,Z2343⟩,⟨⟨Z448,Z3424,Z448,Z448⟩,⟨(R u7 Z1122 7),Z4000,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1768,Z2468⟩,⟨⟨Z622,Z3620,Z622,Z622⟩,⟨(R (R Z1318 u89 89) u122 122),Z4082,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1947 70),Z2660⟩,⟨⟨Z775,Z3784,Z775,Z775⟩,⟨Z1491,(R Z4146 u127 127),Z1491,Z1491⟩,Z2126,Z2835⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3236 u59 59) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z3946,Z999,Z999⟩,(R u1 Z1647 1),Z2366⟩,⟨⟨Z487,Z3472,Z487,Z487⟩,⟨Z1163,Z4018,Z1163,Z1163⟩,(R Z1825 u44 44),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z661 70),Z3658,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1388,Z4098,Z1388,Z1388⟩,Z1979,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨(R u1 Z808 1),Z3829,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1516,(R Z4162 u124 124),Z1516,Z1516⟩,(R Z2169 u122 122),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2907,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3881,Z876,Z876⟩,Z1544,Z2289⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3331,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),(R Z3970 u53 53),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1707,Z2392⟩,⟨⟨Z557,Z3550,Z557,Z557⟩,⟨Z1212,Z4039,Z1212,Z1212⟩,Z1880,Z2586⟩,⟨⟨(R u7 Z704 7),Z3716,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1427 u124 124),(R Z4118 u53 53),(R Z1427 u124 124),(R Z1427 u124 124)⟩,Z2033,Z2780⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z924 u27 27),Z3912,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1592,Z2330⟩,⟨⟨(R u65 Z399 65),Z3384,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z3988,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1743,Z2435⟩,⟨⟨Z596,Z3593,Z596,Z596⟩,⟨Z1280,Z4056,Z1280,Z1280⟩,(R u6 Z1918 6),Z2648⟩,⟨⟨Z746,Z3758,Z746,Z746⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4134 u115 115),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 Z2070 57),Z2802⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3199,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z974,(R Z3933 u124 124),Z974,Z974⟩,Z1627,Z2351⟩,⟨⟨Z454,Z3432,Z454,Z454⟩,⟨(R u7 Z1129 7),(R Z4004 u115 115),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1797 u107 107) u115 115),Z2473⟩,⟨⟨(R Z630 u69 69),Z3627,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u91 Z1354 91),Z4086,(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z1952,Z2664⟩,⟨⟨Z784,Z3791,Z784,Z784⟩,⟨Z1496,(R Z4150 u124 124),Z1496,Z1496⟩,(R (R Z2141 u44 44) u58 58),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3306,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z3952,Z1003,Z1003⟩,(R u1 Z1656 1),Z2371⟩,⟨⟨(R u91 Z506 91),Z3491,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1176,(R Z4022 u107 107),Z1176,Z1176⟩,Z1837,Z2541⟩,⟨⟨(R u70 Z670 70),Z3666,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1392,Z4102,Z1392,Z1392⟩,(R u71 Z1994 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3837,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1520,(R (R Z4166 u124 124) u127 127),Z1520,Z1520⟩,(R Z2192 u44 44),Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2893,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3861,Z849,Z849⟩,Z1528,Z2260⟩,⟨⟨(R u71 Z308 71),(R (R Z3315 u124 124) u127 127),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3957,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u65 Z1679 65),Z2380⟩,⟨⟨Z529,Z3509,Z529,Z529⟩,⟨Z1187,(R Z4027 u53 53),Z1187,Z1187⟩,Z1847,Z2554⟩,⟨⟨(R u70 Z679 70),Z3689,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1400 u27 27),(R Z4107 u115 115),(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u71 Z2003 71),Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2923 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3886,Z886,Z886⟩,Z1562,Z2302⟩,⟨⟨Z368,Z3341,Z368,Z368⟩,⟨(R u6 Z1067 6),Z3975,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1721,Z2398⟩,⟨⟨Z569,Z3566,Z569,Z569⟩,⟨(R u57 Z1226 57),Z4044,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1889,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3733,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1440,(R Z4123 u107 107),Z1440,Z1440⟩,Z2043,Z2785⟩⟩,⟨⟨⟨Z163,(R u57 Z3117 57),Z163,Z163⟩,⟨(R Z947 u115 115),Z3918,(R Z947 u115 115),(R Z947 u115 115)⟩,(R Z1610 u64 64),Z2335⟩,⟨⟨Z431,Z3412,Z431,Z431⟩,⟨(R u70 Z1103 70),Z3993,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1748,(R Z2459 u64 64)⟩,⟨⟨Z609,Z3610,Z609,Z609⟩,⟨(R Z1293 u58 58),Z4061,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1925 6),Z2653⟩,⟨⟨Z760,Z3767,Z760,Z760⟩,⟨Z1482,(R Z4139 u127 127),Z1482,Z1482⟩,(R u57 Z2080 57),Z2811⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3209 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z980,(R Z3938 u127 127),Z980,Z980⟩,Z1635,Z2358⟩,⟨⟨Z466,Z3443,Z466,Z466⟩,⟨(R u71 Z1148 71),(R Z4010 u124 124),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1805,Z2483⟩,⟨⟨(R u6 Z642 6),Z3642,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u123 (R u91 Z1366 91) 123),Z4091,(R u123 (R u91 Z1366 91) 123),(R u123 (R u91 Z1366 91) 123)⟩,(R u7 Z1968 7),Z2685⟩,⟨⟨Z791,Z3818,Z791,Z791⟩,⟨Z1508,(R (R Z4155 u115 115) u124 124),Z1508,Z1508⟩,Z2158,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2898,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3874,Z860,Z860⟩,Z1532,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R u71 Z312 71),Z3320,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3963,Z1037,Z1037⟩,Z1695,Z2384⟩,⟨⟨Z535,Z3517,Z535,Z535⟩,⟨Z1196,(R Z4031 u127 127),Z1196,Z1196⟩,Z1851,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3697,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u91 Z1406 91),Z4111,(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z2016,Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3903,Z895,Z895⟩,(R u91 Z1571 91),Z2317⟩,⟨⟨(R u1 Z377 1),Z3372,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z3979,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,Z2406⟩,⟨⟨Z577,Z3581,Z577,Z577⟩,⟨Z1269,Z4049,Z1269,Z1269⟩,(R Z1900 u69 69),Z2606⟩,⟨⟨(R u71 Z727 71),Z3742,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1453,(R (R Z4127 u53 53) u107 107),Z1453,Z1453⟩,Z2051,Z2790⟩⟩,⟨⟨⟨Z189,Z3178,Z189,Z189⟩,⟨Z956,Z3925,Z956,Z956⟩,Z1615,Z2340⟩,⟨⟨Z440,Z3418,Z440,Z440⟩,⟨(R u7 Z1116 7),Z3997,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1754,Z2464⟩,⟨⟨Z616,Z3615,Z616,Z616⟩,⟨Z1307,Z4079,Z1307,Z1307⟩,(R u70 Z1941 70),Z2657⟩,⟨⟨Z768,Z3778,Z768,Z768⟩,⟨Z1487,Z4143,Z1487,Z1487⟩,Z2117,Z2823⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3232 u59 59) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z3943,Z990,Z990⟩,Z1639,Z2362⟩,⟨⟨Z474,Z3467,Z474,Z474⟩,⟨(R u71 Z1155 71),(R Z4014 u127 127),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1822,Z2487⟩,⟨⟨(R u6 Z650 6),Z3653,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1375,Z4095,Z1375,Z1375⟩,(R u7 Z1976 7),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R u1 Z802 1),Z3826,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1512,(R (R Z4159 u53 53) u124 124),Z1512,Z1512⟩,(R (R Z2166 u105 105) u122 122),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2902,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3878,Z872,Z872⟩,Z1537,Z2276⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3325,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,(R Z3967 u115 115),Z1045,Z1045⟩,Z1701,Z2388⟩,⟨⟨(R Z552 u44 44),Z3524,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1204,Z4036,Z1204,Z1204⟩,(R (R Z1875 u5 5) u53 53),Z2579⟩,⟨⟨(R u7 Z700 7),Z3712,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1413,Z4115,Z1413,Z1413⟩,Z2023,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3907,Z905,Z905⟩,Z1588,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3378,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),Z3983,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1736,(R (R Z2431 u107 107) u127 127)⟩,⟨⟨Z583,Z3586,Z583,Z583⟩,⟨Z1274,(R Z4053 u107 107),Z1274,Z1274⟩,(R u6 Z1912 6),(R Z2619 u59 59)⟩,⟨⟨Z735,Z3752,Z735,Z735⟩,⟨Z1462,(R (R Z4131 u107 107) u127 127),Z1462,Z1462⟩,Z2061,Z2794⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3183 u58 58),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z966,(R Z3930 u53 53),Z966,Z966⟩,Z1620,Z2345⟩,⟨⟨Z450,Z3425,Z450,Z450⟩,⟨(R u7 Z1124 7),Z4001,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1769,Z2469⟩,⟨⟨Z625,Z3621,Z625,Z625⟩,⟨(R (R Z1319 u89 89) u122 122),Z4083,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1949 70),Z2661⟩,⟨⟨Z777,Z3786,Z777,Z777⟩,⟨Z1492,(R Z4147 u115 115),Z1492,Z1492⟩,Z2135,Z2836⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3237 u59 59),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1000,Z3947,Z1000,Z1000⟩,(R u1 Z1650 1),Z2367⟩,⟨⟨(R Z495 u27 27),Z3473,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1168,Z4019,Z1168,Z1168⟩,Z1827,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z664 70),Z3661,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1389,(R Z4099 u124 124),Z1389,Z1389⟩,(R u71 Z1988 71),Z2729⟩,⟨⟨(R u1 Z809 1),Z3830,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1517,Z4163,Z1517,Z1517⟩,Z2181,(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3882,Z878,Z878⟩,Z1549,Z2297⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3333,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z3971,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1710,Z2393⟩,⟨⟨Z564,Z3557,Z564,Z564⟩,⟨Z1213,Z4040,Z1213,Z1213⟩,Z1881,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3718,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1428,Z4119,Z1428,Z1428⟩,Z2034,Z2781⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z3913,Z925,Z925⟩,Z1593,Z2331⟩,⟨⟨(R u65 Z405 65),Z3385,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z3989,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1744,Z2437⟩,⟨⟨Z599,Z3595,Z599,Z599⟩,⟨Z1281,(R Z4057 u115 115),Z1281,Z1281⟩,(R u6 Z1920 6),Z2649⟩,⟨⟨Z749,Z3759,Z749,Z749⟩,⟨(R Z1478 u125 125),(R Z4135 u53 53),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2072 57),Z2803⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3200,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z975,(R Z3934 u124 124),Z975,Z975⟩,Z1628,Z2353⟩,⟨⟨Z457,Z3433,Z457,Z457⟩,⟨(R u7 Z1130 7),(R Z4006 u53 53),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1798 u107 107) u115 115),Z2476⟩,⟨⟨Z633,Z3632,Z633,Z633⟩,⟨(R u123 (R u91 Z1355 91) 123),(R Z4087 u124 124),(R u123 (R u91 Z1355 91) 123),(R u123 (R u91 Z1355 91) 123)⟩,Z1958,Z2665⟩,⟨⟨Z786,Z3793,Z786,Z786⟩,⟨Z1497,Z4151,Z1497,Z1497⟩,(R Z2142 u58 58),(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3310,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3953,Z1004,Z1004⟩,(R u1 Z1659 1),Z2372⟩,⟨⟨(R u91 Z512 91),Z3495,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1178,Z4023,Z1178,Z1178⟩,Z1839,Z2544⟩,⟨⟨(R u70 Z673 70),Z3670,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1393,(R Z4103 u107 107),Z1393,Z1393⟩,(R u71 Z1997 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3839,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1522,(R Z4167 u127 127),Z1522,Z1522⟩,(R (R Z2193 u44 44) u59 59),Z2889⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464014 ok2464014)
