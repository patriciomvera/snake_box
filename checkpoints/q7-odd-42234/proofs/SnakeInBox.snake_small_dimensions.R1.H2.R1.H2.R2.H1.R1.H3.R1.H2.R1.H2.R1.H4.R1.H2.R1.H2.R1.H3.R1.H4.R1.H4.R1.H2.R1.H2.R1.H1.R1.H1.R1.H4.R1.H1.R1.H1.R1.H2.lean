import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2312411 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68727060930637) (lf 155653) (lf 155653)) (node (lf 123705863938201) (lf 14630838362) (lf 123705863938201) (lf 123705863938201)) (lf 279255615845777434) (lf 62128917192777)) (node (node (lf 385041) (lf 69826371108926) (lf 385041) (lf 385041)) (node (lf 26940786663461) (lf 10201530392) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309487) (lf 66526426767385)) (node (node (lf 84023517438318590189256710) (lf 3162407) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12684992677) (lf 131954281152576) (lf 12684992677) (lf 12684992677)) (lf 13758963909) (lf 69825364418639)) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538661720085) (lf 1663051) (lf 59930162520133))) (node (node (node (lf 1597603) (lf 69826572574767) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 17046757502) (lf 11208532131) (lf 11208532131)) (lf 68723570860077) (lf 8855446076609906933904)) (node (node (lf 1695919) (lf 141303352131776) (lf 1695919) (lf 1695919)) (node (lf 128104447402121) (lf 11275305000) (lf 128104447402121) (lf 128104447402121)) (lf 292768064666533936) (lf 52232909905947)) (node (node (lf 7896026205551422750854) (lf 3178813) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879702695) (lf 14362116182) (lf 11879702695) (lf 11879702695)) (lf 127007083520195) (lf 140202699612319)) (node (node (lf 14832345243) (lf 12214902838) (lf 14832345243) (lf 14832345243)) (lf 279253416822489110) (lf 1053955576194228418) (lf 495453140528414758))) (node (node (node (lf 1122439) (lf 508967238012370992) (lf 1122439) (lf 1122439)) (node (lf 92370051022980) (lf 14362484822) (lf 92370051022980) (lf 92370051022980)) (lf 103916332482716) (lf 1613973)) (node (node (lf 1812127763) (lf 3178765) (lf 1812127763) (lf 1812127763)) (node (lf 96218878664867) (lf 102266795671606) (lf 96218878664867) (lf 96218878664867)) (lf 141300197695665) (lf 68725987057755)) (node (node (lf 101715094462613) (lf 3211591) (lf 101715094462613) (lf 101715094462613)) (node (lf 91882494649641645491191824) (lf 126458870415456) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 40136939708425) (lf 53332555735073)) (node (node (lf 4228112407) (lf 15436128358) (lf 4228112407) (lf 4228112407)) (lf 35737953558553) (lf 14027432133) (lf 62129454243913))) (node (node (node (lf 237573) (lf 811091) (lf 237573) (lf 237573)) (node (lf 96218610196643) (lf 1187964) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705567) (lf 122609976533143)) (node (node (lf 86321931657363) (lf 3162391) (lf 86321931657363) (lf 86321931657363)) (node (lf 3020251173) (lf 119859250413626) (lf 3020251173) (lf 3020251173)) (lf 6644359235) (lf 1008927827197264028)) (node (node (lf 50031738740763) (lf 3244381) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421747) (lf 139653412798566) (lf 3691421747) (lf 3691421747)) (lf 114912455614601) (lf 123709622460577)) (node (node (lf 53328528793625) (lf 10201653272) (lf 53328528793625) (lf 53328528793625)) (lf 106115288719513) (lf 7449862223) (lf 128108608430249)))) (node (node (node (node (lf 286739) (lf 13429734148748914294828) (lf 286739) (lf 286739)) (node (lf 8264866511433774596240) (lf 1106020) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911211163) (lf 114912858317001)) (node (node (lf 385055) (lf 140754602934462) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 100066832859176) (lf 26940786647049) (lf 26940786647049)) (lf 140200551866527) (lf 123709622509769)) (node (node (lf 118207768879251) (lf 3326247) (lf 118207768879251) (lf 118207768879251)) (node (lf 1433647) (lf 117661166649416) (lf 1433647) (lf 1433647)) (lf 56629748359235) (lf 123710025195727)) (node (node (lf 1946378261) (lf 1106053) (lf 1946378261) (lf 1946378261)) (lf 270245118056103956) (lf 1486237360290627659) (lf 59930162274341))) (node (node (node (lf 172037) (lf 13503521126143398363182) (lf 172037) (lf 172037)) (node (lf 1351717) (lf 11275477032) (lf 1351717) (lf 1351717)) (lf 68723839311925) (lf 5839151123)) (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (node (lf 128105521225897) (lf 12885426228) (lf 128105521225897) (lf 128105521225897)) (lf 106115691421873) (lf 414381199000682522)) (node (node (lf 18143619768329) (lf 3162431) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819226791) (lf 14362280022) (lf 12819226791) (lf 12819226791)) (lf 118211393151171) (lf 8265145767599913156766)) (node (node (lf 12684861589) (lf 12885991488) (lf 12684861589) (lf 12684861589)) (lf 105015642742935) (lf 6241755211) (lf 15571148998))) (node (node (node (lf 1122313) (lf 141303419347153) (lf 1122313) (lf 1122313)) (node (lf 30239321546787) (lf 15033573472) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244527) (lf 52232641470535)) (node (node (lf 5570256915) (lf 3293453) (lf 5570256915) (lf 5570256915)) (node (lf 129204227498147) (lf 119858981978166) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545776) (lf 68725987057741)) (node (node (lf 119309428007063) (lf 3195211) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030849709) (lf 15033401440) (lf 132503030849709) (lf 132503030849709)) (lf 48933703852041) (lf 436900846807679008)) (node (node (lf 10805829783) (lf 16107217008) (lf 10805829783) (lf 10805829783)) (lf 35737953542185) (lf 15906480325) (lf 66528037642341))) (node (node (node (lf 9887797121271134814212) (lf 66527500640313) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338443943) (lf 10200973336) (lf 127005338443943) (lf 127005338443943)) (lf 96114251527134608856825886) (lf 999917878962077846)) (node (node (lf 702645114753925252) (lf 3162395) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4094042157) (lf 15704997946) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 69825498701915)) (node (node (lf 10404369013426501156891) (lf 3342687) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3959873587) (lf 17047568510) (lf 3959873587) (lf 3959873587)) (lf 128107132035269) (lf 9445746397716005191840)) (node (node (lf 53330676293661) (lf 1105972) (lf 53330676293661) (lf 53330676293661)) (lf 105565532897432) (lf 14966989007) (lf 128108541313192)))) (node (node (node (node (lf 1204357) (lf 131957302051020) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 1917063) (lf 2617548835) (lf 2617548835)) (lf 103366643761306) (lf 132506252353743)) (node (node (lf 1302673) (lf 141304358904033) (lf 1302673) (lf 1302673)) (node (lf 3837174995301750325256) (lf 117659019165736) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9371810785588751483038) (lf 15101272217)) (node (node (lf 100615985488019) (lf 3309867) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449485359) (lf 126457259802696) (lf 7449485359) (lf 7449485359)) (lf 56630151012419) (lf 140202833862871)) (node (node (lf 4093911069) (lf 1187973) (lf 4093911069) (lf 4093911069)) (lf 34638441930775) (lf 120410282221763) (lf 486444291670442020))) (node (node (node (lf 1220741) (lf 62129856946281) (lf 1220741) (lf 1220741)) (node (lf 29140078370853) (lf 12215001142) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 14832836805)) (node (node (lf 1319057) (lf 3293443) (lf 1319057) (lf 1319057)) (node (lf 8560081976655523119240) (lf 15033172020) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691323553) (lf 121510733373595)) (node (node (lf 18143619751945) (lf 3309887) (lf 18143619751945) (lf 18143619751945)) (node (lf 62125695688745) (lf 14630551642) (lf 62125695688745) (lf 62125695688745)) (lf 7896134315035445444742) (lf 9371950412022486253726)) (node (node (lf 1302559) (lf 14362386518) (lf 1302559) (lf 1302559)) (lf 855785096552431766) (lf 7315529805) (lf 127558852591782))) (node (node (node (lf 79791760605864921497911300) (lf 141303419314353) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540153895) (lf 15436226662) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211743) (lf 423386749323591750)) (node (node (lf 10403111059) (lf 3244303) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 15704965174) (lf 129205167055019) (lf 129205167055019)) (lf 9445602263833815416992) (lf 12839492374438441746460)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751766697) (lf 16107044964) (lf 106114751766697) (lf 106114751766697)) (lf 3837319124235667931144) (lf 141302345490649)) (node (node (lf 12819095707) (lf 1089660) (lf 12819095707) (lf 12819095707)) (lf 66524279119913) (lf 5436465227) (lf 66527500738601))) (node (node (node (lf 1286277) (lf 8389361724) (lf 1286277) (lf 1286277)) (node (lf 127005875298467) (lf 109961363914776) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405487) (lf 66526963769431)) (node (node (lf 30238650343447) (lf 3178785) (lf 30238650343447) (lf 30238650343447)) (node (lf 7315365933) (lf 139650460008506) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 53332690001951)) (node (node (lf 102814874558611) (lf 3342701) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840787) (lf 1015928) (lf 3959840787) (lf 3959840787)) (lf 128107668971721) (lf 6913040483)) (node (node (lf 87046201075363972919820304) (lf 12483354682) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 34638710399019) (lf 999913480378728646) (lf 15839617194)))) (node (node (node (node (lf 1335431) (lf 69826572574823) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 1106040) (lf 2886000675) (lf 2886000675)) (lf 68723839311931) (lf 132506252353737)) (node (node (lf 1433735) (lf 141304291786976) (lf 1433735) (lf 1433735)) (node (lf 101716705222823) (lf 126455112319016) (lf 101716705222823) (lf 101716705222823)) (lf 35738356260913) (lf 1794139)) (node (node (lf 6715326495144419672198) (lf 3309873) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228243495) (lf 13422788680) (lf 4228243495) (lf 4228243495)) (lf 98531217785703672605851654) (lf 122610245099727)) (node (node (lf 6241624093) (lf 11275378728) (lf 6241624093) (lf 6241624093)) (lf 279253966913945638) (lf 129206509461699) (lf 61029808365639))) (node (node (node (lf 73735) (lf 62129856716849) (lf 73735) (lf 73735)) (node (lf 88253503491431971867082756) (lf 12886089792) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187741) (lf 1777813)) (node (node (lf 1543675923) (lf 3211529) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 16107044916) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 120960977551514)) (node (node (lf 3246879176145877778440) (lf 3227973) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 62126769446957) (lf 14630715482) (lf 62126769446957) (lf 62126769446957)) (lf 8486466157489704943750) (lf 53332690051105)) (node (node (lf 6375612447) (lf 15033475168) (lf 6375612447) (lf 6375612447)) (lf 31339772813353) (lf 14027432139) (lf 66527500755045))) (node (node (node (lf 7379454313395251101828) (lf 1085497268139327664) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88858040197222780681601030) (lf 16107315312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148527) (lf 423386199232135190)) (node (node (lf 29139004497941) (lf 3178773) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944578930204834) (lf 139650191573046) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5570601027) (lf 14832853197)) (node (node (lf 7969822190145161576584) (lf 3277139) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 7084346957107568115856) (lf 15705358438) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128106595147973) (lf 141302345490593)) (node (node (lf 14966841503) (lf 1187847) (lf 14966841503) (lf 14966841503)) (lf 66524816023577) (lf 5302214727) (lf 62129453998121))) (node (node (node (lf 1679517) (lf 69826438225983) (lf 1679517) (lf 1679517)) (node (lf 8486322021408760414342) (lf 10201366552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691372703) (lf 66526426882073)) (node (node (lf 47830836371475) (lf 3178789) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906218155) (lf 123158187999296) (lf 15906218155) (lf 15906218155)) (lf 11953832472922519257092) (lf 69825364451415)) (node (node (lf 120407194820755) (lf 3309935) (lf 120407194820755) (lf 120407194820755)) (lf 33538661834789) (lf 8560226109437932765320) (lf 6913024035)) (node (node (lf 106113677910169) (lf 13422878792) (lf 106113677910169) (lf 106113677910169)) (lf 279256166205636650) (lf 62128917192783) (lf 1941613))))) (node (node (node (node (node (lf 286725) (lf 68727060930605) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 15033171975) (lf 123708011454621) (lf 123708011454621)) (lf 105016045559979) (lf 101553310987325458780586000)) (node (node (lf 647185) (lf 141304358756543) (lf 647185) (lf 647185)) (node (lf 22542605918217) (lf 10201563160) (lf 22542605918217) (lf 22542605918217)) (lf 105015911309471) (lf 15101272279)) (node (node (lf 84023517546408279781031942) (lf 3211559) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15906218149) (lf 12885884992) (lf 15906218149) (lf 15906218149)) (lf 918844288368394372) (lf 69825364418591)) (node (node (lf 981886983952629915) (lf 57349) (lf 981886983952629915) (lf 981886983952629915)) (lf 270246767524986916) (lf 50032947060803) (lf 59930162520101))) (node (node (node (lf 873787397950718084) (lf 69826438291535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476967587) (lf 10200743953) (lf 11476967587) (lf 11476967587)) (lf 68723570860061) (lf 8855446076609772716176)) (node (node (lf 927837191354318982) (lf 3162371) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160357) (lf 139649252048936) (lf 128105521160357) (lf 128105521160357)) (lf 292768064666533920) (lf 423388948615282762)) (node (node (lf 1253401) (lf 3195197) (lf 1253401) (lf 1253401)) (node (lf 12819243183) (lf 126458199326806) (lf 12819243183) (lf 12819243183)) (lf 118211393167559) (lf 140202699579599)) (node (node (lf 10805813397) (lf 12482723845) (lf 10805813397) (lf 10805813397)) (lf 105015777091751) (lf 1053962173263995074) (lf 468430992672604198))) (node (node (node (lf 1237127) (lf 508966138500743216) (lf 1237127) (lf 1237127)) (node (lf 94569074278532) (lf 14630469649) (lf 94569074278532) (lf 94569074278532)) (lf 105565801250972) (lf 120960776175764)) (node (node (lf 3422740499) (lf 3195149) (lf 3422740499) (lf 3422740499)) (node (lf 102816082665643) (lf 105565330604086) (lf 102816082665643) (lf 102816082665643)) (lf 141300197695649) (lf 53332555816989)) (node (node (lf 88520954929289) (lf 3227975) (lf 88520954929289) (lf 88520954929289)) (node (lf 91882494649641645356941328) (lf 15705309280) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 44535120453641) (lf 436900847076180048)) (node (node (lf 6375596055) (lf 1916933) (lf 6375596055) (lf 6375596055)) (lf 66524816023607) (lf 14832771277) (lf 66527500755017))) (node (node (node (lf 368669) (lf 811059) (lf 368669) (lf 368669)) (node (lf 100616656707747) (lf 17046683665) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672815) (lf 122060287959238)) (node (node (lf 10268876947) (lf 3211543) (lf 10268876947) (lf 10268876947)) (node (lf 4094009387) (lf 123157785346106) (lf 4094009387) (lf 4094009387)) (lf 5570650179) (lf 1826911)) (node (node (lf 50031738707987) (lf 3277149) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959857203) (lf 16108044400) (lf 3959857203) (lf 3959857203)) (lf 128107668906183) (lf 141302345441441)) (node (node (lf 53330676293663) (lf 11274616839) (lf 53330676293663) (lf 53330676293663)) (lf 101717107875993) (lf 4058707078566841499718) (lf 132506789159081)))) (node (node (node (node (lf 548883) (lf 13429788193594314162220) (lf 548883) (lf 548883)) (node (lf 8265006124671624773776) (lf 15435874311) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 104466222637226) (lf 123709085573325)) (node (node (lf 647199) (lf 140754602934462) (lf 647199) (lf 647199)) (node (lf 2066251531580122365960) (lf 102265856147496) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 140200551833775) (lf 123709622509721)) (node (node (lf 100615985504407) (lf 3162411) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288719403) (lf 119860189937736) (lf 3288719403) (lf 3288719403)) (lf 47834058006599) (lf 140202833862875)) (node (node (lf 4093878299) (lf 139269) (lf 4093878299) (lf 4093878299)) (lf 270246767524872212) (lf 113813212455107) (lf 486445941139456068))) (node (node (node (lf 303109) (lf 13503584177088541343790) (lf 303109) (lf 303109)) (node (lf 29139809902627) (lf 426001) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311917) (lf 6107586627)) (node (node (lf 401425) (lf 3227907) (lf 401425) (lf 401425)) (node (lf 128104984289417) (lf 13422362676) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744829) (lf 423388398255423514)) (node (node (lf 31337759301641) (lf 3211583) (lf 31337759301641) (lf 31337759301641)) (node (lf 855780697969082534) (lf 14362312790) (lf 855780697969082534) (lf 855780697969082534)) (lf 127007486173379) (lf 9371954918371161194654)) (node (node (lf 14832345237) (lf 13422362629) (lf 14832345237) (lf 14832345237)) (lf 104465954168998) (lf 7315497035) (lf 15571148966))) (node (node (node (lf 40134926082057) (lf 141303419347121) (lf 40134926082057) (lf 40134926082057)) (node (lf 56627600613411) (lf 819217) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244511) (lf 52232641470487)) (node (node (lf 3025491222364862709779) (lf 3326221) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167038635) (lf 123157516910646) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545760) (lf 68725987057693)) (node (node (lf 88520954912905) (lf 3260747) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783081) (lf 139653010145376) (lf 106114751783081) (lf 106114751783081)) (lf 3837319128084159971396) (lf 436899747296051232)) (node (node (lf 12819112095) (lf 983045) (lf 12819112095) (lf 12819112095)) (lf 35737953542169) (lf 15906611405) (lf 62129454227529))) (node (node (node (lf 1286289) (lf 68726792364093) (lf 1286289) (lf 1286289)) (node (lf 127005875314855) (lf 100065759117336) (lf 127005875314855) (lf 127005875314855)) (lf 96114251527134608588390430) (lf 122060220711062)) (node (node (lf 1237015) (lf 3195163) (lf 1237015) (lf 1237015)) (node (lf 7315267629) (lf 131953878499386) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 53332690034719)) (node (node (lf 87421711769747) (lf 3228003) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691405347) (lf 16107110512) (lf 3691405347) (lf 3691405347)) (lf 114912455598217) (lf 9445746397716005126304)) (node (node (lf 53330676293657) (lf 12214255623) (lf 53330676293657) (lf 53330676293657)) (lf 101717040758936) (lf 13893198023) (lf 131957033337000)))) (node (node (node (node (lf 1335429) (lf 131957302050988) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 16107044871) (lf 2885984291) (lf 2885984291)) (lf 104466155389082) (lf 123709085556937)) (node (node (lf 1433745) (lf 141304358904001) (lf 1433745) (lf 1433745)) (node (lf 3837174995301750308872) (lf 119858042454056) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9371810785588483047582) (lf 14564270233)) (node (node (lf 118208171532435) (lf 3178801) (lf 118208171532435) (lf 118208171532435)) (node (lf 3154468903) (lf 15705112648) (lf 3154468903) (lf 3154468903)) (lf 56630687883331) (lf 123710025162911)) (node (node (lf 6241394717) (lf 10200743941) (lf 6241394717) (lf 6241394717)) (lf 34638307680279) (lf 129206375243971) (lf 486445941139210276))) (node (node (node (lf 1351813) (lf 62129856946257) (lf 1351813) (lf 1351813)) (node (lf 55528357437477) (lf 12482723857) (lf 55528357437477) (lf 55528357437477)) (lf 95507501207548606221221916) (lf 1810649)) (node (node (lf 1450129) (lf 3326211) (lf 1450129) (lf 1450129)) (node (lf 8560118005452542083208) (lf 819252) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744817) (lf 122610245001371)) (node (node (lf 31338296188937) (lf 3350935) (lf 31338296188937) (lf 31338296188937)) (node (lf 62126769446959) (lf 126458467762266) (lf 62126769446959) (lf 62126769446959)) (lf 8486430125394151096454) (lf 1843297)) (node (node (lf 2214846491) (lf 14630469637) (lf 2214846491) (lf 2214846491)) (lf 104465886920854) (lf 6241755205) (lf 15503769766))) (node (node (node (lf 110512261243017) (lf 141303419117745) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003266595) (lf 1916945) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956087) (lf 423386749323591702)) (node (node (lf 84672462880915) (lf 3260687) (lf 84672462880915) (lf 84672462880915)) (node (lf 129205167022243) (lf 131953610063926) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 15101305051)) (node (node (lf 7969714099905612644488) (lf 3342673) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030833321) (lf 983140) (lf 132503030833321) (lf 132503030833321)) (lf 3837319128084159971336) (lf 123710025179297)) (node (node (lf 14966579355) (lf 17046683653) (lf 14966579355) (lf 14966579355)) (lf 66524279119897) (lf 5436465223) (lf 57731139051561))) (node (node (node (lf 1417349) (lf 68726725247036) (lf 1417349) (lf 1417349)) (node (lf 127005875364007) (lf 117657945423896) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405471) (lf 53332287348761)) (node (node (lf 47830836387863) (lf 3211553) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686315) (lf 109964048269376) (lf 11879686315) (lf 11879686315)) (lf 55530236715075) (lf 69825498701903)) (node (node (lf 120407060603027) (lf 3162479) (lf 120407060603027) (lf 120407060603027)) (node (lf 92484965266054652776169490) (lf 17046683768) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 119311039013001) (lf 6778806339)) (node (node (lf 88521357631641) (lf 12885426183) (lf 88521357631641) (lf 88521357631641)) (lf 34638710399003) (lf 1712209) (lf 129758144315562)))) (node (node (node (node (lf 1597575) (lf 62129856897103) (lf 1597575) (lf 1597575)) (node (lf 3422871587) (lf 1015815) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 8265082710607389065360)) (node (node (lf 1695879) (lf 141304291786944) (lf 1695879) (lf 1695879)) (node (lf 97318121824393) (lf 15704850472) (lf 97318121824393) (lf 97318121824393)) (lf 35738356260897) (lf 52233044189267)) (node (node (lf 7895918115861830975622) (lf 3309875) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7449468967) (lf 139651399532616) (lf 7449468967) (lf 7449468967)) (lf 98531217821735768159698950) (lf 140202699612375)) (node (node (lf 10805813403) (lf 425989) (lf 10805813403) (lf 10805813403)) (lf 279253966913945622) (lf 129207314800843) (lf 56631493189671))) (node (node (node (lf 188423) (lf 508967238281003088) (lf 188423) (lf 188423)) (node (lf 88255274378863047984037892) (lf 13422362641) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 864795044787617948) (lf 1810629)) (node (node (lf 1812111379) (lf 3227913) (lf 1812111379) (lf 1812111379)) (node (lf 25841543503907) (lf 983092) (lf 25841543503907) (lf 25841543503907)) (lf 106115557105825) (lf 122060489179290)) (node (node (lf 3246879176145877762056) (lf 3260741) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 62126769446953) (lf 14630748250) (lf 62126769446953) (lf 62126769446953)) (lf 1646665) (lf 53332689952801)) (node (node (lf 2080595991) (lf 819205) (lf 2080595991) (lf 2080595991)) (lf 31339772813337) (lf 13758980293) (lf 57731273498697))) (node (node (node (lf 237585) (lf 1153054011597390000) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 983057) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 34638576148511) (lf 122610110881991)) (node (node (lf 10182728842672787832836) (lf 3195157) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1053944579064422562) (lf 105565599039546) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644342851) (lf 14832853149)) (node (node (lf 7969822190145161560200) (lf 3342675) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8855234388183685070992) (lf 131956831289446) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 110514274869385) (lf 123709890961617)) (node (node (lf 8191210140627843104918) (lf 1105937) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279021593) (lf 7449731147) (lf 66527500509225))) (node (node (node (lf 1679533) (lf 8523726942) (lf 1679533) (lf 1679533)) (node (lf 8486322024707362447494) (lf 126454038577176) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200686117047) (lf 66526963769417)) (node (node (lf 47832446984211) (lf 3195173) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686309) (lf 12885721152) (lf 11879686309) (lf 11879686309)) (lf 11953940561512599404548) (lf 52232909938719)) (node (node (lf 120409073901723) (lf 3342703) (lf 120409073901723) (lf 120409073901723)) (lf 29140480991253) (lf 8560262138234951729288) (lf 13060754226330580041762)) (node (node (lf 123705863954585) (lf 14362001415) (lf 123705863954585) (lf 123705863954585)) (lf 279256166205636634) (lf 53331750395977) (lf 68727060930661))))) (node (node (node (node (node (lf 155655) (lf 68726792429645) (lf 155655) (lf 155655)) (node (lf 123708011454617) (lf 15033491552) (lf 123708011454617) (lf 123708011454617)) (lf 105016045559963) (lf 101553901283135817486237712)) (node (node (lf 253959) (lf 17181958366) (lf 253959) (lf 253959)) (node (lf 26940786663433) (lf 139648178307096) (lf 26940786663433) (lf 26940786663433)) (lf 140200551866551) (lf 14564384969)) (node (node (lf 87421443301523) (lf 3227943) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906349229) (lf 12885917760) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 105784551419033653416149022)) (node (node (lf 1286173) (lf 1105925) (lf 1286173) (lf 1286173)) (lf 270246767524986900) (lf 50033081278531) (lf 55531981545509))) (node (node (node (lf 1089541) (lf 69826438291503) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 10201735192) (lf 11476983971) (lf 11476983971)) (lf 35738221977645) (lf 6107619411)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 128104447385737) (lf 12214255668) (lf 128104447385737) (lf 128104447385737)) (lf 292768064398032928) (lf 423388948615282714)) (node (node (lf 18143619768341) (lf 3277117) (lf 18143619768341) (lf 18143619768341)) (node (lf 11745452199) (lf 15705227350) (lf 11745452199) (lf 11745452199)) (lf 127007486189767) (lf 140202699579551)) (node (node (lf 12684894365) (lf 12483338298) (lf 12684894365) (lf 12684894365)) (lf 105015777091735) (lf 1679437) (lf 495453140528185382))) (node (node (node (lf 1368199) (lf 141303419347177) (lf 1368199) (lf 1368199)) (node (lf 94569275629700) (lf 14630920282) (lf 94569275629700) (lf 94569275629700)) (lf 1564735) (lf 1761367)) (node (node (lf 5570224147) (lf 3244301) (lf 5570224147) (lf 5570224147)) (node (lf 129204361732267) (lf 109963377180726) (lf 129204361732267) (lf 129204361732267)) (lf 141300197630113) (lf 68725718605901)) (node (node (lf 101715631349911) (lf 3342663) (lf 101715631349911) (lf 101715631349911)) (node (lf 97318524526761) (lf 131956428636256) (lf 97318524526761) (lf 97318524526761)) (lf 44535120437257) (lf 436900847076180000)) (node (node (lf 6375858207) (lf 1917061) (lf 6375858207) (lf 6375858207)) (lf 66524279136297) (lf 15906513101) (lf 66527500754985))) (node (node (node (lf 630813) (lf 679987) (lf 630813) (lf 630813)) (node (lf 127004935774371) (lf 17046839422) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 122060287959190)) (node (node (lf 10537312403) (lf 3227927) (lf 10537312403) (lf 10537312403)) (node (lf 7315234859) (lf 12483067962) (lf 7315234859) (lf 7315234859)) (lf 6644392003) (lf 53332690034775)) (node (node (lf 10404224882845128286226) (lf 3342685) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557187619) (lf 1917048) (lf 3557187619) (lf 3557187619)) (lf 119310502125705) (lf 9445746397716005191888)) (node (node (lf 35736342732825) (lf 11275395112) (lf 35736342732825) (lf 35736342732825)) (lf 106115288604825) (lf 14027448523) (lf 131957033582792)))) (node (node (node (node (lf 548899) (lf 132507057873101) (lf 548899) (lf 548899)) (node (lf 8265006124671624741008) (lf 15436144742) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 104466222637210) (lf 123709085573321)) (node (node (lf 647215) (lf 140754602934462) (lf 647215) (lf 647215)) (node (lf 3837174995301750325284) (lf 105564391079976) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200551833759) (lf 119311441666201)) (node (node (lf 118208171548823) (lf 3195179) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719399) (lf 123158724870216) (lf 3288719399) (lf 3288719399)) (lf 56630151028807) (lf 123710025195679)) (node (node (lf 6241361947) (lf 1187845) (lf 6241361947) (lf 6241361947)) (lf 1499191) (lf 120410416455883) (lf 486445941139456036))) (node (node (node (lf 565253) (lf 13503584176538181550126) (lf 565253) (lf 565253)) (node (lf 55528088969251) (lf 1187892) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311901) (lf 6107586579)) (node (node (lf 663569) (lf 3252619) (lf 663569) (lf 663569)) (node (lf 6789194545579406164104) (lf 14362001460) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389089) (lf 122610379350219)) (node (node (lf 48929945346057) (lf 3244351) (lf 48929945346057) (lf 48929945346057)) (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 9371954918371161129118)) (node (node (lf 14832607389) (lf 13422862408) (lf 14832607389) (lf 14832607389)) (lf 104465954168982) (lf 5436448837) (lf 127558852591782))) (node (node (node (lf 79790579942186610048679940) (lf 132507057660081) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 1187940) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956091) (lf 47834326425623)) (node (node (lf 10134659219) (lf 3162383) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 12214632502) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595480224) (lf 12839366271999406604316)) (node (node (lf 119307817394325) (lf 3342667) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030849705) (lf 15435874404) (lf 132503030849705) (lf 132503030849705)) (lf 3246987285079943315464) (lf 141302345490653)) (node (node (lf 14966595743) (lf 1089656) (lf 14966595743) (lf 14966595743)) (lf 66524816023605) (lf 8707854109071898132676) (lf 62129454227497))) (node (node (node (lf 1417361) (lf 8389492828) (lf 1417361) (lf 1417361)) (node (lf 100617059360931) (lf 102264782405656) (lf 100617059360931) (lf 100617059360931)) (lf 96114251522628260181950494) (lf 1777753)) (node (node (lf 30238247673875) (lf 3244315) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094009381) (lf 12483231802) (lf 4094009381) (lf 4094009381)) (lf 13624729795) (lf 53332690001999)) (node (node (lf 102815008792731) (lf 3195245) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405331) (lf 16107143280) (lf 3691405331) (lf 3691405331)) (lf 128107668906181) (lf 9445746397715736690848)) (node (node (lf 87045020344130017658339344) (lf 12214919222) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105565532782744) (lf 14966972619) (lf 130307900137643)))) (node (node (node (node (lf 1597573) (lf 130307833036972) (lf 1597573) (lf 1597573)) (node (lf 3422855203) (lf 16107233392) (lf 3422855203) (lf 3422855203)) (lf 1548349) (lf 132505178579145)) (node (node (lf 1695889) (lf 141304358772929) (lf 1695889) (lf 1695889)) (node (lf 101716168335525) (lf 123156577386536) (lf 101716168335525) (lf 101716168335525)) (lf 9371806279240076607646) (lf 123709622395033)) (node (node (lf 118209782145171) (lf 3211569) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243499) (lf 131954818023496) (lf 4228243499) (lf 4228243499)) (lf 56630687948871) (lf 140202833862863)) (node (node (lf 4093878293) (lf 10201636888) (lf 4093878293) (lf 4093878293)) (lf 30239992635415) (lf 129207314784459) (lf 1892455))) (node (node (node (lf 1613957) (lf 62129856946225) (lf 1613957) (lf 1613957)) (node (lf 55528894308389) (lf 12483436602) (lf 55528894308389) (lf 55528894308389)) (lf 95509714830349899919622172) (lf 14832836757)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123400) (lf 15435874356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744801) (lf 122060556427466)) (node (node (lf 3246879176145877778452) (lf 3178821) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 35737416605737) (lf 15705260122) (lf 35737416605737) (lf 35737416605737)) (lf 8486466154191170060422) (lf 53332690051161)) (node (node (lf 2214846487) (lf 14630821978) (lf 2214846487) (lf 2214846487)) (lf 1515577) (lf 7315497029) (lf 1908841))) (node (node (node (lf 6198790635083801870468) (lf 1153054011597586640) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540137507) (lf 1917073) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956079) (lf 396364601467912214)) (node (node (lf 1220629) (lf 3293455) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 12214796342) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 123709890977997)) (node (node (lf 7969822190145161576596) (lf 3162451) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132504104607917) (lf 1015908) (lf 132504104607917) (lf 132504104607917)) (lf 3837319128084159954952) (lf 141302345490641)) (node (node (lf 12819095703) (lf 17046741118) (lf 12819095703) (lf 12819095703)) (lf 35737953443865) (lf 6376005711) (lf 66528037642313))) (node (node (node (lf 1679493) (lf 68726725247036) (lf 1679493) (lf 1679493)) (node (lf 6715398561535624495238) (lf 119856968712216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117051) (lf 66526426882121)) (node (node (lf 47832447000599) (lf 3244321) (lf 47832447000599) (lf 47832447000599)) (node (lf 11611234469) (lf 117660629778496) (lf 11611234469) (lf 11611234469)) (lf 55530505150531) (lf 69825498701855)) (node (node (lf 120409073885339) (lf 3211631) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286643) (lf 17046683772) (lf 33538930286643) (lf 33538930286643)) (lf 8560262142083443769540) (lf 6778806307)) (node (node (lf 106113677910173) (lf 12886007872) (lf 106113677910173) (lf 106113677910173)) (lf 33539064487963) (lf 53331750412361) (lf 129758144315562)))) (node (node (node (node (lf 1335443) (lf 62129856897071) (lf 1335443) (lf 1335443)) (node (lf 6644097059) (lf 1106044) (lf 6644097059) (lf 6644097059)) (lf 33539064504349) (lf 8855378520966094717072)) (node (node (lf 1433759) (lf 141304291655872) (lf 1433759) (lf 1433759)) (node (lf 128104984289447) (lf 131952670539816) (lf 128104984289447) (lf 128104984289447)) (lf 35738356228129) (lf 52233044189211)) (node (node (lf 7896026202252887867526) (lf 3211577) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7449600047) (lf 119861129461846) (lf 7449600047) (lf 7449600047)) (lf 113812943986883) (lf 122610245099679)) (node (node (lf 10537361557) (lf 1089588) (lf 10537361557) (lf 10537361557)) (lf 252231819058266134) (lf 129207314768067) (lf 61029808136231))) (node (node (node (lf 319495) (lf 508967238281003056) (lf 319495) (lf 319495)) (node (lf 88255274414894044026257412) (lf 13422960712) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105565801365676) (lf 14832672917)) (node (node (lf 3422724115) (lf 3260681) (lf 3422724115) (lf 3422724115)) (node (lf 1342097980676988962) (lf 1015860) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197728433) (lf 1810525)) (node (node (lf 88520954929301) (lf 3342661) (lf 88520954929301) (lf 88520954929301)) (node (lf 91880723694654925561987088) (lf 139652607492186) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 44535120453701) (lf 53332555800657)) (node (node (lf 4228112411) (lf 1089636) (lf 4228112411) (lf 4228112411)) (lf 66524279136309) (lf 14832738507) (lf 57731273498665))) (node (node (node (lf 368657) (lf 1153054011328954544) (lf 368657) (lf 368657)) (node (lf 88859811120685952419553286) (lf 1187960) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 69823216705591) (lf 122610110881943)) (node (node (lf 10182836931262867980292) (lf 3227925) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1417261) (lf 109963645616186) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 15101305037)) (node (node (lf 1269787) (lf 3178845) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497320592) (lf 15436021862) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311039013063) (lf 141302345474257)) (node (node (lf 1318945) (lf 1187975) (lf 1318945) (lf 1318945)) (lf 94300641436780481776779288) (lf 6375989319) (lf 132506789404873))) (node (node (node (lf 918828892453732484) (lf 8523726910) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486322024707295297670) (lf 15704719384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117039) (lf 53332287234073)) (node (node (lf 47832447049751) (lf 3227941) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685025453) (lf 126456722931776) (lf 12685025453) (lf 12685025453)) (lf 13490495683) (lf 69825364451407)) (node (node (lf 120409073868947) (lf 3252619) (lf 120409073868947) (lf 120409073868947)) (lf 33538930286629) (lf 8560262142083443769480) (lf 59930430972003)) (node (node (lf 123708011454623) (lf 14362402902) (lf 123708011454623) (lf 123708011454623)) (lf 279256166205571098) (lf 62127843418185) (lf 62129722662989))))) (node (node (node (node (node (lf 286727) (lf 68726792429613) (lf 286727) (lf 286727)) (node (lf 7084274890716363292816) (lf 819207) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399583387) (lf 101553901350691461298487312)) (node (node (lf 647175) (lf 17181958334) (lf 647175) (lf 647175)) (node (lf 57727649128487) (lf 11274715176) (lf 57727649128487) (lf 57727649128487)) (lf 140200551866543) (lf 14564384921)) (node (node (lf 100615582834835) (lf 3309863) (lf 100615582834835) (lf 100615582834835)) (node (lf 8707709976289488486564) (lf 139650862661696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47833655337027) (lf 123710025195735)) (node (node (lf 2214830107) (lf 1089543) (lf 2214830107) (lf 2214830107)) (lf 252230719546621972) (lf 1486230763086635074) (lf 59930430971941))) (node (node (node (lf 73733) (lf 13503584177088541540398) (lf 73733) (lf 73733)) (node (lf 93469629776035) (lf 11274616849) (lf 93469629776035) (lf 93469629776035)) (lf 35738221977629) (lf 5839151171)) (node (node (lf 139273) (lf 3195139) (lf 139273) (lf 139273)) (node (lf 101716705222793) (lf 12482723892) (lf 101716705222793) (lf 101716705222793)) (lf 292766964886405152) (lf 423388948615217178)) (node (node (lf 13745439023113) (lf 3309885) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226795) (lf 131955757547606) (lf 12819226795) (lf 12819226795)) (lf 127008023060679) (lf 9371954918371161194702)) (node (node (lf 14832378013) (lf 12885426181) (lf 14832378013) (lf 14832378013)) (lf 101717107859607) (lf 5167996997) (lf 128108608413863))) (node (node (node (lf 1630343) (lf 132507057856721) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 15033171985) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 48934106488855)) (node (node (lf 3422773267) (lf 3260685) (lf 3422773267) (lf 3422773267)) (node (lf 102815948431523) (lf 117659958689846) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 68725718605853)) (node (node (lf 119307817394327) (lf 3162443) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751783085) (lf 15033368672) (lf 106114751783085) (lf 106114751783085)) (lf 48933166948361) (lf 436900847076114464)) (node (node (lf 10805829787) (lf 16107044869) (lf 10805829787) (lf 10805829787)) (lf 66524279136281) (lf 14832738501) (lf 57731273269289))) (node (node (node (lf 630829) (lf 6577340466) (lf 630829) (lf 630829)) (node (lf 100617059377319) (lf 92369177608216) (lf 100617059377319) (lf 100617059377319)) (lf 96111964126363120197550110) (lf 118761685827734)) (node (node (lf 10537345173) (lf 3277079) (lf 10537345173) (lf 10537345173)) (node (lf 3288703013) (lf 126456320278586) (lf 3288703013) (lf 3288703013)) (lf 3615931174303144902723) (lf 53332690034767)) (node (node (lf 10404368998033204142098) (lf 3318163) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187603) (lf 1917052) (lf 3557187603) (lf 3557187603)) (lf 128106595147913) (lf 8302034753247350751392)) (node (node (lf 53328528777241) (lf 425991) (lf 53328528777241) (lf 53328528777241)) (lf 105565532897448) (lf 14027448519) (lf 131957033582760)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057873069) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1335331) (lf 1916935) (lf 1335331) (lf 1335331)) (lf 855787295844155546) (lf 132505178595529)) (node (node (lf 9961593105864873607174) (lf 17114579134) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3837174991453258285064) (lf 109962437656616) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 7084410014100092207262) (lf 15101272265)) (node (node (lf 118209782161559) (lf 3244331) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228259887) (lf 13422592072) (lf 4228259887) (lf 4228259887)) (lf 56630687899719) (lf 123710025162959)) (node (node (lf 2214830101) (lf 1089553) (lf 2214830101) (lf 2214830101)) (lf 34638441930791) (lf 129206509478091) (lf 468429893160960036))) (node (node (node (lf 1122437) (lf 1974385) (lf 1122437) (lf 1122437)) (node (lf 55528894275619) (lf 12214255633) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810925) (lf 12470404365078690807826)) (node (node (lf 1187977) (lf 3260675) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123428) (lf 14630469684) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744825) (lf 122610379350171)) (node (node (lf 48932092846103) (lf 3277119) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737416622121) (lf 123159932829786) (lf 35737416622121) (lf 35737416622121)) (lf 127008023109831) (lf 9371954918370892693662)) (node (node (lf 8117414157133615939732) (lf 14362001413) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101167352037526) (lf 6241787981) (lf 127558852591782))) (node (node (node (lf 79791760533807327459983364) (lf 141303419314385) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003282983) (lf 15435874321) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211759) (lf 52232641372183)) (node (node (lf 10403094675) (lf 3211535) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 126456051843126) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933327044768) (lf 12839492372788972978204)) (node (node (lf 119309428007061) (lf 3178833) (lf 119309428007061) (lf 119309428007061)) (node (lf 132504104607919) (lf 1917028) (lf 132504104607919) (lf 132504104607919)) (lf 3837283095438648967176) (lf 123710025179345)) (node (node (lf 10671579287) (lf 1015813) (lf 10671579287) (lf 10671579287)) (lf 31339638497305) (lf 1695823) (lf 66527500738633))) (node (node (node (lf 1679505) (lf 8389492796) (lf 1679505) (lf 1679505)) (node (lf 127005338427555) (lf 105563317338136) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405495) (lf 53332287348809)) (node (node (lf 47830433718291) (lf 3277083) (lf 47830433718291) (lf 47830433718291)) (node (lf 7315234853) (lf 12483264570) (lf 7315234853) (lf 7315234853)) (lf 111063963566275) (lf 69825498701911)) (node (node (lf 120407194837147) (lf 3309933) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840803) (lf 139654083887216) (lf 3959840803) (lf 3959840803)) (lf 128106595131529) (lf 9445746396616225063072)) (node (node (lf 87046200935750735069642768) (lf 12482723847) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1531963) (lf 14966972615) (lf 15839617226)))) (node (node (node (node (lf 1204359) (lf 131957301805228) (lf 1204359) (lf 1204359)) (node (lf 6644080675) (lf 983047) (lf 6644080675) (lf 6644080675)) (lf 35738222026805) (lf 132506252353741)) (node (node (lf 1302663) (lf 141303419248833) (lf 1302663) (lf 1302663)) (node (lf 128104447402149) (lf 11275108392) (lf 128104447402149) (lf 128104447402149)) (lf 1581121) (lf 1008925627905540248)) (node (node (lf 118209782210711) (lf 3244337) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449468971) (lf 13422755912) (lf 7449468971) (lf 7449468971)) (lf 98530627489893313900199942) (lf 140202833862815)) (node (node (lf 6241361941) (lf 11274616837) (lf 6241361941) (lf 6241361941)) (lf 34638307581975) (lf 120410416439491) (lf 57731273482279))) (node (node (node (lf 1105927) (lf 62129856913489) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 12885426193) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187757) (lf 1777861)) (node (node (lf 1204243) (lf 3178761) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 1916980) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171377) (lf 122060556427418)) (node (node (lf 3246879172297385738248) (lf 3195205) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 62125695672361) (lf 131956025983066) (lf 62125695672361) (lf 62125695672361)) (lf 8486466157489772093574) (lf 53332690051153)) (node (node (lf 4228128799) (lf 15033171973) (lf 4228128799) (lf 4228128799)) (lf 35737953558581) (lf 7315628109) (lf 62129454243941))) (node (node (node (lf 7379382255801213173892) (lf 1153054011597586608) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540203047) (lf 16107044881) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956063) (lf 423386749323493398)) (node (node (lf 29138736029715) (lf 3326223) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053937981860438178) (lf 12214829110) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 123709890977949)) (node (node (lf 7969822186296669536392) (lf 3227987) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132504104607913) (lf 17046683748) (lf 132504104607913) (lf 132504104607913)) (lf 114912455614661) (lf 123710025113761)) (node (node (lf 14966579351) (lf 139271) (lf 14966579351) (lf 14966579351)) (lf 66524816023593) (lf 7449747535) (lf 66528037642281))) (node (node (node (lf 1417373) (lf 2089087) (lf 1417373) (lf 1417373)) (node (lf 8486285992611741450374) (lf 123155503644696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691372719) (lf 48934106505241)) (node (node (lf 30238650327059) (lf 3277089) (lf 30238650327059) (lf 30238650327059)) (node (lf 12684992683) (lf 119859653066816) (lf 12684992683) (lf 12684992683)) (lf 55530505183301) (lf 52232909938767)) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (lf 31339638579237) (lf 7969930299079227113608) (lf 6913024067)) (node (node (lf 123705863954589) (lf 13422362631) (lf 123705863954589) (lf 123705863954589)) (lf 2287666513556575436826) (lf 62127843434569) (lf 15772237994)))) (node (node (node (node (lf 1597587) (lf 69826572574799) (lf 1597587) (lf 1597587)) (node (lf 3615787041520735256611) (lf 17046683655) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860085) (lf 8855446076609906966672)) (node (node (lf 1695903) (lf 1157564758318907584) (lf 1695903) (lf 1695903)) (node (lf 128105521160359) (lf 11275272232) (lf 128105521160359) (lf 128105521160359)) (lf 35738356162593) (lf 51133398278171)) (node (node (lf 7896026205551489900678) (lf 3277113) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11879702699) (lf 123159664394326) (lf 11879702699) (lf 11879702699)) (lf 118210990497987) (lf 140202699612367)) (node (node (lf 12684861595) (lf 12214255621) (lf 12684861595) (lf 12684861595)) (lf 279253966913847318) (lf 981897982156300482) (lf 495453140528414790))) (node (node (node (lf 581639) (lf 508967238280806448) (lf 581639) (lf 581639)) (node (lf 95119098552483) (lf 14362001425) (lf 95119098552483) (lf 95119098552483)) (lf 105565801365660) (lf 1810581)) (node (node (lf 5570207763) (lf 3326217) (lf 5570207763) (lf 5570207763)) (node (lf 1342104577880981547) (lf 17046683700) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 141300197728417) (lf 53332555817037)) (node (node (lf 84122774184073) (lf 3162439) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494582086001678942224) (lf 15033204832) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 48933166964805) (lf 53332555800609)) (node (node (lf 6375596059) (lf 15435874309) (lf 6375596059) (lf 6375596059)) (lf 35737953558569) (lf 15906480331) (lf 66528037642343))) (node (node (node (lf 630801) (lf 9445818463007429755056) (lf 630801) (lf 630801)) (node (lf 88859811120685952352403462) (lf 1015825) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705583) (lf 119311441649815)) (node (node (lf 10182836931263069331460) (lf 3277077) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3288703019) (lf 117660227125306) (lf 3288703019) (lf 3288703019)) (lf 5570617411) (lf 15101304989)) (node (node (lf 50031738724379) (lf 3195229) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855301943827497287824) (lf 15436054630) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035271) (lf 123709890896033)) (node (node (lf 35736342749209) (lf 10200743943) (lf 35736342749209) (lf 35736342749209)) (lf 106115288719529) (lf 7449731143) (lf 132506789404841))) (node (node (node (lf 253969) (lf 8523595838) (lf 253969) (lf 253969)) (node (lf 1384489) (lf 131951596797976) (lf 1384489) (lf 1384489)) (lf 140200686117023) (lf 66526963769369)) (node (node (lf 84022336846697872777953286) (lf 3309861) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15906250925) (lf 15705047104) (lf 15906250925) (lf 15906250925)) (lf 13758931139) (lf 69825364451359)) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (lf 33538930286613) (lf 8560262142083443753096) (lf 57731139264549)) (node (node (lf 106113677893785) (lf 14630469639) (lf 106113677893785) (lf 106113677893785)) (lf 270248416591036442) (lf 62128917192781) (lf 62129722662957))))))
set_option maxRecDepth 524288 in
private def p2312411 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x272c0ac81a317fa269c66783bd133e32ec27e8ccb0af532ee4c280251975332e4cd898b195a00044c9805301d605640ab81a317fa269c0fc8ccb1821333e0758cce995b00044c980eb00a6266c4c5815701c6272c4c280250f6a33441de899f195a15ec27e8cbb997a008a656c99b139600044c9805301d6262c0ac8157034632ec5fe89a703f21ed46658cad137d3346000899300a603ac4cd898b02b2055c0d18cbb17fa269c667cc33133e3214666cbfb134532ee3da8001132603ac029899b131605644e581fb195a26fc65d8ccb931a261429280a3199309a43d54bfd93960f3424b898d041630cc04f8bfd133d262e000898b132532ee2be86191975331e1de8c32998b0d3442e4cc38002264c4cd898b805600a41da898a99831f846084cbf8a46199a65ec263075d32ee4e387c9137532e63e18cb8987330e44cf4cb9805a009c2a84cb797da30e265ac3b5139600044c980eb02b208144d383cd133532ce1e8899a971f11dc5c783b0995f14943d44969995e266c619899f01d600ac014838b17f6268c6428969134d32c633386650bde2ff60758bfc995f266c619899f0002264c015802907c2307e60f89a6995b1ee44dd498b87c6262a655c7df10b132a612387b2994f14143d94ca5848e0e62651c45d18a92fb601680270f862fb2650c247075d327e3778c6e97fb2fec4d18bfd0759327640c887a993710a46024c6f88a621fa611c33b052500064e5800107a6266a497c08f08ce234c4bb892e8003000407a899f139603ac6378c22924726044914c23934e266c5fd89a3190a11bc1ef83b3132e091c61187d113753266287879e98df00ac014899b183f0e2c4b4c429139d00060758001139626bc4cd8c6f133e307c4d383d317f6268c642846f07be0ecc4cb824712d2308a60fc3d3005600a4013838b0276126c60f4c6f93960f4c61949698f8a1f6c4b44bf78baa31ba4b4cbf7137d235e4b488b5811e22d446b4c97894a20e43a44c7f883e0fea636c6010e91318631286e50d49317e0be86ba931730c44cf48ad89d214ca000cc7f000104be0be8412800326bc097866d01d6272c33f868118be26dc4d589d31316269c64b8c61131a261407589af0cca2f9c2f7871301460c2429389bf0a0a07044d38001130631b44e386191932040c472899b115a24b45fd846699330d3c1cb885d0f6a1e8c3b889ba992f03ac62f89d30cfe26dc34089ab0cda225c4e38c6d97ce31b42938819137d262e4e580eb135e317c4e98681135619b44c58c6181d6317c63089d2931726bc075898b0002260c0e0845308aa040c47288ad17ce199446885270dc6023c4df8c95904621ea649c429094532462938666991f1dc44334c8d9032322e3b8879e9913143c643c7710f45321623783ac990709ac3d54c81890a103263fc679139531f6391888498f7209443e4c79876a0eb263bc247076531d614e84c898e70ca40514c718de61d24637c5d710f531b661f866498d71c1c3324c698e222222630c66d18c1319e20a840c98cb0da41cc4c63922623a64bf88e898c330b443f4c5f8cfe30944db4c5d8052009c09d4c5b90fe178443e4c598e361ada475c98111d5315e3fd87b717b13156377887e98a721ec18e846698a3111443f4c4f8ca2177c43d4c4d903e21ea625c357099d312620c8870988f1c64622c59b0d75310e1358c4187be0ec261fc6e310f530f613583b298771c6c4474c39937e30de13583ae986b1b8c43f4c33805600a4618c361070d30be374887e985b1b8c3324c2b8a4e1ea2614c3df184f11ec1d84c258d061c443324c1f83d6307c4db4c238056009c1474c218e3a19aa60fc6830cca1b8c388887f13a5307623f888c98371a0c3324c19882e0fe260bc59d0d75305636986b69827091c3d54c11937630244df4c0f97f2266a606c5050cd5302e40c887c98131dc4016802b0f1d301e38d866a980b1b044384c038a1a1e7a600c8a512160af25ffc445076524164be890497fb26344c284830902028a5fdc36317f300ac014838697ef26ac5fac52717cd2fce28a86510bc21e7a5f8c5270f5d2fbe468894392fa250a5f6c50f0aa12fae31286f70a2a19425f4c5050f5d2f9e342866697cb149c3d94be3912a1a24388876c97c300b401385510ba615525efc363083e0e0a5eec7770c4e219a5edc36107720e1a5ecc7710f192f5e16987f697ab16fc17c807c97a716fc35c4bd184a21e825e7c4f109dd2f3607e80fb17312f2e0b6840c97931224392888e978f05f435b4bc58a0a17c25e1c0f507352f061288398977f121c2094bbd8fe21fdc18285bf00f92eee1948226977308a41134bb7919e2ed603488a99152230a5d9c8a3001d2ec62ce87f4975f003c03488a312fe23025d6c7c90f192eae4a3897f129d2ea62cd8ba78e3e1ad25d2c45d10f92e8e3fd8ba1885221ba5cfc5ef0cc21cba5cec5270cc52e6e2cb84ee9733095412b8b97801e023c4538981119d2e56467808e972703540694b9189d61fba5c7c267014602bc0588a25171b0f8c0ac4b8b821e199a5c4c26b0f5d2e1e55a87bf15712e161e68ac297072e0c58f867b16112e0e338867516192e065628675158d2dfe5be8ac3079a2a925bec3bd07862aa25bdcb7b16a62d743db8b6a96f72dec5a687bf16a12dee3dc87c916b52de65908671167d2dde0bf801100f9) (ReplayFast.packedGroup 6 0x373612387a29b8b0cec4214d93816a02bc282850f1b2536463db878a9af7193c2a948c3918629726bac7710f7a3572461c8c3148135963428b9c9a1f1b4c52448c394c21af46b28871082a21b43fc8d0f118636bc6b8889d145a362c51a846f081a1ac46a84d718da636ba687ca611ae2296405a80b30d7a343a461ca611ae2296435e88c3016a02cc687cd7b10d9336605a80b31af5230e5188a611aea230c6b28a651ae236bc3698a490d7a21b4438841519b2343c51a4cd98f2a2764052845d06d22e941cc831b19b1343e3fc8daf1ad629543f786330d6228b4206866506c2233e2228d90918728c46b28a6514c235c452c8d6b0d7a294468784531472225c5248dcd10da21c452682f1082a28c422e8a3508a628e42318465088a2764052898d0ee220146e2882310f2023c46788cd130225fc461894f00d206443a387450cf618126e2c0b30162131c51887a10f3e09442828a290cd60f946e24d0f9a1e03ac6b58dd78c661992687ca311aea343c1cd4dd586c20ef41cd4dd381d619aa6e8c8911109373e00f80d11a5935966b58d7114b2298435e888f110a11144498a391892359451a84850c6628c43328a2d01d634026e6c7b91499372e00f852d023219aa6e4c247199d371e1f284c69b8b02444ee81191b8703442064dc1888a12926c6cd8d070d36fe28286629b7b02d405789dd012a15f42bf84fd0a7136ee6c88664991b1edc6464d578cde355a6dcc897147229746dbc3cd145936d60758153144936ce05a80b31b631fe442c4daf9ad602d431980b100d601bc370876d14c2293435e8a2d1ade296444b8cdb147136b613287aa9b57012c1474d4f9aea353c5184d4b888a11346a54da98c4a33826d3c66f1b4b143c300854a9b4715141494da1889a21f26cfc3970f4936761cd8bcd07312346468808e9b371ed442e4d998a1e19524a3c069118225fc4a385869b2f13742c34ceb87b633ac5144d95803e05f46964d938aee28f26c8c0eb0735363e3fd878a9b1b08d45144d8981d6195a6c0c6251a7535f66c48a289ad728b46b58d81147235f435e8a611b1628d423a80b301621d346a384cc9ad71af45308d6b012a024439486ad10da1fe46a84d8b883e21c26c4ccd514a1360635e8a611b0229646c38d8510e9361e3fd8a4c9b0335f435e8d811126298451c8cdb1459360e24288869b031af46be8d83147229846c08d85885228b26c1ca61016a02cc5168d8308ea216c51a87f9083e21ca6c1ca61016602c426684151b0302d40598d7b10e935fe23d88869afb35ac04a80910e5e1b4c3984d7b8ff2216a6bcc4451aef10542634d75877a28b26b9c7f910d935ae6b88a591ad6298453286e30d7a02d40598095012228b443f887110da336c2228415083e1fe451c8a3510b6225c20686af0e5935c653086bd149a35be3fd886c9adb11bc51a4d6b80de01ac388871b0dc135a6300867b0e85359e1b083829acb02c405783b507860f645188a25021e1a1c0ac4d63821e307a6b0c67f1a79357e11a8bd89abb08d43c74d5b90b635663fc878a97df2fbc0474d578c021d0a6aac2350705354e08783e102b1353e05880af076a0f4c6a74d518fde29526a7ca251a9b043c0ac4d4b881a28d26a4c1591449351e20a88709a8b08d41c34d438852350611a838a9a7f0cec1484d3d83d61d1269dc0f50ca534e60ac8d3781d6194a69ac33b107934ce0f0874899d702cc05783b5078e33aa698c2710f6534be13887ae9a5b168435d4d2b816602bc3da87d1056e28a2694c6ef10f5349e1b4839a9a4b18044214d238a1e1e8a690c0b3015e09ac1564d1f87be0ab268ec4f70f15346e27985070aa1346631388a49a2f111c1cd4d1584a21e8a689c3b51a230e74687c361145934360f280d90269229e4c088a69a1707a45dbcbb7011d342628286549a0f03d432a4d0585da0b9c2534d038c0220ea680c361073533fe0f184510949337e05980b1079a0ef466f8a3899fb03641c24cfb83d61d2267cc417094533de1e68cf586c6105c1c14cf38fc21ea2678c8c100d133be1f28a2899db11d42664ceb856a09ac5184ce988f6339e1358cce9767111420548a5914a2eca672c44519c710542664ce18a1e194266fca3119bb11ec2674cdb885221c266cc87d10fe178437a8cd7811e20a446a896712f110fe4bf8946887b10fc03b843c99ab0f7c669c26b0569334613787aa999f0f7c1d54ccb8a5e1ea2661c52d0f5133061e78cbb809604ea65cccb916221f4c54c4cb98f761ef45474cb78cca15743354cb5839207542664cb38bca2172658c47d111932b6307885c987311ec444498b87ca08140ac49699396262c4cb8cb312d130ce34a876c983f1a1c3334bfd8fba1eaa5c7c247051d262e0758bfd076a272c4cd83bd133e262c4d58b8f135e19d465b4bfd933630cc4cf800113260f8c4e5898b13562e3c4d7867501d632da5c7c00113261a1c4e5800101d626344c28bfd1336330c60f83cd077a269c4cf86670cca17bc3898b8f0145307e661899b01d630cc658899e97fb272c4cd89b7131626ac33d8cc301d6199c2828c1f077a2ff260fc9cb131626ac33d8cc30a0a272c4c589ab01d630cc5feccb91871262e00089930d2600044c9805301d6266c4c58159005600a45fe8cb5040a307a5feccad198203ac4cd898b0002264c029815701c6)) (q (ReplayFast.packedGroup 6 0x25b6506802292d72824011496793ca008a4afc9f10045256e500802292b32774011495793b6008a04cc0990045025e04b8022808f011c0114045808a008a020c041004500de01b802292672614011409b8136008a021c043004501a64998068801f24cc00749099266242245fc933117d023e4b3808e9163259c45848c792ee231a459c977116522be4bb88ae929725dc4a5493b92ee24ea45ec97711791dee4be877a919725f446548ab92fa22aa47ec97d11f923964be88e491bb25f446e48bb92fa22ea4aac98112d925264c0895e925326044a4490d9302243247dc98111f5236e4c088da91ab25fc46a491b92fe24a2485c97f121524064bf890091c325fc470477b92d61dea317c9590c5d23564aa862e91a7256c31748cb92ae18ba1b9c91b06e5023e46a808e918f234c0474069919601a2462c8c500d122ce4638068801f22cc00748b19162003a457c8af001d22ae455800e91f30f1c47c4e178cea385a5e6c03b17992e6601e8b989c17011c7054dcb8036372a451c02b1145380e3b88e029a1b0f2c6864e218f6e3882700c3e11c01357e3de8d5e9c7b224c6584cdf876a337a5f6c67517d9040601d8100868302ac1a0433f81560cfa1a1c0ab068507b605481ec83e302a40f841ef815207ba06dc02901b5037601480dc867b02ac19e423d805608f211cc02b047108ee015823a820700ec08140ff807603fa12dc03d04b5096601e825884bb00f412e425f807a097a28bc03f0a2d146e01f851a8a3300fc28c44f9805a13e227dc02d09f5180e0568602809f009c027404d804e013206fc02901bd181e05686068c0b02b43024051804e0142111c2f5044537f605a8dfc915b011c4564621816a188229cc0470a7114c602385308a6b011c29a4537808e14da299c0470a65016602080588c4702d4311461b816a186a30fc0b50c3d187605a861c81d300c4074435b81660d6a1acc0b306b10d7e059835e840f02c4103420d8162083202ac04100a9015e0208056841302c41044b9f83ae2e7a08cc0430231046e021811a823f010c08f411d8086047213dc04504f509d602282748243010c090435d81660d72122c0330489082e058820a84f3011413c427d808a09f213bc04504ed140e01a8502848700cc1214241806609026f4c0b11c7934262dd8de891f319e407a839f0736091c4328d090f61228e3b887770ef2003c11d88a312fe23e276cc6791a753b5e431836b04721e3276ac1eb0796128a769c07b08853b4602981589d9f179c3d44ecd8a5e1eca765c1ff09a13b261b08ca50f553b1e2cd86b49d8b166c3f74e7f8b3639fa761c0530af93b062cd85f09d7f118c43e4ebd80a6056a5f4c24717d13aee0bd840c9cd7091c7354eb985860caa75bc1d308193ad606b81349d672034407807c9d63065c43848cd919a023a757c58f0fdd3ab617c82d69d57143c7154e579cae1eaa754c2ef07053a9e2a9855509aa13ea752c6cb1d4710c44384ea1863a0c6c1cc4e9f88ca3a7637a887e9d37036421883849d330d841de8e97886221c474ac19707092326034896711913a4e37c8e918c4a1942747c8570b8a217272ec36101ea3972746c24701d60e72745c7fb10753a266e9839c9d0f137c3cf4e8584061332741c5051c8621ea740c7070cc5229e453800e9cff1af435a4e7d867a22a603488a9122939ee3b8879f10ce137c28b4e798d92136473bc06909f2231449cc97d127139d6187830d073139ce168840a9ce310542054e6f903234a249bc981126d39b61ce88650ca939ae43c8be90cad088e11182429cd3014c0a84e678bae210a732c2250815398e29087a89cc3195c72fc5050f5139761dd839c9cb738e42634e59877a0e72716ce2d0ca5395e123839c9cab1d642634e538fc230aa728c2550ef21e82727c6130ecd3936374887a9c970b4c2054e4989e21e3a723c2290705391619684150991390e37186629c83091c1564e3f8d8235ba71ec1c703360822715ce2b0f3d38ee2f985769c7310544374e378ff621ba71ac70f0cc538ce360886c9c6316642774e2f8e46223a716c6e3111d38ae43086549c53225c30c885c977b104c205819f1779204e3fc87f09023204403d88129c4f0cf4712c08f119a244a49fc97f127d388e3c687930ee613e2710c77110321e8270fc26b075534d63e68d349c3b0da422e83fa9c3711345614e1984e20eca70bc50f0cad385607a86569c271b2c43881910e8938462328e0f8e0621fa706c0f50cee1952705c5310bce2162704c6ed0e92381e2e986509c0b12e425583aa9c071ee43d14e0188f2042c1d64dff95d2106457f4dfd8b8a186a6fdc3691bf3111c1cc4c73808a31ca6fbc487110d37d61b18361158137ce2468df18e4a22226f7ca19014537b60ea866a9bd71dc45ac48cd92fe23326f4c4eb0b41379e37286509b6b298452686bd1b6a29643fd886d14c1378e447888508ea22826dacde314ca298452e8d6b016202bc35e888f110a11144498a39189228d42428a310c7e18cc1e18a2d08520d841c284a3073604946da4de39b5e378c6874de58fba36ca6f1ca6114ba293446180a5131a1af433886ef10e221b43a187451a5231540c882f10ff620145fb831d118301a441488c112e725fc4b94de1811e03fc469897711cd377e222888e9bbb0d8c1c14ddb890a0eca6ecc3611785) (ReplayFast.packedGroup 6 0x3e7e7cf87469fcf012c1484fe58fa22cac4e78a5f143621f45d2845f15ae2e5446688b5176a244c4a28fb11fbe0d045418f39163239ec6b28b5e9fc7091c1464fe1809615520c3c3d114be286c226887d10fe178437a81869fbf1ff47eec5ff10753f0e11a87711abe20947e1418786c6113420b81869fb708d46ee4fd9846a1e4a7ebc9cf14be1d143a485af00d225943674187870a0fec2508ed5094602ec0c3832f01b623744684fd58bda34227e9c7771fa31de45cb4fcf8a4e3caa7e6c3d11f2f0d8c7cb4fcb8d7e2ed27e4c81917493f1e300867d0e853efe08781549ee32d247b88abc9f6f18b44554f81889a21fa7b8cb751f022a845b88b551f7e08d41e883630fa20e0c20d841d070e03545fd8a0510fe21ec222846108be0fcc59d8a1b14be2d9c5828f711f6e218435286ab0d7e176c5db4fb78f1a1e3c3fc84f10fde190c2c08fb69f8b08d43b88d5f192a3f0e3c78b950b6a2ed27b8ca5f14360f441b18383082a2fec33686870d0a2a0c58c804b1e720cb426681dd18e21d243a28b95119a17ec7b84fc1901601a44b84fbf8dd22cea28dc4d50a353ef65278a0b176d3eee1a082929f731f6c5874fb78d7a1a9a7dac04b1f6707ac09c4fb18d0e3ebe08786649f5b18ac4334fab83da1d2a7d4c24f04962e5a7d3c5f30e853e962f9885a9f471afc7d0c5fb0e853e7e0ee84cc9f3b0cec2504f9b87c23e6608783ac9f2f106c7cac23107053dc646d86c30e822ed409c82311ee13e4e14982910422097a7c8c33b13f13e3e316862b02c22e5a7c6c5f5176d3e2e19d83c909413e2622e839a9edb0f445fd887f089a117c230887b10c219c432886531ed200fc27087990bbe3db4468822b0ef53e1e2f3861a9f033e045aa4f85866221027c0cf4b16762d2455e8b71139e2cac5508b750c4a19c411a8a051f013e0e230845f176d3e0632886531eda21fa7bfc0db115e237a7bec8a906813dee3fc8d5e9ef31ed43c64f7781d60eb27bac163175d3dce46e88c49edb07047b4803f08be21ec2ef88c7119a237c47b8f710d4a1d140af8f6c9ee30d8c36186bf19e2106c1c48ddd01720f3c06d4f6f8c02154a7b6c3f303da0f3c6ee4f6b81821aaa5f7c03f08be21ec2ef8bef0a313da605680a90e91252e477894b0b0d2916522801b002e00644ad4f6786c6219a7aacf5502c93d960da80c1030e05922ecc7710eea17627b1c8e511a13d860f68f5f916623da2ecc03f0bb23d7628c800f12893d6e55786e515593d6647881ec9eaf1a8c3b985869eab23ac5ca4f538c4a194a7a8cf5107ae0f345434f51951a0f445544f4f9e9e0f141e88aa49e9f2a1c1de8a88940b105c5024f4b9e963d3459786f9163d3d3637486ef16393d2e5a58b2d0dca2cf27a4c2c50fe53d1e5a386c116713d16391872500353d0e2f485ef0af93d06223841909413cfe1698bbc8bf317fc2fc8bb69e7b2ba457f844707f53cee54a867b151d3ce61ed804b05253cde5ab87d115453cd60e682089e6709bc3d94f3185a63acc3f84f2f9d661fba796c0a10bda1fdc4fe82d49e571f743d44f298bde17b42774f27808e010c3334f2583ae047a791ca6d1e2a29aa310c5e90c413c860f587469e3f17bc29c4f1796861b0459a4e1b9c363c5a78ec44d08ba2b0a70dc87f1e2a386a78dc1d302fd3c6604a80910e5d3c5e56d8c6f15813bf677e8b629e2b117443f4f138c023c4602585529a2b2d5c5518b6115b21dc468a472b813a1cba393c72b013e1c9a787c09b012e1cba786c8450fdd3c2e0eb811a9e133c24785867b0d0229da785cb0d0cfe29c2784cb47150219f458b4f078a0215da775c4fd0aed3b767758edc9e0b075c0904f038f9a1f5c5a94f01815e016277fceff15120f045334eff87aa0efc5354efd8ff62d3a77dca9f15da2aec5068b529df32cfc33f8a789def2cfc3608b309deb007419282d500da005a779cacd141a2a92777ca7501ea2b22775ceeb163e19e453b49f193e23bbc4364a099ad61b645044ef1822a0eb2777c86f083e2ac43608aae9ddb0bcc3f84eeb8ce219fc5394ee9936a19c44f24ee792b61b044da4ee589d613fc50a4ee39b1621b4770c7fb15653b7e3d587b30ac61faa76ecb47165219cc5404edb806200d43214ed795622ab43388aba9443011c02287b2943b219c3d18a198c9a0e7250ac7ef13fa205a508c2250755283611a8bde94131ab436d89fd00f927c64f8886c940b0d8c1e48d549403167427749fd8fde0be43fb49f983d60f5425349f586d2111c1df8bc093e32b8c3608ae093db08cc5ec49e986c23b5a011c9c9004527964d889ec93c326a44f449dd934227924edc9d113c126d64dc89dc931327344ed498593aa26124c0c9c5130125fe4d6897e92fb26744be4977932a25da4b6c9c112d925ae4de896a92cf26644b3495f934a257a4adc9b512b5028e4c880a292b326444ac4957931e255a020c02f008100de4c380369267009449942238066088a02cc02f00b10156017805480af00bc02b404f814e013a026c0a7009901460538050809f00e4027404d80720132028c03900a1028e4c480a28037006c05140198032028a00bc0170145008e50a802293db27f401149e993ea008a4f2c9ed0045278650e802293bb281401149db9432008a4c2ca2100452606508802292ff27e4011497d93d2008a4bbc9e10045))) (q (q (ReplayFast.packedGroup 6 0x1fdc759859d02de025c849c0e5035d424638e81170d6a1adc70c859d02f2025a847c87f08be1184438886d0e863fb4210908d8b622eda83eca870d3228ac4f3899b0dc61bd437986ef155a41f436486cb211621f48468b9511d62ed4210886f05ca0fe41fe837102cd42361ed8825211a2ad43ed8d651555422e51589e71336117c843d08b172941f63778aad0de61bd43718a8707b628ac4f3899b10e221b4210842320fe421c43e907d211b0c44412831b156a0a446b2804b1555421e37986f51456279c4cd845f20fb2e545da8805156540665348abb1456279c4cd8ab120fa1b2436590871e2a21fc552844508c2117c2268aa907c23e6476b901921172ed4844c42110de201c55950878dc61bbc55686871f622a947a783691b7711746dd508581d6199283eca69157628ac4f3899b156221c44368c490842108c554907d1e2a21fc552844508c2117c841c3e11f5642067cc8ed6a0ff1f44559507d94d228ac4f3899b150e1b8c37a86ef155a3ec45528f4f06d211745d2907d0cf62aac6b28bc1156941f67508faaa0f716e430d5079883207ac2515075945a005c00d801912f93eae7f688cd206223c42d88faaa0df19c4596500da01a274483a906f07a2274480690779e8e362a837d00d13a241bc83aca9520e74194549506f93a241bc829507187f61a7443f506fa01a41b44e84f599ed23fb43a288cd031e3d62836d06520d7107c7ed8b3093af161c4a6806913ae003a832c6c11b1540368068aa320ca41a61e88b72a0cf06ec0608166a0cb40344e8905d1545418e0e081b7027115362fa850b0a9941860e286ed1729417e3b887bd0f1d407e0de901ea0bb107c7ed8b56a0b70c5415e500d93a2403454a905307a22d1a82cc363083e362c43785b71f2e3a6c82ac6cd1166258a829c41f1fb62cfa828c5b70d9a25947cb8068a01b2744806905120a6415443f50578032259a82aca9f208b3d3c1e9904514cd414e43f86f30dea3a944f18997144e3fbe20f8d8b10de1b241b18ddd07f221f41778feea0a31cd41dc83d1079e40ac43f503b94ba3ec47cc871d0e3211dc6f7503580322622815cad5206a2a0239ac7350d3240ac81d904f93963176663899e8e6b1a64815887f1b161b8c37787350e7240ec62e89af1f62264a7b9cf7301b540ee1b1841f1b163a941fd887f0d921bd480f500d93a240ec8068a9e9f431b247d0504d84260b8415e500d88ba2a2422286991d6a0ed41e98a67201a1174226845f08c2412e20f8d8b10de1b247528a8914ce41144f18997144e40645da8807152d41262ef90478cae194406280fea08b1b8c3778fb115213ad622e8a8913c6265c513844d08be11842228363083e411433f8d8b1d4a21bc6ee83850d920bbc06b8eb5176a22cc67888c910f62e54477890b12de207c0b3880907fe08bc15e5045951a278c4cb8a2714ce0f84822900d8ce24032822c41f1b163a944378ddd0d920bbc81850438ff62f6281ec0b90c52194a818cbb520622e5281dc9d1202a0f3c1e883b5207a40ea820c00901b540fe1aa885ea07b117456a8a81206a11345818a5b142e272c22f8461088a107c1f78d8b1d4a21bc36487f91f322ca43378b1716a62d9440387fb176a2dac5ca8c9516ba1f7442b87ab0fe20c841aa827105a940ee4e8901520530f441e79028a07323cc5ca81ed206f17d43a4502988ba2b54540903514b6285c4e5844d08be118420f8e132032362c43786c920522ed281ac6e30dde3ec4594503384560af2818c6f31fda2fdc3648f610e91400e0148027000204da75ac45f08ba11841b186f30dde1ce44638b9518ba23bc4738bb505ca0ffc0b390031d6940be0878156a05b2fdc3a35015a02a40ae20f8fdb149540561b18bf90d324052814c80716a540566c586c91d4a117c2308363083e37747cb901f0456232480a83fea043113422f84612041409e6ee8f97204b08ac5d750238c52030432950219f2e2ed45ca86f32031407e1b18f97070a22cc05d88ef02cd40767cb8bb4a0370024006862ea03323cc5ca8bf703da1d2280bc1b70e89405648882bc989f1c0462750138bbe1942808c7011929403e4028baea01b3e64548500b857a0ffa7f6c6f31fd927464e88abca0132ae440c8ab4a00f24a45ca50058eea1dcc45349d193a22d22801c0c10205400619684ce9fff1d042aa4ffd844a0b52616c0eb18593fee20b8ed49ff32c1c2238ad89923043c6484ff79fea09c433587191fd532463468c909feb09c42978fea9fe7029c05582929fe30c4418d828c9fdf0c5c5db44db89b6219a7b1c39b1d423d8c0804fed97ee1d0a7f4c2c90fe13f9620b8f7183c6128a4e8c3631ee21a6450d8a5f139e2a845ba8b7107a2061c5aa82350fa23f6c20e841b13a21b8c37a86f30dde2cac7f288791f862d7c6b28b191e222a0c7d886871b762b5a788c7d11e72012c188828f172a091c5da87b309ee17ec282854e93a32dc41e88b55046a0d8c3e883871fb6106c20e841516ea061c5828a61139e274452f8a1b10fe21ec78a844508c2117c56b8fc516be3fa42e78bf70bbe3fb47888b2b0ce23f5c32b81dd024a132c1f08a829e2335947d88b1915063c247884fed973e091c1388273051a0cb47f581cd09993fae00d801700892e7e1d98b9f0f653fa65ca808f176a25e441487fd0bfe1e4c42185b3065a) (ReplayFast.packedGroup 6 0xf6c53490811c26423c3648fcba11240c27becaab08ba2a9422f8461088a20bc24b8abb1456279c5588f7d14d20f847e58823119a234445b891311ca013c86c8291051e0b9c1a050d994d22a94123879d0762043c76b904715593f2e5348aab08ba2a944178a2b13ce2ad486e87dd145a26742e787ab04e23f2a7beca2b13ce266c33f8e13211e1b247be882321123e0a7bec99b1456279c33f8e13211e1b2422f882f156a1f7486e8c710bbe436461587ab155a091c32b8129051e0b9c7be50dd88be118466b50db92f620a286cc67f18e2177c61587ab155a091c32b8129052141fe543907f1575435e1ea81eb0949435682e8abca0fb043c83e852f0cd541f61f08f9908f241f2869c44508ba3e6c55250d18ef2092c3d050cf89d643362dd8502a18324dc5da82331c4541760c38aa321822dcc1e8905ca197143c2a550c991762312863c1eb01b543163a181b90e95430e2ff85b5107543060c38b74a17f141c83650bd83d2065c3a250bba07a3dfa85cc0b9020142de7f78b94a16b1dc45b05077861e0a42839c5b31fb1407e4648911083e0d8c80f5033867a210a80fcbdf203e40ca836c6270ca141ae19b88031079414e014802b0711412e7d88a3ea0930ae441082bd122223243f88a528bf302b42fc5045919208d481dc96f101140a67b490b30e914086430878ea03b107c6c58ea510de1b244038cf0a02b055c0ac81a304153fbe1e78cfd20393e2e20b8f8a9faf07845db4eb58bce187a39ad0b50d69061e75a8187168e1cd48328b389ebf237406d4735830e362c75a8a9f030e274444e873507722d1c1e7902b10fe2b5454083b51132107c36486cb20762ca47af866f162e2d4c52d8a1714ba27344e5886f16ca1fe44038bb5212e173c64a8b5d0fba1eac3f882251f9709cc7008fea9ebf3ad40c38a9f0e6a0ee41e78b47205640a443f4735968e2a7c39a90769d6b061c75a8a9507a2414a75aceb513a2061c44e849707a241141e983bd1e9e0ed443f845f08c211145338f99152219c48254eb5830e3d7c83989e3132e289c34c8eb510fe316c37a8ea51fdd3d7e0c38f5f0dd241ac39ad0150e693d7e43f901520d939ee2828d629b771d143a181b503da17fc7af4b9f8cde18046ab81930e91061e0c38b48971f012c660813901ae040a2d4c6a50b521aaa0c3c18716e11e662c386aa830f061c78a89d11436297c4e78aa1113a2b5c3cc8a8307c22e7c7d88b2b0ce240845c74b9f95063c5456b8aa110fe111485b8a831e2a2b5c43f84450d322e3c7cc8b2a971f0f4452f8a1b10fe113422f846110f63c543388fcd1b763f5c0f688f111c24124466479995420f444e78a5f1436061c43f845f08c23f3467e8b8f173e2cec73d8b190f322cac6b28b5f1f8b2d54788c7c51f8939ee33f887b10fe1f6c0258fa31cf52e7e55083d10cfe33f47e689cf14be286c43f845f08c221ec1b186991fae2e7c5958b55046a1f447e2838716be04c46b28f1116312e7e55083d10cfe33f47e686991fae273c52f8a1b10fe117c230836316aa08d43e88fc5070e2d7c0988125051e195c1238ca6971f2a841e8867f19fa3f340c38f1515ae273c52f8a1b10fe117c230844506c62e7c59d8b8f18e21d147e590969e2342447884b9f95420f4433f8cfd1f9a061c78a8ad710fe117c230844506c61a647eb8b8f87a2273c52f8a1b16aa08d43e88fc5070e2d7c0988b8f173d42de7cc8726a16b074c35c502187a221fc226845f08c236ec81086bf0e8a3fb4859c1ed118e23da858c7490b5e1d12857c7db009642427b6c2730f65138607788a70c4e219c270865097df16043f747998cfe3da443f846110f60d8c31288670ca23db43b9879917dd42b63d48b4c9eb3067406780e89cf742447c14dbb90fe113422f846106c610748528f590709061e0c38b7097f71a1433241878dde1bcc37a86e313a236ec1e98bfb19fa286c52f8aa111322cac7e6882f030e21f473d8b5f1aca2c645aa82351e2139ee5508a5f14361bcc37a87c51f862d520c3caa11f9a061c52f8a1b0de61bd422f808f12320d0473d87db1e7242ae11a8b549cf7297c37a86f31436117c468894310f21bbc5958aa10dc60d8c58c8d6516be1f1473d8b548a37012c2a9851b0aa93dbe01f80391ede27da854c25118c9429e06d8386a14b0d8c8524dbb8dde1b8c1b18aa115062cac1e88fb10d0e36ec56b5033a0660ffa851d097214616bc5da50a5883a3a52851c879212e20ec850c5b71769427e20b83faa13b08ac1c35083857a08641474cfd86c6107467e501987f2403615c87f093e302b4054874a93a327448068abf20322ac455786e910fe113422f8461088a3c545528abb0d8228ac4f3899b07de27c443882f10846420c33f908ea1072aa451589e713362ac48418a68a1370af42005099884221bc17283f89f0b20847c2509788c2117c5ca50958bea142c2a9509197ee177c2a95087900e27b27c4c3691f1141f623b9074a033403455d89d107de2afc51589e713362ac480c867f20fa3c5443f8e13154a118422f844d1552423c35e86c9210e2afc43d887f088a2ac42e78c71192a177c40f81dd156a2adc55c9091082a21bc3fc87f105ee11040cf86b7212a1cbc04e81d71c320b5284ac71d20ea09cc5cf5091945a2674266834f06aa41d48488aad0cae03ac70c82d50fe2)) (q (ReplayFast.packedGroup 6 0x13c45aa87d10f1d407e3698b3a89c3138477d901ea22741341fc50498f922a5a10bc2170475407e54e841f10de1fec54b500b8ff6210a77dc4e11df6444c88a841f06c60f443eb8d8b10de3df48298383221642943fc88010456402c1fc904910f9402e8528363083e414c43c910d19e2407c485869d201541466c5841f10de16dc1e890a51f061bf482851178b6e40ee464903a9df71384889887f1df60f4488ac41f1c6e2d4a888c6d30c853bee1f791111df53efe1028fbea223283443d8a4b2221444e20f8b6b07a23f6c5a85111903e20647cb836317f2117c22e841f0fae362c43790a5100220d44628f83120a00e47c950dd8d8a1b1c7c1416382c6057c06d4fbf87c23efa84dc6250cea194443d850f0a164372841c2050ed1235e2ac84e90a051c1646b8704a00313b42f585309fdf21ec40c8b5889c313845504d7b8e261c3c7f544e1a1064004780909b06c608f424b8b6d16e22c6427083d10dc635ec5418fef040a2cac34590b70ed21db456b85c308ba0e6c30e80eb0bce19a2887c039007a281c11a828ea21b02b40558840a217117c86f51099fe608d45255107840a0f842655105a00a219a6b5d105016202d46b5876ea16f08143458d52a0034004841d0f516da42dc5825001a0022db45b886e3210608f2882c0b1016a1db2881c03f00761952880c8b7009d43fe2d68f82a1fb013c87dc29321db0a3c1868340a00314ec84d823d16da286c52f8b7107a21f5c43f8f1510f61114230845f15ae206440f88d1172a22ec48290ed1506013c10283e120023e4a87cc60321d301a44a9509b847a43a484d889aa1e71a2c7d750f18cea411a85bc44d21e5426e7808363092e286c52f8b7116da2c641e88f9709c235ec54182051fde2cac3458d5315ae11741cd8c65174a092462d81c30636023c7b189110182426a7f7ca83040a1b8c37c8b3b16ce1a4436986b50ece166c2ca861c9af70f447cb87d7139e297c50d873300961a0467e8d7b16563fbc878887d104242da87bc8f703e142de02586e30d06198c332850501d6154c09c85fd037242da7f7cbf70bba154a6bdccfd00963e5c381870121e221f441088c7172a23dc7f781f10bfa35ec09c50f190f23e0c2fe883b0b6a3f82270cb1916da2dc44e78a5f1436125c780873310fe3c5443d846108be2b5c40c881f118e2e5447388f709c22a0c10283e121e22cac3458d4ca1e32d7c52f845f1436118446388e716322dc433a9047171f14143f587a889c31f5c1e8836300961a0467e8fef03e217f409c8b8f0aa61384326822b10ce087414750e9847a43c4874889aa1eb0f441e48b02a1e7105c7ce50eb95fa359457a50e98dc62dc45b6908387a21f5c8748c5b10fa20644108b5f21d62a0c34a90831656149c3d98669048e043c6328ad6a1073f341e88a5f14361b8c29d83630e061be44688b95167622ec486804f0da61adc5aa815d046a420c20050eb8dc643ac6b28b2aa1d70f443eb89cf14be286c1b1870321d62e52874c6e308ba2b5c8748a830d2a43cc7d78b2aa1e7117456b8a8307c21a541028879088a1f5c1e886e30df22cec369876716aa17cc7ed8841082a0cb426350e99f9a1f5c1e889cf14be286c1b18cfd21e62d7c87485dd191a2d52879c3d119fa3f343eb89cf14be286c1b190f321d3425c8748f82a1e71b8c3808b2b173b1a245ce50f190fe1134582887b08be117423084450a76286c52f8b7116da2b5c1e887d71032207c84b88d1117624148768a83009e08141f08f93065a131c20a90ef9fb62d52876c7d707a2273c52f8a1b06c643ae7f790e996aa08d43fe83870f1a035c80250e79f022aa2872c66f0a1e438e3cf90e190c2194228dc67d0a35437e410887ca1ab3df48448cf121171b24400886ca1131b2c21188709faf180433e8fc71f421d243658fd6a0ff24e4462507d866e210a7e5ce131f4233c27bec42113a3200c437423da1aa417455f8a2b13ce266c5588a8713a22aec44e8899092e20bc7be8fcb0dc61bd437986ef155a41fc555867b10fa41f45528f4f06d20e6c6328ea1213203ac1248b95119a244c84486650cd6141411e868714d108f647d87db00963ce40768551047a13cc453507d8dde2ab437986f50dc6125c51589e720fa20945ca88cd12aa244c844908b1f6229a2845c7db0cf60f6c0258f3905221e742a885530b5a1cdc438886d08421e24404507d871a125c51589e7156a422c83e8a68a1171f6c1ed804b2116434e188831b0521422e46688d1122624148448f92a0ff2aec543907f154a3d3c63282511aca2ad283fcab70d0a198c332851f0a46045408b897d20ea09b41a78477059e0caa7e5c87f1efb20bc24b8abb1456279c4cd8ab1150e118422e845f154a3df437186f30dde21e484b88cd11a22ab447d8913120a41fc8698a6907b619fc7e58aab0096422479c8f93052243448458771047a108486cc2ef10dd422e025879f0a0a14243358fa901d60dc409b80bf10cd42261a082eb210310844374fcba0fe3f2c55a86850cc614143cf877115653f2e3ee8fcaa0ff2a1c3da87db0f8a2aac55a8fcb8a4e330c697866b022a25f27bec45f08c2125c55d8a2b13ce266c5588a871efa19ec7098fa11f9619ec7098fa110f61184857908a9efb2a1c83f887b08ba2a9422f8461088a125c55d8a2b13ce266c5588f7d076a) (q (ReplayFast.packedGroup 6 0x54009801113b546e64d291b91342459c4ce873313aa471c8e551d18cda473e01a8031239b1af432151cb883e11741b4898f004a21bc6c5909920e242948e4c5b720a9446e018802f2235471e1de89cca373459c4ea89a513420054009801112fa004400a801308ba26e420f8369131e00944c489bd077a4074485838307f221f4750904ca2cf46f48dc847508fa11fc051801322cd46e60088013002a46f444388951126008c8dc87210e3e028c8e3898105a2104c35987f6a38f0044009801513b6269400a8013002225f44de91c5883e38da8dcc011002600548dc89daa387351c20651c185a2028a256c4ad0ed1405e3789016a37f03f432951bd8026004400a899100e601c403a888f110a11d423f889511262ddc4ed8023137a35bc35e86b71dcd46ee4598925086546e677391b79ade26f28dac7210d6946ce0bd86b6a363005400980110d7a1ad477351af8d0e04627f2c44b1fc93a762308e9ca35b12940c884a0a3571a3433251a9903e1bcc43d51a786663a8441e51a588ca2e528d1c70118994686134919f86960caa8cec6e51aad466e20f886ea33318043a5519784ce11dc1d851958fda103a8c9c237084a0e0a8c8cbb5231f2e548c6c4631d4221f28c2cfed10f621fc4c78987004a21e418e8e13230a1d128c5c59b0145462616887f0a30f114c1cc5185836e2eda8c1c205099d45d6017803322e9460630c857ea2ff1f448bec2350f1945ee38b80a2a2f303ac0ee8150a2ef0774251517586ae0ada8b9c7730eea22928b8c073005e00cc15982b706420d728b7c96d1aea259a817c031005e40ba8b6c023225625b28b5c15b02ae07241055169806a00bc03a8eb58af63ad42bf51679e5a27128b2c7a301e63ea28b1c7fb004545862f686b8a2bf00c401781f9021605428aec1cd0415456e403842b10e93d7643386550ca60d9c1b284d50bba3d728acc2510eee0e7407d88aaa2af01e403b8814a2ab144c28a8b96a2a71114206515182ea1ae28a7c6190af945362748538a29719cc3768e14a29303d4542514788260bdc2215145881a0bdc2095143838e1d9a8a0c33b0fae2102860c6032182254289fc42d03ca129a87cc86f10da10b421585af21f144f63c6913b90c60e0a89cc485081544de2d384f8a26b292400c80171369251e43386a50d52139437e85ab128d44ce35b86bb035a16f403e5131885e201c437512d8eea0d94433512b8ee21edc40c879f103221ec2ee912d007e21f489581c50f6e1dc43fd910d1076233445a894f128a1e2c2ee84d50b5a145c3778602a25f1a0c331512d90321edc3b887fb107614f43c5512b86323882894c86707360e643bb80ed224f03c45cc5125883e0e12891c89518d144860e78118a23f177482cc1c51729414e1cd83190739414631385070ca9407e06b836707090fc6029857a80b30fc420f84e1047a016482c882f20a13efe00c801b00850166270823d07de0fc47df843d112e107c22e84451ad6407c7ed805915a9407e270823d07de0fc47df843d112e35ac20f845d088a2b3402cd01f00b2414a80fc3ef07e23efc21e84e1203e08f288dc20502b5426e37e8c949f7f0fc420f84e1105e08f47df905120b31a44829ca8114f23f6e1e88fdaa0a3107c1b18733079e1a3c3418a0d20a63e5c5a98a0714962c3c59090512136416288cc627114d3efe1f8841f089a3efc87a8fdb15f53efe1f8841f089a117422284e1047a225c7df901f912e35ac20f83630e66048c1e78055220e28348298f9716a6281c525901f161d441e09188971ad6107c30c8d8b10de1af43fc87650ede3b6c10181fd10b60d3c1aa807d0a023c1c32185ef002e03a27dfcfbf1fb60ed41e884cb040a2a0287fc6810cee2ca280fc68120a221ec6c59059215e43721f8c4e1105e08f41f88b711f9a0f44348901f150543be05680a70aaa28ea80fccfd139e297c50d866d089a117c22e84610d1e1a0c58c8b2b0fb6012c80f850f0a162344047890512320d047c9501f8aa615445fb90fe80b308141f084cf05fa11040d681a90ede056c30c80589fe7185c3b74fc5840a0f840ad4fbf95f62b348838a7887e30fc45b845a9819a03a21f8c4e1047a0fc41e890ef0dc60f44226845d088a0d8c20a841d0836286c4e78b55046a1f441c38ff301aa2c142d4889701ae3efc80f86fd212e3e0c802878d0b6a1e3a7dfc7650c8617cc30c84f116323c463408fe087e3297c270823d07e20f4487745a995ae2c145418897220d0fce1aa885a87e3286c4e783f110f60fcc20d841d07a20d8c7888fbf212e3e0c46d85a90c5a18ac06d909d114d3efe1e885db0d561a9c43086bd16aa08d41c380d522313c461f88f110836117c230841d116a25ec43d882f1f8a20a2788c87b07a2113422f845d06c6208c2ef8f1116aa08d41c380d515ae2c145958fbf150542ae59590b715053c4620d836307a2407c5aa82350fa20e1c06a911f223602e432c43f190f60fc41f9841b083a117c230882f06c63c4485590971f0622d44bd85a910c218b431588a70456087c7d48828a15721ec1f985db0d561a9c43086bd215603541c091189e23106c20e83d1089a117c22e846106c642ac06a80d707022d54788911f905e407c5aa87d12236219c80287751206245488ec25f06820a3288dc8611c92190a855c3d106c642ac1c351198c86) (ReplayFast.packedGroup 6 0xa1e4d091fb137200540098011131205a44d483b7211a26541b08071006200bc1cd80eb117a0a1c13f83e702a245de0ee820b0396071c8ff48bd884e07a4251428782d226a400a8013002247c491289b113420d840b489a9076e47ec4dc8671073603ec1cc9207211a263c4c38385050e128221dc9a1244a26c48fd89b9211a26541b0816913520edc4c78987088e105c21d866d0d2626b425181e903c637741c28c650736128405c8281050f0a1c73a80db11b2237c46688bd009a425221dc16900e601c41f7843b1352105c4d08447244a26c48469177132947fe0b489a913420edc00a80130022128c67c841523fd48a60388031005e1a1c913c15322ba1992912d08d132a05a44d480350062005400980110d0e190c911d1ef13b548863ef87aaa43f316c7b1521d86c20edc68b521b85a2104a90cd0c90099485e47e823aa42b17743cf521386c20edc1cd5211864a1fc2907c90504b5483616887f6977f0b445df520b8d7a1da28bbc3b7006200bc900917702a5482621484a0a40f0d841db845101fa0e6a812c2312049481638a8dd0850f0cb4123802f00661ed414382b11331480e380850b0ca133e61db844719f148064d0864506c205a44d483b7002a004c00880eb0242073c1cd81d5088e47fe206895ea3fb1dcc4555181806a00bc3f19180a3f742344ca816913520054009801123f31a448fbc9db1db647be35e8cdaa11b00540098011131242344dc91ef0d7a47d44d88679134242344dc91ef0d7a004400a801302d226a41db83611312276c8fa89b101ea10a480f83831d360e6c829839d08a2084435e91f51362263c4c3803500620094321868f137a26b411b87cf20a2229c4558b95118a142c8ef51f5806a00c43418642a3e721fc62d8704a3e310a44ed51ef802a004c0088169135247a666d89daa11b00440098015211a276a8dcc6e51db1423600a8013002226244d08169135207ac3998361076e263c4c3807300e200942148e9b08860e0c76a8d05088a111c227845112be102c206908d0d923b9c5da817b172a47a44c0508d83d619fc4c78987004a358443a874b0baa42328b3c6ed206d05a64e681691339251e13a87b282d326848b389d523720054009801102d2259c4a389bca3db103435b91eb882a479e35e8870928f251c8e351db8bd61eca8ecc5db0d55251e11a87d1077a0d841f78497131e00948988387070610c48e78bb519e2231448a88e9127247444a380d702ca476c430917f0f1e1fec26c84f91e7239d41a051d188ca0e6c0e1887ea39f20147ec91918b6621b24a3c3bd046a0d841c18431070e0fbc4749191128e444605d8164928f0ef4898802506c20e0c218898f10da201446288dd002a004c00889810ff210541c38497130e00d401891111372036c05f80b9128e0e6c829895b088a3eac3f7840d0cda1ac43215111932a263c01a8031002a004c012801101b61a4405f89472222256a8c8c995077a08d41b087d1070610c420a83872262125c4c78987006200bc00a8013004a00448e8886b22fe3f643ba87730b6626044528bb501720e6c829844520622e54205840d1372173c16882050d22028c0e7815282d326841de91b907de459c4ea8497131e261c01a8031004a09fc8e391910d7a47644d691cf13721b2436586c10cf6190c4de87cf22623a7c67888e902d2479c4ca90310d0e118c62a89b0a3cf263c4dc86cb004a1b244de913100d223146788bb50d7a00d401886430d8226b409186970c8a476c8f38009001a234a8f3c361131e261c01291eb017e22ac26c84df0a9615442fa812723cd47ae43089030d820d844c78987070a21ac3c584f311aa03b41ce9053026a2e5412d87391929476e1b08987004a219c8968773114a03b406b80caa39f46448b389d5238e26848e791db137947a62e791c0a3cf414c5ca51dba3b226b43e783bd04fe0d8424b802f002a004c00880330d061a444d8897701ea476c1ce839b1392091c1ab82b10fbe25b43b8850f1c2e21e43cf51e5885e27428edc7d506c20ef48f08e9b131e261c01287fb2262476c40f8ea1172a23345da891323c716bc81951e188ca03c41cd51df89ee16bc2a551db8faa263c4c3802510f621f441d81c508c617dc2fe8bb6a3b31af400a80130022476401191db0d1e3b6a8eec3e52235476e35e83bd06c200d40188015002600444dc8643137a19b43498685225625dc4d889c10dde03d43f0887b10fe39ae735839ca3b31af41de8361006a00c401780150026004401983570fc645d415883e5048e25dc1ce80f513ca46de3428642a34b00d401786190d1215fa8c8d1c723720fbc8b389d5134200540098011236e0d5c8c889b9112e46944bf91cb8fc638a28c8d1b7002a004c00891910cf619fc4bf89950fc6472a8c8c3bd06c2263c4c3802510e221b47528e9f1fda10bc4de8805232146de00a8013002246dc01151a5937a09fc1de8361131e0054009802500221f3c438886d226210c43fc880519e223145da88bb10b6215c2f987df12da1dc443391d9070e08bc3c491a50a96153c340804ca34b263c4c380250a1a142445280c50736414c8d251d98ee2242c1b08987004a02fc1c0878f09e6229412a821f07320c5415f51d78dd221fc352844523ab057420651d3886a22cc49251b9802a004c00891b913b5472e1f29174a38f))))) (q (q (q (ReplayFast.packedGroup 6 0x5400980250022218443187750ee20e0c1c389c1032a1ea46788505114a035c05c89950caa2794817c687205d497e4de82351fb2417c3fc89c10f521eac28282470a960a342f9925d865a2162929c9bd002a004c008802324a6496e3fd89daa4b313cc3b9878ea4af261c012836724ab0d944525253802a004c00889bd0f9e37344be823504fe00c43c98bd90f1a13cc27b89c110c61dd41c1838713b6065420a8013002200544be8023137a05a44c7898700e6009420f91311ade257c67886bd08de32144528edb0756035c139899506b6051c263525182d201cc00980a10bd2179444787f3090a0b52927c16909061204051524d8a0a380a925c6f90ca5491e3088854a3bb2fdc3034287916e0132018c013002200544be89a923ba00c491191f48063477439980150022004c4c4803112ee26f44be89a91b9a263c01289b113b610a492384450946079414389d519b62e8491d91312493201482a4287937a05a42458287110a2e8c44889c8a48f00540098011136225dc0b4924713aa0eb4785888ea48f1ccc0098011002a25f44de8169131e009466d8ba122621af44028edb0d1e26b492390551eee3432923c98f130e0094312923b0d8e480c22a924388ae2eda91dc6f910fd477600a8011002626240188977135226e48ee8013002200544be816924760eb28eec9b9002a0044009803112ee25f44d491dd247711144ed84291da947760b48011002a004c01889b91c76279408b897713b631660098011002a25f44d4807300e2110c62c8ee719b5316621489b9002a004c0088ed5130231644af840b05a2028c2cd87192362336a62cc07100220fbc2268c4902fe275435e8c589c7703ac0098011002a25f403980710c8a046c78581d5039e49144ad89db08861adc20686bd1b162692018c013002200544be89a902d200c40178e3b138247743488687137226c4921815101d6042c922895b13b610a44c09247075609cc91d80a2a48f26f46e68169005e00540098011006611141d484a1065a0ab44b38a0512be315424289d4a48b18943728652a48705a403881470416072c1d651dd8026004400a897d23ee26a271dc013002200544be89a923ee26f43b887b90026004400a897d135237344c78987006200bc01286910d261a1c4dc89ad1362143c701879f048e0c6c71d815101d6414470b86550de21bb431488d11156276c21491789c7705a403881470416072c1d84dcd802a004c008898912fa37341e689a89b9b0054009801113120ed44be83d3132a0f444cc89bd005e00cc922896d0f721dc46e69243055a091c3d18e3b0d261a1c4d6850f136138ee4de8015002600444c4924512da1ee41da897d07a226643b8802f00660f4c4ca8dcd24860ab412387a30a0a47744dc8169006a00c40ad902f1db607744d886bd0a1e1d2c71d897ea48700c40178357098a490c0ad5245876a00540098011131225f41e8899907a626548ee816922f6387a6e6c015002600444c483b512fa0f4c4ca83d1133226f401780330f721dc492286930d0e490c4d689b106ae143c6e682aca48b004400a801313120ed44be83d113320f4c4ca91dd137205a4018802f02b640bc76d81dd13621af43a286e30dde30e44ea5243802a004c0088989137a1dc43dc8795005e00cc3498687135a1f944d8850f1b9a0aca8eec69123b945ee92189b8a2e300bc01982b3048e26f40b480150026004401191711c4245ea921c16922be01c400a80130022111423d846f08ee27540bf80a310fe315437489e512b6311c4e2524188f6387a91fc10f0d16199a91ec695223548ee2cd886f24731fe43f75237836e06e443f523586460d72919c3e12463043c642522f821e1a2c635522d890a223a915c3e1040a131a912c0eb1909480613b83b2a3f7224c6bf51f18d7a21b28ccc1fd0ecd45ee23d89d4a2ef0c648bb5179843608441c15177861a12828b3c5b70e853e56482891693431acc3f7443b8d661fca143c71522f505a64ce8287134205a44d4843b13aa114c7ca508d88a60d841db8ca4850f42344d681691352268421d89d508a60a1a846d08d0d2626522a6c601108110ee0088015002610ec4af91fb211a26540b4807300e200c4017854d1f2a11148b3922b02a5459e0b49225136201cc038844324013e564d091fb211a26541b0816913520edc0388031005e0e6c075917702a538b62128f949c4b10941c1893b85ce12823d8c2690f6115364d08169135248944d891fb137200540098011131219c41db9207211a26541b0898f130e1a4c4d68287089e38b42a680090c5203ec1ce86530caa1bb4287920f11a11536338898f130e389445c9061172a01342fa850b22ce42542a687430ca246643e785b30c4e237c49d84fa9c4b263c4c388db2332459c7129178a33307a424d80db070945e646d8015002600448bc80db23e20e128bcc063084e0e14253819723320cfa716c16913522684008801500260a1c2279225136247ec4dc89890ce2481c8468995131e261c018802f04fe0f9c7169061172a142c8b391790cad38b60b4827f07ce004400a80130876257c143844523f642344ca807300e200c40178e2d01d60544915c20b038e47fe221840c9c5b004400a8013050e11144d09225136247ec4dc89890ce205a44d483b706c2261c012839d20a2092445386291c59) (ReplayFast.packedGroup 6 0x5a44be83df12ce26f44c4877122fe45b44ea87f90f2a44ac50689c912be260423789cd22ea0b4465b843b082545d60b48011002a004c018897d07be259c4de8dcd141a257c2378e2f13ca1e5413b9175022e0eca65bc16908de0f7c168834f0656215c42d83a7196e1fa28bac16900220054009803112fa0f7c4b389bd13121dc48bf89810ff23b1405149cd82d2004400a8013006225f41ef8967137a26246e68a0d12be11bc3b8917f130238bc4f2916d13aa44ac4e483e112ee08d424b8e0b20be16d444b84b91372102c20682d102f6028c2e787190b3627348d886f5230945b60b4847b137a0054009801113b61fec4e491699126221a717c9bd002a004c008803102d226243b8897d1b9a0f7c4b3917f046a1ee41f089770c8a38bc4ea916d22d2256a8b6c16908f626f400a8013002245b4390888913b6224c8b1516d82d211ec00a80130022259c4de877102360ecc12387a1051a221c41a8893139145a60b4847b137a1dc4312912d10ce0d9c8b6865301e645a28b6c16908f61b8c3728889112a26e28b4c79502d2263c4c38013004a194c32880eb22aa0ecc18482769c5f26f400a8013002200c40b48989092e25f41f0897707be259c11a87711b9a45fc8088e2f20be16d44c78025139a382c07992371c2e195c09a851309f2036483f4e2f802a004c008803102d237341ef83e112ee125c3808703139b26f400a8013002226243b8897d12ce45fc3dc8169071a263c4c380331c1627343d0887d049e24ba4e6c8191399382e4de80150026004493149cd931e261c4128b9512aa26f411a905f0b6a00947e1880b102710c406c838a806721dc00a8013002226244de87b912ce25f44c78987004a016467e8fcd1f8621f2018c03102d200540098011102600cc4ea847b075a0eac4e689891c16221c123816908f626f401a802f002a004c03a801111262254717896d04ee380c050850522d938be8b489b902d209cc717888ea2db187c2bc4e2f81d60054009801103ae19748b680a29c1700c40b4803313aa11ec00a8013002227341d680eb0756382c44988950fce26e4139888f03ae028c717916d8e3e26c4922895a9c1700c40b480331afe27524e6c9cd137a00540088013006205a401989d508f6387c4b6881322da008c1d58247075a380c2828e0aa2db1f8c8ba4e0b82d2099c0398035005e00540098075002220bc40b8981111e075c05192510e4615dc3498f0a806726f48e388130062005400980111c1600cc3f187e122d946f689580229c17273400a80130022259c4de8e0b00461f348e387fb102614ec4c780251ade21bc0cc897d22f744c48e7917f1fb201a43b9915f927a13e2705c015002600444b391c7102600c424b8dcd137a05a44178e0b0fba26244b6877112fa28348bf895f0ff211bc1d5824704ee457c19089b9112e186442d5171a42209da705c82f238e204c01884971b9a05a400a8013002245c44c48e0b12be11bc1d5897d048e457c91e89b8a2e320bc8e388130062125c6e689bd02d2005400980111c16257c2378c850756091c4c487d112fa08d48af828d13720cb48d28897023607f4267515f937a1f444c78025046a473c8988ea5051a232448c834106220c3c43e4e0ba38e26f46e68a0d133900ce4de8169005e0054009801100660acc8ba826b048e008c710896c96ef05fc35b499185aa1fc2409ce0b002a004c008803102d201c44c88b770d0626e4409844508de11e423d817f13aa21fc37186e912b6446e31986b690272ddc34180150022004c4cc816900e20eb408b865d0412223c4ed801500260044817841510e21af477388130d6d40be26584c710a222625bbc013002200544be81691db61af44ed8d8b12be11bc64281170022004c00a89db1db61af4038887110da10543fc840d1302060435887ee933340bc0b44991806205a44cc90a7132203ac8bd83ac932300c44cc90a7137205a48af8015002600444d8897d135a26444ea847b075649145bb895aa14f1a4488d4b77802a004c0088989135a46f40b486e30e3e385c05182731381264682881231b9a26f44c78987002a004c01280112496256c4ed913113223b6c34889b90dde3a943298fcb1f4222cc4328629114a237c11790a693230044009801513b626f435e86d310da26e440286ef2309204e4c8807100e601d45bb8011002600544ed8415080e21bc4098980934b11bc8e14999802a004c00889b11c1600c40b4897722e24924075811b1e160ea40e781c91332276c44789d5249647b44ad49998026004400a897d006237344de807300e226944ed8441141a131c14e8998a49718949255249802a004c008897d1b9a26f40188169131e009464283ad134a111423d8cfd13aa48ec62a89db2262107c4389249233545c60b4801107560ebc23c811a9c1727344d68031137a05a40178015002600440198e0b13320acc133826b22ea091c4b680231c42380c8b889d50a1e0eb44f281171c5e028a705c99d135a494c6e689bd0f9e00c400a8013002208d492c925f09ee382c3c6926124c744c44ed4e0b937a08d43fc8011002a004c4de89ad04fe1f3c0b48e0b12da498c1d582471c061504147526382d211bc23b847908f62694051823d112e491a705c9ad02d200543d487ab048e0a34147832d0096382c8178994a4c326f40b4898f130e)) (q (ReplayFast.packedGroup 6 0x196c32152498b9606b403e4fb78c563eda91ec70f0be148a61b788669eab1aac35181bd031a3d52911c8ef02c9484630c868f0ec947fe3ef8cc8a3f3201468e51f7883e10bc233891b19e147d67d087430e8a17d40c88bb6a3d311f444351c79462006400b801b13b9470643891b18e72128a8d2c87d18b648dc1888b94a31721c484c886f07f20fec62d84a3094216dc5da830b03662e526fccb0515de37e456b51858fbe205a8c0c619112e1dba8b0c02d00561e4a899c7ab0f5214841388046a20f1e0c89d50a7a2c21ada4bbca250032006c00b8976a0db0d84647505986c20edc1cc4ff7835203a27facb2321522b7a7f5c339176d3efe26a906c802300448994d7b802235ea7aec0111f7d3cfe0088ff49e6300447f54f2f80223fda793c0111e613c3e0088f3e8133004404c4edb80223c3a759c0111e5d28260088a08812f004404b40438022010a04dc0110135011600880449cf3004479340478022011a510c01114412ef60088bbc9c7700447594bd580222f5203ec01100f9382e433886d1d4a39e26f3c5c90a05373637c887a996f16fc2d049ed8fc21eba4e4c69302a527162dd859e9383067c0bf49b1802226c24dec3bd1acd26e62ea905893632064510896c935310044cec21904b526663818457110126563778742931f10a443a41698022011402387b50f721eb44b640a397e6144c03ac58909cd01c63b88033006200d403840738caa1774329403197b227b401840719f522e5414682eb176900d61278ff10f4100ce1198031845a2eba017c3df08de387a012c011008a010c1b0836313ba376c4af4015845e0d941c3401381ea04d2008c99d0022004c00a802513b619b476d86bd10da009401789b1006200cc4d44031806205a400a80130022262433c899507c2429a017c011002a004c012866d1db626044ed89bd0ff627243fc80310da605a401a802f00ea262401989e1216e25dc340897f234a460430c87dd0aee441c291895f249e167c65b91c10fe900ce00880150026009433691f6806305a400a8013002226e44c48ee90cfe26544cc810f07c248a2012c9c50022005400989bd02d200c4012899512fa0f8c4b3823507c226a44c48cf712be00cc4e080710746493c3d985eb1bcd01c60088015002626f40b48031004a26544be83e312ce08d41f089a9131233dc4af807300e2263c6e687f91d8a4624051817b23fd373600a8013002237324c7c011002a004c4de8169006200944ca897d07c6259c11a83e11352262467b895f00e201d44c7840d0302027c2cf8de78fde1fe46e6cba113b5263e0b48031004a26541f0807300e2110a012c99d1c16004400a8013024600944c789da98b3073c08d498f892e00cc4e08031174226f40b487fb13920fb44c3c7df190500960088015002626f40b48033138200c46e6898f130e00944f083df1312259c3e8823518b20e2c1c180d910c621943c6878f0b6a33c492b925912fe471c3fd89c90fba3f3c3d589b1048e3d74093828e98b3373400a8013002200c40b489e1131226f41ef89670fa208d44c7802518b20e1c06c80d71bce21843c6878f0b6a13645da88c5122a24e427c804b1e720a3c186925b0681379e00a8013002227844ed8dcd002a004c008803102d226244de83df12ce1f4411a898f130e0094506895f08de379c3c687750ee6473c5d74de78022005400989bd141a257c20a87f910d62604206840b02ba0b443f785810d52256c0bd918a98b3105400a8013002200c40b489e1131226f41ef89670fa208d401989c1131e0094431886506c61e343c7895f0b6a11bc8e3886b0ff610c44e48981081a102c678815d05a2495c92c84d712fe1aa4795895b0a4a05ec05149d5884a08dc1c549ad8c4a379a019c011002a004c4d6895b006626a48d889b912fa47a400a801300221b044ed49ada36226e400a8013002205a4018918512fa0f8c4bb80331352276c2148ed5088a26b462c89b11c7600540088013006205a48c283e312ee00cc4d481eb137a262401a802f0766091c14f8e030a0a15e42f987490dc61bbc44789d498b326a40098011002a25f44dc89db08523b54222816918b21a1408b871d0cc926b601989a90026004400a8169006246144be91b113720f8c4bb89db08523b542228795135a316404f81170e3a47b6299866a935b26b401989a90026004400a8169006246144be91b113720f8c4bb89bd1312276c2148ed5088a26c471d850f18ee380a8d8c9bd002a004c0088169006246144c487b912fa0f8c4bb827f006626a43b88dcd071a263c4c38025236247d476d89b10d1e26b42878e030f3e0c6c4ed8429203e45e412c8903120e229c313905117e633840e1808ea36300540098011244546160088015002646144dc8967006626a46e689bd131e00944ed91b1024625f411a8d5f08522014403838b07063a948e1c3671ee546c61f68030a30b00cc4d48031002a004c008897d23f20fb28bac70b1ba145b619a8233051938be216843b8d8e21c2019c9bd0ee21e540188dcd02d201c400a801300220f841ef898912fa25dc4b3917f1c5e27948b6843b12b600cc4af846f196e060420689db082a21c435e91f51dcd32de0b48013013a045c900403393aa426c00a80130022259c4be80590066273637f887e8877471c0088015002638bc4f28dcd0062) (q (ReplayFast.packedGroup 6 0x92c4554eb188623ac41c5527793b202944c688c519e222ac485836524e30afc10f50e9a1d21812882c9510c09433633a8ce0a13b05f435c4ced816602c46764f19899e11d42204d6d86c20d8c6b68a309c83399413a4d4b8c8a0e346a58e41092e0f9a720c645071a352c1da8093012202541f2907514723904746c42914c139061b080b3016202bc4de8385045203541588e8d02a536c621483849a9702c405780911cb1227e3fc8ba08a0f02c444f85070ce219d45248a3d1ad629346da8d4b0f6a1f2452c9181147229846d98d8d974228b26a4c0b3015e09ac1f182b493430d9484e464d88c6208444045079b6203ac44f80b1015e024c0488095149a36d4720887f0a0e2194326839101ea31bc5128a3902b2054c1f280d51b1a41d2326cdb10a0e1934313862910ca218444f8a5113421ed45268db51c82352451e887f10f60c740e080930122025483a8f190bae207c2a58a5909e21f7c3218a2901aa49a278cc9d9014a26345ca88d1114e239411790f10f1e0f4c27880151b2703543214507913e29445268db51c82352451e8db110fe21ec18e81c113b202940498091131a02549018651172a234428285071b2628c43d9907504d644b451488ab07a208d405c8367070d364e4ec898d19df03ec1c991049343352444f8a511b6203ac6c988770c8a02c40578093012201ac04a8a4d1b6a39043d485050a6213b4328801f09d221943128643148a035407486b520ea29840ac8f19070e268411a8cee9cc300cc1474d93816202bc6c94e5982b6056406681209b6339646a48a3d016a02cc73086bd219a298452c8db110d9398672c889f14a2390473050cd8d7a36bc3698a490dde35a272cc7b5113e29446da8e410cae194c282886110ca43345148093012202543d99075048e09ac72c8a30a19b227c5268db50126024404a90cd0c86035483a926987a23512866ca4d09e21e3c6dec2351459352644f8a5113b202d4057898d0a7629346da8e411b7a1ed43f087dd145229646a486570ca621ec28288610c52189c40f85770a3213c44a0878f045a229a6a4c89f14a236f43f08a29016202bc07590cd076a0f6c6a450cd81d629443ee8a590fc228a43da8db51c8229344ec80b1015e02940498091131a02548668a2502a603549348a3101fa03ec9388fbf10f6208440f8b9520ea0054453527181aa024c048809524e241d2934c0af0162054c06a87e114521ed405a809301220254934857720ea13c4938c23524e543360758a511b6a390452680b5015e03d407980ef146249a48668576a4d31e9c62883b2a19b1f7452c87b509e221ec4ec80a5131a208440f8b95200a1e2c3fd8a609b7b227c6da8e41149a294432289d9016a02cc05780a5131a15f42bf850509d213c46de86510cae218443286290c4e03ac43d887f088a0c740e090cd144a385451883b304d628a43e8878b0f1e1fe41168859114e296440f8b94a19b02c40578093012202540a9815901aa038c83a9133070e28c411a845314520f9451c4e41816a02c437186ef0ece29226dec0b3016202bc0498091012a0ed46758a2502b2056c066812112b209c483a82b507a228a26c9c3b502b233ac512489f9b26293444f92690d7a29249388a609b2719c452492691499356e3698766913f29349348a490dde29349348a490ce2191404a80910f721dc43ca80b1015e0294049898d219a289444f8e4101aa41d46ad80eb02b20ed400a927b0a26143c28a8d93147a13c46de878f046a28a41f19267179a28c26add269149219c43dc8771016a02cc32b887b1b2620642788d5b14b139064ec80b1015e02940498091131a02540a9864301d613c4329907514c21e2c3c786290c4e384c4038805045e2eba44fc77124ee1e3c516822914921dc43ca88770c8a02cc057822f046a28a493d850f147a36f43f18a59113e38841f28e40a4f72764052898d0ca2195c3d190e30c52189c18d882318aa22ac93cc1c111a149de43b80b1015e02944c684f11f7e364c32b87a321c603ac411889d02b22f341f08a30a4d349a46b550cd8246293443b86450126024404a8a490e5e433493b84f11b2619443128f590d6e291293bc7b90ee22764052898d0f161e3c1778a611a5244ac7098805202231544128069176a254c5ca81c1246e385c93ac6050e91433652687b90ee202d405980930122025432184f120ea29843c5878f22561fe411a8a5910b6216452a8a291e1a1f8c86652718dde2764052898d1c2621b4694901118aa201c4028825202e2eda6a5c8770c8a025404880b1016a1d9c39886990dc649c46a58a2ca4e71e3c4318386a4e319e45128733016602c405280930122263404a889720ea298452c87fb226221fc437886d088a105421884c720aa0f948e78a28a4d349a4516526f8afa45342bf526d8a7249ae27687eea4d349a43228d4b94c2268651c8877016a02c4048806d00d602545d08cdb08861fe435e8a550ece1b8c398887f1342352a934c89714c244ac52c52679c06143c51e8e210fc62962932c4191581498e1ab88569433219450c50cd97224332930c2d30fe9497e45a897aa4b71bbc43d86510bbe14625ddc30317762ef292bc487111d437e18790dea4a721b44388801084633c28b2d0e30ca2195c41188610c4e18a48b252518f062022927c67719c1196e35c86b5019e) (ReplayFast.packedGroup 6 0x313428286610a4e2944701824718de21fc5ff8a30989b33946118a59118228f43478d71016a266404a8a65250a02bc0378eeb0afa167c4228d509847230451e868f1ae202c405a8767133202540488a65250a1cc45268a61015e01b4037882f2256205c52885271dd6167c6a8499994c233940498091012a224444a8a591b0e28e2460c8c1146a26641b18a2c9333298452e8c4d1b6e230451a841918922664532844d184636360c984a2987f03541c28a2c915322a419f48c1918229944cccce511223632460ca5d118235c405a80b1133229043418c3f0ecd34fe2148361070926666728877189a125c44d882f14c223046b8873313b202940498091012a141c33a86910ea228941ec887b10fa266438086f9088a11548c588cd148a252448986b5178e36e469f88710b6e1b34031913f032e064c65d833e9b7335c46728751178e1ad4530887d088a21bc69fc41514aa4a0c20548c194aa33946c68db914c2313469f8a6119ca363452e918511222994526882f189a125c05a80b3014a024c048898d012a21643f792970cda1a443418a251482398452887df20ea28a489890af046a473c7f88eb111814a5e6b880b501620244036806b012a01bc3b392850dc6167c43f801f088611140c0840ca30b1f3c5264e6199ca297433a889114ca141c3a88d710126024404a90a3148a1ad45e3859d1cc22562851c6250df23382730c50f14ba1f0c5308675189a1ccc052898d012a01bc1698bd70fe2167c3fc92970d3221b4216842b149a477c82a4d8d94b229846268093012202546c3d075174629326b5c19720a931366728d7114c2276405a80b1015e02940498091131a025451c8895112e299452e8a59189a19b434086750ece4a145128a410dc6291485b8a3110f621fc75f881f1b0d31365308ce51472297444a8a65112e29646b889d9016a02c405280930122263404a8c4d14821a0c3b392850dc6291443d887f103e20846b58d8788ca2e5483a8a4d23ca35bc6bfc6c70d8a2ed26b5cce514722254532889714b229740588d71016a313452086830ece1b8c43d881914a221fc2228821103e02440498095250a29140578a31216e28946b58ce714520f6c02590629ad729846728a39112a299444b8a5913b202944c688cd1afe3632626cce51472225c52c889514ca297429d8d7113b202940498091012a191428386910ea2289462687010e061be45228d6b10fa208440c8a55172a294435a859d0a62361c51887b30f52370e13587ea9b0f27644c680f5078e41441cd836b06da229a6b5c091012602546728a39112a299462686f9148a1c0c3808a5d0a0e1a445128751112e29643ea8d7113b2029422288791ad628d435a86b71b0e03d41e38ebf20a22e5452a817d13b2024c048898d012a16744ac820f05a6229c2058415203e41d26c3cce5147222545328a61112e29646c690df1b0e20f26c6c9d9014a24ba6b5ca6114ca29644ec80a5131a117c7be88cd24a6428c0cc8d8710dd31366728a39112a299452e85070d2228943a8889714b229844ec80a5012602444c6809510f621fc62688211ad62914312929b1a762334047893108ce35fe7be90dd24a535ae6b886b70d6a35ac52a8093012201b403587f11afe0b5400e817e9aff05f494c4d6b99ca225c036806f102d33966b88a61016a02cc058876b0dc635fc3858a6519ca29646b58a3910fe111442d84cd0ff238e26b5cce514b2298405a80b310b634fe3fc8d8c99cb02d40588d710ed635fc3858a651ad61a0c52e868f147a1a4451286e3012201b403587d510f621fc40c844514a2339451c83d918de11345188a351a7e0ecc2218d9b9b86046a672ca61016a02c46b8876b1afe1c2c5328d6b0d0629043718691144a19b443f84450d321a3c51e8733016602944c68ce5099e13341da841510de20044019055032e064c09d8135009603d451483df146135fe6b58683148229743478a3d0d22289405a80b11ae21dac371866d13b202940498091131a025452286251afe29643ea8d3b0ca6338432890bf146203cc0778a510a16366c123826b14520f6c025828f05220cc45ca90750456229a6cdcd6b0d0602d40588d710ed60254048866d1482024c52286250dc61944282868f147a33843d98a509a7f091c1358a29009634fa6bfcd6b0d0629040488093012a29143128a61016a02c46b8876b0e6229743478a3d0d222894371866d13b202cc052806d131a01bc6cd8d7f0ca6338432890bf147203bc528850507b2336442d885d0f6621b44379185048e06643628a29149a012c7304d7f9a7635fc5184d9b816a02cc6cd52a790fe4a960e08652a5473afc8f28bb699cb02cc058887119ca21fa950c3c3073d3fae1998feaa53f200c19c883ca53b1b8c44252398b0248e275fc8211d7d274621589d0a53703cc3818652a0271784809518b93b2029422a84571729308e4ec80a5131a1064226918a87ab012c1ea8c22a53329543f892838b3a4a0a94bc7f910de298294ac41910dd4a4e21584a0a52317542f0883aa51f114c5e1528d8b3a1ad2945c05102754a263d987a9053e1faa942c0b501624a143b35287990628a2942c7070a0e2902941c2d312b14a0607881e1027149fe0f08744a4fb0bac250527b87660a7c1d64daf82fa1042687cdaf118619c46875277931a029446289d924ee)))) (q (q (ReplayFast.packedGroup 6 0x29742838a651182292433f888f0f661b8c28285271c2a2902283c0b3015e024c048809514ba41d428387b50fa21ee43e78d7d1b0e28a45288a3d14622894675836111860e0c20a89a907360e74222845d048e28d41588223081526a607580f517ea2902461c5071b0e28946be8a3114ba1f3c51e87b914a21f4451487b5016602bc1148d2b0562091c68980f518562902283c0950126024483a8a5d250a02944c68507144a0f4c4618a29046a26a4430886522fe1e3c1c1838705e216d426c80d900d2232449e891914c213e43fd804b21da3ce24d4c9a914a20254049809120ea230c514823514ba230452489d9014a26345308ea52262473c89688c519aa218c1b3917f11561fec92c8a591bca28f266ac98d014a297404a8093012241d44608a490a0e28941e98a6122623a944618a29239e2314896823513b20e1c43380d723f926a653089a9012a024c0489075118628a46af823514ba417c2da87710a0e28944608a490cfe2764052898d1d4a44c4895912d10ce33c40348367114a254c26a92590f3e208c7e1860503c21bd43a449a9812a024c0489075118628a46af823514ba417c2da8507144a0f4c3b88035118221dc82e886509b20e0c1c382f101b2035c93b48c3812a024c0489075118229249428a3913b202944c688c31d3a343c4d48a61203a35dc46649a9a50a28e44608a4914ba230c6878507144a0254049809120ea0f4c67e8e9d06c609fc4ec80a514a23354518845d1e2a2e941cd8c650dd23a845ca88d111d6241483389a899ab4a1451c88c1149229744618d0f1d3a0254049809120ea0d8c2838a2507a6276405980af014a01b44c683df19aa34843f087df0452090c51e8a59070e4964107910b01ae2e5a687c8c1149202cc05786f3192a3c5443d8a511462207c66a87df14b1230e04a8093012241d452e8507144a2304524867f250a28e405980b1014a263451a8a611d4a44c4461808b011a1bcc62d8c711fda325443d84450d9229442ef881f1192296449887df08ce36cc70a886f1482105461584c70f5628f412390910252344a461ca5d012a024c0489075118229242838a250cfe0f4c53091311d4a09fc9428a3913b202944c68d0f1ada201403488c9176a254c4838d4f14620f7c23788c31c3e105452891071aee2e540f086f50e9221fc3028d79a0c615142a1878f0f4608bc12c4d77904a21f418c8db89a9f0f4c4ec80a51a9d35b64608a491d4a0f4c4ec80a5131a21bc43684150d92230c5da8a311a9f0d848f0918e9a1f297404a8093012241d44608a4907a629848988ea5250a28e443b89d9016602c4052898d105e1fec6b7889910de1b2420a8bb5118613345188d6d23c23afc5ca48cf846e0ba41c148c3816602c41ef846f098d141e68780950126024483a8a5d1182292405980af00da141c3438693148228f437790bf1a9e230c1da83bd07a228c45148d77119e083c3ba82431a420ab452882471a4535de314903d204633840658a51187f03ac61b48cf91822924283868714821bbc6878693147a42fc4ec898d114a298404a8093012241d44608a49014a26348988fca9187230452480950126024483a8d0f0a0e1a1c52086ef0d2628f485f8d4f0246230c4678c3f1461353e4608a490dde2764052898d10ca0d9c1b28c5510f6313c32988ab063a49e261fc8c114921bbc04a8093012241d49428a3910ee02cc0588d4f187e28a482e8235146a0e0c2378d769a9f0254049809120ea2764036898d0452090c1c18387041e065485d4c3f94ba02cc0578d21056e0ab4528824724cd233e46180950126024483a8a5d250a28e405980b1015e0d844678229046a28a4156824707320e7422280eb098e054420a8c3e919f0d8405980b1015e26f41c3841501aa131c46781509187230452485070d0e29043778a5d1a1e1a4c51e90bf02460254049809120ea4a1451c89d9014a26341f283e1145228c411a8361137a0e1c0ca903d01b6236446d88a504920e6423184652071141e6878123012a024c048907514ba230452492851472276405880af014a26342838a411186354c6a78a3106c235e41f28a29046a26f41c380d5032a190c0a984f101d629843c99053073644c443584651f55343e04a8093012241d452e92851472230452480b1015e19b4338867b1a1e290451e8d531a9e28c41b08d7907ca28a411a838701aa190c2788a610f26417c3fd8a511f9e29626bcc0b3016202bc0ac815b01d630fc6bc839a9b0f29749428a3900da1ed43e88a2907ca361c6954d7d94ba4a1451c80b3015e1ed43e887b91af94ab6278878a9faf0ba47eb52ab803e03a294bc10f252d4aa617582f1094d4a662db85b10e954a5e3b880b1015e02940498091131a02540a9815901aa0f8c83a89d5145208d48bf905f071616d421384291f814a1e174833ea50b230424b88770126024404a8a61113a41d45d08ba32507336452c50378de640da8c5c6f5230b115c43f513f83322ed2730c7b50fa24a1a6c3cd87048536e63b887a09b6f1ffc6784d87816602bc15b8221056935c615b82b50442090a6a8c09100d6354400e82d302fd3546049806d12b205f416a4ce58dd231ba626c4ed0a65308e108878c9333208442048c194ba230451e868f1ae202c405a8767133202540488a65250a1cc452686e319ca308c52c88971472) (ReplayFast.packedGroup 6 0x26a443748c384c60eaa147c4471a4d02d63fd928280df01bc52887710a0e29941478a59118602d44498a5d0f721e343fc8a550fde28b451c83d9118229245308093012201b40358095088610a44de8a3119b62f7c68986c1146a223c52286b3081902d666c8f790169230e530828f14b2141c53288c1149202940498091131a025452e907507a608d411b8ea51186201466c8bb51126245451c81eb085233ae25184a7061e0cfa461c8c314b1335625184a7176a0c3c48a833e93b3224c4acc475110d230e8cd886f174228d420a8a39112633b205ac0b501662172147c06f14a21dc453087fb0f6e1e2c82188c1149220bc4ec80a50126024404a8a5d20ea19fc1478d5f046e228424b8ea51186256486185ff0b66207440d874b10860784713428f80de29444608a4914c21edc3b887fb0f16410c0498091012a41d4898822f19aa263c364895909e60a3a66ac8c114920254049809120ea29840378a510f6e3a943fd8d5f22621dc43c5850714ca28e446189590b663b8c43a89a9946a1054676495991822924530806f14a21edc75291310ee21fec3c580a5131a01a449e89590f3e135427c495994c21fec0378a511abe2304524867f0f6e0f4c752898d014a44c45da88b900a201a449e8cf11202410c11787710f16276440e881b119a078427c813909aa03c412c87a291871fec4608a490f6e1dc4052898d23f218046928bb51076245440e833c851f230452489d9014a26341e58429203e3a945d7425d81ea3442057c8630f1901be52a8a5d051e28f412e809301220254530907507a6230c03784f1015e26a451840af87a60a3c51e89d9014a263466a82711cc209ac4ac8a29016e08d4758878f0f2644c43ba8773201d01be52e80950126024483a83d311822924530850714ca19fc1478a3d04ba02d4057806f0a0a149c52089a9146233543d3826b0afe28a431c8a0d19d628d4394922c935326a4688c361073933ae3d587951b6a09ac8998a29141a28d45e3817d0dc63624069406f918629842838a65012601b404a806f0f523cac3d987e114b2285440b87fb0b3e1fc46a88ffd044a09d443784151901230e53088c1149202d405780930122025427e85211dd613bc2ce86850b02291452086e50c4a1b0435142df9c721342147c8c114920a3c52c86010cfa141c53282df147222840f5929d0e910b7e29d828f11861fac52c8a610ff62304524860105be141c5328ce9146220ec4218311051e29643fd88c11492180416f825d0f2a141c6758d111182292433e85530bbe4a046a74d1199d6230452486010cfa1e546958d1091870a3c036806f102e14ec3ca8db50a0e299404a87a91ada2952147c2df04ba141c5328123016602bc52e88c3112628e453083d9051e28a43ef8c831b6628c46be8d8704520fa415b4d8793b202944c687930f1a496443784f710c61dd4216839d19e203b44524d7d885621ba147c2df1186141c5328a5d112628e41ec825d051d343e46f80dc9187297416f825d016a02cc42e87df14520f6c147c04b1b7a0a3a16fc7cf14b90976123825d0f6a1eaa12ec25d146233ac4608a49118628f433e82470f661eac2828d0f0fbe28a452e8249049a012c2a985510bea17ec2798d7d05be04e26bec9d9014a263407880ed172d0b7e4608a490cfa012c28389d9014a26340f581e103ce2e540478bb5114e24c411980ed06da3ce409b839b05d20b7c05d83ff08d1343e52a88c3048e141c53287b30f2a36d404a806f1a1e1fe46b6c7ef0fe213b4298859f0e36354435b4d0f918628f44608a490cfa296430082470f66141412e8a3119d6152c27b84f30f561fac13f879513b202944c6883b10860c6c68781e71846096c4818bb5114e0ba480f8a2c98471dd46114d4f93b202946904d0f8a0e1e544608a49118628f433e825d14622964300824714ca1ecc2828ceb0aa620ec18d8d2b0a9613dc6878a39014a26343a4874b026a1b8c9488197111e20b423a897514c228d48408bb49a57230452489d9014a03c409487492522348692f882c9a1f210c532879511822924052898d03d60ce43a4874b0dc64a44447882d088a25d489f84a284bb297412e8095012602446908a39048e141c532847b075641d413f8d0f118634ac51a8d4f0972221a6a7c50714ca33b444987eb0f5534ae5068a609a43230c51e825d009609fc2838a651a1e2304524867d048e048c24b81eb027203ac1f683ae84bb28a4123850714ca097451c846d88f6333a12ec0950126024483a850714ca343c4618a3d0f9e0e344608a490cfa091c3ca89d9014a26340f58d13076603ac09a81391a1a035c690831904ba240c4838901120a4014489892d1a560714236808f082e33dc2f085dd0baa129c682854b067e430c5da4d2b8f9e230452480a5131a1d248588545118a08dc3c74d21918229240f58e8d0945344e4608a49088a12147fd8a349a1f0ed41ed83d91452490451c48c3848e230c5188cd5918229242838a6517fa297433f87b319aa03ac1d98445090a11ec51a8a391ff628b266ac7951b6a23045248093012201b404a806f0a0a149c2908a410cae49143718a450d6e1ad42d088171aa21fc2461c8c3048e03d466a48c399d6091c4608a491186219452e867f0f6614142938655148133ae1dd8a2c9187091c4614cd597ca2902461c39b088a)) (q (ReplayFast.packedGroup 6 0x2f0c07e860125be23342a988c5049a22ec02648f9954a221455d922315722af42228a2b133622845548b7d0e6630045538489090e41d42e792cf25a614ec96a85050a5e17ac556867506724b7c97092db04fe0cec1f38f01094a07743f588f914d21a4472c52e19ef24b7296fd2d915654b6e515899b13ce2acc3fd92da867310ac19c84a0a5bb10b46c68874a5b74b5c46280fd11fa27a41cd52d98bfa13dc2a552d799e2231446688fd13d2469a96acab90f521ecc123839910c60dac1b689d10a762ae44cd89e715661fac3fd878b0f1a09fc2798239116223fa969d2cf0b9e28ac4cd8aab0a4a1ea43f08ab3150e1fec87c8dc4a59f2aec3da87d50f52149455552c1840a1db2600c41906d2312494a8f7d18ca0fec1fc85b7031a33c48bb82191801488e55e8445110a22444498ab11552488c244848d2581488e55e88851122224c967922320e94b465588abb0cda19fc76b867b0cca29a43318aab021a148c83a52cf95522ac4222848b090e4b065528aa706d2106462483fb0d7a1b040ae92c0a447488c55951118d521a8c0df9110a44722144498aa911222ac455e9223154a12145538c4925972adc35e86c117522aba911c0a1110a224c4488ab1088a2aec1c68b7d091e4b2c55b92230732091c3d987ab0bd63c32911c86524454b2e55d888511262df44488ab1088a4b2c432839b01d62adc0358e7f0ff21fc43f7840905960b4c2c7859900fa25f4966c0e501a54b2e55a8771110a22445588ab710ce488e03583ef1456266c1b68e7f0ff2201440387f10fde0b2c2c0859b0b1e01f455781850d821aa445986a3037e488a73fce3310da39fc557485f8fc6217a964c47f08fa41d2963c113012d4b165538f1515490a9e03582a700a94b0e22f8c7aa5831adc55752bf86d2219a95ec5e520f54aee0828096a57307f43b452b7847a2a9a95ad12b15714ace0eb81d907594ac61798358a55f01ac3ab82031c76216a94ec267199d031e0638164a52f09cc3d5528f83b21eac3d492858bde29428cfc221233e0912941c17d02f6166c2ce907512fa0b3c93c87f0a5031c0c43f81c10cb149e6035859d0b2a05d40be807d1776026293bc7f1156d499e43f887b0d460c742ed8cd6a4bf09bc11352418a1e1eec64551fd954e0da455251f78b7a16828e1cae5046a2a2a779cef31511465e0ea848ea31f1aec35a81a102fd455657587fb15c944fe068817ea26f2aa45528a69154e41e61e0844720f14486436912122671fec5598cdb15f5448655c8cdb1601447e03580171eb943b63b890ec9b231dc46c850ed8f3e1ef43db8a9ca183156c2b085cca1770b3420550b38bca16e430f509584ce0eaa843c20b041a068c0298156a0bb01ac1688bbca0870b2c81cc1a9088540762458886a01f1c8c7ffc5230cc53ff65028aa09f7b01ac00c801b002e276a7d5cffb15053ea65588ba115f13de63fc87ef1df93ce619182b49e631c444424f1980a60ada77dc05305693a3608b8664949b01ac5264e6180d61c947a28019002e471c0228043076536f62148dbc9cb71fec6af4db584fe36d2270c87709c139061e0928e9c5b0eec6ec4e2780d6067403e4de5815a43026ddcf691b7536f621891f680b309fc02c4db590ee3bea019c02b006536ce3e28bd09b3700fc8aa418790ee061a6c3c03d1f51361605490b29adb26fc7de4d67879238b22ecc66f2129139627285d89aa31f6c79c4d4f8f7a421a4dcc0ad1371352e01f911e9a930f7c8cb4d2b89ae44da693c3251ff931362f58c4c9a2703448904d0b8af6179c2bf4caf80d6006400b801b12d931ce3fd929498b301ac00c801700362782532ccaf14b129860688c5894bb121420683b3039e366a52cc06b002e006c00c8a2094ab038c0694a5180d631ca526c0191e61292622e8c64948310a451ec3b71acd28e63718d68946b078c6854a31a46e47d2514c6e9144b1b043a1499986ce036a4c6c0d7070d230686f89988a0f342435a40b5890a0eaa058c01d01d102965da89b8812b1bcc64a409388a64162048c2ed05d20a32035c06b149901be338924480d702d4035806f144a23040498091012a2984052882f0ff6228483a80b1076a12bc1f283e1097228a45188235141a0d8451a8d5f1c8229446da8fd9070e3b7c059c4f11b2502c603588c1014a20bc4508a610ff6141c53280b30162263423a8e5a93530ef41ce83850172036a4c6c0950126024483a80a514c21fec8cd8a34814b29840498091012a41d452c8a551352141c532806b112628e452e83cd08522904689823514521f8c51e8789016a2014403806f11822924052898d10e23a944648bb5123222e4675804d1ffd344e402880700de02944c68eb10706470c1c54ced91be036a520c50714ca01ac52c8893147229741e6806f144a2304524866d0ce219ec5208a3d0fc63f3c5148a51046a26f494b8a3099bf2e8483a4cd985a61fc252acdb3135128b672f8654935321bc2838a6500d6224c6c28a38816b01ac52e806f144a141c53287b50f721f3c3e487d114a228f452c8a291a921ea44498a310a4e28e452086931a9501ae0358a5c80db09ac08783ae80d7298405a80930122025483a806b174228e2035c50714ca0254049809120ea337c530806f144a01ac1f289a9145101ae05980b100da01ac78c84d0935302d42838a65141a) (q (ReplayFast.packedGroup 6 0x9cc532535b89160eaa9acc8a111094d5e78081589e8b3d14335535582ae05440cd820b0ec62212973c70d25cd4d4e1a68858a6a30f941028154a69f0c841ad534d87c232129a5c47f110d48264288845060d469635b86b502ea165403e50a1885248242518ba119b60bac8d281932141482e21484a319b60774905534993fa349a9a3d34714de0f0c535534787b20f1c561534594fa0f6457f53438fae20ea9a0c6df1c754cfe19d90d6a67b10642268c49252a128c25086c50d8e49f45da91a4a1bb107c1b190711b1535fe8858d7f21ba494e40f86fd10f543762308f7d21ba23349294d7fa2163df443f8c5b0dfe23345ca8d7f24a54cee3638bb69803111c60042cf859e006299cc84f0ed14cde21c843700f94cd624280b5111e0ecc1f18f0aa66711bc1d5533190fa316c66b527d85e249f249dc2ed12754cbe1df836b0492461a996c2c708154cae9958a970f8a2d32995c7b90fa22a625ddcb550fa22a82035c06b177549260359248802301ac0084d7b80d635ea7aec06b1eb93cfe0358f3e9e5f01ac7974f2780d63c9a787c06b1e1d3ace0358eb2803301ac00c401780d6005a00dc06b00353d160358f44977b01ac5de4e3b80d638ea5eac06b17a90156035805480af01ac02b407d80d601f2994c2f123754c9e035840b081a0b2c0ba807ca64b1ee411b8bd905e20e0a991c7dd264314943d6531f80d6293400b801b0032011c3d6531d97fa1ea42928a50a6371dc43dc878a9a9b0f8c6a6531980d61b6c36c807ca62f18943728ce09b3319d46cc5315875605141d953138602090a988c711111d4c3e1f18f98a61b0f2c80f4c69912231a281ac06b003640d26f7c06b0e3e1c846f7530b96de114c5805309a5de218c1ce5307959609445a04c0187863002982c7690eda170c30e530391b623ca980c4471801415e035801b20ad4bfe35d8c070d6a4bf60d0913e9d6f076475b52fb8a1a17d42a952f980d61b7436f807ca5ef19bc67052f58db21ae2979c06b0032005c00d895ea5e3111c1e18d9ca5df09443e387a2a5db17ac276859ea5d700842cc82d6a5cf01ac2ca807d0dae05bc35b4bf18fc22fc2971c11507654b4e00f811aa27f073c89f52838ed221243b35279955e166c55b523d8a5e184491e4e7f956e2af48908abf24f21fe443686bd088a21fc37192771cfe2ac49418ec7155d4a0e55e9121157e49e43fc886d0d7a111443f86e324ee027c91d8aad0d0619943318fff0a52179c6f387650ece190c25a813d0346081a93cd121157e111443f86e324ee2adc3f7859b0bd62abc91d86e9155a44bc5585277a4ee2aac8908abf088a2acc55e8c5b10fe1b8c55b928320ea0c9c3f887f70ff216fc437886d25a62ac493c86992476167c55684ed225d49e68908abf1576111462d887f13ce266c51587cf156e0c9c3f887f70ff221bc43692d30d7a066418486e3155e1adc2ce927902ba2a9c210905523f213dc43187730ee21dd43c98401156a08a415e925f122225f405b88b0a5a71af40cc83090dc628ac4cd89e70dd21bd43648aaf172a1adc93c8bb508422a9a941d121157e111443f86e303aa07449418ab10dde1ba45568aaf22361992941c1d103aa448455f844510fe1b8c60a8aaf2476306c5565277a2422afc22292d3155a48ec55792e315621b4c97581d120ea0c9c93b9121157e11149698aad24762abc9718ab10da64bac0e8907506122af462d89e7145621fc3818b951292243437186b502ba2acc97387f910de21b40cc86cd00ce16cc9769283154e10645548477154a0da420082bd209a1dd43c852ed8b7e204468485a10c32484427688450ae94bae35b9121157e4ba62228c34a5cf4b4c55692e30d1e2ac2972c17508214b8e8908abf25c3111462a52dd85961fc2969c68525ba41d40ec92d2a5bb2aec8908abf088a28ac4cd89e706120ca41938be5156a4b7455b8ab10fe21fe455987b917b22af4437886d18b621fc0cc82ed0d921bd45db52dd864e2aec55b87f115661ee403587f922422afc2228ab715662af43b8878b225621b4278887f15721af432186e30c3238ec0d18766a5b71ee455a52d586462162969c1d50cc932fe0878cbe9df71f8c77d52d181c604240aa52cf878e2a92965c1d903a21ada964c89724c544868908ab6a447121423d8aa7170e2aa269bcd37075d448619c91210bda1fbc38f8aaf0e2a2ac43fc8e331579448619c81d9259241d45548327090e2a9c55b87f10ff22e1e94a8abc91f32aac33a8aac86730ce423d8aa9090a2a9c9118abd15723b8494a4339a4462ae455e8445157628ac4cd89e7154a23e455a8b87259e4b2c553847515520ce455987710ff6315c3c592dd224216cc46288fd25a20e643d1836b06da135445552d184a2095411c52cba59e2a94442922315722af42228a2b13363004554889508fe11f455892cb20e94b3e55288851576488c55e8b7d112a11fc23a847d156241d455392cb95724b2c77148f9954a221455d922315722af42228a2b133623e444a847f08ea11f425784b5156241d455392d121aa422496783691efa4b4c7a783c5078e29a496a92db25bf1a1c33152d58a0a1494555860125a94b6e3d487b3048e0a841d08e5901d618e40a852d59456266c96f92190aa54b4e1b492cf0b9e28ac4cd89e718ca0e6c12387b30a0a14bc2928aad1556) (ReplayFast.packedGroup 6 0x513aa29c71928a3006c00b8e78a89f2da473f86b528421f8c867544d8cca198c88f81150a52011aa25c5592879512696583a30922141e9f98506a88f1d3c3a8885a8a0f0284283543d89d214c2a1bc0d1023550b6574919b156d0e8e13d93c503a20e8c38f88830e1612aca1e832310b64d5655b8ae916ce3bf48cd44ab8ad2170430d43a3a78a074413d84f10f6a1ad468485bb09d6179405085eb0a06026c16d856d0ade03440b9807d110a51141d1848f096612ac183822928590e8e0e8941f08f6504c3b3820726aa0e8ca1b544590a21f8c4498241087a0c1aa21c709287951061208306a87f005c0114b85970a2b541db8b02970b2df45c2543d803650ee00b8980a87308a4156541f819e507aa1bc3e30f661f9aa1acefd10dd50ce8958b6a9ffb2af47fe8b048673170442d427b84f64b2c00c942306714fde57d842915650ce619c827b259600642438d0927ed0ce613d92cb0032508c19c543186762bea19cc09d003a09ec684918f06724fcaa17c6e327e150b65b38efd0f2631fe4378ae5083e2aca19cd42304f60ce4191832706520274010801d088a13c43da8d09278a1ad40ae817f110601e428185590ad23ccc42d92771bd6089c6fa82290f1e31fc5aa542b859a089aa14c48709120062a13cefd16cd509643f887d27f220649fe5423864e1fc26aec89710b50ce6246848b003109ee13d83391aba15b42ac85691d8a027c050849509220074853817f283e066c73f94250e321c24a115425803a198c3b3942396d2508413183df1d7a046c1d75421830e2ba2a0fc19d02fd506611e8aeea82f2e0c58b8b290cde2d1a6aec09f04f6008400e850300f205fc8534d23965a2d846918b1a867309ec04f801d088a13c43da871f17521ad4853858d0bca05740bf819b282e15b43b38339283237ac6ae94131bea2d9c63fcefd18fe1e2c5724d5d9bd611143da87e3283a2d546ae8aa0a83b501c572941b86c631faa0cc7b50fba1f845b38efd23362a2c7ec8ae4a82f008428154158eca12d43b35307a60e2a52a09c47b26b1504611e8ae8a81f15b42ac8662a81b2d3ca03cdeb27c31e3c55b8235153509eea0385ed24c24f8413d93f2a80f4f84853840504f605d420480210f6a1ad42c6859b0a061f743f1807d09e2501c1aa940d060d501e5b4844516ca3d445b394070056294c5078aff21422adaa06c229280f37ac3c78b4e84f7429c05080210f6a121438f8ba71752163428187dd0fc637ac13d9406a81722443b25407890a102422284f10672089c11494070f1e2d4c54b8acd1e9e4f9aa04c78f16a9501e54c8d5d169950161ac889d10b5500e5b18fef16d150065ba8b2b0dde2d229ffd3fd22564fb69f68b20a7fb2d043778b22a7f32dbc59386ef16894fd6589850f16494fbe5ad850f162937ae6f58b4ea7c34f8401090a727f2163435985e50a0615b49f787650ece12d444d53efa7c2429c204840527f217ac35980210b1a140c0ba807d0ada198c2cd84f127ea1f849f78b66a7f72ca43778b46a7df11149f88efd0f6a39fc5b48b250dde4fbc54a8235167d4fe69f0926127ef4fcc35a53f58fce08fc183829d044d4fce371844527e12de65bc8b52a0df2d2c8378b72a7e321fc5b453ef96d21e4c9f6c6ef167d4fae1b08398a7d30f349f3c36117814f869f08405214d4f869f093e58e3e22129f1c78b169d4f8638f8475090a027c010801d11421ad42c685eb0bca140c853868f0cc619042b7840902ea1d9c090807d040e055c1f382a905460c1a9efc3b5077a0ebc8e351298b5e41527e9d12910ce118c7e953dd97320e628ded1bd12d54f6e03e93d98b2a3aca9ebc1d5039e104a9eac1cf01a204829e9c07900f611029e8c7b91b714f3e22c845b17294dee00c937a9fe7225c7f953cd8ff61e329e5c34b279311dc26753c786ae1f7c15a4209899213341f08208a78b429c68486b89867186461953c38c4a1b943388650a783198c332852f021a447a90cc1e903d648629dfc913067911ae0e29291011e24c42354f7582be3dd27cec3d71f394ef61948274a7731c949dc53bb9aca2fd43928723223d4ee63918a4ca76f041c1f653b5891a1c5c44753b383a6104c75b82f705ad3c4e5418b6d1e262d229b4ca950fae2d127a2cf450e464da44418e61276309cc1d9938b0cc23cca971c01704e64b8a9b4cf450e461c94443848b14b13d167a2801d26ee223c245848d26d53d16447848b091a4da49b58a5901363d149d7c3a90f654eb623d936ea75723a40b253a9821e0f841d853a78d0a3ffa9d2c26708d94e8e48c8ceaa74307ac2148ba319d54e7e13383b0a73b0f8c9c8539b88f64c3a9ccc48b272f099c1d94f45803614a47a253958fc21eaa9c9c48d02220eca9c8c48d271f042c1d8538d803626029c5c3b325c64e0c021538987c63c040a953878a5e12042418a58a70b045c23c83b2a6eb14bc23c847726e94e0e29687b2a7030f7c61b537f88de1032775cd650d0a17a4775537d8646216a9bdc017003626129bcc93b066a0a4a9bbc1150cd54dd600c936aa6e7217442a82ff06b14dc647e88c4a6df224c445536d8b3a1fba9b5c52d0a5e005c023536984e23b3400c5367834a081a9b2c01b002e00644f253638d8235821aec2b505660bec1ae536180f2068c30e8766a6bf0f6c02581369b570f6c6d5535d8f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f416a80e501314e5e35a93970d7133e631d8cf8a62b005c82b92f3206a41d44b594871fb533e613d9169262a09ec8da94c929de15b42ac94990ad252ec3f1856f09e242a43f7888f0e421acc320843d07ce33e472c81af1e4a4f6c0698fe912fa53c44f04cf987ce0774106815701d653cc5768ad5160633e455d54f39bea3d3ca7994f595ca2a2ca2c905f15cd53ce779839b088e2bec5468a0d155151167f48096a62b09ec8da94c929de15b42b494bb0fc62ea48fd888f110e1c8478687f10d66190421e931527b63fa4162917128894c5603b81af1a4e4c5410654f192ce25ac4af84191fb62622a77d479236953b65958b5f19c22c62a74c44715ad534e12a91fd914a3f2a6facdf523f953263ee8887219e3c329cbc1d3283d46d68da94c929a64e5c2b6856929d153ae50c87a2a9d31b4c5b486e30a0252e4a73c8972302080ca6dc3f300f952e6a5c93f0a72f46d4a6494d30da609ec2818079272e536aa72ca730cea29c2a71c34f1ab94e5e3848d090e1a538c3f486b9227e4e5ca6054e38d7244fca6094e184e60eca7aec0171eba29341d954d3a99246d413d94d30fc65042a6dc6e329bd534e37184f10f6a433c2818b6900f2169497a913f03a650443ef94db0e3253049cb94d2a9bf535c5b454dda97221faa69d4d310fd536ea0b8deb21de21fc5a7878f0f1600ac1778b67141e2ba45928b59168640447098f82a9b32b7433d8ae2a9af534c9f854d595de117456b54c9a36a53242e387e32822225c36994d0a9a72b4422e8ae8a9a315b42b48764a993532436986b50d6e171c68485bb0bca15b43f1809f014248443b3819b087a01f40bf801d04820b6c90454cf8d0631aaa66cae5089a2beaa65c179002d53262e387e3236a50422e3d0cf0a06171c35a54c795de113458254b995d2113457f5409846a2af28dad1b50ada15a4a5d94090ab252643f1856f04f652e4449888f298653161a7885aa9871c7c3909482a983005c0bf54bb8e1622443698764a97352ec4478721215218ec9e2815d283e4f541f38157297142a65778b7115422b5c58283c5088e42a2a04d1fb2811511688f83b2a81309eca5d91b50fc637ac27887b5288a2d545508abd046a5022a22c27b111e1c7c390948304f652ec3da91b50fc613c431d93c502ba14044438851298202640688173076601f41929444a98309b419582b9280e2b945598363290e0ffa8dac27b2976433c28187e900f201ec2e085c725ea2e9c8da86b502ba507c0bf913f0e161c6c00e801705b20d34195885b048e0a7c150826711264574a5ec151297e44dc6fa94bd290e3cf456854bd95da2b9456e8adf297a2b9aa5fcb5516322d7c5b88b2b297b143c70154bb8fba1f7c86785031e02221c61d888f00f201ec97a88511122224c390915d0e3e05740bf801d002e0b64195827307ce18dc72c8b67297344dc6fa8ad11bfe3cf27d5caef16922c147d58abca26f44dc558427b8c7609eaa5bc7090be152d600c8980a967263c57f54b1864e0c8c18354af890e1c7c00d54ad959a0ef455954ab85961fd2a54ca550081363e5ab8b6f1b1e2dd2a53c7e30a0552963778b42a8eb0764a3a54a396b22a6c9f38ad0a8a70064a2954a18e362212a4fcb2b157a2b5ca4ece2d1505526e38f8ec0a7c7509c9f154998e36198aa4bc4090d7552566948adea9272bb46c58abaa9230f145e043a3803e16741d1548f8dae01f2a46cb67156e362c574548b95be03d45365489961a432c5a052c1912a4b02a43c41f08322aa277fcf511dfe2c0a854caef15ae2d7c8548aa0a90b09ac3d954838036520600c943aa8ff1ecc6f5547b969219c45955475813e074468486baa8e721bc5b3546f9bfe21c21d1c3a30d7512b64368b66874706840e8817e84f751d496584ad28fe51cca3683a304f61114a3d84fd28dd51ee867947aa8eb4b2c256947f28e651b41d1827b09e21c6c38f8b910fde512c52890cf0f6632bc4b587711f7a51d44b5547f874612b4a3ed2dd234951ee3fa84090d7151de7638016895b51cc13d83a3259651dc31b8e7f095a51ec7968016895b125424886b50b362944979911f26f60ebc1ef84ad030d51ee371827b074651dc222947909fa21fc4c25479a19e1fbaa3bd47304f60e8c965844517524bcc00d80171f7a39fc012841f203151d600d80170f6a1e3c3c587fb00461f8c4b3823520e951cea1183a2a8e30d8c1c2543396a62dcc5b8943316b951be61a89848a0f2f1c28386b4a8db005c2f6909ca8d742744c0546996b220645b1545fa8be2bba256c4af0959519ea0d8ae8a8cb2bb45b984e115753fd65638ff51521518e5768abb06c60feaa30caef16ea517e2708abca007400c4c9509f86c6427a1d2c153074a056aa24cab709c22ba2a21c23d15e14fce050848e87470e8c13d93c502fa141c35a86e3259611149f993f0a82b227442d87e4a7e7121c5d3938c8a0f3424275809a87474b2c13d83a32892510c28393f32829516e11e9459a3862a9aa0ad45b282a15b4a2c54158d6a34242f29414a8bb1a0ca26545b88ee4b2c222945b28ba50945b4545da89a15b43f2545b95d21ad486787e10479510e96583a32886141aa27cad9077a2afaa21d44f28924b2c13d847728865124a2788972422516686786b4a8af143c64545078a0e1252a2ac3bd15a1513e1d18445285e) (ReplayFast.packedGroup 6 0x567e20a959d96ca2d3c55b8a9b15a208d44de550d85ee09ec9e2817b02fa2604a8687e10b8e09945b3959b00320b3420584152869566e2f787b2aa1b4f140ba87eb0a0201f4163950d08155666a15826f0031565e14b832aab2b1e3c4de8acca813502455055938ff63f62985d30b15a5564657e8453159d4cb603e84372659563e1698412ab1b4fc4ac5cad108a62bfaac4cad118de2bfaac3c01904da50aaac2c9890132026c04b9526ab0735dc5db542ba8560062ac0c98528564deaabfcb110cea2c8aa05c70b28151cae050872aa7ff2da45b38b6327fe500aabec0990136025c85a557ba2562b92abcc273075555de5438bd1154955d69cb93c51a12027ca0f5573969a2a6457e8a0515693ff67fe8b54aae3281455e5017a02e47d2ab7c871290e2a9cab6ccdb15b536965af8b2b16da2d246d28b18aa77521ca9d8aa6aad751bc5b355698216447aab3c7070d6955966c387a2a9cb36845544141875605041d950ffa9ca43fc33c8b08aac7064c2535553a006554aab0caeb09c22ae2aafc0d100853fe67fc8af0a9df2b9c2268afca92b114c56d53fba7f62dca817d4ef1b42525457142a9a05e0aa42664347868e0c1aa7dc369078a53eaaaec2cf044d556e02180451881556657186ef15bd555e55f83cd160d555617e8440aaa7429482a55518e1a53cc35b554f8b361c2435a554d8e1a4662aa5c6b70d721c7c684554987fe551e1fc9545837a059aaa1c0b90a1a14245cc554190820bac41d505b87fe416c1fd553f82de01f2a9ec01702e62642a9dc42915b5432e5628acb158e1804865429d853a131aa9cc3e702a13fd656f8ac715ea111c7fa50cb958a432c5674c758fe231d4a98c07702e6026416a55099ed2291a4facaed153e2d7458189f515a9535e26484cd07ca37a2a4cd371047150c6a188a96a2870da456a4cf994b23ccc510456d819a010a261d46910f50bde17b86d309861c342e386b70ada15a48a144c399f2130c17b94d704f61ed4a4c86e30e1254e43f390b509e21fc41929531199e363c43f95091f0254dea9b8aeeaa73130c17b94d729321c1c384944b19f252e4a9c801700324bcc9bd84e112f954e63f89533864a1ecaa4cc4c305ee1b4c2e386b50d6e15b42b4859b0b2a52643b35525877a0f4c53554d78da61c2c5d485c70d6a1adc2b685690b2a1d9c0e39499833631d6a608991aa2e01f217bc4c319f209ec27887b518ea52e4a6b94992a661c740eb81cd2a762644a9288990dc61fc417b82f3099a54e24c8c09d132154ee37184f11fd21fc469383b32a6154e66c7887f2a123e04a9bcaa722aa2e82a99c4c329ae5264a998ec50e5d54ce67c84c318ea52e43f285590ada535ca4c86670dc613c43da9533022a54c6a988d8f2a6a20645698f1515d554d65738f15159d54ce67c84c318ea52e4a6b94990e32547485a553190f6363a8dec23f055942d600b91bc9b1f2d5c85a8d8ea37b3ef46578019237a4deaa97c2c52a5e0262a4cd4d719f2130c63a94b90fca15a42ac856f0ada09ec278949b29321c8432095312a4e37baa98d5170e4253e43f787f1110e026412186b31a4e0c7c45080d3055a333c1f28f24aa5f0984113552d959a54a4559552b95a62ae4a94c3bd0709549e00b8fbd195e00644b5951f80461fec98d54d799f2130c63a94b90fca140431d86b50d6e166ca79951f29ae01f2a92cb6d16562d7c5a48e6f16e9548e11f8226aa4327240ab83e50415535e67c84c32a2e535aa8fc16f02e6535ca8ed4f90131546e1648226aa332bac6c58ab8aa2f0b143f8551582f2025aa82c27b111d535ea3b8fbd20ea0064979896b238a008aa5cc7e128f14b8ea5c888e98eb130c67c87eb0fce156427887b525c631d4a5ccec50e421ecc3f8832514b14b8e67c827b09e21ed44478c75a8c208f4572945922aa1e4a261ccf904f618ec26195172a321b8c63a870d0e121c1c68486b929be3d76a1b8f5c98eb13c4a8b95190c761ed49e2951518e94a26a5c8b6898eb074c44c86e316ce509c28187e516d201e49e98f1b25c64fc43978ae90bde113422e87b32512541463a8ac2a5c71b8c38c92e329ad546627887b50b8e54563f09514a85b50b45b3551789e21ed4447871f0e36530ca25950f2a2b37aca89d42716ce1e2c63f543784ce0eac1d983e3286d543e13487b2898733e43f585590fce09eca8793c509861b8c0e994110e12537ca88cf6d14b1130e3f585690ab215b43f386b528223424a688767013e02843d9889b0406130c89f817f075a007413a550f8a024f1444794c30f663ccc1928321013209040b9807d060e543620a9473a84e51caa85cacd22562b4aa84cafd299a2c14a83d12b160154166739503a90e21baa80c34b099153fe8cd8ab0a9cf2b6c2298ac099f318ec67c531583fa46028dac23d29e933e698a8cf9236a13c43f78595219e529c31b85690fba53d4a73823ca9fb107c1ff54fb88ba2f02a7cc2cf0fe14c5631d9314a9ef0b243fa5315a36a4c54a5385bb0fdd4c5667c91b504f651e42b487dd262a1904a22c7350b2a0274a7986b703ae1c340699445280953ce0b78179288a01f298ac7ef0fe2166c2ca82cf0c8245c421e93b721524c5404c831f058a216c03e889d02e61adc3ac81aea76f0ecc1d593b7008553c61a4832aa9df2c1c57a8d2915f1532698a8fbca977)) (q (ReplayFast.packedGroup 6 0x3c747fc55399e0254e2ad9cab719b62bfaad8c2fd065553a6a748aeeab5f2c4c33d8b42ab4f011c0218668ab3f0d5499b8306ab2b4cdc2074347864a0d1aac9c1b723e9537e5678e9f1ad909ee31d827aa97f1abca5ed145263151261638412a8231c6438e801aa81b1c24386801aa6732d3c944cab71fb22a6a8dac40b063e132280bc34f09993cf603c8f1b0d710bde529905484f70bdc275827b0d6939561ab83df098d232e99c876689570fb41d643398b6e21ba13dc33905ee13ac13d87ef1caa1c2c25588cb1383228444348cb89d61cd438f801b0042007c35c8f1b00ee0b640cd89c1119637fe27e87ea89573954385871f09560bdc275873500361c6c01087ef0672007c35c8f1b00ee0b640cd939709d209eca5c84fd02ba37fc3ef834d0656091c14f82a104ce4f54a5e4dff8fd21ecc123827327aa3c0431b8dfe9dff21ac79e4dff82a63bfc6fa8df99bf237fcace4e5585ee13ac35c83390fde1cd413d90171caa43be5b394271bfe21ba72ac01f1e36066c4e08e5528922da272ace5511320aa272ac6e30e12006c1a58e54a02f13c413d82f7067213ac39a87ef0d72007c4e08f1b0336405c3719288a02f1b8c87790170fba1f8c8da5017a02e1f7ca0850ef912e1c24266834f0035405e3f483571cab131c1ef94de91970d2c263829f06550ce617b84eb0e6a13a419c871f0036232c27e87e51353543c3f548cb85ee13ac35c81750fde0ce438d870b0e6a1c7c00d84ab09d209ec34c88cb0f660c9413987df2b3e102a465cdeb2972134c27887b509fa13fca0b87e900fa0d1416e82c3282a0cac20a824704ce2d9455b959516fe00aca5f8ad121de0d841c28d1101720d84437887110ce16dc0cb88c511ba232c07a89a8868f0c84183433985ee13ac3f786b90e6a0ce480b8b67284e38e40ba84ff00fa13f43f5827b068e2da4ad786e32b1209acacd434786a25034384801b068e0a8c72a84c8a81b2264a6b5403886e0d1e1618346a02f0ce417b84eb0fde1b8ca01433985ee13ac3f787350d7209ec19c9017281a214427f84eb0d72101c39a86e3266e227438495b50035503680b87df0fba21440ba87b52819529e56a8453160550be57d8c6f159950363ca882f09fe008412086e309e201f416e83070586006c2e787190e1250bc5b4941721de21ec18e89c316ce2c4c5a1916f905225cc7e5501782ea405c20387b509e2214413d916f09fe4cda8b7c6e3113a50348b78709294e006a80bc851109e09ecac987e3202e006ca0a95b0a8ab515455b54158586565c18350179bd61b8c27887b50e321c245b48b65285e5054a0b8b67202e569c5a7878f045e2adaac9c4fd0fd1531611a8a9e8673564c3ef82f709d61ae439a817504f60ce4ad9801b2b6e01ec2e094c5088556deac982f709d61cd435c81750fde1f7c13d83392b66006c20386e300fa4cdc17e95b5865609cc8b755b3ab4a0bf4ad8433980420904ad895b306920ce418355b380365694ad0c2f30815564e17b84eb0fde13c43da95932b420bdc27586b90e6a05d43f495b3003612ac1a6885aab67569427f835300f956c627f807cab5f006cad6c2c3081556962f4885aab430bdc27587350fde1b8c27887b50e12006cac982f709d61fbc35c817504f61fa41a68339081656348b78d5d0b824cdaac6c34d294f099c195516fab1a2da219cc2c3067201f2732c34b2b51141e3d1886125ed0bde2838e6505ee09ecad0916f2b5a13c4ad585bb288a5694ad19584a2df0bdc28395ad22de529c2dd95aaa2df56b413d82f70a0e5684a228e650fd215a48b75445a4c21accac7516f89e256ac2dd94452b4645baa22d5ab0d66104c16582d100fa10e40d4916f288a51b2ad6c50705ee09ec3f785bb264d5696ad586b32b1e1b8c20982cb05a201f40d495ad2b4a51b2ad6c96d004632744c255ab8d721fd620387f4ab4b075c06955a38e4205f45df946cab43141ca3e82f6aa0b549c81a516f92fa45bc4b5546b94162d0457e83cd08ae23346b6891327e307a4675450785ee56847ea87350dc651ac73295050a0e083c13d84f10f6a568c3f195ab08160b3400c87190e122da4a0b93f116ce2d94ad290179bd643bc5a7887b0f161e3c18e880710d600ac5078b251626405c5a155aba8d6568ca5385c100f61f8c17b95a11faa1ae40ba87350dc63994283820f04f613c43da8415080e110c1ab8b652b4e1c6400c95a984c20caaad3cd5d282e2d9cad2c86f21de2d3c4038a0f16b2270c5928b131686385c85f8ce11f96031445255a39cca1ed4278940cab4351ac73284f10f6a171cac9c7e32819552ea038b4caa0b141c17b827b2a9605eca3595050fc6433c5d38019059a09841a6832aaa0b51ac17b85071cca09ec3f485692a0a552c0ba94c3059a102c20a94b908860d24195826d2b3952e644994c4a8d739943da8deb27c713c49f1450785ee141c7ea946aa5c7010c02283b5077a0ec44ee4e6585ee09ec7328ec5231252e497182d3003254360bd8412a9731f74a3c52e39cca52e473292e305ee462427887b52a1a1b8cac9817d28da075c32080d2ab27008c4c289b110f554365e3897d0046259c4b5959313b54b8e762827b25c6156461d85309ccb0bdca8687dd0b8e433c39a87df213a09ec4c0850300f609147329598a2332e5431491189ccb17bcacd8d311cca) (q (ReplayFast.packedGroup 6 0x58fcb128af915522c1411a8ea5239e44c4b1b88c9118a19fc7ddc9191176013c7dd562590fe11143b88457172a233446d8955129e58945a48aef157a50248bf905f2cc216d41b3932710161054031833513aa27e406d5625a322353c5da9633085a2ac443894ab846a52a60cb838aa4db1af498c8871059639c209fc27b0fd2186434786d31196553c32187070e1a49b4a7c87ef0aee16743598055027e52a26a5c7e928da516c37188cb1a964ff434294ab101e4c64af78e27281e190aa55c7e928da516c6a586e3119652acb12823d15cd5896a2d902ea9571fa4a36945b1a962d7c37188cb16822a6457e83d729562b9ca778419238152ae3f4946d28b6352c5af87b515322bf46be83d70dc6232c5a089bf1416293cb3384552c96473c55a545b901a165430a85010db217326a5c7e928da1b8c4658d4b0ff2203c98c91a50f6a516c5ec4d4b8fd251b437188cb0f6a352c5508a95295640bc11e8a8aa957289c4f18997151a3f0e8c88d7d1aee592a6a5c7710fd251b437188cb0a761ed434c8c092c7e591c6a58497205e3f0c43c90d10f3e2f4428296691a9e4644a558a470dde587c51f54ab8bba071404788d11262250c23396312cb6219c38283711b353f0e3b8963f181221f411e94192c7a2a9c5718d4f1d4a1bd47e1502fa66e1b8c81791a506aa0b2c7f49440a05f4cdca554d4b8f6a591c3b8963f18121fa4a3686e31196352c5828af9146e353c8c886f30dea2e545da8ea51551352e3b887e928da1b8c46587b51a9659bc43c9625205d59be1eb87712c7e3024b36823d28324284553566d815202ac2524d4b8f6a58f46a5566b888a4c9a6a5c3d70f6a591c3b8963f18121fa4a3686e3119614ecb3388790f3e1414b348d4f2322352cb25905f046a2ac2b34c6e32c3e5002b33d46d0dc658749468bc7234a3fa44be9665a142276ab0ed2dd263152aea55931891971a3c3698c152422232caa7928d108a225c0cd81c704f6587410394f90c86038c0235663802e415ab30c77122fe0f5c1c18d6720be109c2da8fc08ba7174c3cf54ab859652ac3588410acbf216c3f8831f05fa0d62b2ed1911a9e422464a8f8310fd596e8448f82acb3253c3025657a66e39ca9ecc07927b1595671d94daaca70d3c23892af099959460f5867f25321d2c2d6931a9fe33fc443e830f06320a328f5d1eb0ed5590e406827b2c8535f64038d7cac9f18143a5564d8cc61994291851f022a53e4ad3564b8de61bd45ca8bb52c931b2c2168870ac8f093c4128db8ac8b16dc3c55643901a165436a85ccac8310b46c68870a32320148c8931aac7f00fc01e87a2ac7b28acb1dc3d1221158e62ca85cca5270cd4949563780d22ed44a98b950c0a58d691b87489ab31ed42788d5904f558ce5da86050d9607a43a356318bba192426f8516ac5f225cb16c205186558ae0e3819b040d588e30c86890ec957061b08866a8db2d9cae08deb0fd214ec3da8a5313862d3c5ac8ab7153645fc1e887f9100e201413d93e1141a2ba4b118b252c5651b45a18ea50ce201a47df915ea8db225c30c868f0da64c548c08d5d2422190c1018205069e51b4074562b8dc61bbc5a188972c531b4c9084d4b90f61e7c43e8d4b09aa589e49b84f8ac4708d41e8803522fe201440387f91386283c52984970a7620bcb1288232c462d0c7528fc3119201a446292370dea24644a988bb0682181414987490cfe013ab12c87b0f3e1414371961eac47225c30c86890e0e0fcca4787649f87208c7e1562188de102aae0cb670f6a57047a88deb0fd2294c50789c3169e2d6457f8ab7153656cc9f08d7708ae44c48e78429046a1af4278838b01aa065c3218bb50d0a2e548088b24ac3f1a14331561d982a186434786d32422232c42281c7033609ec10385770296190ab0dc0eb02715396a728aa6ac331c3435b5617820e010ab0ac7770f3d584e33585630cc95836383960cac233b14a7c560f83421aea80cc7f920313aae19e88409b3f19d42878d9f1d55583633686631f5e19946268f090d6a1aec36b913eac172aac1de8ac4ac13012c54255ff916a254caff5117832e445ab00c1c32c01581e20f836307f1581646891598ef24562b01c3d107b629a283bc24f20ed58060dc8138abff15442a985ad0c0d57f60ae9462abf72ba420f8ab6abf34cdc9bf55f7a66e1ae4afac7ed082157ce21b95f185f2102aa53d4a716e557be98c86b6abdb05d422155eb8d6657a62778098ab9351b45e34ba7ab922e9aaf3cb190a1e2caaaf2c413065605ec00c55e3a846076481a55e18a3e13baaefc6b70d6a05d42c8807ca97b05f4a5e8bc6abbb05ec008d14500221032aedc76b0ae21da281ac0172069576600c801b002e4d9433a897eabaf523c8d255d587662772a47c6d5291d574e626866aa3db006c88f91ecab271af498c88710e8a0b74ac9501788e2405aae8c42f10e128c643f887b063a1af498c88710e8a0b7451855cf904a2332ae6c8cd12260d02ae5c22b06ca092c10f55c98b2e026aae3c597003557067a895c0ab8b1a2c10288caab87313c6b655c195fe2adcadfca53141e270c8508b66a7d32d7c5508b71160a2b5c9f48abcab7b0c0422153e792fa27744b6898912ce0f149f355bb803605ec35d55b9900a21b2adbd5b316cd372e331868b1b9556d6581842915750d1e1a382769e3b) (ReplayFast.packedGroup 6 0x31fe37986f52112596c67895cf10f92ee61658daf2cd62622154c2a9169e0aa45b382a9027e37ac37187e30f6a356463f87f910da1af45dc88150b7e1ad25dcc7f910de2ee4afd4c7f9ab21f8c3da86992bbe1f8c3da8a53141e270c5ac8b1315d22adc8408c7f06ae2bfc7e19444a103201c8404c7f8f6a294c50789c316b22c4c5748ab7232235dc63f8d8b06c6107c8c889c3141e294c3da87332c66511482a884f15fe42940c683b507a60fec53e84452305577e371869914a6283c4e18b59162646446bb8bb9263257bc5e386b52bbe05d40bd898100fa16e42c68019069a2adc8988c7f2c67270c5078a530e6651146ae8afe97730b745298a0f13862d645898ab7232235dc5dc8c7f96861bcc37a963297732adc4e18a0f14a60d4c03b82dd0dc609fc34c87330da651145e38aff086e225cb2f80e914fa190c1e98683164a1c0438194570a1e23444668879190e24146788e2d086245e412c48cbaace3134331465b81361682154c8cb0cb61fe4154884798fe2d52154c65b1c76203c42388450ff2232c371813f0f6a4c64af786b5251a067c0b781730336166c3f6876b05522d7c4ed8fbd17b209845dc42a98f6a21bc43696772336521c93b82a8acef2b8c55386f30dea1b2489896708cb7196c46586e32a634db498c95ef0d6a165403e816f2c2254c43f84b77a26233c23ced4f913c1196e46586e3105e0b7432d89bb14962d545729551167e42245598d8b23361b2481d465b80ee0b7413d88cb0dc604fc3f187b52aa22ddc5af8b191692500437786f30dea560c55e8fe913b602dc3ce81150cca19ac626865b0c6a59dc069479d95de0d8c33d8a5f1436273c56b94d5174a0ef41cc8f63104a33f43ce8b99172a13cc5da85fb0a9559de3588eb2ab0716747594b778dc6232cac18b76aceb1adc946807700f653cc0bf55838dc6232caa882dd0f6a1af4438886d100a59cc37986f52ce2362c2118ab51456266c4f39582ace3268cb38567395c6362c5585671954e27bc519947d15cd554603b807b0da6305494695512ce205fa5bbd28d00ee3fa45bb86b702f259c6a8b947696ef025c5bb566b847e0b241835667809a1552b2fc3e5040a1342b2ec59d13f953d656e8c4915e5232e37188cb28db203caf048cb8dc604fc900946d16aa578455994f50d7a2f1c35b86b5119625aaacfc59524c153d603d82cb19b621c457d84152b3e36bc11f896aa8db1b8c900813f0fc61ed4a3695e1059653d45af8ab52cba1af45e386b70d6a25b4465c17b0b36232ab2ec07b19b621c457e84152b3e36bc11f896ca9eb1b8caf08fe90dc657841a982cb00f60b7490094f502fa36bc35d84370b36227430d885aa9eb26d44be80371266255c4ed86f30dea4644a3ecea52b0551b637186d328f951163b88ba1079a336c40290552c8221e40e284550f3e32642ee8704a80b111420952018b3a3b148c495ba9d8305d435d48cba312006209fc13f11961fe44ccca9f16a62d746af8aba919704fc5b2813f153e2d4c3f48abb046a26644658ec115da53d411e4ec191961fa409f8a9f16a62aec11a89992cb9232e3f4813f153e2d4c55d823516e22c0cada8a0528da2bb44658ec1292e1caca02872f03b2075ca229200a80b22742cd860f2b4a1fcc1799404a92f525ca5e964d9e1e4db44c454978906120481a859b292e1fca760c6852c9a1c7438c8ec091971b4c465954f0e1a3b068c490349333516c5b8827b0dc6232c11e93fb15da1a144cc964d2cce4cdc7608e4b2cbd599e55d95b528d95936b0981172c99597e6a589892c4b05f4a5e8c4708261c741688016abef48dc3a354f590fe53d402c8aeca9eb1864b2193372cd621faa36cb03147a2b52699c069176a254c699502f904614543cf4d33972a18146994fbb9f7e13e2760c47108e640d24ccc60f0a463b022b8c483090240d209fc7e928da516c2b8813f0ff2203c71d8b5526322acc5d0919b15f653d4572413f8ae22a5c5a68a07149651b43f4882f16aa04fc59f8ab3047a0f445728ea51f7621ecb2e8c9510fe209457d8457172a2e842148cdb11b62554364880904620cd46b3838b13f226627ddc57128da04fc11e8ae50fd2516c8178fbaabc34c648d24fbb8ae22a5c55983d128da04fc11e8ae5167e2d545038a4b13762becb338ba119b6115439c86c92552592a6a5c59d2bc115c63f4946d28b620bc6a585710ff2203c42288471c764c647dd823d2bee2d7c55a8ae7174253d457e55f78fd208f498c87f90f6a1dc4ab994f52c4955ce553917f151553d60ba95f69f771fe4347876f0406066c0d181a50d72190c3f684f125ca53d498d95728ae3352c3f4946d28b609ec09f8fbb15322d7c11e8ab515ce08d41e8887f2cba111457e889d24da10a41c5932701aa190c2b8965e9f771ed441787e928da516c6a5813f2c4a3eec11e965d151559be2379326acbb21fc22296709f771ed43f4946d1a9604fc7dd563da4662a9a7ddc23d105e516cb1284970a7658f443f84452cde59c4a2c8aa728320f44b2387712c7e30248c88d4f2cba3a9409188c91f762312b38d45b2cc159be5719661a66e4c9ab2ecd4f23223254b2e8a6d0cfe384cb1b5625ac4a265c4f18a2715422a545468f5110f62a1c41188252142464422b8d7d2c673a945db56258ee214ec11e8f5110f6208c4128c092c7a)))) (q (q (ReplayFast.packedGroup 6 0x2bb443f8f811e2a1114581964315a90e5e09f87e302662c5c5ae86d317721ed41548b532cf62aec3698771192a296c50b887b10fe209422290430ec22c0ca538457118e258c3998b710d3247e466d8ba10d9a1fe40c29497259a01f2099c2a9027e1f8c41787b50d3204cc4dd8a4b140e2d345878b55072e2cfc33d8e1310fe32547d084450cba2b94a668f15212e3e0c56688eb084221bc17782e511ce2c8497b8e171566219483394fc91cf0f7c5728f9914f22acc1e98bde8cbb04cc5aa82a90f6a04fc3f18b0f105e0e5c59f867b10fe11145a6887b104a281c52589bb14623e8464a827f0d3259ec559865d16424bd497b8afb2d06219421483cd1d522e8232ecf0f2c4a48344b54397961e2d345038a4b13761ccc4658b210cea143c70b90e310fe325467090bf104a0704aff886110ca18a446388d10f4622ac4738bcd0422411c093812b070e2aca099c65d2cb60aa409f87e30f6a21ec43f831d072e04cca0b95091202282c4df8b5f15ce2c8c5a08f811d3a42248408fa11ada40c42ef85d918e204a432b4901a82e542443f84450f6a35e448094c69af332543b8963f181221fc8c892c518fe2a9c56f91311c2e0704b384901a9aa2cac2878e17190e03ac1238c4082670e5c32e82a910f621fc18e84452cb604fc3f1882f0f6a3c24a848f23092e0d5c4808a0b137e2d7c573953516823a74844908107be3e846b6903118e242440ee81330262131c20a9471156924064178f232a1221fc22287b50ee23024b1f8c9512022af45778b4929aa0d8c1ef8f9915060f4c67e93251f0613dc2fd91670f15240664a87712c7e3024a84887b10fe0c74222827f23224b1463f8aa722623f2cb38890108ca48dc560874907be3e6453683d31af14b16571963315613c8ea84887f04fe1ed434c94ef298e1dc4604963f192a4644a3590e72c6644c456d84572ce13c2633d94d91e123e0478a8af915960f94b3c43978cba0aa443f84452cb604fc3f186d31e46232c9628397298e590ca6a52c5888a54d4b2194ee872f1ccc43f844504fe20bc3da86990ee23024b1f9681192a51acb2192c52c662b7c560850f1c2e0e5c643546ba322325443d887f063a439cb1991312b262b6a873d0e7154d4b361a994469e4721fc22287e30cea1a047918adf1f023c5457a964317013c8eb0687071e46571470d465dacfa0aa409f865d16be1dc46ac926d10fe111478789db02fa52f4b129145081a1cac98c95c925ea075c9668442a4db1674ac181750db61ae232ed67d2cb60aa409f87e304fe20bc3da887b10fe111418e967f2a1249b4b3d865d25ea535c4df8ab516462d04ac88afd22623e847098fcb071a10a41e68457176a2384a3589150bbe4e8487854d790f621fc222926d2a123c3c18e882f0d321dc4604963f192a4644a6b91312d075a0c7e588cd08ae070470b8af4ad072be4ac9c3cd2bbd535e2229593155a05f484e8e17228a165407592cd00f9197643f844524da3c3cb12865d12da48362ce928d241a504232ec87f088a589443d926d2a123c3c18e882f0f6a1dc4604963f192a4644ac991312d06197497ac3572cc220342ca92f50b9a1fcc203884f29ad5a0eb128f0f208601e4ac18e788cbb111413f86990d0e5a0c7e588cd08ca115c56189e124f61974946568394ee2be41e995deab2758fca848ab112fa564c2ce91512b0559fe787867b282e58944da859d0fee27f416894112bc159f6b2d82a9027e1f8c369967b17721ed4b3e967f16bd232e36987070d06232ab3fcabd14be286c4e786d30e6620bc43d887f192a209422290430cda1a0c348876116562a0c582850f1c2e0f4c22b86512bfe031446890bf024e0054455567d8fc61b4cb3d8bb90e6609fc417869910f621fc222831d208619b434186910ec259f45278a0b137e2ad45918a7b15fa44c41e98cdb174216dc82a95df1d362194627567d90f621fc18e8bb90e6620bc3da8c9523223024b40967d226259fab40c0ad014e28fc2878552acff11145dc87330d324c9c20a886f10e21fe482a818525ba01f2b3ec7712c7e111413f8a2b155a29a42878e17190e385407581c1048e2a9404795ff18822464095812915524c9c6be841519d559ee13d90cf22a238eab2dc2a9027e1f8c58c965b15562b745888a3b13ee26ac64a9632acb704fc3f18b1916220aa44178aab2cb62c348c891311d4a26ac51d8cf1161a27dc64a887b10fe209422288cd08ca115c5628af307be58dcb3cd4171f323c22b2dc7e315562c645888771177246446ac91312cb559de2379660acb71b4c3998aab163228ec4fb89ab04fe20bc34c8c9510f621fc412844520861a4453883d32bbe2bcc3b0c357112e4cdc266876104065952aefc4292bbd410e3219327177a4cdc821564387be0d5c3f18bb9112e133c264820303fa081403e965500ae0c0430882ad04ce2932b19c363083e46446c5908110fe425c7c1890d032e06341c4822f20b5577e66d845720aa4e8e0478193274531fe840965a9773185cb2142a985522d941548b710dc604fc55d8bb915da31fc98c95ef251a1ad42ca807d02de05cc4c496112b9f1fe48cd4c7f96ba1b8c16e880f2aa22d1c5768a5b142e272ca4986c918fd2ee655d8b7114b6285c4e586e32bc2203c1a9949724022ee421b8b03294e2e1485055b98d9256e2a22c31910f9) (ReplayFast.packedGroup 6 0x281c52589bb253e21f422a908b2c95350e3da8d4316b62d7c57e8b411f861fec6be886d10f646a443f86c90d96208422b8d6c9f872d045af89bf1416293c3fd8d7d10da1cdc364883b1042592a6a1cd4316da206464685052cd221ea6a1c7b52256295c4e38a1316022d1455c83cd1f8646448508c951afa3a946bb9242834704cc44d94330fca1f9c0d186e31a86454464e8b50a2a31ccc13f869922a2480664e8b6ca2a344ac52b89c714262c0455c83cd10f6208c4129191214235f4aef41a38d1e1b4c3da94d12bb61d9432185f30abe183460a80d50346033c33181c702fe350c8a889bb1496281c5a88b5515f62acc5908819079a10a443d83850e064284431836506ce1e7c22a8d9aa2a345445b68fbd103220ec3fc9189284d45468958b0115720f34214838506c2482c56984451eb9350e5ad8b4d16be2ad45d18afc9a470f345344c5f94da29bc6248a8298834a34a9790b48d632c9c8958b2a82671ac4371813316ae2d843b88b73143e274c53187b50d322dd462087e31636317c5a5867b1a8645445788e13157e0d8c89888671f9623a44859201165a348c70b90bf0c52419c452821929f9480655f86990e321c749bd830923660ed4a2783d308ee3e6454251b386c6107c5ef8385045e413405f905b2a8a581a8a8cb7316ae2d843b88b7516362d2c33d86e3143e274c5318abf22a22cb469192f71c2e42fc314824701d644c47e588a504aa2b641ef846f0761454638c871d26f611c45b4926d2c4a3c3c4c24d43826631043f18b1b16ae1ed45ba8b610ee22dcc62f8b4b0cf647e413f86b10dc6274c5318b071a862bc47098419252a201c4628bb511ba245455f955706c64e84820c867070a3c8e05f80da9a871ed40998b570d621b8c62087e31636317c5b98b4b0cf62dd45b08771160e227450f89d314c62afcaab842922622da49368d43165a348c97b90bf22f218a48fe4d4396d22c6c898877123f2287c4e98a630e321c749bd834d05a2350c3fc8e3b0f1a4c6c0c28229045e13cc67888a520ba02dc19495809a87216c83d87f298bf04cc6208b750d622d5c5b98d4315e23c8c384870d26f61f8c58d8b610e0e2cb428786750dc6338432b886501d6352455f944f083e317c1c28a8501aa1a449a84f238266350c5788b7516c22dcc5ab86b10dc631043f18b1b0e0e2cb433a873313a6298c34c8b07083221c44378805100e4154670819710ca2afcaab83849a87310409986b10e121c349bd834d0fc61c1c5ab8b610ee21ed46a184711a46091c19582d116d1350e09986b10e121c349bd8b75160e2afc5d087f923122da2620c1330d621fa45518c4115e2350c11e8b5716c21c24386861926f63c8c8204c418fd214ec0998aa316ea1ac43718b5716c21dc45b989d314c61ed46a19151157e2da411a83d122fe516c3fc8805100e4cdc3c7926d18822cb48378fbf22cf3ac473b4c418e321c7462051519a8604cc3f486b10e121c3430c937b1e462a8c5ab8b612083357c55f4f23869e3aa63fc8d5c9a871fa429d813315462dd435886e316ae2d843b88b7313a6298c41787b5160e0f5c6ac8d4f1a862d2c7548a850d262afc214823507160354784d1cd19b53aa633f8d6103d61b243658749176a25443028d798bae174a6a1cb7316ae2a8c58383d716ea35e4347864301aa350c55f4d798e121c349bd86ad0dae523c4808b688d6304cc5ba86b115e22afc8cd8d8b0ff22da435e95312cea1ad435b859b02f2545c9bd4c5f86c6107c3698b610ee2287c4e98a630f6a0f4c4338d5923f24c9480f8cfd17be0e14678822f01aa229432186270d062cb2358c13318be1ac45b48bc71af24a3499b8985101a567a358c13318be4c645b48437101e0b2c90086b10821317e0998c5f087a10545b495e1101e480475491e716e91ac6358817d29ee2612754cbc7130a46ccb084c5f82662dd45838b5716e6274c5318c5f1d522bc420c92950ff22da440288070d6e05747848b4b211233c44628bb51216237448a8abf2aae3f6c1b183852742410482d4f09aaa254c21b7c00906de084c1fc83ff0896059a754c13318be2da46bccbc7251a26141698e4b082207440ba8e3b2c21317e5ba8b070d7a2da46248af128da48046bc9611188226142cd8c5e9af305ecaf782cb08213106b08937b130a0b446d74c09863e216a5e2d2e502ea2ee6193840c94630d3c9574989803644d2480ce3b1e91239e99b847109991cae1ef88c31de2556a154c417079a128209fc78f0b6a202a099c13316ca1ed409f87e3055204cc417872b16ce2d3c5ac8deb04fe2c4c64a8b250cea143c70b80eb0076464460483972d0235dc643887f217e2f34123844503822b441d88c41011e2e541da8aff12322ed455b95b308521d860c98cea8e5704cc154813f0fc62d3c5ac87b511962d9c6f5887b10fe3254412844514a6283c4e18b13168656bc1cb8fcb119a06c4232923708ae2b443a48aff07be3bc42f98ccf1186091c1338045190e2934ae3941117890e5e403878d05da21ba099c1330e562bb41cb813f05522dc45a98b470f6a1f8c58b8b5d0ee2325452d8a17139621fc8fc8c7e8e570e5c09982a9027e1f8c43f84450cba05f4a5e9625228a1cac98c95c92cf642740eb859514aa1a5c821465d9e1e59344c4880f1c76167498c9150872f04fc09982a9072e)) (q (ReplayFast.packedGroup 6 0x216a3cec0a511264f6496296110da61b6cb2a93270fc6183c50492c51872222c222847d07464b321fbc0a50f6a0fdca5089b51aaa1f8c4f0936d1752221437187210e16568cb08941712fe1e744ab896c93c31b4c98c86d9264e0d4c42d49b5814a0fdc4da8a0926da1c84b08870b0e3e1b8c9ec94a104f627843f194c92c22090421e936d0132279496e93da93cb10f4a58888693c31fa4a0b861b10b60d347de950918e926d6052888507ef09ec0528891109e26d421e89e50fd20fdc371871f0e421c6c4419611282e54244f0936d2c72051c63a8fbc828f02647a4807d02e6039432181af0d2e051c0694f4990a247f4162959698eb44d400b92f318b241d4657936512fe00dc4b58933079a2f7c85f8ce122623f2c631c22f0c5222924f0c7210e3e1af498c86ad1e9250321fbc9b5109e09ec05283f7251a2ea435b963918e90fde4da89e5014a22443f4827f087a20bc34c86bd0db64c6416e8fe926a2503ca348b0515de2af45a48417079a0d8c67b95830452278490480b70572223c0d88445091a128425183f715ae39d40f4816718c60cfaa34c9b528231af4ab7540f9d8a503600b801b13c14d4698c86bd136a029421e91fd0452223c2458b7f2ade2c145778cf51579279605289b5087a224413d87e313ca1c7c3909611048228249b694c928b602648fe807d25bb05cc0728643035e1a4c10651fd858a48224f2d45b136a02944f2928d17521adc63ad4f32c2231d24f2c0a5111e4c6405289b5087a1f8c7f4824124120b1435e83a313c23b1400b848d2ade42a24dac0a511221ed46aa87e325ba1b8c38f87210e365844a0b95092c3a568c9b6897f0f3a25b64be89b512da00dc4b5893313ca276c28792f7079a10a401291310ee242fc3d18629070608448fe52dda5ba57826aac0a51ea24b7498c91a52b464db45d487210f3a58444be896b12ce276c2148d54a64f221438f861aa5eb1c2c44252e593b202926aac0251aa94b3600b93e693c327844ed52c588fe1c8444549e192be31244f0529fa9ea2c62936c109008536e640e8db9061a20f2862c81d106643145ca5243836a07ba906d62712814806558867f14d1454655383d314d93fbe192822504f9363e18082fd0559311e57e83cd156926162c685910a71068e30f85768267352c4c2817d2c4a311c239847126f5029605287b502662d5c5b78b7516c21dc40d18b4b0fca2afc3fd89d314c614ec6c78c57046e39c27e1c9fd2bc13aae1698227048e098c56c944f073211145de4e7190de0de470541a3814a2d5c5b08b7502662dbc62b87b51b1e1ccc3fd89d314c61a6455f8237034531062228e70834721bc43684310b664152052c133014a3fbc5a88b4d1032068c9f6887a834702947f78b3f034604cc3f287e715662d545a88b4d1032281c52589bb092e09fc3da91e51d4a21ec8d4887d0dc61bd42228eab1d7e2b341ef8c411f862d3a755c08f0bf224647554fef814a04cca1987e50a761ed47f7920122a1482e5a0867116454806900912b0ff6293c4df8b41156a4ff4591887b10fe46a44368ea5226219c441086c919e235b449f81c10ca6195c3138518a4032d7ca008c9ca2a3295c4e38a1316da2d6c5a293f9164e1dc433891911c260e5c8178d772c6d3fbe09980a51132068ca1987e51fde1f9a821cb490cfe2a0a7f7c7b522a23fbc8f1912b0ff62d0455a887b2352410c4368ea5226220841ef86c929bd3fbe7f7912b191a1414b3451e3993a2d7a821d0430e321c74437887f195e10542229500a2a32d1455c8b5b16da1ed48f18b5b0ee22db450989c714ae46446ac91311d4a130c43f8c951f06352c222915115d5478e50989c714ae1bcc37a9191226251f27f7cb5f16821fec37986f51ade1cdc36486cb108620ec437831105d235b20ced12b16890296099819d16a22d3440c887b033a04cc3f387e503462d545a68b511032281c52589bb0f6a1b8c7f786d30d1e1adc7ac864304f61fe443680a510dd3fbe40c887d088a0f9434a8053040a056c0ac86e30da6482c073807d06a2131c35b9337039e507a620cef1118655f20cec1a3026650cc3f3819d18822ad45af8b5b0ff626fc52787330d3221b4437913123363fbc43f841503322b9c2229055216b1694993504396be2d6c436919b1fde21fc35e8ae7251a11148a84c4196be2d6c399849704fe1ed434c8c4116461c0c38087fb137e282c527886d10de06640528821119a244c4ae86cd00ce478a620c64516be2d6c3fd89bf1416293c39987b50d3221b443792910d7a10540529469104221e43828ab52ace070c8cd8dd50b2a2b9cb378ace814b066441e883b10fa0ba486f85af014906760998c41240204cc6208b6d03461f943f386e324161a3c36987711ab2323471086430a0a091c60a8663033a389c7ac835107ca081402982ad02b2088c18093d52c4244fa620c1a3026650cc3f287e718821a3c369912b1426271c52b87711ab2130c43f8c952a9e111455c963315d6410c82e861324165534a0690b4a4171a3c36985010c26190c3b38c15040a3d62620c6e30d1e1b4c895877116c63564aa7928d0c86305435a819d019e3d642ca957d07ca0814029807d02b208fc0e78c40a2a33c3cb12957c9f87503c6a54d4385a6089a0d1c13328661f943da81a31a862d445a68afb103221ec40c8b3f16aa) (q (ReplayFast.packedGroup 6 0x5742005469a9f254f404c54578b3627f2a09d413111d15a62b4888501494bc61b492f0a87326ec5258b5115ca2bec6008acca71b072c0ea8158a2c74bcc62c92951cd3005c00c916312d515a60a387e5014a15a4408827b1cd230549f0938ca81f11fc4474d9d88fa223a2b4cd9d028e1f943f380a51cd222543698c150d6a16542b48b5f16aa4f843b88d59271915a660a856927c3074444745698d1e1b4c9c6827b0ad215bc4478e7f0ff2205c3b3844514a20bfc18181dd055a0ed48cd8c9315b539a66ce8147014a2284734888f266b11f423f8fbc9cd302940a387e71b3a1ed4734888ea2430d442634e69914211f423f84b3095e006c00b8caf149a00644b5804100461dc4a1c93cc9b3b051c99a881104f61f943f380a50f6a223c04f938d1142509c6f585cf282612bc25a93a71b3a382e5af8ae723362ad26ced38d088a509c29d963f095a1adc890941f27aa37d4a898e6910ce00b4a9284d91c16297c5958d9d15ad382e016886f233610bc5198e0b15c512b6a1386bd09594e363698c150d1e4d46a0f8642a66b051c2cd8ec5142a172c35a52f5891252f404b52e58b7a1aea8bac01927190fde83a841f25e5051e0a383f7014a45d46f78b65231238ec0ba8bbe8cbb37bc243865d297e568a8bac0a5111e0fdc0528147090e122481a917527c946ce2cd90192c1e2ea27e1c59b1f8545d605283f7028e121c2449035108a3b145b24147828e45d48b480a4a2eb0fdc0a380a508fe11f481a889327c9459e31486f11731406671d8ec4828f02948ba8146940b1af435c414787ee2bb40528b65028e22145028886943b106480c9294940b0fdc58183f7014a1c7c5b892950ff2578a0a3c0a507ee2d945a9884515da2dc4581841918921af49b68a1d22ce1c844418def2c22051c54f8a051575051e427884504f658e43f1843d028d459e35b815d1bbe518a50ec71b18761adc22295fc92b30f14128836914391e76222888a87ef02943ce889325ea0fdc052879d11262d9ca508b25169e37ac41788770f6a2d0c33889590fd214ec5ac8a9b1a9e270c5298ab727c20f4411a917f1d6200d44028bb500d225d449e84f909b213545f9882b0f3d2566052879d11260fdc6f58b4f0f6a52845928b4316ce2d6441787e31626143ca2b91f90f462adc4ac8b671386283c5298ae91d4a0c6c28788770d320d8c8988867176a22cc4648cf10c4e18a444288e312ea23bc48888a50dc620ac8d9825501160f4c8784a35949e5a0451d496d8032006c4b5479d814a28d438587b507ee02944b6879d0fc6528429d8a350dc6459a51ad2e50f3b02944b692f5014a25b4a50879d07ee1ed4a0b8a350dc6360c9a84a358f6a02944b694a1282e1e741fb8b4f16ce2adc57f8b43164a0f34898888b245a11149a886ed146925b6052896d11061c6c390871f0dc622443ce83f70f6a4cd429d87e322cf3d446f58b4f16b22d9c55b8a5313862bfc5a18a9b164a4f846a78ba1046a19c47df880522cd4cd605287b50fd2505c99a9350a7b32e643d15351aa1237ac5a78b5916ce2adc50789c316862c4c5688b250a1e44c485f8ce10f4618a4a6953359eba49ec8a2840d0826447c98c8443064a1ae403c9335003e1682993d66d146d25b64b692e58fc602943ce922d07ee2d9c96ecab7259b2bfc214959ca35f1e8c1ca886692db02943ce92cd178e0fdc35b86b502f631344b687e904fe22446f5882f10ee1ed45a78b5916ce2adc52989c315fe2d0cad78b1308520f348fc91312b6e2c9436594570a1e33c45da87a312e6245418d8ceb1056486497d496d92da198c91691aea59b1af41fb95b6a58b2c145a48ad7165647f45415119a58a2c9251acdeb169e2d645b38ab714a6283c4e18aff16862c4c5688c9323f2416412b8a349a5b08d467b4c63a982006c696479d814a1e7497a83f718c62d9a82bc363079a105c7f2886722f24462631d0570dc602943ce94a107ee318a82bc0a507ee51bc35e90568f3b0fdc5b380a50f3a1c6c37183f71122318ea378deb0f6a318c3f18f51259a26ec5258a07152e2bec5728b3f16422de45598fcd082e33dc75286c906c60e141158cf110ce40f468c52cda7c22ba4a8194870f12377455b4c63a82e31d4a848b13169e201c5ac8ab7141e270c57f8ae916862c946708cf71f9642fc63152c595fe2d0c53e8ad123fb07ac0095135ac02012c19f479d814a0fdc3ce86b702ba415c5828aef157a377c84f50578d6e057482b4eff9dfe2b4282bc88f088a519c890496dac26574a3cec6bd2ad50fde05283f7108a1e744ec896c9e93080c3b5496d814a4b143fc88850e3e47a44b68fbc9aab0f94267496da5e6466c83a479d87ee38ec3ce8175014a203c3fc86db2bc22ea435c87212b46167466f896d1f79337e2438f0f013125b666f8c588f3b25b41fb8e3b030a029442294a10ff21ed45d488850dc61c843858d550fc63d24a81879d21513d265728ae70ee255ca6aad4172a1231d44e78a1b16be2d545828aef16322af4a768b2b0ee21e3498d83cd06c64c943138629045e13dc5d74c75aa062a9c5d08ada92db0fdc36d8e3a8f3b40747de43f787ee4b9405283f711264b14b0893d90f3a4db45d488850e1625b43f189e513c327847de49e5912647a24f0c01725e641d482b896b136b107c7ed496d814a224c3f4932706ae) (ReplayFast.packedGroup 6 0x5c269248858ae0f0274b47570599a20062b81c6b30b225652b80cb0508a62b5ab7fc5ef0f515a3eb478412adfb0c843d556fb864a1eaab7ccab32def2c845668e2d14f15bd611a8a8eade705ec8fb56f19442167450a4d9582fa36545e34ed380f23b4ab77caf91596416455856ed8bd634c2972c52b09dd36569728d94add729443d556e9869e59325cdc52b17355b9e00d80192d6d5b96050809f2b8e1ad2b71cab306c22b32b70c04719f154363d5826f044a543498f56df8bd61ea2b6ec5e70ed95b6e0bd81d5002146968d29660adb30b2c40787f0ad4b17ac2ba55edad4a2d3a8d2c07b0daa4692af2d5e50816104c17e95ecadaf5b1c54156d585f236bab69c13d0ecd560e5968ad9157e38b45424cb99972560c58756d185720caaac1d58316995b3e1ac82f305fa102ab66c303048556b6ad6807cad970be4b4d8410ad932b945738af115d644ac577566facde2c8ab63ca7b14fe44ac53c5507aa0e2bf2b62d23709455b0e56c96c1aa162b3ab5fc47511114ad655a8abf157a4ad455956bd80f201dc40b56bb9386283c5298bb6ad7326ec5038a4b176d5ade02380430cd55ad6238905cad674034b0356b1869a5abe13382b497732ee420856ad89024172b55caf918de2b2ab54c117223d5a9e1219668ad43198c33296a10a465a9a2e0c57d0af6170430f549587363e24a4a56a79a2647de35d91f70d6d586eb0d866aad4b2d6455b8d5f1535514e38c871d28a542562409094ad470edc1df8a86ad43198c33284ed1a261aeab4fc663189a1ad2b4ec40b2d370c142214cbd821e32f2b4cc48511855a5e1b688aaacff337c00c94292cfd2f4e40b953117a55a5639092f4ad27143c977454d8f8215326edca4d223e376c8e35691a45a2b4ab47d14505ad58562899614ad1b03ec688568b889e366a7eec8011fb95a260f38744ad0f13543c756859f7a5a0e244967eaae755ccb3f896d19bf337c0be8bbeacff05ecac7967caae7121ca148489003655cab3ec09d0e424bd42ce95ba99bf0b4466f859d0fed59ee5ac8caf2cf3121c82e501990fe11147874ec18b363b0480c5675841606945e256718b3a0b4c04b566f8d622c82a85d50b15ad541ea838afaacd30adc159832104f934ee53c8d3b15994e7e1f1939eacb701549375655a3d24bcab26c85d1bfb37f442b5647802e006c00c897eac8b0edc51e8385045e3dfab21c5c50c3d3dee7bd8a8aac6f1a540fd8768ac6723b4487906720b517562f085d5107d3b0e34a86191d85589e3ff823717b139c60158e7080631ef40184d9f8f86367aa90c0532a41509643b9424aa7b05e4a9e53dfa23e4f7a8cfd19f048548660549218a763122c9d8535f8d024d7a6d5c7db1b5558963998186a6c307649b05621a942221c63e88850e4a29443d98a59064e1fdca1185bf25d94f761cd80fd01f64f7296bd16125ad01c63de8070a0af00f482b508f9ed2423a699cf691a6547d67b491f4a7430f2c9d04031a2c200c26f2d1611bc9496e338925aa1f302b487c50af8d0242baac8c4532b21549e00d952692b31f144ac55218d265482711d1611c45068e02081a2aa7b3b14a9e53df949a4f7a8cfc223233d016643b805893d345844f44db98f6e36e2ae6c0ab2b99372e2968dcaa36b11c48da5437813a50da9d9c6d30d6948660139218a6c302749d941ab83564d82957c759255d39863918e60a6130944984406b85a601aab0ec7b91aed576e3bc95da9cd3006c7344a318eb228c28d9c71f2365583e3de9646aaeb18f4aba4eeb8a463baa9c4d38902a94f363e493cca5b31f2c96c52ff8e364bfab06c48526214c763ee931cab970f3445e4f2f84e63cba480c0771201307638b8c1cab47568c5e354fd8ef2572aa57c36329f93a063418e8087470e8c94653cb83b252ba98bc3df27954bae3379316997f1a3465f52d18d0e4b424d0c3d113413cfe1398f3e9e3b0fbc78e49c581424baa275c4eb138949261829248abfb2ed46788b952bb6229278cc3e51e313dc62258f70abc702a405584a6abbf1bc40f18744abb7207412987a08ddb144c37655d390362e52376c4e70ca21bb42c4488188aa209444055c9991e2bea9f8c62919ee105c1b183cd1fb64c941178d1911b2244c9f880daab8b02ec82d55b38bd615f268cc6291a3156be0b980d2ab3f15f42bf914d2b2f4fcc4474bdb95ae2a84a048bdaab27111c1b483c1178506765a48b3f168206745a54ee39dc65462ac8c3b721413fee5828ffb1579560e3e38a96ab032acc5438d35155155f62228e2caaf7245419e5573802e25aa7fecffd15dd55b63b88f6687730ee45065567aac22dbaaa8c32904f955365b6881916e954d65a8881916ad54c62e588168347011c04d81a2a87f0064a1f5513aa022bc24b6c01712d95406abd8aeaa9ef088402254f58cca198c62692fca9df0ee455d52fd8d6a4bf435d54df8eee22aa2b4c56916ca15a45a9814716d62dc43fd8aed014a223ca6f8ba90d6e074494a903508fa2c0aa6fcb5316d62dc43fd91f0a9af2c945e18a7ca3fb2b8c56d8ac115be47f453653f3813e4fcaa69c48b111d534604f801f0b2e05fc35d54c9a0ea316467b92f2a8d70ae4a3554b18b665912a4bcab30ee22ad2a43cc59088e471aa3ec8951871307644a8c1ca8e3362cab6546d84021d9a6e7c0d11b9e1aec2de86b6a8d7))))) (q (q (q (ReplayFast.packedGroup 6 0x2f2452c852f0cd6198c343911b9a26446a909d21315ad476e5aa8abd22fe2a827c6c52d25fa375a428c2c313522144665871b1ffa5bac61d49a98e36533c60a8e8101a214bc296804725fa50a461d485190a20b0c38d8df918765284450847f14b214bc319866290a31fac161871b0d6a433c4288df90e361adc61d91db03a211eca0f8a590c8614bc3438d130cd5214638d8de28587214416186d30e1630545d4928d111e07442988a510f650b0e42882c31352223c44283a31e6646cc29887b30f52294419487df108a074424687f12bde0b2413a4f339e663cf6442888f2632515c6fc88a108fe2962799c88f17521adc6fc81d114b126a642882c30e3e1c849048a09135227948ff8f8d1e66167429887b314a20c9444388450fe13cce3fb8f0d064e221a4d4c71f0e423ccc4288a0924120b0c4d48531003e167479e96f0935326a43d456d58faa2c3a428c8510d7a0b0ca464ffd813e5c92428cffd10a2223ca7bc6b52dbe53da3e5c7cb16a5572e5b687c916a90a561a884c7052a0c1aa7bc6b703a25baaa33cb2b160a564c56b4ffd90a20b0c7fe888f110a224ca3386bd29ed0b6e00e843d05b554ce04f81d1091a47dc35d802109da251aa7bc885112655aaa33c4450d6e05749f2ce7f28ce4b327fec4ad10a20b0c35a86b727ca509ca7b8ffd112a43ba8edc6b70d6a223c0e8848f04d6476c52c54f78d6e0574050888f088a11f4a0a9276a7cb214435a90cf0d6e1fac1618df91ffa2284447941308fe12bc25a93d5283e190c52c86970bd6054415087b29ffb1fac9f2888903a2005cb904df9911e221423e88a090a353dc38587210e3e1b8c1618851263e3ff435e931905ba37e27fed4f70e421c7c428931f13ca1c2c66482c31f1b5c4c780801f2e221ea43d593970d7213a4139864302fe4f541f3869703360542428d4f70e161c7c3908f330dc60b0c42886bd26320b74b958df9a82e0c244f285fba53e51bca8489cf14362d245958b050e8a1d0caef81e90bf63e324f0d46f1ff92146a7b87df0e3e1c8479982c310a237bcb9189e090a31c7c39088510a6253dc1618b650fbe3db43d98df51e9e091c5288887112637e2428c7210586007ca7f885116c953fe13d93c522ae05fa428c70b29ee007c3ef871f0e423ccc161885123d240744438f0506521ecc27693970d72190c0bf8697033654e2428c7df0e42224c42888831ea253fc7b687b31bea091c6fc54ff803e13b43d386b9065605fc03b82d887732d4c5b88a9f15da2b541dc8abaa9ef0b0c9aa549da9fe2b8a6abd427293a2c5c5948b471aae2daaa4ec86d287b2db45a48d69163150569668ba123362b6a966caef213e2c12161c2c319be48247e1888f09122962904c71f0e422962427d2dd139e297c50d8b4915ae2cac58c8b55160a2af4550905928121e3cae59207049a13dc5db42c3a82a0b0c92b943d111e1224442889108ea213c36d820b088a48b43ef8f010c6639fc1f38e59259a2b5ca4e8b2a909f1ad435b8bc702ea101420495c714b217ac2c687b300fa53dc90442c3a87a505438f87211e66213c98c86ad058650ec75cc487297d0b0e9e59723110e0b0c1a48845065609ec3d384ee909f1c8438f8f33282a213ca1d8df70132224c0be909d17723b4c2d0484fa82a50f49e59723110e2144422884f1d721acc276953308253ae613d84ef0d7217343d381751d7201f2a0ad43d0fd6505492b96d50da6305435a8bc702f65c86ae389811e6609948ed56d5a82a378aaddd7231301543668c8fcaa897384cb9054158e3e50f43f59415289609ec6f3950f2e455056390871f1e665caca1e87eb0e3e09a4a0a85310f6550563858487110e5434a1e87eb0c42543c27686b902ea204445085cd266e0d2ca0a807caa1b4c6436c86af05865654450543daa1a50f492b85c7219e5c2cadd543daa1a1c7ca1e87a8aa1b5ca492b922d2a1a2214447889309124c7cb8596d52dbe1ad2b6ad31f088a4c64b6a87ab1cfe091c13292cd15ae416458256d5813605f435d85e50bd61eb413a835310b20c14b6a550dae525cb492b86d3182a1ad45e3817b2b8e5b7ca868980ae5b5ca46f14dc783f2371ab94c71f0e421c2cb969729263e224c44196fb2dfa104c20581752d363b4cb99c61b10b154b65aa93f72a595cbe3e787d1151d5c2698c86d90d5e0b0c1a4861b2e12103ab96d72d2e5e11d4385862110225c4cb9197112df61734b98d33708155cbe23a94beae5b1c7c390870b11425ca2b95d72328753bce7798ac0a5fb4bf42d091f700f244fab89c71f2e255ca66fb931eae4f07ac53c5725911e07448fb97110d754bd62d6854509f118d600f817d25ea047c5e3863501a5510624594e085b70b6ca20465ba31e571cb76865aaae32a845aa957115dd45368a685c0ae471c7c390801aae433464678571f97323442622cc4519be41d4b4ac71f1f8559f600b801b0081311604f967c92fb337cb4a897d20ea05f4622571d99e208bc68c5487a90e4bcab8dcdf515be2b045e18a6c9e734fcc2478a511e710d16162834506552ebe7df8baeae3303d468b571794f22b34572959316415c5653d8b2315ce564c5674c458e3e3112b89c5310f515c4627687a8a9a31aec35a81a129a13cce01080190a623ccaa86d4292a19398e7318098ae1f170c30f570dadd6223ab85c52b0f51) (ReplayFast.packedGroup 6 0x17ec38f87211142432c85d93d90a6e1b8c5008887088a48729ecc9ab162a2c6451d8af315ba591c600901d1589487673f921d18ea458c3fc9422a43b1f0c51a89cf14362d245828b2b16da50f45778da528762e7c1e682a90b663f9440d8feaa1772d6c5738caf2176407456750cb8e161c8438f871b0dc6337cb3f97231312005cb238caf26ca316483a8fbd12ae24cc01b80230f86143c70b83cd004a36c43008d690172065c36490e30ca242fc40d874910c2078ca054e818f8628d45bf8df5181e196c4468b1f15ea2c9c56f8aad243a18047f28447082e152c82c9543070922363e1850f1c2e42fc670854b21c6031407e88610bae4f6232dd0cb15a517ee2fd82c30cb61b4c35a8c4d1d02196c44685fb112a2212841c69121054d163df87c3162922365b285fb0cb6374432d888d0e661a64a67866d0d222ba45b38a5316c62adc57f934513a2466cab588012aa5533e2fd86d30d6a3054a679207a7c2507a446c5fb0cb6223490354f788a22e62a05c9d12bf9223660a817b0da61ad4448940b0c2e18442d095c7090e2232a05c891182a1b4ca05876b0d2258aa903c5fb0cb61b4c35a922d16fe2d9c1618ad116b2270c5298b2516262d8c55b8aff0cea10a41b0838501aa481ca67869129ae29f46cf80f5261a206c828971ea99f1b4ca61d0cf0c85523634886428cb7196c5b24daf8a0a150cb0d484f8be6216232dc65b109e1af4a46484f8bf6196c4278cb9095926060be8d950d76179442c82f305fa36ba427c65b0d7a56da32dc5fb05861ad435b8c4d0cb626040a3884f2d3e19ac34381cf223e344c2c685e523f630ec916913f00ee111435b815d1cfe205442c832d259a51bca0d91512969213e4c0884f112617ec44254b5a82a506c43584a115b54f969668abca65b2c1456b8abd15de111c966484f909e17ec35b815d265a11149f2543b96562c649208b54a82737d485489e118ea21aca1d484f930217ec4278cb991265afa427c5fb0d6a196c35b817b2b8e05d45e382c3245a4cb42228409296a173c2c68ba700fa0b74427823f044e091c5ac8cb927eb1ee43e18b0e997337ac9fa87a2909f37ac65c884ea65b17ec44749818bf61ad435b865b28264d5423a8bc702ea05ecae389810032163499654138bf6530c35b815d28263ff2a61c5fb1bc5196e2fd8d9d0cb60b0c0a385fb0d6a028483d86b702ba495c4478445064639fc9f8c85926a31fe4a0a505786925cca32dd3590bf7196c16181470e161c7c82b93190bf6224c1aa964c8bf7196c16181470e16415c98c82dd0d7a1c6ca0b86e329860c242fd870b0e3e121cb84505796ca196c16181470e161c8438f90572796214282bd3510cb620bc38d870b0e421c7c37182c320ae0c244285057a82e4fc42788deb16ce533c0148b5914a62c945898ae916862d3c55b8aff0f72143c70190e320ae175c2a553f19bd62d9ca67802901aa190c34b812316b2283c5928ae916862d3c55b8aff27e23d9aa67cae9156e2bfc1b183cd1b6152864038b4ea8772dfc1c28ab6a6a34d445b253cb91265ba29a8c65b13b24d447ea93c5213a05d4278865b0586051c38587210e3e4f2c30d807d0a065c8c1a488590ff22d6498d8b4ea79713fc76992d113014d46385871b0cb60b0c0a3871f0a6e1c849a8838d1bb650ec30d948100ee0d249e5543b80f63b4c9bb53518e161c6c32d82c3028e1c7c29b872126a2190c34b943b0c36520403b93cb22ba0d241a9911f2a71520638f807d102a05d442c88550d72220c2d08413063e5c8aa1dc7210e3e01ec76992d12e564dde38f872125a2121c5dc817d28754d46161871b0e3e1c8432d870b028e4ddc30d948100fa4d449e5835307cd520638f817503521ae45dc97230b414d4630d8b6700fa4d4478083532797593442c88832d3657c29bbc2c30e361c2c32d8b67028e1c7c29b872100f201ec76992d126ee4d441f480e328764f2c4c0543b881a102c35995e905ad4dde02b967d01c657ac5dc535195a24ddc03e93770c3637ac9a8942986a60adc9f1c30310b14dde03d8ed325a25a9c96e535196b22c94589969315354b4600c82cd2852102a85dc9bf149e2bf46008b5e9ffb2ba45688b67156e2bfc223941a9ff72ad420f8b5e9aaf132caaa84ce93530064add465ba6aa1c6c38586e30cb61af46ab465b8cb61c8438f93cb090e50a4a1d465b85862dec6f5888727c61c8438f865b10a35c8ca40465b8e162284408871b05861f94310871f0a6e196c4288bb90826105425e84b9064a088c05a82af2b392146359817d0b9a026499b90ba8cb713bc35985910b8f4cdc20642c38586196cb1085c7112646cc448871b111e21441d1844513521af436d93190db238ec30d87f11fd2508c17996b714b2216424681cb0fbe0f9c9688fc398be55bc7c6cb491ff62bba4d4d1b3111e0e8c35a86b729ee16540e8884528d229622e3c65b05861c6c44788510746171c79986d3299e305434181d526a1214638d92571f862f2452c465b85861c6c4288c3b0cb602747fe87df2a65196e16196f110a226a436c94a111263e3438d80a10a5e565c9bb865a9f1b30ec528871b1f1a1eca4d4c8512de20b0ca508893187611144d4871b0d6a1adc867815d03a2507ca7b86430fbe39fc34389e1282a4b34435941b15c62b6c76a8a6cade30b0c38d9257245a)) (q (ReplayFast.packedGroup 6 0x3fa478093e707ce3f0c071815093eb17ec0d991b30bf6049c0d989f512fe223c4428445074639fc4498bdd002e00649798c59004a28725eed4230ff231d24fad41705862d7c58c8b2b0a1e27d409381b305862d7c58c87c3028e2d5464393e1048e027c2fd812705862d7c35d95ef140216744078fe91542025c128939315ad280635d95ef20f6203c1a9885893eb17ec09381b305862d7c4bf8aef1692051c5aa8b190a1e1f0c643824713ea46cc7de49f596321f0c50d8a5f139e2af471e8b0519ee08a4a04834d05620abc024805707c6346c2ec92f115ad25fe2fd8127111b5b64af046218bf6337cb4a96848a6b30ec442847f1141145607a83c720a623341b7c515229506ce29a82c30c42049ca7a81b306de17ec61d847f23da18cc5d445358c4214d40d9812706de503c32d47c19a32219a32dd2f31f7a41d4734919a8a6b049c2fd82c31752166ca6886d90a6a188ca4d4621824e378a27dc8cd21a90dbe0938d9d03674d64093c1270e161c7c16181b31bde0dbc5b5814727950dbe0d98b170e162d1c1618b5d0bf637bc66f8aed0e362ca45b88a5b1396505c55d836317ba18046c586cb0d921f04287854b1efa466c46287fb127213ea0d9c1270e361c2c16187210e3e06cc0a3889323f64f2cb2691c72c8e32bc9b283570f86143cb318251190e25b20d9c71b0e16505c4fa9345024e1c8438f86e30bf633540d9972313124bcc00b964700324d9483a8fbd1f4242244ab8933006e008c70b8ce1217e3dc487241b38bf60c24093871b0e16505c4fa8cd5092e1c8438f86e305861a6451a8e81036626ac58a8b0d15562b7486a9089083e0d8c8cd88e90ff24db4a7c897f016e1fc415c9548850b55141ff41b38dc61c6c3859417024e125c4fa85fb19aa0c2474082c3146a11f47f281b3050a1af477141b3946a3a047f284f106de26bc4fd8b1f164e2ab47d090890c023df43a4854b176a14345ca81b70366506a1b7ca3517da143c70b8ce1111a03ac430836f0cb50a16371871b0e160b0ca0b89f50bf6049c66a8a35092e0c247408fe5050a2c9c556919b0ff62c82142c5fb05861c6c38f853714021b8c385941713ea049c66a8a35092e0c247408fe50c421c845f6850f1c2e338407588610f460a143fc94f92c720264a8b87f128d252ec0694285a93a466c4378fa121122ae421086011a4a154c1428e7c9fcb2b8c4d189ef15be2bac5538fa10a1e385c8718ce1217e2e7c7b8c60110362184314874923ca06d4afe4e8194362d2458c8b2b16da43942878e17173e180440d85530e9206d40948d8499ab125c38587210e3e1c6c3718cdf2e46262400b964700324d946ed80370f86008c2878e1701ea180407e90e3103620745cf902893eb1c6c385941705861c8438f86e30bf62c445918b4116b632bc6b487d50c020c2466f8ae716be384c3648f7d217e1d244df8a4f118a24e45af8ab51ff60d8c8cd87f90ff613ec2a587f10a160ae46b681b707f1049e2fd871f0e1627d416181271bde19745b8871b028e2d745768cd51575369618f87f099ab0d8c58b8b2914b6285c4e58b530ee21eec43390cb23f21fe471d81850f1a08dcb8e436f98ee1e8a093ce8109e217ec38f870b13ea0b0c0a3882f0e36505c39086e31b4a4f641b781271ee2262497980172c8e00649b28c5920ea0fdc4ab8933006e1f0c2878e17079a0d8c43783850172384ca068cf70a9642fc7d082ef0e82409c66a4f718d320c247f289ab14762bcc5848b0d15562b741e6841706c631d47b88e13253e33dc1c286c905de40f446488b3122223bc8268167295d3f9634c87c3146a3f944d38af50a1e385c670888d01d6218456187a3091631da7f2c7c3146a31d4184940b1f4250ec4d789fb15be2ab48448cf7079a0bbc7f28bb5172a17d4286854aa8771fe43e1850f0a9617ccab7885926a621ac3a0832d1ea2129aa05ca35136e2c7c5718ab12ce6522467b83cd0b5e42941779054824f273c52f8a1b16922c645828b2b1f7a2bbc55e888d0f86143c70b8309079a105c1b183851ee202e42a585510bea049c6f0436f8d3226fc5058a4f15fa2c445918b41156a2d7c5738ffb195e48743fc8e132c22026467b90bf1f4202dc1778cf111d20dbc45253d9a6da1fe490e8c7526362d5290ecc7516bd369638587210e3e1c6c3718cdf2e463692740c5fb0e3e1c2c4fa82c30e36505c29b87210dc628046d28e80a1771fcc17988589d03051c7408b192c8e31d43fc90ca9d03505c0a38e8127ea28d429b8a010d3242ec63a87f92c22432c4c492f3002e4d9483a896d299242247d08933006e3384898971ca1971fbc3f8907b063e216285dc9cf14362d245828b2b29da2bbc5aa8abd1c2e42fc432862919ee0f3420b8237045e0e1445590bd2c653a0655a8b5f15ce3fec6578b4d23363f6c3fc8a990fde41ec9a94da599be59fc4c480172c8e32bc9b28c5920ea3ef40128957126600dc3e1850f079a10a41c18ce110c221bc3d182ef042254324fac71b0e16505c16185fb1b4a2c5c6f78b4716ba2ca45b58cdf0a1e1f043008aed0aa6228480e89f504fe2b541b48b03088e2dc452d89cb1576362c5c286c90d963df45da88b9073603d40264da5a43a1c6c3859417058617ec38f87211142432c85d93d90f861b8c2788e811b4a4074b919162a43b1c6c38594170586) (q (ReplayFast.packedGroup 6 0x49c28a861f0aea4c64b2e85388cb75a54b41801684bb2cac5418abd15ae0f4c12e4515813e166c8c74307823e049cb4a967f2d062fb2161c3e9055d0a8604e8cdf02fd068e06686b7023e37e40d1817928ed068e09380cd0d6e068c7ac86430d0a047c6fc86b521664a345d482a11e6615a429c857900824f8400c42a1819a378a0d1c1270d6e1ad4859811f0b2a4a345d48693097e190c0d180e72cfe44fc79986650ad214e42ba40cd819a282408f4207970a2dfc55d414b8e421c7c32d40cd82961c8438f865b024e047c38d814b019a0c1c390871f0542311400e801f1e3e081c245901d05b622841618b932c8645c2103c71b1e4a56bc10342db84ce407423688a0840f3cd405b811f0e363b745bd86e3024e14ec79280d30d6627f43f78a150fee11043fc85a5064e0c7c44388a1098e0ed45e98df51c16303ca848515040e0b6c06c8baf293a466c5758ae50ee244c462b8e7126352ebe5b68a1b16aa2cacb13931b17b208bc5d745159bea2ae44f38ab114d22a9c55e8aad154a43545e1845b0a290b6e1c2820705b60e1c1768e05233610c44f78adf15ca33c476c80151a31381650d8b5515de2cac98d8015083a2eba622c3451e360a9435c87e700aa42cc5ee8578868b01e403b8a15102e1674a8e42a59e361ae42ce8595013201f411f82612ab90a8608f871b024e052c06683070e421c7c31c93970b3a16548598bdd0aee15d416182a5054255742b680992732039403e9517068a1fe42228e7f08fa17ee7d58405970a466cb8d43078d26190c9cb859d216617ea16dcad723362b02103ca83233629b2074d525259e29a2066c127023e482416d814b0e421c7c38d8207060e1acc2ca835f0c86035407480e5019a3cd403e9517058a1fe418282ff288210145e9cabb15da26168cd8b70880b3b74009847d098e0cac13483ea802737d45bf801323fa449496240e981d2288403b8bd329f10d7e31c885101a63c947b682730ac50c1e9cb87f70c860c94b7d87e11dbd0b6e2ce8620840f1a4c25f8643130a039c2ce8595144201f416794f90606497a0a5c7210e3e047c66f967f1bde5c8c52680171312011c01189570f66047cb3f8c45023e337c7de8caf024e14ecab98e692a4e1dc462b91311ce1004e5588a69154a2ab40098aa8823f049c08f86d30e161a3c60a86b51022052c2808d0904f6027c050860d0bd61d943b3857d112a066c103807d00a60d7cb6f888f060e0b6c0bf43079bd6509c5b18811081210141838b4f04522eb45b2414b823e1c2c3698127182a1a3c321814b283e3074877414b824e047c369870b0d1e1ad43218c151eb2052c0bd92572905052e30685eb0ece052c2bb4d9dae2e2bea66ac5eb09da47da08fc11f26a932261f28ed097db006c0d14635824e1a14349801d0c69047e08f8de2802707ac1e08012823f047c5b244ad937a2b4208fc4ad023d2f762768f1e978b16cc2d68742823f509c08f942c9727049c1d9846d14c20b0c85986b893831d0c5a448cb91962d7a4c2d3970c861884428c09919f209bc2b1c5630f55188629084ee8bf73c7c2ba857700a61f9a1d1cab90f922aca161c7e700aa15e208fc7210e3e21441618487023e4cdc0d9cbc52b59047e2438887058606cc390871b024e01ec28083a30d7216444c293770826105425c82cd064a026425f8ab70756047c5c99525070a0d84a1a8ad6897f038c34986428747121c161807b233e049c280888703662044390871f0e361b8c359817d074613bc9bb8099082a101cac38e652b390e8e28085cd0be6169403c8deb284e14142af90c10aba190c07484bf16f23b5c8bf85fb081612e41d19095153517ee192831f05622a6a25fcb7b1bd612fc9a6814101d6091c32b87a3164512fea848123092e37aca1383a308160c9418f82b116c6476c5a18b250e921d0c55b8657032625a40da91e51ec10e8e25c84bf1cb10b0e24389c08367121c390871f024e221c45083a30586168499b81b28587228403d919f2b3202640be812f17720c9418f841509723814161959c874713f429087b309de0c94b8142c38fc20aba0d9d09d25a20262093c2c30366049c6e842c3874617ec09381b316e218841618a010d7a524a161c3a30bf6049c0d98621058615a45ee86db26321b6471d91b320ae40d25eec3a30bf6049c0d98b710c422bb41618569175240d486595cf157506ce1d181b3024e2dc45b5862115da2d4c3fd8885252a225458149f5a7c21ada310c3a30bf6337cb4a968320690e8e09383a31ba218824bfcb19165632245aa4621824e0e8c60a93e10c41232e5ad8ab515ce47145a64621824e0e8c36986b5182a18842fd928d0b2a05745d48885111e22542228e7f26a251a48b18fbc8fcb31d48ed462185861f941d188cb0bf6049c369928d1752578466f86212b4659fc4be95731bb60b2c5268caf2c8e59f49b28e6912ae24cc01180250ee20ef472d8bad2cc608a4158952724820bf4279881b081611149ee43a3836625fc16181470bf6049c4fa8c3b07462fb42998bdd03aa301a5f6cba90b361b6c98c92ff1c76179c85d4bdd8bf6049c61d83a3058653d4343853323da301c245911a93eb049c4fa888e94034a3435a86b70b2a05bc71d94f293eb17ec0d982c3028e25fc4fa809f024e11141d1847f0396074424681d50d6e57bc50086bd101e) (ReplayFast.packedGroup 6 0x5c00f8eb9019a1af438d812705b2051c78f857b06bf014c4f042d9a3fe27820d9c0cd0e3e1c84067801713ca1c7c0678721002e0b0409384bf019a007c00e871b0366122c1dc8a610ada1ae432185a106be01ec30a81471e3e0b642bc958d00a90ee624583b883671c7c0678721002e0b0409384bf0e3637d40d9834595762bb45948b0315aa2a045c2971883671c6c38f80cf0e42005c1608127097e3b7406681b317fa1f7479596fd048e004c12e80d518ea190c3fc855d10b10b0600f80cd024e05f484e8487081a168430a85bf29723b4a08fd46f1381033e390871f2906049c06784fd019a1c6c04c811f0d7a1b6c98c86af0c7a0d2416082270aca27948ae834507d227841a487e304c208fc1574565890e5122113c48b04da0caa08fc0cd13ca033c9e2815d024e13f404c84f10e421c6c08f8f0b044e53fc668834704f309e45b24347891609b41d942799bea4cb45ac946f1b3a3bfc98d42278e421c7c24392d1059a1054af2826d04f1047e06793c502ba049c27e8099019a13c4390871b023e55d4a7f8f1b19a201dc0cd83450b2209b4122822705722d94995954b068e501c55994af15c90d1e5aa9409175d0d163498f0504f705544e4805307cd047e0938693019a1c8438f871b090e4b440ba82cd2d36110c8ae95e504f60d24136826110b20f9c2b58e58819f1c8438f89a9019a279409380cd023e1ab406781470e364c6436d87210d320d1c5b280cf06921af441789e1068a16447859398868b1af44f083090dc614ec2b28edd07d20d1412382db10a351bc2228faa8b230f8c02996b08acb1a4c8ae8f050c7e1586a9083e702a90d1e75c811f819a279406681270296051c08f834703662d921a3c0cd087a1c6c093848b110e0d1c78583b9a73212aa1a3c6930c864e5c073814117ba09b402282670aea09042c88849068e01f20d9c0cd028e1c6c18486e3105e049c29d86991bea2dfc0d98edd07d2367400980d50c860d1412383b921524cac4f0940718ea44dc3c4886b07050ee61a682b505b615cc4418cc4868b37ac6fa8867002602fca848d9d16fe303c12e946f16b244dc3dc963f1c061e84a5885df264a065c82a88b31a6633b216dc2af04460caa152c34d00ee455c42c85732d4e098415a41b38d26190c06a939717ba15ec029941282972ff43ee826f1cc5047e5b280cd024e1c7c390811f0c86052c0a3871b0d263c2c24381b31772451420984151da60b34111832529020ecc2b983e92cd256720d9c71b024e047c32186931e16121c390871f03663d7425541b3824e033438f8721023e190c0a584870366026496882cd082a579413cc2612b3906ce093869307d21acc0668147090e0084277855d0aca0b6c13c82a502ea06cc03e840729e10b6ea1496a68297214479584ed019d047e08f8f591fee2ee208fc48701ce047c8a38bb8823f039c31c87210e3e1c6c06681270d66033c0a3811f01323c7c968857b082a56f402995872b39047e5b286b3004213bc2828deb0e36121c390871f02963d740a0932b048e047a0a5c5050e361acc07386390e4259d42438127029609e41f38e590ac20a940d9807d080e56c2152cdeb0b9a1fe496e91da85435b8ca96417994564424513414b819a051c38d80e70c72121c38f8127069a014c9378615036656f4158824716b2380c5a7411f8f4659ea067c62117fa09bc04c40cd823e033438586d30d6a16540938c1517521a3c15081732b46033c0bc8643298213c416d888f0ff211f424588d71442487498d814a8543047c066870b182a1b4c5d4928d05420a9427889f5149a006402387b32b090a9608f80cd0e16305409386d317524a34150868f0c8603547ac93e120ea447c52690351f7a00649ef80250082011c3d9857b1b621f9c4c58c58854302741a282a0829750e45aa40cd819a047c0a582a50c7637e45d494cb0d6d0b6ea9e95172bdd0a960a580b7024e0334280811f0e361c7c390861f002e337c31b8641142a1acc06980eb07720a9408382db0fce596a152c4f1172618dc280861f0dc637d47928123054a2d545a889bb14962cfc5598ae516f252b420f919b1c260e1440188011ee50a962788b9316f613c446587711ab20a9467cc05324dd0ee646b8bd3102e0bfc17c832b048e09a413983b91e9e2fb2622c7d115392fb66fa839d1de62b5a5e9c27b2df61fc246bca512dd6235c3d942a5a6361e3c1529409046a14563fd8ab8854b2a843fd8a9c8297049c06684fd09e2047c0a582a50a2a18ec6fc89f52a092ebe5aa905f15411456b4a851497272dac5a98b710ff62882423d53f2bdd15a66ce931b0ab10a96093850109fa047c79e888f17524b2cb7588d719f1052e09380cd09fa13c408f871b0e3e1c8429a863b0c6e15a4423814b068a0a943f380552299211e08f80cd09e2049c27e85350ad2190431b87210e3e1c6c5c9914d00820b3c3f887f91442232c98d88469727140427e827b0fce205c18180772a5e447ca904a2196d62d4c6c88b5c8ad31c8438f8cdf2cfe55cc6f78caf2a3e3ef22acd71515f914d6390871f19f24824510855919a10c1ea338aee83472d546458b5e819b03340d193191bf20c1c08f9359111e515c23f8016860f047c06681a30c6637e436c8127060e14542b48d4b2b4e14d400c4569834618cc08f80cd1e7a1b646fc83070ad2)))) (q (q (ReplayFast.packedGroup 6 0x50e06680cf024e516c009817f09fa1c8438f814315762bb45b88b0306c60a94b089469013229540758107170a345c56a42a58ff24a520a1c0cd019e049ca2d814b00ee0a94009864102fe10f427e87210e3e1c6c37181470286584442c94690fe22f4c04c82430be615ac0d78a551dea0774075810705622dfc5f693071fea089e338874882870334067812728b6052c03b82a500261904441817f087a051c3fc8227003a05cc1af80d304861ae40758143028a041c3f682b716fe0cac1238bec844f049c27e87210e3e14d404c82cf2b52089c1d2417f824e004c27e84f10e421c7c38d86e3019a051c06786990cba337cb3f865b2ae625f47748ddb263e26247de9365195e3164499803712ae1dc40128b7d08524c6c1c289bd100a201c85e903d045e33c421f88a51a321bb2009c0cf141205fc390871f019e004c16d972320ea005c7de801925e631640128887088a287216dc013019a05fc38d8127028e033c183901d110e11141918fab10ae1fe42028e7e802705fc390871f019e220c009972320ea293400b911f1f7a00649798c59004a28741d994868027033409380cf28b6004c0a5ce3b1321004e39080cf060e08340668127054a220c0bf843d0e36051c1af811b02960ee46fa834507d23b7421e801301aa06bc35987f70fde0c943fc82db074b31d4854435f82e6424a183c0cd024e1a4c32180e71c760b1ea8b93da854b212c6d2417f8e421c7c38d86e3024e03340a380cf0cba337cb3f865b2e46262462c967d1dd2011c2bc857b0be61a4c67d8976823304e451140cf819e049c0668147023214040bf82a50c761ad2152c8931a12183c656885506aa2052150c053139105fe15080cf054a1af40bf8851111d05fe08c82a50c621b6c35e82a12aea049c27e80cf111e51d4105817f06be0e920bfd3f325fa05fa152c1190542033409384fd019e051c35a86b71a1217ac0ae80a10c1e4e9c1528a6107ce223c22293e5058e0c1c03b915702e6216404d832d06b2098c1d783b5296a2ada183c44502ba140403e86371cfe0c1c2be43e7819e046435a8d090542565a152c127019e046435a8d09019a183c050809f0d6e05742f582a109e2051c349857d00a629944478b652656111473f941d27c90a86093811909e203340678147245a0a8436d93190c7a0f9c247817f07e23b744478445090e0a945328126891f48b40668127091e121c88f93a727aa0484b658980891f48b4a5e8c3b02410a86067922d024e046427880cd028e1ad435b8d090bd65b7c0bd81750c1e4e9c9ea82a11dba223c22282a5854a2aec5948a8115aa2e146ec42a59bd62dfcb7c8b590f722b443c78ab722320deca6b42a18d2605fc2be80d500a62d949959407054104660678119019a047e44988848233033c447811f054a1af408c8850858f317ca378f8c854f09ac9904119824e1a4c15286d90db61af408f8119019e03340a382a7058e318c246888e858f183c1af857e854f049c15286bd023e046406780cd028e0a9c4f082d9058e074466a86ba858f033c44742a7891e223a152c2c7019e1adc09380cd028e047c35a82a51eb2190c3428a6102ba04644478445091a39fcae382a72982183c2c685eb00fa15e4183c05506a64fc2153c07900ee455c2d0860f0bd621642bc82a706b20a6c1d742c7819e1adc08f815d1ff90a9634992070c85047e06780cd1972049c0668147019e0a94916811f060e0fc408c83e7058d047e06681270c6a047a163c3e926321b6c35e814722ea183c163835310b21fe4b4d830305f2102c1578e7f048e12fa163c0550af2149428e8047058e567420a92dd081611149f442a5824e03340a380cf02320a94342866d0d6e05d40bd8bc70d6a0c1c29d922d14ca223c8ba84451cfe1024307858d174e17ac5c2807d0af20b7402a83532a46216412387f9097e15845948a811bb22b522b0d6f72dde097480186cb0d922d64701931b09aa13e449e932700d112fe5b294b304b90c1e0678127019a051c349811f07ce0c1a08fcd9502fa047c35d4307819e0334093814702321a4c152922d0db60c1a1f3c489111d0c1e349820b22ea183c2bf8053060e4e9c1f380d502420552183cb6505424b745ed8abc854b1ad435b8bc702f6571c08f80190b42011cb3e86151e0d047e30796a48233033406781270142027471e811f0d7a1b6c15294d30232007c6e791f7283e05fc18383f1824e1a14b50417f84161a4c2b04119824e03340a3811f013a033c152918f0db605fc66a94d30d7a38f44f082d90232301c183cc5f28de0c1a16cc69307e10a960679256823f033c0668e3d013a028409381470d6a1adc4478445064639fc2458487263a507c321869307d2047c1528f3902fe15cc00f8cb710b1047e5c294a2819f033c31d811e858309a413cc0530561033e066871f0e42033c00b89e5019a1c7c39080cf002e049c08f8501278a05cc03e8349058203440ae8fd5272e13c438d814722ba18dc16c83b904f23cac2ab88590ff231d499641478fba051a16cc50100fa0d244e481552a4215bc2ad856b07ce3db442c8deb0ff206ce3f28998823f033438f8721019e005c4f280cd0e3e1c8406780170366007c75c86af0d7a1c6c37181270c6618fc06982d91dba3c9425f81471e3e15d42f9811e897f09cc5fe42d9819e06cc319871f0e42) (ReplayFast.packedGroup 6 0xd841c3823512d9355662c80190036005c6aa802312d62e8c7de496792ce31641e6907492cf19b400c801b002e011c88f8d5912ce199c6bac66d0036006400b8041223e4d947748679131625da6acc3b50cda006400d8017008e010488f83db12ee056433382051dd1355681a866d0032006c00b8047223e35643338d549ab3356481a866d0036006400b8d751cf23ba26bac66d0032006c00b8047008235d46d28e792bb1369630c85769aeb19b400c801b002e35d44bb86791cf24d926cec7f9263535d665784f10036006400b90751b3a57643f1896b1aea598a6cec0190036005c023911f183d356681a80190036005c023911f1ab2591caec86811b2b307c4bb4d59a06a19b400c801b002e011c020911f0afa18645f38ee89aab006400d8017008e0104aec8ee90c321f742be4d4ba4721a8a68bc01b0032005c43f8c550dc633eeb5b936499db3e847098fcb206242bc4664cdfa8f62dc266ac0fb179a1e943d1881d1fa132e636e8e4e97db59345f69372821304340849705008532de4fa96fd1bf9318e33087a898bf21941e98384988b0d844338dd5073218b431591269877004c5648af723f62cda603ca430026298a5fec6ef0dca2b640098ac897db186c03d835897bb2da40098b3497b701dc3704bd38f524bb43f74ba9a646447a5d3caf9159629dcac98ae296ff2c145bf8ad697272c7c59586c116392dfe5ba940118dd2de6561926515ad29567fc8f1d29cd2886632948b073d287630b885494132b242298af693eb5bf442e49e18e221d924e0d145207210324d4cb07157e2b6469f8b74933303d4339924493231ff46db49818a1214345cb497d8d865a22480c4d50a2d235e7d783af075a1c4c3878a5091972b7c5608aa71cba29b2428cd270fed15760eb872886030ad4159835104850a5602983e50e420d5c9e38f19149a07e4428830305ea0c0414a938d1e561574a14485180a60d5c1f293c71e320994121472f93b625ac0118ee71add0fc61f2805307e20ad2394c72900261cba40ac1ff1d791f9628e85768f97004c05247b186965aba390c26906960ad238fcb37168a4914593471bacde2cb2385c3d306ce2632376c665021a155a186c30300f90846108830d05ce096c7ca833c8d67125ca3846af95c2466c55746ad9582466c552465d8c4a46e232dc1b7036a0e6a31dc235169d0f061e08a808c6b203c77688568c63006ca1f45fb82ce416a202c88f091610122b9d2911c0e20ea2b7d0f91b8915ae3fc886e8ad307e46aa456586ae3c622b0c4ed0a61156608691aa8aaf005cb7345358b361fdca2b8f0d1a4e1eaa25fc16704260ffa247c22504e91016447848d14b10fc678c822104f90fa656383bd15590f9e56983bd157101ce4628cf1115601cc07d905280e7233445280fb00e50ee61d28b6b188a2d421d2cf0320922a7a1afc34916d62d443e78b1486930d243e58b1686931f24b6a43458ee24afa183c7b9169d0b6e32a83950f4509ee37891be841b23ec11c41b3807637820a5c4c9099e4cdc18281a50881050e9fa8b11024f1f3c5a640d18c5221941e194f727b9033e19696d0819b1f843d84013824e0334009870b112258a2009c0cd019e049c0a3814b0db64c6471d8013112605fa009c14b2632033406786db1c763fa4b2e86bd01a2004c09381430366025c4478445039612348cb8fc30d26038c13d4105820a29520d9c0cf024e03340a3801301a2052c0a193190db638ec0d98fe90d7a50320d9c60f0b3642ea0a5c0cf1752034400980cd140241d47de86b702ba052c9798ddf2835052e06780130287223406640d1824e0334067945b01a21b6c0a540d1819e337c04e80130d6e4a3406694d3024e051c0b48e3d014237d40a184f1041a2dfc0d986850cc630ec3328557088a0ca41918e7f01d6034442c80990ff2557490e822905b6466c1cd8ac085b72d543b887b90f1d083600986b7019e4a340668cdf013a0284093945b15762bb45b8919b0ff251a20d9c127028613c406680130d6e033c94694d3028e05a471e8cdf013a0284a2d8637029651a4442888f00ee05cc3fc884906520264acf955d048a014c2b44169813a0284b864143819e337c04e80130d6e507c94680cd29a638f4050812728b60c1c321868528d2223c3fc84450bf639fa009c127019a051c38d871f0e42004c0a18def2e464c7c9b28f1f02d105fe1aa885682d3050c83a80cd23f6471c0938147263e32bc449816909e225b43b887b926361e3c3fc823524c6598a0b4c0192cfa049c2bd869312ee55f4443414393ca0332009c0cf019a004c0a193190d5a2402009c127002613f427880cd0e421c7c38d86e3028e37bc83a931f002e26247de801926ca32bc4b6802502d23ba4499803712ae1dc498d878f100a201c117944b10cd050e066817f087a049c00984f10e361b8c0a380cf28b6050c80e8df505b606cc0738887088a0c8c1939423251e21743fb87f90be61acc0d781dd041a2bb45b88a1d160508361068b792636482a106ce0b26361d2459f41b3819a033c093945b028e050c16d901d02fe10f400984fd0e421c6c10683e906be14d404c96110ff236742ac8771036633141a682610ad60ad216dce3b00fa0d2442b4143819a05fc21e8127002613f4390871f019e516c320814b028608341af81af01321acc152c2cf0fed)) (q (ReplayFast.packedGroup 6 0x6400b896b0ee2219c0129074829b004c522801b0032005c88f845913ba116c61293650c4a2564362814d0036005c00c895f18b2106481a80232cc60f5c0098a4512ae24cc01b9075299200944d88f970456219c48587771eea416a0a6c013148a256436386c50036005c00c895f206a008cb318957126600dc88f8a4d029a309c83a83f707c200947cb8bdf070a25dc43388c50456035ca6f49598036005c00c895f1b1641d222dc013148a26241fb8c0488b3006c00b801912be40d44b38013148a1e540119663008e255c4998037223e0f141288c6508b611644ac9365184a2f9c8f689891dce591c3718c05084247d24acc3c504a2319422c845b06d22facb0289588aaf09441e287c50f42218c1ce839903821ddc3d290d11b3e03d407d8d9b114a440483b414d876a0f1461389dc804725b42ab814d26f6004c522802318b240d400d8019002e3ef483a8957126600dc1e680251c4a336c2148ba12c821b141c19107118a228e1178fb710cd155e81a8fbd029a4dec45193650026008c62c80190036005c023911f184a307c4c48ee70aae25dc3718d6091473ef40a6937b0026291431284450046316413f90350036006400b8037223e293467d895f290e106494a83b120ea0ed41f194c9004a25dc1778867203e29644518cae99f7008c62c814d26f6376c22784510046316481a814d26f6376c1e189670026291400c801b002e011c4ab8037149a1ecc6578beb119a33ea68bc6a90b5621b267dc0170032006c0118c59029a4dec0098a4520ea26c64ab893319b600942148ba10d8e1b141c182ef19e105360118c590036006400b911f149a05344d84c298c4a1be47aa8d970ca126c600d8019002e00dc4998957206a008c62c8fbd20ea1ebe1e690a08cbb008c68b8c590036006400b911f149a31bc43f8bff13b9053622284532ba9008e81a801b0032005c83a8023077a30a44ee4023a0ea008c9bd801b0032005c0a6895b1852471c32e8cfb12be1ebc21b9337082a3ef443787f929064c642ca95aa8f5f41d432e89b100464dec43d802326f61ebc4c48d178dc61bbc2ab93649363520c3d7898900464dec61491c706c23a8400d80170032053467d895f12b647840238957008224cc01b8a4d1a2e11144d8863106ae376465780a51f7a208c1588ea5119a08a41c1842f216a33c24d8c02326f6006400d80171361345e5e1936510fe1b8c2ab4cfb86c2478400d8019002e255c01b8ba51f12117467e8c651d42316c5ca8a5911d62434657906704aa0b8e2008e1d05c60af232ed0751852471c1b080170032006c020911f149a25dc32e83e5082a0e0c1c2822901aa0ab425d815098531ebc4c4802326f6006c00c80171852556a32ec0190036005c4ed87af1312008c9bd865d1853111468b465d80464dec3d7898920ea006c00c801712ae00dcaad91c706c2474432e895f07ee30a45d2845d19460e1405d921e8cbb25dc1f2801b0032005c0208a4d0816197416b835105ea0ab232ec40b20ea006400d80170f5e05344ad82cb0cba5782614c01b0032005c4af83f71c3919764bb80190036005c023911f183e1ca20a6c7af1312008c9bd8967092e006c00c8017006e1a643748c2f0e5a21ec222831d2ab6471c1b091d1029a276c37486c11d4a13167f68d850e89053681a80190036005c32e8cfa8047293400c801b002e011c6e7814d0046591c88f8a4d1852471c0098a450f5e262481a80190036005c0238dfd223e1a4c644414d8046591c88f8a4d1852471c3d790350036006400b80411bde25dc1f29075004a0ef46ac80d5029a0e1c73c82290e520ab425884c5111535660118d592c8d37be8e38013148a262481a80190036005c023911f1bdd37f64bb8def8cba2f9c9b24d59a23e1ebc0ff95208047004c52287af1312006400d8017008e447c97593651b2a004c52287af13124bac9b2801b0032005c2ab86e31ab2008c7e38de39dce276a6acc013148a1ebc4c492eb26ca155c37183571126004c522898912ce3ef43608e330e861fe47d247af8f5e4d9434187af1ab24d92677c6190fc615f23d7ca59195e1ebc9bd801b0032005c83a80250026291431288670ee225aa66acbeb0f7e1894670850f1b321bec66a47afa06a259c00d8019002e01045268dfd2c8e1ebc6578def0f86143c1ab8cef056a0f7c1f29075238e25dc07a8dd51c5621e432b4cef9bfa591c3d78caf12ce1f2c8518a448f5f37f4b2387330032006c00b8047223e29343d793810fbe471c01191a313b633bc7088de29bfb006400d8017008e01045268dfd13da37ba6fec6190fc61a3c2be4def995e006c00c80170046520c40c801b0032005c64e887d0dc61be4222895b2ab6471c5d28dee9bf30d5c8e54defa34a257a6f1c49704fe006c00c80171cd221bc6f189dd005e0fda6f1d0351cd221bc00d8019002e25ac0118d6f03321f3c4ab80371d7e2e54466894912261b3403385fd206537663ef87ac99df1be431289670032006c00b8957126600dc627923b10f6492c22281c1063a556c5ca91c719de25aa6e7c7b3195d36de1ce839f06da0dacb454d758df232726acc01928a13556073820102a527263098f0692cf006400b801b0cda39e481a89670032005c00d866d0082447c9b295d91dd219e44bb90751aaa35d4102966302b227241f080d5238e) (q (ReplayFast.packedGroup 6 0x4bc1348bb9157e0b0c20a83611c8d1d565ba8b4b1c662cf40ba8755160d1d660828e3b16ea1fe40228b4b130e2b645b98b07078638cc59e81750fbe0d3409787558eaa281443a412f96ea38ec40687f90fda044c2cd859d02ea005c55f8429131e128435e84450d6e3c3c097871d1db5044e97687a8820b0b544c38ad90fbe2dcc931885510ae2c1c19683c316ea1d6408981048eb32c1c56c8f4115e104163ef82d510ae0d4c03e8b75130e2b645b99263160e0f0c1a6832d10aa01145a587f10fde179495e801702da1d642068415035206b425381eb150a1a4c08286432ce213aa3acc44509421d562148abe8a6b091c6ec42d596ea011444e8755101e38ec3fc87df06ae07dc5a5898723fe1eac3d4826505aa38cc59e875913123b0429a4759969638cc59e80170eb21c7442347598a6213b498c816e85ab1f7c3d485050f56091c022898715b22dcc5e882d48eab1f7c1ab81f7008a261c56c8b7310b2488412387a90a0a179c30d82d5852a3f3c5428edd165a0f1c07a8e6c83ef203442c81138b721fba022c7df16e60b540228113101a185c42c411396e60b5444b8b070fbe01148ff81f70ff2044a0b7c16f0d7107de42c875d0eaa184400b8a0117a5044e67d8b74808b261c56c87df10a6212c1a9834d008a1d643b1811300fa07dc1008017150a332c7628b2d167a189433c80f51459044e1a687df0f561ea414d87ef0b76164cb6f857f002e14c40e48664808b0d341a9884d00fa01147578016808b1f7c3d5809f06a621349ed8b3d00fa0d344c38ad90fbe099414d87ef0b7a16ec2c987a9008a19b43b3857f1af614c2022c045013e28746bd8113183528762828b2d0a6218942bf869522921952426c3530fbe01e44268c590fdd21361a680171d8a01e43ef8bd285ab261c56c87df16e60b54196835706a60d3458383c3135201f442680170926184442a87f916ea3d045788a1d1a765bfc3b54d3b84024d9cb15840c943b47c45ba484d8fbe21343d549a9901a2872426c98705aa0d5c1a683530fbe099414c829b16e62b6458383c3048e2dd469d87f91c7621340fb8abf1352263c59686bd1af61daa4d4cad9157e26a468880d501d603d40a88a849a771fbc42a85b918b10b563ef88571d1e217430891ff002e0b5440787f718b331643d442d58fbe217430888570ff238ec8ff8017101e0b543d581f716ea0994693804502da4be40728e39035d0b563ef88571c76217430887f916ea47fc00b81f7101e3a3c01082d5160e33ee5d08abe99df088c15842d5813a0b54657d33708e6133262cd2e725d9312e10286951911309e293950f27752ffe5528a8704a2380a5f3c893110a27642f6959b26921fda5e8c5251e5529663e88b95116a2ed44bd8805232220a443689dd8b5e37124edd421288526c60098b1c93130284acd96ff12ef1f7c13a496d912a47a2161c27905850d6e179835a92d719e46c0495f95be0da4563495b985a3e224acc69500a633ba4abc22f001200541c181951ee524ce583801315ed0a9e245848d054e005a33ec0531f5e043c6a681cd210d19a601d803d1a2227aa327c87b063a21fa318c3e51895116e3388744808f005c38a8884806f34ec5904025a7e6221a011c1eb0cfa1d2a00dc6e91f0100661c38383032a0bc48e940178032006c00b80232dc232ba011c01b0032005c88f8a4d008e27745ff802526f640d40119663008231641eb801b0032005c01b89571266599483a43f7809657fa023d0350046598c0208c5907ae1f14012937b0032006c00b804712ae24cc01b911f04a2114c997839f230e218c1b68c6f0e5e21f43d186e30c9e070c4129365172a19a445385090d0a591a020c017003600644ed83f700820d8483a4041a06a008cb3187c5004a4dec1fb82510e5e0f14020801b0032005c4ab8933006e219ca4891d10ef21ddc231845b11a218c4455472f992a208c2ee87a48c634d940119663206a006c00b801904a20f141ce8047223e03b46ca445ba3a2456480888d088b3218c1b283671156361c46888250f410fde00d80170032277402090350046598c012937b12ae24cc88f8a4d20ea0f4422c8863029a257c1fb962500b24374a0d8f971b16466c1c28189239111667b3895f029b11bc1d940a590ca21843e28bd110f25242020c861206a008cb3187c5004a4dec00d8019002e255c499814d26ca4044314862700821c0c324956480831e5401280170032006c0a693650c4a256c05286270c5240d49bd80232cc64044a418861008e255c0208933193a21fc31884592c8e516c22d89890e5e3a7474f895f2cee2772397c01b0032005c02080470f2a00940a693650c4a256c052903526f63274318893312ae008cb3187c510c24044314862710fe1164b23845b10f6209424b8037011e23446c3893111561cbc349897707b653ac11e84668e5f011c020857b09e225ac116905e88b71a3c8a744598f8a143c70b87a30382361a0a6d035004a4dec4b380232cc6125c00c801b002e011c4ab8933006e447c73c8be7183e5adc341964712ee1b8c4c4804b07b621ec43f882520c633b46a7896c804b447c00d8019002e004c52280250c4a4d9461284591f7a1cbc4ec814c88b3447c0098a45206a006c00c8017004a18949b28c251312011c5f3879523da1b8c60f897718b2378c6b040258036) (ReplayFast.packedGroup 6 0x22a20b5c04302d6034a71ac61d0bce38d27e1cb490c022db2622c3bd1889335633a8cd481a3189c0684133802604ca7dec86322b1174e3b885d29f5b074c9f04f45871a3d12636c67b18d91ede0bb970683031edcb13417183ae5b6a04bc171012d05ae0b5809682ef05dc04b4115822a025a070c0e1012d038e071809682fb05f404b40b7816e025a00fc01f0301047600f811c803b00740c0411b803a046a090c01d02413e965508dab16310f565b68aa1160a0f5458c4f97aa9a223c443871111413e56050809d0e52534a7c6c8950be12e360298b8c9eef2cec5a486e5165539be59b8b3d166639bc58e41a5834a066c62c4f73ae022dd27b8cee715493d6e01085389e932d2458281eb15053cf60b6958e808f407424680469e732dd4aa6887c9e6b33245324f33993a1bcc88584fa9de33bc446180969e1b03ac644417382e6025a5e6c2050d2a1d9a5c7c6450e661b9478693f881fb0f142ab930925de03f4430886322b2404c75088d08e3f2c545b587330c8a048c52b8a13138e1c7c5ad93ef17991c7e56983e116d619c43998645171e2dbc009847b1eee1c7a5c7c6ef07c22dac3388f3301d62e3c32b4f33990a5582796c1910332116a792c64f0ce240f47928197031e116a792c0db11b2237446688f503da31c278ec6c10dca18943388e1310e209ec7d1845b08423d826f0cb1527de2dac5ad87330c8a048c52b8a13138e2f369758b3700262dbc9fc87c30ce21ccc3228ce1217e195c4308629192a1e8ca12864f179a07046f048d7821e235a78dc0eb1a213c360098b369e17433c7728de70fdd3c16312956c877f0efc8504f038112022c4144eff875a05640ab938d01ce082a77ac1d92dd53bce8368b5a9ddb07a43a44ee9a19e34242f280532b653b9e5548453157d2ff65658bfd158d3b7e0858c369db72e8457f4ed1aa0e2c12760d6d715092fc61328bf09d730c9c7b685610fed0096443888503b21ca40128f2d0bde34c2740cac70c4a2b2273cd23b1559034e06980969cdb11fc266411195e20d8c55f40438222010a190c32110ad396e51989ef011d2e6e102889709a117c680e87148b9711f426741078be23d447a781070b962a2c8fd823c8b9717c454a8f4f1ea211bc1da8a8707a6299c7cc8a910ce2172c549934d01d649122e5c5f1150e0f4c5338f511e9e0ed4009823d151611bc73685f100263d3c7a88a87047a2a2c23781070b964dfc0ba8e5b17362a6a72dce3b1535172e2e585f100263d4411e8a8b082a4cdc5508e5b10dd398e42c84bd10a9396e72d85951535396e3fc86b9080e1fcc54d45cb8db23d447a785f1002608f4545846f2cc22a6a0d0c5cb24920682083c10715412e6e725936d25c5041e2f88a95076a3d3c7a88a8707a6299c72d80131546398c11e8a8b1f322a443778a9d193a2a64abc8e01269a0eac00b810704e24b8c5cd8e790d7a5b946ff96fe9cf335bc54b4e5b950e398c7cc8a9515262a443728671150e398c72d8aa09cdb041c1d64e5b8d821d144388d8b03ba10547348a8a8be32a1c7a883b51e9e0f4c72d8897112a2a8c2708a8b1cc6299c1028e69086e4cdc21c8e01269a0eac08385f103022a6ca47954f0ebb417400b45f18826089419282772d1e4b8c00b852b0b1e182c3ae85f10b923ca2734c4c72b4239969a783aa9cb7299c1028a871cb6398c26784cb05fa4d3c1d58e6388f611bc55184e11515396e53382051872396c34892f906aa1344267924908f2005c30895a50ed9396e1028c391cb6005c23c810b0996133c17e8e630d2a3c040a881a9269a1102731c20523024d5a72dc2050c221a443b74c39869e4f2238acc39183a1c52727c77910ce086c3d14e4782be0fea38ac715002d37ce63e901d1be6005a715caad1eb61bbc705c013157d381e1ac88589c0b1c5438b80169bfb17bc0eb80169bdf0f8c9c74ded922633aa06ec139027602e406e4de3839607241d945d38f6e206c2e9883a9bb71dc43ba825a89eb229c27a8bb49bb31fc43fb85bf0b3d373e44288871bee076400b4d9f8ca219543728eee9b2f0f7c6424d958902486a3e6c33b0f9a0a326c0c09f01421242249cb1516322c3c8958b108823111470f41d18822102c0e8849292975c3c93745d1abbe1d0c0b285d1129535662448487002d34ee392801683431034af981a100f90396072809689f71bd427d4bc7a51a2f1c04b4cb3a32221bc438961d100e4cea62cc2d308212f4e44b8f48945b1ddc7d6404188fe11f402045758a4213f42ba4a1d94fe19e45934a05802e09bc167832a931f1c4c8cc49898a5a22a63338c630cc5214e87f8b29150219dc58b484d83921d9a3b1c01704ea566a3aec7ef2312163c00b4105820a2cc2089c5bf02251d668b089ba8eab075c72c42d588e6005a097c6f9165504163e48b36813707646f640998fbe0d5c1574097812e026c04c8016808b04143fc8b75008a2bc48cd8abe808b041416a8045025e1f7c1ab885d101a4cdc5ba880f1c761fe45a589871c662cf40ba875519661fb495e8295081e3f3c22295828eab2dd47198b3d26321ae2097c105008a261c56c827f160e04bc5ba87f916962d5c5b983c31c7606144178a6313a62afc1b0898f226239d436488a8825f041471d8b750ff201145a5898715b22dcc58383c31c662cf40ba82d50fbe1d6442e8755257a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x45c08a92f304da3f1c3dc8ae49f8f2ba4aae822929f21fe45ec8ae49be337c4388888511222bac57788951fea2b6a6f8c685201e004c5708ae315de1b045728d6f10e22baca9d8893008237c4b2a48cb9856232a792c5271f8d250657683bd154d232e8248941203a125c56f853b11962bc47088aef12162bc48aa886f03322bb45758ebf15ca1f244d18a3313de2a9c8988ce304fe39742d78bf7176d397641d8843103e0cf472d891899c72b94553913115da2bac3e48a8b28b2473c83f48cb9196250480e889721aa18640fe8aef0d1e46043b686bd25f20764438835519c5232e4a0901d15c62b7c576904915e2125c7eb8aeb1d3e1bbc1c68a3313de2a9c6fa87ab17a20ef41238e5d11963c9414a9459070d3f5e5788adf15c61bbc5768e9f1fad41264a0901d15be42748248ae2a13b22544b6c96d12cd279644989e526962992824caed00262b843d485052785407656d838d15de2a9c5d08ae90ff21eac3d487ef0fe2091c693909d00f6004c976494195be2b0432f90cb15de2a9c57290ff15b640744a08aa715da2b6c1e6889120922bc287fcaef15ca2a9c29d8aed19062a2ca2c87d1239e44c4574907f112e435431a92f9262941fe57289a314664554485886f1c46066483f50ef838221fa86ac619112e27d453250cb8d1e197a860c45103be129285ec7d91b8942ee101913ea15303ac32c509d95822b6c52a9058a12735f43778fcb1c1e2332843cac111ae197a3cdc8630f360e7283dc20507c2133a83bc7e3198915ce80985729faf2bc43268ae50f9219c441789a3146627bc577907722aa384c64f886f235231b46928fd71b0941de5728671105e268c51989ef15de45546b78e1310de1b248d488cd126a33c41768e22a0af178482b506d8c02340c421929120af0c44466503988f60f7c2645033a4fa21ba41fc83d107e1f54301501da0722b9c5608aed15b6375c578901d206641264c38aa715ca2b6c5459459209254ec57750499c1e1f444d18a3313de0e0c1c5913b10ca03548bf878f09e216d457787af19b644c422a86bd032e33c432188cd0cda313a81ccaed15b6375c57890330cbe1ccc81c87c515ca1dc48178e0f208f1f1413f8aa7146627bc57294590ee2583c6af878f119a16d44ae89a3146627bc577842919b632cc1c581970d9940e65768adb1bae2bc480e9033154e20bc4d18a3313de2bbc57284290ee21ee443891312c3a40bc7079035a74640a26f6c1931bd93fe64128ff8a0670f345535029a32258745db501daa6e2b6a7fec7ff084a08dc89d8bac9c1f115c7074ffb90423fe622a887c9feb2a9c5d18ae49baf197c0238ac092cf3814442494197462baa485d15510d91ace71f8aea8cbf2bb45778ae31582268c51989ef154e2b9435986bd0d821b243658ae100262bc4485867f07a644c45da8cf1118a22e44a0893912ce197c56f86ef18aa193c6eb808b03c203cc831929b0e92195c3138d190a864bd4117805120be14626ebc92b0cfe2e5423389db83d631c24b3c01315e2268c51989ef088a428443f8adb0dc611dc23c86b51bae4bca32fc12312ce276ca7082730cc2359435a86b7219e3d64321865f0f65198633087b293b7276c38c871d25e5276e35a86b713b6571c979852f2dda045433549db822e19ac70c852d2a29259e51989a315ca2a9c0098ae30cfe44c45da891507a62bc44f78ae7225658744b386b513b6375c97981b1012a2e526ebc59b15d1276e5728aa700262b8c89880a1013a375c1d583b313b609fc1ef93a115b5276e35b913f00ee004c4ed8245251a557408a4dd795ca2b9c3b88aa704da099c54589db22fe1fe48b849679466268c5da801315e227bc37187190e3a21fc64a8d33002e2e5422b906315b6012c94e8a8a92172bbc57186b30d822b840098ae5154e2b04536890b0cda19c4a6c8adf021e32447d88d6315ce1f2ca2985050ee2544c2c88a8b13b645fc70187f9048e508c1d9490b95822b8c57786b30d822b840098af114da3fe436586c915ca2a9c4d18a3313de242c214886f100e1ebc5da864f10f6111422b88e3172a32542ef8ae7208e2b7c0878fb10d0e5384a29490b95822b8c57786b30d822b840098af114da3fe436586c915ca2a9c4d18a3313de2b6c1f0913110fe193c678844520620eac0e0824712163e6456f490b9216193c898865310c2219468c822f24e11ace5728aa715de2b8c56089a3146627bc3598a6d1bae2bc44b38cdb1ade2bac7fa8ae7130e2a2c3e88871085e10c48e78bb511e63fdc3a28ff98dc61bbc7d88ade9fef48dc0f64ff599b6464475291312c3a40c465fc6f5246e1d124b3cdd715c619c456f8fb11ac614144b38e012add259ea6c8ae30ce22b7c6488ae72a262b943b88cbf154e1cb44b381470b222a2c4ed917f1c0621c43fc82472a76508c9d44dd795ca2a9c66d8d6f15b647ec57546b395ca2a9c5778ae31582268c519886d0d6645544028adb10e2375c7fa91fb15e13fd633f8c2f0dd23fa43278dbc9baf2bbc5718aa70cfe21b457287fb0d6628cc898880513463a945da91550ff22ba456089ef15c230ec7628af11fda3fa45ca83090c9e4bcc37186ef15be280408b8dd69fd31bd493f467d87c61a3433e4047808e4074444ce0511113f96802878d0f1608bc27a4fd5959a1f245694fd1837e0714a314fc78d12) (ReplayFast.packedGroup 6 0x197c81487151582544c167873315d24644895806912a647744648919118a241446e961d128202fc06d86810a96154c279804b11560cfc8bc8c232a761fe448582230fe125061c38015046a0962485cadd15da0e0405f80db0246354402b8a8b06ae347a38ac3bd06c2474232fc823180517de16782c915ce2b945538aef0bee2b046eb8aeb1746315c56d871528b117de0098ae1059e2b941648ae70ee22bb4553836110ce189456f8c250e2203ac6ef8dd4859f2b941648ae70ee22bb41368add0f9e2a9c57789a3146627bc571865f077a0d848fc93251d4a33c42fb8af100262b843608e3f1c6655bc5748aeb0ff20b3a2fbd61d23a2025446642cf9126221c44287ef0bda0102164cae515de17dc1648af12ade35bc575889326962ba45f39654859317dc577826d15ba21b4438890b2ade1fe420a8ae90fe21fbc3f38a8b28b20b24560865f19c61ecc2f584ed128214c41d99385059e0452671caed048e349c6d5835514da0f845cd47e78fbe0d5c9318859112e4af2164caed15de2a9c1b083bd23a228cc5729131134617dc436880510e210c467889ef231a23345fb85cf1192246466d87fb068223a446288dd15d21fe43f785810fe209b456e87cf151651646a88387051a036c12380bf0f66219c888850509da1e0457080b70a96165416782c929b21c3442345f795da09b456e8ae5154e2bbc4d18a3313de1af42fb8ae100262bc489887e70e6619ec75286c90cbe33c41de836123a2232c8c688cd19c61bcc5458ced10f5338e4f78a3313462bb45778aa700262bc4399865f11960d841de91d115ca44c47528cf104da2b7433d88cd2062173c37991a910f62bac2ef91ff1c2a2ba49798adf0e3a2802465c4530f5d1f9e5768aef0bee2b840098af115ca2a9c4d18a3313de2b8c4658497079a2e8c3d787e715d6261c52a48cb8d7a17dc5708ae315de2b945768aa704da2b743e78a3313462ba4aa7913115b6232c3f38ce3158237d46f882291cb641542188e949cb72bb4577801315e21af4aa78adb11961f9c6718df5158247445728aa7226209b456e87cf0b4a16dc2d78e5b25e61cd438688470b3a1adca8a82652a35396e13f830923fe39745754df1937a066443590550b661e4a671c94119cd1f9e5778ae5154e44c4576826d15ba1f3c4d18a33151651643f391cf19e210c4a54494188ee11e497948cb954e2bb41da83d122a20ef45458ac11c3e380423b92f28bef17dc5768aa711960f441de8a8b130e2b02465c5f714662bbc36389a30d8a2b94553913119e223143608ae315da09b456e87cf13de1f9c3ef89870f562b046fa824704ca0e74465822f1f6e219c8b980b701f6330c56f48cb937a0e1c43580b922e61e323f3c6bd15da09b456e8ae50f9e2a9c57789a313de2a2ca2c92590fce21ac1c58383017a49523f3caed134627bc8bf8fd910c645cc27883870e160354a468a6c8bef2bbc3608ae30d8e1b1435e8aed04da2b7457287cf154e268c51989ef15d645543f38a8b119647945d1886f045e0df41bc8381118a33c456d8fb710ce45cc84e8af10bee2b049c08ce701d6111443f869d019517de5538ae515de2e8c8f28aed04da2b743e789a3146627bc8e88ebf1cba17dc95148cb95de2a9c5728aed04da2b743e78aeb22aa1f9c54589a3146627bc92c87930f1a47945d184f110c61dd44628adb115642743858af114da0f94348864301aa0e1c1de8ac1210e339c56f844524751f9e57689a3146627bc1e8823522fe218c3ba87731fb247941c384f1118a035445586430e161a44536426d8a7609b43f38ae70fc21f746718aee8fcf2a9c13687e715161f8c5758ae50f2a1f2c57088cb15e237c456f8aef0c4a403a465c26d0fc6540457747e784da1e543e58ae115da0f44465838d0cbe1ccc3f38dd715e2426c4a0904717831bfc8c2494195b62bbc576826d0f6a0f443f38ae50ee209fca2c878f09e2357c3fc87950f962b84465838d0cbe375c578909b006a18644d18a3313de353c574868f12822b7c7e38a6d00aa204c6d290290a4606c4a7192f29283189437c923b10ce0d9c3f785811ea91f9e136827f0f2a1f9a465c26d04fe1e543f38aed07a21ed45608df51782094468881c104fe27bc4178ae528b21dc499293d11c060e0c01a828d0bbe1264ae6426d954e2bbc4658ae715da2b9413689410e664074a89882f15e22b7c4d18a3313de4044b0e8f7b15b654ec1e68e0f10e232cc72d88b5208e24644b291910d9a44c43b04f7b9282232c5738ae51ef64076572826d15be004c57086251282232c5738771154e57045778dd715d6403e8aa8ffe8e2b22549d287149fff1dc44338c571faf0de44374dd79122375a4a0c26d15be232c573865f071a2504578801315c2189457287711bea219a136c8cb15ce37c4578826d12832b945768ae30cbe268c51989ef15de4644b0e8e9f012a2e544a08bb51d4a2a9a4a0caef22622a9a136c8cb15ce37c4578868904da0e344a08fd71c361b8c33280eb1bea52527fac205112e18c27ebcaef11962b9c6f88aa715ca3dee7bd951284db2bbc4658ae715822b941368df12a262a9c7bdc619112e37e47bd88549f8f0f8446b426d91962b9c6f88af115b62bb44d18a3313de09b43718707192a21fc570845715ca2bbca9d8cb284db1a244658ae715da3ffc33186650a3e)) (q (ReplayFast.packedGroup 6 0x1d3c222847b091a122c24280170b9e2d942558b890a0a17bc442889127862d0a255caff0cea189454d8f7b09561bec329946f036a21ac251474f80262cd477e91fb110e2bfc4488739968619ce3608cdb156d026e339809b16d2223c1c693b11cc1026e04d852d0ce61d3c08b83b304d62a6c70c8739156e01643db8ae88e9f1ce4339809b0a5e14140e48efd1e7e005c1d983ab061203ac824810f076a1ed43ef8a7d16ca2a6c340804b26be154c09c90630b622fdc3a747398ce6026c297850503923bf439c8f3f002e0ecc1d5830901d6412408783b50f6a1f7c53e8b6515361a04025935f0aa6316c43f81390b6258043a7c18f17a51ce604d852d0a5e21fc37187392de62cd43748d5b16851ce65b28673022e0ecc1358a9b03920eb41da8c5b048e06c42558e0114fa1d3c55b44ab95fe51bcb20886b0b6e12aa339c09b0a5e3bf4222937515fe1ce400b848d09062da45f687df15363dec339832f28de21ac2504bed81364dd42978739002e12340ec81c90a763bf43d5826b1ab622745f64d5b822e306a39cc09b26ea11141848273091612045b487ab0ce73bf43ef8f7b15fe5904a378c5b10d616dcb628bd281371fe477e8673275e1ce45a1866b013611143d98f6d1e5e4ee46ad4739813619ac333870f288e0c8c00b46738ce62d0c39c866b1eda35ee3878713002d1ce63398b431a62045c3d98f6d1af65172339cb650ce62bfc77e8b891ef62a6c0e4838d0cf63bd45b487390cd63db47304b898fbe2e2277ac1c90cf619cc57f8a9b1ef61ce43358f6d0dc64404709864f1f4221fc59a84570d823fb45e9473981d6043c7da8a7c8ce734c40e48efd0ce603ac08b810f022a29f466189870f663db43da8a9b1ef6091c1d383a9002e2d9402585cf0d020a4409b8139065a07740c784cf098e225c449841516862da443881e10b6e1ce44b4c64f17a519ce77e87f90cd6199c3398b4312d2111474a847b0e32356e5b48c2f166925a655b81c927020eb41d98a9b07c2091c5b28a7d0e9f18ec6d546738e261c3c3a794e3002d072677e8b1317a22c4c0e48efd0a423caa0e4cb130392451a255c4a1065e2f4a0e4cb130392449c54d8efd0fba1fe428284ab0ce618645b2896907c22adc6ad8e19076609cc00b885906b20bcc17e8ef502ee103a77acaff08522d3c7ed8ae89ab73bf434a86190fba1fe46ad92d5002d356e57f8ab7085207ec0ec91e70ecd25a677e85050ce61a5430c81c90fba0eb41d78e9514a23bd40fd848328221d9a339d087164a449c54d8b4302460e345b2867127862cd40098b69294a315470986570ca200ec0628969038203fc31388e311b6229c55b80db134112ae2828b13210e2c948938f7b153629f42558b430ce62d949e19003166a004c5b494a51c26195c3288b4f2a1200ec06288610c4e201c40287d1006601a48af878e895729f42558b650dc63bf430c85050392421c59287dd0ff219e442a889116d221fc32884450c4a0ecc59a82730e1a005a255cefd0c32449c0e49087164a3dec3ee87f910aa216444b8891065a2bfc5b4868f1ab611142554d5ba476129459a81dd1ab507268438b251dfa1f748a385050a4a14848a48a7d16ca03ac33c86550c4a2cd432b80130dc62da40e494a4a293042cb82961683933bf430c87dd0c4a2cd434786d30ece0724b82955f1829451e7958efca10f3bf43ee85271a5e421c5fa513789662162893c9871df944964028a0f14a6270c63f8ae8a237283c5298b5915d24b0c3824127a7ea049a88cc89310b5440638e8719002d43fe1aa92f8a1ab225c923907ea19711fc9b750879986045283fc017069e215a824c52d0a5e045cb828114a08f0f8c03641098a5a14bc08445d98cea52945a195091c263e842ec8fed208d1766a5286750b6e5424365904701162fdc6278c710a16270c5a786290cae201c3e788c5116617642a588e511ee04a43c48ff701fe290455b50478cea21ec327887f1dfa20bc5e981c11c2e2d3c40389c322dd2f4e5a788072d75163644b8611296e1c241f9858d00fa523c5e95035a01e2d3a80ec6952301403e4038a5320522d627e3c703254d3dee54d8ab707a22d9274ac47708f2005a736c89310aa17a408f4e5d8fba183c42a4e5b9cb6073c00e4e5baabe073c00f4cdd912a33726f8c6831baf14bc3314d1f83fa39b2671c35310bd280611b879292833254411921491af587481a45f7a13632ca167c7e10f950b2691b81f0858b2a9c5768ac11bea54a2136caef154e0b2457382cf0bee544c574826d030a10c471d88710d7a1b1c5708ec50fe24f6c16292f30e1a2802136caed04da2b7457287cf05922b9c3b885f715e22bbc32f8aa72262464416789a3146627bc4629029246e1c5456088d70a0a14242878adf0d06358c3338a6d22a203ac34081350272035c2a088ab121708bc3c748d795da2a9c2fb8af115de27bc51989a305922b9c572913104da2b743e787710cbe40a438a9191118a2414b0e8c8711ae242c1b2836704b222ac11a84f320bd235e5768aa70bee2bc457789ef1466268c1648ae715ca44c41368add0f9e1dc432f90290e2a2b048c8912b059e1ccc034895323ba231445d83b507a20f4c8a8804d0d22235c2a9867515bd242e57282c915ce1dc45768aef0bee2bc4433826d15ba1f3c6438247154e27bc51989a32262) (ReplayFast.packedGroup 6 0x21f41888bd282c32bfc64f8b6900262cd436086e50c4a51bc43886a5091210548ea409b82c206c404d806115a21e5477e882f0ff207245a1889724c6215442b8f7b0c2e0d5403e8a0f14a6122c5b482192662111422e8ae9266e2f2a245c717219507260b0809b1dfa1fe431d81c916d2004c44990cb166a215437186c11f4d0726399816100c23bf43fc88770eb62cd449686bd09162ba40e48b250e3a359427187e70e69122e04e849702f61adc55b910109162c92496c75b166a1ccc0b0892d10e2125420a84731d7524b60b0809f013601845688efd0ff23dec1e3835714fa216414a92bd0c36170c39a475b8c76018456885d98dd21b047098fed0b19058604d849700c23bf43fc90d50bb20584592848b156d05860b080170136332a0b0cefd0ff2026c86a8b430c7617645b48161166a0d3c42c85f3145118ee77e86710cf62c947e78b128bb3224c736907e82c31fe477e809b21aa0184009816115d20724592801316d2138c77e85bd8f5214bc2d1d1ff002d12560308ad115d20da422e8b430f2a1252271c06115a22ba41b4845d16861e547bd8495a31a1d6a0e4cb691686328c568416180261fe477e809b21aa0584238801719962c940e48b130c1e44dc72e416180261fe477e809b21aa125c0308ab709162c940b0840d266e398c30a92bd0b861ae2245cad1077a2da45a1874f294a19c46948cc71d3e384c32786691ed22f4c2ef8b4f1c2a201c81841c98bb22da20b0ccc302fa332cb82409b80c22b443a78efd0fbe3dec0e4849500262da410c84e302c2005c2e7848b0135058652984e30dc601845688efd0fbe3dec24a801316d208640b08795105e06c431d845d2bba2ba2271c06115a212540098b691dfa1f7c7bd81c910fe119443d82190f2a20bc5078a5309c6005c2e78cd689c712540098b6900c22b4477e87df1e2a2ba40b0817b18ce567224ac1611dfa1f7458981c9092e01845688b35092a005c2de84e316d2224c9b789d911121c945748b43164a505c7b485a289c716f40e48495002e06c459a8efd0fbe2a6c7bd87dd1626018456887950e9e20bc327887b09c62f4c0418087215e270c5a78807118a2adcace836112ae21ac7db926689c7016c363887103161a9c35284e30bb6161c50790068b7b072424a801703622cd40b08efd0fbe3dec0308ad10e9e1b8c9b78b690dfa086404d4495966a058477e8495168616f437186e926de2da22dec49516863bf43ee8b130cf62cd436089f10b9e058424b806115a2384c2c68b6926de27643918ae9164a168e4b589c31e3916363a78e9f12d1125677e85cf166a05840e4806115a21d3c44b888916d21254327887f08ca2f4c363887103161a9c35285810c4a48f459244959dfa184404f8b3500c21b8c37c8b251b9648f42d185bd0d061d920b0cefd0fbe3dec0e4816113b22da42398017088a21fc245806115a21e544178a53043218ea245c06115a23bf43fc8e110dfe3a7c5928b35168614bc2c64219a31a0d8455b4161888a3bf43ef8a9b1ef607240308ad10f2a20bc5748369141e294c0b08c65049a08649988b6884332d3c40384450e9e004c23f8b35002e173cb5d84231c8d05865a7880713862ba42228ad10e9e06c424a8013166a0584045836907f61004632839b10d6108c10c80f703861a9c35284e313ad072677e87df1ef6018456887950e9e20bc18481c9088a11c423e8b6918b62ba41b491d109151d6e62d887f0e9e3bf441786f509172f4c02d863a83930c2477e87dd16261f7c54d87b5092e0184568874f0ff224b45b481c9164a2f843718bed166a1d6c5a186f50916026e04d8bd28eb7027405094e30c2e28946e592fd0b4219943ad86b497db2f844968b6906123bf43ef80610e9e1fe437e86e90dfe2f4c5a186c7144a21c4211826c97c33bf43ef87b5125a2da418487dd16262a6c24b806115a21d3c3fc887f1e2a11941368a25168619ec709848b17a528961a7889729c6185c4739337040a0fac8da492d9dfa0d3c3ee8b130fbe3dec03087f90026224c9b789d929722cd437185f3125a31a43ab8b25099a189420a8ab71bea219c8838b4e925b2d0c33d8a248c77283c998448b8cf6020c04386f317c221eca508cec83933bf43ef83090fba2c4c54d806115a21d3c3fc85d91c22538c30b809b17a61c0477e8897069e3c5443d90af14fa2ba410288e681373a6455b40619dfa1fe40e4809b164a122c5b4806116ca19d42ec863b03621c0c43f8fc70382189432b8b350a0a1634a88463b8c763bf40e4809b00c2261c7bd8a9b092e2c942458b69071a1d3c33a87db0bb22adc0bc910f198224b45e9843117da21c437190a5125e21fa496c50b0e02316c878805908ce23944964cc18fb619d43a7804b19822f4c2858bf70aa5330621880d910e2064c660463b9dfa07244c38f7b1536122c5b4863b16c92fb677e8897086221c435e8193032e420c6608a7c8c771f6c55b863b1fe1018604d8b2509162da40e48aff224e2a6c7bd8b6500c22ada3a7c805169d018670785d90e661f6c33a8cdb221216dcadf84550e9e01849018be110ca36c46b38d6a80c3336c2db87db2212443c2148efd105e23345e98935129e0184758819323ba08d425382891d4d1d3e2db86250d8e313c5e9466f8bde17ac35a44ab8cde3a42245c09b164a072477e8013166a))) (q (q (ReplayFast.packedGroup 6 0x2d0c16b86e303ce004c4498b35111605840208c7d1649079e16b81e70bc218c404d8b430e9e13020f3c2d70dc6079c0308deb0c6217c49fa8b1319321e7c592850505ed13065b48b4f2c3a1bd45e98ea5156d0bde96f8a7c85af0bdc31885f127ea2c4c0308deb16d2197c31885f127ea026c5a18b130cf6384c5b48b4f00c237acb1f89c3201e079c53e86310be2026c5a18b1310fe3a7c22281c115a2385c1f08f991649079e0308deb0c6217c49fa809b16862c4c33d963f13863bf43fc8b4f12ce25a45b481e71c2621fc807858d088a449491b8fe915a21d2478b85f30f96398c42a885908160d541a784c114220b5a0f3c6310be24fd404d8b43162619ec5a7896916d2259c0308deb2c7e270c77e87f90dd21bd459a900f0f961b2c0f388710e9606542f9885906ae2a6c7bd8cba92d3026c2f88b130c624fd45a1867b169e259c403874f1dfa004c4498b3505ee1b8c37596bf15d24224b5d888b088a11ec56883c704ae319217bc09b1686004c2f88b130cf63c5c4388efd11261d0c2f982f72d7e57ea4b3cb430c6201846f5865f0a1a17d45b4879f0026178478b87428be318c418385f0925b038c0ab485f8a3e13f416c47578d1a014c2c88d5303f23ebc7a180168be318c40308deb2c7e2d3c04d8b430be22da431880950a76270c3a78efd105e201c529875710be48dc81486cb032221c23abc09b168617c45b48631012a1d5c5928061138619fc53e8ab71d4a403c74e8e9f15d248cc568485fac3a025442f86f520522334365894f2c9d217e709885e8eaf17c45b4853b01362d0c31880611bd6270c3a78efd105e19c4a5287571c2640bc3278f6917a62d3c91b880710bf43a43a44757860e18c22f8c09b168601846f589c30e9e004c59a85f1164a058637286c102c117c677e88930be231f477e889310be18c22f8c09b1686004c59a86c11dfa224c31886e305ee17cc2f480410be22c94127834f10e210547cf45f18dc619c43a142f78dc6026c5a18013166a1b0477e80611bd6270c3a787f92972093c592816190e20bc40b0424f8e4634ea0b0c6710c4a194c796845b13e2219c35281b5018633c41fa93aa81371fe477e8897049e18642fb816100aa026c6ae83f3069e4be4347876f262a080c00b807d0bde3c1a127c09b02c229f477e8b130d020724127835701361b8c589816114fa1a040e48b6910fe11141278efd112e1fe46ae8757099a133c55b83b507be0bdc56841c98dc618c40098711166a36a4592409b9dfa225c31887f9039217c404d885f8082222a2f8c63110be4fd40b08a7d16263bf40e48897065a0d5c54d8f7b00960a4412885f115a1217e0e48efd112e1fe430c885f06aa12b242fce3d112e026c00b81fd23d6347a2fbc89706ae17da0e4cefd112e1fe40e4824f162618641f98efd0392093c5898897095917660308deb0c6258fc4e19034895b4be4908424f80c24cac7bd8deb16d218c44a08a9b02c229f477e88970e9e1fe429d868100961fa4256832d06aa0d3c6a88291049e215417785f30c2e18447f0807d002e1e240c281b12d7112b677e88970ff2215a0e4cefd112e18c43fc8357039207f425685f727ea17622fbc61910bd17662228efd06ae2da444b863100c237ac4e187f92c7e21fc5a78a5324c635743e58611166a005c37f84712bf617da256c1c903fa3bf41ab8b6902c2225c31880611bd6270c2ec86190c222c4c02b8017156e049cb1f894114a62d3c25684150862132480783df0e2a2b42256c0611bd62da431889412c7e270c77e84ad0f962cd4659892d139912b61ab87f906420ac415a822907be12b2496cb690c62270c659846508c22b44574875b87be425231dc6c71d4518c60308b588bb33bf41ab8ea883933bf41ab8897039213342678415076a0f7c55b8ad105ee479c3b542f7882a0d845b4873313861d3c77e8617266e2ba422e90dd10e226f41c282ef032e0bda0e4c4451dfa0d5c5b4816114fa225c0308deb13861fe462d92631aba1f2c3088a5316b22cd474a8ad1188a2ada0b0cefd112e0724b1684e321060d5435e81611a8e597a0b0c0611dfa1fe40b041c9840a3bf444b80610ff21764702834f08fa18c40e445d98ff23bf40308897040a1a442ec863b0ede1c5e1f992f88c771a4444b86170c3218443f48f0110ae0d541a7807d002e075c6aa45d996d23bf444b82050dc6314431844e3a5f2420a245c62510cd0726a5c861902c31fa442b409b8c224462030cb6500c22b4477e809b15fe05845a181c916d212545748447013605840e48b6900c22b4477e8aff1686122c24a8ae90786270c3a7966d24fa2ed4479946f10d60a3c25180eb248603d46128b24892b22446fb896689170f0cb2041c981362bfc0308ad10786562cb20809b00c2562c57f8ad118de316c1e1874f03922f4c0e18d01156d072604d80612b1621f457f8ad10636416455b416181362bfc0308ad107861d3c0e4816109162da4ac58c9f1d3e31bcb20887d18b62c943718bd306120c6c00b92a10a5e374a245c013166a026c10cc67315fd07260308ad101362bfc39983c328de12543608bdc82c30184568809b0c76058459281c914fa043404f8aff17922da42ec8c6f166a1b8c610852d2de507260308ad1013618ec0b08b2503622bfc1e1874f20f207ac5748bc916d2562c6389641094a) (ReplayFast.packedGroup 6 0xe7c0788a59156509365548abb04a228ac4cd824d155a19e407a86250caa0c1c6db424d95522aec12686e30b1a31bc55f424d9576093407587c504a2160c1cc8863181a1e8a2c1c445111e3b9a126caa904a20e7c2228ee70b1a223a0a3cabb14d22a9455496a3150e28ac4cd89e7028e2af42c48aad0bb22afc7b8932f267a31bc6728bc118b6590494986e31562306c075839b073e21941b6824d118e2e544778bb5114e059436285830d5117665548a691576051c55e8aa52d461624556858d1cfe223a2c6c6e30e224d8c55845898cf203d4312865512d6492c28286e3157e377c07a8ca9073d051e5528aa92d462a1c5578589154a29a407a8abb0cf2004c55f855915523dc4515899b13ce3904997839f10c621941b682470636313c7088655172a233428288a70f5a135482887b51556051c55c8ab306761e2c8d689908b132aec5438aa515525a8c5578013157e3dc45348a2b13ce2ab473f85890bb22ac4900933f15723f3c2c68aaa8bb31c1c63580eb1a260e6c0088df48b1b012c0f590d7027204ec2519037065e03b40788195118e343a2c4ca8715762aa45578013157e39fc5568aa52d4615647b8879514d228ac4f3866d156e1624555804b0fb64de42c685d903d6435c09c9037065e03c466b45d9955a1a0c558458d95522abc0098abf1456266c4f3833b267e207c4108f9d235a430438288cd082a33c485a90e68b133f3c3448ab9267e2ac22acc8771ee221f2190c6c711890b5e38886632dba4c120f3c81d2ba5026e95f8ac480c32d94011c09b00c22da477e80230cfe19e45a18a0f1649008e04d82d700c22da40098b3500462c4c318874f1dfa0c845a1861911221a3c0f386bd0eca27847028b2506122fac5e983078c4a1bec07986528137008c5898a7d0d26026c57f83071ef601845b4802316263bf43fc8559168618644488ab70852336c35e876f03ba129c196885a8ab3026c57f806116d2004c3398b348983093c9d38559002d0c1e04d8aff00c22da40098b35060e1ce2190c06116d2004c59a86c101362bfc6b086eb00c22da40098b350d820b5c04d8aff0046270c3a78efd105e0f640f58d610dce2f4c040874b255243a2183cefd00462c4c3f1806116d21fe430c8891198a338c70284ac85af01845b48013166a026c7178afe80c3026c57f863100c237ac16b87b50f96250459a8bc11c5e176216bc02316263bf41838b430c32026c57f863100c237ac3fc82d71ef64cac19089410bb2115c91b925d09490c8616b8f7b00462c4c77e83071686186404d8aff0ff210b4438819324ba129a16bc4c105ad0c1e318809b15fe3fe43a78095231659245e942d78c620c1c13f8ab701362bfc0308deb0c622504b1f8ff913861d3c77e882f0852336caf187af08ae2f4c46680631bd90866b0b815683cb1c3c9d341c98e263a32011c1c916d214ec0308b65024e026c57f86311bd6270cb1f802300fe115c3d78ab6804718c404d8aff16ca07245b48ff90a7601840938deb0cbe58fc01186450e9e2f4c02d842d10e21b1c3658b3516861c1438386832b123ebc2c685f114f9008e0e48b69004614ec0308b65024e026c57f86311bd6270c3a78b250cea143c881886720225a0472782f7169e383c6cc8e93172a030c49488a70b1213cc27341c9804614ec0308b65024e026c57f86311bd61d3c77e8013166a08645a1889105ae2c9433a850f10ce5a045f982f71b3233840e491af01861bec4458bd30366111421681e507b2128a16bc21916861c446e88efc8433004c59a809b0431008e29d806116ca049c04d8aff0c6237ac3a788d7064219b416b8b6900262cd43418687168629f436080231ac21b9c1ec81eb10e21b8c375842d1b5e2f4c17bc7a306361e7a16bc0611bd618c45b2853b024e026c57f88d72c7e270c3a7865f12ce3fe417b887105e210b45e9807f08ae21fc16b86e32c9629f48798b4285ef235c1908969169e1b2c403868705ed25a65b286310a7601840938deb01362bfc46b865f12d22cd44358ff912ce58fc3228b43245e29f41ec85f12bc61c14508c4572d89235e29d806116ca049c04d8aff0c6237ac4e18efd105e2c9433a850f0c4a189c3148b3500265a04b1f8c990f462da418d8b4f0cbe383c40390931b0e40a446895ff085a22ec438804d07b2235a190cefd03ce0c844b38b6900262cd43608b43141f1c446e8496781362bfc5b2853b00c2049c56883c310ca18c46f5874f2b16197c8e8918d2c8249f4b5d432183ce21ac32288651dfa16341908ae912ce2da40098b350d821a7c5a189d787f61114634496795d2026c57f8b650a76018409395e31bd618c4b1f89c30cbe4cf4a6e844d23825b1488d43218a7601845b28127013616340f386bd0c6237ac77e87f912ce2da432f8969166a1f2cb4f86e30e0e514c2f8889d0642120453e810f076525a604d8aff0e9e1b1c34d864f10fe115c5e949678026583478b45f196ca1a0404d8aff10d614ec03081272bc637ac318963f13863bf4417865f169e21fc403845705ae235c0f28197197516365b284c181362bfc1e68ab685ef29f416bc6310a7601845b281271bd6026c57f83d90cbe58fc34089c30e9e3bf44178a53169e2ed4814961d122a115c0ef887f226a12920f3c87101362bfc2148ab681372d9431880611bd6270c3a78efd0136)) (q (ReplayFast.packedGroup 6 0x11240988f928bb3466c1e685d916013306649886699671e748cd8b6b19631fec5a949d78e22225465889d6983b427463349d7912a31f460e80168f3b32cc4eb8b6513ae1e748cd87f918ce22440238cc093af1e744eb841f10e2466c2db882f00460d8c1e6886717f242944b3910720751e7620f919b0ff2319c448836315fe1fc415c8cd30f3a0fe2669cc671122466c70288870ff2508c57f49d7883e21c4633801306c6334c57b86250d3e275c57a4cd398ce22447988c670e66004c669841f10e2466c2db802306c60f3467b8bf9214a0bbc82a88c50c4a27ec6544cd3967218945944ccf89924f4c0a54cc78ee22c82662c69114f1330656a84472d6532ce633896d912225b2654c69f1f6e084ca574c678026107c4388ef70026008c20f836318ce32a459c89b3165e26d4752919b10e244c42db8bb51192231448a891111ba32cc4498a0f079a0e149d0858c9967466c03087f9110e1114b594ca98026319c011841f06c6466c4389131180a16dc7a386c7140626dc46288a319522be2451c41f06c60f344518cf6995326dc50191fb15960ef44de88a3a20e228a633c41f23361fec6334c9fa262200c5a84c9385de4dc410b4a25944a219a633cb45180a2cda423d04d0112059a3e0c23b042e1fec50987c1164d008e0118a5a844f243c82d4023815602a420f8023146e0f34253402380be016c040808300ba01fcb5c836323361fec52b841f10e21af401187f9136a289c6338a470d82290c6038ec5044e1974a1187f105720c941fc8ccf08ba28ba113ca47015202b420f87350b2a211c51f86ef044d211e04e83ef2202211c35b807702ba44fc70e866f145d319e44b8083010201fc02f805b00ba498c3f883010fbe0ae45218d6d07fe1dc434f886698431f7c9314bf187a20ef41e98a27145e288c1ab847b20f5085e3c18216972f0f3c20f901f141a33f4503902694c3004c4ff44db89b2136a473c5b50b6621ca43ac6d3002604ca3a0c3e314c11cee47380168de3462400b4673a0d22a8a180c7df0f9504ee20e905a82672dbc6338b5716ea1fec5b987c9092e2d2c53189d3143e04cc58d8601172e2afc2d6813b279a45fc8fc867282771f243fd8d2506221dc46b791e50d9233c44598e7d12e645cc47b8235105a1c2c045929103da31b2099c53b16de319c5ab8b750ff62dcc3e48b4b14c6274c55f85ad026641bc649917b154504ce5ba8b6f0ff62afc2d6853b16e61f2453189d3060208d45518b69026604ec59645ad88621b2c43a413b93a6298c3e487fb0a760c0411b827f23362bc47198b3d092e287c3a0878b17e221d41c0837d027616b47ef8bc510861bc482b8311277d04ee114827f0a76125c53189d3143e231433988bb1272014427c8fbf0dc61bc439d95e10bf204ec1a88db9150a308478c4bf18d92231433989390e6e3eea3a0c22f046e1fec8cd8af114c6274c50f886110c61dc43b98d6f10de2d84364837d005e2b6413d807286031e343c9886d10de1dcc36586c9085e39da099cb7516de1fec55f919b15e238cc59e8b730f92324c1808a851d4a2da43a0879317b213c45b08bf102651d0613f8b75157e14ec24b8a6313a60f4c89887fb0f9235bc43786c90702231433988bb0e824a2a180cb7516de1fec55f919b15e238cc59e830116e5324e5ba87fb157e466c5788e33167a2dcc33f8a850603014c1f2923115b2513c1b08c9301d634441238b6906022d846b287e118c50c065b9879518ae1f2c1148eab0601324e3fd8abf0a76298c5fa8b6118ae06043b88e711b2131ae75b81da98d31cd439486b498cf2d5c5b78b75160e1fec67d4519a41a1462622c775245130863f08b6082df06b40d4816f0b3a034a5f6c10f076609cc5f68016983755e4ab483ac981b1b4c0bd961897db1a2c0e44be18322065409d417382e657ba337c3df1a920eb48808e950cde19aa5eec39f0fe12f4e0fe8cae9797102c2418481002d1cc6050809d0e612e5e5b78d03169503ce07980ef172d294e050809d0e52495a512c6251649077e22b81df19251f663ec833710063492507caf70d822c124f0d54d16bd270e073864292d30284130942a92cf10bc86c913a8e3f0f8438f8b271117358c7d885ef1d2a3e6238fc88b166e004c5b7871f12ce2d146f0826b25c2333a4b3c71f11162cdc0098b6f162a2dac33a8a5714260f84399869112ce03ac4c5804912d221ec327887f212211140e083b12bfe09ac9f7496996d64d1461b8b5a92cf2c545b586751c2e2d6ca4285050cad1c7e4458b3700262c545b5867507c20e3454e8f010e3e2d14102869102b2056cab38ab901d603542378e6907a2194c20a88650709222e58a8b6b0cea0f841c6862511163c0438f8b45040a1a4469c488b91162daa46bc6910e5e2c9a445cb150c4a43345ad826b19ce11b4222923b16dd1d3e74a80172242099c6c747398fc2334a397c10f03923ec46a4870f002d0bf623d83e1040a41ec26582fd1cc91c167ac89c08ce720ec42182e7062239f2318c6e50dde24ca2f8c013160d17663fd8afa8b1b036c00495c48b131f8464145838a1e19dc70a45598a1e2bca1cfd6fb25622162126c6c12ba103c60788abc828f22144438487049d03c65438abb028e2ad43e28aa504a229a455496a31456266c4f3824d155e004c55f8f710ab21cbc7fc96412526) (q (ReplayFast.packedGroup 6 0xd8c45988c911de244432e818704fe324c43380050642001c004821307f20ffc2308166800f0b948cd82ef083e21c42db80230056232448888b311de0d8c82d80c902ce02240de85d8800b00140428007140630142fd465d844e117a170c087062a284c6da832105c20c545a28a1307de1124ab3919b083e21c42db82e505de00ac011836320aa065c0c6952b295e235c1098b510b1b0bbc015878320b6219c48886290c4e22c2170c3151b6a284c1908b3707de1124ab3919b083e21c42db86bd05ca0bbc04381230056008c1b18ea5116623144648cf111be23f44888b51045e1f042c6952b021e19ba043c315083e021c5b58a1314fe36d4190865c810f107c04382e1030e09fc4238a67180a280c1904a67883e29d432ec3d3203e1972423c08723361a64170818704fe107c43885b705ca0bbc015802306c6211ca928385214a22cc4648c9311be2444433858d017e1972423c08723361fe420f88710d7a01849b682e1030e0c0434c83570b6e0b94177802b0452008c1b183df055e098c05b865d13be29dc53c8ea5045e1e0c46288ab10ce189c53981150cdd19768cd841f10e216dc17282ef00560c54011836307a63a6c45988c920aa40ec4778911045e416c74e816685c3021c8cd841f10e216dc17282ef0ff200ac114802306c63d1c5a38699183a3a944648911193e2a7c649835710ce0b8456a83df055e098c5a98b65045e4db482d80b70cb90b86172802b2336107c43885b705de008c45988ef07de387406481671fa23c52043c2e514ce327c5338a81010e30041f78a9f108e2b541dd82e0908f225c1ef8bf885c3299c540841f06c6407c74d8a17010e1ccc172802b00462b5470e845d2c0e084c1708cc110e6211c462905511fa22ac34f823b0ee6219a423c41f06c60b940438a6715023a6c80f8ad51c3a1174b03821305c23304439815d0d8a2ce460a88ed121e211a60aca17005623f4455823b0ee6219c60a86270e0e2ca2660ca9f1967225c3fc926294cf021c600841f07de21c41138a671953429422f4a67912e0ed4a928bf9020d117e1b1802305ca00ac20f8871233616dc649886705de2324488873320aa0c8434f800720b5089e172919b05de107c43885b700560c54011845e810f1ccc172802b062a008c20f8227233621c42db82ef010e117e4da83d1214a40ea043c08713be299c190830114e90c86172919b05de107c43885b70056008c3ce8320810f0b948cd82ef083e21c42db802b00460d8c1e98e9b08be415446280870f39089e3da82e50056008c20f8363142e307459c8ca9153e1f8c3ef8b53162e2d7411b822f145a1dc443391f91f6e3dd41134ca985ca327e11a8b52983b0c04a628b529803225c3088c010e66327c172802b062a008c20f919b10e21fe42db82ef183a2ce4363903b046a216c1ab8a9e993f173c172802b062a008c20f919b10e216dc1778c1d08be277c53a86c72076231411a879c88bf0b948cd82ef083e21c42db87b50056008c1b183d31d364154838846100b23e0c22f8c932c7e278c3ef8d6c983b1fe476280609803184444b919b0ff221520aac15102aa1a547804bf986ae3a542678ccf03fa17dc00b80572d612f7e308885c972f0f4408383bd15962b0c7fa952496ef0d5c451c89720f50e2608a80d285cb0d8c20f838910e2065c8cd85b70ff200a46ee84490046018445180bf05ca036c1e983bb07960f3c5b98b5315aa2c0c54f91310cba4034a57465d916623bc35e815d0d3e41540b38b390e6606c49b686b7214e5844394865d022a3522172c41f10e2466c2db844900460d8c46c88df11d222cc89882e521322d5c1ff84610d3e059a451c363083e0e244388197233616dc0148ddd0046219c45183d301ae285c5a9917316ed228e1b188672336107c1c48871032e16dc5cb80291bba0c5401188a316a6281c81d83d1295a0b94083898707fe2d3405d87790eee3dfa451c41f10e2065c8cd85b70052008c1b1913111452e5e1b1841f071200a46ee831500462dac8cd887107a616dc0cb8c9f11450c56011841f06c6466c43891e50b6e1fec5cb86c7062a37741c480291166232446f89110b1a0f4c5a94315972e107c224882f23ca21c48cd85b700461b1c01588c912220c5434f88ff0ff60d8c43382171b6a2d5a5cbc41f089221c48cd85b723ca008c88a8b9700562f7c13f83d1047a4294399905497bf44545cb919b0ff6107c43891e517be0634a5783150426485c4874bdf8056466c3fd841f10e216dc8f2802306c622cc4648c9311de23fc488886704760c5406482132a8d2e5e20f8871233616dc8f2802306c637741c483d30052065c451c8b31192237c488858c8f3b107c43886c7233616dc0118363195233022ecd04d2c0d11261b18c670f3a307465985d917f2107c43890a50046466c2db8bdf05de01a44b888c50e6641542248a131602228c4044449883e1e7460e887119661764852802306c62fe48cd85b717be0bbc464891108920c5620f836307f652bc18a904c88931e7460e919b18ce32cc2ec8bdf05de107c43890a506c62fe42db80231166237c4648911070a1634399905511fe1a7c4338217172e107c3ce8c1d196617648cd8bdf05de21c4852836317f216dc01188b311be232448883850b1a23fc10b87d70ff62ed4481877715f6300419d8f8b094e) (ReplayFast.packedGroup 6 0x1b8c388868314c6199c0758c6f10fe04e451b84451fea288a32ec32b14760c043398a3f0bb2291c05580a90cba298c38889d7111e370451b4673865628ec33a8645014e020c040807f00be016c056805d2d721f3c51a85fb994e154a2ecc45f065628ec33d8f690dc6292c011ca3f065628ec18080a7015202b43e785530a0a198c34380230cd5117e3388672865705e4513832b272a293a195c45f146e211c52388a3180e298c0bc8a270bb21f8c18080ab0152129422285fb0cfe19c45118a3f00a613041a68cef065517ee52385fb14bd228e0028a2f08a61d5a423ca370bb2297c3f2c005145e0c0405580a9094a3d0422284531466298c4488df71111176605580ad14ae1efc52f88430ff6292a22fc0ab015202b42ec8a3308be295c3df88411032298c6038475110e223c44a874f8dc6297c52386c10e8d117e0bc8a270e82288c18080a70152117c07581390e9e37e4523445f82f2289c3a08a23015202b43f28a470e9e1d2422f86e317f628fa3f2c1791bf2289a3a0c3570e8117662ec8a5e8f3b1d5c51b475f80a60f941028c4b1cb2075c0ea84e306a215a23abc3012cd91d3e0bc8a2706ae19ec33f8a3b14461d061f28efa89d702ac05684ea8cbb02ac05687c30b0513ae40c87bf108112fe04b807c88bf00145178301014e02a422f411987561d041d94005800a28dc515830109d6297a011c0eb0231001602e805f00fe0204041805b2d721d3c5318023148e28ac002846f0cb9001602e805f00fe0204041805b2d7205e451383df1456297c25f8005112e295a002c05d00be01fc040808300b65ae40bc8a27097e001452b8a3306ae132420a933710de185c754474f8046291c0bc8a27145622549d28e052d7e1976519800714bd008e52f8179144e0f7c5158301014e02a425f8a570cba288c33f80231466489409c465d815202b43ab865d14c61d3c3a446739ed21b943778c06860319cc52f87e514ae0c0452383b502f2289c51583d3077a288c517875f0f3a19b4338867b147e28ec0878cbd1716014c28f892c8f3b17ec3ce8c06897f1f2425f479d8f3a44323f2ca5f14560ef451783d314460c04523865d14c61d3c1808a4714560f4c51183bd145e3da43abc179144e19ec3ab87e314751d5e0bc8a270ce219ec51f875714751d3e37186ef209519760bc8a2706ae21dc4499039180e105460245fb8d8227c2180c74f0602197451143018bf605e45138a2b079a28dc102830114ae1d7c886879d14c61f0644a847b262e22223cec179144e029c0568819149e09ac3d98c830a0a1f842a98a3a8ebf1f245254301876a28ac1e68a3702f2289c041808100fe017c02d805d06ae225c7fa8b9b17e211142378e95082a298c5198bdf06c61f7c18096b91ada290c3b88f6707f61a8443f45fb8bf619ce51b83cd145517ee3368179144e17ec51f867314761a04511872f0e9d19ce339874f945e0ef451546738bf628fc0bc8a270cba288c02990b68cbb0f4c51545fb90d219b41da8179144e191433c8675144628ec0298205189628ac0ad83bd01ce28bc08585fb0cba19cc97c874f0c1a1f92339c2050156020c040807f00be016c056805d030e19be52b83ff2d7119762fd856d04c6197403e8cb90c2627242bf87e11e3d19761a891bc8bf7140427e807d0ada0a2e1a88263237905e652d817907a228aa0bcc07f01020174041805b00be0a2c6b68a5b0f8a09fc0bc45d9800e28aa2c6ca2b000e28ca2c1c819108113ae21495e2897f02ac056900a88bf03d409c428b80ba017c03f80810106016cb5c8a2b08be091c11a80ab014e0a2c1e88a5a88bf1eac5158a5b0f6a58ea1ffd00b14bd0dbe86f833c8643585c069424ba1a2092c64385df0a2d0b963af8d5c850b0a1436386c511910a16438886d085a201446442278a1e03d41dd8d111c1a41442c1836f22cd059e2f284ea800f11240438b73000e107c1b18673070a0b945518fcd136a00ac18a80232336445c438400784fe059c22f816704fe112404382e50056008c20f8363169630148cd887105de16dc4598c9311de219c1ff80070012084c142418d89e2190a0c3c68f2301059e2248315010e2dbc5b9841f06c621c4844818d214a2d2c1fd83d32aae513c2228b771509021e1908167083e021c4388f51030e089c654432182ce107c043887123360b941b183ef04fe0c840c690a507f652bc1da83d3170a0f34222821314de27cc7cc8af50b1a5332190c0872336107c43885b705ca0bbc015802306c622cc64988ef10ce0ffc230844d13e60c840038009097d0ffe20f887105ca581ca0d821307fd059e043919b083e21c42db82e505de00ac18a802306c62c0c22696072836084c0c688c912de059c43383ff8d3e001a170cf3f0f55059e1779250810f0c54002808705ca00ac011841f233621c417785b702ce0b84b038213208a466c20f88710b6e0b94177802b0046231450b836319261e74003886685c30b94015919b083e21c42db82ef0046021c00281671166247c46f8123092e0d8c22e805919260f748204167862a2dac20f836307de0614365818d214a2d1c1fd83b5112e08142228d56800b021c24b82e5083e0d8c8cd887105c20014365818d214a089c1fd94af076a041c222821306ae2e5c4518a031f322c7c2c68b3e800b466c20f88710b6e0b94177802b0046))))) (q (q (q (ReplayFast.packedGroup 6 0x28be00280392c9528ae00280392bfd11ae01c800508d5289e00280392661288e0028039279d287e01c80051ee9286e00280392141285e01c9172942700e40028fd29417001401c8d7e940f00149804a03800a4ca24ffc00500724b5a4fdc039000a499a4fbc039000a3d524fac0391f6d27ce0028dbc93e3001401c916493df00e48fa4033807200140194071800a00e403849b9807226e2018c005007200c24f5c0391f79279e0028fca93c700146cd49df807240124c1c039000a425a48fc00500723e0a47ec00520a9235e01c80052061234601c8d848bf300e42fc48cd8072423a464c039000a3d8a463c039000a4182007c039001d22be01c88ae914f00e445348c5807200147c748ab807222aa452c039114922d601c8005172922ce01c800511a122c600280391199228e01c80051169226e01c8005118d023e01c8005011d211e00288b28fcb00144644069800a01a23e3c00511891b760028bb48cdf00146784669800a361a318c0051731178657c863115e915463e38c98898b5cbc7dc8a9681fb001401c86750a1e03f225ed14315d90d6e3f08f3485c7001401c8369174a3c5422e8f89231a47442f08f63011e030448882e286570c7c1ad42e78072193c70984c4826f2a443eb8b26810b0af401fc3f90802062c833403da4960e4491d403b840a407201cc03b0072285c1958a0b13ce0f441de89e30b1227aa01dc03b0aa2278a01dc03d13cd00e64f3803f0072284c01d89e30656282c50b83bd130e27aa01fc03b007a278a01dca1707a227dc3ed910e807327dc4f3803f13c600ec01c89de807f285c50d813713e60cac505803d077a27ac017831513dd00f650d813713e60cac3f28a0a8073285c50d84bd140604dc4f982050faa00f401c83d1000e27bc1488669065a0f849a68cdd0cde287a01dc005142e1f5425e8137007a00e4042803b130600fc34083db26be36ac148855302720b9c2fe818f0db91f9600389ef005e19a23abc70f1be113ae3ea8d02826f285c09b89eb078619a44f344058c4a195209bca17026e0f344f3413789d6277c20289fb026e287c00989ff0c4a0cac5058a17007600fc32a867513ee15444f1826b07c61f8415383aa89d704dc50f801313fe10144fd8625142e19e48814405826e287c50b840514061d5c4ef83d909d51d5e1958a0b0d0e3ec49d8805c880b04dc50f832b14161c446f88404826f04dc3ab89e28aa3154450b4757942e0f5c2a8ca070fa2443c4f34137942e281c3ab89f70f9e0cac505813713be0f8c3378c36826f279c50b8a070eae27dc3e783cd10ee125c1958a0b007200ec01f84eb0d02280c2a88553026e04e427885f301aa07743f289fb0cae3a4c37189ff0da61dac4c3889a8fcb1a0c32191ef143519be50b8039007600fc08789fb0cea15442a9866f0cae3a4c27885f314061b8c4ff86910da61e763b3813d0c851d5e195858914151d3e700935c8dbb22cc87b44bd942e1f5425e46738e222e72337c03b007e195c92286ef14c2287a32ec887110a508c12745d987c211ec7cc44eb807200ec33f8fb2897b14ec33d8f6e89231c3c879445f8be6154a195ca1706561ee450343ff800a1b0471988710d461a9417885ab031640ea195c03d007e321c503430186d65a5a16bc7dd13e907d66c08eb9092107465908a791a0e2b320bcce2b156102b616982cb02ee05b42c9807c8157027404f8bcb03a102a60fc92bb1911020e25e82b5056e09949894081a26621b203fc2232d9a1fc202fc7fb1661017612793c0804f001401390c900a1016e002802700722eda002ca5b00ba017c03f80810106016cb5c80050f9e28ec3dc8a4f0152291c22f8a3f0a4e1ed43d440a980ba017c03f80810106016cb5c80050f92295c3e78a3b02f2289c0548df9146d02a652f805d00be01fc040808300b65ae400287c90fca295a002c05d00be01fc040808300b60014b5d4023912e133442e81fd0b1900160558a570602008c1238005145e02b451b82d70602008c1238005145e02a4222839906c228aa054c02301520014787905d04f902b61808023048e02a40028fef145e37ecaf18757188228ca054c0ab14ae0c040118247000a28bc05480ad03ea28dc6fd88a30eae28cc5318c07088a12543a7888e83eb008c1238005145e0c040fa82d7946629246328a63088a45a20fac179144e1f7c1ab81f70f52008c13282692db24cdc03e82d7148e117c51f8cc326d6025c23981f5258e31aa16bc89704062174657858c8157017402f807f0102020c02d96b9015602b41ff40a7888a4faa011c179144e02ac041808100fe017c02d80ad00ba008c05387b50fbe19ba053c7ab0047029c3ce832b1476008c3408a230cda01fc040805d0106016c02f8d6d0ce628fc2ec8a47040a13ac3888c2505ae4b0471e810d0b1b184400b44eb82f2289c1f2820514c613ac52b83571736160c99b858d14bd160e36e8ff2814f0cac51d80230d02288c336807f01020174041805b00be35b43e18673147e17645238005145e02ac05680a714ae197451b820505ae160c53142d7912a0b5a32ec005145e1114229931114c5029e2228179144e3fd451b8453088e298c24a8a32804701fc040805d0106016c02f8d6d0cba295c1958a3b0f8602b405383010aa614143398a3f0bb2291c0028a2f02f2289c05496b90046) (ReplayFast.packedGroup 6 0x1c8478c8eb505ea08fc18184fd0152005c292857d0bca1fcc5a14137834e3b745c180530cda1f8c09b8d45052904de008867117063b743f18b3f00a604dc18182f5045219b45a087710f722f6c724805305b2342c29c8bb11685069e3368b831dba01fc029863f22d504de3f18353056d01fe07381a71d79004676e8b830cda04dc76b8b2b02462b1c58f8361077a00445488b210f62187c11a89bd032a035431c842900fe159230fcb21164631ac1288d6a8acb2c9c57a87d1135e1f743d589e5048e2cb41468ff12b720d0413cc7e5123101fe3e887fb1fb213c48e68d6e80232c7c5638361077a004403f80d504f21f8416c85211b5a038a13ccb2b1b622bd41c38229038e1f8c2b241c796562c84593871b1c7e26c203fcb2b163e2c8432181c700fe2c9cb378e3f10ea2c7203fcb21038e2c8c59280530fc60b6468585050a72380c010824700fe09e20e3c64300a61f8416c857f1a1614842e1861f038e1eaa008cb1f164213c43208d53164e2cac18a87fb1c7e2b7c6c88b1d164600441ad4d5389e22c846a98b2318d61ee498d878f0452355a6b5c3bd0f720d843d193d10732344475085df038242e46adc8e51165355e3fc8ac71656018413c8fef0fe109e659587e300a60ef44d7874104f22bd419684291196129c2508b2d03ba111444782a11e8615726a9c4fd2442071e13482650fc2014c6a280172576054c0e380d29a8b1494506c60f0af91ec66a28a908417071c0e78158826f3b745c1866d04163b5c09b8a9107a22c8459587d1046a001c56f8b250e7a2bd41f08e0108de4ccc82e8f0f002e2f4413b473d88520e2c89d80d50f1e13c478441379dae2c9c09b8af516422e8c59541379dae2c8476e83e1163e2c9c105813715220f443d8873d164e2cac5c98a0d0ff6004c56f886f108622642378e448f6335bc595420b97061ec43f1820b16422c7c5938b1d1c7e2caa145c3e302ae45ac14596168f63354c76e8b830cda1ec46904d5384163b745c1866d01ce347c0ff8ed715ea2cac5c98cda9a43014c1f18d39002e099c15a834b064605048b547b19dba2e0c02983e30cda4e340858c3d1bde055c591824704c62c8407184fd249a15ea105cedd1706014c1f1866d1a420b3c3d88d390416005c69dc10b171934e602983e31a7201f468584fd05f6098c496d61712590bee15982fb056934e628086090afd1ec613382b506460eaa105cb83059e19b476e8d2100a60f8c69c80170f62082a69ccedd00262cb44d7801103f22b7c57a844d1dae1ebc5954d339e86157439481cd02b1348636d80e71a3e066c0f986b7214e1ca268fc3e31d79346637486e31e9a29d47d88ac885af1f7416b93729a27067c6ca4bd39aba184430b8bd3002d343e8e7817110d9341e36583009a07207c45a4d019cea295a67dc0a1013a1ca2678c8b3120a096216dc86505b533be0fd92bb02a533b628d8ce3928622ca1eac3d51505335e034893c99ab076494247238e464e9a669c0a11c0d2f6e03d8bda971f2e3c59341ab8cca06ac2d443a7874e034a60bd0e7157d303607381ae96ff078c52340f9916203e445247b796561a0c5a447359556466c56e4639846210bc4de463394f619e4591456394f219e45904171833223f20a8cf7310fe2dd2058d45516c90046055802102f602740b880b108e600440a8968e816305c4055802102f602c40ec86b7182e1af45b3816f80c221b2058c17b013a4514206968f02de110a055cc0d02f6004c05885630d6e57bc35e914505960754241847301561054319866510e22dfa2b3cb7316ae4f445b04563816207640eb8151a97e334c39a40b1813e5bcc0ec94bf0e6a05ec20987b7044a4f1475b8c0d013e168476985b90b7e105405884b9096e216ca3940b1813e168476980130e3a16e42df80790dc6054405886430d2e158c3e58e63098604ca2b1c5630f65054604f85a11da616e42df81d7039a1c7431c81510ace004c38e8cd48c73027c2d08ed3002616e42df81d7039a1c7431c81590ace33563e58e6327fd159e3d987ab0ace14c2669c17b081a45142ca958f02de01f2667c4bd10cd331e5a38b2927f61b940098b3899831aac35389f50d861f1a65ecf4710e132be7a78a9f29de2b522abc863078a155c4f58ea1116532a68d78654993f22ac4594c93966633845854c7f955a18945574c6b998e2c8a620c8a50cdd0c06458866e850b4cdc264403980720c02002c0050509089e0028226985300146494c1d800a40ea60ac0051ec1232e01c80051195301e002912881e700e400280f2980300e400291f283cf00e400281e697f700e4002906c97f300e40028f3297e3001401c8fe4976f001401c9056925f00e4002892e976b001401c9028877f001401c83be932300144c844f5800a00e427a4957800a255a27dc039000a13ea5ccc005007240924c0c039000a260252cc039000a29622abc039000a155a5cac0050072335222cc005007211625bbc005007234823d7c00500721eba533c005007230a200cc00500310fde01c800507ed298e002949881a300140684073807200140394a61800a4f720d9c0050365297e01c8d1894b700e4b224a57800a39f2527c0051f81292e00280392b21291e01c80051fd5290e002803918fd28fe01c8005218928ee00291ba946f00147384a3580725732519c0391a65)) (q (ReplayFast.packedGroup 6 0x16dc59b8ac911fa19bc39988a51ba21e3c6e084d5163a1944371922d1e95374659c87d10f722a4c4c38b329b831e3c92c84f1236e2c2a6dec779115536de21790d9070536c60098daf800e2aba1d4c3a90f5521360eb884c99df014c15882c104ca005c0718cee9b5732fc7f6892e85cf32fc173412b825628aa272c4e515a11a5eaa086dc89cb19b427286910d261a1c5658bfd0c132b5c0098e81158e2b145648ad5133e1b047d187430bea19743608e3310e20bc47968c1d00d225347ab816089cb29ac6d584e50d2e1824566465d8d8235a2304cacb00262b2432e86e30c1236bc56946099596004c564888515ae224c36086088cbb2b540098ac91b622b4c56b86c11c6635843fc8ac3112619726d8c0131b5e2b22272cdab0cda1a140098e81158e2b2c5358ac9248a03bc5658ac715aa4f0c5fe853b09ca2b326d7ce3f15ad36ae84e8acd158636ac24a8ad315ae2e8c5524dab95822a940038ad69b531dc464382f719e1345e3628d1698fb224c9a591e918fa005a272cacb15aa267c56b86c11c661a8c40284e502c1366e279878a919b384c3a1886d10e223342d88a029b0f21846a5886c9b0b095c22783989b03114432d84a29aff20d40f38d6b894206dc25346678d12199a6abc2512541354e216956293bb20044ee4d2f83de129a5d8c3db1fcd199e29387dd1a5e262408a8666862b0c545058aae81730f0c1b083851c4a375476a87c701723d7a4fcc3c308a646c463748c7968219fc905867b14f619f4588432f96ba09fc9958d571aa620bc5a68b5f0b6e0f2411a86bd137e10a4403838322760e2c432836506ce1e3c06a819709e213d43e3864311ba22ac33680db09e613545888bb10d0a2d045918ed513f2194419788c69aaf2d346ab8235079244ec8bf8b5c9aaf10a45af4d53969a2d6c5d18b5e9a1701a44b286d09a131b9422d44a98952492488c4c6986c2414a5edc08f12312ec63478b4d046a14ec1e989bf2262473c39e88130e161b74034866f15fa285c4818915127a1e3c27c800d09b60d84567911d1f1a3fc45b04b8f9a72164400b4b8387ca3b2a530c3572cbd0b8e524824905c5212e263884b099524ee3dc927d12762f624f2c6290c6126c65e0909b1161252e92c84588ac35b7c2b0487585a2501240ac7f12562216a3d8c1fb0216056228ac51515f5191e47186e70dd622d408090528ba3169c2e8463fa762093a28ace3310e2336c28a93f68c731ba443f864f012a1a940de892e8c3f02ec0c481648c2b123c3a34609954a336c56145cd82ee10322e1d03d142d16865e085698c9e22d22b2c2631a8511fe23f81ee891f2fdc458965883e307c423fc89b11ed10f627c878e85eb076452842cfa5f2190a163c325091d0a862428f0e85172e3c5a2423f833e396a10cc47f0ad107ce5168a6081f34c6c6dc8bc509f203e449a4157838224ba0a9c5291c6102ce071926d02ad01fe073807e802300443388b3f002219c40a98b45028a09fc9b48ed70cda08d40f9947b0ff635bc93487930d7a02ca0f9c0110ce2054c5a2814504fe3b5c11a936910c61e343fd947a834b218c1b283670f1e003c8af4153828a3b5c00886710cda2e0c76e8b3f046a1f4441783d1136e048c29d947b0e7a44c48e78eb10fca1b740a941679e52005a0a9c919117243f20a2c0110ce201dc5a140ab8fc618542bf407780ee51ea03fc3e5102901de03b80110ce219b45c18a9500fe3b740298ed70156190c073807d028a054c5a087e10afe17142dc926102e5054e59f81530c12163c2e687f917ae52720a9c7950042014c29c82d91e0e1f8c8599643168a49843fd949c828b190c073807d167e090c071859309de1884282851d168231a43dc8b2f0c4a05141238c86828b035459f8b41028a014c15987e3026e2d120a2c3b507ca0f8c57c8d3f159502ae03b80110ce219b45c18a9500fe3b5c76e850109fa01f407380ab028a014c0b381a502a5059e0b381a5834a05ce0038ae282cf347c75e93d502420f940d781d51e7a10f20a2c0e7030a2cfc02989b70246090c05b816706b62d043b8817315960d840cd955f028a3af40d783e5082a2be4433862714b5051602981ff028a2be41598ba30fc62d120cdc1530336034a0b9c3e32c2e0eba055cedd00ee2e0c280807d01ce13f400886710cda2a5459f80531dae02ac0b3835b02e60f8c10c417384fa3fbc0508cfb02e637620b3c0e703e64aec15040ab848e19c4132826316822b2c3dc8361077a0e743238c8680ef00443388a95168600443388077165e1894a3d8b83167e3b5c05587e30fc22d145a081378ff63ffa055c07700f63b745c180530cda27f497682d902ce15f203bc07b00fe3b745c180530cda0b3c09b80771e863b1a03bc66d17063b7403f807b059e04dc009906f28f63b5c008867118d2167417a819d06a6203c03b80e3047e59acb088f19015610f203bc80f06a60b3c03b8053136e0a2c56582c707e2232c57c42f586b602ac0d3c00704d904de09b8c690b42342427682d8826f014c6858f431dd21ad203fced7002219c476e807f07ca2be435e8cdb28f501fe35e8edd1706014c00886710cda01fc09b807d28f614042e1857f0fc62cfc6b78b44826f069c3368b831dba01fc008867106a204dc17a8565059e2f6a2b2c0531296028469c83f085eb0d4403d80530fc2) (q (ReplayFast.packedGroup 6 0x59040c98d5311220c3c59e894108ae1134459808f1272246467584ad0e7a1e3c27c800b001a0dcc26d473182aa2cec6f88af6890f121c4e28987138a2cec3ee861902aa2bdc59a8b770ff22f72256c235155d121e598815515ee121c3ee8730890f271406786191676121c59e889110aa12b417fc2ff10b90b5e30c889105ad1cc659b8e0d1675121e0aa8af71592073659c89b311962aba067c15515ee1b8c3bd89c5019e2cf40e6896516661f7430c8731090e31bc564868f0aea3cac2f78dfd002e38641d983ad187a074c1d380e307d925965988b390dc62cec0aa8af7019e2cf43bd8c95163a383c32789650f8a07340ab868f155e08d439e4965914625940478919155e271459d815702aa2bdc59c882f0e6610a45988ddd90e246446be86cd067e354a0e6cb3b02ae2ce40aa8af7019e2cf43bd8b1d0dc626cc585867518de383c32790bf155e10a40e68b3319261f0c2878c9510c218a43d1866922f233c20e6c15515ee033c59e8b0b0dc627146378ac9039a37746fdc987152507360678b3d0dc6055457b89c50ef62c746378ac91f022b8443d864f1c1e1cc42438a750d2237ec2e78017039a074c0eb89c1271137ee3ca882f088d377659c80cf167a1b8c0aa8af7138a1dec58e879510f6193c707882f215e111e45190da819f2cec0aa89c516722bdc6ee8ac90786381424380cf092a2b82067c447019d37764e28dd19122011a4e2c15515ee2cdc42dcb3b1c1a2cc23bdc4870dc6055457b8d7b0e222cf47c084b2819f0da420c8dfb1e820fe412380ce847f2f2c11f841289672b8482e8b34890f1b8c222877b0966121c570883f9bc22aba3bdc87f16791db631488668bab0f8460d44b5a10a04d218ac3612319055659a8aaf16760554598800715c212d418a84bf8816392c25f87ee862b2abc0aa8315166e2cec2ea84b52262225c39989b30ff238ec437886d040613341ab8a930d5f473c0b8460b815a1fba2eac315166e2ce43e787d1161637e454944b596760c5459b8aaf096a185c99b8e3c896b105425a87f910de2cea25ac415062a2cdc59d8157112e2abc39989b310b60d5c5498871000e2b8499b85a5166208d48988eb111f90c5659d8aaf213a2cf425a91e5062912d621884af80be21ba18acb3502aa26cc18a8ae11e1e12bc3fc87ef0fe212d44388415097f1034056c2d1059602b400b858f138a12fa25ac9b310021ccc47e44b185a20b2c59c81b10e2a005c564858f138a12fcafc44af967220bc55784970e6621bc43684af1032207c4108b33096216bc2ea8ac90e2a023c48c84b5067a041442144b5896a2ce22eacb39005e2a4c25ac7d7239e2cc2258c733136605c2257cb39136621ec43e84b10dba12bc4a8808d21be20fa258cb39105e16bc6ee44af838a19bc36e88b1122a26e42ea934306dd0876739801682ab05540ab8b3a82ab2abc59d8155043a2cdc30882d51c7908760aa909d167a2cec4d9882f062a2b8416a8b350bca182c50a415582aa427459e84b10d5e2cda0aacb39213a2cf459d8445155e1ccc4d984af096a225c59b8c0b062a2b8443e887f18b611bc59a882115920d848e88dd5073222cc45a8c0101d6091c4828eef01f6192c433821d13be1dec12d84d304fe055406a83870452350c07146af96722cec2228aaf0e6626cc18a8ae110fa21fc23788210dc62b241b091d11baa300477782050d221db2258cb39213a2cf459d84b1088a2abc3998d5d0ff221b435e86af10fa21fc23786e315921dac1b091d11baa3a841028eef18010b5623882d4896312c42f98323155e3744308801708e638f459d4dd196620cb459c8b37020a374442144b1865a2ce455789b309622cdc598810516761fec357883d108611bc23a85d715922cf46b791e50e2a0d8474c918d0b5e0c02258c4b1064612ce70292e9167912c61aa84b109664be43b54e4185da0ba46a84ded900a1b726d3cbd3040638ea5c7c6010ff63a2c6928311067928de6f48e5482af0ed459c8aaf079a0f441de83d3152629d47318b2f15922bdc5578b3902ae14ec349807f1a762e3c59b8d210fc22ccc5988ded0ff64c6c9e68237146d3486349807f1a7634825c7c6930fc62e3a69dc1f91a75055e5648af71c822cbc59c8b0b15922bdc0038ae124622c746d38b371cca2cf47a58c55012a385c32781569ccb11bc8b44da7a4622c742378b3916161f0c3ca882f1b4e39bc27893a52d32321470080172c2e3ca44474e6396720f3457b83bd15920ed41e88a9307a629d40038ae108de387c5998ff5166e1efc6f68b311cc31fec72dc78d1c930df44374e478d22081402987e100fe32e417d807c8e5f1a443974e459af643ca720cb33005e38f60038ae09c630d5c5cd4e1d9c0a2282706c7fb16ef2e84557497ba41e22ca484cc2306d60e62228c7fb234e20b45bb897512f6114436e8909073227746fbcc2304b537be6f78df188522aba6f7caaf0ee22ce43df878d16721dc4597842f08621efc4d98db91bde349451b4defa2fe295c8fc8a369bdb1dc45984de1800e2cea6eec1051075374e489833e9b3f1ee45984c3b9662496458587730f1e13543c68b1d0c4e19b43478693165e367c7df86e31e9630ec59b8dd18ff62cea61dc38d167220bc61d922d19ee2b826e0d131167226cc89d838b070621c443793cd01aa21941b083650d7a) (ReplayFast.packedGroup 6 0x17c0828aaf1676001c5708487053e2cf42fc886f082a2ecc51340879676055c02f8105155e001c5708487167a17e44378415010e0a7c3f787f1015a12c49bf8ac906c246348a98a268bf32abc59d85f922622cc22fccaaf1676033c0ab805f16660414256800715c2121c59e829f0ff21fbc2b480870fe212c4056918910d62cbc2598ea5092e26cc3e387e50dba307448289310bf222d446b8a270b9e31c480f844508ce29140ee8dc103b608d411780eb04b634422fccaaf1676033c59c815700be2ccc082800715c2121c14f8b370fde2cf43278f4b1f9e2c2c3f387cf152616b611a8ff08ad312cc02f8b33020a2abc59d80cf02ae12b40038ae1090e2cbc7528b3d136632fc43688711fda1fe417884150fde1fc436e82d3116a02b49bf8315159112ce59d80cf165e56e4598429f9676033c597908b00be2ccc067829f1e962cbc59e86f516762abc59c91e523523a940038ae113661b7445a8ebf159200bc9198a930ef629d214fcb3b155e033c59c815700be2ccc08284ad23ca2cbc7528b3d000e2b844d9887b0c9e0a7c74f9237159242c43a48c6d005e1f1c41b8839152622ec4828f9316621cc4027429f819e2cec02f8b33020a12b459e864f155e47945978ea513660a7c2fc86dd0d921d0a243c475111d0a7e0678b2f167a46a42b44105890e07640d8809f0dc6033c59d815700be2ccc5578497165e2ce44d98b31020a001c57084b3046a2cd414f8b3d0e4e56e443f8ff122623a9443d85ad0fca207c48c89310682119c14689bd048e10549c18a12853f2cc459d80cf155e12cc11a827f000e2b84243809d0dc62ce439289d9163a004459b829f279a141487044b3955e2cec0038ae11662121c54984b3167a276459b87fb10de105475b44b3955e2cec067800715c22cc424381d9013e1b8c02f8b3310ee1c9c43d85ad103e2cd459b83570fbe07dc66193371425041659880cf1676017c5998aaf167204143e78b0b000e2b844ec8fcf0e4d121e37180cf090e12cc59e872d0b9e2cc42d6c05f1666033c59d8b39155e2cbc4d9887f10f60c7400391312b723a9457087e50dba25e445a8e9f159200bc9198a9314ea1cc441444b396762abc0038487049e11f42594487819e2cec02f8b3316722abc24b8b2f13661c9c67d87290bde17b40038ae113b22cdc5988105053e44c43fd827f0b5a2cd41ad8a151616169413c8b8e853f017c599847506e6121c4a3429d8a5a1ecc661829f0539257603382370d9e0e1c5d685c312b92e662fc8c150e9126764ce803e96ef09ac7668a3f9d2a339a509ce4b081a102c0bb82d11489282622282d5138b329476649658f421e943bb851680bf017c59d463faa820cf202fcaaf1c7a033c0ab8b39155e2cbc4d9805f0c7e2cf47528095166256e48988bb50dba1bd474f923712a221fc5648445038225943a486051c2e2c749198a750272150c0258e031b922a4a4b2c0cf165e2ce433f8011246629d231fc05f13b22cda257c81b147d017e257805f1662033c31f40ed81da284a42dc46318f518fe6f78d90889309ec436886f0d960bb403943c5a27248b4168824e81ef094497783c50a1222941b680f70739021e59d80870c7e2b842248aae8c7f021c31f82d308ea2bdc3f887f916ed197e0cf801c810f033c5978b3d0c7e111459d887d10fe316c37a8157088a2ce40678b2f13662abc598808722621ebc75295b915c22bdc36e846f116a2b241b08ea08c7f2cec6d78f0f15c112b60678b2f167219ec0088d651615121e7878b3486e7033c243863f19f60dcc5708485095a339c4ec865f14ea0f849a685d5016a37f42f682712c2e5c2c6ff84ee8cbf033c5978b3b0cbe1b24365837315c212b44ec8b37155e12146738a93167226cc3bdcb310e6344c411a866f0e16285c9e6465f86e62b8425689d9166e2cec6b78b30895b2cec57b8aaf19b6121c371863f163a2ce4067801115ee2abc59d842906e62b842428157165e26cc36586c9095a03ac32988650c52189c4438383173237ec45044ad890e1b8c31f8b1d1672033c0088af7155e2cec214837315c212140ab83b304d62a4c59882351a8240f46e04373819e0dcc59d4487819e2cec9168ae106e7319c55740cf819e2cf45578de115c20dcc24a8b36819f033c598430f9032468c2878c990f4a1de4678428791620a1c51541cd8d0232ea0aac7db0b6216d478840cf839a2b240aa8af70e6626cc59d81571afa033c5578ba30852336c5d08b370b6e261c47e94ab1525033e59d815515ee2ce40ab80cf16161f3c6be873313662ccc3b891910cbe58748958487082a21c418788fd08ae065c45a88b11292244c6ee8d41155d121e59d8b3322562cdc59c8157019e2c2c3e7961d0ee2197c8c8815515ee35f441f8ae1166a1ccc4d98df110e221bc18788fd0ff2111422b81851aa6102c45a88b1065a0b2c4a4891300fa377430b827f0fd2216219cc33b1fb208d46d190bc839b2cec0aa81cd15ed0c3e8199641067223f2067c15515ee2ce44d9830f06e62cdc59d80cf167a28243d78aae819f033c59d889124221af40aa8af71be221c21b9c15510b62bda187c487061e2cc45998b37019e2cec8958b3d1b6248b4570430f9662033c59d815716720554417838d090e2ccc347853b15ee1ccc4d987b90ee21cc44378871100e201435e88fd2422)))) (q (q (ReplayFast.packedGroup 6 0x2b721fdc95f10cd06e633a850f195100de01b8123159a2b545618b791d022e045608ac5158e1dc4251850f091613a46cc8e0303720dc437b917703650e561b48394878312f45948b53072b18946474037806e4d1c56a83c1160500de1fd8853072a00dc5668ad5133e2b0c5bc8ac114d62b143b893f50946143c274848b1b3206e40948e03188a1bdc1b88da91a3619a21cacac7072a2c821fdc8650c4a2cac56f8af5083221c434f83fa806f214c1ca89bb006e2b9459086f706d207ca1cac77110ce333c510895f06d20e546cc8adc89d3219c04d8ce112bd11b66358866868f37d464796f8864b004c02f8b930c4a53b43608b4119c22c32166c01300be2ca43128cc716e23d1c351423f8026001c5768495197908965b38225068e509c11f8485044a0d1c41f423f8026017c2b48e0528f908966c18013044a1214050823f245a11b467d88950ea21d3419280b5059a0d1ca1381410c8617a4b0b83e309d23db4a3f8b650ab6476a2f4cd830026089424280a1047e48b42368cfb0ea21d3419288950282190c27880b5013a0d1ca1392d314ba0fb476985030bd2156c5b28b5526362d7a2f4c7e12df505060a087048ab7360c0098225090a028411f922d08da33ec44a87510e9a0c941a394271bd62dec437841527ee29743c58141031911b60098225090a028411f8325245a0b346c18347284e4e2c38888a108da57b21a3c01316ce125402f91fb117d0a665b8801300be1b8c12780111ea62caa112c01300be089424a91fb117e2d9a112d22d044a12141d98273284e004c02f8e05168638cc5b34225890a0ecc0098299044a197a14cc347090a0ecc13b8d97053220fa1a3cdeb090a0eb41d98013014202746c1834727320c94916840b082612e40cf83ed1da6007c071855b19f612543a68751284e2dec5a792ad0c85156e0098d630d0e1c4429992270dc2156c3214299890a0eb46cb83b304c6232414c927b092a48b49b0824f0bd21ca2464d1571d5a5a7245fc0610a35197e32f8fad082517a62f48858917b3d1c5818cdb1575197e205865f0825182e30587f0907f221c70e888e9073476c5b842bb91221daa140cd611505094e5b88b2b0022500432840ef85a21204ac6405196e209fc4178a83160a0f645958679139e004c02f86251ba22d247a48f771ac21b0c35f83070ca638249e1874901de14145c48b5f19c2144c04386051a0a253c4a889531162229446d88bf0ef2094c15d821f00a20d9406e42118502084227dc6f309f520de7278da8904f287c39f47a38026017a3bdd72715f51db60f48b7e8e7f330435f86a688ff46b42528c5b178211fa012d62100491c9e168918902261fda2e8c4d70ba117e616393bd081d145671f8514888706b422145f591d219ba2f1d019098515a67198b428a3738cc7d4450b9d5e01f2259d09b0b4112c61e69192895b293c40588bd03d225bc22b8455206e023a227c23522fe49a41c181951321033e3a18eed296219ba043c6dd2209017e02f8af7155e2cec66d8b3900be2bdc55783cd16762cd45988ba3166e20fc5708429010e21dc067889d165e26cc36586c913f22b2450d8ba11afa462c22a87f90cde28bc458887b10462ccc1d3c98723125b643f78359102a215c3ee92bc86e7278c1b3876c853f16d4527429d818a2322081c4271a1a4c34081414f821e3ebc335852d270e3e641d98e19029e0e9c0bb8f3e82af11348d88f80823b1f5c14940a38a46005a043c087155d003e00788d2811b2f1427c40879676017c57b80cf165e2cf4214808719b621bc36586c9011a033c597805f15ee021c214886f0ff2336c36486cb166a3784570811d2312028a08ecb39019e2cbc02f8af719b61b2436584291bc22b844d9922d1592377c05c40a396721f0c3ca80cf165e19ec29d805f15ee0f344d986e3049e2c7464990bf0a1e218443286290f460e0c8bc82ef1881023659c80cf165e017c57b83cd0ff22cd42148de115c22cf44d98b3306e61fbc8c48ac90b020d8452080b91b020bbc222844f0fca1b744478887116a25e4371824f114217d458e882f0a16209c2f14087966a017c57b8de115c22c2c5d087f916622e8c59b808716661f745e887ef231229943d484890a424bb47698a12810f033c5978b3900be2bdc59a8b0b1d4a26cc66d86c9166244c4034894d0fca24643e389390cde0f345d18ba10852378457080870ee202349d08ceb14ea1cfc349873d045e1e240518b1d2cf21302051ca5f0146219c082c367115502365988b0b1672017c57b83cd046a417c39e84f90d0a30ea043cd9f1671017e59a8aaf1676033c02f8b33020a12b40038ae1092e2cbc4d98487167a3a9414f8b37096617e44378415085e1f9436e8979010e38ec39284b10fee0b4404688b511ae289c4f985cf18e2048c222838d1426005c0ee816d03b6212c08e829d07d5023602f8b33020a2abc59d80cf1672055c0038ae1090e0a7c59b8b31136612cc5978ea5167a17e4437842f0f8e250c2b4808d0c9e3d2c37787371f9e2c2c3e7831515923464017851a8963033c597805f16762ccc0828aaf000e2b842438b3d053e12cc4d98ea50bf221bc21787e512f21c9459b8087101a1f1c4a1856925da12c4046864f1e961bbc39b8fcf0cc61ea458586870f6a1f7c53a851b8a362a4a392c6f51e0621ea258c0870fda) (ReplayFast.packedGroup 6 0x31021fdc5610f51025e01287ef0fe200dc04d8013012e349c03d92ed0f521f7c193c4972ae2044e009805f2a7630145718c671561025e01b809b0026488404b8b7115da3d1c6244097892e004c02f95712a7655bc6028ef715c62a544da8ab0804b026c24b80370026203c04b8327004a211408988510f550d165b88f471502331c69e43278026017c01b809b0ff2025c1a2832715de2d545958b5f0c4a1dc4433836315790d1604b8e3b101e20343fc803701360fec09181850026017c2028327139e2bbc5aa8ad7068a18b43158369157a105c52d4405821e37cc0098fb1183e220c976885107650fee04b87f9006e026c009805f0896101423683fb15dd11b6009805f006e026c3fc8097064d112e1938b48880b111444786e3012e026c009805f080a2bbc576936314d91016222888f049e0c24371803701361fe471d8185092e004c02f844b080a273c5b88b5516be3d2454190430f721dc41ec8d6117b21afc3a48d050cde35e44584405802638cc02f43fb892e4a547d54327a52a38cc57140978ff2026c01b801300be11b404b8147108a38ec1938bc907f606143fc80370136004c4178b4916aa2b5c20283c116bd10164e7864507de004c02f8abd07870f0c3dc931b0ee21e341b0917f045e08dc4338a2d1b0a18b44fa88a711da245c3e3833f0d7e59442d38cff0c8e0e4e0b286a6812f0fec01b80111c7606143fc809b0026017c04b840508da273c5a48b5516563ddc56b8b5f263618941e187710f7232a45ec88670a2608541b688a5248a2f141c9893b0cdd11b624b851a880b025c1fd80370ff2026c24b801300be48b437184050a36026c24b80370ff20fec91682a11f2a11b46c18849108a2d545af931b0ee2579c27888390af2014c028446d890a37f42f783b3075a005c13b83e31d6e38e4028409787f600dc3fc801300be294c23687a90a0a025c6ac888f0dc610160088e91165638cc58f4097802600dc529846d02262f5c3d4850507f6004471d87f900be5c2c04b84e910da2e4c07280d301d61012274cb4927862caa236c7df108a360c4428dcf110e07642f68bd70ec50fee3fc80370026017c1facb471c662dc21e0c7271996005a1d0c24f110639ca193d22d078a344c127409b806e004c04d8b71064e1fe47a3886c864f026c5818c7d006e047e5f782cc8137004c02f882f023e0c9c1d089a715f62c1450783f507822bf43b887b907f611b457a809b10e20de41a38bd888db351c1e243fb8f721dc44d3801300be21dc5618b8506c221c44368431085e201433787c710ce25cc4fa82551ca2321c2ef8ea110550f061fa80370742047c1e086e30bc248b44478ac3170a11146ac836113890f061fa8013064e0e845078b05134e047c1f7805f07822194312862d15ea3f3c579867b10e21054218842f1c660f144f387f90e8a2b0c5c288e90fde196c0b285810d4d0f0600983270742283c1e0805e87eb0e8455443c19a960f021e3c7ef0b021a8a1e0ce3316090e864ec811e84f7004462e83a116be2d345678b23077a0d84433912d1c66384c1268773100a09ec03943a1802231741d08b5516423bdc7198e13049a1a8c2d58ce117d6021c3a143a198ba1dc4433836115ae2b1c1cace33068f20140b04327823e00dc4ec8af8823f00dc009805f064e47ec63e811f068e2d045658b1f167e0e545714347864e047c01b8c7d002247ec009805f068e268c5778adf15822b9c57286250dca1dc44338e331c260d84602880514050d1e08f8c7d23f6004c02f8877105e0d1c43286250c5a18ac74089af16562c8c59087b91c664224602880505e219bc36e88e112e6229412a8e51190e177c511882b0742319404483c702010d1e08f803718fa47ec009805f068a0d1c5fe86e506d211b21a2cb5f15ae0d145aa43478026017c36086a51b0e30141fa8866823f31f44498037023e2f9c9a58728864f00dc0098af9141e55bc58241cb85ee20aa04dc48b15e900de4488887092a00dc4b688911ba24fcc04d8afd0026017c01b88911e6225b46e893f301362c8c3128ae7159e0da45ae8b4d16be26fc222841907860c9c70280170362072c1a3886f2c82201c40288670ee61dd4039434796ba18cc619957e864f00dc448896d1ba24fcc04d8ae716be106401b8b5f0ad6508a04dc013110a07647028a51064e1ecc3fb84ed1bb100de4488f311ba2004c02f92051ab20f046e8889112da11149028d59006e186404d87b50f7221745aa8ae5159a2bec19683c31e81026e6e8889112da11149028d59006e1864798801300be026c4d18aef15be2b0456d8ae50c4a0f0c3b8964110ce0dac1b6834710da456c3fc88050cde215445287e30a262a2c8d78d56868f11149028d5912da026c4488f3115be37441a3803681373744448896d088a48146ac80370c323cc41fd8ac712be026ca4886bd1522484483b8e0487f73744448896d088a48146ac80371e62004c02f862507f60d1e35e84e90026017c3128445068d13a630c88910d2a1dbc3b282011c0a38ec9be43fb87f60da427495c88ab71f8c67c44e986d2312425ecc8f16a90fee56b8b7910e107ce3f180530d2a49ba01bcf31006d026e5958c4915e900de009805f040e0f0401b93f503e6026c3128b2b15be001c63f41f38f2a218c635877113762c3c33a8beb03e5026e1fd81b90136)) (q (ReplayFast.packedGroup 6 0x81c1e683d914d2042c1da939107620f341038483182d0a0635d805e847f1f0c28790e321e2208c4128d5a80ef014c3f1855b0afa027c2828d892029006e3498ab7004a555c554820700ee2a9c1408c17089a017c371923b00362ab48798ab080ef2adc012955715523d4402987e304fe081c1da823f156219f403b8aad1a6638ac62a849d0e8a0e54446805e847f2adc0129557040e3d443f1859100a60ed40df87b10c323b0c5569075285214742f7823f088a48ecaeb805e8503004c1038f510fc6164402983b5182e1b8c7d781790f623b0c83a85eb276509ee135873905f648d470f423f840e0ed4787892c837f43cc6bd82670225047e55e8b71079a2c12089c10f07c60eba063c7bf0f4102ae1688c510825025e8f18b6c80f704541d9407185620f9402b40519a9208f201bd18b0c9e22c2018c6a30d5206fc0634025812e01ec01280370136004c02f8877105e02ac2698b910fde1604276811f0022044c5c9862500621b0436386c51dee26dc5a087b90ee2219c5f58051152a0f5c6a780050f8e25e403883670729014601b809b004a025c03d80ab023e004424b84d317221fbc2c08113002613b40188ef700be1b045a087b9172618943b88867136e1b14363859904fe014411f8a7707b209ec35590230a362ac44038365188109ee0098b9300be1b0453b830704fe2fac24b86e30d3a0bcc5d38d59111d0146009805f16822e4c5f587710c4a0c9458686fb0a1e0b6c41b403180262e4c008849700be20bc4e78b5f061600c4028823f8fc60b62089c01300be044c5958f770c4a1a8a089ccdb047e044c55a423f99b62aca089c01300be1ee4608827a815701ec04b8025006e026c009805f105e08fc055811316e22aec7a38cda8227004c02f801126560c9c60883ef19b202dc089827b16922d545958f772812116c3b886250d461a943c781e90ba109ee24b851b10e2336c9fb8aad1562525c1a34113892e0044009805f17260e545f58113006102ae009805f006e026c04b807b047e009424b8877105e02ac76e827b068a0a045c9839517d6044a140cedd19b60a021a2c051165509ee76e8345168d02ae00980370136125c05588bd16e102ae009805f006e026c04b807b047e009424b882f002202ac5c9862517d60e540898b491eee0c2c922827b00a61a4c07583e31dfd044e009805f0c4a21dc36086c70d8a3bdc0899131136e1ee43b8912d19b21f1c33780b7115625cc0e54395957a1b0455840ab8026017c01b809b012e01ec11f8025072a014c34987ef0fc60e842dd80aa8743167c9768a0c872b0c2c66d8aad15624bac555430babce13a2179c9b70026017c312838d245a223c5718445083231141b883fd094236a418589e280a3004c02f86251eee01445418ed915ad0a061798b491eee0a02179c2f3136e2cfc58f8a770f721dc43128871189221b4216842b15c620143378bf3060e3364474843f12e602dc0b281cb0b0e1aa2179c2f3135e2c846358a730f720f640f58d6110e2594437586e7085a10ac3e3866f0e962374458808701ba150c17b42f38dca35844c98a790ee20e5214cc1e90e89072e28981cb2c2901c6455807121a20224415403197d618945a48b5515421b0c35f89ad248a1dc41eb851310ce030c0388031038249f4527423f96820f0c5af41639722054a03dc1630532051c1f7823f00f609fc3228097006e026c009805f105e0bcc24b82070026017c1e083a116820f0e64d8ab487832a9464d8aca8743125c009805f0a3621dc1d088710d821b1c3628ef7136e2ac4403910706c200143e3897907810e8624b801300be21dc20a842927ee10b4215899b292e20143dc80050f8e25e41e0836b00720e84531888f24b235643918aaa87831ee44338d8513ea09547288e030bbe20aa179c497040e273c5a48b5516be2b5c55e87b90ee20d844338a2d264a18b46c282f3084e0f0c52786bf2ca216ac2da878f045e27d445388ed122e191c19f873f19fe0592179c62d06c226f411789f5122e33ac0f481eb14b5058e41780370136025c03d823f04fe004c02f82f3139e2bbc5a48b5516be2af41b184170ee20f341c28867145a4c9467b862d045e27d4452890f122e236482d8ceb03d6058a179c497022508fe04d849716e256d411f8aba853301ec91680ef049d01ee03d829920ba0f02166cb7115de2d546968aa0853301ec012942280f7025c127888f05320b3400b81d500f6584c3f4407b8532009404d849700260bcc976807b0b72381a179c0250fdd0b3604b80250136125c29185eb0bce1fa43f9885905e6334a14cc24f111e0a641e08d59004a026c24b87ef2db20b321e0c037064e026a166c5e519a50a6604b87e9049e587a04bc0250026025c66c918905322f24127936b078248b44bb87b2853300943f78581006e0b3404b80250fde112c80087b3231233641fd87df04ea48b412387b507de160401b809b0026017c0088405139e2d245aa8b2b1eee2c64550862507ae1a8c355916d05323e8c36181bb204617d40b2444b804a025c8c48cd90fde026c24b801317a21f747958a650a4235649768ed30b99101601b8011004a025c66c860b23121fbc2c0809b092e004c02f83fb0fbe40043d98275245a320428d86e3082a21c45c986c70d8a1b0477b86251ea626dc5868ab1100e1aac06090bf225a) (q (ReplayFast.packedGroup 6 0x6cc91680c1282903fe07588e1116203fc40e836701821e94123831306320ec4200887d15b61214583411f90c218943cf87a310322c1a03bcaa907a629bc7a8820700da004c1da811f00ee0dbc7228af486df1a5402987b1002e1ae433b836f160d19de70286768d7318942fa865f05b6166c57f467795fa2bec3b8836f160e48b47b38ada86df2bf457d8c8d160107d62fa82da823f081c0098aa907a629bc34a83b51ea2014c3d8806d0a0a047c2bb860d002e07d41b7411f80da2bf457d84f11602364458087fb023d0dbe7688b0686870dbc1a1424b8f7a092a113c677044d12ae37284aa80070d94001403190ca00c214cc6cb0531179e23785e68c17336430546998d321cb200ec6990039007e34c801e8b3f1a642cf41838d32060a02fc6b900bd1ade35b805e8d6b545402f417d82fa017a2cbc59700bd1a7636c805e8d2f1b6c02f417582ea017a0bdc17b00bd19f638e805e8cd71c3402f465f8e12017a323c70700bd18ce36b805e8c471b5402f45f58da6017a2cdc59b00bd17c638c805e8b3b167402f45958b2a017a125c00d0495000e00189568bdb0ff478944e989d22dc218ac3bd062912e6349875e83a30fa40e840838972020a2f4d16117e1179e1f08e688bcb028465b45e1ab72290a2eac6931a7117461f78ee28b731f743a741df8796077a2c8ce350c4515e67d28b708ad70f347fe456397fe2aea12ec25d16e1158616c8d148aab1f6c5d841cd87b6073229bc7b917b1146626a85188a471f6c78840f3879a2e5a000c00101e50bf644a82fc89eb00b427a42958fc20a52160c7e10581141e0158a62894335eca2e449d88ee4a72246ce950ba901fe349807e88db1f746a243b7876e34fa22dc02b1851112e04e8968854f1f8415344198d1e32e2208c68f139110163488d5487fb410c5b840ad85a602b21f4c56316a5085e1778216824f14ec09343c39faa2b52022c02500890e8e1d18aba87830fa459443afab962dc21d0d15115d90d769008aba868f582c58b4327a95a2d4a192d44f16e50c8eabf8b5c85e72eec5b842d99e6e2dca15acef916a50ac679d8a9e820f041c54f41f5840e3d4413383b526b501de1038f5115520f4c5378013037e2bd4133805300da0ed49ad95570756111419182b50f9648ec02f406d95520f4c53780131ea2081c1da807700da2bca03bc0530d2a1ec403b406d876a081c7a88aa907a629bc76f82071ea22aa457f83b507a629bc036853b056209ac0fa8adb212a30dc3d993df200214ac5eb961683eb0fbc0fa8e1e856309ac05a82f280ef09ac02983a080273d4410383b500360f341e98af914de004c57e807704f62bcc33d806d0bc201b457a826b186e03ac653865684f7014c3f0827a822735a463686cb0d924794327923711ad01de1038f5100360f34009898715f9004e00d83cd0562004c0898af480270b6400d83cd15f201dc57987c325d64394009805f104617c2089c01b079a0f4c5378af91ea2081c9878113088a0c92009c2d900360f3457c807715e61f0c1e98207071a143c70b92eb25ee017c430862900260bdcaab90ef03650bd698782f502250ac600d83cd00ee1e541e98a6f1ea2081c1da82b10bde14dc1799095261e0c9c08942f395b6001c58242b180360f3458282d90562006c1e68af900ee2bcc33d83d3040e001c56d809b2aae0b9c35e8a0f15fe40645e3409b8136089216cc01b079a0f4c53782070dc63ec42f042b180360f3403b8af307a629bc1038b0105620b643718fb085b71ad402f42d9840e006c1e683d314de01dc5798b0105622be4300867b0f863d4463681dd05b214142a980490d0e353216cc01b079a01dc5798af9160219ec3e18c6d1ea209fc1e989a71ad2064c16c81b7056229bc103832502250b6630081ed11e623d445d804d25f615544688bc5103a1a5a158caf90f862bd42f08e1721ca2e7c636881d103606d446840778f2a006c1e683d314de3d4410383b50cfa014c0088af50bc201dc3e5805f0c4a194c07586931dfd01de7a8820700360f341e98a6f0cfa0ed4158826705b203ac085911f0bc22bd4008879515f201dc179924512650b6600d83cd1ea20f4c5378053076a0b6c04f82d8868b026c57f42db85623d44103826705b62932179cc9d16010b6e103801b079a047c00382db09062b6a16dcc79040d0ac600d83cd07a629bc1da82071ea20ebc15885910cfa00443ca810b223e01de30785e115ea1a4c03b42b180a60bec15a867d0bc22bd4008835d246a02849cf80eb0cae141434985c080373d4410383b515520f645348345155a05e416d82b105e62aac02983472aae0e84623801b193a2ae21d0c7e1186e09ecb588ba8868f0d140098c7f040e2ab416d817900220ed469b42f3868a2ab416d82f2868b3d441038aa907b229a473f930e864f07642f78a4c864b3d441038267021e19ac9dc91012aae30bc02f42f3956219ec10383b50c8a05e41798ab5061719147a88207076a0c2c61f865286173d4410383b518fe004caab841110fd0bce3228e1701d60ec497b844518fe315470542db956219140bc8f51040e091c1358c4705b62aac3e1850f0a0d0b6e7a8820704d6311c55483d914d219140bc801b15720b6c64e955685b71914009805f040e3d4455483d914d2014c5588011076a491407583ad091a0b6634990148563) (ReplayFast.packedGroup 6 0x3814960463d8d2a0ed46578053040e08144c581d51cb2394c567863d17c61aea31ec2070c1a1b4a2bbc69500a62f3431e85768da7010435dd50b06491ae60748caf040e0dbcb17895919aa1d0234dc35b159d19de0ba805e8ce718943388dcd0c9e3f1c92d901319c518ce1e881068c472ca41e98a728baf55e4b5483ac8ba727040694579881204622b7c17d0d6d156629684ee8a93188c319807c8a3b05ec33586b68a1b184432f876a89db11147fa447d87762a0204cc6e30d6d01c61ab807101311146663887e8857313c01b43ab8dd223321a9c17b08190cce33e85f1002d08261e78a8083a73a54104418383a6060a153c9f50f8d0a860f481e306010a3e55d8b8521ea261c54f423394ee01bc53940398af22a0a019c0c304862ac40198ab700724ed411987f90fde13b42cc9510846700e455b82c1068a2af4a81886f24462a9c20a883f05a244e201cc08905820d1455c8abb150e1f5c554833b046600e441e4233957a0d147708ab8807302241608aa5068a2ae455d8a870fae2af47a8803309a6030c3ca8aa913361e8c43b886d10de371436286c70856175c3e3803908a22aca044c3451572030c01984d305822aa44cd87a301121ecca87824704d62acc1038aa508fa2af443686c50d8e21bc41f842b088a1f1c01c839881130d1455c80c300660b04554899b0a562af40448c830f56081c5528269140e2a9c6ac883e81132aec01980c30a422aac2968aad0cea09fc1a28ab905822aa43d38ab3011231cc1da8207016a2a9a019c03306a506ee664883e80672acc55d82c11552090c3e4847d006606ec1478a872b0237142eb82a104660a9c4cd90f915790a9e2eb8a870a92434c199428f85822aa401981bb08fa090c55880c304fe0a9c552850d075630943ab80eb1ab20a3c553450d88fa0b045548abb13361e8c55686250cea2af43e48d6f10de1b14363842b00d21f9449e88ff1c4608e44f4877510cd0eae121931115610a9e1218ab101862aec135922307560f8c53486810cf22aac3398aac8377030c1608aa915760ed41038f5107b2387c53482a7208e23e2019c47d15760b0455480c300660ed41038f5104d602d45c38aa680670b0455482431562030c55e8c73154e06ec2838aad00660222283c7110eae141a0ddc2c11552030c1218ab1157a31cc553847d048e06ec3d98aad0e2214bc283cbc924ae005a23ec7fb157906ee04481bb0f46189455d82c115521f2469a857306360cce061879505822aa44cd87a310ee20b455e800512f10a8655d82c115521f246e2833b0486266c3c982930a8a15bc55e41bb85822aa44e88abc81131e8c3128abb05822aa43e4824301861e544cd8877157a35bc4e88c730ff6001436286c7154e15cc4bc80690dba2534044882d116a3a2c37d90f90ca642fc0dd879881132aec3e482c11552090c5588309011238144ff922d154900ce3d1862515760b0455487c90486030c3ca899b10ee0cec8b687cd052211f455b8abd066635bc3fd89dd18ea218c363883d0ae600cc22880b705422a9223ec2c11552090c3d187730667189455d87c913362af46b787fb13ba1b1c2b98dc50f161514199424384860d4a10ad1ad0429079e300867b18da11f477681e30a0d033e40e881b0f72079c4588937011a4c6c3ff8833019d141e45882159322349207bc67b0c0231b434d874a81872acc55b802515722af43fd8abb05822aa455a87b9292e266c3d18d6f175a1b0436286c7072a36e43c5886f0ba654ec21586dd0cde1f1c45a833309e608544fa8507114a219c07b80c3154a3664b068aac842b2aec55a8ab30f722adc0128ab9157a1feca4b8bad0f4635bc1ca8c23042a380c2458505155a1c4489743338f8e24e42b784f9001a141a0f5c6010cf6450441d884106661474286847d0dd622cc45d85590eda07ac86196668ab31d2c94c86c3148d14763008841066655048a0867b0aa6152c861921918da1d2c37586e70d86016a23ec6010e923e8c3b6446b81f6229a160d09d05820d4a1b7c0e91fea32ba1a9cab9068b009455b4313995e225423e834b04010b06558824395661e8c71f8abc84030ed48c180e882430f4c1d080071505047e13887aa81ff2bd4581866d002219e430c8a6f12b2014c2bf850100ee4be403e8201080a039c68f876703ae37f4090834d04860b0203bc9590a4a18642ba835327c633ba036caa90026081c7a883d314de047c00982071ea201b455483d314de01dc1da864501fe2bcc3f1805312b21a5430c926f0a3a3c7ca1485d525f251b20e1c2010c661d9a07fc01315520f4c5378077040e43d40368afd1ea203fc33a87c3105e1ccc1a28b07038621844a082f7050e0c3e38190ef1c2d070e33a87c319c2366490181c3050e2094a2287a481ff141491f89590ab22bd203bcaa907a629bc0368afd040e004c03b8af301fe1414287923f15e903fe55483d314de3d44103801301fe047e0df8af481ff0ed45548013040e2df47a890f507a601b457e807715e603fc1848b010f7e047c8668d990dc6070ca69830f160d03fe58087bf14de391457a8675023e43346cc836f002e03fc3808beb126503fe0e18a6f01fe22dc0268553062632643d28779048e33c49ce831910fa2c1a1b7c0eb0386173c07f88b7009a154c1898ca10f490c4e0e186e3103220744198b0708d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4484a9845c58fc21da43b380830c26448440b40e182ea31640d780e10b3a017a0b3c34700820ef44cd8caf01122afc1d183e7064e1fe413f8207092e2af43708ab10d220ed41038caf07ce01041de8089157e2af424b827f0ff20c9c1d1899b068e1b84558820502ce1bdc43d887d174a1b8c2228aa70ece171440b933722411bde924953110fa11148904167868e0f9c6578041077a022455f8821157a266c1d183270ff209fc103849710da21bc0cc820d10861fe46578041077a022455f83e7157a21bc20a886d0d7a081c24b827f064e0e8c4cd86e11562081440896bd0be61bdc16e8f7d00fa2a9c2df85c90fee2f5c34882d10c861d9c0718eb702cd1bde2d78199157a2afc4cd8497108e28ec4b18a0b0d9908361748a57068647e427b89150eea08343c946e18c0213ac42188211ade1b2c3648a5705d221ba36dd19b15d90eee00b834b000e21bc576841508e2131a0b6c04115760eec5408207040a001c4368aed0d7a05b460646d985aa1b5e0038aec8dab04343468c888da7171430e46bb86a20c14b2f42df8c021f543998abd1132210c19682de8d37166c16d463d888a1174263933715d9114639984508aef1fbc058454987f627f42a482da883f200436e42fb8a9203ce2cd80a98cbe0b6a020c0a9068e2b5455280e9040e0ed419387cf008203cc1f3841f064a15dc102863d088a131c1968ad70ff644c417d887910790bee56b87fb15aa1f3c4cf88430bfa0bec327837f06fa0dd421889f30f1a19bc0de81c110c2032c50b463d883e0c9443f86e315aa03cc1f3832715ae1fec20f96c30aee0c9402080e9154a081c058863d03621c0c1e0919b0d16372c56086630cca49b429782d51c9518f656a80f307ce107c1928aa501520d1c1938ad72262267c657827f040e125c43e882118b622c448988b50ff61f3c1a188430bfa1b742bec43110dd15de56a80f307ce107c192804101520d1c19387cf154a0f4c4cf8caf04fe081c1da8acb0aee2b5c43f87fb2b7244c475286f517f619ba2bbc4450c0219ec3e78497095235a463681dd032606dc263832d108621043ff87fd10422e62254c6f50de621e4420954121be11ce5ed8342883f2b5c3d18ad501e60f9c020832701d22a9410383b51c7e2b2c1028895099611d417d841f158103ce0798ad904fb009405840f381520d1c56a80e9076a01041038caf06ae2e6c565867b154a0f4c24b80f315ae001c56082bb08e609f40ba8c0c88e7081c24b8ad5154a0f4c07483b5008232bc1ab8b9b159602a41a3867b15ae0aec0ff827c85771ba436082e684fb0c9c56a80a9068e03a41da8041040e32bc1ab8b9b15962a940798ad7062619ec1e98ea5092e56e44cf91310dba23cc7fb9037057609f462843139c7602c215dc32715aa02a41a380e9076a01041038caf06ae2e6c5658aa501e62b5c0038ac10cf60f4c75284972b72267c89886dd11e63fdc81b866f123609f43a4887f0c9e17cc233885903821f7c5678e1701620f0420582cb05a201f4199859505b509f64cf8ad50dc61bd416d8bb50fce2b3a079c32715aa02a41a380e9076a01041038caf06ae2e6c565867b154a267c35e80f303ba40dc3a2874b0dea17cc56b913110da3a943fc8bb519562b3a079c32715aa02a41a380e9076a01041038caf06ae2e6c565867b154a0f4c4cf8497098e111456b8c5518b632fc00395b9226221b4752816f0782235c56087f9176a0c2466c8473159e4dac3ef87a880832b5455280e9195e081c20a827d0afa2b4c3ef8acf0c7a2b2c0798041064a2b5c8f3889718a21b8c841404181d2081c10283131c0a010430884a9057509f620a8ad5064e15dc657820706ae2b545528ad70c7a2b2c079889717be0b5413e463d95ae105455282070162001c438886f15821af436087f9266e16543fa805e8b8335ec3ab86ec8afb105417d83268aef0bec1f3455f82b21d543b442fb9c6e2b5a0d4d23711a102a617d81a9195e02a472996c281532b5407480a917fa081c2af81f905f60f9c0d48325195e327434d455f85f606a4b618ad501d202a46578e5317fa0f0400882070abe141432b86931e19157e56a80e9195e394c3f082fb0152014c1da86931cb2027c2e044418b361fba17dc207195e2b5407483b50fc61d040298357056e08845528d712626088c3a0805306ae1f8c15b82212852183c14a955115ae102c13ec007158108063f183570c1e21620d4cad501d232bc10383b503520d5c3f18741112608646568e8f14a2052c93141a995aa06a407441838306034a0d4c7a315aa02a456583e715ae1b046b78326815332bc0298ad5040e0ed410286950d7215dc0ad863d0c2602a456c88950402132c1a881a9266e1102054c87701522b5435c8caf04fa27b4b61427d995e014c34a83b5040e081456a85770c26056c2af82fb01ce01f2054ccaf040e0ed456a86b90aee18340298695131615f400b810d015214847ad827c815332bc02982070d2a2b542bb860d0d7215f400b86bb0fc209942bd84fd01511aee56a86b92d8515f613496c28aef03a435c8caf040e1a541da86bb064a15f42bb82692d8115de0298695131608142bb81d71af639622bbc69500a608140ad85772d86148634a820500a6394c1328521015239622bec69500a6262ca858acf0fc21c842be8dfd1c8d1aee07482070626) (ReplayFast.packedGroup 6 0x32bc044809d0196105409e8207076a0a542648dc711321f7c2de429584460d1c02083bd007a2ac433d8caf01122af40658415040e0ed4196835707ce22643ea86010996210c0ee886b0e9500f602083bd021a2a9c04e80cb082a32bc044813d040e0ed41028691052a131c1a5803d0b820f0201ec3b5040e32bc09e80cb082a081402083bd011202740868aa704460d1c14a912125f2131c1a58abf0cea00f41a980170c8a1a4404f8e5905560a6c3d68505200217bc74982da852b2afc22282d50eae2ab443f86e30df217d493c82da844701041de810d154e32bc04e80cb082a04f410383b500a61f8472983131562081434a8c4b052a39649ea840f04460acc1328521257613f42bd4313840e32bc09e8099013a080402083bd0fc2014c0868aa70e6601fc3498418852b014c7298695271a3962110c09d040e010409e83bd195e032c20a835701321f7c11085a31cfe371a110cecf10b108061008294821b010465783bd01122afc22e810d019610541da813d040e32bc1ab8b9b013a1f7c02083bd01122afc43f86e302f21a1c084410d80820da465783bd01122afc22e809d013204f41108ab11e2a2adc371810d155a48ec2fa86b728d61fc2086c6910eae198c332852d021a53e4936422187ce01041de8abd195e022455f899b1d7e13ec78a409d995e01041de8089157e2ad404e83e720120c9c1b78e20813b01041de8ab501620c9c6578041077a022455f80cb082a0ed409e820706ae2e6c558899b0132048c24b809d157a0aec8c8961d012a3a7c458822106250dbe1c7887c862721b429b86cb05da235a110c99b100e19bc0c28423154e05163f796d90b2a01f2065c041077a266c6578089157e051419380cb1562088455a882510462af48c8886f10e23a7c4038d068443032c1dd8327044232bc02083bd01122afc04c813d04fe081c189834708a20dbc1f3445180820ef40658caf040e04f404c83bb06261f9c2bb431381122afc558805300fe1a4c7298aad19462a9c1898419956e1fc43f782cb216601f42dd857e87eb39640eb81d5083201f425c808322410eee193814500820ef44cd8caf01122afc1dd87df156a208c55e83f501962ac21fac86f10e23a7c40386cb1769032e02083bd01960eee1938041077a0f9c71b8abc874735ec376436f892e2ac44cd8abd0ff61b82110c7b500820ef404c813d195e081c19383a30f9e1ee41ab8859068e2ad43078294828b01041de8221028a0c9c1d187cf0d720d1a189c46d05290c1607180d2844304f40a28691040e08146578041077a022455f8abd10f621f48f386e3088a1d9c1b785f307ce3a2c193414580820ef455e8041077a32bc0448abf174a2a9c04c887110f61af41ca86e30d6e182c058409d995e081c1ab8041077a04f413f8ab1028a19ec1a387e30e8201fc7e7885f1e320fc4110809d24da038ca9043038c0218fc2a642b7909e1d0a065c2071cfe0dba04cc09900820ef4103813d01962af41da87f910de105418981ff1cfe212a04cc13d019609f41038caf027a032c15b832501322d1c1da835702ce0104058880d1c7607fc073863d10fe1b8c374869729860b6a0cfc46308ca235a04cc2b7168e081c657813d01960d5c020809911260c9434380b1076a203471d81ff0c7a114204cc2b7168e081c657813d01962dc455d835700820ed40588025101a38ec19281ff170610e40cf863d24922bb443f906501310ade09e80cb056e04f41da8207195e032c55d835717362dc421c86d682131ea40848664856f38ec5b242a5804a2d920b3c0530fc635c418182b6827b0104074847d1575032e0588207195e032c1fa83050cda15f40b38b6b15760c9c3fc83b50b7e13c45b89433054a2d1c44c800710da21bc71f8aed0d7a105432191b50666198c332852f027a04341dd42a58cda0ed415245bf81960d7c0b38abb064e1fe45b88e490f2515663878dd6854b2dc410282a4860b15f41fa83250196059c58b8abb195e081c1da83050d0e2dac5a3860115762dc440894330b7e156400b800715da171616a905c8ab3028429785590cc50eee5b88abb0ff20eea2dfc09d021a19942acca2906650c16102868b10222dc4a1982a58eae1b4c1829531102e263c2df85c90ab2190c15280e2860b0d4418286d9098d15f60b383f5064a01041938abb01962ca45b587f916e2384475f8e4916d6468c1af87f90f262dc458b87f909ee44c445889cb0afa19ba29fc82106790e465b88b6b1396157c36286c70df2189491d8e11234619341c888b124961964337853f1401157e4368b7087eb059c3fc82070f4642741fa437f9c7e2daa0aed679049d032e0b383b5040e32bc065815d06fb2d1c3d18b6b064e38fc5b8415d80a6081444a86950d76275ca98855e819732bc0b38207076a032c2e29432819732bc020832702ce2d1c029853b15760d844e587f916e250cc3f08e531652032c433913110de56e4752862700d20df449e84f90f21032e5948b4706c2272c1da88610ee61dd4719913110da21bcadc8ea50f8e1af41bf8693115634cc35b80fb02ba032a0b3c123064e1fe40208207092e32bc1da83bd07ce022455f899b02ce2af495a8e53155a1714558801102f235bc43f86cb0d920e4423184651732194c43782ed10c22eb22e2ce5300a6081434a8c4b1cb24e340eb85c52492)) (q (ReplayFast.packedGroup 6 0x1d3c74f8c4f0f2a0c5422347d7866616ea3e5c6bd0d6d1f0e11a8fd9178a388a3d6cacb14ee25ac58f47a79f9229247c4836908ba26722ddc69b0b751e863318799989a0b6a3b6ca7f0cfe2d123b5cf15291639ac56f475f93be1e2a3aad603020d1d4624e8a9c8e9f2b4c7798ab88e733144673464b942e19ba109d10b23a2117478a8ba51f12300406580fb0c96084a0d5c7570d0635940d5465b8dd6196c3a2472d848e3c6a393c1650d551c7612a92708e3328b46de88668dcf08dc2128a3c81631b9c058460597561812387ccbf13f51b6622988670ee21b62016c16b0e5100ae0168029005649cc4cd470da09e266a384c7b519060ee2383c237149d1bee1b18417222633da37bc9871ea11b665e086d88ddb474436c46dba5b62aca36cd18d144d1b563ef88148d7758ac35b401d803a563a35ccb03079643d454081bf153d1a861ec81bf1ea11a7e32386628c7b191c33245278a4e3db431e46958d121ed45bd868b8a4e22a2326c7b518562dea252c4a5250e128a1e4c3c9046a44b412f87cc8c7f086c12c45a39162113c6788c230b4645e22acc6490ab118f66bd8b9c8c270d9467840cd8a4e2e740668d7a8bfb17f42db88428c1f04141c145cb846a3f8a2e0cd95002d16fe5238991107916f633580168b77005c0bd86b68b072d348568dc30f650fe6b5680168427277c433410586ca04120f5c01121462c7a0afc41706c628b44338cf7070a427c1fc862d0d42057c34f82131ac222bc46f8f2282770d8c4fa8a1f121e04ec3e341e38ee219ec0f5881d0c02160c0fc82a10e961d2436186dd0161033e3288513019e04f40f18c968107166404145a3884e26422c1c7fd1a3915f60f486c31a1115ee5fa8d650a4e324408b8d3119e61a6408a80551dd515de2ce80828ab344b41b9400b801613744fb445188a22bd2290c1750819130659f87cf1619124611789f4824f049c6cd447d81421a62231c5950c16017a228cc6f158d106655686f9182d0fd6555868114d10f6603683d91a4509ee1f1827a87cf120c0ed43cd879a01b21e0cf711cf10ef6075806e86df373443d86e9163d0c9e43286a88153165c0544325985e48ec58f42af9eb2190a156c2050d22160a13ec46f040a41ec3488fc50b060d5471395f8840f00ec87f907a82230e141c58d4102220d841148aa30aca2b620fcc7711036300a09ec1c5254902c637588b4813312442b88bec810713f4310407980be2f54207402180423c9c5eb80790b3d015e15682af0fc6015a020d2e502f900f6041827d195e081c0418357007a2aec04c813d076a2dc40208e311aba185c99b86d6808300f41038caf0132020c0fc80b106de2d745b883251576272c0208b47064e0254adc8ea510b63a7c45a83bba2621b721c8c59d0fdd0e3e6458e510a0a142445280b70b3a2e44277430196e2272c31d86e92b7202541268e9f0c9e0c021bed2bd0fdd0dbe1ab87df04160d2e3d481f71f0e2162105c7df259107e66578207010600f404c813d04021d047f7836e811307e436a4083807a020c5b98089027a32bc10383b50416081444a84b909820d2c2e5420b807a020c1be8b7282db1a4c03f8e530fc2014c10283f51895020e058838f0d7a020c371803d10ee04f46578089040e50cc7298b29198e1be462593d50d6d020e01e8b6b011232bc0418e530721020e01e8b7116d621dc09e8caf0112014c10383b50416081434a8c4b1cb207540eb838f0d7a58dc3b38613064e50cc3fd87e1010644840b6807c871f00f45b88b6b19620e3a1c8cc9d16b90e3e01e855e841700f45b88b6b10ee04f4657808900a6026410383b5168e1a4c19394330ff61f843908d3310da1af436084410d6e082c00b436f8fe22d921a3c59b05a90a6e2ca805e8113022414d8207007a026405887a316e22c5c5b5831316520d1c5a386c123390d1e8c48475112a2222189c4872312093a159ce5105661ddc45542b39ca21e843cf825713010a6e01e810d96e21b5c55d4089807a2dc45b580411576026409e8207064a02240868b6510322d741af832705361a2c2ac86d705571a2c8c483a285372c5c5b88b6b0ff62ca41c882230db5088634583a2821b0d7c192803d16e22dac0208abb064e1fec41d8b710ff62c5c4e585fd021a21bc21886dd1d7e21ec4dc887c821b47945b84089864a00f45b58041157604f41038b470112043437a86f304423afc45a4221840e026401e8abb16e20c945a38041027a0224086822116d62c5c30089cb05361b2c36486dd10060d7c41d429b807a2aec5b88b4716d6272c436880110060a5675286dc8447462466c87ef0b3616742ca82d5002e4cdc2e642218dea1ba43718b6b16ca032c3f7859b0b2a08846c58aed0c160b542e3422193961af436586c90d6e1b7430588030db504365b58b17168e18045b889cb1d4a1d1c364810d23ca1b72086cb6b013a2d1a065c8211a05027675f8e9f1a0621ea044cb4716e23a945a38b6b0246125c04486f50de63afc4684089968e2dac09184971d7e3a7c43d881f11a100f609e81230082081c24b8caf077a022455f8abd04460d1c01e8ab1013a2ab40bc822107ce35a4636887f0d96118c23291a311a1027602083bd021a2a9c103809d05aa088c1a3803d156219ec6578089157e2af404c813d0246125c15d8441156d027602083bd007a) (q (ReplayFast.packedGroup 6 0x455f879501ba2aa41e08f7101e212045e0875704420c2451340dd95722acc54387d100022a9455f899b157a1e5424b80dd10da21bc71986bd072a1b14363846d155625dc556868301be0b74176908101220ba41228793154e2adc1238d511a8613c49c18a6901c6190a06fc0df1475037624b8ab3150e00045528abf13362af40308807100a03744388119047a2ac450186e91d3e384c0c8864f0cf6185208ccab90ff2125c4cd8abd0f2a1ccc44b896f155625dc55687570232108c0c88195154e07341558a688233280c06fc03705c5037655c87f9092e2a1c552899b157a1e5435e886b072a1b04363846d0f8e2aac46e8977155a1d5c01b8a6901be0b8c15582c4806f1a0402580dc80032afc5598abd04e61fec6b786bd10de10540cc800104d600dc020953b156e39fc206840b02320b443eb4041957a1fec43787c9133600bc553910b008213ec8d485e110fd01060178aa722162af4210849704fe06643fd899b180e210c2c4820d155500de3e4899b157a282c3628aa7005e2aa46be8ffb17821b744b24001957a2acc1398d6f0ff621bc0cc87c9157e266c543845f00022aa4ac08d7d1b8a277440f866f180e1cdc01b4001957a266c5598abf04e62a1c22f8d6f0ff621bc0cc8415105e125c0008899047a2ac495b86c908de4dfc2058a3b02f605d419582dd156e01f40e982231c9602b42e4804080032af44cd8ab3150e117c6b787fb10de06643e4882f0e66000455587eb03e2019c835881f023907c66b781990ff61f240b88c070b6617f43c982891cbe153a000cabd1336117c3e487fb10de35bc399898b0ee61dd4430819911122ab48d18e7f0002019c08e4001a3461ccc24b8abd1ade066420a87fb0f92266c0b88c070b663e144218793065a0a249158a690cf200047e381f10271117e6b787fb10de06649298a0b1c7e1b1408e8a3b0cde0cde7fd8bc1116104763e482ed066e1e4c421811d0a8a3792139cab3157209cc3e88987150d09ce55c898708be2aa455c8abf157a1e5413992b7090212644378415156e39fc46c840c89332af43fc8061231211043059277002e563c4e08145072205aa240cab123162af41ca86e91c9a30bc438864f088e126c816427388be2ae455f8ab3157a12fc436886f082a54ec1398ab71cfe4174b6c835305f6005a139c199157a54ec5438aa91afa2ae44cd87950d8a001436e890709322aac4bb8aad0d061d5c0e4801704e612049c193b700422ada24cc8b9071a1e5429d8667155a189491d86f908aa12642d08f93189e19e402744bf8e662af455f8ab308be2aa46be8ab913361fe40308805134a110493b88d311fa21c4ab78415097d234e55e81852c820514469439f8c321f741cf49a595522ae455f879517821ad45558977155a1a0c3ab81c9002e0c248c48a2711a7113455346b58c321f745ee445f95722acc4c38a870fa22ae455f8abd08be2ac495b846f0d6a21bc7198415081a1e160ba88d3156d1ad655e87f900c2088c30583951349117e5438ab91566266c55e87950e66117c436886f0d7a06642368aab1e021ad44c5899d14d20fd43c287931aa213dc17488fc933b225c1f082050d2230e428687b1002d1e160cc82ed0f0a301c7f0498b83321e34a5882ed11f91ad655581990e66125c4cd8abd0d8a25dc55690b714d20fd40258e4101b911b63ee868f00764c5402a846d1c5214c61a7801688bf2ae444b8a87157a1e543fc806112de2aac780845f0c8a25dc1c8844124ee14c4698951103fa010c33586b503b5117e5558aad0d061d5c85b81c92a2229a41fa80170a0a012c22f94e281bb1b743e388f311ba0b2406e49778cea189491d8dcd1f8e480c18e844692df18643ee885492d30d848e88ebf12cb22d40658bf71d15257e2a6896492af49a42c380bb0dfe1aaa4a3c03d0b1218ca100ca3726fd059e0b38200927b29dc9198ae29277225c1028c391c8924ce2378aec82cf0d5c1f28166925b10bc437490f8f72219c8968367121d1f2e0c2863b086238ec32388710c161f2a487c0690cde254c452860709e614242a546698f7258744a091310a1e06cc3138629190e21941878bb5116228ac3348e97116e0f4c026490b8cf2000c52f44dda25a58748989191000e1be431d923b0cde2ed44fb88a509ba4a02409c6270c520f46034866f127a229427c890a83671ee4b0e89412262219c8968fc706c20d9c4f18bb50caa36a40d9823507a2204a47fc0332dc60d8c1128ae491f300945ac48f5804a2d9a470c6b711b305d4469ce3b0c15233e3b8894117691a2634486192c461dbc5188d7a8b1b225c1ab83df08f2015c133858d1ab92326552803d0d1218643228abf0e66191cb1781c31ee238ec60091d1028a37d21dfcad516e62dc44e594a7077e2c0a45ec00715d116b618a85ad151122be57a888d91962b1a444c6471739214621c8850910f1ebc56d488580c23b6a172c2e50999132e16a801703fa132a3f9c7f31599220e55d8f6715d911e60fe8479099d214616a84cc909f05d4aca484b8d1e15fa424cdeb108b45fc54d48418c020d843e484eb10863a844678a56906f0a2c38f481da03633c2408ce950bad1fd63f08d208d1b3a5460d40a3821e352472683331f610226087868d01123524051468d8d1a2e2a3f9d3ed1e291f9e55c8b4515a60044593836f0c4a) (ReplayFast.packedGroup 6 0x106c04882e9048a2bbc12382931a86012405e8b490dd23934617864f088a070c56b8715088e176c8ea86aa83874dfc3d983b30a0a41740e7936b09d102f65b687950e664be40358643163225dc3db4059832a273c3f2866f1222249c452843501760164200887d062e0af2021c001008602f4030880503860ee43e884c50efa265c5468fcf15221fe40b0800714362a545458445073e2ef20e1c805100e1e54003863b00561f9436e866f123223cc47481c30852286c66d8bc11196111422a86c1116a173c37e887b0bb6074c5448ceb03de048c80f83ed02ca175c35586251521074e11a8d410706187c43286aa8387201c402863b0f8e24e43f28919120e2a340068315029902f60218001139e0bcc5509409160a0b341f78bc1032e062408c80bd03d200fc37487470e8a193c33d848e83132c1493e81891ee5065e03285b50b6e16ac3c7927310c21dd43b991110d5223b405d88aa83132c1455082f30ff20b7493e916d048a2d9c22282471a861ecc93593b6817b2f044e780dd0232109c8838d4107061e3c05e8189031e21941b2832709461a9426b84550dfa327a08cc9cf149d03764e7803f1a15010e3fc80010f2a125c06e8043005604640308807100a001c31d85ad0dba05345448a8b0e2a462466c860b144e22d413a84450b9e2fdc37e8017032e2a543608fed0e8e19fc60a4197953a1e5406f8a8f12ee2a449c18d7b03fa4b1c0ed414d900e18ec40287e512320d043e38939120e1b7411a800d051a26f438a824910d622d44fa86fd13f5046601584970f2a502456b83610e2a046411e8b4900321ba42da85b7204227ea08ccad7186226f40ca82f10e2a0c545508b6d0ff21e5406f8a4f163216d42d8897716ce289c2918b2b29aa2a0c3ab82aa81bb1fe417983b90fa213143be8805132e3f3c06f8a9102c22a52021c38d092e1fe400087950056010c31d8061100e201400387e50f8e241c48c893112f224e400680dd152a1ba4617872518a5037654e80df01b9003611a8ff106820a3412f800d00061dd46a8843c81bb225c3ca8a8b151e11bc305918912ee1fbc9bf95f917a62a442c784b70bad010e015838d092e502402180dd047a2d2457786e9185e193c6d58cdf24660ff206ecaa116da1fe43ca80dd01be2c647808119149e0bac4bb8d512155046606c838b070e062c0c888650d4a073437c90aa81b3035406c8a830d223f1206fc8970fba11b430c903f25f1037644b8aa10ff216d42d885ab0f1e21844b786a316323c0437c8523215501ae3ee86191095010ea048aa116da00ac3fc85b7007e01ac11e8aef16ce293c66c860b23120bac3f795f9051a163c2c98247002e010c0a6406b807e16dc35e873308da2c6492c86d11a162584178860e807f065c0cc838a80031e5455e899b15662afc0008aa501ba09fc06f87fb1ade1af44378119007e125c6378ab72a761b8c16d86b70b7616542ce817502fa182c035807c807f04646b787fb10de066475f87c9007e1b843648e9f03e2259417689371c4504666b787fb10de066475f87c924a61b1408c86dd03e22f044b241199ade1b1475f87fb0f920bb41748bad107a2184431877323a22594459892913be24142c38ddb07320e7443c8f6a81bf03740008abf0232037c7b881d280ef1a3c30c87df00a601dc4ac857f0a0201f40e1840523fe37f20e9caa915722a94559899b03a62af206fcab90fbe09fc5528ab306ae037c3e78ab91556059c53487951bf22ac41ae8e9f1f9e2ab40bc8e151a52193c10dc5df088d037e24b8ab9154a2acc4cd8abd0f2a037c436886f0d7a066410d8ab10d923a7c0f882dd05da42043c68aa7156e218c0fb918d044601f451381750cee1114144c7ed2b29086e55e886f082a21b455c8ab313361e5439988971316218c55b91d1231a07dc513863500fa111474241199572037413f8001156604647b88aa9154a2afc4cd8abd0f2a12046be83c118de21f400286830dc6241c33280eb25420e6c18d821b04b5046606e87df04fe00045528abf15662af41ab811905121f3c555886d1bf20e52144c49713362af43ca886d072a1b14363889710de07c416e9081154e2adc139c1f710ba01f4106c611040621420f8c6dd1476240c1b4845d14924634484825a823303741ab84970fbe00045528abf1566266c55e87f9100a21642f992c915620e5437488711e2a1d1c0c88a0281bb00045528abf1566266c55e8a870fa203743fd8d6f08be21bc0cc81191afa37146378737180d046655e8d6f150e1fec437819913362afc22f8ebf0fa200fc39986c923523a7c11e88b3147624e417687d91c4500fe0cc87fb1316218c3ba91d112ca23ac486892312921b3403382bd0866117401f8f8881bb2acc0008aa5157e266c55e8ab901ba04645548f7103a735f4637887d18b6590437181d310da21bc35e953b0f0a1ada0e9c7950ff20184402866f12e620a4184918d1bea051434b85ba8233037455c8ab3150e1f440008aa5157e266c55e8795092e037c436886f0d7a10540cc8119047a2ac455386c91d3e28ec1768ff1156e289c22282231c7605d48ca867682332af4559886f082a1f444368ab913361e5439988971316218c55b91d1231a289c222845d154e088cb6c83531c760bec00b8203202d037e5528abd0f2a1fe40308223154e37d422e86ec81bb)))) (q (q (ReplayFast.packedGroup 6 0x189405b85db0e4d033603d8001226218ec0038043019a063c4e38aeb168a00bc36086e92b722b4c3f3864f0dba1c5472988b5162a19ec7f6418f819a1f7c1ab818f0f9e07347e784c1038638ca0e6c357130e1f7c1b78011064a21e40c687ad02ce2c320c7c357130e1f7c06691310c761e54015818f1f9e070c436886f1c665274362841515961b741b083150e2a2d0c45a8a0919923c3c2e78cc30591070e3fc834b00c1064e0308568831f0dbc008832510f2063408c8b1e831b38cc36087f9056d03368988007019a1ed43e7818d15d60d7c0178695031d063631d898706ae225c084886d10de1b1420a8df913561cd456286dd062a1c5445a85cf05aa133410192c91c762c4a066d1310c76001c3ca802b031a2bac5b1802f15a60c5438a8a27088a063c3ab8683032621b443786bd082a0334785905d081a0e8c15741938ff220148c486dd002e35ec45a86630cca1bf42969019258d063e3ca8b2712ee046458a8a1d07ca05b20c6c7df06ae225c084886d10de1b1420a8df90dba597c0c687570d06063c37186fd0dfe199445a8cb50612005a0c7c3570fbe21fc22292c91b5a008cb66826900e1063644b879510a604645928adf2db209ca08cc6250df237346278fc70c9e111a084c7df196501ee02180010232063c5828b6d03262cac03d87cf1f9e2c6203dc7df02122d246728c2f15ae11141358cc31b5a01ea084cbc10fbe1a0c3ab8989019a073c58c86e30dfa04243328a8301d61a04686818d038622d42f4870b203e02dc114841704ca2d9c6a18aee83870c2418a8017022e2b5a0c6c4250319064e31286f9247611147b9826b17120ecc28290a8831f2db4021818f0f9e2c646fc81c2831f2db4021898715ae000418a871506c204643ef89cf0f2a064c5a486e9185e393478a844529aa07345958cc31b5a02dc1468b190cf63e8c17182c50d861d140c8818f07090b8e5b687df1b5a1e5411b913d088e105466485cf0593173400b42c58bd2211c33788b511de285c2ed81650f1a08bc39f428d83862db20e6cc2f0dd2189433893c312ee313c005c00b0ce5064e1b08b6d0416064c97c880f16cd064e5b688970e660d5c3ef87951bf22c644bb8b2b0f6e1d5c4c48de70c8603541c291ff082a005c6bd8cb50cc904660218001039a046444e8b490dd22c143fc8b6d0fbe21541468c2f0be6064c2228f731e42387c1f18a8282332c145b681190f9e2c640668b2b0df2073a08cc733160a2db43ef879517820a340c982c516561edc0668b19039e1b8c33181090cca141454180eb0d02343408c85b50b62152a0e7cc6f039d064e2db8192858b189437c89fa851b1b9c0e7c98715ad064e5828b6d0232109c0c984a3130e3dca0e6cb6d0ff2261c56b820b16921ba41b08357092e1f7c4e788591e2a17cc0e18b190cf63e8c3a180190d861c1a0e1cb49130e2b5c0b38a831332070a021c00100862d545ab81cf039a08c65d08afa83a7018c11883351ace0e2c253836703de4c0c06d41cd96a22d540e684c503a608867198b3e83a7074c5aa41cd892e2a5c5a88b5513761e54003886d15ca1af436086c50d8e2cfc437846d082a10bc58787e50dba246447982c912ee2c843ab822114f2012c0e6838121f5088644b8205202e08820e7cb5116aa26ec3ca87f900c2073c3da84c51f9e092406f861915f60b1414685b719b50b1642c8afb152e0b74118835919ea4624572428d8c763072124cb210df218945aa8b3f00221b0438741cf96a22d5403087f9152e26ec0038ae50c1618ec3f887ef039e2bec9fb8cdb14361af436086c5088a2cfc60e92a904620cd41cf89c105260e2c8678643026233120e7cb5500c21fe45a8800715ca1fbc2c087f10c765b64305918913761e540e78b3f0d821ba4726824d185e21c435383ff0c9e307420a81bd0c4a111c2d2937f1642173c2cf82c72705073e3fc8b510f2a4be406f8897161e25dc59086830eae35ec95c8016808700040218b7513a62a8c16c82350c7644c48e787e50f8e246449c81cf174245fc43687931c66388c87d88630d7a13c45a5804b24d207c654280d52919073e5ba8aa32262274c8e7863b0f8e08d40e78b0708521cf466d910707061b043c78105169613cc3478b1a839f2dd45518b6916de1fe43f78581239e44c44e9863b0dba22e43f289190cde08d424b90fb01222c6c0278fcf01be1c2c5968b4b142e0582048d1cf226218ec42388ef0f8e001c11a9259009604140019269070627d44359110808700040218091039e0ee43e884c503e2074c122cba11519063616e823713aa4be489d80d5031a1e420f8ce331529074e8f8846c839f1e5443686bd0d82001c5d0886f082a02f454a8a8b151a2a7454d8795112e11b4547897715221a0c3ab8021029e198c33287650a5a15b430b85030c85053e44b96531af502f643686c722c21b1489887c712721f9448c89070cde1b745d0823522fe00347f88861142e1c5461888b501761bf48ec887a8123010c0008795139e2db41798aa1281220e43c9886110c62d9c3ba877309e249a489e80d5082a06540e78091160a0b3436c84b12db22b5c33787c7114a24e406b8e23150614ec4bb8f01165602f40a78d630a5e3adc34c409181aa2a8424b809100b1073e2d985a709ee1a8c58c86f903873f3c5954091882a0bcc550879505ba) (ReplayFast.packedGroup 6 0x31540b3876a81b300040148043004609fc5b68b49130e2b5c07080d91f9e2c643e783151d3e1e54175845d1492316c484897a81b300a4021800100462db44c38ad716923a7c3fc879503fe036457741ff862a117451340e1930e2b5c3ef801128023c54577807916ce01ee111880d1c764cdc34b81ff01c101e65958ad7150609745f48e148047008c10585f5000e2bac0178ad306c2463438a91310e66271c0038aeb039a21b443781710b4a10543ca8b63144e088c22296bd102e392c03c82f902fa16743fb40238416261c08480ff1bf2008c3e78b09158a0d8444b83570fbe21bc39a841514c229c45e18445099a0d4c58982031c764352011c5f51bf20d5c3ef8733092e1e54436800722c244c4437807b082a262c0b8886110c616cc3c9822900e2091c134802304560c5432786ad15a21b8c2dd4023958e0e642228022845745847e38c4f144e22d4497968d0ebd082e5b689871bf22b5c10587f9062a1c5407f8b190f9e2b5c1b087df139e09fc3ca8b2b0cea08ac1238c2300e2096c1148903120e49641c388a7011e1c0481e422b95ae09742768398808700a4000804316aa2d4454b8265047a2b940e6822b098a1f6c7e78b3f16aa26ec59093ed002234a4437842f086221b432786c9059219bc4238a5f0c52237c4d080db146631c42ef81250cad08ae5aa8b51039a2cfc24b886d0d7a1b24365886f085e08ac178c317169d08ae4dd884711be1f9448c866f167e2c849f680110c9e0d041648a5f0c5208ac4d080db21f604c46388d5114650b267e38c4f2d71099654b8b5513761ccc2fa889708da2c3c0038ae5039a21b44378415085e10c40b88c070b66148c53c82052106143480b85bc839b1fe411180608087125c01480010f2a010c0e683b916da271cab38a9d168a08d489882c51d4a3fc45b1866f0fca1f1c4b9891912721c9487d82230ff23f64711854705910736021823d0052000413282f1039a0c6c1588fcf09890ac64369161226221bc7e782c508620ac447e87c7046a19ec49c8e2286373f3c26281cd10da1af44378431085e125c3ca802b058a1f9433788fd12f20c6c3c68863142e1c941c380d711ae0c247f8826d0fae2a6a18dc23523862a6c18bc2230fae203471d847105a2213a17dd6f51c450bc611e802905d72bbc5b382e9844638ec34b82e3ad6a1f5a15bc9cf092e0d840828ad7122e48cc541804b1aa20bac87d4265808608f424b802900021e54008826522620adc436886f033201cc3e7802b058a05c433787e5011a25cc48c8a91046a43ec7f887250593012c46b42c5ab72473c54a408d8f9e21bc4368199226205c433787c70dde42fc082808d0f1a170c1c3408d9a52315418e822f14be11247e389f280e70044437886d033244c403987d1132e2a4454a808d2b7219bc49f82c50f2221843b9925a858b08bc3bf837914be219a039c01110de21b40cc9131005601cc5488235239e335c711407390de21b40cc9131011a1e4c7ec878b045e0de454a88610ee656e462a8d291f8e01cc18e89f2811b06642d981710f8e1bbc49c8fbf01190ade0089131092e1e543fc8061100a088c5718adf28b255645458ccd1c2634a432787d10fca1f1c483891912f224e487d87251052003446b8c71026230c2132c043002208f401487951656500443d864f04ca20e44308fc7051b313c223427395420bcc3ca826510721f0c4308773126a24fc92d426595de1fe406cc22316cd010e01480010bea036444b846d0086191c34186630cca09263b290830ed214b430b82030a0616a432140d980521ccc00083b916da271cab38a9d046a44c48e780d916c5055601f88fc808717d423684c50086001c0e6886d2262001c01588970e660554437841502e2169427b91cf25122a2cb6c807d040605d428680e1202e4dfc1f584ca839b1fe4030822304d905568988007151e2c4c56e8235239e0366758822311fa35ca021c02b0bea11b47808aa128122cac58c92590cea010c0aa8a830072354438580d918463f6489e88ab09ee0ba43e34155912e17d4102899d2106143456b86e30cd626f478a8017082a405c57740d99aa20bac0aa8a4e8087010c56b89bd032a30c2021c5f5133a03645418d4100962f82014c001008600a45aa8b57039a2bec1248c9b167d09265a880ff16a22c8437c81cf930e50ba0e6c04300522d443ef8b5716aa1e541ab81cd167e1ba41248c2b161e19ec0c641cd839a03fc59041cd912e2d540848987159a1be4437841514c225ac53c4029808600a45b7816d808a2da2066c3e500fe312c029816d0e42042c2ea801680f7225c43784151bf22984429402980f6010c0008007019a07343ef8029113a146c45f87f9130e21542f981cf1f9e0df20e7c36f00220c9443c8a292d550736898863b138e2bac58084291742286c5e094350ff2201422284552616462436e8e1f116a09ac1f185cf0dfa0ecc00b887b022e177c5938a1d1d2500a601480ff8d061f7c4c487a9199236b49b58d7b258e1992014c007039a1f3c01489ab130e063a014c98701fe00a44d383b7133d07360038795005603fc4c3818f12ee22ba0c7caf311962b1207fc7df226218ec3ca86190d1e15d40c78ba115ea03fc08c418f8f2a018440289870fca211c4bc88ef031e1b8c37c888d21d5063e43d864f1c36114480c8f031052)) (q (ReplayFast.packedGroup 6 0x180c7118e8b108608d429f402980460e94929853b00021e544e78b55154250240148ffb06762f044598293116222d445d8905009e1c2c4ef844f10ca0d841e4402996aa008c1d280011542502441784e10d1e00a441c8fd9227a218443187750ee613c493480d5032a190c35e92f905ba10d402c89210b4e23a48884029939e14ec39987fd0ffe006406e886310ca0d840d2878f15ae135c293812f0d45008e000802900462dd45b78045169601c458d80071d4a2bc40b68b7516ae44c43e789d316de2a8c5b48235239e49643f287c7020a24641c18429160e43ec03d960880e3008c5b7853b02da008c0228b4b13a62d5c5b78b750052000455182d9288608d48988ea5239e1f1c49c8e23039a067a022c02313a62d5c5b78b750052000439985f500e22c6c3e7800722622bc45b4806b008a1fe45518d0f10dd01c6014802316de2dd403880451bf201dc0308c7480e300a42fa802316de2dd4000846d160e03645d0402380520004011807101ca2d545a88afb27ee069c59f81cf10de336c3fc806102ae062457241cfa7da073a0d3cb5527ee00042fa886f0ff2069c03040e580e2008c014800101ca2db44e38b01085207dc5a288710d7a055c4fc886f14362bac56987f900c21114135844123120ecc3eb855d0b7507de5b6800100462c0421480290bea001c437943515d61fe4035418f88821bc20bac51d06b503960388023005200043ef81f703fe22740728175110a261c10587f91c761a5c0c785e50fad063e008870d031e08acadc8ba1011a2bd2105c37d10a905d6000898714aa1c34003888681cb3f3c003820b110a03943fc8e3b10de1a5c33b8175082a57d2072c5771cba05143058cd90d2e1adc072855d01a508ae57c8acb08a6286a105d559130e386a0ffc7df000217d41058077110a01ac07f8e3b07f619da03bc5f50a3a1f7c03b868f0c3207fc32f801704d20d3442c898705863344b66420b8fbe54ec105822b130e295407f8c350a9108ae030886e841701dc3478619130e295461a81ff8bea1aec3b341f780e21f7c0118001160a261c3d5908d15ad076e0bd81170cfa120c6f181da835f2c1457794c706c6105c6d08f81055228441888bb71226389419f4071804600a4000807116aa2d4457d8ba116aa06bc0cfc89d033d06be5aa80610ff217d40d3c06b02cf001c5724071804600a4000807107722db44e39567153a2c0411a8429174221c43fc8061100e201435e803f23121cf489d83831fe223f43e387d70cda1e3c0828a2f1f7e2c9a038c023005200043ca8071113a059c0cf81a71f9e131407082b110da21bc36486cb085210bc8b08a8d0cde08d47f8917f12e6285c392870b11ad069e0088073174221b44d38af515f21b24046419f8ff201843f887ef033e1f7495e8c091029067e3f8863510ae0c7c1ac41678052008c038823d00020bcca048aef02ce067c89e8b67082a062471d869702ea2ee43eb419f80e208f457787f916ce06268c481450d2e1f5a0b3c029004601c45a48b0523161e540088b2b280221ec32781671072218414641678002008c0148071113a08f45778011165650040b38b190c9e21ec5a48b052316273c3ca8189088e12b42db8fec82cf2d2462a8445160a2a84179853b02ce1fe441c87c310c210ac49a41678fba215cb7e96ce823f0b3458240718e66000403880d901c21f4412240e190da45845d0913110de1abc54640d98bea1fe4030806b034d01c62fa800105e62a84a048b05059a01c441c913d0f26218c5b3841509e249a403580d51c76190c0ba81af0ea61ada038cb0500020b342fa87f916ce01ae2208391231233642de856e80871f7434786190aea01ac3218055023e038a011c0290002010c0118b5516a21f7c1ab807101b23f3c0e1919b15ca21b435e82f081b32d440388b3f130e2b345aa89bb092e1e5459093ed00221fcc69480e110de3a7c709842f10da315418a84470d92067c2ef914a80e303fc6fc8b550212225c39989872dc62b341ab87df13762c84437919b082a10bc572965f10da29e4b7c817101ea11142d2839d06a6133412390d504060c340384023808600a4000802301b2059c5a281f703fe1e54003886d15d61af40178ad31d3e0c545138b63088a1f5c16891a083ff1fe4030800704462baa0fbcb45138e125c1458011164e34a40038e13226256e4575887f0c9e19bc0178ad31d3e067c45885df1c29059e01187df06ae059c7e781c303ee3f3c32289870fbe44c443695b91d4a1af40ff8361181e19bc6618dad016e285c43388d509b21e2c3e78735062e2c4a0ffc86d0d7a1ab418b8ad083ef21b435e949d062e2d0a0b3c9870046125c008870d000e44c4070886d10de1af421881f72b7219bc0b381ff1d3e0c5446b88b10de6316c43d84450bbe452c56f8b250446203471d867702ea0a220ffcac7011a2b120b3c011000e03844378431130e1c34337841504fe125c29d8167004e07fc74f831511ae22c43798c5b10f611142ef914b15be2c9411185211c7507fe5fe8a6b10fe193c83189f283ef008c008800701c221bc4369131130e1c3424b879515962c7c0b883150b6607dc2608b0d1316477c43085050a6a08aa0fbc98715960d843ef816714ee03d472b40e18022261c1ab87df0ff201840e681f7088221645718adf2ab237d4560861b1a52) (q (ReplayFast.packedGroup 6 0xfe2033c27f2352273c24b8b7715ae0d8475f91d1011e226c483891911de1e9c57780d910860d0c0318067108103663fc822280f319ec8d489cf0dde31545cf899518da193c85f9237011e22c4459891913220414421895d093e0d0a03bcb490fc2394c2bb8b2b2802337c62a84450b123dcc03c94d504461a4c02983e520320684699856e809b008c5aa8029169246a4005882f075e273c000823d15425024a2f804d16321fac7e1867b1f0a01dc59580390f52141496c855301b22c1419d856b23160a84253842700b503667c289cf092e48cc56b836123a226f461888b5032a1b7400c907c80732c64550803917d217b203bc67b2352273c3778b9f132a31b491b889b1162258c4c890730d9d0136011882f28be002c5b3804d165635945fa83330cc20ca482e404d8046002c5aa8b670aee14ec417945f28122a84014823d1692000433886ef18aa40641398151088a2c149db82470f9900a6011800b16ce20bc000802900ee14ec06c91a3009903662fa873316561edc323863d05b61adc2ca90cf055e16443ce404d8a7609fc2fa8b5516ce20bc1d787950c8a01345828ffb1c1e023c4838911019a14740c787f91bee024c56b826b0f6640043fb857900bd013633a86450a7609fc3998b5516ce20bc1d789cf0f2a036456b83611d7e4744109808f116a22c45778907116e088c3fc8df71a2203d407d804d13be2eb41178d1b114d03662fa826b0e721b8c16d90010f6501de014800b0bea008c0008b1911122cac8d18077160a3fec707808f122205d4066cb0515de531c37d40778fc222242fa8589019a527c0ba94d48053002c2fa873300462d5441783af139e0004550940928be14745b3818f0ff220e47ec913d00522184431866d0f6e1a443479269189e2a0c58c819501ae13dc08e864a80532a845aa88391fb2218c2788d9324d1002e01180010f2a00a403b80d9034e26ec59f86c10dd235a45878e5316420dbc410881f1416002a0d3cba30f921fec6b7819f0d821b1c4db8af923ca527436e802f12d22b2a06cc3a524a6067c31d91e5034e1fec8b08e3f01b219bc0728a94834f067c4dd8b3f0dba1b043748e4d1c66032c41995f681b338fc02240778052008c4178001139e2d541d78b491c9a494c374882116ce01dc13f80d9163235a463681e70d861afc91b8b051162264439c884115ad03663ca853b0b12394c56b8b2b1946002a03bcb490dd2273c4178795047a2a84a2f901900ee2c646b48fc318da079c361923711a201c4676407796921e5429d800b165635945fa857b03ae11f43b1400b985e1ba4312800b278500a601180010052494c06c80070c7647940cf807713762c3c572866f169e069c59081cf066e2bea0e7c683105e04f203bc07704fe008c417802906be03640cf800123ca18ec00392530e662e8c3fd804522c221bc03886dd082a24541a1883d019606c438a86ff10fe11140e78adb15fe2bd45618f0f0eae2f2c16884a0839f040c0d5868316ee04f456041ab95be00bc563410395d200bc568407781b2008c417802906be00043f580771746040a03bc023105e00a43f580d9033e00048f2863b24a626ec587866f034e2c8434188a900ee2b34b718ebf23a222c20d3c6250df219d432782c8833f20040c4c6c510d9040e8f2863b000e494c39987fb1ade01148b086c50dba19bc48a807101ca0d0c548883d0d0622a406580770e2a2a22072c43f22c208d48bf8ff124b221844318a1712ae22c2038c6f90cea42fc03840d9804600a4929873300022d5458c80d901ca2c142b58ffb178222cc45a88e503122cac3db810308a631bc6168dd482072cac4e78ad704d6411c54186810f66040c28292d90db9062631286f90cea48ec3288f730a0a5212072c023105e00a458c8b6701b22d5492987330002037459587b716ee2b5c072813d15dd05b66bd8662827b1d5c785813d0da60b5482e81a1131e005a09ec75723120aac3f88d7b03560b2c167412f931233246bd80170cca4b1c16993d681cb11744ad887e81bb125c4e786f90cea48ec85f924b088a01c407583ef1886535206cc02916322d54011882f06be494c39980010f2a1fac2708aa12812517c92c8b6701b20f545828123067615ac7fd8bc106721f3423f88b30ffa114c482800304bd03664e78733092e01c459587b70eae262445482d500ee2b5c4de8415081a102c725817705a24daa03bc1c905c101c631286f90cea373491d912d027a193c92580cb08d624ba014c7330046000429d868f00521f8403b804500e21a2c9fb8afb1376008c0008b210df218ec8f2886f2346107c2d040718002008c399853b00ee011401487e10d1e033453c8589159a1a2c0388b20808b1f24022407780521f84347807701b21a2c59540d9a47616247b9407780521f840668a830b122b5c0388f25165501c637c896a80b327d443340298a761ccc011882f00020e942709253005218ec8f28045152e0164a18808115f64fdc6b586c51ff65ae202ccae51376479431d92530a761ccc5a7805910da21bc36284150dba2544301883b1086032c19687150dfe2b3443f846f0a4e48ac0e08b2107d2492a02cc9bb105e1fe440091890cde1b744a886031f0a22c40d88715002e2b347bc860b0b1e57e2022d1e50c76494c5d187fb1ade458436287e50dba1f1c48c89511272) (ReplayFast.packedGroup 6 0x1f2441787a30ff21ff43ff87ef0fe2160415c805d2c42309c7a288a116322b5c24b8fc30cf60d8403988610c5603dc03b813b06262bba03bc22f002a000c10f8131048e17ea039c3610cf644b443387730f06441c3c08c310032152c0ca8827143e177436e8a23080101763fc87ef0b022d243d18b2b19be01cc31286e527861e0c28288670f6633cc1b0826b0c1100e601480230f9200ac417800100661e8c550940916ce01dc41c8fd910c2218c93480d500f23d1456b80a71e021fac01c87ab19861a1c02e816904de59e4631819b0305029e5fa872d17c901e65a4882f0f2a2cac66f86e5278615cc5e285050a321ea429d87ea80ef00cc5b39409105e1e8c3fc87ef0fe216040398f45058e1eac5f287ea80e72d243e48b2b19be189437293c3225a1a8c35586c32046264450b9687114900a6011882f000200cc0148b67213a2c14033807300ee30942838f4501d653a490940779632141401987a31656400431286750fee3a4432a82b90dc603ac447844500ee2bbc9168d5917ae1024a4f852b060901de1b18c1880e742743f0858903762b5c2228ec880cf1ecca87824704d620fc0538ad6805320bc0198aa128122d9c84e8b05023e1f3412387b30f561fac2928d5920ba20fa011c0010f46008c033802900e62d14719835f168a271c3d188050efa19340b08b2680e701cc000402980ce00a4011800100661e8c00391310c7601cc0158aeb168a1b047198cdb02de1fe44028b0123121fbc3378487005e160447486e3049e2b4c3538031164e004432d807680cf000401180330f46001c0338b6315d64274580850708522e8459391070ff218948c488671c0a0d84b48402980460004014807900e60ee203cc0290046000401987a3000e44c431d802b00e62a745758b45239e1b047198b630cde21c466d87f911d2105458087ef2312336430584870b023204371824f0ec61a9c5938011036201de811816480e71e8c0128061117e38cc4ec949c8053000401483b9098a427416b402980460004019800700522e84033909d1601019e012849515d100a63fc8061004a427454e8aeb160246243f882350c161cf4520883f080632042724023800223d45b6400b883a3f6a000c7950002008c0058b7516ae2e8c3e487fb1ade2c1c00391e510de2bc421880290b5e16cc8e794b11d16210c3c98aa310c60c44108802f067a2b6448983991a22246c0e0846880532dd40038af123ca274c3e4882f026635bc35e8ba3160e1fec3ca866f00522a8c0178ad9009b0d840268d01107901363f289791d42295c733882c8053274c11a8fd922fe13c44318a1724d21c2c0f8400b804620bc000800b0052013413f806700e601dc4dd8b3f01b21ed41a48c2b00f200445908d291062384c384886d23ca0f0c36486dd0139036659f89bb000e47947528ae5235203845878601118203644368ba11a4a1b2452b40778002008c0058029009a019c13f8ba30f921fec6b780070eb24794437843100ee03d4adc86e10fca1b7456e8af3123200bc1a18ac510861cdc04e40f5a3ca1fec3e48ba304fe527457c8c07005e3a2c4218acb1042207c1a1871517b501de3fd886f086247943e48ba304fe14ec3f08e53002201dcadc87e50f8e1b74337891912720d0c7118843107a08bc39b80cb10fe027464181c1158e297c32940778ff6262c6038b1f10c23a2c42191a31f8e20842394073969e20bca13827f17461f246b780730d921b2c003875923ca1f9436e89190686210c57f8737013a040a033c04d0052002c011800101ea019c1a481670bea05d2033c0f5137601dc00585f50e66013413f80290046000400391e515ca14740c787f910da2e844378afb086200bc6038acd2dc620ec033884281eb002c03b8733009a09fc0148023105e00045d187c90ff635bc3ac91e510de262c2188171180e16942d98e8b10861e4c410881f065a0d0c1148a15122616742cd88b1142e06c438a80b7002e5664502953b08ee1ab203bc0010046002c014804d0e662d3c039c82f284e09fc5d187c91ade001c3ac91e5286a262c0b888630b5e2bfc74588430206019e410881f068647445ed404d8052002c011882f00020e9427091e5009a01dc0398a97167e2b9475291a901c22c3c3008f8501b221b436480672d7103663fc880101b1038659f857700f2193c43f9019088a05f4206841510e221bc36487f901b35ae40d8818e80f31b8c6b293ec80e701dc0268001004600a41d291e5105e13840058ba30ff635bc162916110de1af40b884310f8e1b7449c807305f619ec37084eb0e62032c37a811280e70b143ca853b1c4601cc11a91c30fae5ad45464077809a00040118029074a47944179427168605bc3ac8ea50d921f1c49c8b4f23523a948f28a9b046a3fc471196bb00cf180433d86f52c690136014800b0046000439985f5009a1ccc8f2882f09c201dc4dd8ae50a3a063c3fc8ba110da21bc57d81710b4a019a03bc733074a479441784e10ff635bc8b080e110de05c42d291cf1516088c033ca15102e166c16a95f2809b0e948f2882f284e50d40b7875902e216cc99c40298016008c41780010f2a273c5aa83af16ce00a45a491a9009a09fc03b8b191f8601e45958067160a3fec8c5808f1162241c48880cd01b22b5c7b98361230e085443e88351bed036613581db1d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x46443b889412256001cb64913118221ccc05e85f500e619b4758807880e708d482f84f10ee245fc3fc864301aa30c41c596c3082a182c9bf406ba2622d6c54c87fb1ade08d48e7803f11fa19bc92980e500890166000913126563044003805900e601ac07a8a8b151a1f2c2148a11119d03d63419131000e08d46af873d0ff22b6c3e588cf03621c54561807599b24624250406ba3221dc44a08d77105e44c43998075046a01ac33686911d62233c03c8af503be29ca03cc7710cd2204c0d94075a2622a445468e0f19b62ed44588dd31aa501ae00382351abe1cf43fc8adb15ea02f42fa806a80e72bf454c832f19b50166898932b18221ccc44b807900e61dc44a0919101ea01d43f490d50ff238ec4368bd910de061447e822f06f201643e340f58d0644c40d881fd0e262ed43b4863b0be901ce03c8497105e4cac608800715322b9c11a8ff100e602462fa82e280f320bc9958c11000e1ccc03c8771128202445458a91017a01dc54780d98cea19a2048d32b182201e48c887711282225c24b882f000e08d46af87f901fa2b7c06c87e91612496404885f501e9024611a91310c7619bc36e843f122a161c04890fa81b308d482f91912262001c29d80d90c76233c33787c70dfe24fc49c887f049634ac0de89f50d5503f66af87f9112e4cac6088007017a17d406c87e904da03d628e860b0d6e215c32f853081b301dc13640bd8ee21894433836709b901e624b882f2262001c54c8ae7164608d48e78ff100e601dc588832324b23ac404686dd0f8e1fe448a88dd020a33641c8834124d202dc6a880da80e7053405e403780ce002c000932b256a266c55f9497156a2a1c8c88d4f2c3a01cc5538079155a1a0c01b8aa901b20384078c5f50c8e1e82070c9b11c5e19ba06ccaa9157e2504b0e8a871a9e266c0538aa51ee203c4abb8c6f2c82232437f8a58814f1a0c0e481e507f100de3418001156a225c02e80370fd2158c28289a9266e053c3314079954e2afc4a0961d150e353c4cd80791552383c5da8185085a590471d8871088a1af4363860b08c6451403e4079954e25044178a8713361ccc44b80791e022aac07e850f0cea2a94187827d07ee29a203ccaa7133601dc91d862510ce01e455285631c220db41b589e280f3111444b8497071a081c4978a690cf20c1a03bc8970bea147490881870cbe28c400b407380162afc000949726562ad44a0961d150e353c8c8899b256a019c1f794fb154a01cc01b8aa92a7653942268a112c82296201bca8713361ccc0008497112e01d43f48f01155626a485b8a69006e061471d817f00f901d644b805c80e70fbc0058001156a2a1c9958abf1a9e4644a4b899b256a1ccc5568073155255bca9d8419089a363447e4073950e53ec55289412c3a20bc399807320be13c403a8f011556143c33a90a3061e17d41fb899d14d101d644b8a8729f62a944cd868f00ee29a402a86791b4a141474989f10bea1b8c9084073a9f62a944a0961d1a9e20bc399822d00e62aac28786751c060c3c1418a2a80e7225cb0e9191133601d4433807714d219e494d8073176a1e24211886e80ef225cb1792e9040d01d631286270c5217d44539211130630d2039c86506e23f1c4f188a3116a3a4c4a68075114d019e0058001156e0184424405d8d124d0430c87170d110136b17803b040e4be474a880f06aa5692015c7710aa258540d2400b80022d7c3b88b7528122a8455e89cf265620e482f8d7712822d9c0058b6d1b6a27848768c0b1c4236cc43d84d5038a11642d1892e80172d7c550940920be16d43b889411aee1fe455e8733105e002c577802b160a01347078bc1165617d4323860b0d6d013645189711016109419a92a913aa074c098829280572af45508b5f2812417c2da882f00162bbc3fc89cf092e00641b08ad708de00ac34181c919b200e682e84a0805721945af877112822a8482f89cf165600acaf38b192502252a015cb2b06c22b5c44b84f1139e14ec3478207034a015454184d309aa369433c8e930a723c7c2fa869a8017273c0058fcd149d00a65778497139e0adc0cb801880471f7430c846d01be0bfc97c40018046000401480250f462d540158b3f0d8200cc438886d000e4fdc3fc8f7915ca121c8c485810dc6093c3518625164100ae0118b55000200cc014909d27ee00ac5aa909d27ee00940198795000e21bc57287f91ef201742839189200220fc3d98583088a091c56696e3073100ae57d802516a22d5454b800715ca21bc7ce87f9088a462441f4029969e008e00080330f4621dc3ca8023105e1f24015802917461fec6b7819f000e479471f863b10de1af43e3866f082a24e401c8af9293a2d0c24384751c96019c13f802f009a2b2a033ca95046a45fc7ec8e23142e13c429d870b016e3ca43f58a770f56330c2468a5304e900e633787c910ee1e5484e8adb0a0e00e45468067009a2b0a033c26b016a0f8c52e405d8fc20d6c24481ba807308d48bf8fd910c6285c27892690e160354a468a6e8053008c3e4802b105e000401987a300522d2401c827f16ce01740339621184e3d144508b1915ae125c33d836100e6141429792d9266a210444786c3147101ce3d9950f048e093c744406784fe2d2441787a31656337c37293c30a0a1ecc679806704d62c6430484971f462e7c420405d9692) (ReplayFast.packedGroup 6 0x16742cd8a1705aa3c3c05b404596b635bc5bd87fb10de06645b08ba32a0e001cb649131182209fc3999253008a067c03887e50dba2c8c48c8343107a032c039c1b10dfe1c542f196c30eb61282024c02b00161ccc000804900e61ee43b88c11072e033455f8b07000e2da45d08cdb15e2201435e807711b223f428e86b71d32197c56c80ef002d01de3dc8ba1100a001c57884290ee20e5c13f863b000a1f1c48380d9165a1a0c39e822f13ea219c1b0837b15b204440e4807681b31ee43b88625225a219c1b081050a26380c17b8258819b20bc13f80cd0bea0344554800715b62bfc28e88d90d6e1b8c32f887f10ea005a068c7b91aee46443b8839701a248dc22b964104f21292068c7b90ee225046bb88cf011e10b448c876110e103363dc8771128235dc8c88397020603845548adb017a18ec57f8af5176a06c437f871520322b0c03bc0ef094101ce024802b00022d840008ab515fa26fc399800722622e8466d8ae716b21fe4402807311fa06140a2407380022ad457e8b59000e2b9c5d089bf105e01dc591868300e6050c3c380a714822b3a039d131137e2e84402863b108e23bc00289790f8e1b742149107000e1cf411787af13ea284422a88671ada0d9c08286fd00e501de8988ba1100a18ec42388ef000a25e43e386dd0852441c00386f90c4a219c1b3810500e721ec78181650b42161435540498056002c44b835700ee012455f80730bea001c07a8af080e7012455f80d100ee002c0158357000e2bc40488a8500e62cb407880cc80e71dc43dc827f0c4a19e4433912d17e60c1c1b08da90a1e37e458d404981a21ee403b800b06ae225c417802b0e6600046fc8c11023a17d40398049000e03d43b88adf01b22b72024c7b90ee20e5c4a08d77232237e41ab8897105e1ccc5558aad0a1e19d4701830f048e22c44678a2b129e061402486071c76152c6ae84f30c2e184403e8131154a27940dc413187be3a546c784c8823b1ee43b8839712820d5c44b8103023a18ec05e8bb50dfe1c5443f8445026209b4078813f9aba2f4c30b965682630d5c44b8adf158e0f7c0778da7099d047608187b90ee225046fc8aab154e03f40488aad07ea29a40788131023a2ed2098c6830d8e21c420a81950322053c25a411d86ae225c37f887f17a611940778aa48207040c211843a820742043dc8771128246445da891f139903f633a90a281a301dc0058357112e00ac0008ab5000e034457385f501eb147446c86b700be4abc32f85950e750346015800116c22ad403b800b000e2b9c4178df9162225dc59180f1000e034457340f18d0638ec36f82030872053c94140d186ae033644b918917a5024644b809081571a0c24e816c81232984156933680ef00ac03080011bd6225c005873301221a0c03b87b910da1af4608931b17b252c443784f105da05c420a81990c8629847ac8b69082a1ee446786ff10fe454cafd4091805601840008deb0e6601dc3dc886d18222f64a58886f05da05c45b487b912822adc05e8b2480ef00045ac40738bea191c3cc803080d71dc43dc89cf114622cc4b8810510ce4c944fa822f027e2f62018c6830d3d00ae0008b5f0ee21ee45ba8abd139e002c13f8d7712822d9c0158b0500622db44f08c0b1c4221ec0e284530c26168a018cb05157a273c417806700622cac03585f50c8e23840d7406b960a1dc43dc89411aee2af44e78bc11166023c4fa891110ce03341b0836715ae36a44c080a7163100c63b887b9128235dc707803080cf1dc43dc89cf06ca08bc00a84b107062f643c78195053d00c63dc877106e6380c6d4836101a2219a015cb5f16ea2d9c015868300622db44f08e83191900c63418059163203c44178b5f0ee21ee44a08d7700622f643c792590ff216d401b81b10e2a1bfc03590d515ae21fc151829708c24ccc5774037939e228c4598971020a00da018c82f16be1dc43dc89cf045208bc035889b1166019c47789f500ca13dca5888671ece00c42d5878a80d70d5c44b87150dfe2b5c43f81bf07be1634222880d0295019e11b822f16be1dc44e788a3116625c44fa880b10ce049c0824059912e1a249a085f680572d7c3dc877116ea35dc4e78b2b00562db44f08c8d181621ec0e2855880572cac5af87710f7225046bb827f0e6620bc6fc897f2bce2c640d18675061e228c459828712e224140158cf10c7e08bc611878f0b6a00de992880a8057385443c8e2c801700dc033800b00024cac3998c11226201645b08aa30ee208d48e78c5700562c1c2148cdb0e7a0e0c01f866d0d061a3c43288fd165a2c6c5f5890e80572d84551823518ae2dbc6af87f920be4cac8e7800715e244c46088497112e01ac31d802b0dba2cb448a868300ba43ec3f48b1b21aa15040e4856080d717d403b851d0fd24352015c23520be315c3b88035239e44c4312863b10ce19bc36e87c7005604144b988b9122a13cc41590fb009e19e45f54059801600dc000913126563044033873300b201ac8958d7723222a7411a80732a0e336c070815480e70004399932b0016019c01b8c1100b201ac8958a9d000e5b24039871b01560242072c6470fae0b6c16884710b2a5cc2055c68322562a7411a905f09e21dc48bf87f9000e5b24898932b182218ec46781b10e2a1bfcb6185e32466090425080ab28064be41574073846a)) (q (ReplayFast.packedGroup 6 0x9c3229131137e2d04adc8ea5108e00a43e3800d0f6a4cac1ab805b2036001c3e886dd12ea240c24b825b0e4a2b9c4df86dd1256238c432882f144e35b45ac844508ce23641ce80c5020219fc6388125081a105462f405b8dd227d4001867f031900364df95b922623a943e3893911ba19bc47486dd12ea24544818847000e2b9c3228497105e003454c805b010a0c5456783df08de48cc7788a7b1b2e134c33f80eb0c5e02fc80f8135082a077472a4085a26226fcadc8ea50dba25d43929131137e56e47528847000e1b744ba866f11d2016c80d8903122a1f1c46e8939001a096c49588e310ca21845138d6d08ce0e7406281010c5e19fc26d8fed18e21e2c092886b0709016e3748e4d0c5a1b0432788290bb63c0c1c9400d90ca218411a800d21f645fc93489bd1fe21c9402d886b1e4619fc7f64029800200144178ab5004e00a45a0404987e20984059402980524cac4df80072b723a948988ae70f8e01244338deb0efa011e4368e330d7a0b8a014c9bf092e20bc00395b91d4a44c457386dd0cde1f1c4ba80291532011c02488671bd6285c46c8725009e1b8c37982811ada165418a95f9159d013e80c80b70b3a1fdc14082d1066501264df8361020a2b3c26983df08de3bc2023c6e90d821c944fd4029ab7244c475287c712721b744ba8915120622e43378235001a43ec7f88c310e4a0d844338a1701ae235c33d804e804f26fc5a093fd00222c8c70995b92262193c3e3866f1272006443088650c4e297c11780030706009c3e78a3309f23fb44358790804f219470991312b7219bc52f822f0706189443087e512f2193c409808d0e4a21ac4f740199f8e570a007c497105e00140008abd16be2d245ba87b90ee225046bb801900521914022886500920fbc013804715ae474444d8b6711b2003c98d84d90c5e02fc06283851baa10542228c59081e02dc168859d06660a02007c7b90ee225046bb886523a2228c4b8889b2036249446f9325139e202c03294b10b6210d41c280bf1e46003c33f84df25321d0c645806b824a21e46ea404787be11bc84a8c851de2230c1998117289a005c5b3863702a5009e3dc8865264a09fc6bb877112822d243748c2f008e48dc74f81c115ae0f7c919933315060ff4123813912fa42c43a48e030a86009a024cb5f0f72011443293251aee1dc44a08b4915de3a7444d808f11de24440248ad729aa29247c48c2f04aa0212024cb5f0f721dc44a08d7716923a7404789111136011443293250c8a09fc417838d008e406c6d482bd0a0a137c6b1862f15060ff405f80c9018a407c09a8401082a07742228e54808f18ac035404596be1dc47b3886715de0d8456b83df08de3bc484a8c85022e005c5b3803782a613c46ce8b9080532dd43dc8d770ee225045a489cf105e2cac0088c5516ce002c31286270c5200a457788d900562b5c70886311432380a015c497071a36ac35e829b2bf100a63dc8d770ee225044e78e9d1306229c11785370f1e16d401b400b8ee2219c8968367001500665ba800116be1ee40028d770ee225045a48abd139e125c4178aa1281220e411e9419175e1fe42da801910ca0d841b2836715ae002c5b3802911b257e434e84628053273c24b85b500320d9c43286e9185e27dc26b80290349002e5ba89cf165600441298fc713c50016000873300161e8c019802b0f7201140248c11008e18ec05e809b22622c040028ba1120e20143e380cd01b22c9c341960d0e7a124403c40cd88521ee411a905f0e7a0e0c347810509e62c52023c001001600cc01587b9008a012460887710f462db402380cd0e221a0c612866301d6141464582f71f2e206c22281d51baa2b5cb0694d3289a2bbc966820f118a3d9a066c7710f462cac3128f6710ce2d9c577836115ae121441f8485286e2efa023cb6d160a00cc5509409023e1f345d7824704a213c456b8047090a02d40a083b307da0524321874d111d01260228001001600cc0158733112a012406687112d7e026a072c4451ba9026e3dc80071822026c57540cd8092002c44a8045000200cc01587b90f461ccc608809b164e1894023807881371ee405e4079826e1d3a024c00b000200cc0158033112a01243d18c8f0c4a275c595404986c2011c56b40458002002c019802b004a2244024804500c201e40a38c7480f3009401987a30ee21ee45ec8fd71449012600580010066011463e80491bf20094030849700561dc43dc87a3000e30445ec931b144a08bc11b802500c21e8c1b0836706f221cc47386c70cde22940938add01362b12024c02500c200ac24b87710f46001c6af8a8b18fa026c5488a890c4a5702022c8f5001500ae5af88f916b62e8c84e8afc80171ccc000800b04fe00ac0248b7b256a304402280bd16de034403c9506817b1dc489887fb1ade3ffc62b886f296208bc0cc82a702e101e602280072d9244ac5b180730bea03945bd80072d921ccc608912b16c61dc438d807708623a6474b887110de5b0c432803f0ff206cc114866d143a19d42b2820509262e341c8961680ef44ac8c887712262233c33787c700f2242c43392810a260412039cb7b0ee2250400396c92262304405e863b0d6201cc46740458e662dec60880072d9244c413f8b5b16c22d645d187fb1ade541c4378199008a23f44c58c070b4a210c1a18a151226) (q (ReplayFast.packedGroup 6 0x2d6400687d727fa071c008864f011a00644308812801b028418482d11ada2f2c38a8ace801700040048b7b000a304495a819d02661dc44a08d7700163b448c588b111662414006954d16da21ec7ef887d018e16fc37194011ee6114c2d184271f6218fc7c88ec0801b44c47528bb480170014004813300022dec6bb877112824ad40ce8497001655345b6887b10fa068c37a88b11146244c4a2800d07de24bc1b08db310ce0c0cb18400d800a00040048b7b02661dc44a08d77033a4ad4005954d10f61bd444d86ef280239345b680c710fa5064b64827f008a117440e400b82662dec6bb8771128230440ce9191000e44c4752912b2d92233c38a96c30016071c00881b3061e204a005cb7b0dea130c43f8c1124665b1c3b68fe91466418c35e86c100961d443eb4009800a0004417800d00122d7c55a8b61004e2d7c57e8429137e2d04adc8871065e1b2c4fc87af15322b3c898918b088a1154463930f1ada276c53d4009801a001400087b9182200245ba8abf16962c1c0038ea52b72336c5b48af10d7a1b0446c805f0d6e16742cd800b0666005c2ae81d92b1e174a005cb75000e2bc42148d9505a22b642098445017100263dc877100122af45588aa9072e462cb2488ce80131ee46bb8771128220bc0078b49160a462c45a801500122cac00586270c52019c45340158f7235dc3b88941231622c448988b512aa018c032842703d233ac4058d5e80131ee46bb87711282462c45a88db0012109411b932513aa44f41b390c7255100263dc8d770ee225048c588b511b61b74a5896510052002406d801480532a0c32287b91aee1dc44a088b511b622cc01488651e4649a401a845310fa0a746ea403595ae39ec6d440298dba219c1b08367020a2b5c2f484f51ac616ac28284e6801f1ee43b88941105e0e5c8c88029119e48dc007801100ee1bd48c5874915ea0c3c043400f905e003c014cea508622be443880d1046a00fa007c7b90ee20e5c467800f15f2115c3d7400f8f721dc41cb919100d225343f289110f8e237446787150cde001c6bb89410dea462c43f8aff15b62b0c22281bd057e4064007809b02222a3446c80ef081a451422187d6801f001c56d8ac310ce035c08288d909a627041c4400d800a0004007800d0f721dc460883970052001c0428b4b15e23a94adc803520de2cb45b487e512f219bc3e387b90ee220bc01b86251026297c46c80f5000657e41138ad8806f219c5f981cb020900d63dc95b91d4a001c5788771072e3044059808b006a2a8c0628ad9006e2da2062cea104ae159a01ac771046a00d2045c7710f720e5c75295b90fca25e449889110f8e19bc0038b690ee21ee4433864511ba2bc441782bf01362a8c01b8ad90116111416a83991baa173c12a80c510563a1c455408b8f72125c0458469073209544fa81008117250c3b8882f011620ac787879f1ca2137c28b89f5114a0e3c05b8e3b0b3a1a5c33b403788de365c08b803681670d8456c846f0f7230443b887c70fca1b74082897909a61cac5518b69046a00d426980b3116a1444701824707663c3c08a40b3905e022c4158f0f0ace045463b40858f72001c3b88397000230440029191128258740428ea5119e1f1c3f28069108e19bc37a92371d3e237448289431222253443f82bf038206f40598645019a026c13681112036036412c80611c064c6c26f85170a7a19ec3a441118c561b042c386a681b321fc222810081372194934809b1e45033600287b9000230443b88397000e46444a0961d010a3a9446786f5246e3a7c43f81c10166191422287c71286241424b8867020a035c066827f0c7e380c284890126360184080826c819b21fc2228c11105e033406c810191b2171c07ac69d101a118a06cc0611089035e3608638819b1f1c0828df523863e6c92c8a6d0cfe28ca059c87f092e20bc0088dab0e921b040438e17164a2b1c56f88d9005502163dc961d2322001c3b8839715c62d0c03b80851d2e219c46787e50cde06c438a891115960afc49e846f01362a5401bc3df01de3bc401b8016813708d4a7e905f0e16136445240858f72001c5718771072e0d845658085086218ec43888d90d7a36543eb408586c22b2c0038ae308de58748c887b9092e20bc3e387e5020a246426983411e1e04546cb83b30b962a5203bc7710f72004458f80770366219474b4029801e00343dc8771000a0e5c0008c11092e20bc55f8ab123222504b0e802910ca023c322808521121b2c553816f10e210540c58191013623649bf8c59154a474445a889b016623ec49b901b04fe08e43c784d909f218bc33d80b7119a03262ce86e3050102ce5528865150e158c128839d09be0314317409b8d961ba431586a71c261d1c2c3867b0c09023e3dc877112824644558839702f23b5c5568e13119e01a491b830f12a649d2014c00515622afc00687b90002304400784970052021484486cb154e05bc438841523ae23642068bb905aa0ccc2cd8280810b2ac455f87b90ee20e5c4678e9d154e2adc8c88ab10f72233c51d8e9f10e22a9435e839500b71f5c46c8d9480532ac43dc8771072e05e476b8aad1c263f1c467400d801e00045b08001000a20bc55a8027168200a400681430d0a4cac0038ae710ca016c3278085231a2b3a042c3df08de390c28f8ef080b70004002882f156a) (ReplayFast.packedGroup 6 0x1e8c0cf863b0dba00d457d8ba127ee35fc014800715ca1a0c61287112c1a198c0758acd2dc614141ce8a410f3e094422d40358052003c7c6800f0f46000c5aa8ab300022d340028b51000e2b9423a802922462c843128895137647940cf863b0f8e2b34b718867145a1c644f58b9501f62a5c587879b09720742014c00316aa00145a8800116f6003c3d1819f13762acc5a691e50c76211c477800715ca2cfc01486c100c214544388475082a00dc5878035038e01bc6848f6518c100de5aa86c110e2105466d89bb23ca067c31d87c712721b7432e86010cf61bac05884af1d4e1d2c2a681dd182a04a41968331098e31a454b83df159900d63918bc90439003e0018b55156600045a6800516a2001c57291e516f626ec5ab953510f62d3c371800f167e00d457d80811ff62e8435e880101c207d447e85bb0d6e16746a9803f02fa50c4114844a806b2d345a88b7b16ae54d40078b3f16aa21ec3718b4f181611140038ae5006a2c846ba8030806b2d345a88b7b16ae54d40078b3f18162d5443d81c50dc62d3c222800715ca47943418031033e18ec92996b9063236fc3d240318bea07d42dd85952cad003e6058b5510f607148f289bb012a34a47528fdd2d721f1c86f83191286257a002c00315662d54002802500c208c40018005004a00046f588ff001e1e8c2458b20805308845aa400f98fa001600180291642003c57d80050e662d545ab882f00022d3455989bb19b62e842db80070f5e40447078ff9116a22c4494894912aa23c4404806325520bbc36681ef0e1619e4533402980062d3c0018b551566001c572800f15f6336c5ab8ba10b6e1fe435e80050d064fdc41789bb0f96307446582ef159a0e2c05380d528f2190a007c00316aa2acc003800f00522c843128b570df200140008b4d137621ec4118825247603f45878df9152e00c456696e31c22155c4334031888a2c8444b8497071a081c49783e91f8d00a60018b4f000a00040018b4d00524cac02c93f48053003c002889700062d545ab8001169a2acc4dd80070c762b9484d805d161e00a437f8019159a5b8c42d8a2d116a22cc47d80310c5a219c4b396b90d8a345c43680bb01820e1c3cd9309042d00c631882b310f20e6200cc0f119b20062014c89700ba2c3c0788b4d203221fc2228019159a009c196834f06ae0d546bd8a9725f2420c128855514f1009e44b813e8033225c02e80f10d06072425090d501de1fa2007c00500062acc2fa8b55000e2b945a7800d91b204041a3805e801717d444b86830062191c3b48765210648441018611115a14cc9558642800b000c5aa8ab3167e001457d8c9b00062d5400293f715f62cfc5ab882f156626ec005801127da336c4378299169e1b240ab89f90ff230741778ae5159a4aa41c58cd9072223643bd80d50641002e57d8b3f16aa2d5c4388b4f0d7a055c4fc8ae500b62b32002c003167e2d545ab882f156626ec00293ed16422d3c0038ae510fe1114080862507fd00160018b3f16aa2d5c0008b4d000a1ed499593f506ae003415a800b0dd20632005c00316ae2d540008b4d167e00143da932b27ea003404a8ab3000e2b9453c87c50c8a26ec5a7800b001221844318797159a4784076839c801b1a141ab805307ca1d04690885f0091002e0018b3f16aa00045a68ab3000e2b9407a88d900124cdc56696e310ce36dc5aa8ea5012a216c8e888b511365ae446d88fb20361b2411d886d186202fc06d867f25320494072840c800b125c0018b5516ae20bc0008b4d156626ec7528095000a393437486c11c6609344128c1d0b6228a43a3867f035100160018b5716aa00045a680951566001c5728645092e20bc4dd8b4f01ea2364004933718b22b34b71800510b647443bb8779116a229c05b80c9009d002607a88d92bf100160018b5500022d345598acd2dc60014217886f05de26f2002cb5510ce025442d91d11136406c45888f1116a23ec46d8ea52d7228d4364886d0b62001411d8c31017e036c317867f09be1d0c94c806b0f3d0016052825105221d1c3a1839d025a07b2001c001000a00243d1800316be2d043608d6f16b600940b74003801200cc3d1800500021ee43b8800b182200345a48b6d0302000c4508b0503c6003c0e380110afa4f0c31286e50a26219c06783671fbe0f42007c7a31be6051c57794e902bd000e005800d16da00145a487b9000230443b8800900661e8c00181c7002201bc9e192eb0c4a2fac37280eb0a26219c89680f906c60d843fe8aef15ae06946cb940880071e8c5b387b916da06046088771003201940078aef06c633f44338a2d000604ea00cc4970f722db40c08c110ee21e8c5b3802706c6219c31680290bfe1ff46dc801880531ee41b18a2d0ee2219c0c087c70dba04ec49c822f2bb6000c3c784f903f203dc0f088b4804f003c5774019a2fe17a4abd8842802b0d843b887c70fca27d4488822f0e39003e23a815d111d00363dc8001000a002c608800900661e8c0c9800d017a2d12006c0330f461ee431d8771072e001c36095b91c6638fca8c88710f8e1f940b0841512222c9c1e2807915a621944fa822f04aa39441cc821f063a0afa005c009004a1e8c002819316cd00260028001001204cc5bd819d256a30440058b5f16b656e400391311d4a1fec6b78e3f23525b2443786bd082a)))) (q (q (ReplayFast.packedGroup 6 0x47fc1f64005800600345818b7315762dc44e5805700062dcc00689cb16e22d4c55d8b032b6a001c03a806716522d74576806500de1be45d088710d8e0012040d1e716e101de30c806f0ff201dc04f8483109a1c1432184fd0a02167c930817701a501de3f186190ff24d4c00b8077030a001600284b280f301e4241810b03f64e2430589c080f303bc00b87ef00ee433c4e14077adb2142a029c6190fc6014c2ad85d51e8651b2037c5f500dd01d60018b6480df147446c80f30b81019e0018b7115760034581800715da0194341806703922e843fc807516c901a634181c901de35eca2680170cc617ac5eb406796062dcc5b889cb00af292c56a403b95da00ec5b24039815611bc01b85290e55008628e826704c6005cb4780a902f9002e010800a80330d5c1ef8e9520f6015c1d884c908f2046c989400d80062d94001801916522dcc0328abb16a62dc44e5800d16d650cc3fd892d00720114437843100d22b542af86c500cd01a65b88b5316d61fec0348a9f046a21bc20a89cb08de4dfc205832b015a48ac540806f0b4a2852037c7fb10de10c4496866f00de1e344c68a1680df1fec057406996e22d4c5b587fb125a272c0178ad50abe1b1436380678dba01566e68e11019501162fa851d01e6171400b403980062dc45a98abb16e60064006806716d500562fa80f3147d00360018b2900ca2aec5a98b71105e225c0068795007200540248aed0076008c780804515aa062431295c116e221bc218892d139619bc50b80fb0c4a1be46e6864f1c22086c32c40458f2a225c4178b2904fa214c08c403b912e0d5c3ef8c2110ba083471d4015912e2d4c5b887f90212037c54f8235000e2bb48c487ef17a640041968fe30f650036032800315762dc401d803f15da00340c4800316a62aec5ae803b002a357c54f401580062ca40328b531576225c5ae803b007e2bb400686f916e224b44e5835700aa38ec0c282030872005426883df15a900362fa800c8077000c5a98b5d0ee22ca40328abb16e21fe4403880500721be4312804500aa219c54f823516e2272c1b08ad508de01a401d81050c761f1a034c89725f20d5421b82e480ab000c594862500ca02442fb8a81249e2c5a01dc4d30076496458b403b912e484430c818700763c7c10180550822536a022c6250ee2220a01cc00316e2019455d85f5001a1b5a00cc00300322d92010c8970d0617d432388890d3e092431e401980ca000c5b98abb16a62dc44e58045125a0064a19875700d20b540358a9f10de1054725886d0072008436286c70cde45f450b80b72706417413a40398d06072401c406b8eae1a0c09787e1027901a65b58abb16e2019e8e28aec80431d5c34185f50c8e07d4444863d0d6e1654867861d0c865b4c1574019808a019434180031576225c033898515da03c400c875701fe008200ccb53130a2bb45b8892d16ba006456a886d16e2272c36286c700290116032868300062aec5a98b710ff21fec5b5889700ce01a43ab80ff000e2bb4010d1890042182cb6c8d7b17a6011497c84bb0ed101a6032800316e22d4c3fd8b6b00ce20144038abb00d201ac00c8ad507de2d745a98b71139618ec00ac85b06c21dc400a406ba9262dc2034cb5316ba1dc45b887fb16d6201440389cb0d8e001c576801915aa0d8442d8015802a219a033c8970d0617d432382e90ed21adc85d866480cb003c3d18003168e2d4c5b8837f00060a94007c00315762d4c5b8800f1606019402fcba316d500b607a88d913824514206807d035a16ec02f859d0b3600b2032c00f00062dc45818b73168e2aec5a989cb00ca331c0318b5d1652331c44e8b0316e62d1c5b88c551f02529c5768ba10ff20e9c5b24065801e22740018b47157601945b8800715da2d945818b711f9e227c8c487ef04164af436a406580062d4c5ae810d16ca2aec5818b7316e2272c03186e30dd223648f786b680c7462c04a8881009e22d202ec37f16a5013e89895b90529003e001800f15762d4c027810d16ca2ca46638b7300ba2d1a02dc46f26fe392c205817b015a05f4168805b05b501765b88b6b0ff638cc43686bd10de105489889cb2b723a9436e83ef092e027443f864f2346406456a8445125e4dfc0d8905d02fa16ec02dc01700b33b94794404f8006003c5948cc7168e2dc40248aed008f011c5b887f916ca07343608625078d011e5b2886d1c661af4006402987de125c0148100801f000c5a9800f15762d945b88b6b0ff62d1c027804715d9013e5b891c516d5012e0018049957600fe0038b70806f365c24e96a880531ba404a864f0051003e0018b6500062d4c0078b5d168e2dc401f82e91c662d1c5b886c11f9e1fe401b8cd92312182c6a38045a6fe17e43d98ecd27064dac16a85cc807f000c086403786ae1f7c0e1400f96ca2d1c55d8b71021a0ba40078e3280531ba443f8805100e1b040348005129a22d474f81bd022218e2007cb710ff22d1c3608b730f2a21c420a830115aa11bc919937f1c96102c6f482d11caa09dc1d99385022a058c00b4005900e37b2001c001000626ec5aa8ab3169a00145a88b7b23ca003c3d1819f0c761f1c42386dd11ee00a4399803515f64fdc5d08d7f006e2c843129615020a219c1c1871908b64c3419d8d6b1a5d00de0008003169a2d540028b51156647944dd8b7b001e) (ReplayFast.packedGroup 6 0xe340918497033a002c006800700865b24919871b284a1bbc26185e30c9e0b9c01586bd02f605f42ce8ee509de0b6c2f78728801b0024099819d13c2025c05194008017004433d808909250026006800900160a3c006800b007a1bdc004400b8012003401e8987020e002c009d60304122aea005c00d007a00240058987112e0ed41028c3900461a441568f0102b61ec4073801700fa18441aa83f30ede49245cd400b801200340058013051d002e00582a500162dcc0068009007a261c0838abb079e2a045a38b71071a40ac0248aed2466011c594400b8012003401e89870c662ac4121800d001200f44c3863315622af408383db0eaa125c1da823d154e2afc919848d26664d3400882712c2e14ac2dc84c515660aec03d8597039a2f3c9444009801a0024012834500160f345b2400b801625b4004400b801a0024012800b00262d92005c009004a2d94004800d007a11ec4498025044a0d141da83d30c660d5c81c93d3029629f41ab88930bb24eb410c95a50e5100260048019157600340058a8107962c0c1e78a9f16ca00341da8897007a0d5c55d8b71000e2bb42378037101a009a005c01916ca0064005800d007a002455d802921ea2a7c029869116e256d4581800715da020444f80788053002410280290032003401e83b50d2200b478087e916ca1ec40ad90d501ce38ea016c04d16c9006600683b5001200fc1ec8897007a1d541ab8479001600b45568a69157e2af455a899b1566525c36d83972c3a40bc02886f90e0617d45da8185156e38ec07990d50b1a0a5c00c40518cf21ccc006882f1bf22aac287830f0256385a01fc00d00a201b41eb8f51024600b455f800b155a2ad40048733007a0e344178ab30db6014c555850f0cea0c3c01f87012c3a0a1a029c69100ce1f8c2ea86df00a501460048897001600b45568abf00a21b8c37c85f5210501460168ab5001a00240918abf00162ab401e838d007e2aac0268ab6807f19d401f404d912e0132016c009001a0f4c31983cd005200b453d403788de0a12016c00d07a618cc1e68029007a29e43b887b907a62a0c31983570242396c2378a7d0ff2009a014c89706ae003401e8ff514c2081474a86110d221dbc9248d5c8013002c0148b73168e2ca40048a81157600345ae803d07962c0c5b8800700a10026091800b0052331c5948b4716ba2dcc55d89cb16e2003401e8b53006e2c5c2878b65009e002487a8a9f0956001c57680ef001a00f443f9019088a00b2004cb47001a00f41c6849707ba09fc11e8aed25d60022027c04f123900de5a98cc716522d1c5b98abb13962dc401b8063160500de5a38b7316e2003401e8037047a01465768b65092e0e34004862501ad00a60058029156a20bc55f8ab3157a266c047404b800e2b9a014c00d0c660f4c0058011002600f4025803714e629dc5428a8314f6264c53c86ef0ee21ee443f8e5b088a0484709802900c1012e0258b7516c22d2c58d8b2d000e4bac578800916d1012e0a183d3071a01440258b4f00c237ac72d4051802250045958b5f007e2c62025c82f000e012c5738b23162225dc004404b8022125c1c6804b0012010c0f58b0c8097004456f955915ba00fe187823e806f1f8c690400b801a00f401b800b15761ae4006803d076a24ec55d8a81079e2a7c5b8800d076a00f449d8039000e0e82005c037001a00fc0258ab5157e2af44cd800d076a00f449d875500162acc01c81030741012e0068037007e00f41da893b0eaa00e4090403f8d4200f201dc03d0c661cbc1e6403780762d1c55d800d007a014454083cf07962a7c581804b007e015c01b807716c900fe395803f1265012e55d800d15020f2c58183cf153e2dc401e800715da11bc01b804b0e5617c42cb93370d3a0b6a028c3b51f62358c2f7805125661a62028cfb11ac617bc199805121ea0bd454f4051821e48cc0288aec80770034009849700ea00ec042899b157e2af4558839506ba0eaa042c00d00ea1d54009803d07a6048423780370e5629f403bc5991d6610e4025403b801a004c03b899b157e2acc55e94970db62ac455a8397010a00ec5534085a1123a74467407780ea003400983d314f22a0c53d87710f72396c09082e900c101d60068013007a0ed4445406f9f9a2a82034cd95002e19ac0fd810b07cd019e30c81f280bf001c578405796e21b04a49404b88de48cc10040438dd21b04617864f1b5500ee1748ab6801b000c152800d000a1ed4001806515762d4c5b8803b000e2bb40258987153e1f4c58b8b650c321a3c2ba87ab252e5b6435a827114ca4be471d80430c8205aa025cb731606019c56a403b80ca000c5a98057009600ea02bc897153e008c3e98b16801b000c5b98abb16e2272c00680571606529c50d4057800600145ae806516a61eec58b87bd1bf22a7a006c065000600145a98b5d0f762c5c3de8a9f1bf22d945b895b516062aec5b98a9f0d1e00fc5768b5d139601a40378b290df202040298077174100160018abb16a62dc40068b0300be00340018b0316e62aec002805715aa0efc54f87df00cf304c0494057800a1e540018b7116a62aec5b9800d160656d4417800715da019402b8b2900ce2a7c5d087f916ca01bc3f796d90d6a433c97c80750c8619b408c407581aa3502033c9870009015e3418757013207242b885d7002e)) (q (ReplayFast.packedGroup 6 0x1e000800f000a00f455d8b710022004c0038a9e80230024002803d001e002c1da8001040a0044a3285e7091a4ccc642933704e2585c27f858b25c900460008b71001e001401e80071575003e0058005007a3e34008400b80022d1c0048b6b16e22d4c0058e3f0f45002e0008005007a003c55d80150026002c54f4015800200245a98005007a003c5a383b51576125c091801516ca005c3f594650f5211bc642848d1e1e14acb0b4017871a272c5b8827f009e0f7200ac001000a00f40078009076a1fd4a329333190a12345b282710106585a007c001168e2dc400887a300120172002c065213a00045b2801500022dc40048b6b000a0e940078b7300222aec1af858915aa2d4c8e28aed0ff601ac594855f0d8e1b144e58b710776015200ac00116e200245b5800f15762d4c8e28aed008a2d92008c001001b0024a19400b96e2001e01786d68003001c84e8000800f00040058009000e2af45b68b75006a0ed401e89470c66003458c8b2b16aa468c06e801516cd001e0058035007a001c55f8633005e017a003c035007a00440038aad003200043aa869100122ae4102800b007a0ed455987fb003a3c0455587eb0f62056433a80eb075235bc35e886f249610549158ab72dfa005a00ecab300021d5410280091336002c01e83b5003a2a9c6429333091a179c13893372c2e14042c58620803b002c00083b5007a007400490810ba21b1c362868d0b9e247c91d401d8bea1a3432f860d17990066005802f154e002455c899b1566282c0208d6e800f00d401e80110002002c319802f000e22f400a86f90e71001e005838d000e06aa008c035076a00f4006c00b00021d5c4084001801600440068abd00322a0c00583d3000100660058009001a2db45a48abd139e125c0918019163219ec00e87a308f63d1459586e5248a31b47d18b9f01d606d460a934d15de310c037401d801a2d240048b6d00322c643ea8fc30246002c24b81332352230400e8b2b28022e7c62a8c6d036e234200ec009208e48cca304019801a2af4005894700690036005800d002300f4000400d801a0b040058ce90c660002006c0090266003401a803d003205e400887550e72002a008c00d003205e40048ab91562266c01a83b50266125c0918011155635a4636887f0d921b2c0ee81b7182a200c16f40118246003400c81791562266c01a803d00220024099800b092e0aec466887f0c9e1af455b84450b1208f495b8bbd0056101c02d4019806a00f40058633005e04840b9800b006a00f4319802f07a600244a3800d0266125c00e80071346006200ec009106d0066008955902262b72006c00d047a00d401e86332c7a1d52006c00b006a2ddc01e400b80322af40118019157a009400c800916da002c55e800300762cac006803d07ca2d7c7c68b7516ce35d4018400d80322bbc00c800d16560f940058205000600f400e889519ba4c5c1a88026803b2d7c5aa8abd06c600245b689e116ea323c5af87bf0346192443d400d80161cbc00640198016000c01e8021156a18cc1e98a7b040a00643e08b60803300840058003007a2ad431983d314f61cbc59189bf076a006424b8b4d0ff600a41f7801d003e2c448d18070803f11bc34882051a3e01fc69d886f16b21054725937f003e038a00ec5f5003a2d62014c02100962ad2010c0210186002495a40218032000c01e800b00423e345ab87bf0ee23982010c019000618cc0108029005a20640048dcd2cdd00b6001803d0072002a014c003005200f400580071f1a2bc2014c877005100860058003007a00b4319846f076a17d40188021266500c62fa801da12a0072016c7a3005300240039512803b147400bc0f3002d00660048ab9004a002455c800307a629fc01e801916b6002c5a88691000e2d8c5758f8d08de2dbc039801d1a7600c43718028804f3814271401d962a2bac919846f0e3e2c9c37190a300622d8a00cc009157200940058003007a3e34004800b000600f455c83d314fe00ec5938675162a01fc3368d3b18962d6c5a8877110d2271c5b780190c4a3c14a80846f10ce0ddc1ba8009232250d40d284d3003a585a00cc019000600f4237866d00122ae41e98a7f001600ec5938675162a17d469d8026805317d426180f30eb9009e0048b6301e63d74034401980122ae400396c88017006455e800b00472a0c1e980028033002c00c80e900050066005802700320b043d1800b0012125c00183d314fe29dc4c986c100463b7431186e51c2638cc4018dbb0465008e160800b02420f7c84a847b0045006600480192569009e3aa800280330024099800b00060f4cb63400b80322af400580258c66000a011c24f111d00660058019195e000a00cc00b00320b04012802302e5009623d83e1044a48cc05a8f951e1e09da011c019058211ec3d183e10bb2001c56f83bd075900660058009047a04cc0018633156a2ae455392330045002e005800d807a000a005c3e50012002c3d182c108f6230c9cd800d044a42549a68e012c2e005c02c888e801b00345af8aef16560d8c31284bc801b00240038ae50d662b8a005c009026600340058ab1156a2ae400c802382f2327200cc0091572266c9198bf9154d0036004813304fe125c0068b190112500404b400d96be00245b687bf169204cc7e18f390952025a005c0090266) (q (ReplayFast.packedGroup 2 0x2af40198aa915722afc00183b5007a006c7a883d904f6411c5558aad0cea0c2c37186f9156617d46398aa7156e42542dd40058016030c002800916d62dc40008b03001b2e8c5a940058002002c00280c28017003400492b5000f0004002c3cd000500060048001000a00f4005800f000e33a454f82fd0025) (ReplayFast.packedGroup 0 0x12000c5b58b7100022c0c0068aba800700140048001000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312411 : (runProg 6 (evenMask 217) (s2312411,get4 s2312411 0) p2312411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  intro h42 h53 h58 h59 h61 h64 h106 h119 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2312411 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2767,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z778,Z3962,Z778,Z778⟩,(R (R Z1454 u61 61) u157 157),Z2028⟩,⟨⟨(R u7 Z286 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z952,(R Z4029 u124 124),Z952,Z952⟩,Z1571,Z2243⟩,⟨⟨Z496,Z3498,Z496,Z496⟩,⟨(R u70 Z1100 70),Z4098,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u106 Z1730 106),Z2399⟩,⟨⟨(R Z628 u69 69),Z3868,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1286,Z1852,Z2547⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2815,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z821 65),Z3978,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1490,Z2062⟩,⟨⟨(R u71 Z313 71),(R (R Z3316 u124 124) u126 126),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z987,(R Z4046 u126 126),Z987,Z987⟩,(R (R Z1609 u64 64) u160 160),Z2289⟩,⟨⟨Z526,Z3598,Z526,Z526⟩,⟨(R u71 Z1142 71),(R Z4125 u114 114),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1775,Z2424⟩,⟨⟨(R u70 Z668 70),Z3910,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1348 u59 59) u155 155),(R Z1901 u69 69),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2884 u64 64) u184 184),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z895 u90 90) u114 114),Z3996,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,(R (R Z1532 u90 90) u126 126),(R u122 (R u106 Z2163 106) 122)⟩,⟨⟨(R u1 Z379 1),Z3372,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1031,Z4063,Z1031,Z1031⟩,Z1631,Z2332⟩,⟨⟨Z556,Z3644,Z556,Z556⟩,⟨Z1187,Z4141,Z1187,Z1187⟩,Z1803,Z2450⟩,⟨⟨(R u7 Z703 7),Z3928,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1381,(R u70 Z1944 70),Z2653⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z2926 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z925,(R Z4012 u126 126),Z925,Z925⟩,Z1550,Z2214⟩,⟨⟨Z448,Z3422,Z448,Z448⟩,⟨(R u6 Z1063 6),Z4081,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1656 1),(R Z2379 u126 126)⟩,⟨⟨Z596,Z3745,Z596,Z596⟩,⟨(R u57 Z1220 57),Z4157,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1832,Z2479⟩,⟨⟨Z746,Z3944,Z746,Z746⟩,Z1407,(R u7 Z1978 7),Z2683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2776 u53 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z787,(R Z3966 u114 114),Z787,Z787⟩,Z1468,Z2038⟩,⟨⟨(R u7 Z295 7),(R (R Z3260 u123 123) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z963,Z4033,Z963,Z963⟩,Z1576,Z2254⟩,⟨⟨Z504,Z3506,Z504,Z504⟩,⟨Z1110,Z4103,Z1110,Z1110⟩,Z1749,Z2410⟩,⟨⟨(R u6 Z638 6),Z3898,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1294 u58 58) u154 154),(R (R Z1876 u5 5) u53 53),Z2560⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2829 u53 53),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z845,Z3982,Z845,Z845⟩,Z1494,(R u57 Z2080 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3320,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z995,(R Z4050 u90 90),Z995,Z995⟩,Z1615,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z532,Z3606,Z532,Z532⟩,⟨(R u71 Z1153 71),(R Z4129 u124 124),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1783,Z2430⟩,⟨⟨(R u70 Z676 70),Z3914,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1365,(R u6 Z1914 6),(R (R (R Z2641 u113 113) u119 119) u123 123)⟩⟩,⟨⟨⟨Z141,Z2899,Z141,Z141⟩,⟨Z900,Z4000,Z900,Z900⟩,Z1536,Z2181⟩,⟨⟨(R u1 Z386 1),Z3378,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1037,Z4068,Z1037,Z1037⟩,Z1635,Z2343⟩,⟨⟨Z563,Z3663,Z563,Z563⟩,⟨Z1193,(R Z4145 u126 126),Z1193,Z1193⟩,Z1817,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u71 Z717 71),Z3932,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1386,(R u70 Z1950 70),Z2658⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3072,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z931,(R Z4016 u90 90),Z931,Z931⟩,Z1558,(R Z2221 u123 123)⟩,⟨⟨(R Z468 u90 90),Z3441,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u6 Z1071 6),(R Z4085 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),Z2385⟩,⟨⟨(R Z604 u5 5),Z3757,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 Z1229 57),(R Z4161 u53 53),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1837,Z2484⟩,⟨⟨Z755,(R Z3948 u90 90),Z755,Z755⟩,(R (R Z1424 u90 90) u124 124),(R u71 Z1993 71),(R (R Z2697 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2800 u114 114) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z795 1),(R Z3970 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1479 u89 89) u125 125),Z2045⟩,⟨⟨(R u71 Z301 71),Z3298,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z976 u148 148),Z4038,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1584,(R u106 Z2262 106)⟩,⟨⟨Z512,Z3524,Z512,Z512⟩,⟨(R u7 Z1120 7),Z4107,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1758,Z2414⟩,⟨⟨(R u6 Z647 6),Z3902,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1328,Z1883,(R (R Z2566 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2860,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z856,Z3986,Z856,Z856⟩,Z1500,(R u106 Z2154 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3325,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1000,(R Z4055 u90 90),Z1000,Z1000⟩,Z1621,Z2311⟩,⟨⟨Z538,Z3611,Z538,Z538⟩,⟨Z1170,(R Z4133 u114 114),Z1170,Z1170⟩,Z1794,Z2434⟩,⟨⟨Z686,Z3920,Z686,Z686⟩,(R Z1373 u123 123),(R u6 Z1921 6),(R (R Z2645 u119 119) u123 123)⟩⟩,⟨⟨⟨Z164,Z2903,Z164,Z164⟩,⟨Z907,Z4004,Z907,Z907⟩,Z1540,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u65 Z405 65),Z3385,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1045,(R Z4072 u53 53),Z1045,Z1045⟩,Z1639,(R Z2355 u42 42)⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,⟨Z1200,(R Z4149 u114 114),Z1200,Z1200⟩,(R Z1823 u164 164),Z2467⟩,⟨⟨(R u71 Z726 71),(R Z3936 u126 126),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1390,(R u7 Z1962 7),Z2662⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z939,Z4020,Z939,Z939⟩,Z1562,Z2229⟩,⟨⟨Z480,Z3469,Z480,Z480⟩,⟨(R u6 Z1077 6),Z4089,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,Z2389⟩,⟨⟨Z612,Z3817,Z612,Z612⟩,⟨(R u57 Z1235 57),(R (R Z4165 u124 124) u126 126),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1842,(R u57 Z2490 57)⟩,⟨⟨Z763,Z3952,Z763,Z763⟩,Z1430,(R Z2005 u119 119),(R (R (R Z2748 u113 113) u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z804 1),(R Z3974 u124 124),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1485,Z2054⟩,⟨⟨(R u71 Z309 71),(R (R Z3311 u124 124) u126 126),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z982,Z4042,Z982,Z982⟩,Z1589,Z2276⟩,⟨⟨Z521,Z3550,Z521,Z521⟩,⟨(R u7 Z1127 7),(R Z4111 u126 126),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1769,Z2419⟩,⟨⟨(R u6 Z653 6),Z3906,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1344 u59 59) u155 155),Z1890,Z2606⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2869,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z866,Z3990,Z866,Z866⟩,Z1510,(R u122 (R u106 Z2159 106) 122)⟩,⟨⟨(R u1 Z370 1),Z3352,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,(R Z4059 u90 90),Z1004,Z1004⟩,Z1626,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R Z552 u140 140),Z3635,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1178,(R Z4137 u124 124),Z1178,Z1178⟩,Z1798,Z2439⟩,⟨⟨(R u7 Z695 7),Z3924,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1377,(R u70 Z1935 70),Z2649⟩⟩,⟨⟨⟨Z190,(R Z2908 u119 119),Z190,Z190⟩,⟨Z919,Z4008,Z919,Z919⟩,Z1545,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨Z433,Z3412,Z433,Z433⟩,⟨(R Z1055 u69 69),Z4076,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1649 1),(R u106 Z2360 106)⟩,⟨⟨Z578,Z3703,Z578,Z578⟩,⟨Z1210,(R Z4153 u53 53),Z1210,Z1210⟩,Z1828,Z2471⟩,⟨⟨(R u71 Z732 71),Z3940,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1394,(R u7 Z1971 7),Z2666⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3231,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z948,(R Z4025 u114 114),Z948,Z948⟩,Z1566,Z2233⟩,⟨⟨Z487,Z3488,Z487,Z487⟩,⟨(R u70 Z1093 70),Z4094,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1715 u42 42),Z2394⟩,⟨⟨Z619,Z3824,Z619,Z619⟩,Z1274,Z1848,(R u57 Z2503 57)⟩,⟨⟨Z771,Z3956,Z771,Z771⟩,(R (R Z1450 u61 61) u157 157),Z2019,Z2753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2768,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z781,Z3963,Z781,Z781⟩,Z1456,Z2033⟩,⟨⟨(R u7 Z287 7),Z3247,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z954,(R Z4030 u126 126),Z954,Z954⟩,Z1572,(R u106 Z2250 106)⟩,⟨⟨Z500,Z3500,Z500,Z500⟩,⟨(R u70 Z1102 70),(R Z4099 u124 124),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1742 u114 114),Z2401⟩,⟨⟨(R Z630 u69 69),Z3895,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1291 u58 58) u154 154),Z1857,Z2548⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z824 65),Z3979,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1491,Z2063⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3317,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z992,Z4047,Z992,Z992⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z527,Z3599,Z527,Z527⟩,⟨(R u71 Z1144 71),Z4126,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1777,Z2425⟩,⟨⟨(R u70 Z670 70),Z3911,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1353,(R Z1903 u69 69),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2885 u64 64) u184 184),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z896 u90 90) u114 114),Z3997,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,(R (R Z1533 u90 90) u126 126),(R u106 (R Z2165 u105 105) 106)⟩,⟨⟨(R u1 Z382 1),Z3373,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1032,Z4064,Z1032,Z1032⟩,Z1632,Z2333⟩,⟨⟨Z558,Z3645,Z558,Z558⟩,⟨Z1189,(R Z4142 u53 53),Z1189,Z1189⟩,Z1806,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z704 7),(R Z3929 u53 53),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1382,(R u70 Z1946 70),Z2655⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2927 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z926,Z4013,Z926,Z926⟩,Z1552,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u106 Z451 106),Z3424,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u6 Z1065 6),Z4082,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1658 1),Z2382⟩,⟨⟨Z599,Z3746,Z599,Z599⟩,⟨(R u57 Z1223 57),(R Z4158 u53 53),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1833,Z2480⟩,⟨⟨Z749,Z3945,Z749,Z749⟩,Z1409,(R Z1979 u167 167),Z2692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2777 u53 53),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z789,Z3967,Z789,Z789⟩,(R (R Z1476 u89 89) u125 125),Z2039⟩,⟨⟨(R u7 Z296 7),(R (R Z3261 u119 119) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z972 u148 148),Z4034,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1578,Z2256⟩,⟨⟨Z506,Z3517,Z506,Z506⟩,⟨(R u7 Z1113 7),Z4104,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1751,Z2411⟩,⟨⟨(R u6 Z641 6),Z3899,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1295 u58 58) u154 154),Z1879,(R (R Z2562 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2830 u53 53),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z847,(R Z3983 u90 90),Z847,Z847⟩,Z1496,(R u57 Z2081 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3321,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z996,(R Z4051 u90 90),Z996,Z996⟩,Z1617,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z535,Z3608,Z535,Z535⟩,⟨(R Z1158 u119 119),(R Z4130 u126 126),(R Z1158 u119 119),(R Z1158 u119 119)⟩,Z1784,Z2431⟩,⟨⟨(R u70 Z677 70),Z3915,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1915 6),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩⟩,⟨⟨⟨Z161,Z2900,Z161,Z161⟩,⟨Z902,(R Z4001 u114 114),Z902,Z902⟩,Z1537,Z2183⟩,⟨⟨(R Z391 u137 137),Z3380,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1039,Z4069,Z1039,Z1039⟩,Z1636,Z2345⟩,⟨⟨Z564,Z3666,Z564,Z564⟩,⟨Z1194,Z4146,Z1194,Z1194⟩,(R Z1820 u164 164),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u71 Z720 71),(R Z3933 u124 124),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1387,(R u70 Z1951 70),Z2659⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3178,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z933,Z4017,Z933,Z933⟩,Z1559,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z474,Z3443,Z474,Z474⟩,⟨(R u6 Z1073 6),Z4086,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),Z2386⟩,⟨⟨Z607,Z3769,Z607,Z607⟩,⟨(R u57 Z1231 57),(R Z4162 u124 124),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1838,Z2485⟩,⟨⟨Z758,Z3949,Z758,Z758⟩,(R (R Z1425 u90 90) u124 124),(R u71 Z1997 71),(R (R Z2699 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2801 u114 114) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z798 1),Z3971,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1480 u89 89) u125 125),Z2048⟩,⟨⟨(R u71 Z302 71),Z3299,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z977 u148 148),Z4039,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1585,(R u106 Z2264 106)⟩,⟨⟨Z513,Z3545,Z513,Z513⟩,⟨(R u7 Z1122 7),(R Z4108 u53 53),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1760,Z2415⟩,⟨⟨(R u6 Z648 6),Z3903,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1334,Z1884,(R (R Z2567 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2862,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z858,Z3987,Z858,Z858⟩,Z1502,(R u122 (R u106 Z2155 106) 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3327,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1001,(R (R Z4056 u90 90) u114 114),Z1001,Z1001⟩,Z1622,Z2317⟩,⟨⟨Z544,Z3613,Z544,Z544⟩,⟨Z1172,Z4134,Z1172,Z1172⟩,Z1795,Z2435⟩,⟨⟨(R u7 Z688 7),Z3921,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1374 u89 89) u123 123),(R u6 Z1923 6),(R (R (R Z2646 u113 113) u119 119) u123 123)⟩⟩,⟨⟨⟨Z187,Z2905,Z187,Z187⟩,⟨Z911,(R Z4005 u53 53),Z911,Z911⟩,Z1541,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3386,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1048,Z4073,Z1048,Z1048⟩,Z1640,(R u106 Z2356 106)⟩,⟨⟨Z575,Z3696,Z575,Z575⟩,⟨Z1202,(R (R Z4150 u114 114) u124 124),Z1202,Z1202⟩,(R Z1824 u164 164),Z2468⟩,⟨⟨(R u71 Z727 71),Z3937,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1391,(R u7 Z1965 7),Z2663⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z942,Z4022,Z942,Z942⟩,Z1563,Z2230⟩,⟨⟨Z481,Z3470,Z481,Z481⟩,⟨(R u70 Z1086 70),Z4090,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1696,Z2390⟩,⟨⟨Z613,Z3818,Z613,Z613⟩,⟨Z1237,(R Z4166 u124 124),Z1237,Z1237⟩,Z1843,(R u57 Z2496 57)⟩,⟨⟨Z766,Z3953,Z766,Z766⟩,Z1431,Z2011,(R (R Z2750 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2812,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z806 1),(R Z3975 u126 126),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,Z2059⟩,⟨⟨(R u71 Z310 71),(R (R Z3312 u124 124) u126 126),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z983,(R Z4043 u53 53),Z983,Z983⟩,Z1590,Z2277⟩,⟨⟨Z522,Z3560,Z522,Z522⟩,⟨(R u7 Z1129 7),Z4112,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1772,Z2420⟩,⟨⟨(R u70 Z661 70),(R Z3907 u90 90),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1345 u59 59) u155 155),Z1892,Z2610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2880 u64 64) u184 184),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z868,Z3991,Z868,Z868⟩,(R Z1528 u90 90),(R u122 (R u106 Z2160 106) 122)⟩,⟨⟨(R u1 Z373 1),Z3353,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1005,(R (R Z4060 u90 90) u124 124),Z1005,Z1005⟩,Z1627,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z553 u140 140),Z3637,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1181,(R Z4138 u126 126),Z1181,Z1181⟩,Z1799,Z2444⟩,⟨⟨(R u7 Z697 7),(R Z3925 u114 114),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1378,(R u70 Z1938 70),Z2650⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2909 u119 119),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,(R Z4009 u124 124),Z921,Z921⟩,Z1546,Z2201⟩,⟨⟨(R Z443 u42 42),Z3413,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R Z1056 u69 69),Z4077,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1650 1),(R u106 Z2362 106)⟩,⟨⟨Z579,Z3706,Z579,Z579⟩,⟨Z1212,Z4154,Z1212,Z1212⟩,Z1829,Z2472⟩,⟨⟨Z735,Z3941,Z735,Z735⟩,Z1395,(R u7 Z1974 7),Z2667⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z949,Z4026,Z949,Z949⟩,Z1567,Z2240⟩,⟨⟨Z490,Z3489,Z490,Z490⟩,⟨(R u70 Z1095 70),(R Z4095 u114 114),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1718 u42 42),Z2395⟩,⟨⟨Z622,Z3825,Z622,Z622⟩,Z1277,Z1849,(R Z2511 u53 53)⟩,⟨⟨Z772,Z3959,Z772,Z772⟩,(R (R Z1451 u61 61) u157 157),Z2022,Z2764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2770,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z784,Z3964,Z784,Z784⟩,Z1457,Z2034⟩,⟨⟨(R u7 Z292 7),(R (R (R Z3258 u119 119) u123 123) u125 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z957,Z4031,Z957,Z957⟩,Z1573,(R u106 Z2251 106)⟩,⟨⟨Z501,Z3501,Z501,Z501⟩,⟨(R u70 Z1103 70),(R Z4100 u126 126),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2404⟩,⟨⟨Z633,Z3896,Z633,Z633⟩,(R (R Z1292 u58 58) u154 154),Z1863,Z2551⟩⟩,⟨⟨⟨Z35,Z2824,Z35,Z35⟩,⟨(R u65 Z830 65),Z3980,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1492,(R u57 Z2076 57)⟩,⟨⟨Z315,Z3318,Z315,Z315⟩,⟨Z993,(R Z4048 u90 90),Z993,Z993⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z528,Z3602,Z528,Z528⟩,⟨(R u71 Z1148 71),(R Z4127 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1778,Z2427⟩,⟨⟨(R u70 Z673 70),Z3912,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1354,Z1905,(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2896,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z897 u90 90) u114 114),Z3998,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1534,Z2170⟩,⟨⟨(R u1 Z383 1),Z3375,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1034,Z4065,Z1034,Z1034⟩,Z1633,Z2337⟩,⟨⟨Z559,Z3651,Z559,Z559⟩,⟨Z1190,Z4143,Z1190,Z1190⟩,Z1812,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u7 Z706 7),(R Z3930 u53 53),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1384,(R u70 Z1947 70),Z2656⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2928 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z928,Z4014,Z928,Z928⟩,Z1553,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u106 Z454 106),Z3425,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u6 Z1067 6),(R Z4083 u114 114),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1659 1),Z2383⟩,⟨⟨(R Z601 u5 5),Z3749,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1225 57),(R (R Z4159 u53 53) u124 124),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1834,Z2482⟩,⟨⟨Z751,Z3946,Z751,Z751⟩,Z1418,(R u71 Z1988 71),(R (R Z2694 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z790,Z3968,Z790,Z790⟩,(R (R Z1477 u89 89) u125 125),Z2042⟩,⟨⟨(R u7 Z297 7),(R (R Z3262 u119 119) u123 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z973 u148 148),Z4035,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1579,Z2258⟩,⟨⟨Z507,Z3519,Z507,Z507⟩,⟨(R u7 Z1116 7),Z4105,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1752,Z2412⟩,⟨⟨(R u6 Z642 6),Z3900,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1322,Z1880,(R (R Z2563 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2832 u53 53),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z849,(R Z3984 u90 90),Z849,Z849⟩,Z1497,(R u57 Z2083 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3322,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z998,(R Z4053 u90 90),Z998,Z998⟩,Z1619,Z2304⟩,⟨⟨Z536,Z3609,Z536,Z536⟩,⟨Z1163,Z4131,Z1163,Z1163⟩,Z1786,Z2432⟩,⟨⟨(R u70 Z679 70),Z3916,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1918 6),(R (R Z2643 u113 113) u119 119)⟩⟩,⟨⟨⟨Z162,Z2901,Z162,Z162⟩,⟨Z903,(R Z4002 u114 114),Z903,Z903⟩,Z1538,Z2185⟩,⟨⟨(R u65 Z396 65),Z3382,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,(R Z4070 u114 114),Z1041,Z1041⟩,Z1637,(R Z2351 u42 42)⟩,⟨⟨Z566,Z3670,Z566,Z566⟩,⟨Z1196,(R Z4147 u114 114),Z1196,Z1196⟩,(R Z1821 u164 164),Z2464⟩,⟨⟨(R u71 Z721 71),(R Z3934 u124 124),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1388,Z1952,Z2660⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z935,Z4018,Z935,Z935⟩,Z1560,Z2223⟩,⟨⟨Z477,Z3445,Z477,Z477⟩,⟨(R u6 Z1074 6),(R Z4087 u124 124),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1679 65),Z2387⟩,⟨⟨Z609,Z3811,Z609,Z609⟩,⟨(R u57 Z1232 57),(R Z4163 u126 126),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1839,Z2486⟩,⟨⟨Z760,Z3950,Z760,Z760⟩,(R (R Z1427 u90 90) u124 124),(R u71 Z1999 71),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2804 u114 114) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z800 1),Z3972,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1481,Z2049⟩,⟨⟨(R u71 Z303 71),Z3300,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z979,Z4040,Z979,Z979⟩,Z1586,Z2267⟩,⟨⟨Z516,Z3546,Z516,Z516⟩,⟨(R u7 Z1124 7),Z4109,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1763,Z2416⟩,⟨⟨(R u6 Z650 6),Z3904,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1336,Z1886,Z2594⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2863,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z860,Z3988,Z860,Z860⟩,Z1505,(R u106 Z2156 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3328,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1002,(R Z4057 u90 90),Z1002,Z1002⟩,Z1623,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z550 u140 140),Z3632,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1174,(R Z4135 u53 53),Z1174,Z1174⟩,Z1796,Z2436⟩,⟨⟨(R u7 Z691 7),Z3922,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1375,(R u6 Z1924 6),Z2647⟩⟩,⟨⟨⟨Z188,(R Z2906 u119 119),Z188,Z188⟩,⟨Z913,(R Z4006 u53 53),Z913,Z913⟩,Z1543,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨Z421,Z3388,Z421,Z421⟩,⟨(R Z1051 u69 69),(R Z4074 u124 124),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),Z2357⟩,⟨⟨Z576,Z3697,Z576,Z576⟩,⟨Z1204,(R (R Z4151 u114 114) u126 126),Z1204,Z1204⟩,(R Z1825 u164 164),Z2469⟩,⟨⟨(R u71 Z729 71),Z3938,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1392,(R u7 Z1967 7),Z2664⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z945,Z4023,Z945,Z945⟩,Z1564,Z2231⟩,⟨⟨Z484,Z3471,Z484,Z484⟩,⟨(R u70 Z1089 70),Z4092,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1699,Z2392⟩,⟨⟨Z616,Z3820,Z616,Z616⟩,⟨Z1270,(R Z4167 u126 126),Z1270,Z1270⟩,Z1846,(R u57 Z2497 57)⟩,⟨⟨Z768,Z3954,Z768,Z768⟩,Z1434,Z2016,(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z808 1),(R Z3976 u126 126),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1487,Z2060⟩,⟨⟨(R u71 Z311 71),(R (R Z3313 u124 124) u126 126),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z984,Z4044,Z984,Z984⟩,Z1593,Z2280⟩,⟨⟨Z524,Z3582,Z524,Z524⟩,⟨(R u7 Z1130 7),Z4123,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1773,Z2421⟩,⟨⟨(R u70 Z664 70),(R Z3908 u90 90),(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1346 u59 59) u155 155),Z1895,Z2613⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2881 u64 64) u184 184),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z870,Z3992,Z870,Z870⟩,(R (R Z1529 u90 90) u126 126),(R u106 Z2161 106)⟩,⟨⟨(R u1 Z376 1),Z3355,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z4061 u90 90) u126 126),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1628,Z2329⟩,⟨⟨Z554,Z3641,Z554,Z554⟩,⟨Z1184,Z4139,Z1184,Z1184⟩,Z1800,Z2446⟩,⟨⟨(R u7 Z700 7),(R Z3926 u114 114),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1379,(R u70 Z1940 70),Z2651⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2910 u119 119),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z923,(R Z4010 u124 124),Z923,Z923⟩,Z1547,Z2203⟩,⟨⟨(R Z446 u42 42),Z3415,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨Z1057,Z4078,Z1057,Z1057⟩,(R u1 Z1653 1),(R u106 Z2366 106)⟩,⟨⟨Z580,Z3742,Z580,Z580⟩,⟨Z1213,(R Z4155 u124 124),Z1213,Z1213⟩,Z1830,Z2475⟩,⟨⟨Z739,Z3942,Z739,Z739⟩,Z1400,(R u7 Z1976 7),Z2679⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z950,(R Z4027 u53 53),Z950,Z950⟩,Z1569,Z2241⟩,⟨⟨Z493,Z3491,Z493,Z493⟩,⟨(R u70 Z1097 70),Z4096,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u106 Z1721 106),Z2396⟩,⟨⟨Z625,Z3854,Z625,Z625⟩,Z1280,Z1850,Z2542⟩,⟨⟨Z775,Z3960,Z775,Z775⟩,(R (R Z1452 u61 61) u157 157),Z2023,Z2765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2771,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z786,(R Z3965 u114 114),Z786,Z786⟩,Z1462,Z2035⟩,⟨⟨(R u7 Z294 7),(R (R (R Z3259 u119 119) u123 123) u125 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z958,(R Z4032 u90 90),Z958,Z958⟩,Z1575,(R u106 Z2253 106)⟩,⟨⟨Z503,Z3505,Z503,Z503⟩,⟨Z1105,Z4101,Z1105,Z1105⟩,Z1748,Z2409⟩,⟨⟨(R u6 Z635 6),Z3897,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1293 u58 58) u154 154),(R (R Z1875 u5 5) u53 53),Z2554⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2828 u53 53),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z840 u89 89) u113 113),Z3981,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1493,(R u57 Z2078 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3319,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z994,(R Z4049 u90 90),Z994,Z994⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z529,Z3603,Z529,Z529⟩,⟨(R u71 Z1150 71),Z4128,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1780,Z2429⟩,⟨⟨(R u70 Z674 70),Z3913,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1356,(R u6 Z1912 6),Z2630⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2897,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3999,Z898,Z898⟩,Z1535,Z2179⟩,⟨⟨(R u1 Z385 1),Z3376,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1035,Z4067,Z1035,Z1035⟩,Z1634,Z2339⟩,⟨⟨Z560,Z3661,Z560,Z560⟩,⟨Z1191,(R Z4144 u124 124),Z1191,Z1191⟩,Z1814,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z714 71),Z3931,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1385,(R u70 Z1949 70),Z2657⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z929,Z4015,Z929,Z929⟩,Z1555,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u106 Z460 106),Z3427,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u6 Z1069 6),Z4084,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1661 u161 161),Z2384⟩,⟨⟨(R Z602 u5 5),Z3756,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1226 57),(R (R Z4160 u53 53) u126 126),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1835,Z2483⟩,⟨⟨Z752,(R Z3947 u90 90),Z752,Z752⟩,(R (R Z1423 u90 90) u124 124),(R u71 Z1991 71),(R (R Z2695 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z792,(R Z3969 u53 53),Z792,Z792⟩,(R Z1478 u125 125),Z2043⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3263 u119 119) u123 123) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z975 u148 148),Z4036,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1581,(R u106 Z2260 106)⟩,⟨⟨Z510,Z3521,Z510,Z510⟩,⟨(R u7 Z1118 7),(R Z4106 u114 114),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1754,Z2413⟩,⟨⟨(R u6 Z644 6),Z3901,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1327,Z1881,(R (R Z2565 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2859,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z854,Z3985,Z854,Z854⟩,Z1499,(R Z2086 u42 42)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3323,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z999,(R Z4054 u90 90),Z999,Z999⟩,Z1620,Z2306⟩,⟨⟨Z537,Z3610,Z537,Z537⟩,⟨Z1168,Z4132,Z1168,Z1168⟩,Z1789,Z2433⟩,⟨⟨Z682,Z3919,Z682,Z682⟩,(R (R Z1372 u89 89) u123 123),(R u6 Z1920 6),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨Z163,Z2902,Z163,Z163⟩,⟨Z905,Z4003,Z905,Z905⟩,Z1539,Z2188⟩,⟨⟨(R u65 Z399 65),Z3384,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,Z4071,Z1043,Z1043⟩,Z1638,(R Z2354 u42 42)⟩,⟨⟨Z569,Z3689,Z569,Z569⟩,⟨Z1198,(R (R Z4148 u53 53) u114 114),Z1198,Z1198⟩,(R Z1822 u164 164),Z2466⟩,⟨⟨(R u71 Z723 71),(R Z3935 u126 126),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1389,Z1958,Z2661⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z937,Z4019,Z937,Z937⟩,Z1561,Z2228⟩,⟨⟨Z478,Z3446,Z478,Z478⟩,⟨(R u6 Z1076 6),(R Z4088 u126 126),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1687 u105 105) u113 113),Z2388⟩,⟨⟨Z610,Z3816,Z610,Z610⟩,⟨(R u57 Z1234 57),Z4164,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1841,Z2487⟩,⟨⟨Z761,Z3951,Z761,Z761⟩,Z1428,(R u71 Z2002 71),(R (R (R Z2747 u113 113) u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2805 u114 114) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z802 1),(R Z3973 u124 124),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1482,Z2051⟩,⟨⟨(R u71 Z308 71),Z3310,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z981,(R Z4041 u114 114),Z981,Z981⟩,Z1587,(R Z2274 u124 124)⟩,⟨⟨Z519,Z3547,Z519,Z519⟩,⟨(R u7 Z1126 7),(R Z4110 u124 124),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1768,Z2418⟩,⟨⟨(R u6 Z651 6),Z3905,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1339,Z1889,Z2598⟩⟩,⟨⟨⟨Z88,Z2865,Z88,Z88⟩,⟨Z863,Z3989,Z863,Z863⟩,Z1509,(R u122 (R u106 Z2157 106) 122)⟩,⟨⟨Z368,Z3351,Z368,Z368⟩,⟨Z1003,(R (R Z4058 u53 53) u90 90),Z1003,Z1003⟩,Z1624,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z551 u140 140),Z3633,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1176,Z4136,Z1176,Z1176⟩,Z1797,Z2437⟩,⟨⟨(R u7 Z694 7),Z3923,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1376,(R u6 Z1925 6),Z2648⟩⟩,⟨⟨⟨Z189,(R Z2907 u119 119),Z189,Z189⟩,⟨Z916,Z4007,Z916,Z916⟩,Z1544,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨Z424,Z3390,Z424,Z424⟩,⟨(R Z1053 u69 69),(R Z4075 u126 126),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),Z2359⟩,⟨⟨Z577,Z3701,Z577,Z577⟩,⟨Z1207,(R Z4152 u114 114),Z1207,Z1207⟩,Z1826,Z2470⟩,⟨⟨(R u71 Z730 71),Z3939,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1393,(R u7 Z1968 7),Z2665⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3211,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z947,Z4024,Z947,Z947⟩,Z1565,Z2232⟩,⟨⟨Z486,Z3472,Z486,Z486⟩,⟨(R u70 Z1091 70),Z4093,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1705,Z2393⟩,⟨⟨Z618,Z3823,Z618,Z618⟩,Z1271,Z1847,(R u57 Z2502 57)⟩,⟨⟨Z769,Z3955,Z769,Z769⟩,(R Z1449 u157 157),Z2017,(R (R (R Z2752 u113 113) u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2814,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z814 u145 145),Z3977,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1488,Z2061⟩,⟨⟨(R u71 Z312 71),(R Z3315 u124 124),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z986,(R Z4045 u124 124),Z986,Z986⟩,Z1595,Z2283⟩,⟨⟨Z525,Z3585,Z525,Z525⟩,⟨(R u71 Z1139 71),Z4124,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1774,Z2422⟩,⟨⟨(R u70 Z667 70),Z3909,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1347 u59 59) u155 155),(R Z1900 u69 69),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2883 u64 64) u184 184),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z872,Z3995,Z872,Z872⟩,(R (R Z1530 u90 90) u126 126),(R u122 (R u106 Z2162 106) 122)⟩,⟨⟨(R u1 Z377 1),Z3359,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4062 u90 90),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1629,Z2331⟩,⟨⟨Z555,Z3642,Z555,Z555⟩,⟨Z1186,(R Z4140 u114 114),Z1186,Z1186⟩,Z1801,Z2448⟩,⟨⟨(R u7 Z701 7),Z3927,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1380,(R u70 Z1941 70),Z2652⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2911,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z924,(R Z4011 u126 126),Z924,Z924⟩,Z1549,Z2205⟩,⟨⟨(R Z447 u42 42),Z3417,(R Z447 u42 42),(R Z447 u42 42)⟩,⟨(R u6 Z1060 6),Z4080,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1655 1),(R u106 Z2368 106)⟩,⟨⟨Z590,Z3743,Z590,Z590⟩,⟨Z1214,(R Z4156 u126 126),Z1214,Z1214⟩,Z1831,Z2476⟩,⟨⟨Z745,Z3943,Z745,Z745⟩,Z1406,(R u7 Z1977 7),Z2680⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z951,Z4028,Z951,Z951⟩,Z1570,Z2242⟩,⟨⟨Z495,Z3495,Z495,Z495⟩,⟨(R u70 Z1099 70),(R Z4097 u53 53),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u106 Z1724 106),Z2398⟩,⟨⟨(R Z627 u69 69),Z3866,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1281,Z1851,Z2545⟩,⟨⟨Z777,Z3961,Z777,Z777⟩,(R (R Z1453 u61 61) u157 157),Z2025,Z2766⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312411 ok2312411)
