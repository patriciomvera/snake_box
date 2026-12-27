import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2314595 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 128108474212521) (lf 286725) (lf 286725)) (node (lf 1008894837821472912) (lf 3277151) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 68723839311931) (lf 50583441014804)) (node (node (lf 918828892453732484) (lf 140203907735727) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727649128487) (lf 12482723847) (lf 57727649128487) (lf 57727649128487)) (lf 4765294659) (lf 414381199000682522)) (node (node (lf 47830836371475) (lf 68726725247036) (lf 47830836371475) (lf 47830836371475)) (node (lf 3154468903) (lf 131951596797976) (lf 3154468903) (lf 3154468903)) (lf 48933703852103) (lf 123710025162959)) (node (node (lf 837756402579759250) (lf 3211535) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 279253966913945638) (lf 136353804124246) (lf 279253966913945638) (lf 279253966913945638)) (lf 5436465227) (lf 486445941139210276))) (node (node (node (lf 1597587) (lf 130857723052202) (lf 1597587) (lf 1597587)) (node (lf 2751766563) (lf 3219847) (lf 2751766563) (lf 2751766563)) (lf 103916332482716) (lf 122060287959190)) (node (node (lf 1433759) (lf 62129722499121) (lf 1433759) (lf 1433759)) (node (lf 101716705222793) (lf 16107044871) (lf 101716705222793) (lf 101716705222793)) (lf 5167947843) (lf 6241869853)) (node (node (lf 6715326495144419672198) (lf 69826371108926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040583343) (lf 139649252048936) (lf 16040583343) (lf 16040583343)) (lf 128106595147913) (lf 9371954918370892693662)) (node (node (lf 12684861595) (lf 3244321) (lf 12684861595) (lf 12684861595)) (node (lf 3825655833) (lf 126459138850916) (lf 3825655833) (lf 3825655833)) (lf 16040714443) (lf 468430992672604198))) (node (node (node (lf 581639) (lf 16175177933) (lf 581639) (lf 581639)) (node (lf 1026915284114751620) (lf 12483338298) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 69823216705591) (lf 8120967257)) (node (node (lf 3422724115) (lf 141303419117745) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 524305) (lf 102816082649251) (lf 102816082649251)) (lf 1026932878649892996) (lf 139103322218701)) (node (node (lf 101715631349911) (lf 141304358904033) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849705) (lf 119859250413626) (lf 132503030849705) (lf 132503030849705)) (lf 13893214411) (lf 141302345490653)) (node (node (lf 6375596059) (lf 3211569) (lf 6375596059) (lf 6375596059)) (lf 66524279021593) (lf 101553901350691461298487312) (lf 57731273498665))) (node (node (node (lf 630801) (lf 62129856897071) (lf 630801) (lf 630801)) (node (lf 100616656707747) (lf 16107217008) (lf 100616656707747) (lf 100616656707747)) (lf 860289795624386718) (lf 123709622395033)) (node (node (lf 172051) (lf 17249018089) (lf 172051) (lf 172051)) (node (lf 11879686315) (lf 16643981329) (lf 11879686315) (lf 11879686315)) (lf 118210990497987) (lf 69825498701855)) (node (node (lf 32437673615379) (lf 3260675) (lf 32437673615379) (lf 32437673615379)) (node (lf 4094058533) (lf 16912449600) (lf 4094058533) (lf 4094058533)) (lf 7315529805) (lf 6913040483)) (node (node (lf 35736342749209) (lf 3227975) (lf 35736342749209) (lf 35736342749209)) (lf 279256166205571098) (lf 679955) (lf 66527500509225)))) (node (node (node (node (lf 548871) (lf 136904835670185) (lf 548871) (lf 548871)) (node (lf 3422855203) (lf 3309923) (lf 3422855203) (lf 3422855203)) (lf 68723570860077) (lf 52232641372183)) (node (node (lf 385031) (lf 17114718415) (lf 385031) (lf 385031)) (node (lf 3837174995301750325284) (lf 13422362631) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 5033746499) (lf 121510733373595)) (node (node (lf 84023517438318590189256710) (lf 141304224653533) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468967) (lf 100066832859176) (lf 7449468967) (lf 7449468967)) (lf 3246987285079943315464) (lf 140202833862815)) (node (node (lf 2214830107) (lf 3326223) (lf 2214830107) (lf 2214830107)) (node (lf 279253416822489110) (lf 125358956118106) (lf 279253416822489110) (lf 279253416822489110)) (lf 5302214727) (lf 15638241445))) (node (node (node (lf 73733) (lf 68727060930661) (lf 73733) (lf 73733)) (node (lf 6778298403) (lf 1106053) (lf 6778298403) (lf 6778298403)) (lf 1564735) (lf 1777753)) (node (node (lf 1187857) (lf 508967238280806448) (lf 1187857) (lf 1187857)) (node (lf 8560118005452542083208) (lf 16912449543) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505183301) (lf 8389402717)) (node (node (lf 18143619768341) (lf 141304358756543) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688745) (lf 117659958689846) (lf 62125695688745) (lf 62125695688745)) (lf 128107668971721) (lf 53332690051153)) (node (node (lf 14832378013) (lf 3227941) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023607) (lf 139653278580836) (lf 66524816023607) (lf 66524816023607)) (lf 8781650092566125297862) (lf 128108608413863))) (node (node (node (lf 1630343) (lf 15906676909) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 13422862408) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672799) (lf 8120901657)) (node (node (lf 5570224147) (lf 9445818464107209818288) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 14362001425) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834058006599) (lf 1135030266232520860)) (node (node (lf 101715094446217) (lf 141303956250849) (lf 101715094446217) (lf 101715094446217)) (node (lf 1080961229026295952) (lf 131953878499386) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 120410416439491) (lf 141302345490593)) (node (node (lf 10805829787) (lf 3277117) (lf 10805829787) (lf 10805829787)) (lf 136901614297241) (lf 132506252353743) (lf 66527500755017))) (node (node (node (lf 630813) (lf 69826438291503) (lf 630813) (lf 630813)) (node (lf 127005875314855) (lf 16912523388) (lf 127005875314855) (lf 127005875314855)) (lf 1144019320927797406) (lf 1117015867454570648)) (node (node (lf 237589) (lf 16712016057) (lf 237589) (lf 237589)) (node (lf 11879686309) (lf 17046683665) (lf 11879686309) (lf 11879686309)) (lf 127008023060679) (lf 69825364451407)) (node (node (lf 10404368998033204142098) (lf 3350935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825508373) (lf 123158724870216) (lf 3825508373) (lf 3825508373)) (lf 14027432139) (lf 6913024035)) (node (node (lf 53328528777241) (lf 3195211) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559963) (lf 6107586627) (lf 128108608659625)))) (node (node (node (node (lf 9518817198302440767492) (lf 9150666052579047833768) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644097059) (lf 3342701) (lf 6644097059) (lf 6644097059)) (lf 8389140541) (lf 396364601467912214)) (node (node (lf 647215) (lf 9372026984762097385646) (lf 647215) (lf 647215)) (node (lf 128104447402149) (lf 14630469639) (lf 128104447402149) (lf 128104447402149)) (lf 3615931174303144902723) (lf 999920078253801626)) (node (node (lf 118207768879251) (lf 16980353213) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 117659019165736) (lf 11879702695) (lf 11879702695)) (lf 114912455614661) (lf 140202699612367)) (node (node (lf 2214830101) (lf 3277079) (lf 2214830101) (lf 2214830101)) (node (lf 104465954168998) (lf 138553095848026) (lf 104465954168998) (lf 104465954168998)) (lf 7449731143) (lf 61029942616103))) (node (node (node (lf 1122437) (lf 68727060930605) (lf 1122437) (lf 1122437)) (node (lf 6778363941) (lf 1187973) (lf 6778363941) (lf 6778363941)) (lf 69823350956091) (lf 5973401625)) (node (node (lf 663569) (lf 132507192074449) (lf 663569) (lf 663569)) (node (lf 25841543503907) (lf 10200743953) (lf 25841543503907) (lf 25841543503907)) (lf 112713432342723) (lf 8389369933)) (node (node (lf 48932092846103) (lf 140754602934462) (lf 48932092846103) (lf 48932092846103)) (node (lf 62126769446957) (lf 126456051843126) (lf 62126769446957) (lf 62126769446957)) (lf 8560226109437932765320) (lf 53332689952801)) (node (node (lf 8117414157133615939732) (lf 3227943) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362543129) (lf 139653412798566) (lf 4362543129) (lf 4362543129)) (lf 62127843434569) (lf 1071984270166769830))) (node (node (node (lf 79791760533807327459983364) (lf 132507057823949) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724199971) (lf 14630821978) (lf 30239724199971) (lf 30239724199971)) (lf 96114251522628260181950494) (lf 66526426767385)) (node (node (lf 10134659219) (lf 811059) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 15033171985) (lf 4094009387) (lf 4094009387)) (lf 56630151012419) (lf 53332690034775)) (node (node (lf 7969714099905612644488) (lf 1157564758855909600) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 417811) (lf 13422362688) (lf 417811) (lf 417811)) (lf 981897982156300482) (lf 141302345441489)) (node (node (lf 10671579287) (lf 3309887) (lf 10671579287) (lf 10671579287)) (lf 136351858475160) (lf 132506252353737) (lf 62129454227529))) (node (node (node (lf 1417361) (lf 16175194343) (lf 1417361) (lf 1417361)) (node (lf 127005875364007) (lf 1105937) (lf 127005875364007) (lf 127005875364007)) (lf 35738356162593) (lf 1794139)) (node (node (lf 85772108734596) (lf 1153058409375531192) (lf 85772108734596) (lf 85772108734596)) (node (lf 15906218149) (lf 102264782405656) (lf 15906218149) (lf 15906218149)) (lf 127008023109831) (lf 105784551419033653416149022)) (node (node (lf 120407194837147) (lf 3260681) (lf 120407194837147) (lf 120407194837147)) (node (lf 30789681315860) (lf 136352864600136) (lf 30789681315860) (lf 30789681315860)) (lf 14027432133) (lf 59930162520133)) (node (node (lf 87046200935750735069642768) (lf 3178833) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 104466222637210) (lf 5570600981) (lf 136904835915977)))) (node (node (node (node (lf 1204359) (lf 15906463915) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 3309935) (lf 11476967587) (lf 11476967587)) (lf 8389107741) (lf 122610110881943)) (node (node (lf 1695889) (lf 62129856946225) (lf 1695889) (lf 1695889)) (node (lf 128105521160359) (lf 15301640199) (lf 128105521160359) (lf 128105521160359)) (lf 111063963566275) (lf 6510321755)) (node (node (lf 100615985488019) (lf 69826438225983) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 126455112319016) (lf 12819226795) (lf 12819226795)) (lf 128107132035271) (lf 9371954918371161194702)) (node (node (lf 6241361941) (lf 3244315) (lf 6241361941) (lf 6241361941)) (node (lf 104465886920854) (lf 131956428636256) (lf 104465886920854) (lf 104465886920854)) (lf 14966989007) (lf 61029808136231))) (node (node (node (lf 1105927) (lf 13429788193594314162220) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 11275378728) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956079) (lf 66526426882121)) (node (node (lf 1712273) (lf 141303419347121) (lf 1712273) (lf 1712273)) (node (lf 11745468587) (lf 12214255633) (lf 11745468587) (lf 11745468587)) (lf 918844288368394372) (lf 139103322218715)) (node (node (lf 3246879176145877778440) (lf 141304359002353) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 91882494649641645491191824) (lf 139650191573046) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1663051) (lf 436900847076114464)) (node (node (lf 4228128799) (lf 3244331) (lf 4228128799) (lf 4228128799)) (node (lf 8120639513) (lf 138555109113976) (lf 8120639513) (lf 8120639513)) (lf 62128917192781) (lf 1908841))) (node (node (node (lf 7379382255801213173892) (lf 9298240007367613317292) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88858040197222780681601030) (lf 15301910628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866543) (lf 136903762043081)) (node (node (lf 1220629) (lf 2040037) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 15435874321) (lf 7315267629) (lf 7315267629)) (lf 98531217785703672605851654) (lf 53332690001999)) (node (node (lf 7969822190145161560200) (lf 3195139) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840803) (lf 15301640256) (lf 3959840803) (lf 3959840803)) (lf 6241755211) (lf 9445746397716005191840)) (node (node (lf 14966579351) (lf 3227973) (lf 14966579351) (lf 14966579351)) (lf 33539064487963) (lf 8855446076609906933904) (lf 57731139051561))) (node (node (node (lf 1679493) (lf 140203907735783) (lf 1679493) (lf 1679493)) (node (lf 8486322024707295297670) (lf 11274616839) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 292768064666468384) (lf 423388948615282762)) (node (node (lf 30238650343447) (lf 8389492796) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719403) (lf 119856968712216) (lf 3288719403) (lf 3288719403)) (lf 8486466157489772093574) (lf 123710025195735)) (node (node (lf 102815008776339) (lf 3260685) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307680295) (lf 123159664394326) (lf 34638307680295) (lf 34638307680295)) (lf 15906480325) (lf 486445941139456068)) (node (node (lf 123705863954585) (lf 3277149) (lf 123705863954585) (lf 123705863954585)) (lf 1548349) (lf 50583441129540) (lf 132506789388489))))) (node (node (node (node (node (lf 548869) (lf 136905372803273) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 3318163) (lf 1335331) (lf 1335331)) (lf 4094124077) (lf 1761367)) (node (node (lf 253969) (lf 17114718439) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 12483354682) (lf 26940786647049) (lf 26940786647049)) (lf 5033730115) (lf 423388398255423514)) (node (node (lf 47832446984211) (lf 17249050861) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243499) (lf 136349643374616) (lf 4228243499) (lf 4228243499)) (lf 44535120453641) (lf 140202833862871)) (node (node (lf 981871590655615122) (lf 3244303) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 279253966913945622) (lf 138552827412566) (lf 279253966913945622) (lf 279253966913945622)) (lf 5436465223) (lf 15906709733))) (node (node (node (lf 1597603) (lf 15839346858) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 57349) (lf 55528088969251) (lf 55528088969251)) (lf 138551150198956) (lf 118761685827734)) (node (node (lf 1695903) (lf 508967238281003088) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 16107233392) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505150531) (lf 68725718605901)) (node (node (lf 7895918115861830975622) (lf 69826371108926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8781505959783715651750) (lf 102266795671606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107132035269) (lf 9371950412022486253726)) (node (node (lf 14832345243) (lf 3277089) (lf 14832345243) (lf 14832345243)) (node (lf 8120639543) (lf 131956697071716) (lf 8120639543) (lf 8120639543)) (lf 14966972615) (lf 495453140528185382))) (node (node (node (lf 1122439) (lf 16175177901) (lf 1122439) (lf 1122439)) (node (lf 1026915284316102788) (lf 524293) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 69823216705583) (lf 6510288921)) (node (node (lf 5570207763) (lf 9445818464107210014928) (lf 5570207763) (lf 5570207763)) (node (lf 11745452195) (lf 1187904) (lf 11745452195) (lf 11745452195)) (lf 1630279) (lf 139103322218653)) (node (node (lf 119307817394327) (lf 141304224751857) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030833321) (lf 123157785346106) (lf 132503030833321) (lf 132503030833321)) (lf 120410282221763) (lf 141302345490649)) (node (node (lf 4228112407) (lf 3260721) (lf 4228112407) (lf 4228112407)) (lf 94300641436780481776779288) (lf 114912858317001) (lf 66528037642343))) (node (node (node (lf 237573) (lf 69826572574799) (lf 237573) (lf 237573)) (node (lf 127004935774371) (lf 16643981317) (lf 127004935774371) (lf 127004935774371)) (lf 1144019321196298414) (lf 136904298930329)) (node (node (lf 1946361877) (lf 17249018073) (lf 1946361877) (lf 1946361877)) (node (lf 11611234469) (lf 16644186232) (lf 11611234469) (lf 11611234469)) (lf 127007083520195) (lf 52232909938767)) (node (node (lf 50031738740763) (lf 3285391) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094058517) (lf 17046683712) (lf 4094058517) (lf 4094058517)) (lf 6241755205) (lf 6778806339)) (node (node (lf 53328528793625) (lf 3260743) (lf 53328528793625) (lf 53328528793625)) (lf 270248416591036442) (lf 6107619411) (lf 132506789404901)))) (node (node (node (node (lf 286739) (lf 9150666052579048063176) (lf 286739) (lf 286739)) (node (lf 6644080675) (lf 3178861) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 423386749323591750)) (node (node (lf 647175) (lf 17114718383) (lf 647175) (lf 647175)) (node (lf 3837174991453258285064) (lf 13422878792) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 5570617411) (lf 122610245001371)) (node (node (lf 84023517546408279781031942) (lf 141304224522429) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449600047) (lf 102265856147496) (lf 7449600047) (lf 7449600047)) (lf 3837319124235667931144) (lf 122610245099727)) (node (node (lf 1946378261) (lf 3162391) (lf 1946378261) (lf 1946378261)) (node (lf 105015777091751) (lf 126458467762266) (lf 105015777091751) (lf 105015777091751)) (lf 6375989323) (lf 15906676901))) (node (node (node (lf 172037) (lf 62129722662989) (lf 172037) (lf 172037)) (node (lf 3020234789) (lf 139269) (lf 3020234789) (lf 3020234789)) (lf 35738356244535) (lf 6510288983)) (node (node (lf 139273) (lf 508967238012370992) (lf 139273) (lf 139273)) (node (lf 8560118009301034123400) (lf 16912539772) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6778593349) (lf 6510321693)) (node (node (lf 31337759301653) (lf 140203773386943) (lf 31337759301653) (lf 31337759301653)) (node (lf 62126769446959) (lf 119858981978166) (lf 62126769446959) (lf 62126769446959)) (lf 128107668906121) (lf 53332690051105)) (node (node (lf 12684861589) (lf 3309861) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136297) (lf 131956831289446) (lf 66524279136297) (lf 66524279136297)) (lf 1712209) (lf 131407143297191))) (node (node (node (lf 1122313) (lf 16980484301) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 14362001413) (lf 30239724216359) (lf 30239724216359)) (lf 96111964126363120197550110) (lf 66526963769417)) (node (node (lf 3422773267) (lf 9445818464106941382832) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 14362484822) (lf 1417261) (lf 1417261)) (lf 56630151028807) (lf 1135028616763637916)) (node (node (lf 119309428007061) (lf 1157564759124410608) (lf 119309428007061) (lf 119309428007061)) (node (lf 450611) (lf 136351925076026) (lf 450611) (lf 450611)) (lf 13893198019) (lf 141302345474265)) (node (node (lf 10805829783) (lf 3162431) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 123709085556937) (lf 66527500754985))) (node (node (node (lf 630829) (lf 13503521126143398363182) (lf 630829) (lf 630829)) (node (lf 100617059360931) (lf 17046683653) (lf 100617059360931) (lf 100617059360931)) (lf 35738356260913) (lf 1117012018962432152)) (node (node (lf 86321931657363) (lf 16711884985) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 17046839422) (lf 12685025453) (lf 12685025453)) (lf 118211393151171) (lf 69825364451359)) (node (node (lf 10404369013426501156891) (lf 3178761) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4093943829) (lf 125357748158536) (lf 4093943829) (lf 4093943829)) (lf 13758980293) (lf 13060754226330580041762)) (node (node (lf 53330676293661) (lf 3244363) (lf 53330676293661) (lf 53330676293661)) (lf 103916399583387) (lf 6107586579) (lf 136905372803303)))) (node (node (node (node (lf 1204357) (lf 9150666052578913616040) (lf 1204357) (lf 1204357)) (node (lf 6644129827) (lf 3162479) (lf 6644129827) (lf 6644129827)) (lf 68723839311917) (lf 423386749323493398)) (node (node (lf 9961593105864873607174) (lf 1974385) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222823) (lf 14630838362) (lf 101716705222823) (lf 101716705222823)) (lf 13356277955) (lf 120960977551514)) (node (node (lf 100615985504407) (lf 139104127525053) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 119858042454056) (lf 12819243183) (lf 12819243183)) (lf 128106595147973) (lf 140202699612319)) (node (node (lf 4093911069) (lf 3326231) (lf 4093911069) (lf 4093911069)) (node (lf 104465954168982) (lf 139652607492186) (lf 104465954168982) (lf 104465954168982)) (lf 7449862223) (lf 61029808365639))) (node (node (node (lf 1220741) (lf 68726792429645) (lf 1220741) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 10200743941) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356211759) (lf 53332287348809)) (node (node (lf 1187977) (lf 132507191877809) (lf 1187977) (lf 1187977)) (node (lf 1342097980676988962) (lf 10201735192) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125907571876035) (lf 8389369885)) (node (node (lf 18143619751945) (lf 1153061708313116862) (lf 18143619751945) (lf 18143619751945)) (node (lf 62126769446953) (lf 131953610063926) (lf 62126769446953) (lf 62126769446953)) (lf 8560262138234951729288) (lf 53332555735073)) (node (node (lf 1302559) (lf 3309863) (lf 1302559) (lf 1302559)) (node (lf 8120705081) (lf 136355548954736) (lf 8120705081) (lf 8120705081)) (lf 62128917192783) (lf 127558852591782))) (node (node (node (lf 79791760605864921497911300) (lf 132507057823917) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003266595) (lf 15033171973) (lf 56628003266595) (lf 56628003266595)) (lf 105015911309487) (lf 123709622509769)) (node (node (lf 10403094675) (lf 679987) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 15033573472) (lf 7315234859) (lf 7315234859)) (lf 56630687883331) (lf 53332690034767)) (node (node (lf 7969822190145161576596) (lf 1157563659344281824) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959873587) (lf 14362001472) (lf 3959873587) (lf 3959873587)) (lf 1679437) (lf 141302345441441)) (node (node (lf 12819095707) (lf 3350935) (lf 12819095707) (lf 12819095707)) (lf 136351858360472) (lf 8265082710607389065360) (lf 62129454227497))) (node (node (node (lf 1679505) (lf 17114734831) (lf 1679505) (lf 1679505)) (node (lf 6715398561535624495238) (lf 1187975) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738221944865) (lf 52233044189259)) (node (node (lf 1237015) (lf 2072701) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 10201071640) (lf 15906349229) (lf 15906349229)) (lf 7896134315035445444742) (lf 105785658228184424664121374)) (node (node (lf 102814874558611) (lf 3178765) (lf 102814874558611) (lf 102814874558611)) (node (lf 32988704571412) (lf 138551887888456) (lf 32988704571412) (lf 32988704571412)) (lf 14832771277) (lf 59930162520101)) (node (node (lf 87046201075363972919820304) (lf 3211601) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 855787295844155546) (lf 6241853461) (lf 136904835915945)))) (node (node (node (node (lf 1335431) (lf 16040681643) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 3342703) (lf 11476983971) (lf 11476983971)) (lf 95509714830349899919622172) (lf 119311441649815)) (node (node (lf 1302663) (lf 62129856913457) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 15301927012) (lf 128104984289445) (lf 128104984289445)) (lf 1613893) (lf 68725987057755)) (node (node (lf 118208171532435) (lf 8523726942) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452267) (lf 131952670539816) (lf 16040452267) (lf 16040452267)) (lf 114912455614601) (lf 8265145767599913156766)) (node (node (lf 6241624093) (lf 3277083) (lf 6241624093) (lf 6241624093)) (node (lf 1515577) (lf 136354475212896) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 495453140528414790))) (node (node (node (lf 73735) (lf 13429788191944442740780) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 12214255621) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956063) (lf 48934106505241)) (node (node (lf 1204243) (lf 132507057660081) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 12215001142) (lf 102815948431523) (lf 102815948431523)) (lf 8412634141899923931268) (lf 123709890977949)) (node (node (lf 3246879176145877762056) (lf 141304359002337) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 91882494649641645356941328) (lf 12482773050) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1486230763086635074) (lf 436900846807679008)) (node (node (lf 6375612447) (lf 3260715) (lf 6375612447) (lf 6375612447)) (node (lf 35737953443865) (lf 139654620758136) (lf 35737953443865) (lf 35737953443865)) (lf 62128917192777) (lf 62129454243941))) (node (node (node (lf 7379454313395251101828) (lf 1957999) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811084653856798556166) (lf 15435874309) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866527) (lf 119311441666201)) (node (node (lf 1677893651) (lf 2072805) (lf 1677893651) (lf 1677893651)) (node (lf 4094009381) (lf 15436226662) (lf 4094009381) (lf 4094009381)) (lf 98531217821735768226848774) (lf 69825498701911)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 15435874368) (lf 3959840787) (lf 3959840787)) (lf 7315497035) (lf 9445746397716005126304)) (node (node (lf 14966841503) (lf 3342661) (lf 14966841503) (lf 14966841503)) (lf 2287666513556575436826) (lf 712787) (lf 66528037642313))) (node (node (node (lf 1417373) (lf 132507192058063) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 11275395112) (lf 1384489) (lf 1384489)) (lf 292768064398032928) (lf 3468402267056396386330)) (node (node (lf 47830836387863) (lf 8389361724) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719399) (lf 123155503644696) (lf 3288719399) (lf 3288719399)) (lf 8486466157489704943750) (lf 123710025195727)) (node (node (lf 120407194820755) (lf 3293453) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638307680279) (lf 125358687682646) (lf 34638307680279) (lf 34638307680279)) (lf 15906611405) (lf 486445941139456036)) (node (node (lf 123705863938201) (lf 3342685) (lf 123705863938201) (lf 123705863938201)) (lf 4362575931) (lf 50583441129492) (lf 132506789388457))))) (node (node (node (node (node (lf 155655) (lf 136905372803241) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 3342687) (lf 2617548835) (lf 2617548835)) (lf 4094124061) (lf 52232641470535)) (node (node (lf 385041) (lf 16040911055) (lf 385041) (lf 385041)) (node (lf 57727649128485) (lf 524295) (lf 57727649128485) (lf 57727649128485)) (lf 5570601027) (lf 122610379350219)) (node (node (lf 47832447049751) (lf 17249050845) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468971) (lf 138548666662936) (lf 7449468971) (lf 7449468971)) (lf 44535120437257) (lf 123710025162911)) (node (node (lf 981886983952621714) (lf 3260687) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 252231819058266134) (lf 139652339056726) (lf 252231819058266134) (lf 252231819058266134)) (lf 6376005711) (lf 130307766132933))) (node (node (node (lf 873787397950718084) (lf 15973564586) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3020202019) (lf 1105925) (lf 3020202019) (lf 3020202019)) (lf 138551150198940) (lf 999917878962077846)) (node (node (lf 1695919) (lf 508967238281003056) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 16643981319) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6778560579) (lf 68725718605853)) (node (node (lf 7896026205551422750854) (lf 141304358887647) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1450033) (lf 12214337590) (lf 1450033) (lf 1450033)) (lf 128107668906181) (lf 1843297)) (node (node (lf 10805813397) (lf 3178789) (lf 10805813397) (lf 10805813397)) (node (lf 35737953558569) (lf 136354743648356) (lf 35737953558569) (lf 35737953558569)) (lf 16040714439) (lf 495452590436827174))) (node (node (node (lf 1237127) (lf 16980484325) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 1089600) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 8120901705)) (node (node (lf 1812127763) (lf 9445818464107210014896) (lf 1812127763) (lf 1812127763)) (node (lf 12550791339) (lf 13422362641) (lf 12550791339) (lf 12550791339)) (lf 47833655337027) (lf 1135030266232520908)) (node (node (lf 101715094462601) (lf 141304224751841) (lf 101715094462601) (lf 101715094462601)) (node (lf 797232803100295312) (lf 125356808634426) (lf 797232803100295312) (lf 797232803100295312)) (lf 13758980291) (lf 141302345490641)) (node (node (lf 6375596055) (lf 3309873) (lf 6375596055) (lf 6375596055)) (lf 101717107875993) (lf 123709085573321) (lf 62129454243913))) (node (node (node (lf 630789) (lf 69826572574767) (lf 630789) (lf 630789)) (node (lf 100617059377319) (lf 16644087928) (lf 100617059377319) (lf 100617059377319)) (lf 1144019321196298398) (lf 136903761928345)) (node (node (lf 1946361877) (lf 17249018041) (lf 1946361877) (lf 1946361877)) (node (lf 12684992683) (lf 16912449553) (lf 12684992683) (lf 12684992683)) (lf 118211393167559) (lf 69825364451415)) (node (node (lf 50031738707987) (lf 3293443) (lf 50031738707987) (lf 50031738707987)) (node (lf 3422855189) (lf 117661166649416) (lf 3422855189) (lf 3422855189)) (lf 7315497029) (lf 6778806307)) (node (node (lf 53330676293663) (lf 3342663) (lf 53330676293663) (lf 53330676293663)) (lf 279255615845777434) (lf 5839151171) (lf 136904835916005)))) (node (node (node (node (lf 548883) (lf 9150666052579048063144) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 3195245) (lf 2886000675) (lf 2886000675)) (lf 4362575917) (lf 3468384250458863616022)) (node (node (lf 385055) (lf 140203773452495) (lf 385055) (lf 385055)) (node (lf 3837174995301750325256) (lf 14362001415) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 6644359235) (lf 122060556427466)) (node (node (lf 87421443301523) (lf 16980484317) (lf 87421443301523) (lf 87421443301523)) (node (lf 4058562945784431853606) (lf 11274813480) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 3837319128084159971336) (lf 140202699612375)) (node (node (lf 4093878299) (lf 3211543) (lf 4093878299) (lf 4093878299)) (node (lf 101717107859607) (lf 131956025983066) (lf 101717107859607) (lf 101717107859607)) (lf 7449731147) (lf 1062977070777794724))) (node (node (node (lf 303109) (lf 62129722662957) (lf 303109) (lf 303109)) (node (lf 55528357437477) (lf 1187845) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244527) (lf 5973401673)) (node (node (lf 270353) (lf 508966138500743216) (lf 270353) (lf 270353)) (node (lf 8560118009301034107016) (lf 17046683655) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6778626117) (lf 68725987057741)) (node (node (lf 18143619768329) (lf 140754603065566) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416605737) (lf 123157516910646) (lf 35737416605737) (lf 35737416605737)) (lf 8560262142083443769540) (lf 53332690018385)) (node (node (lf 14832345237) (lf 3162407) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136281) (lf 136354877866086) (lf 66524279136281) (lf 66524279136281)) (lf 44535523156041) (lf 130857454854342))) (node (node (node (lf 40134926082057) (lf 16980484269) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 14362386518) (lf 56628003282983) (lf 56628003282983)) (lf 96114251527134608856825886) (lf 53332287234073)) (node (node (lf 5570256915) (lf 9445818463007429755056) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 14630469649) (lf 3288703019) (lf 3288703019)) (lf 56630687899719) (lf 1135030266232406172)) (node (node (lf 101715631349897) (lf 1157564759124410592) (lf 101715631349897) (lf 101715631349897)) (node (lf 483379) (lf 138550948364346) (lf 483379) (lf 483379)) (lf 14698537163) (lf 141302345474257)) (node (node (lf 12819112095) (lf 3211583) (lf 12819112095) (lf 12819112095)) (lf 101717040758936) (lf 132505178579145) (lf 57731273269289))) (node (node (node (lf 9887797121271134814212) (lf 13503584177088541343790) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338427555) (lf 17046741118) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260897) (lf 9150593986187843141784)) (node (node (lf 83572884127876) (lf 141303956185305) (lf 83572884127876) (lf 83572884127876)) (node (lf 15906250925) (lf 92369177608216) (lf 15906250925) (lf 15906250925)) (lf 127007486173379) (lf 69825364418639)) (node (node (lf 87421711769747) (lf 3211529) (lf 87421711769747) (lf 87421711769747)) (node (lf 32989107339300) (lf 126457259802696) (lf 32989107339300) (lf 32989107339300)) (lf 14832738507) (lf 1876069)) (node (node (lf 53330676293657) (lf 3260747) (lf 53330676293657) (lf 53330676293657)) (lf 105015911211163) (lf 6241804357) (lf 132506789404873)))) (node (node (node (node (lf 1335429) (lf 16040960203) (lf 1335429) (lf 1335429)) (node (lf 3615787041520735256611) (lf 3211631) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311901) (lf 423386199232135190)) (node (node (lf 1302673) (lf 62129856946281) (lf 1302673) (lf 1302673)) (node (lf 97318121824393) (lf 15033171975) (lf 97318121824393) (lf 97318121824393)) (lf 13624713411) (lf 122060489179290)) (node (node (lf 118208171548823) (lf 1153060608667254972) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 123156577386536) (lf 16040468655) (lf 16040468655)) (lf 110514274869385) (lf 140202699579599)) (node (node (lf 6241394717) (lf 3162395) (lf 6241394717) (lf 6241394717)) (node (lf 101167352037526) (lf 125359358771296) (lf 101167352037526) (lf 101167352037526)) (lf 14027448523) (lf 61029808365607))) (node (node (node (lf 1351813) (lf 68726792429613) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 10201636888) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211743) (lf 66526963769431)) (node (node (lf 1319057) (lf 141303419347177) (lf 1319057) (lf 1319057)) (node (lf 1342104577880981547) (lf 11274616849) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 125907840311491) (lf 105181121531399715726917660)) (node (node (lf 3246879176145877778452) (lf 140203706269886) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 91880723694654925561987088) (lf 136351656640566) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262142083443769480) (lf 436900847076180048)) (node (node (lf 2214846491) (lf 3162411) (lf 2214846491) (lf 2214846491)) (node (lf 3825541145) (lf 138554572243056) (lf 3825541145) (lf 3825541145)) (lf 53331750395977) (lf 1071984270166769830))) (node (node (node (lf 110512261243017) (lf 139104396091597) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540137507) (lf 15033475168) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309471) (lf 136904298930391)) (node (node (lf 10403111059) (lf 6577340466) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 15301640209) (lf 3288703013) (lf 3288703013)) (lf 56630687948871) (lf 69825498701915)) (node (node (lf 7969822186296669536392) (lf 3162371) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691405347) (lf 14630469696) (lf 3691405347) (lf 3691405347)) (lf 5436448843) (lf 9445746397716005191888)) (node (node (lf 14966579355) (lf 3178821) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 8855378520966094717072) (lf 66527500738633))) (node (node (node (lf 1286277) (lf 16175194319) (lf 1286277) (lf 1286277)) (node (lf 8486285992611741450374) (lf 10200743943) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 292768064666533936) (lf 52233044189211)) (node (node (lf 30238247673875) (lf 68726792364093) (lf 30238247673875) (lf 30238247673875)) (node (lf 8707709976289488486564) (lf 109961363914776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486430125394151096454) (lf 105785658228184424395685918)) (node (node (lf 120407060603027) (lf 3195149) (lf 120407060603027) (lf 120407060603027)) (node (lf 32989107224596) (lf 139651399532616) (lf 32989107224596) (lf 32989107224596)) (lf 15906513101) (lf 55531981545509)) (node (node (lf 88521357631641) (lf 3342673) (lf 88521357631641) (lf 88521357631641)) (lf 103366643761306) (lf 5973254165) (lf 128108608430249)))) (node (node (node (node (lf 1597575) (lf 15973843146) (lf 1597575) (lf 1597575)) (node (lf 93469629776035) (lf 3252619) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021037) (lf 122609976533143)) (node (node (lf 1433735) (lf 62129856716849) (lf 1433735) (lf 1433735)) (node (lf 101716168319113) (lf 15435874311) (lf 101716168319113) (lf 101716168319113)) (lf 4899512387) (lf 6241869901)) (node (node (lf 118209782145171) (lf 8523726910) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226791) (lf 136350717116456) (lf 12819226791) (lf 12819226791)) (lf 128107668906183) (lf 9371954918371161194654)) (node (node (lf 10805813403) (lf 3178785) (lf 10805813403) (lf 10805813403)) (node (lf 4362543159) (lf 138553498501216) (lf 4362543159) (lf 4362543159)) (lf 13893198023) (lf 495453140528414758))) (node (node (node (lf 188423) (lf 16175177957) (lf 188423) (lf 188423)) (node (lf 774711505958748292) (lf 12214902838) (lf 774711505958748292) (lf 774711505958748292)) (lf 34638576148527) (lf 66526426882073)) (node (node (lf 1543675923) (lf 141303419314385) (lf 1543675923) (lf 1543675923)) (node (lf 11611234467) (lf 12482723857) (lf 11611234467) (lf 11611234467)) (lf 1026930679425286276) (lf 139103053766861)) (node (node (lf 119307280507029) (lf 141304358969585) (lf 119307280507029) (lf 119307280507029)) (node (lf 97318524526761) (lf 109963645616186) (lf 97318524526761) (lf 97318524526761)) (lf 1486237360290627659) (lf 436899747296051232)) (node (node (lf 2080595991) (lf 3309867) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023593) (lf 139654889193596) (lf 66524816023593) (lf 66524816023593)) (lf 101553310987325458780586000) (lf 66527500755045))) (node (node (node (lf 237585) (lf 69826572574823) (lf 237585) (lf 237585)) (node (lf 88859811120685952352403462) (lf 15436128358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551833775) (lf 136903762043033)) (node (node (lf 1677893651) (lf 16913465572) (lf 1677893651) (lf 1677893651)) (node (lf 7315234853) (lf 16107044881) (lf 7315234853) (lf 7315234853)) (lf 98531217821735768159698950) (lf 53332690001951)) (node (node (lf 32437539397651) (lf 3227907) (lf 32437539397651) (lf 32437539397651)) (node (lf 3825623077) (lf 16107044928) (lf 3825623077) (lf 3825623077)) (lf 5436448837) (lf 9445746397715736690848)) (node (node (lf 8191210140627843104918) (lf 3162439) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636650) (lf 745555) (lf 66528037642281))) (node (node (node (lf 1679517) (lf 132507192058031) (lf 1679517) (lf 1679517)) (node (lf 26940786663461) (lf 12214255623) (lf 26940786663461) (lf 26940786663461)) (lf 292766964886405152) (lf 423388948615282714)) (node (node (lf 47832447000599) (lf 68726725247036) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228259887) (lf 125354526933016) (lf 4228259887) (lf 4228259887)) (lf 1646665) (lf 140202833862875)) (node (node (lf 120409073901723) (lf 3326221) (lf 120409073901723) (lf 120409073901723)) (node (lf 30239992635415) (lf 126458199326806) (lf 30239992635415) (lf 30239992635415)) (lf 8707854109071898132676) (lf 468429893160960036)) (node (node (lf 725166411895472272) (lf 3162463) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738222026797) (lf 48384015106068) (lf 136904835899593))))) (node (node (node (node (node (lf 286727) (lf 132506789159081) (lf 286727) (lf 286727)) (node (lf 2885984291) (lf 3228003) (lf 2885984291) (lf 2885984291)) (lf 8389107771) (lf 47834326425623)) (node (node (lf 647185) (lf 16040911023) (lf 647185) (lf 647185)) (node (lf 2066251531580122365960) (lf 1105984) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 6644342851) (lf 122610379350171)) (node (node (lf 84022336846697872777953286) (lf 17249050813) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243495) (lf 139648178307096) (lf 4228243495) (lf 4228243495)) (lf 3837319128084159971396) (lf 140202833862863)) (node (node (lf 1286173) (lf 3293455) (lf 1286173) (lf 1286173)) (node (lf 279253966913847318) (lf 123159932829786) (lf 279253966913847318) (lf 279253966913847318)) (lf 7449747535) (lf 15638241477))) (node (node (node (lf 1089541) (lf 1941613) (lf 1089541) (lf 1089541)) (node (lf 55528357404707) (lf 1089543) (lf 55528357404707) (lf 55528357404707)) (lf 138551150084252) (lf 122060220711062)) (node (node (lf 927837191354318982) (lf 4169459615997977296944) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 16644104312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5167980613) (lf 6510321741)) (node (node (lf 1253401) (lf 141304358887615) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 109963377180726) (lf 35737416622121) (lf 35737416622121)) (lf 128106595131529) (lf 53332690051161)) (node (node (lf 12684894365) (lf 3195173) (lf 12684894365) (lf 12684894365)) (node (lf 35737953558553) (lf 138553766936676) (lf 35737953558553) (lf 35737953558553)) (lf 16040845519) (lf 131407277777095))) (node (node (node (lf 1368199) (lf 15906676941) (lf 1368199) (lf 1368199)) (node (lf 30239321546787) (lf 13422362629) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672815) (lf 5973286937)) (node (node (lf 3422740499) (lf 8892402629997261095088) (lf 3422740499) (lf 3422740499)) (node (lf 12550758563) (lf 13422960712) (lf 12550758563) (lf 12550758563)) (lf 56629748359235) (lf 1008927827197264028)) (node (node (lf 119309428007063) (lf 141304224686305) (lf 119309428007063) (lf 119309428007063)) (node (lf 1080961229026328720) (lf 126456320278586) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14698520779) (lf 123710025113761)) (node (node (lf 6375858207) (lf 3227961) (lf 6375858207) (lf 6375858207)) (lf 136901614297257) (lf 132505178595529) (lf 62129454243881))) (node (node (node (lf 368669) (lf 69826438291535) (lf 368669) (lf 368669)) (node (lf 127005338443943) (lf 16912449541) (lf 127005338443943) (lf 127005338443943)) (lf 1144019321196232862) (lf 1117015867454570696)) (node (node (lf 204821) (lf 16712016089) (lf 204821) (lf 204821)) (node (lf 15906218155) (lf 16912621692) (lf 15906218155) (lf 15906218155)) (lf 127007486189767) (lf 52232909938719)) (node (node (lf 10404224882845128286226) (lf 3326211) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4094107669) (lf 119860189937736) (lf 4094107669) (lf 4094107669)) (lf 7315628109) (lf 6913024067)) (node (node (lf 35736342732825) (lf 3162443) (lf 35736342732825) (lf 35736342732825)) (lf 105016045559979) (lf 5839151123) (lf 128108608659657)))) (node (node (node (node (lf 548899) (lf 9150634525732254580904) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 3309933) (lf 3422871587) (lf 3422871587)) (lf 4362575901) (lf 423386749323591702)) (node (node (lf 647199) (lf 140203773452463) (lf 647199) (lf 647199)) (node (lf 3837174995301750308872) (lf 14362402902) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 6644392003) (lf 122060556427418)) (node (node (lf 100615582834835) (lf 16980484285) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 109962437656616) (lf 11879702699) (lf 11879702699)) (lf 3837319128084159954952) (lf 122610245099679)) (node (node (lf 6241361947) (lf 3227927) (lf 6241361947) (lf 6241361947)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (lf 6375989319) (lf 1892455))) (node (node (node (lf 565253) (lf 68727060930637) (lf 565253) (lf 565253)) (node (lf 6778331173) (lf 1089553) (lf 6778331173) (lf 6778331173)) (lf 35738356244511) (lf 8120901719)) (node (node (lf 401425) (lf 141303419363561) (lf 401425) (lf 401425)) (node (lf 1400875) (lf 17046757502) (lf 1400875) (lf 1400875)) (lf 97926681079912863791333380) (lf 68725987057693)) (node (node (lf 48930482233367) (lf 140754603065534) (lf 48930482233367) (lf 48930482233367)) (node (lf 62125695672361) (lf 125356540198966) (lf 62125695672361) (lf 62125695672361)) (lf 7969930299079227113608) (lf 53332690018337)) (node (node (lf 14832607389) (lf 3211559) (lf 14832607389) (lf 14832607389)) (node (lf 4362543145) (lf 138553901154406) (lf 4362543145) (lf 4362543145)) (lf 53331750412361) (lf 130857454854310))) (node (node (node (lf 79790579942186610048679940) (lf 139104396091621) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540153895) (lf 14630469637) (lf 56628540153895) (lf 56628540153895)) (lf 96114251527134608588390430) (lf 66526963769369)) (node (node (lf 3025491222364862709779) (lf 811091) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3020251173) (lf 14630920282) (lf 3020251173) (lf 3020251173)) (lf 47834057990211) (lf 1826911)) (node (node (lf 6789122479188201341064) (lf 1157564759124345056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 417827) (lf 139650460008506) (lf 417827) (lf 417827)) (lf 14698504387) (lf 141302345474209)) (node (node (lf 14966595743) (lf 3277119) (lf 14966595743) (lf 14966595743)) (lf 136351858475176) (lf 132506252353741) (lf 66528037642341))) (node (node (node (lf 1286289) (lf 13503584176538181550126) (lf 1286289) (lf 1286289)) (node (lf 127005875298467) (lf 1187847) (lf 127005875298467) (lf 127005875298467)) (lf 35738356228145) (lf 1117015867454455960)) (node (node (lf 85771907383428) (lf 141303956185273) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684992677) (lf 100065759117336) (lf 12684992677) (lf 12684992677)) (lf 127008023044291) (lf 69825364418591)) (node (node (lf 102815008792731) (lf 3227913) (lf 102815008792731) (lf 102815008792731)) (node (lf 32989107339284) (lf 131954818023496) (lf 32989107339284) (lf 32989107339284)) (lf 15906480331) (lf 57731139264549)) (node (node (lf 87045020344130017658339344) (lf 3342667) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 104466222637226) (lf 6241804309) (lf 132506789404841)))) (node (node (node (node (lf 1597573) (lf 16040960171) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 3285391) (lf 11208532131) (lf 11208532131)) (lf 8389107757) (lf 122610110881991)) (node (node (lf 1433745) (lf 62129856946257) (lf 1433745) (lf 1433745)) (node (lf 128104984289447) (lf 15033491552) (lf 128104984289447) (lf 128104984289447)) (lf 13624729795) (lf 1810525)) (node (node (lf 118209782161559) (lf 2089087) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 125355600674856) (lf 11745452199) (lf 11745452199)) (lf 119311039013063) (lf 140202699579551)) (node (node (lf 4093878293) (lf 3195163) (lf 4093878293) (lf 4093878293)) (node (lf 855785096552431766) (lf 126458870415456) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448519) (lf 56631493189671))) (node (node (node (lf 1613957) (lf 13429734148748914294828) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 11274616837) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956087) (lf 53332287348761)) (node (node (lf 1450129) (lf 132507057856721) (lf 1450129) (lf 1450129)) (node (lf 102816082665643) (lf 11275477032) (lf 102816082665643) (lf 102816082665643)) (lf 125907840344261) (lf 123709890977997)) (node (node (lf 3246879172297385738248) (lf 141304359002361) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 91882494582086001678942224) (lf 138550679928886) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262142083443753096) (lf 436900847076180000)) (node (node (lf 2214846487) (lf 3195179) (lf 2214846487) (lf 2214846487)) (node (lf 8120639529) (lf 139654083887216) (lf 8120639529) (lf 8120639529)) (lf 62127843418185) (lf 130857387475110))) (node (node (node (lf 6198790635083801870468) (lf 139104396091565) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540203047) (lf 15301640197) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866551) (lf 123709622509721)) (node (node (lf 84672462880915) (lf 2072825) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094042157) (lf 15302008932) (lf 4094042157) (lf 4094042157)) (lf 98530627489893313900199942) (lf 53332690034719)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691405331) (lf 15033172032) (lf 3691405331) (lf 3691405331)) (lf 5167996997) (lf 8302034753247350751392)) (node (node (lf 12819095703) (lf 3195205) (lf 12819095703) (lf 12819095703)) (lf 34638710399003) (lf 8855446076609906966672) (lf 66527500738601))) (node (node (node (lf 1417349) (lf 16175194287) (lf 1417349) (lf 1417349)) (node (lf 8486322024707362447494) (lf 10201653272) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 292768064666533920) (lf 51133398278171)) (node (node (lf 47830433718291) (lf 8389492828) (lf 47830433718291) (lf 47830433718291)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (lf 8486466154191170060422) (lf 105785658223678075989245982)) (node (node (lf 120409073885339) (lf 3244301) (lf 120409073885339) (lf 120409073885339)) (node (lf 1499191) (lf 119861129461846) (lf 1499191) (lf 1499191)) (lf 14832738501) (lf 59930162274341)) (node (node (lf 123705863954589) (lf 3195229) (lf 123705863954589) (lf 123705863954589)) (lf 104466155389082) (lf 6241689621) (lf 136905372803301)))) (node (node (node (node (lf 1335443) (lf 15973843114) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 3187075) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 122060287959238)) (node (node (lf 1695879) (lf 62129722695729) (lf 1695879) (lf 1695879)) (node (lf 128105521160357) (lf 15436144742) (lf 128105521160357) (lf 128105521160357)) (lf 55530236715075) (lf 8389369947)) (node (node (lf 118209782210711) (lf 8523595838) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452263) (lf 138549740404776) (lf 16040452263) (lf 16040452263)) (lf 119310502125705) (lf 9371954918371161129118)) (node (node (lf 10537361557) (lf 3211553) (lf 10537361557) (lf 10537361557)) (node (lf 3825655849) (lf 139653010145376) (lf 3825655849) (lf 3825655849)) (lf 14966972619) (lf 4058752127208773959718))) (node (node (node (lf 319495) (lf 16980517101) (lf 319495) (lf 319495)) (node (lf 1026913085091496068) (lf 12482723845) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 34638576148511) (lf 6510288969)) (node (node (lf 1812111379) (lf 141303419314353) (lf 1812111379) (lf 1812111379)) (node (lf 12550774955) (lf 12483436602) (lf 12550774955) (lf 12550774955)) (lf 1026932878448541828) (lf 139103053766813)) (node (node (lf 88520954929289) (lf 141304358969569) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030849709) (lf 117660227125306) (lf 132503030849709) (lf 132503030849709)) (lf 113813212455107) (lf 123710025212121)) (node (node (lf 4228112411) (lf 3178801) (lf 4228112411) (lf 4228112411)) (lf 66524816023577) (lf 101553901283135817486237712) (lf 57731273498697))) (node (node (node (lf 368657) (lf 62129856897103) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 16107044869) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833759) (lf 136904298930377)) (node (node (lf 1946329107) (lf 2039929) (lf 1946329107) (lf 1946329107)) (node (lf 7315365933) (lf 16107315312) (lf 7315365933) (lf 7315365933)) (lf 113812943986883) (lf 69825498701903)) (node (node (lf 50031738724379) (lf 3252619) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825623061) (lf 16643981376) (lf 3825623061) (lf 3825623061)) (lf 6241787981) (lf 9445746396616225063072)) (node (node (lf 1318945) (lf 3211591) (lf 1318945) (lf 1318945)) (lf 279256166205636634) (lf 680003) (lf 62129453998121))) (node (node (node (lf 1679533) (lf 140203907735759) (lf 1679533) (lf 1679533)) (node (lf 26940786663433) (lf 12214919222) (lf 26940786663433) (lf 26940786663433)) (lf 1597507) (lf 423388948615217178)) (node (node (lf 30238650327059) (lf 68726725247036) (lf 30238650327059) (lf 30238650327059)) (node (lf 7449485359) (lf 126454038577176) (lf 7449485359) (lf 7449485359)) (lf 44535120453701) (lf 123710025195679)) (node (node (lf 120409073868947) (lf 3162383) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307581975) (lf 131955757547606) (lf 34638307581975) (lf 34638307581975)) (lf 1695823) (lf 486444291670442020)) (node (node (lf 1008894837821505680) (lf 3211615) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 35738222026781) (lf 50583038361620) (lf 136904835899561))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32aa692c131146600b4015839b1a49356e4668315118534de67c8d371ab30ecc5214d578f721eca69bcd371935355643d87ac98fb188c31085a301e631f269bccf91a6e353e3178a4a9a6f18a467c8131146603cc320864514a6291c69b8d4f00aa28dc6a987cb1a2a296a6a9c0f3005a00ac014837105160d2c12283951475353e0ab87490c4134de0798ceb149e353c51b85dd19f200bc01585ff0d3e299c4a38d369aa3216c48d4d4f826228cc016802b1a4b0f146924d4d848a1eda6a5c62f1991350e26187b69a7309141c04d3794be290c690c02d00521f7469c4cf994c6350c67c8d371a41352612283949a430e6c0988a3311e2235c31486631a4133e66a18a6314860e6c1ce8a3b19f2292c46c88d714ae299c6a48a5312922fd452f4d498c56332267cc131146603cc5168a250cba33e269bc8d714ce236452b87b9005e00b469b4d4790e6313a69bcd370f0220a452f4d458db634ea6a1cd4314c531f663d8a3f18fa0e4a6a1c8d714ce34fc2088a429a83217448d4d3f805a00ac1ba4d3d8822322a69dc437123d34e6199828e9a6f1ee43f587f71931273e049844b130a285c4e74d35848a1e8a699c4cd0f3534c64138cb7855e207a098c131196e298c1dc8c9b805a00ac1b888d3193533c62c28cf093fb287c4fe4989940a25a60498969131134be490847b1a5b227439d4d2b88523342694c40707bd349e2dd873a996f32dc0988cc899f7178c368867c99db10a41c94cb7949604c40798ced196e0e6c67d83a1147533b6525813119da32de32a8cb714a533b66768a429a4b32a451d4d23995628ea690ca53196a299a68fc4c30d9e189265ac02f005632d264ac6cf192933b6525813101e6347c6768a529a3f00ac01481ed027504c631881309a3305fc1fb413182623462428c8510101337641e88c68263292c079813119ba28ea68ec8671235337666e8d1d14b53376314862309d2337268ec62919f60f1c51b88d914ae1f046474131826232aa68dc41108ed34663248a629a2f1b7c4904d1589d2188a674c85519d1344e3b088d49a232174687c7610f3534363b087a09a171d8442e87bb0f39342613487ae9a0f115c1f84d0590d22472681c715111a24b2680c4e90f5933fe1cd839299fb09141cc4cfb945a289467cc6210c460e541c981db0b4633de18e80a699eb130c3cd4cf38dbe1cec678c587123533be329862099db318c5278ceb8df21882674c8570101339e18d83f699cb1c0c4984ce389d21892670c3f907e1337e1a98380932b287c4ca4cdd8c8e291a66dc1db08d1336648f85931239335e386868e99ab024c0b48981132f28844cb4cd390521eec62c4cd18db6247a667c429123d333630585911235332e431891a999300bc0158cbe998f1c1c6614cc58b922322661c889125933062088374997f176c2fe4cbd880223ea65dc70b1973153434a4cb7805e00ac46b8a67196b1aa43004cb38d9e246a658c879125d32be1348394995b1b3c48f4cab805a00ac654c34b06e1329e36a891e994b1c3c3134ca387f60f72650c8731259327e1e38394993b153c34a4c9b805e00ac2fe4c9994ae323c52d4c978b76143a64ac4c30c4d324e42e891c991f1d846474c91919e17f2647c02f005a1df2646c70d0c4d258e4b1816899171a6c47d4c8989961e6a643c957136a0aca642c3091239320e2148398945728ac0008a23012609744c189b1943a26c2640c8710f5d31fe1cc8c7d945a289422a8453014d31ee1a68c7698f3234c2fe4c77805a00ac1b84c7589aa182c639c5930f3531c646c8a5698df13a43d94c6d805a00a41474c6b930631a650e89e098cb024c632898098cf178c37184d50c1531964ad89b70565318e017802b0bba17f24ddc02f0052318a4b1c99b12c626ec1594c638a16160c2874c61942e26ea62fc34d080e0db262ec7670bca235262dc4ab0ef931663b0877a98a316946284c57911e16940534c55858e2092629c8711049314619080a6989f24f44964c4d8ade1a4a625c24f0f39312643f8c47927224b2622c10502062f8a621c8db1729310622d8717126930fe06c8370987b0fc40ed868e987705fc3474c39894a1de261bc0fd070530d61278380986715ec40e4c31920a24b2617c6290c3e2f0a616c92b07e130ae49c8c2990e624ba613c9590021300e00882311805309635e8080984711641fb4c21883e2ff260fc81f104a0bcc2b78080983b0c7410e4c1b91ae2e7260cc9371261305e445881e982b01b40f889751442267a609c981182301b4607c95b12e930364ab80e1181725540084c098a9e208a603c0e9180b0044601c06d12aa287c4b94c018f9e1dea5ffc97f143e27c25fec84d109602025fdc54d17f31c443464bf7888224725fac82917e7104447c4bf18b4618743904bef89d2187a5f6c4ab16d12fae26f8be98a9212625f3c90512612f964968935120a0fb43474be384aa095c5f0c01101262564510898097bf26040494bdd81b2035a5edc49510392f661e2815697af045c3114bd589d22f4e13487b297a32f445bc864b16c92f4631a863916d12f3e593863916512f361d183b316492f2e5e48ba5175a1eec5d94bc997922e843e18ba297931ef43e78baa978f2dec31a8b9497872f0c5e2c6410c5e2de25e1cb810c562e6a5e0c181002602025dfc03301a6067c0c080950101) (ReplayFast.packedGroup 6 0xe02737c84f0f862b7a736c383188a0e02735c983012539a62668610831b398456785e30c521a5c0c68dc90bf238143308ac71ccf12ac4f3c8db15ad063656785e30c52182c0548a2d0d2e2b9c47b88fb0cf219f42ad818d05be1624244806d12e6287c4f3853a9ccb2b6c731c8831259398603780730d8d397e49c8ca09bb7216c6ed484f817202dc3dc884e9cbb1fec55b4e5b891214ea72cc42b1585395e2978ac69cab03cc1c14e53858e0fda728c8290ef1393e34a8e4d90360fda725c87312a539261178ab69c8f101c47d4e3f817202dc71f4e45880e23fa721c82710e62322720c7ed0ff22b6c3b08ad69c7f21cc4654e3d870a23443ce4e3b9122207271cc82711ed38de41488f69c6b100455f4e33816a02cc08b83c902ad38c621483809c5f16ec32587349c5b0d2c1b64e2b898637426eec9391bb938a623687369c4f193c6f64741845e316239fc07300de1cfc3a087030e1a1b1a712c22f0ef9388e05c80b71196242446349138fd6232a3a0caeb0e82244c039806f0d8e1a14367890d1c43354440e4e1f904e1de270ec4e915b531ae26b8c6b0125386e05c80b309d21fc432c85349c33039c1b84e178c7e38562dd87349c2708bc1b6491395d6244c5614e11817202dc41f88cc9c1f19246b94e0d8cf2246c29c8dff90b62072489c73f0df22b3c2ee87410d9e1a5c33e86791236247c0ad853910b610a42188abf07e2244c40e4c2d822e055a3a0c73f00e601bc36686f90d951cfe04c80950e821cfc390495f87e22afa3a0c07300de1d0436686fd0d951d0604a80990e7e1c6c34386850ce22b2c5698dff0d9e1a5c05b80b3012e01c446b88db120a24344888ddd0cce19a440e8823110630b455f82c9069a008c101821904361d0440682a3078a2aec31585db14de28b405c80b30c1e182c2fc8dc9017a04142618481093603a4008853112ba257c4cc89b902d22b8c55d83a315860f3c21583fb100e1fd41c0847507b62b7c56d825706620aca705c4c30c1537ce2ed8d748e8302e4059809914e601cc51884fb097e14c239fcacb0d2e02d4059873f0e8237cc571862f1c133724703c0d902a238160738ab29c0702d4059839b077e38060ab8ab2909f232c4668879109e2b6c3de8ad69bff2b2c6f98ae30c5e1d0434b8dff1af62aca6ffc62f016a02cc0a880d91b9137ce56580b30e8202d46f981571bfb2acc3188dfb8d2e35ea6fcc3f911f537ce3a08acb0d2e02d4059839b1bea2acc0a883cb01b22adc6f98ac29bef08bc1b84df58c6235ea6f9c8d711b22b9c56b8411045e0dd26f8c333051937b60f687368e831b3c3a08ded15a537be46b8ae29bdb2b2c3158de781e6378a3a0c0f31596176c36787411bce2b8a3a0c6cf0e8203cc56585db1bda2acc318860e9bdb02d4059806f146237b408783c901de05626f6c0f3016a02cc04a8a73157604941a580d102b20e6c1e58ab715860e141c1824f085210dc56d8aeb1bd7220c4974de99bca2b2a6f3c62f0c1d37963178de38bb6183a6f0c0fd0c1d377e079860e9bbb02e405b88731bb720fc4644dd9866622926ebc4ab0bf1375637e875a9ba7176c2fc4dd190b61e6a6e7c0b701660f1c6b14dcd898614c26e5c85b125937262ed85fa9b8f078c39d4dc584de1eda6e1c26f0f65370636d891a992f12ac64b4dbf86a60e0a6dec5bb115936ee05b80b3078e0ab26dcc4cd0f4136de13e84749b6b12a43bc4db3893e13142854db18bca255a6d7c0fd1b5b10ac1c14dab8bce36a61ad88d49b4f17f46d2c6ab1b47177c2f08c0485070a0c09d4da194de28b405480dd01ca30126cfc34b0709038e0f380e30269367600889af1b3728844ac4c27817202cc3fa84e90a61256e4ad84a5184d304e60980929b33130c3084d9785b60b5423e4d958b76228a6c9c1e5086a11ea6c8c3b31585363e071836e997f039c65f4d8d87f611da6c5ca6f145a02a407a80f917c536261d9834d07f60db26c3cc45157536161f78abe9b071fd43d64d8184d20e626bfc97300d935c605c80b70f721f3c6b84d7d8d9e1d6a6bdc5db1ae535e63ea8d689aef0d444ab4c0b893614c24abc957181535d6266860a9ae7039c2fd4d71919a2b7a6b7c7cf15bd35b620888fa9ad7039c1b74d6989561de26b3c09310d6261c5018a189acb287c4f34425892a15ac25f4423884a01ec2114d6384d20aaa6afc26d0f65356643e826d0f5d35562788d549aa715dc25c4d4f89de353c3d6862710fa21ec08f80a69a9f008c27787ad0f6621f41394d37972a19545bd4d218aee12fa67cc87d1195326e1da804d027531fe31085170c4d309635f8c2498fb19843ae4a2b89ce1eb24ddca4318fe33e452389bb149618e466449bb993633e463e8a3718fe291c3f083bd01e600bc016802905160a3c4dd850b05f6130c6318a4f0c4e1b3c3868a6b123e246c69d81c30f3228aa64dcc7f148e191467c4c7f98fe292c6648cf91a9e31fe67c8c7d146e0ef464d80f3026228cc32d8cf90c82294c6758a4f0bba356463e8a37077a34dc46f802f005a00ac0148d531a420f3c52f85d118f617fc1458a3f0d2e091463f87010ea9356667c8c7d146e1ee43ee87cb14be296c2748d2590e21eb2655c7ed0f5d31f66af8cf91ab231f43148c9a98fb33e46ac8d2501e632ac63e8a3a9ac31b3c69d4d5f9496352c67c4d5d8746)) (q (ReplayFast.packedGroup 6 0x1cfc4418c3085631b1c0c685db0c06384435c8bc315a62b8c56b873f14de02a451686970f7a1d847548669024e0ac42fc84a50bf61e6c63a87a10c22182c1848c45017a1b74499c093020e261450b899085631b1c261818d1c22180c35c86970e7e2b8c5698bc31d52199c3348ad70bb602e40598ac30bf2126c25685310bf60ac45758ddd0d2e1b1c708818d0d722b4c3018bc30bb61cfc5718ea90cd2199c2618ac315ae1ef42fc84ad016602e424d85310bf60ac457584d309aa1d843c78a6f016e02a45168adf101a24cc30786dd13021e7412280e91d6a0a8c10f877b105a01b44b98a1f12fe024c19588ab0e623aca75aca6f015228b41e28abb01c22f8a759c2450ec21ef453780b7016602a451682a3043e1dec41688a100da25cc50f897f01260c1c6c3c3b308f526063de8a6f015228b442d88610126260451089751b0e1cf444b889d18b23acc074806c9d670b6c23c8eb1885224d26c3c0a9145a1cc40f5806d105a0cc4456493381b238440c686b915a61b1c26984d50c062f0c39f8a6f016a02cc0548a2d0d2e03cc30480bd029e1cdc1cd83c503ca2aec1a58be30f3a0e0442d8429120a24ca158c0d915c62b5c26984d50ec21ef43c78a6f016a02cc0548a2d0db6183c39a873701e602f40f281eb029e0ac456f880d10ba0f146c3879c856313f43b08a6f015228b444988070b7e2adc4f889f3143e28844aa897f12ea0044049806d049208a41a782b104293ab61a6836c9d532b5c7548ead15d53abe07986109d5b1d843de878f0bb6180c53780b9016602a404a806f14e628b404c85f9093612ac2528e57158e14bc63a87a10c2213ec12280f3188a008424b8abb0d2a0604755c45707313aa62ed86db0bf2126c72b860a9d4f24dc4964ea5848a1e82751c33311593a8634b8d6c9caf02e405984c3099a395a74bc7bb0ef1337605c80b710e23372730c8d915ad39062ed8dd69c4724dc73146c78d8e2b8c708c8d71d2d309e199847a98171d843e08e248d8f3a5c5658c0b1cc22bac55d873f0d8e189c0798c271bb70d2c1d183828d8f1b1c56f84c31c46376a605cacb0d8e2b7c39f8c0b0c4e384448280b9016e243443888c89c23130c3638adf1bb72b6c4828ddb1c221ee43cd876113cd302e56586c715be302c2618e2315b6241446d890d1bb62b5c6b88d0e9c4702e405b8905121a23243d388cc98172b2c08b818d0d721b1c56f88df0e7e187c3378c0b0fda21c47114c0b95961b1c56f8c0b0f7224147084c0b9596390408b88df031a1ae439f861f0cde2b4c32086c715be1a5c6058ea09c831b1c56f89051bb5302e05c80b3119e390460585f89d432b2c7308aeb1d2a2b6c3ce8245022e237c0c686b90e7e187c33786c715be0e444828e11100e0f4a74ac429123939863638adf1bba398273bc0f30c4d398673086c715be1cfc733c9411941398603780730d99344655981171575309e73b8aba8d8f309c55d8e970e7e1b1c31380f3120a0e8c1a58383085224c473b8aea8d8f063474b86b915a61b1c31484c31a2213a456387db1d2934462618e9715b61f0c39f8d10984f3a5c39f8c2715b61f0c73084c31a23241446d8d1115ae2bac3b08dd11259398639f86c71d2e18a431380f3022e2acc0c686b91cc22b4a613c18d1d2e1ae456986c70c521cfc613865b022e2b1c31387db0b76130c7334e498956141a613c18d0d8e237c74b86b90cde2acc31486970772236c56b80e71c1e1804469849b06e2309c7244e9f804213bc09086269d3b1d844148d689d37216c40f4e9989561802363c6c71d2f2b9c34b8e7e9cef10dc56146c79cee2bac39f818d0d722b4c32086c70c3e130c6888adb09d22b1c74ac5bb1ccf399c2834d119a22279a749c0d507e139de39f818d0d722b4c31080f31cee045c55d8ac307520d2c1c1842917cd39de73b8ab29d2307b47064e79885211ea73bc0f30c8239865618e1d83da0efc706c0e702691b1e3ed8e1d158d063639f80b9016a01bc0398697159e063436386cb0eba251c730890b12122b7c5758ac31c1a2b2c73b891d013201cc42e8dff15b639e42a84e8f8f363a36261861e9d1724e443c892c9d1339543104ddb817202dc6ed4e878f76344270ac6331c293a1605c80b7104e3a0e43888c69d03252471b8ade9cff35b45614e7d84c61eba73dc04d0515257e214843112bd387605c80b30f721f0c70e85349c1b1b942f18e0c9cef10a473b4e7989de187a73bc09500de10c455f83f1030603543104e73899a39be2dd85069ccb19142fc4e6192761d724c1c9470eb90636567806f00e61a5c730818d1596194c3658ac70bba260c4f34e3d893617e26d5c4311239260e3148dd6831b01bc039818d15c6235c365418d959e178c730874b0e7e01bc0398697031a1b9437186e715d61b2c71e8abb125a24c421484571b222afc561885b0c5229bc0548a2d1b9217e44418adb1cde236c56b8761095612b425288d51b561e7456383590cc20044559895d1b4228741fe898308ea0bec0494e3d959e1b9457586e70dc6178c3148dc90bf239946c88e6f1ce610a4499885b1c7a182473ac37f0f4538f63148a6f015228b430884cd09a62b1c3308ab301ba2f8c71e4e738c5229bc0548a2d1ce618441c3838309a60d5c5f14e7394de02a4516860901fa2acc3308ac7093a3114738c7a111a2) (ReplayFast.packedGroup 6 0x142027c03b009d014e01d8052814f28a4053401d803a029a00dc01b014d006600c80a6804b2a8c0124a83951e009253fca87004929ee53f802494ef2aac0124a73952e0092538caa700492896557802494432a2c0124a1f94ee009250eca9f0049285e54d8024941b29ec0124a0995060092503ca930049280e539802493ef29c4012409d813a009204dc09b004901260248024808f011c01240438086009201cc0390049274e5128024813f027c0124045808a0092036c9d300d900464e980109327274c4c940939406024a4b2ca0312c925e650b897892cf285c4b34961942e25824f6ca1713d9278e50b89e29387285c4e14971942e25c23b5ca1d0ed5257650e895c938f28744e349a9943a26a24c7ca1d131d25be50e896e93d3288450649cb944227da4dbca2113d126d651089b6934f28844d349ad943e272a4c5ca1f1369261e50f89ac930b287c4c5476b940e1daa4beca090ed5024e4c3809292f32614049406d92fa01b24bbc97700d9259e4bc806c8023259c008496592ca00424b0c961002125764ae80109dbf18e476f4ec78f7e3b1a6a7c01d1a9d311601e8c4497c700fc5f14e9d8f8a3a7274fc01d1d3d255601689549d971d8476540e38762038a78fc3cb1e3d1b0e02486c29e270f2c78947418f821d02427c939109d315e0248c56821300f40844339815e0ce219bc0af066d0cee057833a83df02b40f741f3815a07ca0f8c0ad03e10cd60578334846700b4119410b807a042a083c03d020d096e01f825a84b300fc12c425d807e097226bc04109ad137602084dc89b7010426d44d980821362257c02f095d16f605885bc80a300a4028404f8052013a2e0c0b10b8116fe05885be80a700a40294f1d85c63c727bbc0b71eed3b2605c8ec89c6719747194cdd8fc633726a9c0371aa5373e3f98dce9a4300dc69045d98172176227dc04909f513ce02484f289ef012427b44f9809213e227ac04909e912f601b84bc80b7010c02d45d38172174a2ebc0b90bad175605c85d481db00cc07640ef806603ba1a2c0b706890d2605b834883fb02d40fe4201816a080202bc04300ad0166021805898a301246284bf183b22fc2090c0450241048e022812284ef011c13b4273808e09ca092c045024912e601b84b881e300cc0784347816e0d1a121c035048507fe05a81fe84f3011c13c4275808e09d225fc037097d12ee01b84ba898300dc2604241806a090211fc035047d08f601a823c81a700cc0694425806e10927bdc6550c3d25563b087670ed200441198955143e26927bcc63d1bc13dde17083469eeb07b41d884769ee706bc3668f7180fe109a7b7c4f10f6d3db62a6881c9ed7169c2cc88ca9ed323142cd88cc9ecf216c7b2cd390f5d3d8e2a6868c9ec31534442881c9ebf015429a45a98a9a16a27aec3a1186d3d6e02a81589eb320643494f5783aa0fc27aac841108602027a9c2bf07dd25fe4bf80929ea3150440e4f4f8dfa24c27a6c4cd1ddd3d2e16e836c9e931abc7a3c41911f53d16185830907013d0e2248f418dc2247a79fc41911f63cf60cc836e92f701b4501897a9e771b9479cc5e30c153cde46787789e6b06b43ab4f33918a15d44654f15869603f478a4f318df2187a797c4e91b053cb64b68d9b9b360042607c33500da303c4e049d9943a2762795c2fd05f60e02794c2c507dd3c9e1fc83ee9e4b234c6f04f2393e6275e51089d69e43216c4524f1f9012199447840d381a6067c0774f1d8432090278dc055029d3c6644187ae9e2f130c3d64f1587420e12789c0550cca055a788c88312693c3e42d89349e1b216c3d64f0b8b32187a784c2550ed21e72783c8f9104e1e32782c8090cb223c2781c5bf17ff2ffc0494f018daa246a77fc2c707dd3bf638689349df706741f84eef9dde1e6a77cc82911f13bde41488a49deb20f441f88dc9de71a6c47b4ef18a961262777c8cf0c213bb61fb83ef0342307a775c827103d2146429885093bb287c4ee4ee984d20e42773c7d31bb13b961a9844107bd3b8e5fb891d1dc310c4592446584de0e62231c4650142118a76fc4cd0c253b7607e86129db71abc47d81930e6d3b662248ed78dde247a76ac0fd0c761842361c45518a11b0636086c301013b4e34c86d51c4d0a7614f829d0a6d3b4636c873b1d9f160c3054ecd8c56374a765c7bd0f413b262ba85d29d8f1d846b44ec586a63b0e21583809d8312ac5b34cf7808e33da75fc88108b224ba75ec3411102232a75dcb3d16862d0475cc63f0bba375a75bc45f12613ad61a6834b16453ace22f871712613aa655380a692ff287c4bf4a138da2182a4f0c87915bd26061d4838292e7254c496495995b604ac5738e1115c62b5c36386970bb618bc2fc84ab158e23dc4148adf0fda3a12158ca1f142504ae56b82b10e7e38440c686b915a62b6c36385db0c062f0c05c80b30d2e17e44ac849b09562acc3348ac70a5e14dc26187a70fea1fb42fd86110c162adc56f812902561b6c5758935158610a4613495995b61b1c0c685db0c06384435c8bc315a61a5c2fc849b095a12ac25285fb12b21b6c4b98aea92eb130c757495981b22b1c0938adb14de02e405a80b3015228b4305860f0e6a1cdc26180f3017a160c0db81910a62053c26c87f50736277c4f08ab7144228744ba8959134201b400881ef045610341a7836c92e7))) (q (q (ReplayFast.packedGroup 6 0x3fde46d8b909fd30edc32088df069a08bc3eb8ff71faf0dc42f8c8cf0be21df2004c91f0862110c2228ebb0bba1a648228fd70cf217e42fd87370012022c2ab80e91fd1411e8238b910daa247c827c43116c1413646c8ba6a08f411c36a9048a09708841158da2a093235c5c75047923e10c446b8b5ea08b1a64821c5dd207541062ef85e112ad40fe35390249f9f0d3458f8b1311ae2c747e7903d91b62c5a7e7c6d5123e110c22286410bba29e451b8ab51f9d40ee3218d72a07317ac4ae50378862247a81ac77d17be15946085033907201b4508503195b22a74609502f822e1882816c5e911a940ae126824917c140a62d58734a04f25fc4ea50258b6a1cd2142cd89050a11d2811cb1d201a2eca810c33308e9407e08b8392a03b100c80dc22b06d94066147828d040a097280bc9dd13a90f5e7e183d711b62e445ce8aa915ca2e0c5de85db0d3218ac48f8445088610c480ac5fb01ce3f5a809c62b0c5a2da2808c353074a0e02807c3271825403619983af08e9402e22083828e331f943d643d78e320f541eb5009865222aa803c4450886304a802c5550a75400e07983929fcb05946024fd38b76143275dc0b1015a1cea1ebc3d708523aec7e98b43147e2a045a28b41167e1a642ee862b0da217e425584a50bf603a40708fdb8cfa400c33c49ed933627b429d4fd98ec2220c5a34fd39fb23ffc7f28bc31fa62e1c5bb85db1fed3f4e2ee8fd30da22e045888a4b15922a347ed4fff972a2dec3688b889fcb3f9460d86d11fc53fae567801d0032006c5034fd99fb22f0c7f58a5715322e545bd8b89069a176c34c88d50c163fc439a4feb97863fac5c08b1114962b245468b7716f20edc11785dd1fc13fae2ed8fd30bb63fac7fbca4f15222b345898b8f1fb708bc1db8fe09fa70d3446a8fd312593f667fb8fd9174e2e545bd8b891d4e1a641a685db11aa19e47ed860a9fe712bc00889da9fb71a642fc85570bf603842478a9914ae16247f987691fb53fce4418ba09fe312342c185fb0bf2038427f855d1ffd3f667f28ff11fc53f4e3b08fd29d773f0c7f98ebb123e3f627fac34d11a93fce7e1891f169d3aee7e18fe51fc63aec48f8ba89d773fd448f8feb173d0f5e1eb89311f863fcc5a18a3f15022d145a08b3f0d3217743158ebb0bf2372433e867909fa129407480e120053f467e88166a007182c3078fe7037a23540b3834f12ba26620c4c1b7018a06240b35001894a13627f3c7610eca3f9a7f9cff311ae2e9a7ffc4af13aa27744ab876909b13ff622189329ff7263c7354ff39fe63f8a7fcc8d7163d3fce7f98ff79fca3fd63158c1a9fe73f0c7f28ff19fd6306a7f7c1ef1fdb259c4d14feb8d3217741a688d518c617e46e486790ec21d8c3b284ab01c23f9c3054fe983de14ec4f689a29fcf01042c484d9002227927f2c8d717053f8e46b8b909fc30d3446a83711d5a1d8c3b280e901c2100c4ab8d7f1fbf1a9c7eec4ad0bf13f6e29d895d13d50f5e49883d69fa7220c5cb43d787ae2c745d28b4b1f8a2d7a1ebcfd91f862f0c7e98fd91f860f5a7eccfc317862eec5d48b9f14d62ab45748b21169e2e145c9822f0bc61a641db834d0bf2235425684a50bf60db433e8765017e062c2018c049faf177434c87350e6e33c44bc89a303de062433e4fd58ec614ea7e9cb4315022af45a08b3f0d32177478085fb0cfa19e4307891f0e6a1cdc0c880bf037a059c2c0830b1fa3265c5ef4fcf8d3223542fd867d0cf21d8c3b28735017e16045f04fcd936e14ea7e5c73719e61a9c60943d787ae3f261d983b716190f5e48f8431161a2d5c5ac8b5316aa176c1eb4fc7876e0e8c58443d7869a08bc34c836d07ae19f27e2c3fb153d3f0e7e18fc5170e1b945bc4fc58daa1b6c5bb4fc3973e2e143688b929f830ae44104fbf97361a6c5c74fbd8e2a1c5c00e4fbb8b32168c29a4fb98856100423a4fb7858e3bb27dac5b90b66304a7d9c1d503053ec61e0804d051d3ebe5d487d716413eb618d831f04393eae13687b69f532cd45a58f9517753e9e7aa881c9f4b02942cf882505ce0b227d1c7ed0f593e8602480450c453e7e2d184fa9f3b04843114f979dc23e5a7cdc43108822c92770c91f1f2a3b827ccc1d503013e5e59d8d3b16453e56220891e9f272d1c598835308820f727c8c5a711221c7605087208e331c7405187189f1f027c04d87209f1b22bc45a881c9f1707640914f8983b204927c3c7d30fba2e9202dc0b300b53e165328ae301013e0e57c80fd16553e0608e83929eff0b8440f4f7d940e1a6c5384f7780fa060278ec049008e1eda557c81d05ce2162549c21915252aae1178c5e954f2cbc1e48afc954735fc0db897e953f0d341d78e12953710ac1d28474952f153c24c42e7903a0b9c4124a9385c608f2547c35308560e9461a4a8b874a093c14680510c6e3782541c22d18b129fe3168df2804b29840124a7b949a2a0a53bca4514fd29ce51e8a7a94d329a453b4a7194aa29ca528ca6514e128965368a24944329245104a1f946a287a50eca5d1439285e52c8a16941b28e45064a0994822822503ca51140d029e51880a6940728c450149f7945e27da021c031008500e6513803893a7009c4e94a87806a3c72514c30f1eed016e018805a80af00c402b405980620162028c0ab00a1013e055804e80a702ac02940518076) (ReplayFast.packedGroup 6 0x10a480f8af2a2b70acc1f25159881223e416983dca01321948045157888a110c5ef5155906a2a0a805c3532015454e0798620a2a315a42e9514f880207b423b514d894e143a8a5d0a9095620cc1118da30bf145261ef8675123d451e5c391458d3e391a8a1cafd165e2dec5b590c11741450646c8a98837b06f40628168a27f071c36c8bdea27b1d843e0877ca23b06fc88e513b86060aca89cc99702d144de00d8a0ca26b006c5284d5d9aba28ea812c6ad204944ce10382cf056544c64c28106a25f184c30580c9020d44b605e85e70c1d3fbe6088fef17bd44ae11082b29fdf1b7c8468cf10d5a3fbc39d5129805600a40988136a24f045c0aa51259d5a4074891c221180944862f380c50c1d447e5558836a23b0d3480e836f12ce02fc88dc99b02d1442680e8c10801300248849119a1e62e7a88bc1b90e6d445646c8ba8a21300248849110a22725fc72386b10d6640746bf5111869a443e20388f907ba24744138e9b855e3a6a886c0e906e5442e32e902ea213002421890f316ad441e1228d0aa20b19943f888f0a20723645ca4ccd8dda3332880c5910c1543fe3768d1ca1fb236458b50fb91b22d6287cc8d915f943de1db834d080e391c47c90531d5a41dc1b78567044203846bf8995131605a487ac2b307c543ce3548e46a1e3437c846c6df2119437e4bf90df17bd43be072813aa1db12ac875c4c30a0d43a6320897f17be415486a85fb0bf212b42528d7f01be366a873c4ab0a1543963f68d00a1c712ac86a85f8a1c319044bf8bdf20aa438486a85faa1c3039406e90df9afe12846cd50dd89d2189a86dc4e90f6d433662188d50efa0d644ad4c438eca1d8c6cd40098012310c5ce509f9b92158c2fe4c43962a2d5c1fd83af20be310a1b4c5930bb61bbc46a87650ec6427a004c00906d243345de50d98862431286bd055207643562ef85e11b35434e4bf8bdf1cd625746bf9055094143461fd8b60a19f086c1644ffd888a3ff2866cb1f219a0ebc5b04ddf99a2176c31586db0852377c1c950cd963e19c48668bb9209b2d847e2904ca19b2b945548b610862432e8518d88a12f407483b82212146425c22284431232423a1b4c3690011432607480e11afe25dc4ab90c792de42161248051051538f634b8e3c86d30da484250c587f63dd285fc5db17094216590908511ae2eea85dcb6308562ce2842c3b715d22ab45358fe1208d0da646b908521762c747e388db217e0da448f50c389863492860c1171a290da658b83b915da190436786db1622045c31386210986196c58787d50956141c39485f90c02233c1b48c5aa17f0ee45768641073610a41c980f3022e2c4485ec6db1bc542ee84288d721730edc1d78b5e9a2b196c68a50b784de13c483950b592d239ac4f2898f020e038426c90b3895617f2847c641211e07bc7e550b1869a19041b880e701c2407483b8c77123a247c37086df2162421c4bf8bdf12d626744df8d7f132e41540f781690e7a0f942da85b9041a014419c8286a1630bfc1828309050e0f9414481690fc226644b78050a15f02ac057828ea15b056c34750ab996e0f72854c4ab0fb217e44678c5aa14f0bfc184828892fb23542fe848712f9421e3209086a147190448f86df0dc2247483b8221005a0d34851822b044208bc016834d0d4e4154825897b17be2354434830512fa121c1ee836b0bf9429646d8ad4a147424c84f85df0bf2428624388d4a13f25844ae899b1cd605a418283e4a13b17ec3009041095a35fa84dc3f9211542664bf8bdf1afe41542568600a12f190483b891b123a1b8436f8443210f25fc7358bdf1afe4154250909312b9421646b9087210a2d7c5608a85148642247f0c641069a08bc3eb8fd71fc14256320901d20ee290c5428ac1069a2474771844312fe39ac5ef899d1afe4154250909312ba08841b880e715e607bc08b873d0c4216d432d8b50a127178407085fa8943177c25085f8a117056c1ef508587f63ab433888d7210e10c448e83fb21161b7c370834d045e236c54c8ad5210942461a6836f01c22a945708ffb87063d147fd8108a1170d3448f8445088610c45af8ac1150a290c3209077203a3f2c847908b03dd423e4ce899f12fe4154846ccf10e69422e0738371045e422646d8b58a10f0d343388ab514f22c3421883fb123a247c37086df210b41dc1b783df07ba03841eb4e3395762acc7198acaa10712ac3c0508190ba2d6a83fcc871afd41f615e881ea0f70fec83cc1e508ed41de1a6840520eb03a41b75073803a00640234bf187322fc43db5071809a0a32837c997136a0acc1f180bf02d141b61228288a0d716d4834c04d0a1d419e41590658b72228a81ac22f0ec21d044349034a0bf08bc7564cd5845e1e0260dcbb510ba2eba1ebc30519a900261eb8009173a306c82f8b9aa0c7216c65950618ed22f8282fcb87162a417662183b70bba2b445298a95069a08bc3eb88d520a60dc43b187650ec203a40708b9712ae35fc34e84ad0bf21e04322882b16d22e6482dc4e90fda349260dc009183541665cb885d17313f3e24d85fc801300245358aad15d22c845de8b930bba235c5dd83b70c823f3c823c8db17513fa62ae873c9f9f08bc7f040099f9e411c00486d51fd1415e46d8b88a0ab1aac3538c10a0a70edc80ec34d203900267e7864100123fa67f490519712)) (q (ReplayFast.packedGroup 6 0x2b045218008a3230f7c8c883dca3bb0fec81051db876a0d3446d911d01ce0fec1b8822f16b147667e28b88a2b72ecc1db8b5d07f6417c46d8ba2a13f39ac4b7805117be26d44cb9053076e0d342ed90770c5e0f5c46a8c11213e0d341b580e1051605a4108915aa3af039c6fb408981ce17f2004c7250dca1bb41a690770c5e02248498008a3ab194c5f74285876e1f74142502396be0fec811428597660a145ae51d38d5235b28e8c633099a473e3cd88cf0c154736432891ca3971ab441788f6a3933b6c8128d7ea38f10248e2c83111f1470e17f83090519470642d891ca37f0b7447c51bd943621aa8ddc1070c1d46e61ad83dea36f0eec0f6847a9a6b130c69a51b58cb640ba8d9c82d114946c611190e0a35f1da4124879ca35b12542b584ba9fc3001488c8fe0a357177433c4fe1800a2ef446b8fe0a353133428351a7905620b48d2c96f12ed3f860028b2115d22ab45358b9f17760edc8d28fe11751469600288db1779468e2dc8565114546862ee85f8a33f13148c6519d83d6066439b5199817a04228c1c2fd051900160029183162a46645ab519ba1e207c28cccfc52205465e1a6911ca32b084c15951939052440a045c97b137a101c1a6808aa323336448e822103820c14632518f8bb6382a8c1d0f3230544761da8d6a8117317c88e808aa31b1794305518b865e20c44525189805600b41b9518781623ed28c2ca0f106d460e0028ff9000a235c82651818bb6182a8bfc7f11a0145f666f8b24a2f7123426c5179a0ee0f5a8bbc81d22eb242434651738cb22fba884c3b51b1e44228b8c43122bf0fec8065147817e0f92888d15f0d190016002911121e62e6a888c00522e2294c5688b15228e19c48888445088643da8b8d0f3000945be2dc87349fdb1cdc39a81b703de16e47f6428587f60a128b5c6330b7638540ca873aa2d3013464d813901b6042a2acc67d0ab21a0a8b1c2451a854586026850aa2bf0754349512b83de43c64bc89a2a1971cec2af8736a14709c43db509781e604da84ac0f71b36179446a848d0c15423e1358390a0bb1eb45d050158b22141a7fec04100763f4c5444f3d849e337a4bec34d1e79022e89583e2800b00145ce8b9b12fa022c48f497d962a25f45c3905d1f8531ee3f38d0092fb2c541db8ad1152a19c48af808b123a33641eb83fb16ad1c9e3b287630ace30121ebc34d06de0f7c1ee80e103820f5a045c43116ad02268ab90950abe3042004c443088211148ab8ffd21be39ac4bc8c11001e31a450086f10bb6184446a85f90ed2129c26c4005800a002448f8445088610c40448ab514f22c4c58e85dd0d32190480a4089a2c241148b58b8f0d561a9c04540098daa2a445668b13171e022484b843116a900160048005123e10c45868727123e10c435586a716be022e0738643076a247c2218445069a414c63d83711d7608bc110916912f6022c68e904b12f93cf62028f3c8e4f247c21886ab16be247c2188443088a0edc320905318f63aec84740058d2e0d3436780050d1e056c53c8a37156a1b7c3709163123a0f941ef82d1060a41545ef40058e4e001284ac91922ae228c848c56718211c9e1da87270e56039c84880ab027542463388089214602245528a63076a1b7c8ab901d20a900163958671000a42440578ae115720edc220847b1581424636d86df0dc2424436f834d076e414c63d90552196110453e9156800b1c9c39486db0d9e1a5c84a800501562ac456481170c42189c32d84c3158a1f842865095869a1a3c0ad909516be42c61fd83dea12b10c45af40058d4e1aac36f86e10ce20d341db905318f641546bf8995212a425c002816907be0fec858509588622a148ab400987aa00248788f951f522c2455c916b212943c61a686e10dbe1b6c8788ab5146e29e458e8b090c823f1c2208bf721263fec66f8f4501ce40ec5ef8371040a4352878d0f10ce2190c8b38089166a110485140898dbe1b848b48443011143c687880b1015a2b84320873ca1e31b6c36f86e10ce243c4848cb3508820e7c5fb909107f62d7a878c34d1f36432e84b803d007e0e2453e5097876e31ec865909680130024878891f08622c348b5c91f0862110c222916b16bd45b61108370a2d7190c8b3908d22d143c61a690f1163a0ee4073836f07f62c326c7c34d080a363a878c6710c86459c8788089214743145af408981ce0ed436f86e1069a45a404490a306e143c61da90770dc21b7c221916914c62a940738643076a0d34849901d06e20884878516981ce190c1da834d20a631ec1b8822121c200f401d81368013002458e916922c6247a8b4c64114f228dc55a834d0dc21b7c8b1891d161a3f241fd90931b1241dc1ee8207059e0c1486f5165809e14328b1c431161900260049161923e10c48b08ebb123e10c45af9095923e10c42218445076e414c8af8c7b211f2a1484740098d9e00248b29095123a458c8b3c0b1015a1cf28b2c6290c8245745e1516390b61b3c1a69163080a457c1ee83df17720abc0ad868f1212207a8b1c6df0dc20d348b183fb075e11d41ee83df064e0cb4338909302d2266c6308979000f001c15951638ce22d7c858c3b718f62a1484bc3b7212e42c28b0c64116bd457e1db9076a12b10c436d909516a545763108117160542568ae839b123210c436f86e10d9e42545af515d8862) (q (ReplayFast.packedGroup 6 0x433611784ab227942263238c9a9df302c4055850f158917c6218800916be0edc21885f120be42245b045f188622d844498441088610c42019089076e0d343b6822f0fae31dc1b891f501c217c486688d5135e27043b287611df143d62ee867c9df3097419c828880133f84004800716363be487a5113a2660f7287ac91f14f228dc55a8407069a391c8e386b10d6630441ef91ef19b207045ef4ef9880e43d458d88d91df22c5a87acb1b14f228dc55a8b1d21ea444c8c483b915da195c8ad518994f228dc55a8407069a483c1b786ed01ce2c4432b8aeca2271b3c2208b09163629e451b8ab522260ee4576902f22b74874588511f8f9e2c5a889c7250d9e11045848431088a29e451b8ab51c8e471c90786b10d661bb46088b11133e40bc31081f315da03cc3248e0ca1eb2c6c53c8ab5146e4842638c20b0465022e0798de4800f00241a68fe1011643d488f921918e2198c32a800714660ed463b4007869a101c8ad8007076a29d457b921b0dde484a003c34d080e456c0034c71880e0d348c48c71016202bc83790f98fa64832638c4071df231c41d7839f22820ed43678e47238e1ac43598c1121f21bbc37691f8a1f343e48f08b5298e32aac8378aab18e2001e72386b3238e1ac44bd89bd080e0d3488983dd23de001a90fc0e7026d486e376911d15ed486688f840711f220a421890faa23f2b7452f911f075e2d7288fc4071c8e23e435886b3203a25ec507911ea2b7447455850f5923e43d48ad520d905222b287ac40711f220a48378c7122824842837c8d915a9022e0048fe120de48640458a63154a2b8487a920d076a2c0c32b8b810dde1bb4909520d8116486c906521d8dda483a90dcae1154a298c203834d241e1bb490d50f5a1ea4864045839f166a0ed458186cf205e2e0437786ed15c22a945319213880e391c47c91c7105e1acc60891f8a1eb43d490c808b241b2b845528a632227101c1a683df23de33640e09112a1eb486404590f5076a2c0c72391c708822cd45708aa514c61b3c90686ed205e2e0287ad219011643d28aec5b7114543d680e8441166a2b845528a630d9e101c1a68e4711f225f441790070dda2e0488e915c8117101c1a683b70fba391c47c91c706da47bc413882f0442022c74dc3dd1d362472045c97d069a101c8c4891923e635fc045898b0cea43d2837c0092432247c8379212a43744745c08657160541be1db906f123d48662038bb314be2b741db905f20a6391c47c897d242f159c8c2c97b2309484e5318aa515c24842837c4430882111448d885d2426451483752158d2e391a909c86310ba40741a68c770886110420387dd1c8e23e44be882f113225dc80389b1007640628ddc5db01c217cc8dd52119236218c907ce47238e483635986b1200d48063179180a0df317c110901d240209744d7834d080e0dbc723897d20dd480605580af15c23fe63ee828c801300249008ff8a4170cac23a5209876235aa903c76711a9481628984930975480e8f38bde9313262437852018012235c5da917116c147fe24b859d09e540f646b8bb48013002458f8ab514f22c7458d8b0d0862247c8f78cd9207a31961fd834d1b120f741ef8229046231928fec0e1188547ee4f885bca2d31c143809072850b03642fe40099fc20a1485c800922d147e65ef9157239947de44c8288a3eb00ec01f8a99045e0a2a8f9c0b1015e22aa8f8c0b501721b1c3ad51ef888647328f6d0af045e2b528f5c1b703e547a62538506a3cf310c46a51e5a3ca02d405c873f0ebd0a167f090b9050a45a65da916916c10a1685c82852172479c5d9916916bd479e85c915b22d21f745218ac1150a414c48f891b10c6236c5ac905f080a0da480351e5816a02e43ae51e3808200f4308517d92d60142886c5bd212b01b44fa4c0d869a10148864607981a35fa1b4c4ad10563352004d0b90c0e45f484a90230d9e0d3439287dd203a31dc00491dd19b224745608a8516a22bcc432836916a6195c322907723be07141c191e1a05e2c928efc97917be280437885dd1822464625391098d3a17e21b4ca8515820d3463b86390dde1b945ef85db20ee304425388db0bfa2d64070836880131b3c2188f9b15e600245a9909f8cae40ba84ad17d21724254811cb5f0862408a632c1c118c942561a68725203a31dc6c7909519b224748ee886515822a145a88651221142563ee843115822a145a8804d0ca2427c84a517da1720d345d98aa115ba2d7421883fb203a46446c44607a1721c941ea915b22d22d7c5228ac315822a145a8860715e6247c7ca891b1f2e10a4222844310b621744318b5b12f226448be84c323b62d4c32b8117073209c43108705216d476e31c912ea2fb1eb446d8812a2d310c48ee4607a06e290c5608a8516a2247c7ca891b088a110c431915712f226444d18606a2b740dc5ae510981ce326c0dd8979134607ca84fccf10b1e143284ac919200e16dc451856520d1181e3ee83b7069a01343288d8f221207cc2db813922d2143484a860704422354108828a850b456c8ed91df0d9e0a1448e885b10ba47745798b5b16a6198427487b70c4a091408b917c850b456c8ed91df123a1b9437686ef22b6476c8ef84fd10ca0d3463b9023050a47745608a85213d477e36784311f362d7c57983b70fba19848298009205e2d4a004c431150a) (ReplayFast.packedGroup 6 0x174426180250c22182c96f88a3038a164c5ef52fd806600c4009815502b2072c09246f7947a0d2c522839d002e005400986f7268a29a2937d2111b351bde5228a3d073a005c00a80132686294437b8a5526ae039c324926f085210dc2368a6d026a24ec07e8ce514f549be46d8a59147a0d2c0738a45073a005c00a80132686294437b8a5525fa0dc41178a39045219249ab840f081a049c1e88a2f144e00c4013803507060e0407980fd01ea091453d82a905461ee4192847b025a4d6c50385dd0d3a49bc2fe535b8df233ac31386530986439c5245359923e33644c45357869635aa97ec017002a004c9a18a5101ce192497e86f714aa004c00a8017148a28f41ce834b268629449a28a690d72192407381270bf6176c53d86f90d1e48749ab8a210ca633aa9abce9926354d5621383f0a6a70b141fb53519ada29a29a7c59b014d1bde00b801500264d0c5288a3d024e0f441a58a45073a00c401a864f03da1bdc1c0847b048a0c941518a0d04fe4d26073813a8def291451e8433145e289c21a8017002a004c9a18a51269e389c32781ed0e7a16144bc8a01086e4d2481d85dd0ded4d3e0098015002e28f4522842b141210dc536842906960e7434b93491ad61a6453d83f9140e1c341f7868d103624d29a6c83f14c14d2e5228a3d00ea005c00a8013085210ac21b8a0914da24dc49789310e1a1c5438b8ce79f66339c0535349947a03f431b8a4503da0e747065347881a48a29a2c4111ad54d0e5228013002a005c46b8a69082228f41a5839d1ad54d0641489009d33191c74c528b802e005400988030fe24a2a99fc6550c414cf686a8bdea67708ac608533987f24cde34b88faa66b25ac0738050a66711241c181c5123d4cc62b188f6a65f02fc0b3532da4262f7a995c41723894ca6254855f0a0d4c9e01b80310ba2194c29b5325806e00d43fd878c8a0b04ec28285bea6471b5448f867d0852056c1f853218836259c4e452c18bba4b0298fc77511a94c763e7931b91b6296298cc5670f014c5e46b8a68a62b005c00a80130caa198c32f8a4d143e2924989c4ab24994c4635888f6a61f25f41eb530d858a029a88bc6dd222d4c2e082860ea61343cc5344e4f82fa393a983c17d0d1d39360be8e4d0d214c160298136a6070fe448a522381ce488a963c0370062005c00a80130f721f14963507b885e41ea952c0f3022e4a92980c4451e814bfe1dc8d6aa5fb281c97dc5dd0bf5345e4318d16a5f3218c3768920a5ef18bc6e452f588f6064c23a52f3927624b2978c32b1e8a22aa977c55d0abe374a2d6ca3514aa28bc51380330062009c0ef81f102a226744cf866112fe30442d68a48a5db4bac23b819503223722975c19b032e3722974c65b0c414b9e1228077006200d417b824b04ae0d1c51c8a5d0fea0a9a972c8ab08e21cf2971c8630dbe246a970c22921a94b7e1958f4511494b763768ccaa5b71b4470a52d9911e029a96bc40711f14b562158a40a5a708c4206836ca5a30b7460952cf888e3d1448e52cd858a207a965c319104904be0ef80f3006600c4314812f02a228d2964c43707014b1e2988a20a58b4aec47b52c3a0824b0646a92bf8eea17f295ec5f706e14aee46a87710bf14ae62df81e90e794ade2e88536a56b13a452e52b38fae08bc3bd52b18e0e3122957c709014d498e930926303fd4ab68938a7aa55703cc954c1df029d4a9e0ef8476a54b379452652a3910221fc05352a18d1e281a94fc7ad0f6621f4139529d80ea00cc018815902aa04540ff529b8ec61d944ab529980ee00c401a82a9055a0c441a35297802e005400987eb100a4a5650e8c0b14194a4e1998288a52321744525127806600c4893528ba5160092947c765180949de3fb927714b12a6e1998a9aa51b1eb43d9888704e54a2e9138a1ca513176c3188de0a50f1b9469d5285907e2072941c62b1af54a063f884f2a4ff2224053527d8616304a93dc7a101f640aa93cc829004949de00b8015002620147098a0ca4eb424c118822924e703a4938c4ad24df1294602526d8c56176c6f0526b83a21a3a934c59f0d25499e0e98460a4cb222c4975263839a24c2930c1cf03fd497e41a84131201497642488470101496e1278767070a040c4ae4ed5899a3b5292cc8030a6d495e26984d517c149562368134a4a71a6481d52518d9e182a927c83d118549362ed86310111492e2e88534a493124c27d52478ba21d7a922c0fd160d490e1178b20a4830fc417283f6a47f0ccc3ee88aaa47b0e0c909843512fd48ee47c88f7082a104c2af910ca4731dec91bc8d106d948d60e781fca467115c1f7523195a6006c00c8a70a45f1a3c34a81af0ada0202601c229180548b620b883511f148ae3b2834f11a9489e3b087bb10ba489c3cd5229808248aa913c85d1236163c9148041123a489c0e387bb0ec220a48f988a312fe25a44f889e50ef2163c240855d09ae1b6c2de522b9822486a914c85d0f761d8441488a309fe1de2913c3071a15489607c8be2a447101c1b752218e2a223449a521d83a2048290dc58f2433071c5ef521387060c1c1c252118bca1314308520f84d20f1c154520d81b60d441b751f99002015429951e180360074022515b8dd2347287bc43116be456c2188443088a45145218ac121ed417e1db905ea313194431d8b80a2b710c42f888d716c1))))) (q (q (q (ReplayFast.packedGroup 6 0x25dc4d482328a1328bc5138027021226344c89055182225c44f185b5207e129c250804f1b36142412a858f09b9438e51e936f0e4e01d40ff8a550dee28d41a58a45073a289c00b8015004e004c4d38429086610d49a58931126a294449c885b25b2009450e931d06da0dbc78490e3253a0f3c13d907501c24ddc45288ab05ba461a9bbc641145e289c013847106623ed484389550e764dd62c7879aa1c728bc51380270c52196c52485bb20ea4b9445585f70662141c2659086934f180c3938a550dee28f41a58a45073a28bc013838306da0dbc23b8475025e0b5405e81e520aa2634084412f8e4e29545228a3d073a11dc0f284750c061bdc51a834b144e00cc018802701e604bc0a8814f0cba196c1e78a4904f6424c084898d06da0e044d382d5040a438c119536f8e4e29545228017002a004c9b2d1d314d1339e1a5839d07051c9e03b807519ce109c9b78a6d0026005c00a872714f61c0c37b8a3526ea49fc9b252d9911a4b6293fca45147a005c00a8013085210ac50483ef24fe24d29bac657006600c40fc811502a14d9651e834b148a0e740098015002e339c53486f7146a1c9c53d8e550822195c019803126c94dbe5228013002a005c6738a6908221bdc51a872714f6195c51e834b073a00cc0188437070603cc9b24ce799ce29b49b786cf148a34ec51e536f948a28f46738a6d086e0d2c1ce8e5526dd4dce46b8a64a6e30c5c40f536f8dee28d40098017002a1c9c53d86570c414db6108936b9362096a9a7c2c510494536190846899cf1bdc51a8013002e00543938a7b0cae1c0c49d892d1262339c190914d26d6050408a934f0eb94dae32b8a31006600c40a8862503f231428a6ca3d0dee28d40098017002a1c9c53d8657069629141ce8033006239540aa47278e4e235c8a64ce7948a28f403a8017002a004c214842b126224bc50487070e121bf46734c23858a308a8a6c727229a29b449f807700ea005c00a801314d2109c9b58a45147a01d400b8015002610a42158a0912620fc437e8fb2a6d729142088727229a29b449f80130dee28d43018663147a0e74019803108ee077c0a88f8926d335b434b8758a29b005c00a80130dee28d4393866300ee01d48a68a69084e1bdc51a8a3d148a10dc2089367873a00cc01892fd26cb4a9c0a8535d8d3e35b28a6c8d70e4d43c6219824b07011dbe20884748e4f28f430187250dee28d41a58a45073a005c00a801314a21dbc3308a4921e229b49ae907526c645342198f2b08f607c44cf89a112de1c9a9b1c34b073a10d49b0c105070545365228a3d073a0d2c00b80150026294431786030dee28d43b7866121e229b49ae90751492176c5178a27229a25b45ef84c90c1618442c281030a0e143425584a7093a013c52c931b06da10449afc8db14d14c6e5178a27004e448e1159122a29b291451e839d0696005c00a801314a218bc30186f7146a1dbc33090f114da4d7483a8a490bb628bc51380270e4e25ac4b7897f0992182c30885850206141c253849d12ee366c206822506d941d620790748e4f18bc2ed8a2f002e00540138013229a10442068a691822129c2fe80e106d61c9c98d535d9492005c3dc87c90fb6297453088790f5a13cc9abc70726772504496514d8c5e0dbc1b680e1145e289c013933b1b360884112804f22994cee5178027093a13146e985070a16157c99d804ea5a3289c013837f040a49ba140c325048a00c401a87b905020a9c51c50f18dee28d43b786611492005c00a801314a218bc2ed8a3d0e4a0d2c522839d145e289c21b838325da04149ad92d108ee11d40f88f2b21e14b4651e85db0c5e29141ce935b0026005400b843725da0d2c1c1810525a229a40818a2f144e009c206935717be304425385fd06d6236c52c87d51886316a9adc6ed0992182a9abca45081a004c00a8017147a0e74317843725da0d2c1c1810525a229a408183810dee28bc51380271e563d14128847b124207c4304899d133e236c4ab8c1114b212843ea9328a5a3291451e843706960e745178a27004e104448e8bf31ada0db466c8f450d624b428a6cc1125de45329a1c1df02a136361ce842b1b1949fe18d927ea5fb28f4301834b148a0e7400b8015002603cc09281d10706075c21592d587e228223b7c017002a004c51e86030dee28d41a58a45073a01dc03a803300621dbc52c88db14d2109c20892fd02a203cc09281d10706075c1f892d4a5fb1bdc51a8a45147a0e7403a8017002a004c0ef81f908ee10a42158437141229b41f883ef03061bf449a893106361d3c7b180a68edf1bdc51a860325fa0f3c00b8015002629443b688dd268618bc51e834b148a0e745178a27004e1dbc1b683711b12103420780e10e4e12b4252897b12ee26f44ae9357095629229abc765147a0d2c522839d00ee00c400b8015002600d495b802526ae16ac97882b5042a091412a8a5d0fea1ebc1538315068d4d5e01b8031002e0054009852f0a6e130c3fa8a1d04aa3b2a393ca2f144e009c6e987810e4e1df29a1c017002a004c98e87d514c24adc510476f947a0d2c2ed876f11a94ade01b8031100e4ada3b7c2290462291451e839d0c5e09ec2ed86f7069628bc51380370062005c00a802700261dd43b087630ee61dbc2fe8a5d01d203846cd895712da35fc02792ef0a1e28843fa85370a66) (ReplayFast.packedGroup 6 0x83c102836ca53b0bec23a527f86ae498e2f088d4a4c307b4713873d0b0a16fa878c49d180932462558c911af13e2626685be9da31a2c40e4e4d9112222c72680a69afb228423e4a3d83be35f24f1c4a50bf1269e38392ae8e4f1a7c47d416b8bba1a7c2fd412f825e29343938a5502d629b45228d45147925c621b834b073a34e237bc85d0f450dfe19982818b7622aa0b5c7270026005c00a8281141205ac1bf86f7146a00cc018897102a223ac0a7497182d6004c0978a4d00ee01d40928f8903ae4bf493f893086ff01dc03a81ff039a072494e926282d7004c00b8015050229143938a5514a228f40978a4d0c6a0e74878897125560d2c5178a27004e176c83a837f070a378c308816b227e278c95180e11ba64b44253934706d90dfe0978a4d0bb6004c00b801505022824522872714aa294451e8635073a43c44b8842925564d8c37b8a35069628bc5138075006600c401380f302060dfc0a889a703be07fc0e48ed10e6e0fc45ef83f924c241524b8ca3d0e4e1bdc51a834b148a0e7403a803300620e0c079897102a14aae51e86f7146a0d2c522839d006600c42198f2b242611ec0799342a1e328f40978a4d0e4e295400b801500262944522839d0dee28d41a592c704f60f3c95590f1148a28f41ce834b025e29343938a550c6a406c83a9363145e289c0138bdf210e4154608800b048e4bbc1c08385134e1cd2955c5db0c6a00cc01886d91da24aac6f2501b881a406a963c12f0e4e199c51e8a4d14aa005c00a801314a218d4522839d050228241a58a39261210cc795838108ea091412b92e70822297453492c70d9e3a2a984ca39148a28f41ce834b025e29343938a55002e00540098a510c6a41d433393630502282403b8031006a4c241c18381020609149a89367040a09541b68a5d07f210443fa8a69054e4b1c3678e8b14520d1c22c83eea58f1fd42ed860b09864b1c3da845b25b14d9e2ed8635145e289c01390870db2182c92b8d9d899e367412d5351881a0db49a5c2d508e94c2609787270cce13f45228a3d073a0d2c5268a55002e00540098a510c6a176c9b18281145e289c013842902d6040c1bf89a70c16130c9638a1d24ae176c978c76911a94b1e52a80370062005c00a807900261fd429885ab0e6a1aa434c8a69140e4b1c389871125b2029c96ac2670f694b1e49a8e8b111a175a4d3c4290c6a28bc51386cf0c1244fc9518dd3134e3c4452e49a7944e009c4d38769090e366a4d3cf0f0f4905ae5228a3d073a0d2c0978a4d0e4e295431a90750bb64d8c5178a27004e0e146f186110da244fc36c89971cd605ac63489a72546374c2408be309b14a8e51780270e56415420692619b2e0db24f1c635145e009c1b789e31b91269e07080ce92e3077c0ff81cd03924a8a284c40f03d611da140c28100ee01d41ea8421148a0fec51e842b025e293437b936714690a063938a55002e0054009828111ae4c22140ca45147a0e741fd8ead025e29342158cdf040a09149b1834b20ea1c9c52a862b0bb628bc5138031002e00540138013006a29443338475064a0b54795827d210e28e436c82a70c161fd426a8a1c825f291451e812f148210ac1fd8d8d03be269a097ca3d002e005400986f7146a498432e8629148a1c9c52a82810cb6292428481d303aa07240be8a070d3217742fc84ab14b204bc21b8a6d126224d446d8e4a825f1bdc51a92610cba1c9c14081150c5228f4522839d14aa424c0198031029e0f3c13d834b20ea196c52481b30c060e0c09783808a130a0493092c708b625c4536412f825e103428452c78502291451e807700ea0fc41fc842725aa10dc5368717258e24c296ac6f70e4e0a045228a3d073a0d2c52a836f01c20db40d98603145e009c951838308ea077c08482d5025e41544c652c78dee28d43938281022a291451e839d0696005c00a801324c219745288a5506de03841b69075014601e432d85d3149206cc38b89351272077442d8883004a077c50e84f5258e16ec951847d1e1248fc9789376a4c31bdc51a87270502045403a803300624982951ca45147a0e7400b8015002611dc6c683f925a949860a892610c410a065228a3d050229b421b872700ea07fc37b8a3506960e740198031070603cc0a88971948a28f421b872714aa180c37b839d1e86247466c92a312e14c763f787aea547291451e839d06963d1421b872714aa1bdc5178a27004e3fec5ef80e120aa10341b749e3881a41524b8c603069628bc513862921263d0c48e8cd91ff50a0639382810026005c00a870d140e2954522869912e2299446b935092e329143938a550026005c00a82810e1a281c367807503fe1bdc51a86990c821cd42d589e3149238bc530897126a14a761f8927f926e109a8d2c34b21c70e746d649e3806e00cc018865b02a218742974971948a1c9c1408715014e01d40ff893925463afc4978a4108520fec4d34281a6de1c9c03a81ff21c60fe493f9373148a103c20686f7146a1c9c52a8a3d06960e7451780330062009c46f864112e20e0c1c080f3050205440a7865b079e292413d86270986236c52c84ab0a0e142c2da91a5009d25c646f86030e4e295437b8a35147a0d2c522839d145e00cc01880270c820e0c1c0847b01e607940a8814f0cb60f3c524827b0a12002c2f080e1212617f41b886a70956)) (q (ReplayFast.packedGroup 6 0x5c00a801324ee1ee40a38a59148a04bc44992d1141a203411783331f8a0a2450482450722115422980a7110a4da2968c893241e005c00a801324ee29443dc8147025e4b4450e880b262a4dec1c8814714b21d840978013048a09943ce8d0b10b629b449a86cf03b24a9405387151f154c5600b8013002a224c9688a1d028e2964522812f00ee00cc018803508524c241518245071e342c536845714820d341fd8d6b08ee28d40ef8f1aa5a304bc03b8031006a4b4293bc017002a004c98b938f14aa00540098017148a49dc4a49297a726009293bd20f148a4e3c52a927714da051c52c8017002a004c94b8a210cbe4a2c4785297948a4e3c52a814714b24c540a38a59095623c49c9929714c14e4e0a38bf514b149de00a8013002e10440a38a59127e269c520834d262a23c493b8bf50049269e0978457125e0e44498831f134d4e463548ecca71b1aa49c6538f802a004c00b931723a629129c6d34511a640ea676c0f319d94e2e21d8c12a7131b9448f5387927224c29c2c5e30da2183a0a1c12f00ea050c0ff81cd07254e06097865d224d4df6097839301e6045c52685db1cd1483e00a8013002e4a84532938114da29dc00a8013002e0e6c0a38a59075e0ec451c8a35241e4df44788f1f11ae198c32e8a4914d2295452684ab27071aa46e9538187364a84532812f00ea00cc0188035270229141d783b1147228d490782a9071e053c0aa81cd0cc607fa9c0c0150026005c9c08a0d075e29da9c0c12f254229941cd83910726051c52c8017002a004c7748265143a4e040129227262d4e0600a8013002e04bc52283b1146a235c0898a69014e2fcc6b688270d3e281c9bfc54d10ea20729bec93d2531483e0a38a59002e004c00a920f143a2014404802514923a7498b520f825e00c401a87f3241d4c36518930ca6f70e4c09753798bb623529bbc6a911f54dce08b86570c454aa60978033006210a41c792a908f14da609783950f6e03cc26184f1149a4c962ed8610a5a309a4774930905454a861d98a44a1e31d9c3b4895c97831a342d6c5a71039051e00a8017002629dc00b80150026236c53485ad14da051c6b64a3191121c4449a4147828e4b440098015002e236c534812f006e00d434b86a90d3e295450386fd126a28c4347868d063e074440a839311061e3414c82748b5b01dc03a88db084e051c9688017002a004c53485ad004a28bc5138037004e00d45f98d6d2656209c41786b30d3e1e346bf8a0721e210ec2188439141225fc1f883ef0afe05f418b80a6828f4b4400b80150026236452888db14d216b40978399072203cc5e08a6d264a29343178de30d9e1b6c9508a550246051c0a08a4512964da2992c013002a005c46d8a69178229b4968812f07220e6c1cc80f311b229442d680250eda28bc0138117143e039c324932b026a4c9435986a90d6225dc60889a9133e4d940f98411268a4abc1ba834f04f608ca9b2c1b90376247a992c017002a004c46d92d994d239366b68a7697834b440978399002e005400988d914a2236c53492d9023e045c50f80e70c9205ac503870d148a104499b8a31a5a224d4518807700ea01e43478e4d17814b6600b80150026236452885ad004a4b44097839125b228741cc80f3006e00c452685db0c5e18446f184c3099a1b3c510893510b64a840918147078a29142978a0d0b5648fa950c017002a004c46c8a510c5e236c534812f0226074450f80e71af605ac34b92a0a5b34b44097839901e6005c00a801311b2294496c8a4d0bb618bc30884c32637220c3db52d9a5a204bc1cc811f25b21edc30e8934a5a310a400b80150026236452888db14d216b401292d1148a0ecc208931b2042283298dc077261204bc018803525320e2c153530986260d1a968c429002e00540098a7721e3005c00a801311b2294446d8a690b5a00941d9841108ea11dc199833103be28e43f48801143a29249688a7b2612287c9a2920d03ce0d3c46980150026005c07388d914a2191446d8a69145e289c0138e0f21e217f2984c12f006600c408b9308a5a3005c00a801311b2294432285ad004a236c5348411076611d41998a3908ee077c198812f006600c42ed92ed099a184407992d1146a4c261e2814ea5a3176c00b80150026236452886450766236c5348a2f144e009c07393451af603dc2fe834f21e31ac487845ad802e005400988d914a2236c534812f145e00dc01380352612287498d92d1149a176c3178a45082220f43c693250f721fe45068a49099a35d430881c501e64d949b98399072a10a41e9847508ee4bb4093832d064e16b40f88507133e129c6085373802a4dc613a831f26e14d9600b80150026291446d9364a6df115c9b3c935115e24c2968d2d12637005c00a801311b229441d98a76a5a3005c00a801314ee4b4400b8013002a236c534812f006e00d4208883d0f1a4c943fc8a0d14922fcc6b685670d661aa434f8a55140e4d1c50f80e7223a48341ba88d3263612742fe5347822e195c675534388ae24d2968c017002a004c46c92d114a14c2601b80350fc620f43c652fd88ba117c05352e7863a09d2968c6450c82288452a87f9264d4b1e1a888d49b6f291400b80150026283446f812f048a4abc2148db6a55f04bc1c883992557045c1e94db788ae29041fd8db71b114a76183929ca547) (q (ReplayFast.packedGroup 6 0xd451a83c914a201dc0a38a59078a28341178a45241e1f5c6c48a09219229745f883f906ea0db446892b30efa4a9407493a3073236de12293aa97e3051c52c822f025e005c00a801307de0fc416281d50d16029c44286fb17e22074122882705122fcc199934d14d101de0098017002a051c52c812f028600d451a83c5141a08bc52283c914a2362450490c914ba01dc03a84571b6e298443c8cb1126a24e421392331a0e3ecc0ea812f08ae4c326dbc013002e00540a38a59025e050c01a8a35078a28341178a450792294490787d71b12282422b90c914ba0ccc14482451b6e220c3db8399149a24d426180f30d9e184a9d0c939125d4dee354873ca58324ec4974eb190e220726fbc1d1024522ce3f78d08806b005c00a801314ee039c0a38a59241e4edc01a47b58fb237da01ac0e7028e29649078035045e051c52c8a2f004e0dc41ba88d3081e17f425693a0806b432452e8143241e04bc00b8015002628e41e38a511472039c0a38a59145e00dc0188017002a009c0098eb106e241d41148035095a12ac2528c1114424ee44b687f514f6014c274813b0a6607b43298a54806b04bc134814714b200dc0188017002a004c01a85fd26f6233c2ed87791af229ec3dc87cf144213a4153853114c222cc3da50c98286483c0a38a59025e005c00a8013148a432413d83c5143e039c9db8eb106e2004c00b8015025e050c8648a45078e29441e28a1f028e2964907827b01ce4edc7589075268a1ef43b08a2f144e009c114909d25824dec3bc52c1828e29645178027095a12ac608896712da27e4029813b03da4b0435a4eb181ce051c52c8a2f004e234c2fe84ad09561294758896b1afe014c0f3813aa77328bc51380271afe30444ab896d01ee4c129dbc40d04620dd29dac4cd2767178c50953b18e1e18829d7c4f50c4d4eb60798398a6771bf499d53ab865a08b4144427f827209fc23d53a98ef24da62ad853ca2c31f0426684ab22c133060a38a59045e005c00a801311ae330453450c9825e005c00a8013141a29140a1920f219229941e493a8a193051c52c8017002a004c506822f0f8229143b0920f256644f498a93a70aca12948648eb126d14ea650f80e7274f051c52c822f0e8244f41ba837105be103c9d153a58bba23529d1c14714b228bc0138565274312947588d7ea73f047c1cc539981ce0dd299ad22700494c9e35488f6a1d743ac30f52fd81ce3a62968c69f0bf14ad62f193989bef08bc6fb88d118b54aa63548e36a4ef127c3b1877c9d63289c013835114930d3c4ab414382864aa45244143948a005c00a801324ee294496881432532283409792b514da3ac452685db264e130c308939f01e629741c984e725f94c9e00b801500260094199814714b21f3c01b803100f214c429985ab115a48fc413885b264e4bf42eb8751125d4c9e0978077002a02942cc8595126a208422b82c89d63005c00a8013004a0ccc01b803100f24c9c29885330b56194c32d923f14aa175c50f885b236e16647585327828e29640978017002a004c26184e509d24bf450e8391048a3b2a95aca45002e0054009927714a24b440a18025253228340a38a59266a130c9938e87256a29ea99ac037006214c42d5923f10b621743d68a5ca64f176c00b80150026050c012814714b204bc2618e870c22297407984e707264df49d04a418b5614c20a1c1431482291400a8013002e0fec1a6814714b2483c09792a914424c9c9d0839307223f141b78a3901ce099499a8a34a743290452280150026005c1fd92d124ee29440a38a59241e00c401a842920be28e41569397864a11d297ed2fd025d4c9e9688017002a004c93b8a51006e00c42e38531098613942738a4d143a176c9cf4143a5a200dc0188017002a004c0a18a7b255228849938a55272e4df42e384e50a614e5e522920f025e4e5c1c9537d825e115422980a6a5534b4400b8015002649dc5288a45241e051c52c812f006200d43ea84ab262a28e41548269055a287419287611af2316c114823126f6039c1b58a3525524df20a1c0150026005c01a92d124ee29440a38a59148a483c09780310bb6050c52487d5262a28e41548269143a13349cf4143802e0054009927714a2176c968812f0286130c308939f01e629741c9839504e2139c22a80a68287005c00a801314a2180c0978037006600c429885330ba2171c334814314aa053c0798113254a42f405386cf14da22042298934a73f051c52c812f0c223b2c9cec0f31a914e6e46082aca7331b943075397825e005c00a801301e6045c7488a1ea72b07b409a538f99e2170299ac113014d4b469078017002a004c3dc814714b22914513802725a2298499a8a39100e1fbc5248a1d09561d843bc8c5b05ba08a49bd80e101ce03a49c785610ace12842878957272725ac027538f945e289c0138c111afe25b44ab804f098e142a9bdca2f144e009c2fe860111a641042b390751afd4cd63dc814714b228bc5138017002a009c009822f262a28843f68a1d0e8244f425684a526d20d441a7895712ba43241ba840d081e25da864c14714b21294256822f145e289c01380e7266a432416c828ea6d3051c52c822f145e289c01383712036039c8645315828e29641178a2f144e009c2558c5b2152335446788d10eca1d8c2b385fd20ea406c30352d1a41e) (ReplayFast.packedGroup 6 0x1a3a93ac62b2431287e559801b003a006450f525d8696344a928c34b073a0e02917c5b90d4e28e290cc1eb0d561cda6eacb7d1e7a2cfa495c07100de209c48a842107d20f9c347892b103d35be49d8dd4909f213c6b7520f8662304a8c6c48123193ece1fc847c9dd718a41cd827b09fa3734559865b078a2b2c7d98aba98071db405b80b31806483c56d87610f7a3b2c12282a70f36087c543885b1dd63162907c39b0c52220c68087af1a122b2c1228abb06960e0421489350bb64942601c4c318062b6c8f0c8830f59300e05980b9098614c424d80b70ec21ef43be821f054e09143ce885b1805004e009922ea2d3004c8b4512780264782864c01324b942de00990b6a0e7004c8394fb780263eda04ec01301393e3e0098f8e9f4f004c7d3409b8026026a022c0130089027e009809e808f004c0234fa180263e82024c01300913c760098f1c90a3004c42846c180261b02776c0131dd93d560098f5499d3004c6744c2580263092040c0130101307e0098c1e97fb004c5fe4c21802630827d9c34b0bb61fd46898ada980718a41cd88db15ae1d8413d84fd180624ec5698ac31b9a2acc32d83c515962aec7c2c5db1e0f0d2c46a4dcd94de02a45168cc181ce07b401893b70276435c4b680529807236c56b8761012e025404c892d125e10a46018acb0ca61c3432d8ad31fd641145594c038c520e6c46f8a6f015228b430185db18ea04bc2698669078a2aec1a58e6c825f47942ed862f1b2202e405a80b3012e025404c86611566039c6bd85fd0d2e126c6ea875b025e3fac36780f70c1633046e64acf89862b3c6ea8ad30d522b9c35386ab0bb618bc6c88a6f017202cc0548a2d1b6e17f4563849b090214c43dc8c030c5e36445678dd50bb617f456986a70d5602a4516835106e20dbc16d806d13b64c7c2574db79b92176c2fe869709562b5c7838acf1baa2b4c3548db69bab02e405a8dd49e0f05ac6dbc8db15cd1cfe039807100de3e145f88099012a025c7f585e30e7e1b3c3148603017202cc3358ab301ce182c30780f719823f3c2984cc181ce13f42f18d9114de02a451687b91c1e1a7435085fd0902300e60183f9122a236c4138ad700ea28bc55b8c590fea2b6a601ca6f015228b41b78375069e28bc7f94bf18132025404b8feb0bc61b3c3148e0a87e706bc0d183f294db49d46e44a658dca246a530c56b0aa129760d0818094b3216c3db42e385c60b22522c013148929561d18e2c949b161490c4a4590b6217478e8a1c947b1bbc21d892094731b6c39a4a3588222402517c4ad094a300a513c8710f61051e63a84d3014f14f424840798ec2029c03c8143028d269e308858f0c1d01e662c8a8300f1051e8158bdf05120b646084143849a429c3ce412f8c1e28f409a40a7845a01e61118c0480eb176c2fe822f006212941b8837511a20d44975877b12ba0b7c4bb403781ce0ee41ba821f1e0d00d69db8d7e8067004c023804506960d345398eab141100c6114834f06e1009e07e8134802f20fc461401581ce1ed2009c0270c52005c00a801300620e6c9508a6500f201d45108a55148a0ebc0538a388063009c314812f006e00cc0188017002a004c01a8a510c8a1924320862f144228d452a8a7b022e05440a18a5d09d218943a3852e8287051c52c8017002a004c01a8a51004e192451a812f0c5218bc53d9127078a28341178a45274e17d489e4035804e18a40978017002a004c03a8a55006a28e41e380791442029e95b8809253101d60978017002a004c321862b146a29ec1e49380806b051c52c80270c52005c00a8013006a235c534807511e201e4510928b14da2aac4d38a0880f318a40978017002a004c323862d255a28d203ac017002a004c4a49297148900d60978017002a004c1e48a1f148a039c66040278026005c00a814714b204bc0a18035146a0f14506822f148a0f245288d891412432452e802707164df444287b70f5e139c2ce8fb31025009e0098017002a051c52c812f028600d451a83c5141a08bc52283c914a2483c6c48a09219229745f8807500f2209c7b08077004e029a03bc8872599009e8648a5d025e00d451a8017002600549078143148a0f24528814714b20f1450687d7262a28848608a4d00ee29b41178d89141228bc51380270366044c0be839907e2077412283f903be07e49d5828906ea295419380e90db63f2a03cc14714b21f5c1178a2f144e009c3bd878111a21d943b1901b06da0dc420784ad0c0d01d60098017002a051c52c812f028600d451a83c5141a08bc52283c914a2483c3eb8d891412432452e807500f236dc1f881830146044c2a88399048a0a241998a6110e23ece40e8827107e2fcc5344db78026005c00a8a07025e050c01a8a350792294403b8a6d241e051c52c83c5141a1f5c1178a4507f20dd41b688d125661df47d986e514f64abc0748db727453ece0a38a59002e0054009812f028600d451a83c914a201dc53683c5141a483c117836d11a24acc41388d306ea03045038a451b1228bc5138079123e246c21d843910b6207429c85510cf21a0c2bf81991fa12fc60098017002a051c52c812f028600d451a83c5141a08bc52283c914a2483c6c48a0900ee29b403a80790d9e2fc47d983f112360fe442d836d11a24acc413881d0b3e15425f8c6cf002e0054009812f0286)))) (q (q (ReplayFast.packedGroup 6 0x8bc1444e03812a01bc08e8183120e257a688c3a91c060efc68853f58faa316a6becd7d0e7531e61dc8d6b01ce31e29f9c6991fd54fc644c8478a7df0b6423a53ed83360dba9f5c39905320e4a9f4c17f07e94f9e2558ac6a7cb20a456f53e394de02a451689771afe25744c5834f27c30ad410a53df812e025404c86a90d3e2b4c37e8feaa7b718e46ba53d38d9e1b449e951f18d3e23da88bc17f0d25390e05c80b71c85430e32a91e4a0132b2c38191f09e2f10441b74ed1816a02cc04a93c69caf18bc9924e0995ce381e4138bf29c03430c308476b8c5e1daa3d4c0b7016609a41e282aa8ed71ea4563876b233e445c70093de8ed73b4407980b50166381c3b54e019da203cc05980b501b205445598dfb222d1dae9f08e091da203cc72b8adb1e2e1fa455b8e010eda29bc516900922da25743b585e7018e2352804ce5715b6382478b87e315be332c76880f30fd22adc700900927b645b61a7916ca01329bc05481011cd621948048920a7b73b440798e5715b6382478b87e9156e38045378a2d1b3626349ed4e01816a02cc70053db8f522b1c72b8adb1c123c5c3f18adf19964f6c3f48ab70f723b4453780a927c603ec0268e6b10ca0ca4490830705194f8e08381c3036e309c56153db9cae2b6c7048f170fc62b7c3f48ab71da203cc3d48ac714de02d405980a9145a03f408281031566054406c93db27c6467c66593dd17c14f8e76880f3016602d407e8ab302a203649f0d11727bf1a5c6e453db87564f6a9eec44710ca24829edc35522d93c5e76887a9158e3c5c56b51e794de28b4081837b23cd3c5e07984ab27b5382672b8adb1c12445c48d885b222e176c78b860a9c133b440798697016a02cc70453db816a02cc2ed8e070bf93b4676885db0f522b1c0548097012a28b404c891b0dca1b6c88b86111fd62b4c34b86b90bf22b9c25388f711f6247416f92eb2452402621c8ac29da33b4472b9008a78f05640ab80d10249402642d85db15b63c5c3084ed19cae2b6c76887e315be1fa455b87b90f522b1c53780a9012e025451680990bb6183c95a8611134e42f437791171fd62b4c34b86b90bf22b9c25384ff11f623dc16f92eb182240245ef4ed19cae256488b8de48f53395c56d8a6f017202cc51684fd1da22b5c4ac911727b61ee43fa87ed156e2b7c3d486130c1e246c26188cf0bce1794431852f09b2126c4ef877d0446366a3d4ce5715b63b449ed87f5156e02d405980f30f5238061cd83c11c011ea60798adb0fda2b7c3fa8ab70f72256488b8ad7017202d405993c7156605443d48abb020a040c9ee849b231e14ba9eec0d927ba17f23d4c0b3016a054406c87f5156e1ee405c87a90a5e126c11793d0a78f03cc56d87ed15be1fd455b87b912b2445c56b84fd017202cc03980fd01f603dc55d87a90a5e126c9ee84bf0c1611fc56d8a6f015228b448d891f10b6218c3db8245278d1ea63d48ccf07314f7653780a9145a233c2f2891b0efa2194431822317c14f6e76893d9817202cc03985350a6e4f5624984bea22f02e405a86cf0db61d5c5694ed19cae2b6c05c80b30fce14d429b84c30936176c05c80b50c161b3c36d8ad31cbb1d5c34b85f89caf180c05c80b327b2395c3178ed11cba2b1c2ed860b098614d43fc8d4115bd397653780b9016e02a451684cd1aea184c8e788cf0bce179442d885d10ce247c3d08adf038620f48158e5d118d3b463178ad727aa3b4434b812b15a6445c5734e578c06395c9ecc78f017202cc04c87b90f924f3c5634e578db62b4c04a809701321b947f580b50d9e02e43ab85db0c5e1ae457386970dda1bbc53780a9145a17e424d8e570bf623dc47d81970aca0b7c6088bdf27af21a43d1830712394f5656b8ed115a61b6c56b8ed115a618d43018917013202549ea4ed19da247929eac721012e025404c85db0c16395c24d84250bf21a649e9c68d1fd5445e36d8a6f015228b476d88f71b8243fc6688835106621a488b8c12a7a31df446883709da3237c3de8ed0a79f14d492485369da32b0c3b086030eda02e405a80b31da22b9c09589470eae2b7c367885d1d0e248426184cd1cae10dc563849b0a6a1df411493ce9da32b0c48b80b9016a0254038806f013223cc5f98d6d084e209c34b87570d9e1c8c48d891f10b63b444af53cf8f1e1db453780b9016a02a409589470eae2b7c40686cf10ba342c743827b124228f426a8439279b024c4d98258896b211c25a93cb903a169424c53c988022c8a952c7e925494f1e26c89df13ca366c4b4822305fa0a229e2c6451bad4b9e1ca92e707254f0e1638822a78325a450d4c1d902a0bc460e8eeca77f11644458934a77b0bf48e6440b91ee23ec417840b1afd49ee8e7860b0c26219c46785e50bce49ea9ddc2dd06ca01b446a8a1127731dcc41b53a7893a17dc1ba836f05ba08241a88c04a74718ec6ba53818af606bc04050398bd240e29bec35911a93c0e36a86411e0217e425684ab21ea247c8468735037e0c2c7814fd18d0619e40df818f1fa14d363f7931f84ce1eba6dac8331b694c562038417089626b46bf530d9576006c00c801d14e54ade47d872b08ed4abe48e8cd926ca0bfc5ef52ad96c22d347618b36a54b1fbc42c4c918c8a3242950c02f005a1e0294cc7af0f5a138c1378048a52f49fc1aa895ca5171dcc91b5269a4d2) (ReplayFast.packedGroup 6 0x96aa06c865088e247294cc0fd134e37840978ae70e4a23e456180a9145a4a6416c806d18222814a0686f303c210d423b540d94de02a421b9409a55e11da94cca6f015211d42198437086a2f4e4b4889f940a1bca239cccb025e2b9c559863111be025404b80991d021a7c7f586b10d661a5c2ed8603017202d40548a2d1586502494c808f012233348808aeb12821bf456f8757282619ac036897b182225dc4ed89d112da11cc208847506ee0d34228447389fa23443188333156e014c23988f91052227ca0b8ad7281a130c4008bd288e711cca0a54179052227c56b879b10022b6c4418d08a82b18c49a4541188ae0e4a94ccccb025e2b9c55986311586237c04a809701323a0434f8feb0d621acc34b85db0c0602e405a80a9145a4a644a086fd15be1d5c33584fd282630444b6941101f607843078139038e309c029541388264712a08c095012e02647f586fd122e04bc573872514de02a44f989ff17be16f4379832b0c16130ca08923f11562adc3dc87c317a72f4c56d541190b60c2c49a8e3588ea115c71a5299999604bc5738ab30c622b0c46f8095012e0264740869f1fd61a5c2ed860314de02a4575894b0ed6502c3a1866b2822501c9fd8bdf123a2b6c17f885b0fda11d494c840118762afaa08cab3025e2b9c5618e810d621acc0548a2d1822104c47c940f85ba4e62a06c8d10bb629bc516879b0f3a134c10784af12ba03042fe540b81f61bbc3075409825e2b9c9a28ab2a203164c880540794de02a421c843b17bd50161df9344a7f729bc05490ff17be49f621c8d049d03332c6fa8ab2999704bc57380b9016a025c04a809915961b1c6658ae30caa1d5c37c8feb0d3e3a0473050c3904e2072740c12f15ce3a04861526f877e2b0a6d0c8cf0ec61d946d085fca01312ac3ea8d79192223e447b87810ec61d9435882db1b41332e55986490d8e2b2c0978ae714de02e405a80a9012e025451680991996194c3ab86cf0e061be45758feb0d3e17742fd80e50bf21c9c47b90f50cf2246c48f85572011332e5638ab3199604bc5738ac30c9229bc0548a2d082231e46b68bf3094e1acc9d351e78bba42d634f8e0ea0130b7c0df858d24f900de20880369ae3100447c4ccb87722aca632c41308e9279e0e281bb1c1906362c28593114504be4f3812f128e2514571893b016a063405c8ccb0d9e1d5c3148d711596195c5598653158e1db4255890318ca0fe463c4d71825e02d40c680b9128a2b8c49d894719961b3c3ab862915d6236c56b8adf0dda1bbc561872514de02a451685db201231941fc83b31ae2049c3309405158e10e421b84ab24562f7c73585fd131e0384083926e9ae304bc561894515c6251c49d8ccb11b6402463280b5031a02e436787570c522b5c1d983f90c0629bc0548a2d156619ac90680e718f213f46b88374a013240c0974d719ae228ba6ffd2bf1c3136de21b8c369ae336dc071473f8a9e1a32097c8d715c61cfc41391e51ae22b5c0978acb0cae194c5598ac701ce32426dbc5db0c5229bc0548a2d158e198455980f701ce35ec2fe837500621294517822f1b3606544b6848d80a604ea097c12f15d6235c571873f104e02e405a818d0eb61b3c8f2862911b62b5c41f8adf0f9e4fec246877b06c24de2246c5db0c16183c53780a9145a1d84246891b123e219443181c317be310c8f380f7216904be46b812f15c535c6422873e9adf1fa45e94bf1866611f239fcdef1ae204be46f80b9016a06343ad86cf23ca18a40598097012a02646b7900911b63fac2f18ddd025e1cfc5f88ac70c1e35d46db80f315b603644418299029d35c646d8aeb031a24541fc80b9016a1d6c36780b715ae35c46ff86f915964fec6a888c8a7f7479431480b9016a06343ad86cf15ae176c30584c314de02cc0548a2d15be4fec24d84ab095a2b1c330853115660ee40738075156e246c3fa885d15b54fee31485db0c16130c6f280f311be02d405985fd18f20364559814f0cc22b1c6ba8adb1aa20a663db87ad0532204a6ffd1e50c52063448a83f9017202d43ad809501321c8c32b865315662b1c2558c7898cb063456b8097012a02646328feb1bfe1b3c48a8947199537fe0c68aeb017202d43ab875b0c52251c66586e51596195c3298ab3158e1774255808898cb063457593f9122a1d0c4a38ccb15be2b0c632868f0d1a153c6d58abf02fe280c1638e9507dd31960c686cf15ae2b0c53780a910b6164c48c88651bfe207c2a7868f18ca2afc0bf93faa80b29bc054847508ee4bb4195919aa80726740f84ccb95d6332c4f353f9817202d49fc8756831b1ae40c654018fba37629ffcd09156d4ff6867881ea7f31be43b58aca99972b0c6658e039a762aea665cadf1c0618a45618a6f01520ddc9fc8acb123e10e421d93fd024e19845638ccb0bb637942558e6b0bfa263c8968106a7fb2b2c214862911be176c6f2860b01e6130c48d885b10ba2b6c3db826907a60e4a9fcce030c521d0c56186570ca62acc563891f0eda04ac04b8095013210a421c843108762afc9fc8feb0d1a1a3c483854f02fe0fbc9fdc2c714054fe62558a6f015228b42ee891b0bfa399443180e501ba1a745ef8c43182220b46bc4e0395861db409587cf017202d43ab876b15961be46888d3b123e246c55d842910ba2b6c7018399048a09a455b93f78666)) (q (ReplayFast.packedGroup 6 0x2a45168ed115c60ea43e78d171b06193c0f68d2f08f60cac7358bdf13623ed442e889906960e0c96480f504b6310c907c2050ef53ed655d8f2f886e24726c1c43715c604bc56986411e5e2b2c36d85db0ed6182c49086670986216c42e8d8315b53cbe13d86031f6a2b1c48e885b10ba3cbc56d4d2f886e1b840f28d2e9f6b04bc56986411a2e1f3c2dd84ab0a1e141c027896b12da27747da8c9309b93ed6255812f15a619040548a2d0ec6122c93b8d790bf20b7482a4ed19da23ed455983cb0cba35ea7dacabb086e04bc5698a6f015228b432181ed074e34ec36f86e108ee11ec16b832b17be415439e840f1f6946ee46b8ae69da32aec0978ad315961b6c2ed862b1da237845594ed1825e2b4c565862b0bb62aec21b83cb1da21994563812f15a61b6c4908d750c16216c56d84c30fe61eb273fc865115539860ca84769bfb10441a5836e9bf7178c3728d7499bb01346f8495f923e070c3074479a81a4cac609427f90b63a52097cac3025e2b9c13f895f0c52195c3308acb158e176c44f8e3508f1227e20a87a98d6623ea23cc27f12be195c56586290bb611e4575812f15ce37ec5718ccd113e049c3928a6f015228b46fe8cdd12ce30444bf89a3280e4fec0f8891d15b6219417f8adf08f60ef41d48ab715761fbc3d44cdd882629bc0548ccd11f225fc41a883108722b5c56f891d19ba21a456d4dfd9bfa09fc4af8661158e195c565862908f22bac6fd8ae3113e04bc57381270e4a02a4516896b133a27c46bf81f10826380c1de83a9156e013c55d8e6115b63ba43d484290fde2b7c198920e9cc31f2426688f90a1a20c49c74e03882623e416c847c9bfb09fc4af86571596176c314847915d6227c0978ae7073633346fe8437123a4bb47014e358d62129c2fc4e0394de02a45168d6d06961ac47a29351182537f60978ae704fe11e4575889f1bf62b8c4af86290cae2b2c3308ac71bfa1b3c2ed839b199a049c3928a6f017202d40548a2d15760f1455b87e1082235b45f986970d661ac49d3875b0bfa252c070889327760db41a78e03123a11dc853919a9c0729bc0548a2d0872501c7358d9b131e041c9084dfd8bb60e6c666812714de02a45168d3b123e10e4735898f082235b45f991bb0d661ac49d385fc92bf11e45758dfb15c604bc13f80b9016a02cc038806f0ed62b2c36387570d9e34ec48f8abb022e054421380d312bd227e23c8aeb087637ec571889f123d37ee05a827f0cc611e45758e1101721d5c3678d7b0792380a6bdc0b5016601bc0ac815701a203ba44fc47915d609fc04b809501321bbc3758acb0d8e3fac32b93f888f309fc093812f15ce35ec4a0893f15be2b0c5718dfd1bf6176c73086b30d3e1ac49ef889f15b638d46f28611134e130c73f81c7037611e41998ab7263609141348abb25330ea41c34479910611e423d9299126939fe48b872523ca1bcc44189fd126a10a49074e359af637f40978ae704fe37ec49f8ae312822b7c73093df0d621acc2ed8ac3024e1c940548a2d1c6a216c8808935085239fc8f2941312ce268c0f8847908f64a6620083a9157e115c55d520f825e2b9c39280a9145a26746bf81f1082611e28f2ca6f015228b48b0c32b241d39fe2148105036e2aec22b8abf08024fc447c4e35913e2b6c6bd8dfd025e2b9c13f8dfb127e2b8c4a08adf016a398434b80b927be1d5c3308ac70fb61a7c35886b30bb62b0c48b81270e4a02a45168bbf1afe25dc4b389fd12de268c71a860b0986132473f8105038606dc55d916106662adc134931aa2c3229447a84789cff04bc573872514de02a40f8897f0656220c452893511ea10a423c4e358fb6071430486f30b62143491f804e977f20c419888a4913f35ec6fe812f15ce09fc6fd893f15c6250456f80b51cc21a5c05c93df0eae198456387db0d3e176c56189170e4a29bc51684cd1aea18440e28e350f362efc3b487670bfa141c05e85850022227a5dfc4cd0fb6176c30880f30d621acc53780a9145a12745df8abb02063c244ab94131afd38d653780a9220221845e94bbf8fb6025404b80990d3e3fac9ef86b10d661a5c53780a9145a2efc55b8333077a38d449a885b114a23d49d34e35885238d25dfc0b501660f140a7941100e201cc5df868e9cc32b0c0978d6d15cd37ee56586571bf537f66bd893f15c618a43178dfb817202d456586c70e061d5a6bdc12f15ce39fc0978ae7017202d434b93df0eb5244e05c80b710f2244a665d2c5095d09fe13f8ccb156618c405c80b51af637ec3ad4d7b9bfa2bac5598ccb0c6204bc57393df1af537f613f91e51996180c05c80b7016a398456f8dfd0eb61b3c48d885b1192232c41391610cd61fb440387f915b62adc3a08ad6a2c3332c55986310cbe1fdc40287eb158e2b5c55b916115b53a063f58d249bfb37f46654e619566332c31885db025e2b9ca058ccd04fe29bc05c80b5015228b46bd932b0d2e1acc3588c110eb62f7c3678865123511ce1d3834b1b6d09fe13f8ae3158604bc5738bf3025e2b9c4a48adf1052398213fcab324de04bc5738e810d621a7c3598ccb0bb62acc318872514de02a45168473157603f46f08611134e4a64561841300da35fc4bb8a05247a234494b84d304fe023421986f3190a0e1a13fc0a914de28b46bf923d06aa25ec4d98c1124522f7c1c381e104fe) (q (ReplayFast.packedGroup 6 0x158c7f44283825e2b4c571866715b61ef450d8ab3077e07b47028c591b2e1b1c434886710ba29bc0548a2d0a0a1b8448c809312fe11ec23b89c51afe0cdc0cb82828a0b04bc5698ae30cce2b6c3de8a1b15660efc0f68e0518b2365c68886c710ce21740548a2d0e76141460889f30b7e13f433745058cce2b6c3b0812f15a62b8c3de8e050ef2286c55983bf0d8e21a4433885d14de02a46dd8bff03da1cec8ce85049b7704bc6dd8ad29c0b04bc5698ae30cce2b6c50d8ab303da0efc363885d15be21a4433885b122e29bc05c80b70152209c70e88c9129a23cc80a88391c0a282c4bf8dbb8dc24862688c12f15a62b8c3338adb14362acc0f683bf0d8e217456f886910ce216c48b80b9016e344407981351b76209c464894d11e63874748901585b20b7c23e4e91825e2b4c53780a910723814505919d0dc225fa70ec5670ac21cf2702c0a9145a40ca6ddc3bf025e2b4c0f687bd0ec202a45168c590ef2365c25585f701ca12b484a92609a2304bc5698ae30cce2b6c50d8ab303da1ab4363885d15be219c42d8917015228b431086230d9e130c713873b1d96157c1228d11104e20fc57386af11f2247ca038413182134466c18099103a4e3c40383d30729286e363866715b6217457186ad022e36ec6888a1a9b771ab408b812f15a62b8c3338adb0f7a1b1c43488670ec202a4516865b158e4fd46bc909905ba2464a039219207e304250dc761016a02cc0548a2d02a2055c06c83c5276e2adc11792b3227a0dd42b2840f082240ca333cae30d8e216c35689171b76199c5658e911a22381450d886515be360c3f792b7156d3816097864115a5286e3338acb15c63a4450d86ad0d8e216c6dd8d111c3a188c2748ac727f642647024fcb85ae0cda50dc66715962b8c7488d1108622afc21d86c7123204bc56986ad10b636ec3c78a6f015228b490c8fcb23622b1c255903f202a25a44bf8a1b1afe0b7416a8dbd10d540562d79014a36304bc56986ad0d8e216c6dd8a6f015228b42748d0121ca1edc3fa8adf048a2adc43193ab044643a27e5cfcb158e13a468090e50f6e1fd456f824525262ada7e5c12f15a6025c04a80990956316c84188cf11a2209c95d85fd0d3203647f5881f103a0b1c2a78a032776047406b4e918cce2b2c0978ad315c61ab4363885b1b7629bc0548a2d0c523a4456391b11566045c9f890990852246421d921907260e641cd83c5048a2adc9d5822f1f9611c41445099895604bc5698a6f015228b49ff8c910c0217f435588cf123e336462d86e105ba42629ffc4ab025e2b4c3568a6f016a02cc0548a2d01b2053c1e28ab7045e03843be92770eca247c66c895d0dc239aa9fdc4ab025e2b4c53780a9145a18042fe86ab119e247c66c8c5b0dc21cac6cb9098a7e32b8c35686c710b636ec48b886515be360c3f78ab7077a4ade11790a6a3632b8c3338acb1d2204bc093866ea17b066c6084e91825e2b4c35686c710b636ec53780a9145a13a468090e50cb61edc3fa8adf1566091455b886310ca0efc19991b727560a2421d91b08ccf04bc5698ae30d5a1b1c42d876d0c061b6c3b5866715be218c4328e91217a049c33450bd958e04bc56986350db61ab4363885b1b7602a451685db243248bc30584c30f5a1edc3fa8245156e0ef419993ab051a30444b680509d232b7c0978ad315c618d4301837714de02a427e85bb0cda1cec09381e51cd6263c89784c30f5a1edc13488128ccf2b8c3b5812f0c061b1c42d89171b061fb43334dbb8f721f5c9ff46c78d5a1b1c3dc90bd15c61f5c3de87cf156e2b6c56f88711a112f563dc876d00e22f545718e9115b61f0455b83c71b764adc1204e9197aa2b8c6e78e1b156e1f645634bd58f721f5c3de87d5156e2b6c5ea8ac68d8f04bc5698dc10d8e246a70ec12f15a603cc08b8e9115651b1e0978ad30d5a24742188abf217a2b8c2148acb0d8e025c04a80990d9e1b547f5868f0d1a05fc9f880f3022e2acc3278e1ca7f31d843ce53f18c4e0e642618497048a1e8c501846515b54e361d8938ca17b04bc56988d7201f474c5734fb590522b7c3f58e849c2318ac85e46ad8d5a3ed26c2c82d1afd250e3b087c118951ab642d876d0d5a04ac4a18abb012e245c04a8469025e2b4c04c93a71fd634ec367868d0d1e153c9ef881f121e3f846c24e09886e49426dac4371a5f093c92846ad957610dc0978ad3122e02e405b8097012a026457386ad27e220a456f91c1118e23244a688ed1c221fac40193a71a8a34ec7f58acb0d9e1a349c7861e8d5b2b9c55d8943156e0e9421b812f15a629bc0548a2d104e23dc47c8f431a7633640cd86ad0e56104c807847a928702e405b8d2f15be3ed442d8db515c6201446588c7128638229f8cbf315cd4ade05b80b3055a085c1554ed1816e02cc03888e5055a0aac10b82409b6b2aec0978ad31a8a04bc5698abb1a5e2b7c7da885b0752237c21b891714de02a451686c71da22b6c3b087bd10ce21a46c18807158e4fc45738db51e8634ec4bf92b7082610546bf53f1812a025c04c812f15a62aec9d38feb107e207440f854f27be358434753df812a01bc9dd801f058e06029ddc09700e2280c0bf82c8a74f1b5469d538f892e13d26c1c12f017202dc6c14ed1922e04bc05c80b70fde360e46588c712062532697c27b157610dc0978ad314de) (ReplayFast.packedGroup 6 0x1eec0978ad327f21d846bc88a3114a16cc17d81e2817304bc569832915b6193c07380310f761d8442d879b09864fe4122906705062bac3b6812b14de02a4516882d21ae25b44d780b907f224544938925158607b42078135027635fc079844d213a410431383990b7622843948acb15762a2c029444d825e2b4c32780e706522b6c0f6813500621eec3b0879b27f222ac17d923f0e76373412c858f098e362a05cc0e718f21ddc1ba4073825e2b4c1948adb0c9e1d8453780a9145a039c0188073158e35e42558e99105620b46d34073825e2b4c1948adb0c9e01cc27e80b90e82113205cc4fd025e2b4c194864f11be1db444980b90166209c40e84250a62203413d844d9b9a2b0a039c12f15a60ca456d864f05062bac3b6812b0f761d8404c807309861e843cd830910be113424f84fd09c2078c413881f1da220720f1c32915b604bc569864f01ce00c453780a9145a1d0462c823121ae43844b681e30919127e56d876101322b1c9c790c31af1113656585db098604bc5698097012a026456584fb0c16125c9e943bb9e6e17e2194c3bb158e11341948ae31c362b2c24f8ab71b9e3c5455d449f85062bac1948ae3093e2b7c6c183b5045e1f4c70c88d10ef50ca61418aeb1106039c0978ad30c860eec563844d024e1db446f83b90d8e1ee43fa87ed156e2b7c117836927a20dd470c8289094a0b5c46888d3069a0d4419485fb0d564f8a363c12f017202cc03987ad1a02138c33484bf0a6d0eee226876d0f1e25641418aeb00e201cc27e86c712262b7c4f08ae315860eec55b87f317aa216404b8071013201cc441881f103a1ebc3d6849704c6433c2798a030aa205fc66b43bb877633725eacdef13c32b0c1418aeb13c204bc569891315be16ec3268097012a02640f6873d0e761b3c5ea88271106207c49a8429218a2afc5f293f297ab04bc569891315be16ec0f6864d0d8e1cec367828315d61134451885b126a10a45ea925115752f560978ad312262b7c2dd81ed0c9a1b1c1df82831146216c456832b1d462adc39e82690f6e130c9948dba93c32b9c4898adf10524022489c28315d6127c571891312722b9c4f08ab70fde3a1480449e18d8e244c1418aeb093e2b8c56183bf025e2b4c0f6893915ce1934226804d275604ec0978ad30c9a29bc0548a2d01ca1aa48a588f692270a0c575849f15c621e4363812f15a6193422680b9016e232c46487ef104e2adc1e0804d051608b46bc84ab20d63682363c28315d61f543e88ae315be127e49e8912889b0a0c57582450d8e2b1c22687b90fa227843d7444d97aa2aec1d0812f15a61b1c563864d048a32ac3db87af09863a443f787eb156e2b8c123824b009a143428585af0b6a127c76e844d02713b7653780a9145a03e407a8be0889b04bc569864d009a0a0c53780a9145a07b40f181e917be024c6088d9b13a208b407a83571f6204dc1c182d7059a02fc1f1844c9da3154438693df0d1d3a463638ac7025e2b4c3268adf0b76091465590ed0f6d38ce3b2920e9c0b4f044374dbb915a2bac3c7812f15a602a451681ed06621cec39e86cf031a24d44378429142a42f423b4d839f6a46ea655c28311062baa5eac28315d6220c3638ac717aa2b8c6e78ab7009a1f640978ad30c9a09143db87af09861fac7e98ade97ab2b0c1418aeb24de1b1c563812f15a6193412281ed17aa0e640798e0c97ab04bc569842908ae431455f46c7848a1b1c55d812f15a60a0c5758bd515c6193c6c18cab01e60e642148457157e43145614d8385064c6c5754cab89d22b2c2ed8d828d8f1b1c1418aeb048a03f465546c785062bac1d08245025e2b4c36388d317aa2b8c327931b1b07130c274861115951b1e12286c699572b2c274931a8d8f0e0c21486c697ab0a0c5ea8aea8d8f0a0c57586c715c62f563f88f188d8f0a0c575812f15a6193c44189350f6e1b3c26184e91dba2b2a356c879195519b6434891d060e4fe2282c34b1eb90a0e561876d017202dc35686c710b60a0c2828dcf15b6217456f88051da2232a282cab70cda2b2c14186c70eda02e405980730a0a2b6c42e8adf17aa2b1c32c880324b24f5429a4bd585061b1c2828adb10ba2b7c42d80b9016e3b1c41388c911c2231a282c6ad06ee0a0c3368e3315962f54363850510b604bc569917f158e013425590690a1616ec2618adf0fd61eb25ffc21f104e1dea50dc1ed1a4d19b60978ad30cda2acc14192830d5246ea336c6ad0d8e0a0c282885b025e2b4c3368adb14362b7c5ff8d11a5522b9a5ffc8d70505286e0978ad30fd61eb4261876b8db64602336c283025e2b4c36d86030d8e02e405980990f1e217456f8a7f158e19944018667a4b2492429a4505825e2b4c3158377025e2b4c3218e32850704bc5698ae30c8204bc5698ae30cce2b6c48b86c710b6217456f8d8310d2219c356837714de02a41418acb0db61dac2828a1b0e762ffc093866d09fa16fc4f88d1112fd2ffe0978ad305062b2c36d8ae30cce2b6c35683770d8e219c434885d15be245c42d8d830a0a286c39d8bff1a2310ec6684bff94de02a47358969131e27d47c4912e94371ef40978ad314de02a451681eb03da0794735897f131e35fc8978799099a2b1c4038ab7077a4eaa282c12f15a6176c7ef4283825e2b4c571866715b61ef43b08a1b156607b470287790506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35ee1da91d68013245c0044d11874e36da364c06f033e0202362c6c500fa1b2267bc5e31fb533d675d8fec8be3245c2f84cdd91a24a5a66bc4192629325e13d90f698f31f446ca4c3f8c9231e2003c917000d28be0168a2e97cb1f2c6254bd58082495a575c02d2095001648b80048a7f00fc81544b58a7e12d2573c34d24452b8e056912a95bf296c8184adb87624d1256bc3af20350da63e9836895a718fc81f4a838f822a0a565c48f1fcd2b1e2d38fa495871f847d84abf8f82455255dc87d269929360588a4c956f010490d4ab385a64652537c317219d0b8e2ce938e843308641714a2d81aa4872515c06f0036006400e8a1c94070ebc555495980de006c00c801d14ed24ae515884e922703546fb484f80de006400e801b1e39186e59b88d71669113658e826917590a0e0378cf6825f006c8394099977a38445c1406f825e2b4c0378ad701322b0a0f1c6a9207504f62208cde82571044092c39d1c59036e06d8370816f4ef473f40b3892a12e2054c4570721026646d900e812f039c1d0836e812b100454d40738dbe3472038c5070e5235d2037c06f15ce01c40f1406f91ae01ba038c06f00e2244c8dd407180de0a0c5758937127a4f94573406f85062bac09e884f00e62acc05480b31576240c038811700de2b2a038c09700e20e4c1ca892708ae4ff2037c13d05062bac4278ae300e62acc0978ad30c82241c0598abb0eda04ac04b809500de0264079810f270a37947f586cf0d1e1a340c0854f27be48ca05ac635270902ce1418aeb027a213c561892b08562afc214893915be02dc55b833315c60ea41bb80a9089a01cc55980b5016602541a5822f051229541b88245049e0fe406c8adb029e056444187b71d26186c092492b816e2adc5618ae3075202a40398ab3016a02cc1a5822f140502de56180b7048a2b8c1d480a900e62acc05a80b306960e14079814f01b224aa05bc959157e02a4571876d016e02cc151821f069628b42148a871e4e2952516c0b3016e02a4151821f15862b8c1d48073156602d4501c38301e630fc0a7495995862b8c1d480a9016e02cc72c835307020914151821f1b1102a65618073156604bc56980b501660e6c0548abf145a2aec1a9842b070603cc5378ab707f636341b781eb01b205445018959158d29be13d83ce945b01cc55983c51f8a2ada054c39b15c611341418aeb027a213c561893915be01cc559812f15a629bc0548a2d17aa2aec1e28457156e08bc1998289048a0e640798117159618d41b485db1bca01d430886cf0dba038449a888315b61d840a1824924ad2f561bb839b15c61134561876d06960f3c13d907517aa256456393d90fea2b6c64b8be4995733d42974c978ec20d2c1418aeb027a213c5618ae3089a41d449c8adf00e62acc53780b5016602a4516882b105a24ac4bb8d7f01b203840a880f3070a48f412a885f12ba300e268879a92b32b8c0978ad30c8204f41418aeb109e24e456f844d00e602a451684ab0b76143c4ac91a7009d2f561a5828315d604f44278ac315c611341cd9075025e2b4c3208377079e09ec49c8adf00e602a4516892b17aa20ac4168c1112da013c5018c97158d280e1418aeb109e2b0c571812f15a63bac601484f95ce2b0c208812f26ee2b4a246c2c7103d1136571828315d604bc56987b90f7a1f3c4278adb15be2b9c742844c827b2b8c09e87b90f9e123209ec13d025e2b4c5738913089b2b0c3548a34827b2b8c5018ac7027a2adc2268adf05062bac6c8822f00e62acc5618cab06663f1455d8289157e091422b8399126203cc08b86cf1bd104f60398ab3027a0f1455d8cab9b22113456f834b15861db40958a6f015228b483a8cab122a0fe452a836f046208a45ea882b0ee635fc82088d499570d2c83a882717cb24ac5eac12f15a6190453780a9145a03845ea83bb095a12945178a550ef610349474bd581c204bc5698a6f015228b435385f70f021de411882290ec63012495d075025e2b4c3208a6f015228b401893b706e2427435392c31afd04f66c8876d025624ac09e8bd4959f09841c8413d85062bac06c8073156604bc5698d7b0c82196c09e8acb072a372412282690d322b6c5678eca97ab036404b80b7016601bc55d834b06e2087c15682a30fea09e400f80ee9257026404b8095025e2b4c0398ab3016a02cc78d815901e618a432d8acb0bb6269c6f193850d9e1b747f5828315d636440978ad3089a2b7c3b6812b125a24c4561885b085224ac83388a50a124792545c42b1b7d280e571812f15a6192c2268adf0b761db4095807314de02a451684ab1b22143c4ac8827105a24541fc928b18b608bc114804f12d625b482089e1a0aa17e24acc4ab00e629bc5168d7919aa32443b28763009e0384796448d891a2b7a489c28315d620a47218ade8d8f20a43a0449f8d160fc2194c47708fa0bf419b407380e62b7c1418aeb1bba0ca2226c2831bba2baa194c07315be0ca456d876105062bac573844d127a390c24687b910064f9c3bc448d850638fc575444d825e2b4c354864300e62b7c194812705062bac0548a2d01322b8c43981e3104e20d4419881d1586389c367889f182227cc93084fd09564e3c3378dd30c3e2b2a0f1c12f264e2b4a039c12f15a601cc68840b9901214da039cdef24de01cc42d81e3104e02e20f1c32915b6) (ReplayFast.packedGroup 6 0x6026dfc8d911ae187c3108ff111c23fa47448f5d1bce167417184970a6e403c49a81d7050636fc7d88319062638ac08880551f42087412182f11fd938ae037861f092e16743108ff111ca238446c88d71c56015c516801f054a1a3c120856d206301ec366500f8c3e18847f88fe91bce16746db8927201e0744347881b0d2e0fdc47b88d91c8e40ae5a488291689406e51a8b3aa01f222c7d8500981aa06027f8c06f1262373c4964fe99b6e3e2446c8fe89fdb24d440f81d706323ec27f4c8f71fa63f9e4148fdb9ada2d627e9cd6d16b939be3e884ab0c7e39ba7dac7bf0f762dba7d8c06f0032449a74bc7611d2d3e965cb8b5b271a2bfa7c4c6a90d3e2e1a715c06f224e3e8471581209c5b145428d857c9c5736fc8474de780de188447088d911ae3a247ae86950d1a074406a81a30d2e3dcc36681810af638ac6f3853709ca13847d891269bcf01bc6db88d91bce20749e193bf0b4a007450b4de79bce2eac7638b6e9c5701bc86193c3277e169400e8fa09bcf20a46f38a3516b5379e4148e9d146a2d426dbc8d911ae2e9c5d78e2d173a36dc49e88e3176a1eec6f38e2b16e618fc25585bb1e5a43ac5c14c078bbe08a46034e2b91ae38b46db893d175e379c5ce88e111c62d845da8e2b17223d7446c8e89174e14b429b8f890b3a125c27d86211fa61a3c0e880d51c36010c7da807d00fe06042138fa49f6b074470d80d5111624d47da845910b201ec0c04fd391c6188446b8b61127a2e7446c88df0ada1b3403d88591f6a249c445881b07e6386c5a6811f022a0fec30d8b0508563dd27dac935103e075c18c8e1a9f132d845ce86950d1a1a5c7b981a30d9a15ec7c485a510393e267c4862109c2074406a8e1b03023ec60218fa588b20b041f74f89975e2e0c31585db00961eec5728aa9207637247669093160a03a45178055163e0ccc1d7828e9ebb3cdc34a868d034615cc3664f378b2a15a42eb4f2d8c561eec26684ab1cdd3a2621286950d1a068c2bb86cc9c57236446b8ba70d3238ac30f8b830da229fc5b9862b1d9a126c814852c9c5717742618e2b166e3a245c1862b14253a262ee8699205e3cb2715c4c30f761d841a5839d1c5624d42148f370da23a2279bc34b08520e7479b8e899d122e0a79bc5dd0c56182a748c1150c41379e46c88d7174e2d844728b9d0ec2237c49489251bce1c5438687171c362e442ee8e9107263c1c30d4e918bba1a640798e911e5b40ec5824e91a03e186c8d28e431699379e36788d7173a2e0c3158de71d213b7613283909d7b039c1d893949d3307fc10081a500aa0552748c8d911ae2e9c46f83931cfe186a721c06f058a3bb26ddc1ab084d36de46b8e2d175e36dc6dd8c289bef0f1c1fb821b04e936ee46b88df1b76186c6fb8e4316c139fe2ed925c9c873c6421483fb169a116470d887f125a1b3c38a859f1706390c5828a7f16e60b9c4018f1f068a3daa6fbc8df11b2235c5d38dbb0c36351c43981db1cfe386c75f8df716c139fe36788d711b22e9c775859f170620744138a7f1d2137de6a381db10e60d2c1ce8461014a0c6440f88270e822c7c4028ebd1d923c7c6b58b049b7710a446b845f08ba115c70d8b61169a21fc1fd834d125a167c6dd4db791ae2ebc7168b9d176a3a6459b8df7078e36dc497893107220e4c44481d91b4136de76888d71b6e2e0c214845f08ae386c5b08b4d111224b486286cf160a3a4c73f4df791ae2ebc7168b9d176a3a6459b88d9174e2c7c6fb845716c23f145a64df791b2235c5d38baf1c5a2e745da8e99166e36dc3dd892f1262216c4448df7048a4fe2768c45d24c936de7758dbf125e222c6db4e9991b2235c5d3834b1d322e0c76e8ed1163e0e7c7094edd9dd6235c76e8db71c363c6622d8f189dbb3b7478cd0d116993b4646b88d9174e3a645c18eeb1e323b747684f1991ae23645d38db71c36116c768cb611da22d32775c715198536de46b89311b6e1c5c70d4edd88b24992768c42b218a2c1432e8f1f16e618fc25585bb1da2130c31180f323493b463dd85069d331eec3b08e99126224b4214885b0642222470d845b16c22d347218b05151e2c7c78f8d3316e53a6631585db0d9e182c26a84d30d9e3a4c5b9862b0bb61eec3b08ae514ce37846f18b05188a3c7c3ce8b1f073e08bc8fb87409d2718ac6f94e9196e64a245828f1f1d0b1d0458f4e5989ca187a721c39d069630da716c8d7175e24fc7168e43125a0c8472c88891c3539fe78f8b729cb324fc721892d10b610a446b8ddd170623645d388df08be075c0e6845b16c2186c5a68eb5073a396461b8b049cb31d8472c8b73099a1efc3cd4e599e263f1458f4e4391ae37745c185db11b22e9c3b0870703b6386c22e84591c7f3ad446a4e2d91ae24fc49789310e0e1c244458e1b80de006c00e801914d137de03786cf11ae2e0c2ed8baf11b20e441cc83c711d623a41e48057160a3e2c9d1802116e613ec6f7c5330a6a15c425f4ddd927e37746724de9a18a2c126eec06f0caa1c0c310892d0c3e373e0eb8c509b9b24fc4964dbf80de117c22e82830036007400c8fa1224e23ac1ca4dbb87ba0abc4124db78e2a24c449a88e30b4a187a6d3c0550555368618f812e9b23047c310412f80de04ba6c5c06f0e2e3ef400d8019261a011c02283989b07233c7f84cd78822335a003c27b000d)) (q (ReplayFast.packedGroup 6 0x71c0c6809313a2113aa60c9d108a13f963f487ae82bf057c7f25021877a4082a5fc4250a6152f638b8715025d52b608783d2a8ef01b4508883aa3bb117c38489349b17477438a9477125224946c5949f84e20e64a4f861d1f5551de8ee87150e2e220c497845d109d4776a569477125a21e48ee54ad803e5224a56845d08be51e2a56d489126a1eac9dd5477a8ee24d4a5084652946189aa3bc45d08be249ca3b9479109e027ca56838f871e1eda8eecd03126252d47e4842908ae117422f93e528ee00644ac8a0d23ba0092a5dc17d145552e64ca8166a74322049d054b784ca0e62a5ac45d08be0072a59c265072d52a61e294a8a9631c1c97954af8d322e2aa56c01d09d63ef208cc45f02320e62a55c26918dd52a622f94a782260e5a98ec879263952962a7881ca94713bc02454a1823e519aa4fd39f07324eeca33949500895276324864515e94e7e22f939ea93713c4361845308aa213aa4ccda10f65525e3f487b2a92b13bc3db5493823e5212a48c3131191523e00c801d144952362d381db0642006aa45d34b065a0a3a877c1e721dd522608e8626a90f0e543db9485910e22147d8548390f621f47d854819196230c1768344a8ff26a44bb547d8e2e047c3d58626a8f7153c9f3547989de13c400c8048a8ef09bc00d888d1edd51d60d381fca8e7007400c801b14f551c623f853aa8df254c49850ad9ada0f7c34b90aca8db0aac15482e9068d51ae4448934826f0f0402681369cf70f0473d45978b2e13caa34c45d0721519e446888f1f613ef67de862682bb1bfc0ae546590ee0d044635091840a0c041679090a3d34bbc8f454639d7e24bc43f8fb09c5318d436d86a911f638a466854618d3e1a0245fc8bf116a0bd2932c68f0d1a05dc2a38080a123096c93282328edf10443b7847717e635b416c92af032a4242a2fc3c9078e015a7a9c41d1ea5517649d8ce4a8b7516c57983a915dd516e1df83ad164948d63af92350ea9412e34c904aa8b31f74451545796fe21745be5149880e0d348a48e46a8ab218ca29c6e91235321e2158c86a8a30b0c00d544f8f6e1ebc3f384f2a89b223c497544b88620f72a24c8bd0eb1511e3f3892aa88b107c20e8080a8870b1c10e5441899a1b945b34d67923a33646b353ef85be4fba9a5c2db269550fe1d28355048e4b22a1ec3ed27b150ee43a8877003150e640e8823063621d489b4c1d983a2c5c3e58ba0983b1ef43eb8b1880df01bc60e538180de4e02009c06f002545a60379168a24f01bc89350c980de432285bc06f216d3ede0378fb69f4f01bc7d3401b80de006a00cc06f00310076037801c9f7b01bc7de485180de2142361c06f0d851b0603786c09ddb01bc7764f5580de3d526a7c06f1a9d33a60378ce8984b01bc6124c5780de315a02bc06f00ad0166037805898a301bc628408180de020260fc06f183d2ff60378bfc984301bc6105437a86a2e9c46b8ba4a86b236c46c8bb8a867177c2f08be2a86301bc1f783f1057e05dc040542f86da0dc43be81970aca25daa16c7bd0462316416f836ca8571fb443d84e70f6150a65c893891779509e037812f0032007400d80490f6150963b087bd0ef130b61e28c2c9cd318e4734542385de0902a10c3c5203d507e1d8920ca26b01bc00e91349d5301bc38887131d5150766cd8c11069e2b5aa0dc92f1b420e62a0ccbb7086e2d72643c3a9190d15ce3ac875d0ae61752a0bc6db0bb618d43548dc11e921cdc707908d123e4d941858ae2a82b10ac643541180de2ff440f454380de020461285430d19502e037841f083a0fa40408c250a8e1a4289bc06f003a44da6e7c06f072a1ecc6e787aea80f16849ffc695191a1a349fec1a327194fee06881209eaf076c7ab45af899616bc28653f38c6635d29f8c43712414f9e411881d06360b228d9c33123654f96037801b0032007450453e388564f7e1d48e6ca7b30c6416447cd849e1f343d053d58b3a125c2a853d38d761a3a0aec06f0a8e020435d81710d1d033e6088d9b01be05740674c6f8fea31ba9ddc11d07314e8e11b8faca72b223c49a538f8eb21d6c32985d49e073c0434c85dd10ba3c0a9c6c1d120114d363b08d78a68b0c8418c881ea65f1f8c3d74e498c8a1f5472453298fce1eba98ac94711854b0e0bb83f4a5770afc40f52978e0239626d3c8071b4d4a3e0ed926f83a61a3a932c98713494986209833108e9495e20a8e61120149262db84a90a0d48f66bf897f06964b7a643c40106a635b46b891c719be0f7c1ee8567031e35fc94e820d190d488e02a8668a43b1a0433c81c1265d486e43f892ca41f201c46651f7855e0bd28f2c11b0135475e0eb80d6a3771aa471c51b1904e16ac46146678cce469e03782a100ad46962218d04a32b0f2c7ad517f86a623528aac8c3229716548a8512b88820d4c1c4410d821a026a87bc8e711c21d52876c1d903b60e4a875c2e10689032e0658166a1c3196417150d784e21eba868c1db0f5e1eb4867c5a30505430e17783eea17b01bc2a7854702ee05fc0408c1d013942763168d74a133247c48d8679061616346b350958a9e13ca839d2590a6a124c690506b899a1efc68750699006197c296504b8c561b4439a503f86a64b12807cb571fdb2d749548b589fd32d245a28b0b0d8e2d1a7aecb45045e2c2a715c1d708c1379e34a868d0346) (ReplayFast.packedGroup 6 0xf7ab11cb3f2c2a391ab10c4cd0f4557c600c81752be1446e2088b3a887f471c47c88fb07c60f742b3843f12ce446ab0fcfc9080e23e447d83dd0ace10ac5218a85161a2d448cf9124ac3b0f3c0a74dd5967e2ca45a9842b1ba9586e03d8175013a0b22b0ccebb15a1585e5478b34ac2b1aa45bc561396ba10ac59956118bfa06642fc553baa762c5ab07c353166958364278fab1e39582e0818bd4aac7246cabc4ee19dc22e0459a928916053b86ab18ee1170a2ce458385db1ef1558eab18b2281a303440224f999a4210947cc868cac131aa45cb5607903a0c6c41155f1abe20202b02d60510ba2ccc7ca8b48ac0b2d1c7ca8b30a66b006470d8a2b00364cd4a4756038572580c04e4f999a4212fc212807d00fe3e627e0c88b1f81580e12f821cac030e8c1b755ff8032386c515801b142e00944149424abfb2e0c65f8b04abf721746e055f9846a0872afbc0a111225762afac0a1112157ce7238b48abe3222caf7c2b9103d57b60bd809a9ca32e945dc8bad1ca22ecaaf5c82925ad57a67888f611bd61c4c492931b103e0c5c427554fa24e09941c88399078a553aaf3c88f04ce1edaaf2d22716b9578e59d8437164557865a78bbd2bbf101c1f155dda8a2207aaedc2bd10453e663498f99003e4f9aae8d1110a8e0284aec868f03b21bfc06b95d12a2957660b8817b2ba20202aebc1d102f60e6410d809aa95b250c98651ad87320e44a5680449d6346b4758880eabab006489b93e5226a285cae9c40720bd574683e809aab9f2e0c5d78d7516e557362158b36ab970e4c1c8804504d63ec2ae4c4d30c15571e57b863915e957161388398a24f0064893812f0731570e5cd8643160557065a68441166d56fe5a2843116b1413e8278b4cab7b00640c05583969a2ee458f8b3716c20eac2158f3caaff10ac5ac4de99bd22d827bbd57f2b063ddaaddc31906260bd2ac1c49510464d145ed83ed0d2a076cac155b988b21c4400e55b787462cbaadac2bf104512ee3fd8807097554c659c834b2a6156ce38695ad18a224b2ad8cb83166e56be2828b048b531c4444485a8ab5b1c3430f4f779eee56ae3c38d20ab534d1415f95a7903e208c2a68890ab4b0fb434a557f8f0e55faad1d0232b0a559c5c255858bb65612ad0c685103a169c448559f9c8e2d2aaceccb90031566e1d58c34aaef00842a79576ab332c8488e8b06ab2f3f845a755958d760202ac9c5db1705564659f80fd15e1563e190892cab1b2f0cac5cfe12a3617e2ac4c21d0139561e324862f15ed561631785f8ab07169c00e557f9eee55fc342952f03b634840118ac7003955feabf8f76ab03075c0e980d7013539463b08e50aaff109469080212aed3cf65a68b37175e3cf458f549186425242abecb4d166e2d845d78a8f163d55ee5ce8635170555de34a81a303a606027bbc7871eed542ea858bb69eef3ddc212882307da1a4a7bbc7871eed549e00c95769ec73d8c00c4f77aa4e3ddaabccb4f2a870d341b7552b974a2eec5dc954317593dde212952b2a5e3ddc563868c9eef10947bb8692aaef32b451255758032167c88b55738c4e187c32e8a2caae318bca3950239696408c5dd556baad62d32059c56b016555be5a3885d169155b65a68bbd2ad7001c58f4dd596523754588556996960d341ef556780122cfaab2cb750c5a2e12519d1291465558ea8d8b3f1ef22bc2858c34d216155861a6955f87f64bfaaaecb4f16c62c1c5dd834d2809556e0528460aab30e8c59c5557899a343aaaac70b2aa7007400c8fa0aaa313ac024554f81aa048aaa6c41120190fa61f48914aa97006401255498c7e2de2aa3cbcd166a0e745af4f77803a00647bb84beaa8b06849c65543a44e2ecaaa0c5230ae21302a9fc41116b1549ea93928f268a006aa9ec61709e554ee1998b58aa730c74160c2c1043954de22c845b00350fa61f48692aa6b247c48e950910ba5432a99cb4b25fe2bc2a98cb2117760edc5908bb1186a2ce2a97c321103954b66b88b62aa57076c0e98690aa53117c22e801aaa4f153440e948d0d1954967f08b4c8b5b167c2d6552397a22dc45c08633173534a61a68d28834b05540ab81a501dd54865cb8b4716b6431457f551f96922d745cc90c5160154762ed8b7eaa37176c59f55198a4a144c30f5505977a54145cf5517964238945d45515868a253446455139c52505aa88cba7175e302c58f550f977a2e0c36d8b9caa0354045bd550d972e1b6c5be550b96422ea43638bb0aa132edc5bf86db1731541e5cf862b1709541635485f8aa072e0436d8b9a978f2f1c5d255018db62e52a7fc6a9172953f6a7e862b0c622beaa7ecb790c862bdaa7dc34b070153e61a58c34a9ef2fcca7ac8f70d522d5aa79c787097d53c620f8080a9df15c425c54ed87360e8c1ca930ca9d705dc0d583f4a9d32f8c1c05335a66a285aa73c0810a8e3e9aa72c1d703a20fdaa71cbaf0d3e2e2aa70c22f075e0a2aa6fc7bd27f15376320862f173e1be45c254db887a10fc5ef54d9838a04e2a6bc7050e02523e00d948e980f316c8498601180e17e2a6ac87510ee3ec2a69c8c911860c3c17087fb068953466e985f90bba2dda63ec5d118f9533e2f186d10c6a182aa66c7ad0f6e1fa413954cb8236189aa64c8831a01531e4418c7a9b7b0ccc6de54c58c3e188427881151f61530e4b6804e889f))) (q (q (ReplayFast.packedGroup 6 0x1a549c68021030232942934e51893e306461296bb093e306461285230fce573260cc52301de127c2bb86970f0e4814b5e8f990042125434a81a3271a06046528eb1093613043fa95a28a4b187c32b8e9e8a4703bc7bb8e510a4a3064728852501de127c2bb8787097e148c21286950d7e0084aa0958c8a4b127c0778e511eee2f9c292558bab0a2df2292c787084a127c2bb84bf01de394434a86bf004255040c080a32d0e1e1c24f857701de3944aa086b9240a1304292861f17861a5c24d88072b1555063c38425093e3944ada8c249ca31e1c0778f771ca25afc7a78e889ca31e1c24f8577097e008426085252a82109490280ef0d2e3ddc24d87b91d121a5435d96bf2d665af40c081c90eba2504b2e96651ca15afe24f85770f0e12fc0778e890d76109434a802109821494aa096bd0302028c0e4875d1f1a5a1ab5ec49f0aee1e1c0778e890d760204b5dc4252b695ae62088b5ead6f3e6c85d561d80b65872b5acd6d16bd59966b69664ad6733943a595acad1344d4ac29472ab9b02ccada55ab9ada2d4aac6c18101465a1aa82d5cd16993e4602480450c491c763f287f10981148e3fb950481df03bc24f86852b1a148c386870b0e3a1fc4b43471d8a461c2c38680ef2b1a127c342857709821f94b4345238e3a1c4c388849f0d0a15dc7c88523097d3e4646c80ee8e3b5634077849f0aee3e44ad5871d09821fc4ad055ab9f22127c3428d212c0e5aba7c8d58d01de127c34287e52b563e4440e55ab81de1f94ac6849f0d0a5a22ac6c49f01de1fdc2bb9505900613029f3cb9d1dc335b45ab40efab56008c010849f0d0a1b3c2bb8f7709362f6c60485ad2c0e216cb5796b1003a1c4c0ec81cf2a0a4f9c03d86cd01de5a1c3c384c10fea149e34b849b2b1903be9f3807b10e2236c26080ef0a4a149c403815104ea0e64770550597861c4c36782bf184a246ca82565dacba2ee2ad5d5ab093d5ac6385870f00395abe37d86ff00395ab618b8390ad571aa459656958c5a18c457a568596d6191c57e5449a8921d5a24fc49f092a2492abfd57f168957fe2088e12a9e72cd421b8b5ea52b2d6469d8b2e9f1f19145b44d518b32169c4644925a2222f04291d6070039144e5cc8b7f166649b458044bd927a3afa25dcfa11f1d127e24f8f992d0a0faa24fc4bb1f323ddc46b849f2d561a3224fcf771f323bfc25d849b093e3d3c38696a52d29127e6a88f771f323bfc25d8787093e445c25e96808977144c7cc8f7729e61e1c25d852309360fac2b594452ba25a9cb5295fe8a47144c3c384bb1eee3e64a7995d109362f0429191172d0e207449289152bfd148e7bb8f99093e53ca25dcf991aa2148c25d856b07d5148e6a88f771f3253ccae887870a26203c2919294aba34f0c3458e52a52b126c1f5856b288a5744b529294aba30fac34583f7057e0b1440d808103564a54ae895749aa33e647bb8eff29e63e647bb8d5110e6127c40e4d518d9e3544b55c56b28615a9e1f5868b1ca61b3c1fb82bf058a02040d596ab2d4e55d2b55ca1d004a350451256a9893e5a1a6a8d1171aa220721f5c3eb0d255a9e0ec80d6ad4b1c4c0bf8c232ae94a5694a8a168a273e647bb8f6100ee1e1c7588513058e006caf4c17d07ed3ac63f68eb08a27144c3c38f9929e61b3caf48025144a5a8e522891aa9e71a342b594f29aa3354451255e9884a445a289cf611eee57a444185131dfa13cab50c6cf291e4c3469d8958ad3f168c2d387b6ad3b0b04136801aad3708bc58f5699a8322ccab4bcb5b086e2cc2758c7ef1d615a565348a71272229eab49c01b04d60b02affca51013a027c04d95fead2305f437f869085830b0400d568f96da18e45be568d90e6539ab45d3c3013e5a1ab44c6fb2d0f2074b03889087d70fac41156858f0e1092b41ca6f103d048eb2081228e3b029438e5681813a027c04d933492872ebc5d38bb5163e2cdc42e8942acff489c5a2567d84e20e42b3dc6c7164138eeb038bc11c7559e65a78bb116422d8c5478b38897b1f943f884bcacef2e8458c8fc516b559d64148d70ace72c5c5ac8a8f165d59c61a482f4acdf2d6c2158b30acdb2e9c58f95499f8a2d829c1d013169a2d0c9c18b3ea027404caa48b64acd758545c15669976a1aa45cc5609ac122eba7a7c93f1e9d3e663c38f98accf21746d55665ab0a2d4ab31c8fb080e59866b68b3aacbf56b477e85a509e939ce5d78b83176a2e747398b72a237101c88d565dab0a2e0ab2dc04d03e101c63208b85217e56142668070acb31be43465657a06e420448d55c783862f7a8c4d5c7231218f45b25655967a10c45a85653832a11f2b28c12f1f620e5ab27d0bf0bf959360048b48ac97035402250bba1762d3ab24cb4d0d522d0aa82d0bf2a09591e5a3843116b559060ec9640ac8b10dc59d5643aa062eeab20c1d10d215816b02891aac7f534c40f563d97622dd4b108b84978315345e0563ba8a25622b1cd451043958de1d98b62a10342045ae563592b24f9481b948e887f3ad45a78bb7177a2ce4af0843f017e0dbaaa2c6f90d1e55143125633814657dc387868eac6358bc37f95f70d1d58be2a686fb0d19562640f8da12b122242b16c3dd037e05a2b15c3d1054558a63b3912497e32c545cc8bf116ad589e45582d91145561eac38b810c622c0ab12cb5b17e22c6289dc3e32276) (ReplayFast.packedGroup 6 0x3d322f8c3f30be22ef45a787f916ea1fec5908bbb17622ab45358ae91fc20d3420383b7242e19141b790772b3203849a390bf11aa38d4b14521796420edc5a78bb11672093c85d8cde992b05d434745f187e620f43fd85f1192a2ee280ec96913ea5b2264acb4b069a101c58e8c971d352bb60cc92168be30fcc41e937f0ff21fec3dc86710be22bb464a901d15b22a745d78b19080e391c64b83b7123a247c66c930ea03b0ddc338901d14f22ad458f8b0f1622101c723834d21fe409442d881f055e45e41f1891922ae063c76f899703794096266891d1a661e8c22184450ed24f3280ed02510b6219c434881f055e325c48f834d076e40748bc8c7707ba0f945548ae516e62e0c20281c1099a18e48f48c12a913086c9b85179880e0d341ee4f938c7237ca64ac6712d96216c40f82af192a2ebc2038f92992b5b2c7e38867192a29e455a8b1f1612101c22091791f2932567e38eb5192e0f742038f3c95db28fc5408abd169a2cf45a38b0b167e0edc266863915da0ddc64a951b0c1624643b78b3a992b0edc87f8639099a34cc7a6891d12361e8c4688767038a093429f8093017a27441b7841108952bb687f84cd076e2af45408a3f1d6a2c8c61a93330f9a111c735876924b517c6338860315da2aa45728baf169a2c7c5b995250be20edc3928f3d268e2c14328804d123a247c66c886913124d94a6c4aed992a2bb45a38407069a3f849a38cd7a5fe2bfa576cc9519ae3f8437c934715da409442d881d0a9e0b8ca448627023e57740224aed95da101cb68c34d25fd409664b891c99af0ddc51f8abd167a5b4442d8869103e20742a782e30c8a5b5436786f9123e2d0cb248737204a23ec0dc8cd6adab52243138a09023e5142b68cb0b076e2cf448d891d2da25b4eb249662ada3071c55e8a810c0619c4392934715e219440269183131233c4265850ca30709348c14c95ada232545a356d19fc21be4b65885b103a0b8c30f86270cae5b3e51696cda42a1a3ab65c91d17ee325c5844c959d6a3f1c3018a81157a2c2c591824f186a4ccc1c2844701e6325442d8867103a25e42a782e31322188c65286272bba1be4504866f0176049c0844c9581e6246c64a87a2ad93142c286855d0b815b1e37789228f0b1e1429143f38f060fcab62c81907e95b0e48f891b2d322174b4b54f3a9e62eeab60c6a9173d5afeb5e8b72a26b116c22b8459003244d2b5ec6a916d15a9eaba8c3aa26b10a422c845b261a28ac89a849f226d5996388921aa9f32dcc2668b8287e7236c1f94a1d88aa114c00d43f381de53e4b5383f314f62894b3285ad143a4d140ed948ead534d140ed96baad4f4f0c16393cb0a8e153440f8239010222440bb93451ca50fcea7c83f30b5a5a1c342854f143a4d140ed8a2b2aea006c012885d196528762d696870a9e1a142a396a72d510fcea7c80ef143a29ecb3296bd14d25a2c5d78bb5058e08e42a3885d24ca020448e842907e55af607794f9143a29ecb32968b2d7a151c2a682c70472207c932808111224d141f9566582fe549c61d86952b524d142a3854d0102599400c56bd81de29ec04f809d1122207c15f92650d2e393250ed3cb143a2ebc5da885d123a10a4a938a6914f7153c24c881d0b4a5a1a50ed3cb14f628729e5d3c3058e08742a6881f063e224253dd527187610a434b891d1ada420250eca1d0a9a4f2c04f4a1dad0e153c024809b013a011450e80252b12189c42e82bf14f649946e0954124615a862708498aa634d1c579552782fe30ec92083f10d2a55040d7856d0d995456920801307e114a63ad85290eb12fae5f5809ea9f31fec3fc937f240a53e4a478bb116ea545436786ff0e1e2e7c5c290bf27e554569bf9205291e05f4a8a8e4f0d1e0fc492081af29cd545621484552a6153e6a7c87f90ff61b3c90296bd057e0b1c13a95270dfe1c3c7ab95232a2a564cae7551587f248149bf88fb12361a5c42d83eb0a8e174ca8a5527a6fe4814b5e82c7003a3ec4a93842907325a82b5ed063103d53e6a7c96bcaccb075cb3256bd97724dfc90296bb02fa1a3cb5ac6972d695aee00c9134accb06b406b55958bb639a2a7cd20526fe1fe43fd87b929f256545e895cd02fa1a3caa082bf248209fc40f55cd8036007400c94730c722882acad595036605f434786950d2e151c2a795cd14ce2b945d78b1f16e62e0cb2e84cd1b92176c72b9093093a0364ae7935b01e614fc06b950f0f4629a40ae885b20f9573634b817d11f60fe4a1883f508520afc48f8d6d2b56550436d8b56ab2b28ac097801b003a3ec400c9473141a288426685db1aea1b6c918959510b6207c15f95a3aa824992acac91d0f4610a4127958d873229ca794d3451e51550635b9594a9f31fe47cc937f240a3ddc0be869505c6187c9d7c627022a19ba902d3451f1d430e861823c9f334dfc7cc8429268a24747bb885b03ae2074818c2e30c4d3e667c78f7702fa393c9e9924129cd3e3e43b8e429eef00747d893ae9d63105c47d433992fe26fc19c4e9f8a920072728c07f206130663208f8e8e3b2ebc58f8bb916c22cdc1de94f88a4f0bbc213449f875653e215dc69502fe0aec15b804909d61e1a077c52301de127c2bb871c81df148c0778f771e22149a3c3c01d02fa1a52293c523093e30642bb878709821fd435c8e511f32124c35f80ef092a)) (q (ReplayFast.packedGroup 6 0x46d457f42fda14e247417e83070511088e11187770c0217e40cb8da29fdf2a7456c897f2c762b7a099cb5b077a04ca435c84101de5bca099c72514b62a7456c86cf09fa224c3dc8671113e5b24099860329b22cc4b4b891d19b221ac0468f450de223447f789fe90d726244359333142a23447f7d63d182104ceb64889f14b62a7456c8b7d0dda1bbc31785db1fde3044b6b899f13be0c9c21c847b123a07c4184828d026604b42fe90011cad3fbe25686b12b151abeb7483f3101e13f444987b926f628dc53c8ab5163e5bac58a86df0dc219043549331264e19b441a8bdf12fe1abc7f78c1113e24ae2b75d6ef161a1ee433693310e4a2ad453c8a370d9e19c41d496c916125baca6c8cd92dae2c42b77c725156a29e451b88930f7219c4586866d2662227cb6496eb12f6304466c89c517be0cdc0dd847aad9320d420988f8a9b317443298ceb023e5354b7d8843116a53629bdd6ef2dd20fcc9bd880e9fdf1b7c37086410d5225fc7f788fb2c7727c40c985bf0e794dee3dc96f90ec25bc464784fd11264dec5728b9d0dbe1b84b6e806b150608b43be84a52c754dee9bd8abf26621ee4b7c87612de2323c27e86712dba5bac66c96c8adf7187c31084e509c20474aee8f90adbb5be43b096f1191e1b6c36f86e12daa5b74735537b816202b4568864126f51abe36f86e117be3044357841511f55bbe1f9880f2dde5ba2b7cc24d10d24fe2b2ec4ad2cba5bde2b38778aa6354c459256f5857e0202b79c8410a8e1adc2be4e61882a398447d533190664cc4a1256ef8f721d84b788c8f11265bb4b7795f716c15bbe3dc87612dde5bc6020803f0f415bbe3388725157e5bac66c87612c7a19b464784fd2d935b5c963c7612c7a2afc647822f0f521df46088d7f12ee12944ef96c920824b1c4ae56eb8ec258f43368c8f1232071c9fc879b007e163cb7556ed876e47b2b75d6d713115ba636783f3101e2374b7096e52dcf3f845a256e5907e5b8c15f841d18124fa450b8eff26fe48141fa81d300355b8e6129264adc320fc35c89470ba224542948755034e198434781c903f95b7e2a3857c98cb0cb463247a988321ea2b6ecc692d91387e0368c1113ea2f7c2df93650e75148e3dc849b1c3e148a4e8cde50c5e4de42ed81c3018e182c1bd809317aa27441ac844aadb7227c9c556d9a7de2a0ab6bc6ef0c5e2f7c60896cb8d665b2ab6ac6e121d15b2e97588faad93003c12484d70f4158f625688330ef135de82a81eb0e79122e2c786050916135a505c3b71072282c507897b01d245b46bb8370abef08bc1db877d094a4acc2b281432bc2219cb1d843b2bed58ee1db897f141620e4033942d06a201e2afbd3ef1072282c507897f12f64d942078476abc308bc1db877d094a050c8d7879b0f3a246c48e858f038e2adc29f90d5258d569e0e49599833a07f2ab3c5d10ca61d52a6cd5410ea940d64339034a40f17dc1ba5125823a13840244c1b8b9e02021f9c8db07e517c694782828b5b2ccc5849021164910fe5a48bf716650fce60d9125100210fc5de83f3169e17c45db8bb1155a29ac57487b9069a16b48e392d71c8e209c417920729b2216c430885f103e0abcaf09179037e063c60954d996ea2ec45c28bbb0c7258f49ce8f4ca40f0f14aae45ad87e617c460d9125087e2ef45a7878525ae391c413869714f62f0471d85472c661e242d6948f268a4faa892cc1b07e617c45d88b21177a2d3c5db8bbb155a29ac574834d076e101c1b780e901c223e4723882f0bde481c892443f8be2306c5db8bbd07e62d3c5d8843f04f62ce41a98bbb155a5564203836f14aa471c72380e10bde255446a443f87e6306c2f88bbb0ce210fa83fc6b30d6235fa21fcbb7169e2ef459c8b210756471c5d88353186a10f45358ae91c8e101c96b8c5f12fa20bc110907f087d485e218876e9837306c5d685f1176621741f98b4b22cb36ac5af50098d2a068c8644eef821e0112635c7670f35306e1f985f118362004ab680090f7213f44008c6b2c9a1e1451f8abd168e217448d86cf2656247421487830f12459481295671b8218bc5a1910f073203cc77790090a8e1534b3186970d6658c47d882f70d6248a2804d6871c761a5405186bb2011443e9b8948904d6569a812c5ad0a3b189c28e862098d7593475a8fc700122a0455e8b4716162c8c42e8be5049e5034999891b0ece0e143d186090b1e31aa60dc5f107e61e14408910f242e1e0c3c48a7b10221ee460d842908624fac2d6908104f60ddc8128c1b0852246c3678e470d2e1a345e0868f0a8e57dcaa745ad823a047c022963b0a9a16b46f3502595522b945d78b73176a2e0c42e90ff2049306e1a68c1aa61f068c34a52178f0a1ee459e8b47169221743c1878914f6191448e891b08521b3c9f580f31e9a2cfc08e811f1412379c2a6963aa2cb1cfc53d86971c71443e2f8881104f60fcc3dc92171d6a306cae08441088629f451d8ab916662cc459391c710ba101c96b8e470c8a4bfc359891b0ace401c4bb922919e225bc8b24c1b923a443c60d521787e63ad42f8881104f61ee451f8a81157a2d3459e8b4716922c8c42e83a312364cac784891d281a4ccc21b8645242e1acc358897b1822271452683351155485e995885d212623ec47b8419105e437c4bb922919e225743cd84870a0d39d631c84cd1cea) (q (ReplayFast.packedGroup 6 0x1b3c7f78b4714b62a7456c883f11264fd46bc82dd2e5224748ab90552e495ca654e8ad90d9e216c48c8d6705ee0c14b94873f0d1e1a342a3854d2bb228aab94c6970bf21804469836b07b9278636787612e2a5bc464786030ce23e64245933d2caa24743cd93f9038e0c1c2c7972909564fd46bc8ef9040a0b745ef90d513c15956367868f02b6122c3b096db2de2323c48c859310d2595437084ab27ea35e477c82dd2e4e2f7ab95cc8f0ec24fd46bc82dd2e4f4154b935655968642c45ab533d89161b3c3b096db2de2323c34b9655123a1e6c9fc81c7060e163c25593f51df217e4102933cae532b444c45655984a0d0c34b87612de220fc33889190b2621a4b2a86e122ce1a5c3b096f117be5c9e3b096f1191e12ac9fa9725a5c217e2b2acb4315a2262425593f5038217e410f88d307be0f941fc91f689171b3c3b096db2de22b145b48b3d0dbe1b84b2a834d11aa5c9448c84430f3625a44f2848aae4b1a3c0ad90b116a1595659e8c252e4a595448e572585961b8436f8ac50ec25bc464788f3112621a44b48bdf13ca28441a688d50916435468682051c661df42b28838adb720fcb7796e3083a0d0c15f96da9f3320fc35c89472c5e245439f868f09ea06843138f9927195c563148c190d725c52b91d03716bd5c8605880ab15921334286571f900e595448f571d8b22161c724571b8f5208a46bf904111aa0d942fe486b8b9e21aab8cc82725ad301e2558c069b4718042fc80e91b455c5e15f93e92e0e2942b8ad65905c6187ab89c8f725ae5922b88c75b033a1a3ab87d37f2e1e006aa3dc02328f55c3e43b95dcae1b2e9ca7f8e46ae171ac48c257099c8e2d0ab83c235057a0bd2b82c04f0a1d5c0e7238a08ae03153c17356ff9ada2d6ab7ecd6d16a14d365d38baf269a2dcab7dc54727855bce0d6808094e31aa453851d7aa4e475c00c56ef8a9e4dfc9028786add701f4a7356e982ee1a52b6ed20500355b6e17a93e9043e08d49fa8a20ab4b05dc347413382660fccad28827174a2c743a08bacab4b04cc1f98b1d174a2d7cad28fc5169556961f9880f026658ec077958b2b4a5b6c95c81db08a64dfcb5d55a5826658ec1f9880f01de562cb6d95a525715b6e58e8b5f175a2cd4a798d2eadaf5b8c20e82bf27d2294477f907d2b4a0fd40be914ca94b3edca528a50ab4b115422996bb0a9a21d4ad28820ad4305fca938cbb07ee1c3c1628018ac770fcc46e55f78ede578621c96da9b8f01b460889f51b8d55d643384d50f35371e5ef85bf1b8d481e22a84532d75387e2a796a0946f4acc58549d180a20a3a2e6c37911a904d605680af08f504ce1f9880f026604d458c8ba10b9a20fc077958b13a2247c2148fe125722d1a4e8c83f0d72251cb7089150dfe1bec1fc905f145648145a345cd94b62a7456c84fd11262ebc4e885531082151c2e680ef0afa21ac34b8b970c823b6c993891b123e423451b49d1975e1ee44e88b5a946f20d41858e1e93a30ef481b8b47123e10a4a1883f911f223ec945822f240e1df209ac13307e6203c09a883f01de562c4e88a36a58f511441f8915115e50c49bf8f8d1e525b9494795dd0a9e55d450b4a37923e10a495c95be93a320fc077958b09fa224c3dc89d1258e2c543208a36a977006489b4a37962a2ad453c8a370ec2246c68e891f10d210a4a5d86a70d56387c7f082cb1616020420f9430a58f27443dc92c6a9e3160c3cd52c789fa4b1c8008761123621a4b7894f0a58f1d8464796f120024b1aac5c83f0a8e173435e857ca9e33474647876111262d5c32094bb0d4e1aac70f8a83045a0b7c89e85f71f920dd2a5dc7370e6a4d944bf89f10b7e12b42b08778a6f73f845a152c78ec223cc44995f6a57350c47a994f093a320fc3dc86b9128e1744b7089150dfe1bec4e8885b10ee50ec6d0892127f25abc00d91370852093c8d68a7293a3232440f830f05d60d1209ac13307e6203c27e8893026a295c56a8a99174e27445ca94ff0c823b6c99388fb1236347439a82df10d2158470f49d1962e224c39285d110d62d6454c8ad5077a40dc48d8b4510ce21a444f891f085210ec5ef897f13d22674a1883f911f223ec3588837045640541ba80e703e104d609989d1163e2c3455a8a79146e246c43388692d9204d448f50a793e216fa800d6190c822b424e8c3f3101e04cc85390010f725be43b096f1191e347448f8b61257227445a952b99a3a1ee43b096f109fa180c96350a78f725bb2800c7b90ec25bc4647889320022afcafb50018f72224cb7c87612de2323c68e891f2bee04d699896da82670fcc40786cf2dd204ccb7081351fde3f845a34fef907e5b8c15f841d26fe3ca4a5d83f48d5f10a43579646826b1b3cb7081351fde3f845854fef907e5b8c15f841d27d24dfc79483f502fa44da09ac3b702691abe7a996e285fb07b43278e1d0e7a1574a1241358f725bb43dc96f90ec25bc464786cf2dc213f417e806700d60b2c541822d05b244f414784a50d5e1b7c370864100f225fc2f0896b00a203742fd872b11aa031c09a46af9fc25b8c5a142fd8f721d84b788c8f0d9e5b8441f84fd2dba3f845a195e12dc6216c95d42239ea63092099d6e90d9e0fcc40784fd11261ee43578ad9153a296c58c8baf02662e5cb04950d264e1b7c370864111f620cc41a8fef04460bf41d583c11662) (ReplayFast.packedGroup 6 0xbbca08882310b61684344889107ea0bdc9a283912a8e3ad463b843f1dc647cc5408b4716862cec59184371e124fc4b54cd172da958d62e596deaa2f16f44514f2788523c9aa6ec5f706dd22f645e8756a9b32e5c3278afea8a30d943be53cda44e2e6299ccf81159e5a02970c06d258f27ec35a5165923a2354183820f27993fbe1778f289f272ed45b09667169936a6329861e917b146430f485795e22bccb338b008cd72bcc6b68b0482672dfc9138b8280e30fcc0998ba917621d8442b880716ea2eec038866b117a2e7c6bc889311e61b3c56993f505ba29ac5748b6329ba486481948bda9ba1b3c37c8df31709215e1f9813300e219ac42b959702662d8c1f98bbb0cd6203c59083bd0f722ea45d887610a4623cc5568a6b15d2224ca8b822f2566159425288bd141610a4b6c48bdab164ae242bcb2117522ec45b186fb0dfe523c4a386b90e823f144138b4f10ae2452335c3f302662ea45d8876117762ef4335880716ea22f45cf864b0d5212ac9fa88fb06d61802480c8c922a2208245ec1330cd6201c5ba80710d9e2eec5d886f91f262e12435c827240919ae1f9880f09fa04cc5908bbd00e22ea45d88bbb11261ee45b18abf0cd62e7c367876114d62ba4a6e963d0d52486439a8c1113e616fc2c394f08cd72d8c5de86f9170a2ea43b08bbb0f7253745d4963d16422eec1de8aad14d62ba4a8b8d6d0bee01d22a1c6b90cd5122e8208da912ad01c609983f317522ec43b0890100e2150c5a783f9177658dc1a6905f164250b45a78b630f7236244038b75155a29ac57486452e2a2e7c24586a7117921561ad835912ad150e03889010266511442a841f083a150c6128c3b2df62892038c90102660fcc5d48bbb17621ee44358b9f1fde4594347868d2b2e201c41f873f26fe151c5ba82e3122a12ac03888af0c4e207caec938d28a2586a8b2c13307e62ea45d8876117761a5c61282cb09172e7c3dc8641169e2d8c5568a6b15d258dcacb83fb069a424c7e28d8920ee201c97f8a2f04522dd4970848b1b453fbe48081331fdd21ae4a3886a9fdf20fc8b296ef184a4ce445b490182663fbc48092c6a6731a240bf95db144924065de83f92672536441382f31202568cb6054d98e7e30ec51293072e1d4ce699c8bbc9fdf3fbc963c3f302662ea45de8b63169e35c441a88331ada2ec43b08bbb155a29ac574889f0d5235fc5cf92c716ea1914255971b27e952960058359040e0f741f1842f02d14b1e6b28b630ec22ab453587b90ce2201c5908a8f167253645c290bf0c5e4de463a835b06b214f44ab84a509a612427f7c1331fde459661d873f144a0b1c77f83f503a605dc7aa970e9fdf2d8c34b8d6d177922de15f83f490af1ae4a22890f0b9e03bca48857d0d160fdc18d830f119119ae335885690d71ae448a88b710d633a27ebd2c302ee0c641f8486b8d725c4215bc2b707dd215e435883f010224540d0868e8cd7215c48a841d00f61a3c9c682e50e7e5b849bf881f09ea22c443b86270eb61d54ade81f90cd5369600e923093c33f5c46a48bd869a08a46038da511a9122e2da83e992da5c12099d63b09163fbc0999165107e03bcb1a89e10a8e5b7c88b88bd11620fa4a5249e1907e5114a18937f2d5104ce0998fef091658ec4f09165ae462d2a4f0c9e12dc53fbe245963b02660fcc7f79165267a20fc0779635258e01f403f96df1162539ab1acc250d0a56d28b2d1652dae4e2a8b2c8072dae1ee48b296d70df21bec37f891f2c6a3e5cb72842904ca4eb2b72d71f1dbe2cfcb6dd03716a55b5e48d891f10b610a495c8f532dd5540ea2289149fdf122cb1d813307e63fbcb72933d968a40dc5ac4fefa67a3fbc9c5cb47206e2d6a99ec7b9100e1d84b8a933d22cb306448f891b10d23474b0c87612de2323c8b2903722ae4e2cb958b50a7172da4b2a84ab25c1459660c8b3d1af24fd416e9164a67b1d84b6d5165ac322d0c59d8ad324324e2a245d63b107e1b3c24591652a061ae44a3873f122a0fe45af96d716960d342188e9aa2cb0fcc2458ba5175a58ec367883f0266201c8b2873f0d1e1a342a382e3267a22bcaec970f14a20354313533d8d1e1cfc41f89150342189cb6b938ca2cb1b3c61289e1169645943678c250d722e6c37086df0ec22b84552886917be27845a5880716e212ac5528a630f720d34970c8d525c21df24f0c343107e5bbc20e971689170fccb1d86cf0266201c24589e12a021ae443592c726793e660ad90b093c32e843678f9913c21b3cb72933d968a56fc347815b21622d624f0c6cf2dca2d144f091fdab7e24724f0cc2505962e5437086df15322b5413d8893123221a404989c5066e2d64357c3fb076611d2245c6cf100e1ee44f091fd0f72201c41f89e10d9e122ca8686b9128e5c5448a88d107f23fbc3578e9b168d122e36787612e2a1ee4403933d091559561a68b428917323c3b09655091624743cd93f92e42555c1838b7927ea2adc1189726a67b1b3c3b09715100e1ee434b933d091612acac25715907e201c35c894710d624549bf96db0d1e068404082e5183e22c443b875b039256f28fec6292312548c35c894710d651243aa81fb03f222c42e480812b9a0ae4a0849e18d9e5c5430189e1153a296c5b684ab1f322e5c36f9725119e1d8c2fe85f90e52392426e91fd13bd5c9637086df0956))))) (q (q (q (ReplayFast.packedGroup 6 0x25b46bf805303d204ea01ac7b907e601c4405880d04f658ec06880ef052222f401a810f8a8e043cb6f4035806a254448a83f92812511442e88572da22d0c59f86db195500d63b095872de200d41fc944510ae3d6442e8d0b23e65b4459d8b3f2a3654cc51e95750696459201ac7612de2323c53d8bc12c6213ec3a188572daa217474391f30772246c01a8ff50d1218145a940358b1e2cec59f93e5147a37d465f860901ce0bdc4bf856301c600d23a1ca7b2c622f0448a94311e5256a400d96a72dc6010c3a187450a5d101656e8a5f15422c045cc8b4907721924073834d11aa27841b785df0bc208a4118840512ba28bc4bb86a70c0122f61f98071101603bc70f963b052203443dc852b12a22454a048e3b10ba151cb199445196622f2655caf1087e039cab148bd8d1e147406a8a5c8a5703bc70f96350df2194cb18868f2b3222f2148c0d12c7601c414887610d721af434b8e9b10ae37d47858b5321b22cfa21fc3b915e10cf615f93e8852358ec06883f300e2202c3dc843f1d360a4442e8cab0a56342c1228cb300e258ec74d83f3101603bc70f86bf184a2034812833d2c5532ae0388cab0e161a14b434cab80e20fcc4058cab0a42187a655c3f300e2202c3dc963b1d360a4435c86bd195554d618b821b04f150be7fa8b4a9e172de4a9a85db08523fd495c8b4299573a1c65584c31e16175a2e1c17f013d043e2e1968681a358ec1f98071101603445d68bb316be043c78d8c21220d3c6e42e8f1aa20f03bca2286bd0a8e5becb6f91170a321264528410f80e203445d98bad10ba2d7cb1d810f12a210845fe86bf033e3c6a210c07117662eb442e8b5f2c76245474d8f1a821f01c45d98bad10ba58ec35c810f17fa21342108f1b9b562d2a210c17724ca1bec37f96bb05370b141fa410fac761ae403883f3101603bcb1a8a7b2c5e58c4b5d8f290d122d2a068d63b01a2243c038829b285e03441fc810f07e6202c40680552c7619c45e08e3b1e6e151ca2296d72a8a441cb6c8421034e06840d580131eb63c6c0ec865b0e415b6617782eb0545551642e8055078a32ac771865b16762d0c5918b3f0db64fc214dc0d12c76243c1f9807110161984a1780d107f2043c40680552c761ee433880ef2c6a5114b6b885d2a8a10840fd81ab02b205441e280f31dc62cec14d8b22adaf2b6454e8b5b2c8e2d1c1d9834d06de03a46d596a9adca247aaa2c85d0ec20bac1778c8f23e6342c743824509860a8caa283c51dc62cec59f8b232aea134c21b8c451bb550be068810f2c7601c43dc890f281338ec148908b8a8e51127accb5d2c6a5114b6040d1821e58ec03887b901a2254448a882717fa061c0cf82911eb22d6cb238b4721160ecc1fd92a69eb30fcc038880b09fa203413d87b902031d8442e877b005a50948f988a511465bc46858e8705aa0bec2ae8e330b0612046bf8c11130e27744ab897f1382096426b8101066a0a6e21b8dda85232d74a0483fb1691067e0bb8f5925850346087963b07e601c4405880d0536067c14881fb01a2209ca1796a921172d6cb238b4707660fec1a6836f01b2422c0d856a987e601c44058661101a015442e87b9114616ac655542f83f601ec330805524ca1bec37f942e99571ee43b0885d0a4632aaaa1c157278e3ec4229943081a30a440fd807d0cc201540778a7b2c5e58c4a1780d1078a550c5ad8689168d550e42e944b9dc62cec7978b2281a3055c0ac8fb101d603441619588a85f01f47eb94311f622f64234429197fa03bc53d962f1c76151c0409631067a0bd415782bf05724f94a258958833f0fcc038880d2c76043c14d880b0cc201543dc821f150e0a4414f942f00f607ec120815901b253ac0cf882718b22d6c5a383b327a70fecaa1419f83f605640cf807b103e208c9e985a11122057437c948d211e4f1aa17c21f17fa302471d8bc12822151c42d889101023ca49a282cb046a0e4404e95471d6a02ec63b91f31dc62a045a38b230ec23164a17877d094a3c244ae429b91e61ee43388add15422eac5ae87610766148c14d96a900fa061cb6b88270ef6509411896d9169210c41fd8dab2cae5b9666c83d6adb307ec03d818714be2b74392867102ee49940d886f901b22dfc31784ad25c23722b6bca7b17821a24b188b4927963ca4aa556a996ba2ff471d86890a8e2d2404082bf067a0bd214dc7b9043e2a1c14d8d8918b22d2441393e91812009496197072df60202087d63b07e601c4405880d0f72309435f86b9059610fc08783f9083a0baca0496d907360f1475a8c772dae5aa2b6cc0552db20a8ab70c3b316b55b66a0496d7220e2d6c6d58b46adaf5b5ca04cadd14be2a845d58b5d16921d841d98431069a278446a822921aa5024357410f887e01c4b1d86b9184a213416586bf07e6202c40680550f723a6cb6a96d7067a5c1c17a810f05460e6c1e28eb518ee5aa68f98ee315022d1c5a18b3b16464fe421b8f0927e2095cb54410f80e258ec74d8c25109a03bc53d86b907e6202c40687b9048a011c18b82792b42409408793eb08524fe4a868920867b2134514833d2822208c2d08890adaf216c840885d28222d1c157944b87f60d34a2556d596ba5b063448b489d37309442686bd2b524ae2344c43107f60d3474d443f80e258ec35c8c25109a0b2c35f83f3101a1ee45438291053e) (ReplayFast.packedGroup 6 0x24b4388871313f65a9400e89591c36006c5388a3493f71c4c38886971ee61a141f88c5508b256e44fd490188b23edc04e44a992020b947aa8187006a21cc45a8cf5107e209c3dc8bfb125a1b3c38986fd0952201c51b92d71972560a51bcb45168e1d8451b44a9aa4658646d18a6715522ebc5d38b61169a2dccae78b830ec21deca1283b3069a50b42f285e7045212a46024da3a5ae32ae5f98b3a920300d443982e5116a20fc41386972cca24b43898901100e598c6558cb99da2386a480d66326990606b0d8180917f328438885d28a8701f403f968c85cb368c45f8807006a21cc73689010a865994496892f0e265c3c65c8915103e0b949ec4cb9984a1af41a185d31191150e01a86fd0a85240601a88731cda33d46d188bf100e32e460c8c8f1bfe328436787110e263c6cb8796630d2e24945e080190682232448085d305723c2a65cc03510e639b465c4f1b9be62eba492c54f124939b601a893911b9368e45f8807006a2374615893910e6116422d8e6d2e1e30646d14e6d90e632e637e892c93f7006496c48bf806a21cc45f89fb11ba3094615881f251e5c3c9ec49fb917e203c077803513f624e4ac58c252a0527ee45f803510e639b4b46817719721c4478d80351eb232e4b5287130e223f2443989fb07f2207c162801d226e285c0198e129eb35c3c22d8e5293f700d44a08cb90e221c4cb52892907de0b1400e8e1b13f62562736c03510e655047b98e6d2cca3c6e89a892e9cdb00d47368f0b80fa5a32736c035010205dc65c8929286132e601a9367197244d245fc03510e601ec83e8e6d117e24e4b32892d125e1c4c7858685122a0b9460f4f0baa5e00744ac801927ca50e47e28a16917f00d42108e6d10e641f411f8423117e5994496892f0e2656ec00e8e9b80322f0245fc03508423944736842310e641f411f88bf05723a6c38887131c360074aea4e9b8e7e4d9c5e0926f1ec539b601a8873257537fe5b996bf2df9368e22d8cf5125a599436795b9003251cc5158df3144133d6386892c995723dcac14c8f970659acad54bc194d229dc4fdca711ad922f6088804490af24a4a1e8694884321cc99d43f3869a2d3a0a3c82b1afe00c41b890410eee17f2038ccf51bc500d601a842107e601c45dd963b101620344a88b6317522ec43b08bb7155a2ba43dc96370a46051c4138bfd033e3004a128187169e0fecabc874381c228ba0a3cb9f17522ab45358ae909fa09ec0a38b070c9e33020a3c055176e2ec45cf8ba90ec22ab45358ae90ce219043a1891507f238ec29c8f370a8e51145a79579069a41dc6c480e1285a28bc14882291056368c6bf85ef1aca255c0a38491170a130c32d852e8e872edc5d88aad14d62ba434b8c251d36424c1658b4f20ee36245178291045214ae4158da2884300d41f98ba917621d840388bbb155a2ba4b1d880b0f7210844138bfd030e0a441a8926288432d8cb1b8421160e14ac0738b4f07f655e2210cbb716c62ec4b1b872517522ab45358ae911e61ee4338812708422d3c1a683fb1b1241dca16957901c20a44517882b182201b44cf89fb0d6a56145c29347167236348718605836e07c201ac03507e601c4406880b2c7618145d08ba310ba25445ac8dab168a067c74d891521160faa302c60516b22e845d1885d1b562d140cf852b8d7203bcb1a852b288a1d0c53d8bc109f518165d18ba10d72217402a866116b236ac5a2842110962ff44268c2103f6499436786f90df61bfc9f89543078a2cba210c6b901de58d4a228743286229ec5e096311e5211a49a384fa880b190c1d883bb18b240ec8498a2f01a3234c83a4035806a2eb4038963b080a0342148c761052110165d98b5f1e36067e5fe86bf033d0a4662c8a2f0ef103460688071006a2ecc5d6963b07e6202c4a88b5f0842441c78d410f970204062ed8ff481a300d45d6807117660344b1d8101109a043c5c08bfd030e209c3928b0315c2298c47987b90ce22d7c3b08779095a0ec40738df5276e4b82087c6f92dc63c6c5af4101ac761ae401a8bad00e21d8406883f3101603bcb1a852b1702176c53d8bc12c625aec9a292b9285d00d63dc810101a22bfc0388bab2c7600d40878405172e2ff41dc8bab14b62a7456c80e700620a440cf8b46880b2ff40c38aff14b62a7456c882711e619c439283b901ce19240f488cf11a237fa0f4cc010ef208c40f4413b875210d473641018f720fcc038880d101613f4b1d8035104e09ec5fe8187020204ec038963b01a200d43b087b9021e2ff4202819f9842067a09dc07107e6202cb1d80d1006a209c5fe818709fa1ee4392860510ba323c62c942523e6228c74382310aba04ea302c72511e61ee43388add14be2a845808c59284a08c432481e9895a28bc03692c7212504ee2c1910c821f2134612403581de0344b1d83f300e2202c27e880d04f600d457f83b9027607a45be863d10ae043c5cb8bab14b62a7456c8605168e0d349bc87650521215eb1a8cbf0bb618145a3834d1fea1dd470c4605a88a50c49a2928f178228aa0f4c3f300e2203413d880b09fa58ec068803515fe04ec2958bc12d0e151c0f4429187720d3498091ef1b1e4b8c97f8e1905b6421a0f4cb9716b6254486c8915288a2d1a09dcaff0772296c54e8ad90d2e309435c82cb172e53640738e0f0062180486a9041095a)) (q (ReplayFast.packedGroup 6 0x20043c48e1f1786402413b8b8314ce2aa45728baf169a2e7470d8b1f0366496c2ed83b71d6a2cdc79e824f17ca10f41c281032af109de5e1888b1112216cb118f4d24b609dc93786970d1a1a3c40d817b26dd49be7e38eb52be65c2447d88f723e64ebc16f882f1c8e3c6e6a58a8116162c8c8d7937925d63c6a92dc45f28dd387e70f851d1f62074408d811f008a1a5413b881b0439402639f8e5120113d3600e93669e37496c4bb44a9930200d4445888910b60a7c17287b9102209ec60c84a924de2e0c78d8baf1c362dcc59b8f4d08be51ea937c29f0f0a260401a888911160b9425484f9152e49bc9b353afa1e62d1a254d3af1eee3944346868f03a212a2a3dc0f327d549be4a9966324de24c29d7c0351eee28dc80484f5275e597a804c54f0e7e4024a3d55798ece1da46cd8bd5227e182a78dcb73175e2e0c2668bb5173a16ec3258ae51552299c72b810501fa040c739850d1e36127402786d917c625ac3d0876912ad550e27295ac93030b944c05523abba57c404e5367803600645389702930325cc01a45238a9a0b9a14fc2e5006a245c3dc867110160a7c4c087250a46299c5548ae5175e2e9c3b0892d10b6558c89a8b830bb631d49fc879b1112134c65c8b3704ae31146f2888b1c3606cc5e94523806a0b94405829f2a862224ab193672a46148aa6cc5db1a254d9e4988321296a117ca6c4981853e0b9440580350f7226045da8a6715522b945d78ba7169a2e743b0892d10b6419c9fc879b111232e459b83531e12095cab18b830bb613542698c451bca1b749b38bdeaac722fc4984cb992620c8465c5543853e24b401a536f843a026a722c54d155d260614f82e5101600d4498892d064222fc44489812a4646b24c0d4b508be391245fc321146e147462894071f610a7e14f8baf174e1d8401a936f16c22d3417288bf101a202c3dc8981170644d4b2e85db18ea2ebc3b08b61169a2b945548a670ce2550c42d879b0f3a134c12293e3166e222cab18e1aa7c70d4c9f15563a9525584582554395ca2aa45338725126a10a4a1e8b3706a60ea49ef92ed094a5614a1692e0a87b477422e8e1a93032ebc3dc86532b5a188426180f30f36216c49a8429146e386c22e8b3706a6260214fc2e5053e148e5d58ba116b659d45a3429f806a4dbc45f82e510162034a1e89271116216c39289170ce2550ca91829f14ae2b545d18b4516f62d647ed91c70bb6227c358862f0d2e01b439f8a0529b206cc9f580f31bca0af64d386f2853f222c42d87b90ec24fe4291879b048a130c54b94d907224fac08c829f008a087440d82bd2a825902aa1c7b92a32194c70f851d2b5a536408f84c31a1e550aa91d5232a87295c56a8ba3168a2d646438b2eaa471d84aa1543d806a4dbc45f82e5126a50f4a915545839a075c0ab5523926a548c52b8ad517462d145ac8fdb190e1a5c597873f23ba1174a6c55238ec24efc34b873f2a46536422e9543aa8657ac7ac554396922fd459d5523a77e49be34b926ea9b34f944ac92311ae150f6172880b006a194c51b851d2b5a3ec428c845d287a1a5ca31d3bf1fb550f63478757271a07ec51653bf91ee23ec815882908022d729b7c2e512a54d9e067930f905a1dec16a88a4a4f357aca7f52638d1e074428e4e458032006c9f2923114e23912918c019003649e450b51ad97562e845a39609105239127acd51d22fe2cca619c54718650a5e04d8423046b08d410e82972e0d3a4e34a95db02f629a26ffcd8f230d22fe17280351112153445f8aaf1be715ec34648bf8a9a00d4444881c8a8737d45c142e585ca150c5d68035117e1fe438686fd2a462e043678df316e122fe01a8e5f006a32842a18bb9006a25049318b9a8f9b585c5d6454385ca00d42a188db0f9a1b3c38887130e1a1bf43fc883d261e5b7400e9473246200645158e9314411f361728543006a4dbc3fc87fb0f7221cc41e93bf2dde207c9bf82c7117e2f44ae69473003228ac98689f70072288450689d3099a093c1d585db1cae35d40e287cd0f4623443b4925b1e8a164c7354bd188b6549c04d48bf98823dda2a1c2e50ff200d49b386fd117e24e42a148bf806a4d9c37e82e50ff22f442a1c873107a150c45f963e97a300d49b382e50ff21fec3dc88b5115e24a437e870d17a21c4c38886cf103e2074aee82af2912153c5e080bb00320ae46ff8c8f221a3d64b468f1b030e598c8d68eb52c3e5aaa9b3c0351cbe4d9aa04c1c9033a56f29b3c03526ce00d4a048ca0a87307145e9542f839a1182a0dc40727c9502617287fb006a22d44a088af08524dfc9a2881f055e502465c9582a813598c8bc9648a6771a1c920530fa40a3d540bb8c2288431534963930f17f50b96172803508424cec72f93a11d514cee172803508424cec754934d907e4d1299dce5f00694b66440892ea58f3d549bf4421806a10841728b9b1772498e8e98b5e9a6310046b88d3107b9459622e96baa26b18bc5c1510d95b25c84562510788ae518ca0d50e38036007450b5025a04a2daa845c7a106fa2352812cba11ec737cc5bd4f59968e2cfc59e951b1ae93c2e22e892e9cdb18a45e195ad0e1a3fc43104cb988be386a51bc70d03ae074c254869493f717dc3be44a98a3a40c2172c2e5108600d425489fb0dfa568a4fdc03505ca22d42548f5502ee308c439883f104e) (q (ReplayFast.packedGroup 6 0x2e0c42e9556a75f150c582536f8af62162099c13326cf39cc5d3413382662edc71b8ba8a4df2e146fa8b06a4d759cc5a252638036552a92dc5950ad2175251bca5111da24c44968a371dd60c847bb51f789562dd28b2c85d23f944de9138e9d16e943a62a386b70d19438e55f8b4ea0fb4d142334e73973a2e0c3158b73095639ca804c01921c53d8eb3493be957f59fc5a44133a02604cc5b595011ec504ce48b8133244e2dbca848a7e8fef2afc0c087f7100a301eb3b8b46957f06043fb8d47157e2ea43b08b4f1006301c5f390bf1fe9301e0c087f71a8e2afc5d4880316ea12ac5de8b4f100a2c845cf86a9069a101c6bd8e131d9a2c1c1cf8b8522162ce255fcabf03021fdc5d3876110062d346038be71f8f04045c14c07957e06045a68d47100a3f8255fc1810fee201455f8a5715322b5458b8b592b7e0ebc3b74abf8302200c6038be7100a3f1c51f8abd167e2c2ca8d8a81167a2cec31684ab157e0ebc2fc90ff0d6257da7e3c805080e1e2454fcb11153e2d4a7b6c7611fe93a4e10b8046980f301c7494f4d96a25af46b64e6d9cda2d4a79ecb3f167a39b45a14a5194a21882603c1811a8e201440187b91fc228fc55e8b0b15022d0cb248b3d157e1d84b1e863f180d3a4e0c087f71a8e2014b734e6d8db629fa5f3c65519d6294630f82e304ed22feb2c8f4d04ef1a349fe8694830309dc46d8180846b1aa4acf418184ee0604172803517ce222444596bb117e1cfc347868d02f605c42a38815103629440408239084608d4b384be783022d7c5dc8b4b006a22fc39f8bfb0d1e1a342a38d71104e3db245fc1812d6a2ee2405c73f2bda1a3a13bc18116be09dc01a888b11125aec736880b175a0b945d9880d17022d2c5af83fb069a2e9444588892d7606cc42d876115c2298c3dc88bf0e7e1a3c947817b03a2294410193eb166a551c2158c3124162f543cd48bf97022d2c5af83fb069a2e945708aa50d2e1ae45e188bf166a551c2158c311d2522fe44588892d76117c5f3480b84ee0b944058181169600d445f851d022a517408f8b0317362cd472ac42b21891d0e07487429863040c1c14277830200d4618873f17f61a3c34685471eda060401a8c3117f639b44138b5f16960b949798277166a10ac1a98bad174a202c5708aa50f72551c72a8b8117860fec1a987611e7a53743bc4f3d9b92038479e4f6dabb2548cb5d4e559caa147279ecdc901d20a4278dd13307b53a4e6e4812501d228bc6e94dd5931644ca13bc2771ba930c67368c31006939b60c08ba505ca2ecc5dc8829169635c45af4e1f8d2e23da6ead1651269305670c8af294bb2d0c59d8ebd15e1258e5cc8b5d1d7a2c023c2d37916a514a6051955a85f3117449a427788be24d20c0c27705ca060446d880c85eb25646c493e4830309dc46d827705ca00d4405818112761ae429492f31112222ca04868e830300d40c0888b11120b94405827705ea1a3c39f868d02b6151c40a881b05f23ad43c28963251e08d4483893092c7256453690b0846b05c40bd8081046a026a3c2d3e524c6204217cc2f91b4200647d88a5d0732249c48a42f9a51e07449f542f584ee00d4445888905ca202c3dc8697184a24144868911059639b4ab18931085255dc17a878510b62d1451f8a81168e2d2455e8b431fb24f9459186410366537c12a82570f3643a42d9858f0e6906d623a847705f206d44b142f59262117ca94801912b20bd49f2418184ee00d44968935120a240c8bb868f0e7e2fec947881f0a8e57c4aee818097bb158cb7b4a6d92b210ac9864811968a2d1ca6c8b3e8f0b1e145ac8b5b16a61e263b081008f0b0d346c483fb0d5e087c1ee832523ed0bd6a398d892d12285c4fb803913a629b214fc3fb16b90a5e2d285a10932027a13bc2770e4a0a7c3c282e5006a1ee414b88111d261e0c3c48bdd10b6222c70f82f5176a299c5728b4d163e386c0d98981076e0d341658b61066648fc1fd9075114a11f42b092ff18290d264cf81f085eb222c42d8f3d13020b2c1a48fc908460bd440d94890d1a3db434a86972aee07441cc8eb51e36375279ec01d27ca28ac00c801b28e6506c89b89f7007200944e983b725ae00cc1b79379105e038407496288953432440a86bb09513c6eaf991f311ee20bc47d8fc72dfe101c3178f1a9e3310448104e9391121534606c5232a821a3214bc29f04ee1e1401a87b904f620043c18be517ba216c445829714ce2aa45728baf169a2dcc70d864513023cf416584f917062a5c2668d331d2647a43d187690ece206c12295f9013602ec4ab8955181a35fa14bc03517ba222c14f878317ca200417282770f0a3c644c08f3d09f22a5c7b6881b20121a3c0bd8296a0131a5cb314f6d8d2a576caf64f3d946e339479e82e30d2a1a340e88f4d8e9633aa79ec6272d6649aa78cc01d1b423ec49f28a2b28363ddc00c801b29da0d341b7947313ee00e401289d326f2038407492d70ed21d9c418882f18092f7601a829f0f062f9413b8935103a207c9a285470a9e0abc79e8b4d1c3650f41a695d91302075c78c954720fa0dbc5ee809a9e7b00d449a84291e7a28dcaec898103ae1a3c83e86970136391c06b8b3f01b24bda79ed17927c92f964448f6c930355040ae868c895305c4348443d8b4a501a13bc98110b60a7c3c282e5006a1ee4444888b0952) (ReplayFast.packedGroup 6 0x53747a78429287943a654f91ad16fe59d45a94a9fa1d21e244a48133153e19543108be70ba235ae839875d0eaa06a40e581fc953f1e248748133153e0f1c1e48d6b168a2c2c5788015270535ae8748a9f06ee35ac52b8a9915aa2d645538d47175256fc7cd4d6ba1d22a7c1e48789073604cc9e68d470cce35aa9e6d0e9153e1e2432f83c90736351c6b54a9f8f1243a41cd8a9f168a546c59d8b23279a0f2c75a95ff16154f3659f8b4702662bc476a9383967a197c3334a9fa1d20e6c54f8b5b16622df42158353186e2bfc1e58c06953f43a454f8b59165e10ac1a9938307962a3c58b53838736485c5bd53678cc6485e61b8afc953f43a48d68b530802485c1e58a9ea42f2ca45a9842b151a2b245258af71a8e3e6c5c250739292174463e8755029a41ca333c9490ba21d743aa81a92a8207f40518667108623328d6ceb529b143a63c4813321d22d144a488f10cbe2cf42558655167e198c5788629197d00561da8014a1d31e24099894911e2198c32a865f0c52351c87491ad14b62a7456c8b5b15fe2ec4b238f9aa1d3295c54c8ad516b22bf48748ba8a35b35ac8d683b116a628dc5a851ad95ea28dc57b4d6b869a101c63b8d6b23532d4c579931316a135ae1a68d6b160e29d45589216a1d30ec490b47f7873a0e8457947898fee36dc3c44fc7968e2d6c9b38afe8fef1fdc6f48b9517322fd45ab4dd786a62c948a78aee9b9b19647bb81d303ae40c434a47f79a8e1e263c48fc71ec646c46e68b4d177a2d8482787f729b93736a6e83c707963ad46eb8dcd244e3cf27e3d1ad02661e248d8894f11e243a45a68ba7177a2d848278761218a3f1c32e8b04a1d304cc3c491b1129e23c48d486590cba373489b966921d146a63c491a923632e745ca8b97279a2e7a8d6c789235a2eba8d4d1a9176e4aa45d451a98d5246a491395f2a35351ec6e08b7a8fef43141e58b048f131fdc5ce8a53152a2b445a18b9f16ae10c43c48f9b15f6442c59690d9873a1dba7cdc3b10edd1e263c487f78fee37a45a68bbd16c2413c7cc868e9ec758247b14de98d52598a3c4cb9516862e5c3c48b78946f1d8425587bf2aae46a43bc885b23611fde34b8a370fee4f9a51bc6971ec51fde51b86970fee238c4728a510c3e188472c84e104ee15b436681ad03524a0c7f0834d1eb637a45de8f3da1b22d8a6f4cf9b0c42047408f95cb085237a23fbca371ca21a5c09988e311ca3a249418f3d1fc24e0c80987f6a707015492c85330b8e230427d82ad004609029b3c34d15b5436656d8b06946f28dc09988f10d2e43649418fe107960f1c7cd8bbd1ada2d8a51bc6971ec61a5c51b865d21b243a68749283acc62d32874d663280e2ef280dcb5125fa2bca51bc6290d2e28dc80d90d9ae122e7280dc7f71e3e3cf6b318e6d97064a0c58247f78fee39b45c1950f14fe2dca51bc6290d2e3cf432c865d146d3cf634b8fe1167e2d3c79e86651bea2bc27cdcf9b1bd3598c6f44f4da18a2d823fbc7f7175139b67a691d31cd93d8eb7f8bae946f3f8451b8b449eb3431457e4181823a4b9a099c18111ae04ca6ebd6992a3d35ee5908d7b160d37365ac8b4517522e5486c8afc946f3f845858b3d15e212ac6bd88d30bf11fde5ba90bf1bad04ce0c088d902663d640c087f7174237347a7893f125a3d8c4048b6d146e12ac5be8889127e24b41908a2b039a15cc331924d15fd3d8e7ac81811b9a24fc496885b02662ebc3fb8bab174220a43dc8b191bb22d6a7acc7f702662ec45a381811eb22e843ff80089eb304cc5d78b470fee39ceaf58baa9b9b04cc65ccb47175e582472348ef997224b228ecfb100320692099c18111b21fdc0c081330a3a23bc51b88092afa49ac7f495eb26cd28de51b818091df147475a87f7030223bc4048dcd163e2cdc1cf824f255937360c0880924d6060475a8dcd10521d8440493790e822c426e6c7611eb22d22477c13303021fdc3dc88ef174e2dcc5c18dcd1ce523be3fb851d1d6a04cc0c088ef168a2cbc2038b59073a43a47a7893f0a5224b44458461039a15cc3318d6b15f923be09981810fee1ee447795eb167e2cf425593831b9b3734aab48ef91de3d8c6e6c85b1b99147609981810fee1ee428e901b1e9e24fc214892d211e2024a7f8cb9911232e2a7fd43d17462d1458b915f16b150f6a1e95eb1616553459d543d96922c6c7e28b5ca11f216ca1e845f08ba423c44494b52a52485600c8a16a11f216c47795eb167e41ac59e48ef96fe555c5b7451d8302485428e8659023a047c30f84e509c23fc47d88f9111de117484752158302294447689311da23bac22f8f76a0374854404901b277f59b45a6501ba1ee20249b388292bd6592480d536796922c6c5018b5ca42b1ee49b390e9a1d243dea7f8fdaa1d33d8c41495eb1d8e2cf2099c1812a4620243fb87b902662f9c87490f7277e485487150f7a1ee58bc2ea4d699ad21e245bf41338302548c40487f70f7204cc4738a50aa471fdca6e4d698ec2489c4148d6916e94596347868d05c655ca74ece9d226e3db68b28ba89d3b438ca8e8f6d174504ce09993672d7e59a474e94fea9bb5374ab690e3001259ec5d454ddac9a2edaa44cbb510ba2ef2a3dcba310ba2ea2a37c0a32be950f65d38b732aae2e0aa04cb4d177a2e74a03cb0516c24ff682790c4a77f2ed45d38b73177a)))) (q (q (ReplayFast.packedGroup 6 0x24f4b328d470d9e1c4c00c8a2b003a006ca398043006657d47cf8a7f1442200c3328deea7170414b054fc1abca2d6213cc2ad05520c4413c46858d0a30944848fc0a67b2bf46f08b2e8d13117496c42359ae253d2087ccb90d12043c37e8b4b0d9e5c8c5dd410f99722eb40878761174a2e6c46d82351771043e65c810e9c0f0f14a594cb98d1232e470386fd0d9e4cf49c58bb0a67b1b3c37e8761222a236499e4e079c0e57cab0fc80517cd381e3448cb90dfa1bec37f86cf2c3e2cfc9f28b4f11ae381c53f8b3c9c0f2d3470388d9157d381e59d8b4d1c0e356a923c65f248d587e3448cb90dfa1b3c08096db170957265b19209160d356e4a488030ba2356aa6ccb5924122bf265cd4d911ae32e43b088d72b921d8446c970cac3723645bd561791963b2676488c4abff006400e801b11b2285aafac959143e2b6c70d55f396fa04045a352d9927a4b62af8c5ef06dd288600c801d00362882aedced1143d5366a6c95db11ae2d32aefc83d2689576e34494d90d9e576c46b8b61206e2ef2aedd4d91b6d4d369a693a0abaf0bac46455d5a1260a42a6cc8f329b246b2ae4c8d9168953664798ff50bb659acb3153839b3e1e5c30846898a362eb434488f329b25722733c66103f21d62344c51b2b922ee45af851b175a1d845a58aa515c2298c3448bb3113e1da43b38761238e399a454c5930b0a22a2733c3fb069a35b435895cc8d13146c5d28b4b270620f4733868917753d7e33085d11ebd57366bf897712ae26a4070836f06e60ebc11955cb885e42c29c1c51b16962eb4ae48761174a236c9c155c98a36043e0878b4aab7b03a435585faab773f7cad68c1120aa56e607485faab5b20b41188c58a06b1f0481a440ba38e102a73ac7c91ce953b67d894ec9437193450d4181803e0602aaac70f2aa9527e22e949e826f194409b4e7b8fc239eaad5c725000951862ee9460ab3f220c67a8deb1a0624b438b959eab4b220c49f892d0dfa1c1c49781db2b3f0a0c3db884f063220949a2856f27a953a61c18105020653a291ed2a1247901e63e08078828f20b40a34cc18762330203accc900e90f5e2c983d680e318ac0384dc79d76371a067d0d5019d48ee058923aab3310dc86c51d782fe475a957c0af255d360e0208d82a3d318b48f454ed825e53b264bc917192d50f6315943c867302bc19c452589de1492ac5c1d32bad4cd600e9334a93f223ca4f50bd903242f26dfcddd1b7d01be163806e8cdb1ef4336522f8c5648ba129c76904a548c600e923089531bfc25444218e221082abec7c12df155e635f95a4a4931f449244ebd8c863af29ffc70d27fd24064458900aaef0d34aef53b5aaee1cfa319c633276941a62e89068a2db0edc8b650b784e242daab1c3d52d6d35a637c8d68aa7b1bf4979518991be4622a6bc5a32a79298638194d6892b1254530538185e64e02aadcc111afe2f7c1298956aaaf35fc84389570dba5722aa6c2d505ba365c39888aca0f310bc83c552d9b120ecc83d834d0f860fec1b780e901c22a345648a4b280e300ca91c8db16f5300e3e1942d052208a441590871afe217c6018956aa3f03a435592f6a9ff02b4057847ca9b31d84a1b543d81d21aac6e4542f8dba505e0f2873684a72184129879ca80f218494e879ca7cf217c5ef53cd8922182c36c853ca70744945cd5367887221a4490526b9a262d6290bca85282e2d4a8d6d6d31699465e41e937ea32b1ef47ef942d20660a42892d0f3177143a68798b60a1c70d3456d83fb25fe2ee228dc8d70a3541ce8398b48a1c3188487086269483130c520508f8cb21884892861ea0e72d74218951e9fd32c1c8628b629af735ec5d44f69919a3da42e9451b91b2146a7b6c92d126259944408dcc9b63179c6d84e9d8cca4652739c66317cd35ae2de88aa97cf0f2c4784aa787f60d349044a9f8a5224d23c4c1a903b9199e579842b15dd146e3c4851b0cce35a47bd84c30caa18845d38baf02662a7c51b8be6953f2ef47438bb4946f25242e88d6b11e1199e28d8baf0f1204cc54f8bbd1f262e0c5d38baf1292199c5b9862d146d199e4a4865f11e241cc3334a9f9b6e146e3c48aa71ad22a7c7bd86550c4239cc28d8ba116b22ea4a3d8daa9ad319543108d691ef539ce5a390e31ad324fc7f8451b954e1e245f38a9f1ce62a9c3c48f7b09c2139432a8621153e04cc6b4893f1d3a442c9e6811d023e3e4499a95cb04d60c4c18c94dd055657e428d95410eae56643474e9d9d3a489c414952c9d3b2edc52f8aa115ba2d74599961321b135a655387890caa188454f813311e237749e694dd1e3e5b3a65fcaff2d2a2db42558cbe954f2a7c3c48d6917422e8c5bd8aa70cbe2dac3e28fe9165e3a7449f8f6c9fd3198c57e8b59168a0d4cabf83a726cd2a9e5d08a9f0f122a9c49f8ba928f647f2553cb4516b210045d0813311e23fa41bb83c7154e465c58b4fe987362d14597926b06a655fc1e592169ad32a7c3c481331ad22d1c8718b3f1e9e24fc496885b064241ac59e865f235a50bc5a390e3127e23c43ac86971fd237d41e58af09ad32a7c7399383153e1e248748fb51d3a24fc6b44e9d953e3a743c48f4f211e24b29c1ca9f270639ca6d7c353074e36ba9c1c7890cbe2a7c87491ad127e4e0a9e6c3c729b94e0e96b882710525b545db51ad953e1e2409988f1078e) (ReplayFast.packedGroup 6 0xe0c80596449f8f2d3c85d8fe9173d3cf65a18b5715f631361fd920894373c7c46b894e8547235c46c82a30a43069c28d86cf03025b0a151cbb1176e2ef489b8ba88303069c69588d7129e0a8c50d952503023f1c46c94dc8303196408b83c90302188c29088f0943734ac626865d0546069c28d86cf14353136151805b034e146c3678d2b0302286e46c8a1a8547235c4a78d2b034e146c387870b078e2364660933504ca0e5408b805907220c641898321268a209415182f10d1631320c0c117079206040d24edd825e51b26bdcfe11675286e50d8b4f069a35ea50dd0731fc22d0c59d8b3d14362bc2749c34b1e7933061e38f048c331c2c3878619025e327a63cca5b153a2b645cb8b5b15fe29ee3218cc092871c2c387801b2aa922462298edc847708ec3c64729964a2cb475e8aee880b187c3108497145a1a5212fc45308aa4cd20d3c1a711b2101447991b11a561ca432c8e9304be5a0444890671d26188472c8fef022a3ec44a1960b0d1a42f43474943a7963ca41778242912334ac32c8c792c1657443108e590d1a1a3c08f90bd1f611ca60d388d9080a23cc8d88d2b128629ec394968111d62244833c70b0e1e006c8dd9338912334ac83393cb1122090c7289164a0cf582c347868d02fa153485e8f7691230b1c88793c3103e0e442a6832111211ca669588d9080a250c53d81a711e65a840bf8cbb11d613d4973950b0e521b3cb6147299a5605fc65d91650c4e532c394494391b2101447991b11a56097c4a19066aba31c2c387969328470bc4121429d8c3e0b8c346425f91b2101453d8d2a834f1014479894f11b234ac0d386591e3e3c141e38a7b1d263e841638fef0e161c3c00d825f2bf2087499c88590aea15e414e5339a68a57427f7c6211cb257cc0904e93ad4205fc65d8e930e1e3fbc00c4e9382fe32ec3108c3b2be61ca67b9960b1e523ec20d3c40511b223cc8d88d2b034e016453d94230e5223ac47391bb058e007c9e593c3103e3a4c2a688911f3b0c541554729803e34ac394960b26724594385870f09ea3e7299cc2c7078e4ce41308a1d2bf21c2c9325423ad02419cb50817f197623ac47392e704f22a1ca1193e8a5cf04742298455025e0e5253dc8f30a9e29ecb05873f0d265ac40bb82c5104a0c841f7910b85e6109a833d6812d4205fc65d84f50c3e188c3878fb11fdf0b149a293e90c370bcc62641a7880a23cc46c91b11a5619741e581a70c36250e8dd8729858e4f0c40f854d05c6224419095d10c3d069e2a78a7b2c161cfc34991112d62034c0d381530c3a2a5c2bc84c08c375994b40440591b234ac20288d723622e9c5b08baf14ce2ef45728aa9176a250c58f87bb29121d04413861b160a190c3948b7318f334ac53d8c79058e4f2c9e1881f048615347f7889098f31964b40908f2aaa114cb50461ba216045c1e4901f0e162874973440591b234ac46f8c7911ae46c44a78ba716c22ebc5338bbd15ca2aa45da8b050f7652241d8864303da1ca45b98f05078e419cb61861b0dc21b7c21b963d17be10147ba93ef2c8159ce48594450a8e445ab36c283072959ae0228047072931e61e588d7129e2e9c5b08baf14ce2ef45728aa9176a3c143dd948916e646c431f87298b7631e4415882d0e515996088817f0c4632ec27a55a1a912246a9b7c17f08d20064b5383f127024dfa5e8c901003654dc5e8494392862ef271dcc330101313642c936f189929ee2a78e3b14f6581cad08e8885031f141404eab825e3ec4755930cacbf3aec39a858727834f04436565d881a461a42bc857104959062078c10ac7f0ccc590563d88660cac23d563b8b7645844554c6b89a631aa147c96b1afe0144115828eac6b10cc5ea563382ee0fda832c45b126134ae46c8d2a9aef20bc832472991560cac39486e10dbe2f7c6bb91608e531ca439d563183ca1cea394c92108e222aa202c7bb11461ca42024dc783da432c6e3562b869610dc1ce94e89a57235c695562986562292611c45b17a12406480817f18452f460be8e5317a1485622c953708b6007490a4bd181421c4c3c38bd0ac47116422d89588f0f153c3c3490191160b14480854f1049403e3888a310a9a22245fc86951ca24dbc1f688209a5734ac46f900f17062e745d78b6114ce2aa45728db7286e52245da8bbd2a1e49d48d9c62b0bb61eec30584d5245e4d9c51e897f236635fa87bc4112681403e87b8d2b201e474c5fa8b98ac1739449b7550788b2222c72154f59eae49046dd80d69bef0e4c6fb8398a58f247c48d842910b63eda736c74306d934ae46b8c8f11ae53d469585990b46167c46f810f258e4dfc0bb88270d261a5ca7b8b9d175e50dc7368ec716e61994401852d09363b32a7acd2b11be043c937c54d2dd24b1a695d4f511ae237c0878d2b0e423d5c0ea81d903b63dcc1fb92410d26109c0d580d72bc934ae46b94f511be043caf9926f2a0e3f5c0978fb11b4a51cc6958398aa0f57cc7eb948ea4df237c08788d72be649bca838fd7a40a210c7aa92651ee63f5aa83c9591b4a51cc6a2930ca4df235ca7a88df021e2ec45c28b9f291e541c5d48bbd0d52372493780d92bea069c74e8b7510d721ac76341a783fe069c7eb55f597522ec4590886b0e8157ce050817d0d1e1a542b68f730d9a0fd40d691d72bcb153c163809aa9eb235c46f810f097a)) (q (ReplayFast.packedGroup 6 0x470497e412391b2235c0c08dc7024600747d8812f09f612fc64f839520d20f24870406f83020a5c0374687878e224214bc8d90dfe235c37d9335052e0b1434392cb26724534489468787de0fdc0bb86870d16442c88b406f91b2235c0c0806f09ee1d3c67a93390642244e42c82f385e62abc85e829a8e9f13dca8a952702ee50c47b6910b0a4e4f2cb4044f780fe1adc93244c180aa097e1e581a480df060446b88d909ee01bc12f962f0d2e550471c95a880df060446b812300de2364a8a817701a613043a7962f0a9a1adcaa09431221656d23a7d335058a390c1f78da125cd13de0c088d7024601bc32f88d909ee097c2e2962f0a9a1a5c35b9541155e56a462888271d0a202429a8055275d13de46b8181024601bc46c951501a613047428827221e0e646df83908983197c40483c72a9e23c41c9962f0e9e3a74489406f91ae23640c0806f0d9e1bec37f8f77266a5b0c14bc4531c860b146d08d1907320e441e48f8a80df060446b88d914ee01bc27b84f91d8e1cfa037d34f00de4b2c67a933909820b1442c82f105e62a5ca9c93e9144901bea939165052e01bc77f8fb71d8e3684961534fa69e4b2c67a933909820b1442c82f105e62a5c9f49602a69f549c8b2829700de0b1c7db95411d8e3684afc4a778302235c46c812300de1aecaa082bf1d8e097c53b95272216149c7b695889d8f550415f86bb0d6e3b1c2a68a772216208a983d4d51eaa20827f7d14d1fde11a2150c8031e3e0a847e0887711954b2e35b85472d2245349658468a22f445c492968a99eb11a437f817d260e33d44c05339a68a56a423495410dfe499297ecb8516721414583501b977a406c59b4e85975e3a145d3501b96c210dc80d41238dfe048a973d527014a3db404e92c3858246ee54996330a4d459637f8a1a86470abc1914e1396c62ea459c8b2108220e741a58e12a26f1b3c37d86ff28e6288453f8a2aa1c3287ca5d9009002a2882839c34505c20bac1f75067a9764024a568a2a84830bc4120501bab5e2e0a7f7c31311953f5e41e92049f832564a39948f261a11cc50f4f91857e43244114f7797622e1485f95651aea2dd264fc3c7193e0a0c1c94f758bb62ca2763c4291c8a216c48e8ec694ef550419e8eff052d025e1a5809680df30ec346962f24ca0a5c00d806f1e520bbc9e54a2594d229cc4e9803914ee27dcacc8a249edb153c39f9541270256d214bd6810a9e1cfc35b84c1155e2a5c14b84f89d8f2ec45c28b7520d62ea26e6cfc116b536fe1e489129a574d9423b4cf5ab520afc9c083f494371e1c0be95271ca6026a3c3c0a101461e1a091c17d014211546fb83f72482549c08995412bca048a0c0cd2b03021c3428d88d714363b1c49e8f6d2b6624c250dc70d11ae36fc7ba88e319ea24c422c845718a2286c6e64f758146308a763c0a32be5286e2d08a1a9b4f08bc4f04d7b81ce0dca5e0c31f1049250e52b8a9915aa304a435c049008a189a1d0c3a11c3110165d7960911ed060669584050a361b3c46b886b0e1e06044a194f72cc6209c34b96492e1e2494ab1917917820abca1d881e92873e5c5de486b91ae101443595251af6474c9bd45d7822e0f242eb486b91ae34ac202851b0e1e1c2c1e3894304ca0e444a1886b28123f1c9a2494388ce5942475c34104ca0aaa435c1170baf59b480f4405830234ac20288d711b2250c2eb870b0e1e3a4c36788eb1d8e15c43548d6d10d64b1c53b45d791ae34ac2eb86591b4e06024a1c8d70302175c69586591b8e250c6d34ec7975e2d8458f8db5166d23ae2a796b110ee4d3a435cccf2d41175e20281811a56235c46c88eb0bae1b3c385870f10d63a4eafa948e90d714842b8886b1ec523ae0c088d71a56175c385870f1b8e250cb58801b003223acb354dc788a63e3a30cc8cd11860c541a2457196ae34ec5964521974e2dcc2559510880b101469581810c32235c13085711d262ef2202cd2b0302186432c84fd11ae09842b885211b4e1c2c387840523a63fbc4ac4405960a2d8459b8405086e0b1cb878f751eaa0fe49614da79fae396431095f31f6115c646b8659079601542b88fd71cb257cc28e457180aa1c2c387851d1f1e0d041418da684c319641e3857104c2224472c8643823e3ec2202c893175e299c5828b61166e2aa432184371eea0fe4206840f080a1b3c9b3892110ce371a202c621080a3e4408d96a126de0c649f446198302235c30c88d917522ec45ba8ec7104e34ac2eb920526fe1c3ca474e939d262ce250dd5730d29186630c88d90302201446b8d2b11be175c385870f1ec63ddc1e5852110d6286a7bbcf7710d636947f7d2051f8f209ca7b486b8d5235b45a88b5910d625627bbd43716e6386c3b087bf09563e3c1a08283054a087c3be45d79fae175a50dc89314ce2c145d38b61166e2dcc5728a1b0ec210dc3df84ab0d4e1aac7ba840d20661de256dd01b16b10a8e59782a315f9286e5828ba725fa2dca30cc1811a560f1c44888d70ae2175a130c571078e327c31390e10726098434a8455050605fcaa84571878e22442b889428baf49bcaf98f768b7f27d42df4571878e224430c453380da276c257452194a62a545688b57173a2cb457d84371f350a8e1a58ada834f14d429985710bad06061518181034e1484b3c42a38302069c28d86cf0546286cb028fc69fd3) (q (ReplayFast.packedGroup 6 0x27c2938ea71d1138e603780ef1c2605fcace4e1388b24e526e3cdc7003634bc0374dc781de01bc5f48d6919ea4e5400e4d69911a13b43d64d5981de3466ad2806e8f4f356400d468b9a5e006a111d23111ed03be111806f01de1fac30d87a71ab21a2c00d4cb99b7e32e23d3c06f044603bc3f5861b11ae21c469284f729ce05dc3d386ff1ad1307e5b08437166d30365948f750c151e9e67a8c1f284d186e2d185a70f5903be46b80ee85df2dfca8e860a81df01bc11182ef01de236430d868b82fa076c729461b8c36006a077c06f05de088c60687b90fe61f94345861b1b8e05f468c809b0a9e4444b05881d01de1e9c54b4dc7803200746e3468b80de30343f287f30f720bbc1118e130c3701dc44382c5104a1a2c30d829a9c271bfcb5780191b8f25644278e1b2976009442d92311bb1303660682ef044601bc6e38721057633d4b5094a29b8f3034037822302fa35a60ed8d1917d2153c8888f7307e134660ec81db29e9303603782ef04461bfc15d8cf5181a307e44382c5104a34642a78048981b1bfcb57801917d1146e18a83110f5d12ee18b831b0f5d0bbe46b806f1a5e01bc11185a30b4e1c643d6859f0df6029405188e71ec22abcb0585792d4e149c25d422380de088c28d82ee944b2e8c5808b1b002a2dba28dc54d110a3032177c22300de0bbc43895a309ef0afc421881e85df088c03784f705de1fc446b851b2b4623844738573039a006cb4e82f100ed146e50d851a85df13dc163822311ae01bcad1807b144a10a467a817d07ea0fe460f82ef10b608741318e12944b286c51282f12d3913de0378d690fe21f943f987b90446235c27b95a30baa371c71c8c3b067a00649c080769c7338e442d88871c36256400e94bb246237640124e399e3a153c5574dc7ab4601ec46b80a10f0e459404d91d7039a03c447086630eb935a611188d700de13dcad1807b1b8e02843c391650136475c0eb80f11ad219746754dc799ea549c5128be91092153c00e8887155d35a6037822311ae13dcad1807b1ad20afc050878722ca026c8eb842903ae073419e80f107f2307c42d8dc70f6613cc7898e13923a2edc5b1900d1641371e122891d16c6494459c4d699ad233d4512910b286135a622a9164879b01f47b8422384460f3446b806f0fd621c41638d2f0f5e207c131883d1ad136fe5ce862b17051d3e5ab92511659088e1e6822311ae01bc3f5926f0e9d34be2a6888518a90f361e688d700de23647b0854d2c161a321e6c06f1a5e1f943f983cd11ae35a603795f300365a74a1180769a5f088c46b806f2be633d21e6cd2f00de1fc43f288d7044635a40be817f07da0f3439f960b181135a603787f10fca235c11186950d1e15b42a7960b0d9a4d140d691d701360f3643583cc9a5f235c111874f80de33d40be874e99eb0aec1418c510f5d1d3e037868f0d2a3dcc2b6854f0d9a2fa4343c1ad0536475a111c22311ae549c03787eb0d0e21ec3d684ed0e9d32e6a87860b17051a1e03787eb0d0e21c4179468791ae01bc3f5868697d3011c02487b28d0f549c51288711eaa3c740bb8c9c8a4f13b45f4422380de236434385270446582c7b0806f0d0e088c46c85272c16549c50d8077146f007400d886a844701bc34382230a4f30ec346868f0a4e13c465c85a12ae63714435452791ae1a3c0bb817d0d1a30ec39f854710d650c4293969c8d0f1a1c46c806f146e3d84111960a946f1a1c51b806e997302940518e9f0d19327e1a58b2e94ef2dd45908b07002a2ea251bcc3b110a1cfc3a7cfb7013d1a1e46c806f11ae1d3c3f886872c1628923a7c8d711b21d3c343c8d70d0d2896a938a1b00ee00744c0c01b009213023a7d60b2a4e23640378a1b00ee00741e64687aa4e23640378a1b0e7e0f343f884c10092146e7db888700351306a4c960c879b13ccb0688870036369470d900925520092179c7af04da086caf4942685cf2dec5d4950123010aee3d98da10f590a86442892a84c316842ce87ac82471ebc2d287b280df01bc0c086fd0a363d3c49f892d1ad20a8432f888908b611647d880190246130413042a180de23640c086fd127e24b442d851b1e9e35a4444845b08b228848048a2b20d651ca130c45b08b210a475594730a0a287a091c45b08b210a4b118eab145634bca5d406f8302237c0378cb90df2146a037c18100de1be432a862111b2048c1308803146d098603781810caa1be40918e590c420a847d8826111b2235c15d914d09ee568c17995a885771be43a742a182fa075ca8a426191ae423c130811f143a5a4c54991bb07dd048e0c0806f0df23dec171869502fa195414e954105761aec3109307030201bc37c8f7b05c61a540be8655053a55040918c5105cd048e46b86f911b21d3a037c18100de252409186fb0dfe1a1c4c0865f1006174447893cf1fde0a841e6814d248e4cecaa049818302048c37f86fb0d9e01bc46c8981226e3a4c6678f8e93031a1c0c081230dfe1bec367806f12263f047c78429123e4bf2343c18102461bec03789490d0e197c40185d111e2517c9e746878302048c0378dc7226d148634382979f62327a091c06f11b2235c0c0926f09ee048cad182bf108656d46049205103e109427d885b20d20a5c48985211c26419c74a8a1a922725244028e72852f49bc7e08a1b130210a415f8843103e) (ReplayFast.packedGroup 6 0x224c17b85bf1ec6545402084d509a633248008c0c8b7f2d0c5408abd168e2d34b24951509aa13349c8942f0e6a25a499d85be85df2f0c17b89531da24594a8a8041191e135426982ef210b2d5c8748b3a85df332480082ef181b4f8c601cb3717e35aac6b642ef99922d0c5a48b4d2c9248649c8942f0e6a4cec8c39527238908969a68685044a236c5e5422592021c34342810f17860bdc3679001181a0ddc22e92a305de2d5c5a98a8514862d6c2ed91811bca13541a684c301e650c4a59950b17e22f7c4998bd51c1e3864112905497e33794079951f2302135453f85db14862a1417b81b701f6432c5798e07161a414c608955712da088484242ef981a1b3c480870d021e400417b82ef00822fc45be8a4b16f2300c5bf4bf18986010422e83772002240417b8cc91bca03cca188bf125e21354a8594b32a460a7c1a6907b25fe24caa59c39b29663f22a91d21906ee0bdc83d8bdf1266389c0f686a720aa45841fe847caa17176c05d912d013a17f424d8a96a5e33794079804106ee0bdc5d596e107f60d34553907b06de2bfc8968e0712662c642d98591247d2fc66f280f300820ddc80082f7172e595426a83b307f63cf41b792ff1c0e44b45f881b712650bbe80082ef23022df45258a8d16f2300e90c83b307f60d346c4907b06de0384a91876118054a8e3868bc30d0a1b3c480810f2002546c5a18a3f15022d2459d8b47167e542c307921909a6236c5a287612b5a3f7c9bc8d7f018e2922606c6cf12021c34087900105ee371c60692a316a6290c5928b5b0bb637941a98103020a4bc45ea52a3981a1b3c38682f71202043c8008dc72546297c5bf8bab1666584c26a84d307520d4ca7452a38d9e1c3417b8901021e40046e392a316fa2de459483a90856337c3cb952ca5470104367870d05ee240408790011b8e332480892a32ab7135426993e31bca3ad45e683fb25fe0dbc83d9329a25a24ca951c6cf2432379466482f716620ea4215835319be040c0828d9d80820fec9a8915f25463674843501180822e5c59684d509a64f8a606c6cf0e1a0bdc480810f2002371c1779181181a2df45258a8d16f22d4c1d4842b06a62a3c66f8383243209541a9842b07520fec092836f20f64d4405e908712aa217c3cd4dc7aa3628fc5a38b3f1646182c3078103020a2f543b4835526f11a163868bc30d0a371c261934d0e1a1b3ca8a4dc791161c4c388870d1a4a3e8c88b46858e1a2f0c367868512a637ac18e931b09865452342cdc70e1a2ecc4808b4b16be2f0c445871120223b4413887b70d0a4ca45d2955b1f8a2c72aadc27111161edc261955b173540463868b810bb624045a586cf2021556e74f82671fca1fd45d295559cde2dc2808cb81166a182c21584c32636579c12290111639371e3868bc311162404367955516ba2d2417784c32636428c122961316660ea46e355558e1a2f0c44589010d9e555422e831d06324c6ca0884c30d7e4604a858c0d16f255945a955558e1a2f0c44589010e2237ac342955516f22d4c59f9565165209c4aad87b6aacb1c3438883a90856337c122931b2ab71ebc99484c316f639bc5b295118fea5442aaac88b0d9e4604261931b062e5546481881ea5272c2c7ae9292a6532114994892509e5553e6f287372a7306dc0948ae2aa4f1aa490c942f12fe104c6bf5515a302323aa88cb8129ea2c42a85cbc32a36182c59f54f587f6417aa6ecb430c562cfa932c5e711a60ea493294e8844f134c08281032ab62f5441682270ef5535682a8c1125de1cd2191c32506454b563fa92d4a96f2dbc6bc8ba2a5874b0c5b687db175552b66e48b78a8bf02840528cf51e213b1e1cc8ec6a59722e4965413982722ac2a1dc055054d50c622e826b0731509e1e2805511d5054e1e78152a84701549e753cb8fae2c6a9e1cba7227a2c7a9bdc0a30a9a379a9b7c3d105494d9e22e94b6a69f2ed42038b48a26f44dc5a3533b8ac6157439a53398fea4c7a99ac80d00ae14c2983cc232d754bf639f868d0d1e151c0b88f552bb105ee0bd8694a5cf1cfc34784f503a23232965c30f103d45965d58b47145645947688b30a5871f0c3e48b6ea4df2e845b58b7b0f9234ca932c43517c548c63de87c916d546ee1a182ad05e2231a8b2ca5b15b22d6c6438baea26f101c5d74f4d973a3d345a651179106445c2a784f326360a0c18b8deb116a207a88bce391f1a0c646f5510f8fb62daa885c7d1174943865da8b1f1bb22d8285ecdaf166d423e4478972a0cf368c7d54fc1a5ae2cea7d5cb4d21622d827cec2671fc93e2e271852c9ef707b457e4a9f911a2a7a7bbc879189d3dc622e944c9edb09a4a364f4f8e221c4c00e4f1d803200740214edd840e02fc0da4ec794da4f926d0cedd1b423e72293c7eb0a4d3a7e443931e9c8b22147224e9d84d20f1c6e78ee89d27098424b82ba9d13153c6f34e39910e20926e3cb4919be2cca179c06f01de0bcc389845b1e21149e43c942685e703bc03785270e1a1c4417987f11d0a371c71c4e858046006c279888f1f5538e6077852700de1c44480801d0d1704bc024931a85e703bc293871100de0bcc3458dc792020062179c01b2a6e223c179468b81de149c388806f120200745f4452781de01bc7098e391b8e1a2c03787e51ab238e403780ef1c26149c739c883109d149e077806f111a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x245c70a889311020be42df8f630dba176c75486a91fb6474c59d903f16491b765728a6715522e745a68ba7166e2d8436c86dd0f7a4f043884ea996862e545968e858ec245fa70ac0bb012a222c4b94e0b99924bac6bf82df05b61dea6e3cb970f862e626dfc61106fa1e8250cc6dd26151ab605d8603012a423c9ca831d01420294a2f86ad222d07a61a98d308177236c04a8a1903d22d743018bc30176176c480810f012a28645e591e303d20bdc44582f916b62cec5ab8b590ec231d45928353158233242ed8bcd2b762f7ca6d936083d3236c05d86031202043c2ed8bc305ee025448b8671179633248f1888b05f236740f48add17562d2459983a906a63b0c45482e50c1507a633882f70c062f0c05d8901021e2f2c04a888b05f223cc0f448a98db210ac9f1800d1151204666485db0c062d1459187611fbe204493f835519ba2f5425293cc9b3b176c8f18cc9172e2b445a18b9520221d843058e5718ea50e20f4ccc9181a07a46ce8dbf015a2ae46c68abc9b7f1b6436e8bcd1d6a176c8f18cc90c0620445ef90771b1256ecaa68b2f210e09547614d9d8bb6478c30196190c16556c6e341e9979a176c8f18cc915a22d0c5ca8b2d20221d8483b842b0f3607a464ac8990d5d30365e68eb50bb62b645cb8b47166210ac761936320ee30c44548d9d0c1528664408c468e2331ac9f1470d9e6e52fa2d6c88b05f10b9626984d524ca311430740bb8c062f0c17b80a1014a025448b878f272a384c4478e8b063a0c642ed8227289e02ec5ac8b5715822a145218b5f16ba1f3c7ef931b098613cc30586dd0db2024c5ef8a1910de517c40f94110fea209c0c38b0d114a0cbc60840bb8c06223c04a9395063a02847098227063224b47458bc305ca1c4405d8b4b17661c3436c86dd05ee2a945708bdf014a180c447831d289e2e9422e8b350852028404e8e8526722c741d28aa514c6176c7ef8c0c81771b6436e80a50c06223c18e944f0bb6117421482f70ce216b405d88a916662c8c53e8a3b15722cbc5ef8fdf179a303697689ba91531b6436e85db075233248f192ed026a25e45ef897f133605a4454835319be0ff46068d7e87fb0ff423a82cd07b5303603586a721be08146c449bb826a458460883fd08e922a65a48b450f9e3f7c6218c112a9a20b43bd45ad814a180c447831d289e176c22e84290f1e0bdc050809d0f6e33d41018e8509861ee427e93391cae00f44dd88a916462ae459785ad17be3f7c9758a7187fa3042454c03d0bb60ea408180fd25da04d40498bdf1cd626cc4b780511152337c12d948b20aa437a454c135168a2c2c7ef948b1821089e01082270f6d1c4630180951786176c9ca831d111e382c3db42e58bb6180c04a939508ba0c6418e8429111e24b47458e1317862e6c5968b4317320d4c1d48383020a4c6c261860b05ca1c3640f868ba822242464a42e5812a384c9ca831d26362b4454a8319111e1e3c17b80a1014a245c67a87b9044e13cc99c8b15103e0ccc41388a91c0a2292113c4971bcd02563888713012a3d3c097801900360124113931b00dd089e3898711012a006c7a780191b4a1c34a3986cf1d521a2c6068e1b14e2089c75590f327c9089e515801b003201244fb89d30072010c6df8227004a0b9431585db14fe17e4510849b205214c2113c62b0bb61f0c71785f9231a4cec6e48de5230237848968737020a13540c88ae3044e094c7f94dbf945618ac00d8019009227dc4e980390bb6010c2fd93911bca29fc8c0912d24321cd4a17849b231a4cec51084d50b5614c43dc82e5004a089c7f984af04a6409a606c0950e221c4c3458a2b1d52006c7a7801913ee274c01c8da50e1a51cc3678c0d06ee3aac9f28959069a18ac93a83b307f641e497f836f1bca460407084d51266041c216898d26a25352606c8f30e221c4c38694730c56006c7a7801913ee274c01c85db0d9e4c3460683a3069656f46f2810311b646548044c0d8e221c4c38694730c56006c7a7801913ee274c01c85db0d9e37948c088db201256f4113471991b64022113c10309aa134c0828be30f8618ac2ed87611fbe089c43093f88d170254388871300363d3c00c868a844b04bc98d40958e1a2404445822500de30346f589370e32025480994dd1b7e1fc425d9719103d1c660378c0d1bd6222c13888e10f5d0256112806f181a37ac49b870d191e4254367870d0e221c4c480888b044a01bc60692d91bd624dc70a809516ae2d74354918f0e3238dc5ac4095812a59a46b6409580de3b6c8e98094a19700f44994095965a025458a4e1596862cfcb24918f16920aec3f88e1516794256112806f181a37ac49b870d0d9e2e0c8c78c0d00de37ac49b8edb1116240438c93be9db71fcc74f4c0d80de222c38987110e1a0c7418c8cf5263620943f890948d0b1aa42ed8edb1b9246046f291e30e6a1cdc2c1953885df176c46a876923024e2c6f242258e1a2f0c48082f70d9e1a14087822505de2d6c5b08b570d522a145a995151db61354aa78dc885df1c341128c8f0d9e1c3417b890117861a1408782250e221c4c17785bf06ee3d8c60695150082130c26a8de501e650c4800845d2a16432c079837705ee52cc871907b1265432ea18845d173a35c4413936726e20e62606cb432c92389c55e8a812a2a13546e48de5285e4ca22dfcc8f210a) (ReplayFast.packedGroup 6 0x350c24846dd9cda17e22dfc54d18a6148c7c68a6f0f5d046604a833d02322224518854d0a4620949ec801f26f513ee0b4820707c5046604a80bb11520462205d1c720fe102a08cc119067a2f0c3388c8f09f63d8c2df8de90db916fe5ce8b61169a2cdc1d485be8dbb43a436e8873173122a608c833d0f0e4ed4a94845f1d35204643090ac8b7f176c6648c031fb63a2450c835308563b0c09a92ed0706095c12a8bdf0206265c2df90d28e232d0c8e98b4c89f7046419e80bb012a3c44441892d08524ed44a984fb0f5e0914334ceb5179a4ab43a783810d5235b459244fb91061fb43f788b509e6207c98d821d843609ca08cc119111202542a691771259046646d8119012a397c5bf80bb043a0bec5be87c328e6117c49a885b16a62de45bd93f9048a0e6407981131d7a2bda10ec8db02322dec04a833d16f22ca472f8b7f043a2df43b08b3f2a5a2d4a10ecb3f06a63c4444193b516a60ea476182450f6e1ebca8884f28233236c08c417b96b636245a34119867a05ec388885b012a02ec17d8e5f17862f2c2ed8dd719920464214908f08be47cc9f28da5145625648048e891fbe0ecc83d951f22c21aba08cc0951cbe02ec0bd82fb17960cf4388813312622a5c40884fb159e04645a288a90a8e206c40a8b591262397c48289070d1e0d341fd8d8903a205c4a6c821f072602041e296708233216c72f8bc320d64fe412281190732026c07981130cd2297413b8f371036109410e852d043e36245a84acf8176449a54bc09501760bec5158931152e2d1c5ad8c07159e2a9c1e28afe952f241440548a98d2a05c4ac58bfd10452046482873e8e23025405d82fb0266397c49a93b5211e54a422f84fb003228ac6f388db1b4a006478e8a170e1a3cb451042fb9e22220c22f884e82f7236c04a8e5f1152220c5e580bb17860cf46eb813310b6245c3388711164a2cb45988b23261a2cbc744906b27f21d84593879b098605ec21682fb0d5d05ee04a8bc30bb620445968b2f1fbe06cc5998ab91992375c5ef8e6b12fe26c4705817b077a2a5a0bdcb0904b24044101817b01352a5e1998ee708fa20b40f58c1090231cfc71e8a968e2333242ed8bf9143220441a9871115822d745ad8b591d123c2463593f904ae31143b08fdf17be4c3c067471199922fe440883530bb628641d4842b026a1c446068f2b0d5d30366068baa9023176c50c8abd168e2cec5a28e8918d64fe44088be306ae4f7a5fccbf9172d22a6454809501760cf42308e3b925a3676482928e9153025449a471187523a24664881119be1c4412b879911524602408c42b08662f7c73589b710212fe65a18b571c2a36741a983a904ae0e021fec3530706040c4b08ee1133605a41fe4a1b97f2286c9834bf99a5e5aec22d8e4f21bd286e444854d17f21a5472881771c7510861bb84571462286c755433d867a02547258889084225ca725ce4b08b60cf405d8da508b6386c8e99622a22f30cc3664e4b867a02543c3c9351c9624c219ec0bb012a1e1c697833d28e6116c88b4d2f911234bc4965117946224d472794728f0f0ddc22b8a311ea64ae47558c250a8e05f4348433d91b6445c444885b012a397c05d885717862f2c19e845b223e28aa19ec0950176215c4988787067a447e6358cc90bb636949868019003a006c8048e89143227dc3b093f924fe2f8a3c3ca2b067b1e1c0be8e5301365b8cb39833ca22f236c04a90df017624d449691171a5e176c05d921524ba4c3288bd0df10ae28ac697c54d17f25b8c48482bf1041215e788888308b624b4427854d1a5e148c42b4ee192ee35fc4ae8ee10206484a887c16907c5442e00c966aa1d3294c5688b9d16862cb46438b569d13135474450e3a3e6332445288a325de458286fc45b126942b612b93f8a11f117ca9494b52a95315e6b78269207e52a462b503f84d23f927edc041007a4c945464f87820e269a770c97f12ae040c4d34e898db246026ebc041007a313e72b8a8c97ff55fc5974bed90b22ecc9e58ba290b33e1c88f8b1c8d5b1a2c5d98ba30faa2dba345c6ad22162dc211acb7109562e92113cbed172902ee04a80bb00de0bcc9ca888f0632313c753892d044e517c9a288250fca23b4b05856f10b21884347807b2719089e04a80a1017601bc44782f3272a0c7411380a528be4a0498d40bb846a2d7c05d851f9736474c5dc40bb846a025405d8b8111163f6c77e42f98c822d0a11ad03f111602ec3458c8f1dfa577c04a89010d16222c17c903f0176323c77e8429125a423c7b181330626028405291ad0a3e08d4413970f2a5e231c744915118fe03cc06a81110d1e516c34b8ee11ada375c1c18b248a3f222c77e892d211e04cc9da8313063a10a417c80a5166e2e9c5b0958306a61d843de83a9070603cc646862109ea147c28b82a717fe519284ac3532051423ea2f88b5268940fe04a888b0d1625ca814c40121591a2e04a8901111624b434580a1014a409e48195dc8d171a2c7445011884a3cdc38692230a591a2e4458935125a0c6434593449d130284744809c9fb724b418c95509e9f2d447378b589d532d0c5a28e6f167938565a18b2d08562d5a356c7cf221d02ee30186ad0176240408740bb812a02ec70a8881107a4d1449a46dd96862cb45ab8353085634c22dfc1bd07f902ee35680951202180c05d8bc305ee)) (q (ReplayFast.packedGroup 6 0x33e392891707fa033c5948b2516462cc453e8a3b15723dd43178401238e102c44f8eb502c327f44c5899511aa1d9c3b48957227606f489081610579033e0da8b5316762b045428a4316b6176c317835311aa471c2058a5d0ece1da44ab81031cae033c4d38388836b06d41a98796836b0ea43cb84010856471c7618dad1cc20f741ef820d018a06d23cbca3f15022af459f8797168d0ff659b8baf170644d45b08ae514ce2aa45a687c30bb610ac1d4835325da4ab41c1825704aa04140818bd523022f4c880818d18d60ff4485c5650ace56120f4c095128224ec42b86fd1e22220c214890b16922ed459981e916b9242e04a89411276215c37e8f110852220c4858bd117f602544a0893b10ae2f4437e8f110852220c6018b3b1f82209c40f82af22f1300e75a8bd1012a1bf47888429110634c404a86fd17a20ea47888429070603cc6758657280a2bc25e8c0950dfa3c44214893b166e2d845a683a906a636b40798ceb0e961a3c0ad8faa921702544a0893b10ae1bf478893b50852220c3928bd112162fee5928b231d6a34c2485c0950e4a24ec4a088570dfa3c4421493b517a2220c5fd8b3b179a2d4c31785db06a6290c5428ac10f0a102c66f890b048a040ca27929b16b12fee1a580950dfa3c44214888317f634c459f4bfb8752025437e8f11276a10a444187250bb618bc4858381186e04141228d3123c604d498d944f2056495c3d784c309e61ee430587f5031a22d45854bd191062cdc5c1913516c22b945548b4d0752176c1a98daf255a36b49768245020a4c6c3d784c309e6182c3fa8b1f116a44042c2923e90af025437e890110ae2f446118e1b003a3ec400c8a2b12b24c344fb89d3007200940248c8d0f2e51ca51bd2ef0b791e5ea098a3687131e5ca6d838897f304644ac4b09812a1bf48144a378f860ea452e8a36959f115c4984a51812a1bf4aa18a50953f063476788a2952f29fc50d959494bb20bc9884a37913e18bc2ed89770276337446884d31b7d286e0e286f292e748ec751496383e211ea485c61122c60e1a484c3fb20ee5732476c0950dfa24d42148b4d207e457c58f48b58666092c8cd847a9153025437e953d064224c2440d58f19c920861a7823306e91c4e5a49613012a1bf45a48b5d212a2cca09dc5db0c5e4de43b387691dc2023c09d433d8bb60e8ca16951f1fbe3a2450c8c1282331c4c75b40bb91023c2a04ac11911b2046404a806f110624b47888f77067a0bcc05d885324ce38ac410868f0c4222a447687ae9043046417980bb012a01bc7888883067a3ddc429926710421fc43d7868f11533944b05968290a70bec2a68f611be63912410c119012a01bc441892d05e63c449da882109e623843d6482185e62a7c037479fa17a2c122dfc49709e50cf608c806f012a388a08cc33d0b7e2d2c5cd9125067a16fc5cd8119012a23cc72f8bb30f3e15349ff84c309ca5554a1b479f8b7e0cf45cd811901760254b5d882105f6236c22f8efd10b6047c64684c3175a397c5d28bcb0ec24e7c122879e90435aec5a58b351042323408a8b031caa2d7a410c8db098620845d68e5f174a2f2c3b08dd12d7638ec77e482191525aea394d47d273d16fe19e80bb012a286a21ec853118d0cf604a833d02321ca421e85bf19762fec9bd8175222d1ca62df833d012a1ca4444919712e5202e3f187ac8e5316fc19e81191112153465d8a31201e31540bb817f07da027c7aa8c088b7f236c2df466796b62db41bf8b188b7f0cf408c8095189222242a68eeb19762fec5188d2f27fe056c48484290986139441082af0b7e202c1a683fb07b50cf6333809501760464291833d18461e1c21493b503ae074c646868f09ea1a5c5fc866b8cd6598c7a646698c92190457d4667812a02ec08c8523067a308c788888305f610a40eb81cd03a625cc87286210d2a1a3c33785470d9a06b4334961d048a4c7219ec8db012a046405d8523067a199c9da88b503ae323427a8bf90986117c72f8bcb0e52216c56747298232025405d85231c76199e46d81191dfa216c04a88b51cbe02ec2918bcb0cce047c64684c3146e13f45fc839307320f4c122827b0f4631e45d04667916a025472f8bcb02323bf44988a9710b602ec19e85230366300ca6593ff194a187c2a78f37084a03cc08a81d1008a18a4337945b0d1e3ad499a8c2512160b2cb838c771e7a258c52e832511562c24567872900820e0c1c282571bfe199a601c8b5012a397c5e581191dfa216c05d833d0a46130c51b8acf17f304549744acf9d6a2b3c79e8b090f361d845ac8bff1eb12c26b379520959f2d146878b46946f22d451b4a97902a45d251bc119012a24c405d8523120a4b9a45ac0950176046429188a99e223674acf480b96ae3d3c5ae45bf9d522d22291c019146d0cf6b71884d057e10749f48c09067a3bfc435433d88b654dc00e886a8233025419e81191736043c441892d101615347b085230b7e20944138bb314de1edc26184e716e222a49938bb8915339bc454480b867a025408c810f1e2210a44418b4b17362f0c05d82fb166a2d7c1a9880b1a622ee2405c2fb1e225aec0e9842911062d2c34a853911522cd41a98b5f1702176caa3943d1862202a454c8f3286d202e1fd836d06de2b845528a631fbe3f1458e86dd046208a43a186971afe202c4ab929b04c6) (ReplayFast.packedGroup 6 0xfc2584cb63167237f45de4a9796922d147438b4694a303f431b938494834a6c518c82b1b09286e26384cb17c126b624084d692172e2434c8b9492133e245c8869917392406817839507261c14380828291df0d2c9d248ed91aa48ac1ba835112ae103c6bf48bfa53620da454c7f31d3922065378bc090af25a44f285db1bc6182c499800d09b11c8627184b30a611c6e38d80950e41214e317885290ab025401a47138f2e1c4c2fd48538bfa1e5e2ee85db16ed1bf636886fc8e273e2434c8b9081b70ee41a880da8dfb18bc76694cf0e6a126c520459b8b36169c3ae45e58182065c60245c3868a0c3c18983ee88a3188408a8522854b083447888d911ae2ea45de82a512922d8c210cbf5176d0a960778b4f11ae44645de420d878e0a941e5820c854b2d8c5c988d726ba2ef213bc8d71779083659c834b16c62c1c0778c4d169d07a651785fc837b096c4d789b31b36024c2f286d9099e182a0dac0951681058634f8df4827706e40db8382823318bc5a940d583ca34b46c940cfa3ee2ea204ac0951a32033c06a816116960254444953d17720a945af40d5819e035404a86fd1cc609dc496893111165aec22d810e81ab033c04a893b01aa1bf408c820d036a043a08cc0cf012a24ec06a8b4b166a0d4c5af842b16122ee206ac0cf12024c1a067c0950dfa035466180d5019e046409d81e88233025437e8ed1023224b4439817a8277025437e8e63037a09dc650813a87fb210c7bf88c482772b745508a5f16ba2dfc5d58b491666584c1a983a9027507a604a86fd01aa07a40678ca1176906f60f480950dfa24042108ca110ad033e06a8671012a1bf473185c303d209dc0de80cf1da22fe213bc0950dfa3394440852303ae074c38941bd83d2170c0de80950dfa398c33880cf1da2046413b8451145506f604a86fd1cc61c9448b867111de2cdc1fe81bd19ca220407992670e2733ac64686950ca60b8a2e1c89303d2025437e89010842215a0f4c0950dfa397c45489310b8605ec4ac80950dfa54f435c88a911061cfc498842903d204cc2e193e50032006c2308f1d00660fec1d992ff2bb60bd48108475043e52ec19283c50559170e04a86b9251d07a60cf940b1229035604a8941127603540b081e916922ed41528b5c8b53209c47c41e981aa15340b080950e2615fc39289170ce207a42e18b5316762b04521862f0f2e2d6c20589fd152e2d442e285a90986395c50d91808f2f5c647b04713812a1bf445f42a5854a35c22e1c0d503d22fcc152c82717c907a604a80a502c2028c51884610a9a24ec4a08b6103d20a94528874b2cb10a960b080951276170c5a6834d0549170e04a893b07130ecc5b042a5812a24ec4a080a502c2028c37e8a3108c22d840f48baf170604cc5a684290f862aa41fd920906da0dbc8af86af26a22c1410f80e1163e0c944aa83c5055a0a9402a82451b722dca0f4c1611112029404a86fd11da214a0b0c54d1112025437e8c552b461a54b8085c281ab025449d89410dfa03540f4820d036a05845bf8b49176a2eac5ae83b3069a100452f8aa115ba23e49bc87610ece1da46b686b106da0b74484417b803a498a0b0c0d5036a025437e85ad127607a4106817b16c22d4c59d8ac1150a290c5ad89590f86477442d840b18d6215404a8a8515821c9448b8671080e1ea40b041b5812a1bf42d6820d036a047c291417b812a1bf406a893b03d219c413b838902f611461a683b31bae100404a86fd0b5a1c9448b86711ada471c44f94ff0d2e1cfc22881b302c2292c205899513160dbc1b680e1294a05a489d4161a38e176c3178d4b02c111468e38dd70032006ca3989d30bb618bc0b0c161081505ee04a86fd0b5a08343928a2b16fa176c1a681b315b2296c20088d51ae2471c52e889f105230444bb899f135205ecb709405041608cc0f8827b2c490e2633880950dfa24ec0f482770b5a08345d78b83226a386c8ee845111a20e22228c09512761f0c5548ae508a210b419586ae8713216c3e18c6b07660af41c44451812a477442d845f0366176c39289170ce231d43ce8bd3048a4eb46f2438990b61f0c5548a6715ca1d843b483fb06da242417dc33105ba229215ed2ef1216228a13bc5ad041a0ddc3928a3f15022af45a68b3f2a362d1c9f2862f0f8609dc0d991dd10b62efc1d992ed057a234452e8c751a6630448b089f31ad50af63e1862f18d62efc976862f27ca06cc55e8a81147e245c52e88d51afe1da44fe8957057a269c3798de2857b02f478b4277957a28fc48b8429126a216c44593e503661f0c5df8a5d113e35fc60889ad13fa27cc228809106562a5c6b5420d9e22117417d41e9812a1bf4480842081ab025449d894110ae07a406a8713176904ee7308d6d22b21ac409d40d5812a250449d88570dfa19c406781b504ee153c1068b37164a2c8c15e8fb1111635b46b88697104e1a3caee80d514e50af604a86fd03a23a84347420d8ce202544a0893b10ae033c0da80f3041a2d8459d8353057a3ec44458efd08522f341c142bd812a1bf40e896cc841b19c404a89411276215c06781b501e60ea45458095128224ec42b8671019e06d45a3834b0752025437e82770a9e03cc1c18385085209141278efd1616222c40d93e502ba046cafc886a837b0ea45458b4c836b025437e8ceb191a194c3a5873f09e9))) (q (q (ReplayFast.packedGroup 6 0x47046ab8da5034a5aec4ac8917034e20fc1d98e6d1fd64e245304d859aae36940d296bb12b2245c00e801b003227dc4e98039075210dc6f08a2b1ca205ec41f834b24a2376c48e885b10ce1e443ca87991cda3fac6c293892666422c2f58ffa9cdb251c35c8035122a23141fc93969ca325646f7c437192537864278959086e47026abc9591aae007400d80191f6204bc69d891f1b93320c5394d59885210dcac64d578d9e1b6c5f4c52328e52986a398a45923e289e3678522941b0f9477282d1056526067a4908d15c61cda0d3c01b003a0064024812f034d130600d801d003201240218fb1025e194c31286cf14c231bc51582971a82009214bc5d1100e14d212fc1a52d76006c00e8019009204bc3dc87c30f6628aa0cfc19f1229069e3f78a26834b097ca47801b0032007426080251f6204bc0d28a73148a3a541cc41a592b22604a39825f291e10dc0d293891fd5069600c801b003a13040d38da5034a097ca478d59001228220d2c297261a069c6d2801b003200740218fb1141a287c1e58663034928361a5825f291e25644c08d1128e5097e0d38da5012a3fac12f86631aae287a12fc01d003600645f48a0d003a006c00c80431f62372412f8a1e9b9302547f58d57930251cc46b81611c352fa64ac801b003200745f48eab14123f14aff4c4b82c6572a5f4c01b0032007426080251ce628ac3e3898128e625640d38da5127e27dc4e9824f17d2040c0829251085210cc497885b0f462f543b48c4a97d339cc515824f12b20e9400d8019003a2604a3980951fd6178c28e89f713a6184430786e70ffb0e141c3835706aa58d20d3cbe9034e088e7398a2a834f355c51087250982006c00e80190092010c11181a717d202547f58d5714421a643328a1f130251cc2f1903a8447355c51087fd0f1e2fa404a8725098236dc00e801b00323df41114be99aae288400d8019003a1304012948f17d228ac42e8dc897d31fc45f44dc9930251cc6e0948e9aaf006c00c801d098200942dd898128e6412c5038095291e1b6cb5149819aae239c6ab86551b4a006c00e8019098200944c0806f1fd61a6446b8e1b1c6e57fa6abc01b2aa513066ab84c1261a51cc00d801d003201240218dc91442397c6d2851d0bb637bc3328a1f1ca2523c04a8de11fd537be00d801d003201240218dc91442200c6f74d579b922884401801b003a006402480431aad394607e8e109bc31b446f04dc98036007400c8dc90fd601bc7f588d9142e4c5c2ee84ab0a3a4b426e4c01b003a006446c8a17095614746e48feb0bba235c9688e1a9b93006c00e8019009234940374d578cb237ba260c01b003a00647368d57078e394450f80e712b20ec40248043098251cc6e4806f1d12397c32c871f0c3d3a26a5d8a210f6a57fa6e4c01b003a0064024812f0fd61eca260c01b003a00647288a1f009237243f584c09b93006c00e801900de3fac6e4869f262d3726073851d1b91397e32f8e5e9cdb25647288a1f0762007400d80190a4e24f48838a0915ce36da728c01d003600641e4966a9aaf007400d910a8a3b18a400d801d0032010c72894730c62287c28e801b0032007402180490c52393c72894730c5636943168a211cbe00943188a1f1aae0e6c1e483cb12b24c34a5d83331cda1ff43f88a17145608bc12782889cdb393c00d801d00323944a398043009218a43168def1441397e401924a9ca30074314801900363e82727c01b003200743148fa12ae25aea725c5d10a5d355e314801b003a006402480430f72355c5158e4f2d761f243e18e4a9c9f393c51086290036007400c804900861ee46f7c8d91bdd393e6ab8a2b0f7e57fa4c0c01d003226026abc019025e006c00e80491aad392e0bd8a210a6a17443208da49c8b1b946a041898e6a1cdcb2f8bdf0b72265c4db81890a7619ea71ec07b057e504271dc849257521ae00e801b0032247c66886cf10d651ca715cd932c7a597423e4c8f991e2e72711c4cd1d0d338e3298ce2988b040c62287a30f4221848304e0b835e1b2a6ffc6a9177937ce60691a1172129c69568b4d06a62cda088d61714e25202022c11502221e9c0224ded97ca146c43e8ec89ba318740ec82ba9b7f19646ddc4e90fe2187c30d82bb03b2188a072c0e50bf536e668a90e5022a520a6d6c8d307720dba091cd6f09de09a43f48123207e4eec5f484652746190a6ced3cf01463eec0fec7550eba06a40fe4d85869623546ed83810bd617a49124d6b959a02545744ccb8bba1c9c47b85f905be065c2b28d7f00da276c5088d6b19960d8c45f88d4999700340608cca9ad717742fc8565095620da698c00d017e518487a858b0a7534be36d86d1167202545954a718ba601fc1a243ff87fe29c2696cbbd0daa2e4268ccd2510e233e69ea881c99cb50ac7d84cc388520fc2652cf251a213286249929e991f2d8459b8bbd274e2e42646c5db16f131e685f80950f2d314e43888c4989b2c949e48b36980b0fd41f781d32299165e2798597014a301261bd0bb2ac6578a618ccdf2b220e1a611cf8316ed30365b984ab174d30262e78618980f2cac21b8b54980b21eca404c0395ee2de46f68b5297f71a7c5b04bf9aac6337a5f2c51b19f123f620088fc97a31c1499f4bcdab422ef2265c24f0996217c3d14bc181b22d845dc83b327a62d325dfd2411b76) (ReplayFast.packedGroup 6 0x16ec825404380aa02e201ac1ed0c9a1cf2012c6d5206d0076167915f0d5e0cac89989bd137225944d487630465006601a948f0036007400c8049004a089451540358036007400c8fb1025e00d44ac403986e20db40cb82df264100d601c885b006900e6012884f145500d66ac891c804b007400d80191f6204bc1c38a7319060092019d33b0bf10096019948f123e24742508a2728e600943c99378804b1e3c01981a50032006c00e96bb291e324c48f891d19b221ac2508a2728e64e24503803510d227dc01c86ef17be36940bd804313a6009451085d1279e19849bc8e57143e1da43b380f71b350096019948f034a5aec01294bb12b21f2c28e891d10d2336400e801b003200e44fb891f192621ac51394730dde25e44d1897f13a613041de92ed23d207c46bf832d08f51286019948f123e1b3c5f4801b003a00640d296bb004a52ec3e5851d0066523c48e84a10f32234c468838710d63694434885b192605ec66c891f0f1e01244fb804313a600e49c486ef1cae281c5ef8979018e00d44db89910a7e041c2608a210ba214c4a40849b128e56142488e1b0d6214f2260c04d203912860d296bb11a20094a5d87cb0066523c3d0801d0032006c66c891f13ee274c01c84a128e6134c37782ec894300cc522948e870f0694b5d8025297625641de87cb0a3a00cca47801b003a006402489f713a600e47d8824f086e50fc1c392c911a2234c1ab8d3b05ea24743d086cf0c120714434947317be25e43128d9b1322131c24081091442194c6d285f9236e0cb482a446d849e0bd21d5c1a52d761ea401294bb076e007400d801913ee00e4504941b192e4524b54891c85eb3474433858f0f450bb6468834f06a2257429f8e6b10d21e72019c01d003600641768a170ec20694b5d802529761f2c1db80331b4d0bb600e801b00324d7c04a8feb0d3e0bb400d801d003202547f5851d034a5aec01294bb0f961c9c0b581970d3e23dc16f89d313ee17742fc856512f6283c6bf8d65132a25dc4ec876d07aa3aac90e8483095e20dc265853a831321840c442ed803a006400d970284bf093c1d587cb0f3a23441c2838103861d9c3d191af1cea03f40818bd512ae45f48c1422385da0d1a012c1a52d7614744ac82f507520094a4780951fd6088c34c8da50d421a742ee846d04f6007400d801913ee274c01c803324a2376c9a889771352097c1b885fd040a08cc51784ab02062884260947284bf0094a4780951fd6088c350801d003600644e989f70d3a11b44ac81a52d760bd41d4803326a230444e0899f1bb61a7c53486991b4a24ec34b827b01ce17dc302847708f60fe41b58f2b122a0cdc46d882704be1e0450b42f5804a523c04a8feb0bba0694b5d846d12b209ec00e801b003200e47558a09076600cc1fd88d505ea0dbc9a88e7301c23722111c025291e02547f585dd034a5aec23689590a3a007400d801913ee274c01c825104463aac50483b300660fec2fd80e911aa1b742fc82f526a219e4243820b0aae5732111c025291e007400d801900660094a478223004a523c4ac81a52d760ea412880951fd61774236851d003a006c00c89f713a600e483a85f911aa19e424387690ec24d442ab8a6d2b990946012948f012a3fac2ee81a52d7611b44ac851d003a006c00c80431f6209445398eab14120ecc01983fb25fe17ec50f80d9078a4a9c0a742518036007400c871914d20094a4780951fd617740d296bb08da256428e89f713a60ddc1d485fb0bf20944504846115160d4c66f81c5017a2354739848714562f8c37186d328e651746d24251834a5aec28e895907520094a4780951fd617742fd846d07aa128423b8475032206ec128934b02490946012948f012a3fac2ee81a52d7614742fc8959075211b400e801b003227dc4e980390b1609446bf8977132a25fc90e8f2b090633722c5c025291e02547f585dd003a006c00c89f713a61b8c2c586d328e648746d2899b0982259c2538a2089430f54250851d004a523c04a8feb0bba0694b5d8959075217ec0cb85f908da007400d801913ee274c01c8a6d094e094451086e30da651cc2608da4894310344ac42518bba17e425085570d02487405f81c11332265c4ae8bdf19ba09441c04a6d8bf6065c2fc89f713a600e46bf803324a2424c46a8211090e255a38ccd6d12b111b6012948f012a3fac00e801b003211b470d869f1c9911b64ac81a52d760094a478e511d560ea453694730852517428e8095003a006c00c80331b4a3fac4e9803920ea1a6438c846d08d61cdc39e86cf1c564e1c0bd4719804a523c04a8feb0bba25640d296bb1ca23aac1d48a6d28e610a4a2e851d1b4a1a642fd801d0036006401989f700721b7438c4e5188523ec40978ec694db0094a47801b003a00644ac8a6d14123aac2198435004a523c1118025291e3aac00e801b003200cc4ac81a52d760ecc04a8feb0bc614744fb89d3007223543b3876918ce2f7c6cd8de182064e0a536c4291f6204bc1cc8a6c9b932554515402592b2007400d80191f6204bc6ac80249b0b159ca078d7e94c3178c3728fd11cb6182a012c01d0036006401c89d313ee0694b5d8959004a386c0d3c3b30edd00967d8801d003604bc00c8d8514e6320c00d8019003a069c0128049025e47043db8c931455069e6c28fb1003a006c09780191b92)) (q (ReplayFast.packedGroup 6 0x34027ebc4ef0f593f0622d8018948303845204fb58e0624b27d8c43708e93eae7c48d6c9f472bc459e8b0b002a2d126e6cdcd16c13e8641892909f1b1c5490d4f83960a40ec5ce4f7f96ae3df681d8af29cab2d845828b37173a39545a64f6f9112222c00c4f6395fe2e2c9298b969ec3098c6374f59968241145784f518632428c2df8e38958f37ac4418e6303b61c6c1128ac70b4637127a7c5dd17113d3659485e316553cf65d48b4f16c63cde7e28b209e574ac479580bb09413cce5aa843116813cb606b80489e574e8438393869e4b24bc0ed892c9e3b2bcc586801516a13bf618f831111893b9632c87f109d245cc767c5a711753b261ff91b91b353b1e55e8a8101253b0e330875e9d671da446a820f0f411f7e7758ed11d660062384c1db0e35144628894ee8e0f1c1c384437f8fbe0dfa0afc82f02bd1c2638480189d6f168c0ec80189d570f14a5348b1808e2ec2457c8b1115e1d7c0e787549d5321d443b80189d3b05748884e9ba76e0dc4018837506a2103c9384c838f8225dc863927091db0ebc11787c10ec21d043be93b706e2159425288d311d9036e32480e7077220b406d85fd187e234c64140db81ce0ee4018877701b60dd40cd92709d3307340e583989d131eec42f94f1114539ce3b0876504b539b65f98b548947366c2518c109cb7201c50f4e51910a3dba2b7c81f104a15bc2a84e4d88224e62718c45326a538ae19987d30511386e05180a508cd380634c8b929ba31eecad64dc986ca17fa234cb6f1d722e8a0e9c3f507de074c23449eda85e1cd40b3858113d9369e22d84590031340e6818931289a369638b80189b430c8422d8889003100d62dd803487430d2c1d04c3b8e7e30ec0244bcd979a2eba5dfc0d3177d356616383f49a33465c41e8fd709ee207440f801929ce579461d96e3035a475a663c7672059330ea3680a11b4130f627788c18c3e1c0445dc6231ba2187a31dd18917022c0c31d8b709173192458046698cd2570a421c7e71083186c15d4753a93a2c0c3238b708137026c5c4456da542295a2b5c88509e7221c00c409f8d3e2dda04ec6270c4213a4337409b8f9e2e32024c09b013e027400c4047808e2e7c0248827107e2ef46ff88f6809301245de8b63008e474c5cf404990e21fbc02488c506820d0c461881f103a15a42ca8081003232043d68a6f27aa51147ab95788093314459c87ef10e22eec279883f16c6207c40e8abb19021eb4130824504c6125c02480190ad601fc5378179120e0d2c1d48e3107e115ae3f784f3107e21c440f881d19021eb41318abb04c200642b5824518a22ce45dd8b630752020471e8ec5169d15ae24b804900fa01ec0b693d514de1afcb398c3c89e7011c4a641f790e2210446385691039011e3f78871177622ec02381f71082173c46341f7977622ec4a38047177a1fbc55d84f3104e387c4a387ef008e2aec279882710863d5443887ad0ad60064b1781f68ad7331c0fb817182e21a4a279c871118e1d343a285c900324bf468c41f7977a046e8f88b92808f314459c89470fde230445c83430682011c3a48753023602040fb81fb00322c1c6aa8f61170a2e4c2f1863d01fa380208dc3410fde21c464087ad052a20742b5854504c214dc00c84f303961882023c341068621c46618081008e3d4400c404790e21fbc3d780a3068621c466194e7172602041a0832518a22ce45b183a9177a1fbc13182951f7220745a7856d0ad6151402381790f5a046c31487570a6e45a4279411b808e028c6ac811b01ae03640b54d5989862e1427985e30a6e1984922861099870d0c3f7887100fa330c6ac881c99870d0400c8f6100fa1fbc68c48bb98a22ce43f788711776330c192834306822d8c1d48b09010222ec00c84690b92230c413883f177a3ee45a78da51b4e186c3ad4da783f651d4ad383f09b4b387c5de48bb90e21fbc45d87ae961321042e788c291773144661834106861fbc438826305260a5445d883f0d82207c40e88c3122a29bc2b4944491772eec59c8b63075209145de8da5104e3d5445d81f7161228d45c2869722d21d6a584cb391612367c06c80f301fa053c5834da590e2207446185691ab1330e3f788711776231479988cb0b922aec00c8cc3108621c44128d59998e3492661c7ef10e2232c2e488c5104e3d542e8883d175220fc55d801916ea210c6288b390f5e2ef41228a6f02de2d8c1d48d7911a223e41c083f91985331e0ae93d49907066c0a34c5184d21fbc6404be98d3e2e4a539c69f171d21f643e887b003129b68b4862694d31b945c84a45a2ae5b1c5ef4a2b89ce3e8a47fc55f1d45156e307860b020e023c26c448f87be0f7433c88ff0426123c2ad82d302bd289e57b8b1116ca00545bd4a21971a2dfc5808b99176a18dc36881ed0d361cda50fd43b26dd285e59f835316510a5e3308055052d282610b8272940f2d8c04a8b5493ef01548178117185a073c74c49d3a07e048c1348d6f18a2075c1ca4959812a256440f881d27b201fc9ea4959812a211c42493d527b22092435c09506324d14412884727a9213e01e803f1b3e29f238cc91b0616247a326c6350e6d162e66380188a7b1774372909c8a3b2ce45328b288997226423e44a188be00621c3cb5523b22c4a167d33d16f50896294892f0b4e24c20d2c4ab15e905ee7da879c8173) (q (ReplayFast.packedGroup 6 0x2b945548a670eda44d46338e45177a0a1459b83591bca29fcae7860b01e619842698bd9163e4384136886125de16f449989f3038606dc64e4bd980aa2f6264ecc110662361a499cde50bc62f7c49989d7225a17f42fd869d095d0d6659b8c670bc61f0c5728aa914ce1b3c37390e310b62184787934317be10a45a682e50c223acc499800d02ca02f4764869d0bf50b96269879311aa0d641ad8d9a850b2e0c89a8baf0f86319c2f18ae51552299c1d48c1f21c62184735896f050a0b9472b87990ff90b9663385e30c1231143b3908a850b0ea45d787c3226a049c5c18ae514ce379453f95cf0c1603cc028866109860b946f88b1f00aa47e40a8849b0509307e3738beb820a37925e6cb91173a1b445c144f5945213d2547cd2d1799288648d96572add287621d916093fb28a458049d3983e2ef240cca5f15422b745da8bb714522c0459994191f362d7239fc5dd16a91bce06c80f302a91a1e5ce8b6103da2c122c5c16f1ca513d65108b5c89ab3b4422f858a896b2ca45be8b3f16222a3c5a944a9927e101422d84590b15101649f8931125e0b0e445870685831b9459482bd886e2d4a136c7c71d4505d66a08bae82e337fc5cf415d977a522448e410f80260574a1a401b9d3e0a82009c0950036211441e810f00262124423815d177a2e74ab692a502e235bc6848e9f0b4a355ca048269078a274c5c18cd108523aaa0b8cb4d177a570459b83a3123a337c42d82451fc9057600d88450026209cb89410f812a211441e801b0026209c202810f104e368a087cf9317790356aa08e9c8037035446c80950036211441e80132192061c413815d007e05c40878b8314962e145648b8116fa2cfc3e1885d1236063452e91c7200e2472087c827107a21148648187012a004c00d80d502ba00fc0b887250ce2043c2ed862f1a9605d45a78bbd1ad62ec452e91c708161f0c60889fd13e60af40c686f3038a1844aca826c857b460453f84d504db1e64a8b41759a9618bc2ed803f199a05d45a38baf15b247bc52e91c715be401c76b41758c5e176c6668d4b007e1f0c42e8c931a8247cc15e88a3114a071c183897f1cd627c46bf89b10b7a0cbc73a84cd1d6609620b8ca5f15ba2ed45db8bab16922dfc87f88f9081223dc8d286b102e235fa0aec845107a004c413815d176a4d3c47c4171a00e3b5c4bf415d82ba006c4228baf0026209c89b88f882bb236404a8845002643240c3882702ba28fc55e8b4b169a2d3c3e1885d123623e452e88a50f46247416b93bd2451057646c8095104e20f442286710e4a4b5c5de8aa915ca2ee4a4487c31146246c0c687a3123a47bc222898912fe18bc97784cd23f5035e2c187a281ab23644249541012a43244238845107a1be4b17868f033a252c9c7408b8c42189c32984f48037022c06a854d102a035c00d826d0f061eba06bc0d51092057206ac08b003e2124aa080132cb2035406b882514de05c405186fb1bcd05c6011944e81af022c44284a9003503561618e3881172124aa0808b00921cfcb57854f1c721e0c25d408b812a23644249541002643240ba868f2c5e1a4c36786f90dfe205400c87830576435c261808b24023ea2045cb8516523e5459f401391b2004c36790c902ee025442480d50df2550437f86fb00320b14349854f102a0a6c7768e3129d60fe4141817117762e1459c82c10092022c06b42c18582087c52a41718026035486481771092550434986cf02e1035606a80132192209c47c817707f2209c67081db1c3e49a40d7c29b003105c640c8ccf07ed0356422883d002643245da8b9d17722b945548095177a299c36781870c8206bc0b88b3707464f7425a8b61086e10349f88d1720aa03545ef44b586961cdc39a813b0b66461c20682db07422b8a0b8c177035e0fe46ac86cf02e106be3678177096a06bc59b817182e232ec9348b830d2e06b46f295851c5e03cc24d8b7301ae2faa0d7cae5155202545de8a67030e1a1c5b0417182ee38c400c8f5708aa06bc1fb881902e11a1e1d98437069604949ee92511a2e11dc9a8820503ca421a25ace53058e52340ed882516c2167c50e828305822cdc10f8124802743240bb8849096a004c6ac44b5a19205dc64e8849108a30ec25a804927021a1a25acc3b0a9a1a540d1817f010212d4024509d8bb618bc66650958d621044afb897f202a26746c281f09f1712cc7c542a185420062847c8d320ff19042fd5061919e23dc2f68778a053180c39286d120525422342c6350e321a120c9c1930336193281ec4171e9623e2480c117120140b6367902ea05302545c64f818ec24e92514ca291fa640f2514cf8114521a7c81e5011874a1dba514c06f171903be5ae8a29176e2fcc20888270e4e2e3407796c09f032d745148bb715ba2a8452f88d7176a4d745c680ef2c9a22a4acc8b32945340f4ad28b9914522dfc315809511e62e345da8b990d362b745508a5f19961c4a514c8d71452567c5da8a29012a2e3449f8b5d1a7a2e62514c61d16662edc56e8aa114be2d74a0c839d0ede40f2386c7f12382340230ec3c90cba40bc5eb870d1f021872386c65d17ae13c481781db0bad1876a51861d08c90d1e0ed8cf484470ab41548a2906220d1c111807f10464f54386500f83d61cea3fbc7f715de0ec45924d2f965a34bc59450098cba04549d84ee59dca) (ReplayFast.packedGroup 6 0x420c3b28933a53649c416b828e917f2d3413d88db1eba235c5a583b706960dc40708859116a065c5a28369147e2af45408039105a28c4949929b048e49c43be48b591b63d7452a486b9bd614a41a38e62909326cc12d44a398861dec3bc82290945211e25785fe8a03194c46044ff89fe14042fc4811926e24ba3fecb9d0b762ed21d2c3a511691eee0828c44867b18bc19e43d7a0ee0f5a389c9171971000e00188be8d93245cb6145e5873a3ec22c0c7611d11155e01585e482f71d840bd43d186ee2fe21c5c02319410d661bb8d8a855b1914156431587623932152c09505490b963258d26850b0c54965417f8f7620420b9c883103901260b9804882db05b4024417982f2012208ec11d009103ae075804881db05fc0244021804203b20c1c021030506160108184803f007c0c14121803e0482136cb1f1cf62dca128caf90e4e2c120c4cbfb16a9043e3248088803b236442490c9108e211441e8827176a2ee45d787c3003a2d84172810f0c8219243228b9d160a2dcc0c48b1f21c20ccc42d948906b210a4142871c831307ec5b08055185a2cdc0c481ab04da1c0c128426d911622247274251926a10a48a98ce683572ef4a4489d3123906260fd80550e0a0454312815109c203ac0d586c90e262f02087c84511b22ee45b08baf003a0b940878b910bba20f43018bb50f862b94554882703121a7407e82ad0bf209b445688a316e6126c58f832b10b6522442f885d10020d641c5892d12a61c941e8855704a206cc4b48a050de90946128886b0c3d155e2e284e50a590f462ee869d0bf2155c33c438b8d9e1c0c99d8b9c86b3522442d83d08313211441e8bb511b22ee45d787c3003a0b945b0810f2192061c413838b0312229442d835908520f46787892f0e06254a1acc845107a2ed446c8bb9175e1f0c41388a510be218442d90c916c20ecc00e8ae51552299c0c3847b08ea0a1459b840d1546339a142c83d108a2ee45b087df12a61c0c9a186af16990626413883d108a43240c3810f17722d845da838b172217745728aa914ce0cc44bb89a90312217c8b083590d9e0a121acc84516c2043c5c885dd0aaa2e7438182859d1a211441e8bb51e1e10a45b0833306621f0c3b68eb304660a146c48b4c850b216c9a18b37075239c43ca8f068313211441e8bb515ca2aa453390c9030e2d843b688271772043c5c8833112ee0f448b087c3114616ac03689f513de177414286cf0dae07045ce85bd031207ec3ab86970bf216043404189908a20f45da833106562c141df8188850b211441e8bb515ca2aa453390c9030e2d843b688271772043c5c8833112ee0f448b087c3114616ac03689f513de0ccc58f8325071615545ce85bd0e0613f41ac89350ffa1a5c3ab81fb00b20a123fec5dd0bf219e42c0c49d0a75155634c941687a31f0c45189d90bba16c40c685810b061e6c3b487670d0612bc4ae80bf0bf90e2e5da87c317222b945548a67177a52240ae915b143a2292172c84516c220f45dc8bb50f86043c5c88ae51552299c8648187104e18a41728bbd291205748ad88a3114a10ec07e916085cb211441e8bb517721f0c3148b61021e2e445728aa914ce43240c3882705ca194c32d8b9d1212254c58286871c4e1cf436786d70da616e449691611e410b96422883d176a2ee43e1862916c2043c5c88ae51552299c8648187104e2dcc156835905ca1b3c3818b9d1212385a1acc85b1116222445188a5003216c40d9916085cb21145dc810f172220f45da87c30c522dcc1568849104e24b449a89532612195c02c82e5050a4382172c84516c22ee458283bf107a21249848429176a0b940f0847b06660a1458f42e5908a20f45da885f10c210a45b08ae51552299c864818717be4584608840d08e90ab62ee9190850b1e2c3c182ad054e0e2c1e84189908a2c143018ae51552299c864818713ce477a07ec5dd0d3a15742fc401d908a2e0c46c8bb903122c1431e810f1722178c41e8bb5175e1f0c864882718ce007459b83ad1ef203f4373861116c22c1407e8ae51552299c0c387fd0f32438a00ec845107a2ed45d7810f172223645dc8b83219206247228bbd160a18f42f187c315ca2aa45338187104e319c00e860f0c221b3c3738b6121c6216c430934317be0b945a6401d908a2e0c0c48b0501ee23645dc810f17222ebc41e8bb50bc62aa45338285085250a422b8b61169a0fec7fa834d1b120f743b4801c850b21145c18189160a03dc07d80f311b22ee431e810f17222ebc63382850e4a178c41e8bb50f862b945548a67104e39145de855511462294635893317be366c3b48d330f3618241ac493386562d821acc96913ea0d622aacbaf18ce1c942f18ae51552218478789690d9e1c1c4fa8d7516c20d641369367163d0d662de85550abe19e2142c845021e2e740c48b05208a2e420c4c359108a23645dc82852af6043c5e68b9d107a2e445c185e3176a2ebc3e18ae51552299c8648187104e2d849d393b318ce4e1450c84d327c60622389cd59009106265ce8b912766134c63385e315ca2aa4484818921c50d6642288d917720a14abd810f179a2e7441e812717222e0c2f18bb50eda2d8448485f91c5e4cec8c684af0e264e14896942f22622752142c845021e2e4446c8bb9107a43240fd8187104e2d8439281271706178c5da8baf0f86))))) (q (q (q (ReplayFast.packedGroup 6 0x235c5a689c12cc5362e1228c809b0f1b84b184d3181ba17f24e0cb3b11ae2d344e08d309aaf13a479849c186ee2702698c69f168202545a78a3f157a2a045918c3721b1135626a84049a4f33dc5a64d178ec238fa67bc69f2cc5337e3bf8b4c997708a450c922a85df18bc51f8abd16463ad41774ca1a68e2bc2615cf2b10e620fc61593451e4a1182642c8b51645320e5ee8fdc953f440454f41b58dbe1b4c0da8b4e8fa3164c3e84aa38b763654456818d0fa30bfc4bf422d8fa220b411690828eff28fc2ee86990bf623ec0cb85f911ee159455e82df1afe35944ca86790906023e2ee867d0cf234c40b3808f0a750b6e382811519c5009e5a68b4b15e20eb43019591157a2a046f286ef0dda009c5ef8447190a30c2013c6032b222d2c5788a3f157a2a040138aa3168907ce21b841327de23e2013c5db0c5e320c4ea8c111bca1bb437786db106a5b2447b88f905b6009c06e85f718861dfa013c3ad0c5e176c2fe8027094a07cc4ce89a112fe33749094c838d660392551cb4b15e20eb4301959106ee28fc55e8a8111b62d3475a89d52a66379420b84190dde1bb4608932c93ab1ac4ac2856511ed0eae165919701aa0eaa2adc9c1169601d43928a3f157a2a0459d89d5169e0ecc2ad88db169a104447c8d6d0d66427464181a68ab732845a38b2313822d2c59d8aa30766224c6288b451676180c51f8abd15022c2c7ae87d71976446c206840f2a3618bc520922b0ab649c498c85f899771f5c1ba923725661df42b280e90bee35b42ad4ca193822d2c59d89d5169e0ecc03a8725194232743e58b450ec255d45fc8cb8993b236c64e4cb98f9609ec51f8abd15022d147ae87612afa1d043be8bdf0aca23b452084a501d25072650c9c116962cec4ea8b4f076601d439285db0c5e327446d8b450ec21ef463a876117f248ac46a835124fa28fc55e8ec717aa26cc12c8eca993b2d3c51f8abd15022d346b681a717e6227c87f8c8397f210e484a466da66219b46094aa39382275459d8b4b16920ecc301951b169e28fc55e8a8115462d3446d8b4512b731143e7862f213a48ac5e08bf917be256c034882b095a128c07085fc988b20b42068231246e30025fcc43b1dad2f0643284391239256e60890752c220d444ad4aa3969e28fc55e8a812826297484e95f693ab2c8c768807516461c1c26a8930939301d459180bb0e0e24c4496845f10fe4f924e0c9c913aa270459d49d59646235c5a6869f168201bc454869700ea25243f589d50792198c47849d58fd6252446c80571f46397c32f85d1248e139c3aa8be5039e4f924e4c8d72505270646b8b4d11b22d145fa8b488e3f0f2430e865d022e407c0378623205e168c0ed871e92671c3c9f245f18dc24d9439b4075828e01d20b5cccb02d5051e6f48b4280eb2d0c5918b4d11b6235c5a28b4b0c8201d40a38b0b1eba1f5c1db8a191fbe56f42adc3b70fae290451f8abd1502106c255855b01ce17c43bd8765126648da2f8c4a50956290451f8abd150240cc16f82d906da2924147455b876e45b41b8837524e2234416f92b288370edc3eb8cd50efa40cc16f928a828f2d245a68b4311ae2d2c32088db168a051c5a780951682177434c85fb01ce2bc475c8b3d0ab6201c02a86fd167d051e5a688d71696106c5a688d7168609ec46d8b45147e2af45408b3b028e17c459f8ddf078a2bc49898a7a8be3235c5a58b43122e190446d8b450ab612ac2fc810f0d2e1a645788b41078a045ca1083951c3617c22adcb3b04f62d0c51f8abd15022cf453d8af106530f1432d89f6828f2d2c5a488cf11a6546c83a814714324fd470c87bd167a2bc46dc8b46828f546c2f088d3169609ec3208a3f157a2a041188229145e435482089c11afe1a9c300836b2a660ca4a108429255e11d203acb4d1686235c5a588db168a2c8c51f8abd15021f3c03a855b028e233c46985e1143208a48208b3b20ea28bc51887788ab7235c5a5841b87662cea0a3cb4d11b62d1446b8b4b0c8256f47ef8b0b112628fc55e8a810ab608c44b389c915460d44070909306de051c34c841b19222d0453d8b3d012a2bc45a78a0513aa2d1c59f885d0db646ca551cabd169a236c5a288d716961904ade8a3f1fbe156c1188d7f15024a6c0f48a1d86ca23522adcb4d11b62d1446b8b4b0f9e28fc55e8a810ab630043be8a31094a290450e895694830d440708370943b2d3446d922b1689281602a83c5117f1fd474f8f6c8ab7236c5a288d716961f3c51f8abd150223443b083711c322d1c0708af104d24a6c1e28a310722420c6e787f5167901d646d8b4511ae2d2c3e78641164628fc55e8a81045e0edc1b488bf169e2864ade89e7140a2cfc03a86db1c2203842ad8c4325c6334438c95c68ab70da41db822f0f9e4acc9fa877d105a28c42528c83130a27742ad4a19919e234c4f04a05876e2d1411787cf1126190451f8abd150256f44f38af113aa2cf484187b51482316a4f3c3b7045e386470788d101b64aca4eac1170cb6430431184c3152d22fe1db8369164609ec51f8abd150202545a085dd116a2d0c17c86992b7a411485485f92126129445f8b3f06b22d1c6e88c82917f1b4467b48b59276135476888598e0e24c21d0cb4d0696235c5a583b704f6236c42c8f5d168a28fc55e8a81116a0da41b883a1032e038445f8c0119aa) (ReplayFast.packedGroup 6 0x9c4e08b4b2cb21be49a386570d1e33ac14e861f03a214942ce93e52c96004c44395dc85df0bbc6558b4c85df2d3434f8b41138223745a58027167a191441388f505de17841a885fd06e60dbc24d821f076e1e3458583398fd22152177c827169a1a7c5a08697124a23d4358964900ea009c59e8a3f157a2a04177849d0bda0ce41d083ad12ee25741a788d504160dca1d6c827059620c416e80d516920dd4754970f0736207c77793d907250e8603a89c1169628fc55e8a8115e210fca998a491b090ce64e08b4b16463ad4b0042ef93822d2c0138b3d0c8a30fc2fe8af111a6546c9a3836f07462c8a03ac075168a236c3d48b4c80eb27045a58027167a1914255833905de01d219cc0e907460d2c9f6860085df27040138b3d095603a45a58645164617f430085dd2a36066c5a08dad19410bb61d1834b266509ae4338c8883e721c40cbcc8107fa29ba0a1c437034d00de5858c511645009e0a18027006e2d1c3f68b490fea2c2c3f38b450f7227045a58a3f157a2a047ae83b711ba286447989e707422bc48608b228287009c01b8b470fda2d243fa8b0b0fce270459f88dd11e60e844ad4037804e050c5858807169220045a289c10f1e21545a081f3169e065c01b8b3f169a178c28a41f3804e201c5a4880113821e3c42a8b411c8a2a5c42e8abf167e130c48d8b4d0d9e36a45f741439382009c3c7885516822d2c1db81f306ee01d413587f908f22d3c8ad8143197206d6375843b123d050e01387b913822d2c1db826b0ff22d143a0876104f63d743be85650f1e21545a081f306ee01d423c8b4f22b6050c51f8abd150206d401c88d3069e0d44252895d05da27ac375891f0a763f420dac9c1004e09ac3fc81b484d7009c4e0827b0f1e21545a0877f101907ce01387b913822d2c1db827b0f1e21545a084fd16463ad41278c351b3e070c1778b49101a0e84363826b03e60eb459f8197169d0bbe4e08b4b076e1ee45918eb5186a093c6cf81c304f62a0444987f9168a3d743b0942d29be3b2c1b68143051216442358338806f2704013878f10aa2d042ee88db168a1d847838c84804f0bbc5a68037167e009c5a388db168a1d84a8d8f0712b50bbe4e088f311ba0bbc0138b47006e1c943888b3f167627045a583b319391c4604a8b410e222d143bfc8db1a4d1c4601b8b3f012a2d042f182ef004e2d1c3b687611e0e32145a6847916921456815876111aa334c1b088f888f325044e442ef806e2cfc0138b4713822d2c5a1863505de2d3c04a8b410da22fbc66f42ef93822d2c5a1807506ee1b6c38c82ee806f00dc59d847911b61c4223cc027168e065c01b807506ee30dc59d8b4309fa2d1423c865b15e227045a58377147e2af45408eb52b3629ea23cc9c11696009c5a38197169e00dc03a8b3b16862d149d38b4106ee30dc4b18f2f10b6219c42e8b4908f220fc75a881f26fe49446ed959b150e09140798b0b143e1884187893288f327045a58a3f157a2a045a696c91cc23d0c3364037804e2d1c0cb8b4f13822d2c329803706ee30dc7cb86cf0c4203cc6ed43ad8f520ddc5a38a3f157a2a045a4960510ba50349958a5d123a304423c8a4d05ea22ac1278c0e806f00dc59141b591e6237201bc653004e2d1c0cb81b51692174459d80370df21c145a08ea904d62704153c8dd1dea4c52135c8db26ba2d3201bc653004e2d1c4e08b4b1cb2187c310902f09c2047c578811d27ca09ac1d687bd0f962d1458588db046e0d045a682a70a2a00da1d6d6391d52087caee88270f1631645a241b5969e270459d8b471696224c3e1885d12361b3c30f902f09862bc454b879b11b62344a028b4c832f0eb40cb87030c3e18847f8893b169a025467b8b40832f0eb404a8b4100ea2fbc4b189c116960be45a180750bba2d3434d8377147e2af454085fb19961dfc52e8ef319161b3c0da86d705be065c3108c1101e62f7c75a921297df01d41bb8b4313822d2c51f8abd150223cc46d8eb5168a0be41d187610f7a177434c85f90bf6424c25680e90e860a44a16897b24e240cc4de825504a64f821d6c095168218a4329865b16862bc434c85dd1ae5009e0138501075a53245a745019a0213a47678bee875b009c2808d0109d21ecc122885b0cb601d44e08b4b15e20eb448d86cf013a03cc6cf450189d214024b1c9c107462d2a435c775257914ce97b85f9212649ca013c0271bcd07ce2f189c1169628fc55e8a81168a236c5a6862f0d3e3e142fd958501d2121c39388f702d6105c4178532804f0ddc59d8027168a236c75a8b4d1ada1a7c5a0809503e5009e59f8027169a27045a583771d6a3e140f980951fb221ac5a087ad1276130ca678b4283e727045a58b3b07520ddc5a78c371ece512a013c9c116962cfc59d83a906ee28fc55e8a8111e6227c6ff8095169e30dc0138e2903e63b64a258f9713aa049c4b38d7f13461f444b14dff93822d2c59f862f147e2af45408b410d3e38dc0b54de7967e379c5a6895b990a2d3c46d8b4500ea27045a58a3f157a2a0459d855b12b6251c5a4495b8bb60ecc4ad4c85990a01d26f3cb3f1676379c5a7809526ba2d026f3cb3b00ea27045a583b313aa42745fc8de7113e1c9451f8abd150210e4af0841311f2425447d4de7947e2af4540876e9bbf070c48f4d958852048a563d59f158d1c262cf87089383)) (q (ReplayFast.packedGroup 6 0x13448434a7784f62d8c3c78ee911032ce41e8929d04b5212e947907c833f2d8c4a88bbb176e2e7c5748a6b155a067c46d8ba90f9e58dc3208c45109617e429582291431212e5cf8bbb16c658dc4258bb71752311432090930f9e2ba45358aad197649c2425c0e9211e41d2295c52b07750fae469834f24e217e20cfc6971c02067ca22854710961af41f54619822e0e6413880190b37195c3c042c1923624741608c06896f172c25b85368af7309c588411b823615e65b188d702e32ef40b88d6c8aef287440f44e185e627021c5c2f304ef391c4e0411b9642046c5db894904ee138446c8ba9045e1fac478838b11ae2ef453b83c9167204ac5b144e197620e2c59088d91752033c60542778716198c46c8a768237445413b8829023612fe96b89c0823720a4179811a884304545e8438b91b2051446b84208347207c41185a10aa105361f78c0503a60c743d7414987de11542298018828b200c4a485d10292051403f85790c3105160a485770cbe200c4a488f10ba205149238755029a07e40fd8fbb1cbe00642498d5b10a212fa0a2c1490cbe200c4a488f10aee0f242e888d702be2364690838b092601bc72f8e0b028a0534311875d1a4e02942cd94808293200c4a485d102922f9443894808293200c4a485d10cbe23c42bb9259029a1d7c2bd88d920d21d742d1814502920f2446b815f00de4f5470586cb00f6068c1218d2709c21c1479680191fde394c44096389a4f1b3c39180a11eae520479e885b1a4d15ee03f857b0c31349e61b89229a2f029405087228aef17444a488030cbe015c72f8537092615dc46c84be81f703ec07b8be088bf337c86b892b11ca117c876893490233a9c1a3881099d72e0c71b8b7a99bf24bc868892c9997168c7534cbf8f5a13c4310893503ae33d2234c69908d132e65aa869b16c132aea448bae99432d6c54e8ad914b62cc4b4b9010991719540c08f8905e63f844e041819f12060434b8c8b193b1fcc76d8d550a2a006443892fc991723cc7c482f3138259a446c9278990b21c440f4c01894a1df2458c76d11be3ebc3de88b097ff105c8df923697df1fd46b14abf8da21b6c5034a6f812a2d8a524c7f51a11287e2668b50943b12ec87588c68c9b193c36893850252193249fc82d180104862748c7b0fce1ecc946821b127e28748ea8627145a04840eb88831fc20fdc0094a1d927e1f9c9468d5f07b2186c4218515068e1c140ea8fe11ca63d645a1493f9a2a196c49f49c99a2a196c274893f98f61f9c08a861f0b4e526226ac92d125e11641ec44a98e0e2492210cbbd16c610845d4448f8d4a25da0afc8d902bd101643093e682bf057c161840488c31a7c59544058952057c2028321139224fc26a95a508c236dc0e6911b266e1d620afc93f12be27040af8095122e569450e88d71bba36dc497892d18f2101c21486cf143e1d8454e8a5b15b22e2ca71848e943f245c63c88d4943b24fc4af8a1d1d69257e497892d08b21c1a25ec92d1e161c1a112d4b11e4a3c2c00c415f927e13540af8225097a166443f9214844b057c46b8ba7012a2e244e4893f1bba08945bd816115fa587c4af87eb19620d1c7bb495f962e27045ac8b2f073a257c5d0415f82be237ca1b415f96b212a45ff95a5174612a44e091c7012a2e2464f8a5715322b545d08a1f11aa1d9c3b490b102be2fca50fc0951e9d2726ad289170caa31e432f86630c521c944e48b6515ee039c85988d91a6d287649f84d4939324fc26a88d90caa245c63c865f0cc627245b58ba1165e3b5457e49e7a2fe2c9a4e4c65f0cc632fc32a891718f212a468b496381ce2be24afc24f1d8912f649f84bd10b1256e00489c092671fcc68449259f8224c241bc8030ba2197c46688f1234e3672406c69f02d51ec619288c88f1710ec7a047818e0a36423bfc7a106121e6a3a0c43b1a5515de03e85cf0aee48d20c9c6d10d3623ec16f819287b31c546d241938c6a178c30781930c9a459c46a867d036e031c6bf83d929711c462e8920e8d8f1a947a345ed8bc623522ccc9411d7e157e383892c8ab7168c2ce868c8a4f1fbc13487b08a4b25241e491048a2b1c3c385801888f31fac49e8f7110f23ddc65888c308be1664293443f878a0eb21f4c6230c3e0454420404589de13c402243ad822e32ba1d5c6ef12bd060e7ff9024803f060c0e8801e8307592c0e88182874313c430f42ef8686483a03acd7f146208c43c040379a3a219c9ba40279b9e0e42009c9c1169628fc55e8a81004e2cf432280750026236c5a287d5095603542fc810f0bfa038414e82ef15022af451f8027167a27045a5864500ea004c46d8b450faa12ac06a85f9021e17f4070829d11e608c49fa87810ec220b416f8b471692106c52a803685df35fc94d8a1d0ef90a7603585670abe128c66a83e881ab12ac3ea8645119e1df46bc822f046208a4820896b1afe159c2b086010a1e039c0274013969a59845a68da3053a270446e86972c922d3434f8b4105de039c5788013167e0254358876d01aa28fc03a8abd12f6283c1bb89c1106e224c4a5855a81ab209c04a8b4f059620c45a483ab2c5e249443b80d52bbe207caee83171dde0e6214ec9c111ba1a5cb248b4d0d3e2d0417780e715e2004c59f8095169e1ac403a8b4b147e2af45408b231d6a0e8c84e9333259e2f7c81e8c108027) (q (ReplayFast.packedGroup 6 0x34841b782511642414cae9802d06060ce496b8aed11f5063e53980ef019a2eec13d818f2c6e0f0a169d4251761063e53980cd01de2eec20388fb2c6e25f2066c18f04f61ea4066418f831e101c47d8fc906e60f8a066d2d7080e23ec2b3825105ba00b419c834d12ce0e2c4cd88d5138e11142188a8505a6033400584fa938f101c47d825122f234a41038ae6831f03bc96b840711f6159c12882dd005a0c0c19c834d16be10c48bc8d29040e063c4bd8a0f138e2354573c6770199271e16e93b8937317bc46a40cd84a24b5c16e840711f6159c19c802d12f626f44b3899b069a44ec0668169011a06fc6ff45e9a5fe2c02247c0ef15ce2c0a205c02d12ce25dc1c5899b12ba23542f4816887c725f41e1c34d06720944016840711f64b5c2b3838b2be223521b9c25125ae0b7420388fb0ace00b418183392ba60edc4be918485a7094496b82dd080e23ec2b3802d067226e42474251869a101c1b9802b06060ce496b88fb0ace0664128876d230a0d34203837311f6066496b8ead14e603bc169915907c606fc05f869f1af605a44cc89c708162eec22084310785102e1a6840706e623ec0cc92d705a60f8c05f9159037e1a7c0b489971af6102c7568a73067236241d18fc918be2bcc47983d5192e2d8c0c48a852a6231448ab8b5321fe591a64bc6a9085223cc5cf8a9518a2455cb04942121fe585262fc3a316490f0e64b83c2956704747964251869a101c1b988fb0bde0942221cea9103d09461a688d525ae101c1b988fb0332159c205802b1d5a0c0c53980ef067209445d28a9917524614adb82d322b23f2462883e3174202fc3b4876712c225944cd89bd0e4e110a128c40711f6066496b856700560ce41a6922d2456259c4bd899b137a44ec34f825088170c0c0778bb31b122d72181c33901de2acc5318a731126102c4c589950f522eec8a2840711f64b5c1a6800706060dcc2f780e104a2235422183de956745145594303805a4b5c414840711f6159c9958339069a259c4bd838b133626ac4de88d504660c0c0668c5e95672acc01692d71052101c47d856726560ce41a687a9081625ec4ca898b13560c0c128836f076e08cc0058c5f840e58b2128c7a9080e23ec96b834d0bde038446a8169037e0942559c40714e623ec96b856726560ce41a68ead06e60e6c01581991f92259c4bd8977133626f42f780e111aa09442148443155a556477490f11761110e22184451566443a128d1791a52094455949b9880e23ec35292d70ace0ce41a689b91bb929ce19c840711e60d3404a92d711f6159c5398de718ee317c1b7897d05ba259c4bd899b137a062418180bf1c021c9c0b44e01811a10bc6ffd13322f10c0e203834d07be55dc18191329bcf101c47d88f3076606226eec38b11a929ce20380ef11f602545394dcf9fe2187a6d4c69f171136963b08b7a97c32a945318be0955721cc40f49b98cee40e410395768ab702544dc438b85ba51fc63840ef871603bc203855b10971c9c5c9420d900a0834478455b871623cc0af884a871723640778407012a046c03787f3054a0e2c5558ba88717025408d8edb0fe60e2c62888711a4a2ce42ad8097291e2c1c88892fd0cca153ca6b4aababd62eda1a3c61b068d09460468168832f21c40cb881e81df36940378251080e23cc1a683d5210a43ecaf58b5d0fd625246d488f107360dbc55580e7161a03bc5794da98cbe195433191a89b4b094447981891c8d26e6479884b9212391a128cbf30862209c8bc82af109626e43b68407069a43cc904872704a232140374251880e23cc1c38b87122609424dcc84b112635b42188d29031e2fcc2b3834d22b20ce44dc8c77230926e64258407069a43cc4dc8da511b253626d2c913220526e61d790fc909735b42188d29031e2fcc2b39179069a456419c8407109600ac05f897b1afe26f44ca935d0bde05a40468ab311a9212e1b78373075e0ec4016820713fa25ec5fa884a8673391c354869f15a22b3419c8ae100de26e40738ab120de03bc55a8fc5158103be48995eb01dd26e60378087010a020c03080ad00ba017c203834d06e623644a1822f156a22a455c8d8d15810ce634f8acd0d522b44203834d25fe2ac419c85db0bde2b241b7934707462ae219ccda5156a0d34203869f25fe2ac496b882711be2b343548ad111aa26e4070836f06e60e8c10f877315722b549a3833915921e343178fce93730d3446a92d7010a020c02e8da9133226e40b48ab32aed36a61a688d500be26a46388d89158131c63b98c709b4b1a7c6b592d711be0214041805d080e0d341db8c9706de45e469480e10bde05a446a899b18c22aca6cec0951521121624290a09b2301fc03d86ca9ac712bc80b84d89abf48742ff4d5b8c82424c2fc95bd24e10e2e34b809511ae0e2c5de4d3798a201ba695c8a900dd349e03b80189a43046c59083b71775309e1b1908e980b16cc369873494ef22f479648818c822e7a0cfd1d316c505c60cf817116c51b5e5f98b628aab1b5c2aa44d18eca4df20cfc19f17762e7cacb963707e61342425c9ab046513465a78b6307f62eec97f8b0706de03848238b63169e2eec83d90771b12190413d83fb176e2ba45358aad0f9e31141148a2f0a561a5c35390551c0235fc4d7895725361de4413884b09a22ec453b83c511011346a0384050f36) (ReplayFast.packedGroup 6 0x5c5708083010a017c043805d00c204e456f8217156a3c1446c8ac5128601bc56683fd15a2057c32a8ae911e2201446b8add244e2b921fec6991d71099e913906e8487412c5684139802e2b8410b8ab511522ae40578ae5158210441ce94fe826b2b0405791d315c902be00b84fa815b24f4055c87919bd005e09a8ac1002e2b9402f806101060214043805d0486250c05587cf10b22b7200bc05f00c2020c042808700ba090c4a180ab0faa2b143e78add0ba21ee44a3884b002d02ae56087d30156091405681392a6a2ae476294ff0b363c9c55e40ad815e2b743e980ab048a04e455c80ad016221c45608ec512fa166c55e8ae91ad610a42548267116224d2057c05f00c2020c042808700ba090c4a180af0162317c456885b104e20a457283fd15b23214133c0ab042e2ad413387d3015e02b452c80ab125e24d449d94bd0c6a2b421fec05f00c2020c042808700ba090c4a18c5f10b602ac09c878f2a6a207a121c7d31582090c57343c3885253ea09acad10af22b02055c13517b62b1410b8ab5015602c432289c715aa1fa4a4b84c30a1a1f6c64b413597b62b143228083010a017c043805d00c22b7c1e18ad102722ae41fe8add026a2ba42548abd114e10ac56048a782722ae41e18ad107fa2b7409a8ae909522af41a988a715921c0c5ed8ac50f9202c405587d30a1a130c73b838287fb2f6c56287c90fa6229c56483c315a202bc05691f307fa216c5748703126a296673c8ac0914f2f6c56286390c06085c55a80ab010e0214041806100ba02c402f88a712861f54886850d09861ecc3f78add14b2317a453cbdb158a18e430180ab0162229c6948d210a1934a610b8ab509861334a4b8ad89a431f243ed8ad9192f320456e43c397b62b1432583c315aa02c4056873d0d522b9e46d8ae487872f6c1e14635959218d45734bdb97b6212e4258ad911063216574813582722ae43e981351581317e3e791f297b7085c55a884b15b21fd43d74aed81e6338a539c1f90ebd212e560884b15a215e64be8d6b015a02c4320857892fb04e44be8ab8826b10dc09a484b958204e455c884b15d225f621b859a90972b04425885915ca16664a38c2b095325042cc8ebf10fe12a242cc13915721f4c05780ad08f63ee42148437157a2ba44a08ebf10b1212e56087d315ba212c4be824315c925f63e18139157202bc058859b085610dc55e8ae9127622ac42d895e90972b743e18ac102722ae405780b10b3610a421b8ae91156216c425893491631b3c5728ad10d361ce2425c6cf2001166e3e9813487fb02bc05887c907f9101e024808082731f4c05780ad1582101c23d84290b36085c55a80ab015a0e441cc83c50271166e425859b15b9212e041808500be021c02e8061042e2ad41348adf048a2b043e9840704862b9453988df11b6250ca6f885b07860a9e40385d1054d166e041808500be021c02e8061042e2ad41348adf15821f4c203824315ca29cc3e188b11095101e203897d14e62b043e98217156a045c2cd909f0e0200647038429026929ce10b8ab515a229cc314864f0c9618d45588ac5159227de1e289f694e72b043e98217156a02bc05580ad1d7629cc564847b08525084576413981e604e2576d34915612b9e75d8a738da21b6c6b549c7815602c425587d50a1d25f63248ab0916347cc42d8217156a02ac058885d15b209a43db8d0909861fd42868ac4914f085c55a87b90fd24432425c8b515d10f0e56287d507851f4e1d98ac0880f18bc56443fd90ba22aa143c54b0031085e041808500be021c02e8061042e2b7c1fe8ae10f960a1c5728ac1077a236c20389428af31a6439e43fd850e0ce646b8ae4866b039c84442f184862b02143cac1075e090e20894fe847f1a5c48a421787fa2b940578087010a020c030805d0162017c10b8add047e43e44a1423f842e2b7419a88d915c21f7411f824506721eba11fc0af01560edc7fc42178486085c19a827b010e0214041806100ba017c11f8871107a1e346928bdb0a222872121c05f00c2020c042808700ba1b5c11fc943047e091411780af01560a1c1d78ac0847f0cd4640421784f6021c042808300c2017402f8a930af2250c11f8243042e0bc43e98c8515b91f4e1fe8ae5066a02bc05888290fa61ebc42d88a68af309ec549857915ba1b5e41e8c848af3087c2bc88d915c115e61db87dd215d0ff685283fd09f7235c57043fd876e0ff456e87d3080f1db48f643fd91ae2b843eb8ac1077a0cd405780ab1b160a321f1c871107e0dce40f88c507fa0c3c1a24335810e0214041806100ba017c3dc833512860dccb768ae0878712ac77c43738f721fac3f888d715ba2b1457288290956335219cc85b23e50cd619a87e315ba1f9457087b9015e02ac1db828d048a29648f943358fce2b143f287b909862b8432280ab01621432181c91d1236071c181833517be2b345328ac8866b2a445328a8c86071bb43748b76854b4ef419a425191621f3c5db4249a35e0924686859109ad08360668b4e8237083408d857916c6235c5de84110cbe0944425420d91b2046c067857911ae0a945db8913041a2c1c32a924d17090a965de8ba910521b5a106c57902362524106425180de1fcc152418f8ca6355a001c02d12f6283c6bf82212082038446a8003224503360778a73019a2eec0c78407069a)))) (q (q (ReplayFast.packedGroup 6 0x7d401f803b00820a8454a850d1ffa34343d185ab15422a6442d883d0ff6230a150c217151a0a5408b8657213e1e043678019199e381a146c217151a0a54150828d1532427c36782c085430a5410b8a8d0cb609044fb8a788483088c12083bd1509088e11186411529088e14a8217151a18a411182a1205a0b060fa891b10b6217455085d10ff2493a150c6451511088e01f804104450a36020803f1d9509063e581f5007e00ec020828d048234343d1832515422a6442d883d118a23243fc8a890b56143214aca750c920ee413bc03b007a487a0fac277155a025454881f5154a00fc0208a851d962a6446d935d155109de48b81f5154a085c546803f144601041208aa1052a1ef454c88db155203345408a85129a104413b87270f4a2a4442d86f91a310a560fa8aa50482010401f8a231a1a5bc454c88db15522a1413bc0170f520ecc6b68bf317fe5c2a120c03f00821f0c37b41f591b22a641208aad04ee07d4550427791ae25245548a8523a62a52120c8d9153224dc0af893d15522a549548aa0842f085c54885e3007a01041208aa50c2a099e37286d10236057c54a4217842e090e5528241807a010472b42239d962a6210bc78f00dd07d691381f483ef180c3168fda83eb235c55441c989063f320c4c62f1651060e00b8de50206427448f871906f6480a0c0ce1b08ce0c847a8416d8c5e19145b240b988b60fbc15f83f102de02040b08f57126202e4482845b1dfe05e40b78bfd103a24c449d893710e6216c0e481d11e22025405080a311b62f24069816d0afa12642ec8c7f098638b428c85170f2e05447b1879b0ec22e245bd8b9512161bf20b6cbc90aa611fc04a849b092612c47de8c2f0f2e060c2fe85f92c2205b4a578b9682db005c0158dd7284a05ec3b0877d05ba081430340b988b60fc41f781611dfe05e40b78bfd103a3d5c498893b126e21cc15f808103a2025405080a317662e3c5cd890502da124c2588fbd16e202e45c0416d8bba2e6c2be84990bb231fc2618b811786284a0b0c2c7057e05e40b78545010104361cc8393078a4dc2058d3d5155d02be71b8afc810b29a45c140838c1633aa02fc0ef138101660588b3680871fcc0218d250f5a221402c88bb0caa197404140598fe6010c3d6885b115200d4042811a8087235c01a88a911b2046c3f9804300b202bc640824500be0bcc80d810d1c122bcc5a981891be904365948aef02c22caa057c11b1032017c17980ae80bf270461b80ef2b6101660218edb0fe613bc2788ee50032016402f80830e0a19545e891e50396098c2b988e528d9020e454803511ae206446c80831212021c647408385e6395488d818111f5017e76d80191152235c01a87f310e2320413191e517a2017c179870f193a57b42318c330f121b3202fc8d723ca2f444388ee51212323c02f862111c6020c0b68fa71eaa4552041cf2d01e201f42e98fc71185017e46b90d103aa3cb45df82768087130c45480351db61fcc1e58043021a1ebc122826300be244c0418fd728f2197480481150c4207540e78f2d02ae03ac14a8fa703ee4f52041c8d70236404c041813516a61dac5ab413581de35b44e082f31f11017e46b811b1032017c46b88d9015e0bcc4e080ef16c22cdc1ce8ec4815f02bc5c88b61166e4a1c5c1405f80be51e2086c11b10b621c4442801900be0212057c08703122fd46d440879fce23da042c2c105e6512a041d5930e25017e46b865d022a23c45e8894e80870f2c3f9805509c6139c02188710f56330a021c055079619943f98edb0542551478f88d711b200d43d78263021a3c4c0aa81f503f22efc4a78fa71eaa109440f804304324e6a01acedb0fe602540af88830f5a1ebc2618263010a021c01a83cb010602bc46c813500be04e65438241103d04d604a815f1212518c8098b83179a4602057c035024e1fcc44183cb010627f40438edb0f5e098c042815f012a236466f88e3015e04d45b98b83173a2e443fe904a826b404c04a890919d6245c63c80951212220c3d684c30c161b3c7ff8f111052116c00c82611ad220941f6813501b23abc7964135946a2afca5640b19c6e2cba057c0550542017caa28a871dd9020e49e8cde806b1fcc44180871db624cc3d78085048a02bc01a8b831e2a2cda01ac0af0fe6220c49987af048a3b6c0428095006a2ddc78a8b2a806b02bc0af87f3110624cc76d8085006a34bc5928b2d16521a6c0f686370e6d00d605787f311063b6c3d78085048a00d478a8b52806b057c04a8083015e0e9c0af87f31db6021434d8a5129fa300c3678f111eee10a45bf803516ca0a8422d914f138102be0af87f311061eb42618edb010a025457b8afb15f21b44a7e8f38810f1eb46658810810b220c1ec959f11c632fa041cb5711ae2e744848d6c80c30f64a62405f80aa088a02ec6b11fb900a600b80290076304a00bc01715c204e402e806f159901760578ae50d3e01741788df5159101760578ae50106021402f808700ba018409c8adf002e2b8410b8ab5156202c4574813515a2244c1338adc8163005c570813900de2b341788ac90162057c12142f1802e2b8419c84fb07360bc227dc01715c204e40378acd09f62b4434c8ac111ae35b457244fb89f6005c5708083010a017c043805d00c204e456f815f128a25245748ae515ba2364913894289f7) (ReplayFast.packedGroup 6 0x117622e84a0956f13cc8fd4ab59aaa21f486b801885a30f9416883de9563408458b4aaf90ba4ef44524aad8456105c52a463d95fe18f45be4aa997762ea4a6f8bb0954b2184b144aa3a5e63684a2e4aa1a8b60db254ec24311a92a665cd8b812c861b4404a8b8e952b3c2437b8d0e9523422c3084a8d971635d45b3453f8a7e266a544cc3506f52a1e0f28108950b36945be4a818a2e0ed253ec4f30769060e6d482948077292c4b08b82802f00ec0c140038076005c001440b8076005c2054a7b802e2f821c5c017071529e600b918494eb00ec00b8d5a8a57005c01d852a87d7005c01d83ea81ab00ec00b80d4828700ec00b8142853b00ec00b829c901b00ec00b880c81f700ec00b80fa80eb005c03a4a698076005c9ac4533802e00ec29944058076005c2024a61802e00ec84a4a598076005c551441b802e106a251c0170076128a3e8c01700761f424e7c03b002e273a336c017007619b2528c017007640420b5c03b002e05aa1ffc01707fd036e01d801701b528c600b8a30949b00ec00b95d4948b005c01d8a4491db00ec00b88ec943700ec00b8a1a945f005c01d8e9a84bf00ec00b825e8aaf00ec00b85569447005c01d8e04834f005c01d81a69427005c01d8a608f77005c01d87ba90af00ec00b8856941b00ec00b9270837b00ec00b81bc83d3005c01d81e89417005c6c24039802e00e2260c03b002e13024fec03b002e3b824ddc03b137527de01d801717a50e9600b803b07491b7600b803b0db90cf601d80170679271e01d90e29313005ca744981802e432a4bfc03b1b6125f601d80172b9925ee01d80172c7525e601d8ff292ef005c6074969802e40ca4b3c01728ed0a3e00b828e92cb005cb154961802e00ecacc495d8076005c8b0448b8076122a3a1c01700761d0a4abc01725c10a4600b803b0521255601d801714f5253e01d80172bed251601d8017141524de00b803b131124ce01d80172bc1242e00b803b2039113e01d8017089d239600b803b1acd1dbe00b803b0edd238e01d929a9177005c64348b1802e5052453c017007648f242cc0172865213e01d80172131212e00b803b2839206601d95129023005c01d8f028ffb00ec00b8fd08fab00ec81c47d3807633723dfc017007649ea3d5c03b255d1e9601d8017145d01e600b803b00f11e2601d8a4c8ed7005c55b4713802e472237bc01717a91b3600b92288ccb00ec86a46558076410231bc01720a918d601d8c4287af005c01d83d68c63005c01d90348c2b00ec00b90868c1b00ec00b8aea8c0f005c01d90068bb300ec57145d38076461a2cdc03b002e3fea2bcc03b002e44fa2b9c03b12c9004601d80108a7f00ec4b045258076366a28cc03b12b9145e01d89568a0300ec00b8bde89f700ec00b8e6a89e7005c01d897e897b00ec00b8968896300ec00b8978812700ec00b809288c7005c4b34441802e25ea036c01700d9109600b8976876f005c60843b5802e35fa1d3c0170a7d0dee01d89548673005c5f142f196ae2afc5a942c19226051214acb591ada2e9a146cb1919422eba13bc8c929220d12133c8730979090eb078b4a80371fd400d42419ca213ca10bc01700760d4c5fb8f950882402c96793330b263fec04980c5137a28320fbc65b0c3d07d64f284d8808300ec38c8980807f177434c907e807b1c043828018807707dc5528295007629e410b8aad03ee2a940fa8a9d007e00f4133843f150a29f421b92988077010453a82430075010612081f7154a1f8454487dd154207d454e803d008236e4627426783ee375c552424383ee0edc552424183ee2a946eb81f7154a0edc1208a7d23ea00ec53a8a8511b62aa48e9935d152a4d1c548403b83ee2a9401d803d0c92487a10bc24314f2085c54681f7154a07d454e83b706b2213a121c243152a0254548869903ee2a9410b8a8d0bba07d454e8e0f14ea10fc53e83a3109d090e10b8a8d03ee2a940fa8a9d0076010438191d51512191412187b90fd2439c54c4243842e2a340fa8a9d0e06475454481f7154a099c53a83b90485099e32b8061111e4c7a121c1f7154a191413b42238fea13a432d83e8842f090c0fbc03d0082085c54681f7152a176c315822283ef085c546815f155a07d454e81f7151200fc01e80410bb63f6c30a86310dca29d454882f3150a2a047048a7d1152149400441f7842e07dc54642238c1a38441338d9d1559085e0fa8a9d008629e40fa8a9d1b7e2a2446c8a990fb2085c53a83b523e9085e0fa8a9d042e00fc01e861d0cba29f41a5822314f20e7c1c242238fe62f9a10bc8d711c62aa40fa8a9d04462a84542821715220a3453c8ea119390a3646c8a9903ea2a743f582c10fb20a32160ca8511b22a6401f803b29c1085e10b8d3d15290a362808a8884472aa446c8a991052085c9938a94842f25244a28aa115522a1446c8bf5153107d611181f5042e2a34160828d15321efc3e08a8914f2330478f87f7109d0b0611196f10ec24502150c92f125a4d141ec428d91b2088e5528a8507662a9410b8a8d04462ab40fa82410fbe29f2120c03f0481088e1118a7d074600fc1118a7d048300f46cf42238542085c5468295051a2a5411184290482508453c428d8e02427a111c28d15121f24111803f00823ff46868ca715422a648cb8a9085430a841208a7885430a3454487c90446)) (q (ReplayFast.packedGroup 6 0x2e9c0c781a10bba29840d588a9175e1e04689834d169a4a5c29041ab845a021422f8bbd13a606ac3868bae94c302141168dbf045a117c46c8ba72d362ed458f8085031e06842ee8a67175e48ac9e18dd106d2129423388ed16c1021604282f308be55b4495c04300dd1ffe26180b19e1a246a042c45f177a02140588b828fb344f42fa88ec81632d8422f81a1177a08b446c8d3b206e299448f8b37169a216c6558429258e1fc478690d709c602c449583cd0c3b05e41f845e5895a1a746e9439f836a1c64280422d873e29841e488d9174e2a0402d969b045a179432e8117203e2f5c81783952a8a433a2f2c7ff16e6117c5de8b83010a18b453f9181175e130c740422d91b22e9c5b98b1f0fb20e7c530845f0ffe06842ee8c0d14ce2ed42f2861d170618b41b4877d24ee08b43b2890188ce17f22f2ca6108be2dcc3ff81a10bca198c1cf83c9177a2ebc29e890095030e7c53083c908be1ffc0d08b73177a22a45d78a810bca14f4331890192022e0a540ca610ffe0e7c5b9845f12262e746968a7f0e3e2e0a530c45f0ffe06842ee88d9181a2dcc582864701111ffe46c8ba7073e34ac58f82f32a9227022f2c7ff17690e7e530839f00862c7a1cfca6108be2ef459b88d9174e299c54082f303422d844e9839f176a0ccc69d91cd0bca1bac374840d081e14041b483b6873f1fac6408245073e0d2c22f92c917792a0682689c0911322240f84a61966e117c03781a10bba23645d3925d175d23f667888fc94a3238c3be48fd89e6429a444c4b1134521fe2de806d13e91fce5b0845f0fe62ef23ffcb9d121234b470b418f831e01ba3f9c2f327fa270222fcdb7006a1fcc3ff888308be212604a88830f5e1eb427384e30ade087618b821c8fff1fcc3f88db6815724f43f580aa8fe72dcc0af8b9d0c7e025448488d91be51f960218fe08ae700144e044e18e6211f209ecac9173104ce09e813311b23ffa099c13d02663f0c49e82f111e62fd427a446781c203a4540413d85e6017a099c6cf08ce351c7e184e108ce04cc3678d471f8634dc7f0413385e2119c3678d4702363f0c0998d2f073a01bc6408245027912d62b9884888cf119c25a82f11ae22702233c2f30d9e119a25ac4b523262e6225acac91052586c36d86d1023602542e1446791123f0a099c7e508ce046c25a8ac9026620a446c950082672b2408d86db1f861ee417886cf15ba04cc3f987f1162236f45b244b588ce3f0c3f5806e88cf1b3c6a382f10fca29844e080950b861a6c36886cf159223f44148fff15aa1ffc23384b48fcb0bc43678a510fca2b74498892d08b621fc5624add85e63f0a3f2c8f317321f9453088d9236129863678889926224b422d888915891f963f28bf51729294636789c114a23f0c09987f31fc1294617889c108021b3c04a85c314a25954b31867507be119c70a4a51812a1ee436787eb0fe61f945cc8b151ffe0ccc6e58ef69313331c4c44a039c92225c6bc48df96ba0ea4599485395f22d041dc8d8e89d713ac7784837819a004a344c98f09f50aa615482e9055519b644f8d6d14c22fca296cbf9113e176c3178ccd1ada069c5f9843914c104fe09f82c1171e174433083c500aa201c7af942717b2055429b81f901b2126c00c84e510a62dda09fc2c1171e03cc08b8b770f2e18bc09f8b13100e36647af413f85822e3c5bb862f0f2e03cc2e886610cda2e246f286110ff21b3c261852d0a6a126c09f8e5c8cdb1e5c5bb80f305822e3c3eb8a4f112613f40938e570986269c30786cf16aa0ef43448941128e2e4c5c896c917f2275444f866d12661094472891d12de01448e146898ba219843ae8755027e1a5c725849b29a1170e7f181a102be23cc4848b550b862e3446c90f71711170e3448b1316aa23645c4822f11ae2e440d0893d10e624bc50189c108ae09de0958b2a8343068408d86891626237c527904917222d5479983af0edd068641b8b8702361a2446c8b8911ae2e442e18b5514a22fd45c6894917e6209c0d0845508a63aa400c85c92bae09da0d0c8d71722046c5aa8689162623645c48837170e2fd45c6894917e6209c2e18a5103422b7c5c58145219a2d9a0d0c2eb20e6109c0d08e308b87235c5c8811b14a220dc5c38add12921a2446b8b9116aa2fcc41385c308aa114c75480190b9213dc13b45c392923bfc1f783f1057e0b142e18adf04ea0e640e88ea9198a006256fc7eb18a52b7646b8b9111b22e245c68bf516a929465aa86891626293c5958c0714a12b664318500906f1c9446b88059722169e48485a68d13235c56c86891212057c08d8b9111b22e245279227171a20144a4883716ee322c4788b55078e2b7241bc6891212057c08d8b9111b22e249138b8d1292244c3c7860315be2d9c41b88271cd92b7e344890902be046c5c888d91712489c5c6891326262be256ec96116552b660218b8a8d13235c5c885a79ada2d520ecca932185075622b892f0b4e1a2488381d903aa37da233cacf1a8e119a56ac7e515aa398a384c92f0e12207256ac3471bd5119e768892d08ce24c2568c83d0ff620742ca88c28e370294050871a959b13ec4d8825888cf119c444845c95832b0429d4467a8de119a564d02916fd2b1638d80192b1e24c2560c9b70a012afe42d903e957b024c4e28336871b0e347964ab99e8a288a250c4c31015) (q (ReplayFast.packedGroup 6 0x10441b088d510d6082c2578233193606b68f5813683531b5c4388a1c834b319419684130872222423e4197849e4a620c7cf19077a0ccc0d287dd032e31b435488f312121a5c0c7918b247e37641da83b70b5623d44cf89f308fa077c0dc81f1035a246c5f4869f0c9206a42c185b123022d9c5bb87030ca61d5a0d4c1a909e506b64f987890b0a06a618381570b79069620a9652831f1f741de8197066631b40c781b9082211f20cbc82f11fd063e18584290d3e063c27994130769063e47989090b26217c431859129c62fa49008f110e062dda0afc3b7069105660f8847c82af0f04838414591160f6209ac093138902be2e880ae81df1ef49f7934b18b102be4a386610ebe077c0fd8ce9119224541928fb2815b06d48ad84f2810f09842df406f86623e8202fc0bd0705016603f8c08806b016401a805f0cc6021c0568949015e01bc3f588f1079204d43d787ad01de0c5c2cb8497104904d6056887100dd03be3d787ad04e6008c2cb406f806a016446c805f010e016c05680af1292198c479815f023601bc2e180ef079223c409981351d5202942e481391eaa07ec0ac81ad0ebd04e640f90eb119104d60998723003204d40fd88771eaa4d14b56881e826b0564a24875d1b2206b460d413383f2044c0ab40af806a021c02f88d902be046c057806f0b8604cc08b80ee826702bc03785c3006a017c21080870cc623640af811b0c421c042eb80ef8d3e1774479828d02720a52057c03500be1084056894900b2021c02d866311e61fac6aa887d118233d400c87af008a2f9477e86210e8e209c0a88bbf097d02b602f8a29010e00d446c815f023602bc4ad408791b224ac2e1869f00be00d448980871451017e46c805900be24ac2e185dd0d3e02b457e96851ae502b602f80ad1256170c34f85dd00b24d7407784ab16a103be0998b50815b02b402f892b0b861a7c2ee8059034a17fa056c0e700be24ac2e1935d15e5017e05680ef00bd04ce32385f881df02b417989c100de00d40af811b2bd64b5cb26882712921fac0cb40ad91b22c5c01a815f0f52236452b811b16b24d746b68bf30b861ac417989c12b7e0d348b8915914f1017e2e1869f00b235b478e405991b2017c01a88f300b202b417985c30d3e3f4c057c2f30b861a7c04340ad85e6197c16085d1129202b43aa875d03fa3644ad381a9039a4d52056c65f0582252440188f1015a0bcc0af87231eae073c1e68e0b248d02b62e880a303fa3dac8d38fba80b30bcc2e180ad006a36fc05785dd26ba01645ad40af929233040a240ad806a197c6dd82f30b861a7c479803502be046c6b68dcc815700bc01585fe810b14ec90e40839d7e3e341ec8924808718ac8c090931596060a01ac13511b203bc01a804316b602542e185dd00b32d6492e8b24806b00d40778043031e00d446c80ab026606fc0778043012a170c04280ad0106144a01ac8d9006a06fc055813301de021435488f30fd61fc42898a2700b249b435480ae806b00d402140ab808600d402180ef037e36fc05580850d5223647f68a251c6e0a8a0dfc043037e1fc4077818e837f06fc02180950b86021446c822d026609e4514808311c237aa13cc93d1961020e2ee86a90106130c8f0422d837e010c04a865d1a06488403088e1111e12ec7eb856e837f010c04a81bf0cba0184052888f063a0c64a4a856e837f06fc46c8043012a170c2ee80850d5204cc116893d124e238451487ad0986020a116c043006a06fc809813301de010c04286a900b608b447488e72a8a4f1c0ef8736845b0d1c73141bf81de010c3f8818e8107404c47980828343115c4948ac681df03bc02181a1037e0756a4f83d8837f010c07781a1035706fc0d58934837f22344478729003106ae22e84f1071e189a0d0c0850d52010c07781a1012a170c39388f309ea4aa446c953e834323dc4138478830718ac8c08cc91b06412a077c8d90306010c07780430ab627020c1c085026a3fb2077c93d03aa2b3a021c04306ee021408d86a901de270417985c30bba1b548e9891f12361c6433c867d037e16344e7404391b2010a058c0bf0316059a021c043010a1aa405885c30306046c04286d51f2a270448f84290bba1aa433e88fb02b633820c1cb271d722cba058c2f313821f94037404391b2010c058811b00de170c479828d0306177409cc7270ec210447838b2481631fc477287f10086046c099857305e602c427384e312364b1c42d87af0ade0b1413940438086021408d805f05e6170c36a88d9258e046c36a891b10b620240d083cb00aa04e413c41a18bba1aa48e98f7c831f00d44244085826a2d5a002c45f045a02140c78005058205146df88a9203500160c781a10356010c00241ab831e08b422f86cf22e6543a0d0c18f045a36fcac94005845a06ac22f8bbd173a2d840c7878f0a422e0c0028b4d05e60f1c0d04521810a063c82d822c878f13f43158a650e320eac69d910110ad06ae22f8b9d0fe606844849042831f063c042822d1292197c40188f108be01bc0d085dd11b22e9c5d78761028a0f1c7838b36831f063c5c1806f08be2e746968909034217745de8f8316c234ec59b809919a20f24676418f80de117c5ce8d2d121206842ee8bbd16c240ec69d8b050e3e2cda042c22d08be02140c78b9d1b7e01bc547418f845a021432c845f11b2) (ReplayFast.packedGroup 6 0x130c07987ad0f6e4fac1228e091655109e5aa85bf084e2e445c685c3171e2d543238b7705861b3c90084c30b3e34ec595459f8f6e236c122826917122c4c1178e2a884f245c5aa8b8d0c8e2ddc36790371782247c5fc891b25ba2d04603885d096213cc5c589a30a420b0c77682bf0b862d545c686470e4a293c21387230b3e5a7c30d881d04d21ee43c188271626204c27e8972884f11c44798b550e4a293c7ab83f9084e23e447d81870996282c0f846478a420b0c3678b55007a1c0c5c990370bad18ae4628745118d0c8e1a984011d8a3ee41ee82450645175e7218b408a431b3c21485d70a4211642f9cb55017e2d02293c5c3171e1f5c3de8b130a4e2e2a2ebc91f17250b0e83182c3172516fe2e183b3171d165e2f388d483475bd40d14593806e24da2c6c34b259d15e62e887f91185101e40e8161858a0afc0b080190a82152c20345218e0e2e4c3678cce8983013426684c110d2460c48e438f9ca237141c78a6c8a27118c4d144718b862e3c1d98b54881700f484f4387886a1402179c70712a50a8e9b584fa840f28343bc41bd8b8619045c740c386ee2c4c4b180e1078a50847748b77171621741bd879d2aea030a05fc3d5019a2e441518f3308562e4c59588b5017d030e1028acc817f0d341fd81bd07aa0a8c7998b9308562cac103842d085e10a42e18b8f07660dbc6c48a4f170e030c238833306620bcc58986cf017e24d45bb885b08160e1c2dd85d316ce0ca44294387870e228a205cb870b862e3c3258512870f293c39e8e1d03320e2c4dc40c3970e0d341fd81bd07aa0a8c7998b9308562cac10384290b862e3c1d9847d01861b3c397872b0e6224d442d92e4840f170c5c787dd040e2c4a179c47106660cc41798b12818703345c888db170e0a8c2158b2b085a10bc2e18b8f07660d341fd836f1b1206f45278b89070e417c114823105e6064423885d3115a28c441587731316235489d80c308150bce5c385c3171e293c17282f30a27144c5b342f3a33a0bca289cb870b862e3c5e2864f06522be2151c3fb0b862e3c1d98477069a0dbc0c893511b120f7476e90b0837b0fec1ea85c3171e0ecc0de8b931e6609f66d583d7206d06f65c683d504fa1b3c0de8b870e060a8c5bb427d971a0fec1a683d50b862e3c1d985210af22cac21582a304ee36241b78ec515164d4423a929d04fa02f409485128af3142c0668b908a4303345c88d8d0a162caa1edc8ab114a0b742b083b6840f224c2e18b8f0f86026c5c58c5725fe2be205fc6030d9e2d041fd85c3171e0ecc5c38bc51f8641e436c82a3171a02fc214842b085a2cac2bc893510b6081c23e81ed0e561cc457c92e5247e1f0c04d8b1318ae2e2a103cb41085a170c5c783b307f62e1c1518b8d20f2180c5e2833108e2547c5c68a4f0ba605a631b873c817f170c5c783b3069a0fec1b78d890a124d4423a832b012626f40b480bf1e3505a6258899b069a170c5c78a4f02d2185410383da85472d040668b9107f6170c5c783b3069a224c29086cf0ab6142c74582a316562e2c5c3842b04ee0a34acd86d926a22af423a4573937e0cda2adc5c3171e0ecc5a0834d07f60dbc5c98f330dde11d423b90b103221eac05f913885472d0406682a3172114865a080cd172206f481b8b8717260a8e4a38c2a837b2d0429081bd019a2e4481b82a31725148630185c3171e2d041fd83b3069a224c0668d8906de2e4481b907b17260a8c595842b1d8a2a2c9a88475218a09f494e80bd0a27042419b89c3132106f62e18b8f0e4a0fec595842b06a60ea44498a4f16ee2f1483c8d8906de3b149a88475043e44b4122820504fa4a741928b13066e06f472d89bf0f1e25fc54642a3927230a422e84290b862e3c49c8b4107660fec23a8325107e0a8a285d3871892117227ac5c3171e1f5c3de8b1318a22e2a273c2dd14f112fe3b4851889671ac4ac28565146912668ea8b6688f3170c5c787cf0c5e11e4414906100ba0ea454f8c4507521f3c453834b08c111e635992eb26811186082838308bf071c6f24421999a275453e441595de2c94aaf8b2287971f9c441801b1fca1eb422d826312b10f2643e932e878f1f9c274811f023a12cc7498498878317c484689ce808317c40204349812653021a3d627076d0c763b08d0d0efe2b32179c5d30e750b0625684a511da374423342a39aa23122041c083107e21cc384892c852b3a2c43c8cb10a4e168c22e428d84ae10cc1c042798d3e293c35883b684ef10d409d8476845b170c5c7818f0d661ac452788f311ea20c413c822d076e538c4d782610f8629541b69237069e501c12c879c845b09e43598a4f0d6220c421289a9076e25b44148b890b862e3c0c78b130d521fa413b8a5508c235bc146822d062a0dd42618b67009e17dc285427790522e243f485c3171e1f6c5b38277051b170c5c78a4f295634245bb88830a5a2e4a13cc6b3149e1ac44188425135220a42e18b8f031e0e2c119834f04e726e478b426191320824202422d8be620841b7420988ea06e423e41cf8d661ac452788d5071623e20dfc1bf062a2d520dfc5c3171e192407385fb0d66293c358932b084a26a42fe81bf001e1294119818f16a906fe07386490bf61acc35883b9265610944ec89a9076e267c1da81bf06de48341048516837f192407383b90bf61acc35881e30bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7f497b909307d61b720d3d61101d21ddc51740c38b862e3c5aa800316ee31143178797149e2a7c91c84f3018613ea0d2c0af003e2e442e18b8f16aa000c5bb84290c5e1e5c4498153149e069448a8931104e2e4c60384390876236c5c4809b153e13cc27d8c452472030e114822f01860bba0d2c01f172210a40a981a4815f007c5c8842902a602bc0d2c6c1126210a45c98f531e6502be5bb85c3171e2d5400180af2b0a11ac1fc801f172210a431787971126054c3928915104e24c45c984390876236c5c4809b095612b454f8ab7115902be2148153015e04fe4988b92815f0fe400f8b910d2e24544138b5508d6170c5c78b77000618bc975879711261c9452784390876236c5c4809b153e22b427992ef03fa01d200fcb55082223ec0018b55045a23e2001cb8d00062cac00f818f1725007e5c68003165613d45c48523171602bc23885c316aa1c945c78a4f113e007c2088d6d17e61ac453c82dd034a1f245b3813f12c60dd20d2cbf305b210445ff927d041200dc336401f80062cac2e18b8f015e11c45c684f51712148c5c58b130f96007c5aa927d113e1c9452781a7085210ec13a885b1d52246c8d782870c0618bc2ed89d5213a31ac1108303034a275c29284c1095e34c2143cb77126e047c67e82f484eb000c5958b8d09ea2e24291883d103a3edc721827507320b0c5bb811d023e0a1a161c5c3171e02bc23882c316a9069e2e18b8f015e2d5452781a6803f02bc5aa889f08e22d047998401003d148e41e88710fc6314440581a90b9e33e227ac5c300062cac0a98b8f09ea18bc3248b77213e2be227acb55015e10445c6847100062cac5278d6d11f21acc3588835076a13d49458cbb0caa23541a88a0d054f51442fe40af972211c405741fd8bee4edc4ab41298bf21df41188956815f000c5958b8d128e3cac5c985c3171e054c5aa8a4f025210e421d88db171207f45bb87970c5e427491584fb09e6263c153812705de038408385190c22129490884d329a22d9c5c58697015e399c43e42ef8c5e4bdc9db85fd0ac612941da851906a241d2153c5c3171e18bc5aa8a4f15f2258c6fa924d276e158c25283b501f6038a0fec003165604a446d8b890852170c0a98b8f213e07f408f83990c4e0e4c12284c307a63b2c1348b8a83fb2e340018b2b128e3cac5c981291e66236c5c48153213e258c0188b55087610e421481fd1f1e3faa0fec5c3171e2be43248153149e15fc2e4850103fa19943298ec10bf904a60018b2b171a251c7958b9302a62d54392891d10b604a45bb82a714d206cc41f80bf168248149428e3d0a461b042a09502854f000c595885b171a251c7958b9302a62d5417b927d171620fc62892850272173c2e493d51fd608fe08f862682532e340018b2b128e3cac5c9891d10b6247c5aa812905fe11d441f83f9122a1b0427b855a825304a45aa8b8d00062cac4a38f2b17262fe448e891f11b623945c48b550b862e3c5c6862f25da216c52780ef0c623b2c58982a7288104a62e18b8d00062cac5c789471e562e4c66c8b5517f213ec4d8862f25da176c48e8a4f11b62e24915825d159a03bc318401f88ee23e423a88fb27de09e43d540038696170c5c78b5507522e343928a4f017e2d040018b91128e236c5c484a9172610dc00f8b670c8a20fc255907526a20354094823f0bf1007e5aa80bf168212a45c9843711b62e244a3834b0b862e3c1d4837702a6293c2e8801f19ce4d440798cef16ee1e5c61186610eaa1a5c360890d0a660bbca1f8b12803f17444a381530b862e3c314862f0c92260c3aa8b7715f207ec0fc8911252e1884291801f0535073e5768ce680072d54208834b0b862e3c1d48d6d11f21acc3588dfd024a17bc16e8003039d149e7888b8a8a43217496e84cd1a661e8c3b48acc88f313cc9c9890a8253339c1a583f9288a11dc1b782770aa604a40c8815e884f301c649432391064d0a110c5c3171e2ddc52787970c5e227c210415384422e4c5aa85c3171e054c238864716ee0b0e52787250a59099e25e91bc82a72d542e18b8f07660c8c1338b2b17222d542e18b8f04422e4c0a988930c8e2ddc29082c30d9e293c46d8b890f2e48046f284c301e6149c1cc8245084e2d9c546919f0956167cac296110bfa4934589912d045e4eac66a829d1289109e0a985c30442236c4a386471a2e0b0c2e8883f054e04e2191c5c3171e191c3178b7684cf08845c98d6116a908862df8b910b86054c5c78b5504422cac1d487070a420b0c13384a91681099e21583228443054c0c7c94104cd054e0a9842717261c1c29082c3031e24ec5c880cd0bad063e7688b9282a7109c5c987070b862e3c5aa8b8d0c8e2ddc29086cf149e2cac0a98b670fb618e41108b8b031e2e245fa8b9112765132110d19f099a473c309885f0f75063e5aa86cf0586191c5c6842717261c1c595815316ce2ddc2e18b8f0c720ea43ed919f05ee293c3cb92011bca2a3426184c9020a040c7ce84fb0f6e2c4c28c8245066608841444153884e2cac30d8b910b862e3c5278b8d16aa0ea45c982c311622d043238b770d9e1e5c31792892402379457c84c301e619844af87450e9211e4589818f0bf603640a944798cc22d5423c80551712200429a461b884e2e4c2dfc52105864b02213c42717161b3c6a08b8c8b3f170c5c792011bca) (ReplayFast.packedGroup 6 0x10a422c845b08ae142423a847727de3fac595832b113207942bf8f090c29104e17a85c3171e2d541d987c31722293c209845f10b63dbc0d9847111a20d3c1a8834b280e1e743cd8b2b048a1bdc9cf8b7688e32d542e18b8f017e2d045c894450aa60ecc527836d06070b7483a83b512ce1d84114830288bf2e4417a841308be24d417a85c3171e000c5c38b5507660db416e836f017e2d045c894450aa6293c367847116ee2f1462e912d233a10944b382290a3111c65aa80bf1682107c1ec82c52821117e5aa85c3171e02fc5a083b30f862344469834f06a20d2ca038b2b26861b3c22f8e4307b1117e5aa8003170e170c5c78a4f16ee2f143058d7d03ca1bda209cb55104e104a17acb55104e2e4405f8b4107f20bd41f5442787f22d54209c0bf16820fae77f83f107de02e40b083239ede207217acb55081e10342e18b8f07662e4405f8b41149e10a422b8b2b06964944673828d04aa0bd42b383b512ce1d84181c65511a90bd622c845b1fd615fc22b8b2b00062e1c5aa8a4f05ea0edc28081c503ca364c450873885eb20ac82b42c3971a020e49c8082850f0d4428c427391e6000c2d34071aa3e01c20dec003037a2e1a116cd391ca108863ce87a30ece135a0dfc4ab0c961d843de85bb27ea50941178231045214ac28780db0c6e530a0d2c4b11401068618389ce82a7111c682413f817a1492095d23326860b141ec40c3803e2d54061800303aa1c6c095813f07323adc98d413f84d22c4c122812b0b862e3c238813f171a1f741998289045e415a09fc939196104ae00181a101870c8c2f94061817e2d5200fc8050007170c5c78b5502a6007c05f8b410186000c030934308ae0d64a508d8080c32d5405f8b410186054c0018e13003e069457c865700c1000e061801f02a604fc0d28af90cae000c49a8e911edd000e09f8b2b16aa170c5c783b30006054c00f80bf1682030c5518b911bfa0384095841106962e2c2149261151209cc47d41a596560d2c2e18b8f16aa02fc5a080c3003e054ca028aa3172104fe06185c3171e2d54001801f02a622d45c88411213e2be44b18dad037d030e09f80c3171504fe110801f02a64752061c01f0442194c5c980c30006054c42e8e8f0b862e3c0a9801f000604fc5958221172633bc84f8af90c9223440d28c92844308b40018b550b862e3c5278b6704f20882116c5c3171e2d5400183b31ada08b45f942798c8a0ecc033840f20ea03a41ba88d3069e0d442fe85fb095612740ca851708fa2694199823284eb2174468834f06a22f0450d879a84432e4452785c3171e1c945aa800301862d9c82b81fd876631140ac41a58b862e3c5aa83b3003e03cc08b8af912c6495497f413f9726170c5c78b5500060ecc527837702860d2c21b9075070603cc09f8427171504fe5c8801f02a6475409f8b6682b3191425580d5021e17f473280e1053a255a09fc5c3171e007c0a98a4f11b618845c48657095603540878af88187007c00181530b862e3c3e187db09322e2a057c77b1af24d2c43f401f815e2e4482b80c316aa170c5c783b3003e000c5bb862f25da02bc3cb8725149e31144ab922b0a65030e0618b2b16aa170c5c783b3003e000c5bb862f25da1e5c4498a4f00d64bbc09f8b8901360da441584ad24562c4c451852b021e50942fe885b17160384684829d0fea2d9a09fc0af1fed030e5aa85c3171e0ecc00f800316ee18bc97680af17221c9467385050696040c9a880c3027e18140ac899e827f170c5c78b55000602bc5c880c316ee0ecc00f834b26a2339c08193630c5e4bb4b1e813f17264be4280815991b6224c2e18b8f149e2e2404d882b094504fe2e18b8f16aa000c5bb83b30c5e030c977801f19ce040c9b192ed015e2e443cb8893122e236c5c4809b10560a4454f8a231145030e2e18b8f16aa000c5bb83b3003e0d2c9a88ce7020614149b1862f25da02bc5c887971126054c3928a4f076e267c0f8847b2c7a257497c9101172624ec46d8b8901362a547318b8a815f007c2e18b8f16ee18bc3cb8b5500061c94527847125da49840578b2b19ce12cc0df8d1b0a261812057c0af0006007c2388b5516ee49845c98bf917820882057c003003e11c45aa85c3171e2ddc317926125da1e5c0a98725149e03345a093431ede06cc25981bf02be346a00fc00316aa02bc5c8801f17ea2e2200fc01f0006224c2e180af12962e3c214815301861f0c29340c38eda170c5c78b7716aa000c00f84710252224c057894b172218bc3cb81530e4a03340618b41012210cc195830b060e2cac45588a526864bbc11688832b0a2e2c63587a309fe12bc79185bc8253070c22f40c3815e2e445aa8d6d015e2e44001801f1126170c4a580cd122e2e3c5aa8b7708e218bc3cb8725149e08b43588a9f0a0213cc4fb8349133a3de4359895d04f2104c0ac40af91b62d5400f893b172610ec21c843711e6170c5c7800316ee11c431787970e4a293c5c480af188a20ac0d383b712ae26342808df521263e1a057c01f12762e4c5aa843b0872301c2e18b8f00062ddc23884290c5e1e5c4498a4f1712026c6228a9f01861404975846b076e4bbc456401f88e210a40a9813f034a02bc00f8b910b862e3c5aa800316ee10a4317879711261c945278c07087210ec79988db288a2e2404d8553188a030c94581a70252)) (q (ReplayFast.packedGroup 6 0x178c5c18b3f16a6100447d867707bd075e002863b0346295c1678b4516f61b8c1a9898883471d8400288d5153a30c450b835306fa39a459e418591aa279c6ba8a1682d721cc9ab40838f1e0d2c4c48a8511a90086010894110e6020caef855e810700844a08c28804321cc41e881d0a7202540018917112611c40108185010631e4484816b034624d20b5c0951212245c63c8bc50006115c6ae816b179a19e20d1c6cf0cf106160d187f9030a11c4010845f107a21cc04a88db002624d448495df0432391c3c683eb1705068e439883d103a00848a584710a72117c44994d312722f1404a8003122e242463c81a3179a17e4017816a830b21cc41e881d0a721b3c46d81a2804321cc41e881d0a72117c15089390042061418c89350d9e068e04a8003121246aa0c2c873107a117c40e8185061e02541ec8219126a068c24a80190f1a075c3f19030834721cc49a883d08be20740c2859d0a52045c313418598821234162801907b21192010c83d10e60a8449c881d08be025401089352bbe061422b845b07da0f9c00c82010a9616742a086270d8a068c9fd81b0830b21cc0108935085220f41508939012a24243354021907a21cc1508939103a117c04a871707b21c544948201058a0a1415c831709021fe446386c50ad215440408423004206140d84481a296231c3fd800507a6004c1c889091c8e3952238c00510e611c45af883d0542001449c8bb9012a3eaa238c873107a207429c88db08e10c3e3fc80950cb60c3c2b4859527aa12548fc8a930f190c3e32d88c7061e0b841a280550a6a14dc272849488e3001404a80031702178c54c8bb91f7e19e2232c54b0b3a22f4313445f907a2aaa22cc0e7007d07660ec878c821b044c0864427800a2372203c407103d0bce002892f05e624d2209c0051bd60bcc78843eb893656121cec6d5006b1a6470b400591ae00d4002438d812a000a0eacf7b16b106ae0ea81aa85fb4bd423d8cd9036a222217ac69916ad0ad60818634837b456c1cf4163869a058c1ef411b92ba0e7423e963d081a29f2064c9c11695030608d8bba81373ca4411881f03a616840a4406187664b4a00fc735201e2f741da4003803e170c5c78b550766018404d8003170e1e2c0608b8b00e649f428089b520ae1d8406481bd069e08a410a942d056906f604d85c3171e2d540648a4f00062e1c3c580c1171649f482b87611d961ef40398501037a0bd446a83510a4a120415342f5949e1992161c6f706a2165a064c5c3171e03045c590570f7a000c5c38b5501361e2c93e807309f6263c0de88f3149e032448f8d3b123635043cc82f505862b345bb87bf225d0bd63de876107660d3c01882291c6650b48ce877d0aca25a2064c5c3171e03045c590570f7a2d541d98cbb00062e1c04d86db122e3f0c2e18b8f01822e2c82b87bd0ec22d543c5927d00e613ec4d8850109e60ecc527810b0586142448e83b50f3218c45ee825905fa0d2c673908b0192166a161c24516aa170c0018b87013603045c5927d00e61e2c2148c07086e2b341cc839104f64aaa085c7bd0ec20ecca1680ef04620d4448c877d0a4a120468740c1a0ae026c48b800302163f0c5bb8b55018210dc21c85c3171e2e1c3c583b3149e37943cb909d245613cc27d82ef131e0384139c0e7020d042e04d80c1180e01845a08429037a23cc2e18b8f16aa0ecc0018b87149e042c57c811728420e6458990c1048a2d9c0a586cf11b62e241178e2b045e486456984ab0835042e301809b16aa030421b8439037a000c5c3878b149e07b4679850109f6263c75e82732126042a071c40f01c6507c08542739d7a18dc085840d283d03060018b87013601845a08cd1123e2ddc36780c11656052c57c8b5500062e1c2e182068297045c817862709de526c80f839908ca052c1c68179216d081e0938ebd01e60272060c5c30136000c5c38b55123e1b3c6688b7719ce03cc04e809b0b862e3c5aa83b300062e1c1a593510b1a334448e8cd90a121e2c52781270b36002c30a405f8182017a0e1ccd906a6085c005859a81871d8c26e40bf919e4afa04dcb9304e62e440e18b8b0586170c5c78b5500062e1c05f8b4101862cac1a583eb171a293c3b6809b076641d4622820719760bd432a8a3087d7000c0414207876641d43e78c4519760bd446785e1040d0bd665d864111aa3f7c53a876310d62402161c27320a1070e1398b9116aa170c5c78003170e02fc5a083b31726293c1618083171a1f0c55281c30852115c2848b2b0696339c928935108b21f0c06480ff11aa174c3ca88a28387000c5c98b550b862e3c05f8b4104e62e440418b8d0f860b0c17a81c3081e109c4228b890ec21dec1b088d50bc20a420e1c41300062d542e18b8f170e02fc5a08083171a1f0c1d98aa5149e0fac469834f06a20d2c595934302561b3c5bb8bc50c16183c37b81e5038611da1f5c5c3171e000c5aa83b3017e2d040418b8d0f860dbc1f580e108b30a4482b43eb96aa02fc5a0818717fa0faa209cb55017e2d0405c8f6e85eb000c5c98b550b862e3c5c380bf168209cc5c88083171a1f0c16183b3154a293ca22855305ea216c7b788a3114a06cc2d9895d0a120d241a5907485eb2e4c483892e858709cc5c88b55000602fc5a08b9305862d542e18b8f00062e1c05f8b410766293c3e182f50826) (ReplayFast.packedGroup 6 0x1a5c09784c305c614340258c2d029e185c06982f50d22000a097c3b300e22d445ab8b5d0c961f241728fc904f60ee45218e2f032a04bc0dc809f15e612a428a855e825f16ec0f7899f134225bc02785af0a1e176499d8861068d027e5ab87c916a60bc476f91d122d60b94430885f036e1762038c78f07660ee45798fc909520ca45a982f1013e1414403880100062d745ac8dd116ae290c17a8070813f3f2425483b307722bcc194859f07663f2425483b915e60ca41788b5300aa2d5c04f845d16c6025400182f50df9027e04f8fc90952171c1d983b915e60ca45a9805505e22f141cd80a30bb62d5c8c084c30a62126c76685fd0d2e0bd406c8003029e07fc0ce9268813f16847e484a904ca04bc1d983b915e60ca4178878f0736027c103839288bb35045ae4207895210a422e8455040e58da04fcfc909520ecc1dc8af306522d4c04f8389019a169c22a8b3a8b4f33fc25445a187660ee4579839b09523f241ca83290b3f2f1407982f11bc62d4a154c7f5195e0aa44758ce483b7076c2d1812e8a2b3f242548265022e189ca5e85152c6e329c00145998d2a000a04fcfc909520ecc04f859598a22d6a04fc09f09520ecc1dc8af302262d5c050839b2c6e176c46d8b590ec220440018ff50b2a2cea2cbc7c9099a473c8ed886710d21a222cac83f26fe00642c8c455072515bead18002855309a45f782a926123ba22b4d09f007a09942af438987120df22afc117078a0e522adc7c30f39081eb2b956f124105d60ba8bb4800b00141034557800a2fb22a5c005155115060028a9882e300140b84243800a090a04ec005013914ce0028a7a808f0014023452d800a1ab2295c0050ea514a60028668846b001411a4527800a1a2a291c0050f0d147e00292068a2700143e64505800a215227ac0050e39139600294f289bb0014b5c44c1800a2f1a254c0052a8d1266002952a892f0014ab44495800a561a240c0052ab911c60029022889b00142264299800a0a62232c00521710f4e00283d288bf00144a54423800a2c7220cc005173510260028a62880300145af43ed800a25421e7c005079d0fae0028b3487cf00145d943a7800a25321bec00517710d86002895286af00145b84355800a2e02192c00517850c66002866e862f001458142cf800a2eb215cc00517490a860028812845b001440741f7800a2f2a0c9c0050a3d063e3c5871909e5032e33c86810382032a0c2c76111dd05ae002866906523062095c4e503ed021e04387ac8043027c010842680bb001404f805d16bd027e41f8939013e21cc62382a10e11017601080950006224c02e818514862d645b08cb903262d6c3b087bd045a04ac5a9816b11f60d840c78c58825721cc6fc812a845b00143de8761148602540018917164a551c1a588fb11ee106420b8833076a109446a82b10faa09547848d0d0b223d144364193800a027c02e887303261b3c17893431e222c94aa384291b4e0d2c1164193800a02540c28cb916c2290c02e83d510e6000c0c988d30bc617ac5a9905b16a2192c47d83f90832105c779812b0e26209c39b8b252a8e26540b9813b02ce14e433f4193812a061465c80030326209c0b985390cf1064e7798b60831f20cc0c94185813e2d5a02ec021013e02545ab8b5916c22cec65c873f09a219042fc93770bf6017496284a50812155a0b5c5ed16a5027e43989410b3224bc254809f1282063c4398529025a2d6c00280950006027c43989411f6a063c294812d16fa178c5a38b3106a62eb40108ba1175e296c2148401075205ac3838019036607340c288f91cc220d441988d503af1d8c3b289fc830b00145d6863d18fa5a3a0b5c09f10e625040c78529025a2d1c5d78401013e2ebc2d49344825b025473181db0e0e0a0c18c931b1c72125c2b7409f800a21cc4a08fb5031e008404a800302d6369c0eb889310e600840c78941085205ac6d38c2b025a174404f87b90f7a232c5d38b45165e2d6419283a91f71027e44988730042063c4a0842902d6369c615812d0ba23ed404a8003013e28fc5a68b3f16462cec5a285e307521d8473088d506aa0d5c0c288f724be209c41983b51186145c40384d31616422c0cb418582d6369c04f894118562d3404a869f0005027e439894102d6369c6158fb5012a0ae45c1809f03090ae644988730042063c4a0842902d6369c615812d012a000c2f182b90d2e0b3c18b869f0f3d0c5e2e889410cc21d7c3aa81fb0e0e3d54a4842cf812a000c2f18021031e2d647428b2485730ae41a982cf24d50c3e4039422859f0d4c65e8d13174d0ae659b8c4d11f5080640380550cc24f3a096cfb5025906165c18cbd16a504b600280950006245c10081d7025a48c415c8c7903090ae63c788d1150a1d8452b8b6b0c7208666338988830b08640c289e71679086650b88d4830b18e42668a90825b00140968127165e2cd45928c4d1e9a2f3c5918b2716521d8423b84cd0bda06147348ecb03760d6c371929d1301080600280950006080459b8b3514762f3c4064201812a000c10083a916762d645a983530345080600280950006075e1218b81174a068e2f18d12825b1fdc00282010c76068c0eb8b2f166a28ec5928c4d16462bbc5938761246211dc26681850bda39a40dd812d1d961344371835b063a36cc1d341a39652068c5bd420191a6))) (q (q (ReplayFast.packedGroup 6 0x519c6a641ff8b06178c26c89df13ca26dc4c981072242401433d41c98aba079439987310a02072433c413389ae277c4f2852504a612f207ec2830791009e1378026818b161497780fd126d017645285611155012e02084a91f920ee45798133008212a47e4804b16b60ee4579805d0c0607fc5a8880700aa19842e893cf15e60a5c2ce85a50c0604642ed80c4867707ec2a38756818b2bcc33080c50c2203cc5ec81fb1f4d07fe02083b915e60174254846500962d6c7e480c50c721f24449872500422d8c0ff88cf006e1dfc23c829d8dde377c76f41ff8c721f246ba8e6926b607149eb8478818b130c9b98297143e2d4a02ec3b915e6012c5ad84a9008201745a880c5098613349b98b52818b0ee45798fc90952010406281338ad22d4a062c39b008212a41d18fc908ca0ee40258b5b00ba2d4406282f716ba1f0c09993db1cd21b3c0e285ad0a422d8a062cb5d0f862bcc2058b530c7204cc9ed8e6903fe006406286ed18ce281a062c1c515e60a744b5804f0a1a031469987a30ed2091456694a9060e24745b141ff81e607142bf829d12d6013c28680c51a921e8a062c1c50d9e216c42e8861112e2d8c2278981268607fc0629066853b03cc4c284f3020e21841a880c50f4609141808307072e0f9448e8b3b08ae2d8a099c8cf0bc61e6c1c6885d16c501761dc8af31f9212a4025804107360a7402e813308162d4a099c66100aa04cc00c86030676126c1ae81191cae1bcc2fe435d8c06233c1ae452f8a9e137e28880d28677180c2e28b5b0a5e14dc2d284df1f3e20045ac876106760d76469878486772d6c5ac876106762d8c9a18ff516750cee5ad8b591d0e2d7214ec04b16b612a47e4804107722bcc261937316a6134c330805516ba1f0c08c85db053a1d843c9876916b220048fc8535093616ac2fc85fd1146589c2b38130853b2d74254804107722bcc14e84c326e61e1214ec04b16b612a47e4804107722bcc261937302322d4c2ed84d30cc20e6c02a813309fa290c1a8834d069e0d741af8011167617ec2fe89db0936158c257852f19a6172c2e28389288a0064162814883af233c0eb41838da2060a13ac7c504e90196032829c858300bc16042a5854a0cea19ec34b0679003e3e0800e8197234c06541a98fc606a22d7c6db0d0916a643a8ad0880f1234203429592720a522d3c07b1f21168e33886ca8aa319c42a840038d26000a2d0c68f000503b607680028a931524001459f8d7e000a0bbc177000505f60be80028b2b1af4001458d8e1e000a2afc6ff0005153e37d80028a9b1be400145478d76000a298c6b90005145635b80028a231534001450b8e16000a282c54f000513e62a380028047008c277928c83af23440eb41838d32060a14ec5630539023e34f808e851f34fc505424998da0a3a007c00f0491130636e836e89470e8c2c641a9907a06a21edc02d07b5119e95084a288bb00bc51742e7814a37b213cc4c105cd018e031827884db09b41be43ad876631121c5d4b707cd0d9e93782b882d705ac19241578fc2055a098c02b08cd03ee09880fa868f00bc5064313805e25e2095c71502550be6016838a85cb1f9c7c542ab90f628aa154c7e70e410996329929682c30b1c0b042519aba1022112c8df07cd06260c483ea840f0b7463841ff927608920f7c2510181076e45c83e6808f008402341cd9b8e106208cc119080106e617c80c8829f5b84167412fa26a0df205dd637018102a62498510812b0734a3a40719f92108a033cd4b081101762548fc907722bcc020856916a6099402a804b073651a4b1b839108520c4c15585052712000a025c3b915e601047e484a90736012c02e8b50809701543308133009501761cd84a91f920ee4579805d022632ba02ec4a91f9201041cd83b915e60eb427e805d04d2019c59d8ee9112232bca4394ed0d8647fc2768c551ddd019e1ea81811dd1017613480a91676033445a8b60809709a402a82a880833f24254839b07660ee45ab8af300822d6c025805d16a2192c1d682f1075a2d4c1348caf01e6044ca428d430c25017602a88be809712a47e483b30b2a01061d98041009601745a9404b80ce0ecc5ab807116a21f2431991d10096000c4338a6e80bb0ecc1dc8af316ae3f2425494210abe10a428a404b80ce0ecc5ab807116a21f241dc84a906ee133476f863327e6000c46785e7012a1dfcb1b8ddf13010106033804b076601c43c783b915e63f24254839b05c601042d184f900ba2244a1081db0abd017659d80cd16c201745b1893901760f62020c06700960ecc254804116c2142cb1b805d907e3882020c06700960ecc5ab807116a2192c1dc88f3019a2cec02e963700821a5c65c92c71875019e1d98b5700e22d4432587c90f1e0ee457984a907361b3c17881170c4e130c171812f00ce0e2447d83670bf60e544678ea480cf01c43c786cf07660bc425483b915e6045c7e4862705c6012c5ab850b2c6e1b54001883f0a0a1a3461286bd068624147b4404b87662d5c0388b510c961f243c783b915e63f2413d84a916ba16ec04f811700961b3c31384c305c639bc283850d094e013c4b5896d12de27a44d0812f0e7a06ec0f78a5900ce1ea441d412f8d2e0bd4069c68d0005012e25483b307722bcc0388b5116ba027c08b8b570b76192c3e4878f1f920e6c1728e2f03be) (ReplayFast.packedGroup 6 0x5b439286090d771c3c5b24609a7121c020d8c16d10c61c940d886ef0c661aec52b8b4516d62dec5978353206e0ea43048fe88ddf1c2c1d486ee8e172fe459446ef8dde285c99946bb82da2194431863309f626c435d8b3d16ca2c9c1a98daf07523b149bc92ed074a39ca35dc70b07522ca45918a3b0d751c2e279870f00ce1c2c35d8b22836305b442d871116f62cbc9c48e3d0a621b1430d86cf083e32940d88afc8e23216c38881b5036638f4362861b035f153c20f8177035d1bbe3778bea8e2305b4432886310b61c943888b65271238f465686c48e2312a4479870f00ce4bb49c481fc8e1f12ac2798a4b14d21774156870dac2201d2385c0670bb64bb48598a3100be1c2631a8d788c372ff430d47019c7a1b142af854f0dff006416286fd88a63bb237dc38111aa3d94739827b05411b2e2a686c4836307ec0d846c58a620d1427c8505288a020418881771ab10e2e46d83b311e61c943628b490cfe2dbc66c8dab123e2e8c1c586030de61b2c0dd829f853e11da379c6dd1b550e2e5b7864519b236ac5d184ab123e23cc5bf92ed2b0a1bbc1c587610dcf099c36ec2ff0d5d1b16362842908765a6421c8f530dba236c5b78725174612ac37386f30df3246c678858f1c911bce3018725097a27d437986f5926e246a379cba309561c942ee82ad0b82392426193730de3043c58046e78c8a23cc5bf951d26b656145329611096227e435a8553288a1a3404046dd88523d4c36088f310b624647db88db10b62dbc5d184ab2e3a024c1338a0f0ec2509453f93f5104e0b745bf8839055a153433183108d8b1b1446d83b3123a2dbc5d1971d10b61c9447986dd0c061b64365885b05ee21a417f8309007a2eac23a814b07f22c040ab8b1b04d23944a4a801902921154163861c8dbb2dbc5d184ab0c8a23cc5bf867725da5614298838b0ec2247c5d586cf068a14148ff8dc506211b161128b3311b623cc362891d0c062e8c5b7872511e6216c36b86d92e3a1b2a36cc1b3036a153429886ab0b42137c27c817700322ff4af780808daf2e8c5b782ff1e8a4bd446888d307164f12365c4ab0126099c507942501de20e41568a688d8b2dbc5d184ab0c8a2dfca8e935b25da56141c588d10ec21afc48e438b974614b45b78a5f27ea0e2c5ee934b12d11afe2308f4504cd1af61ff81e68c134bb430491e913751aee2558cd917821f6c2ed8bf92c2217f4049850109e628c44de86b9a10635e4899824b91a2451c31a413b87523b141a98333247e2a6c125847b0b620ffc09d85008d6f1b9c0db8de48d5b177437486070d420392355c54d06891a5624e82868d2716f491f46918a020384292436586ca42ca2cec59d299916fe5a39647216240dc0ad85be850f0d3c143468f885a482a105c20b06f60044292833314221014452805d107519c65bf8bab166619c410c41a5834a1bd2244d22b0585003600684890ff91a360bb83f08d170e6413483d28d031a045ab45458a8a2072001c4f90c2e000a0c0c11303011a2622a81dc8d0b0ecc025466d8e0619b2340cb9f08622d0a07bc0f7142519fe5db84311691079e23a847703c2079a264d45516ea2e1426486e31e7119de5db938916fd19c6b098b488cdf299448d86d516f1152636886d517090a962a482a485a70b4c5d4466d9b9e1882275c4eb003119ae3b0885f191119a61fc944508ea11dc2a981e783ce25721c3c433070d198e282881c8cbf177466388468cbb0b1460b43d987b2051496646599e1219643b385188cb33c243ce879b04ae286a2f9c5f306f9193e32b807708a1191e32b84508c7b503448d8789123908de11b82632885169eb0380190abe034a297c5110b4e14ba31dc0910de118ce4328ad88bb350347a1891b10c617622f3c8850bcd186e30d881c8c63207427b861b89f20202228c03d08a1185e0be8ea9080d184e84e8ed90a010e8638083a0820b041408185328c1f344c16741b182ee35640d880eb0a0a000a1f4c04507d117ce06680c88bdf223c7ce45d58eb615d62ba85d48b8b015440085c50cc23d6c7dd8f348bdb452c40e45eb957600622f0c1770b4114be28a852e854b153c06941358dc21b7c48c88ab2c4e4ef409a82a48bbf13e4069413390ba1f0c3cd88d51a82177c2ed85e10b1e1b8409945e78a2220722ebc7c32521172e0bb80028b8f1f1c3e184228b47400c95a43458a62034a1a0c69725f614c218fd67d0c860e4a188c0ed0b410ba684f878128ea1d620a0c5d11192230c1758807068902964a385d12922050438888c9063e02920a0c9470ba252441a08311014b17444a3839907220f4c0a08ec281470294051887b0fc6511c405903f118e13b41a282e91aa61e3203fc07f00f6168a2e1c7e31569145628a854701010b860be855f0b41074e170833f03a516fe36785a08b67426c2d045ab80321e9c25d85aa8047008c6a7858d156916ae07683f68abb15842b38a388a6f1b3c04e45358f163364280445d8d5603a422e85fe8a17052c08b95c503d5135e55d845304e211e61e98390889f039c1d890751c3200c41da87770caa17f21f0c09d01e63af218cc3190c3d07ae2c6850b003107960f581e514f90f2625484651166108a1d1c3f907c10e6e58081ed173109b61368b04872f2e0c900837c86bb3a7c209412d910624eca58812d1bd50a0e0798115070a)) (q (ReplayFast.packedGroup 6 0x2bcc0258c3f20ee100c0ac413f8c8a176c8cf8de32166134409f41c596b203742148b5d09560f540e283771ea60b1c48d86f90d9e071c12e89cf16a60c1c3658d0b0bba2d6c087826a858f0ddc1ea842916ba216c840886310ca273c3808eed025217741628b53021e00f4135c14b15e5071606e8b5d095619143ed8a43164a111c22481c512361b3c12e826b0d761774374961109e60ed413aca31114a0b54841426b8d9e1c9449b81b10cd65a5a12eca6520d606c45ad41c5964a11242238b5d1486216c431891909e638f40728b530d9606ee35d85dd0e1903962ed801681bb2d7425586450fb6290c072891d19b2247c43280dd167609740dd86bb0bba1bacb0884f300e906ee48f86cf16a61c94534909f038a06ec579804b1c19097648f8cd9095619145218b2506a6097435d85dd0dd64f14b0884f30cea0b441da425d964a1c941768a6881bb2d7448f86cf123a21948408cd901ca2d4c2558645148609ac0d8814b0bba1bac57990b32c22140427980dd04b909ae59280e516a62d743228a4310b6218c4328e3d0d96177417688ef1bb642cc28080bd0c6903962558b5d0c8a1f6c52185db25ba4e248599611123a247c1d5908110ca18cc36784f3136a06c451886b91675000646d800108620e2c1b38013058e14b421b842901ca14ac3228b6b164e15a408b8b0f1f920e64199822f20d90396214843b087210dc163852d0e4a09ac7a986cb1236039463186e916d613ec25e84f30e1e1aec34289f5094a1c2c143907481cb3d4c36586030a5a1c9447984ef0c323264341868b01ca018c13a82ad28aa02b41da895d0a0210341ed836c8d1712ac335870f0de91a0e5d084ab00c61c3c0fe44ef9ea614b4365871118c60ab4277891b28aa09d403186cf1286427c20694d884d7180c21b843908761c945978b2709561c3c2a681b112365a5c49b876104d518664438885063e006430c83d3023e36021b3c0010862004c1c58001085210ec21b82c710b621744318633087213cc2588991097a27d448c86030a5a1c942778367148e2c9c3808e43007a427c2958af50d76038c38544ef9f6e2cbc5d082b309de13c408e831f0c321a2a1b3c645136e265c21c843b09e610c421484ab1ea61b2c2ee8c630d7642ccb0880b114621a0c7ea8d78858f14b421b8439086210ec214816d058e0d9c5a28b3f147e1af459e436782da1c241b38a4716d62d942ed8a650a620d145b6876118ea31ac38ac4fb050e4de21b3c70902da23cc7a986c10e2a2dec96e8a650126283c1a28ba106ce148426688d11bb247a456b883a868b221c442834503351c5639284ab0e1e246c36781b119321af449b866b16f91af625585db0d791c263848b650e2a2c9a384c16d0e123d4c3888b7b0e2b2994380471189561c3c65986c48e1f177463186bb1236584437484f312ba28c44524709965e2ca451d8f7509561af696e961109e619a651889c6868b157c00c42c782da216c42e8863123218cc2798997136e0d143348b45167e28fc59e951b058d19a621487010cd22dac5b286bb10ae03dc6f146698bba3edc1568669103a14e48ff8683056602c4859466997fa30841f8815b009251c4341434582da2cbc5948b2714763dd4163c4ab21665844896825d94621c22000c8db0002247210bc9c712ba20b40f3c87f115506c6298819b1c7a1b120cdc887110a013e00c817d0b4100061c5885b03620004072804f036a1b642a68531168a05267cc85a081cb0ef41df83a9162e2bf42b48b2e809f0e2c31981b100022dac42e8ba114ae180c432886310b6013c15984ef09e203945a281c1055a0ffc55881e70ad22bf2072ca57123e1b3c0a58afd0cd2052416282c70032115430e404f8c66295c301886510c6216c597804f168a07040e182ad0d79013e52b8e3d0d960ab464f806326a20eda000c60310b614b439288f301ca06d436c854d0a6216840ad93650002427c295819b0d0a11ec519804e833742c459e404f90c62174027400190b61b644798f97038a12a40008b3d20162c9a000c64526ca180c431885d0e4a000423d804f8186277c4ee804e8187227444c8e49018635e2000c603000228ec8948217147d013e4b581b5009e4bd40fe404f8956191444e88990666143c6bc8c91009e037431a40e590ca218c319885d10b614b41a280e50766066a0e0c72514d1066e1bb84fb136225bc27986030e4a07045238b3d14d21774268825d032214ac324856900a237c458741918bba1aec1ff89bb08ee1a840c885fa81cb0ecc25e89f509e6180c39281c1148e2db438085dd123e1b3c0a5852b15ea1aec0f3870b03360392385ca310c111aee2ee84ad221118262de895d11590d16431886509f626c431984f310ba216c39283450766180c29681c1167a2db4593835314d2177437d43458952218c43284fb136213cc319860310ba216c296872503822db45938e3d0d9617741a586fa838319142558a690bba318c1569611076e28c49a5908283630e2c42e885b0a5a06c40e08b7b27121c045a290370d9e0acc8ff834485672e8482e87b7049709a415041c1871614b40d8885b04960acc5fc8b3f206e070485842b3836a1c02125c1b110ca218c42d872511e618cc30483b302da1aec4da84f302da019c2ed938925da28c40fe8b3d09a226ec03584ad056617f412587788c13) (q (ReplayFast.packedGroup 6 0x32ec5fc863309f613cc17780e901c2119a003c9f10e15000646d800107ce03041ab8401081214b415c8007011210a4272843b086210e40648f530d96030c167885d0bba344c1a783511436343a044c00107ce03040448c93059d02f629886ab0d9615342d084df0a0a107415f817d003203b41f783212bb902260038001057208d429683e706ae10043c780f9019202f409d8471011218a429583a107f60d342288887215504ee298854d029102f600080f9019210041fd80c10f1e001c15c82350a5a0f9c1ab884d17fa40343608423017a0224314852b074207ec2b4857507d635843ab40bd909a1b045fe854d0b42137c481819d0ba9022639285dd017a15a4044831681f31e3c0038001057208d429683e706ae1004392813f018602f4314852b01f20e8432740f997fa07ec42686c1074215d4481875e8187030c07c861900ee1234203803d07e2052ca22841f01e2151455940c388a6147c44284f1071d02f62ee80c108120fac254834b017a1de469d85f9105a20ac37586e90d42113c4ae8bc105f902f63b28763011a33645e081b519ce1ed405e8532811b33645e081b505463822003c00105720f9c060835708020d54003842909ca10c4064808d00ea03e4532885b103a47fc061808681f32ff46108eff07e20fbc0b78049102e0b1400c84ed0f5a030e14c8ee90541001e000835706aa0ae41f380c1000e023671182ce800f00041aa80c12712000406083e70a5a08d415c8355011a03242388007018620ac416835706aa18b42ed84090e4a23cc2fe80e912ae17e2061c77901820d54046840106aa03049268317018609a41e28caf03020e42061d2dd07d61d8c3b280c917f22f0427d8105136239cc895408da71201d629880c28003236c04680f9186e00040678ba9176e2dd432287db14d61c9409d81af0d761774859961107e601d407088e3274904ee5a78b63085a10bc0678ba9176e2dd432287db14d631e4b0881590d7601d426484f281f300040468b4f019e2ea45db8b750fb62d8c07c8bb105a61d849fa8c951a1e05ec263820514d6122c0318a3081ff0ea476240f9800202345a780cf17522edc5ba86450fb62d8c53587250f1e057c07f80f9167206bc35d85dd2c220fcc35783fb1b1201d41958dd507b903e632287db14d60ea41a98ec501f21aec2ee813b2166584426888d500be1d8c47184b514624b7a07cc3a9151603cc76283530c8a29ac298854d0b42189c310815b0986195c1ef83e51c92492458383ff060216c407c850081ff1c94000808d02be2d3c0678ba9176e2dd43228b6314d65c7407f8b39035e1aec2ee96110d5e312c4ae41af969e2d8c2a6909f07e60fecae440ffae3a216c3c783a906a63b145458f45048a21bc51187b7142a03fc26186351405057e5a780cf17522edc5ba864516c629ac63c961102b21aec3578c4b099225720accba9176e2dd43ed8a6b11e607f206ec3a906a63d142308a22811b00040678ba9176e2dd43228b63011a057c3c780dd0852056409f86bb0bba06bc30c8eed021e0b142058b06835f1f6c32296112166180c5b18a6b16720ea42198435069601d408780e1130a261c471810927ea0e14102822f04b5056606e80cf17522dd432287db16c629ac3928c79170a593c9e2961102521a5c06186bb01760eb4926807501c2132423188e312ba268c9fa81f106d611f206ec0cf17522dd40ac80dc82bf2ea45db8b750c8a1f6c5358bb105a61d84687817b105a20ac9fa84c700c60ed41028655026242ca0acc6450fb629ac09f86bb0bba42ccb08815900ea043c07088e3160e4fd42b4924282b31f6c32296112166180c5b18a6b16720ea402f8ce7069601d4087898511c604249fa836b04ed04fe2a681b081bb02340678ba916ea19143ed8b6314d61c9463c8b852c9e4f14b08906b0d2e2ec406186bb01760eb4926807501c2118c47189a327ea0dac23b86b703e1030e1a280dc811b033c5d48b750c8a2d8c535971d011a10a418580c3027e2ec41698761105a20ac50184c300c60edc1c38b3926e63d4c58386cb0bba043a09fc85b0c8a1f6c5b18a6b0f1e06bc437870105621aec031807481870c2c5358c79170a58440948a2309e628c4a12408d96ea2ea4b8e80cf0c8a1f6c5b1813f011a030c5d882d310c21d84416882b1132225c501850f09864dcc58383bf25ea11ec0f080288187180cb8e885b0c8a1f6c5b18a6b0f1e1c0435d85dd2166584405d807501c2277447180c327ea0dac23a408d819e2ea45ba8b8502b22dd45d48c790c8a033c3ed9611170a5c7442d8b6314d61c943c780dd0d7606ec046832b01760eb4926815f08f506ee43782b100e904fe5d4971d16c62ce409f81af17621d84501879924a106be5b18b390752216c32287db14d61e3c71e86cb0d76018c1a580751e8a0ac4437413f97522e1409f815997620b4c26688971c9104fe1d4971d10b61e3c06e8c1f14460d2c7a240dd9c7a06c430d855f035d00060008b5111b62d7432287db14861c944798b59095603740e28c37167647bc222813f123606ec0ac86bb0bba1ba4b0884f304ea181a0accb5302b22cea0ddd1ef095619143ed85db25ba374c5328a452c2213cc4e586b51462457209fc44516ba47bc25586450fb6290c43189190c6613cc09f8b530376056625587db14861c94479854d213e) (ReplayFast.packedGroup 6 0x3045db8b850c5e2d8c535800109fa1c9406e81b3085e4bb40768b2100362ec43b080e481db1f3c773833304b1037606087cf0c5e29ac27e872520ee01d610b882b138d01ae0608bb7170a18bc63c8b630002440406e8074800f13cc11a806b000d03765a780dd17621d845c280e587e64de206ec85b14923cda03acb4f018218bc5b18a6b186e2ce4976835301ba11847a280ef046900c606180bb01862ea45db8b8518f22d8c00080e500622ce403a8bb10a9603043e78b850c5e37443b08c7918ea29ac27e872501da0cac94e840f03cd01d60608bb70f9e18bc5b18a6b000213f43928075027e1aec08182170afe1b8c54f89a72402209c079858300ee48fc00c8b2108aa3602081c0c1036604a400d963e806300040618b63176e2ea40728b8518f204141ea80c1176e1f3c3178b6314d6000427e872500ea307c35d813f042e1b8c54f89a7240220b451881030b12133c0eb89950a2e059c114803113f619ea09fc07501821a8407492f681cb03045c2862f18f244040728b39027e2ec4430876101821f3c5c2862f18f244041d680ed81822e143178c7914d64de491580ed28a2593a09fc85b01821f3c3c7807514922c841998129256e288a094c1290d6e11ea072c0c101ca041673f8bb081cb1e3c03a8c1f144610cc1849250818703940618401019236ac061835501ca0f9c42e82cf10b600040fe83e710ca218c42e885b0bb60ae408282cf00022924238410587d6090c06484d111aa3fa43b1810481ff038431a40c381ca000407f813f14862d745ac8b5302322cec2ed87cf213a134448e944b23de0eac21484f301862d6c3b08d0f0dee0d6c3c240c392d60464025800909fa09ec5028d8100a6030c579413fa3fa04fc0fb814903022cfcb338b7c8303019c6d58bf914ca2f0496e8205168d05ee0d380690d2504fe09f8dab167d04fe27e87251b562fe448d891d0c5e2d2451f86ed08721f3c279896b13e219a403485bd247e22ac585805308de43bc09f40ff81ca00040bd8b7b28f62e842ed862f174621944318b452b7e2d6442d84fd0e4a2fe481b863309e612f44ce89e501fe155c44d8a49165e0ea41a9937922f618449768d110c0a11ea07fc09313662e843178b5914ae03fc1ff9021162e292459783a925da26ea07fcba10bb618bc5ac81e1018a22b4751953b14922cbc1a980ff11aa084412d417b90b60394000817b16ba2d4c08c8b3b2102176c1d58633041e2c940258180841f2924004418196a6290c1a9900b056a1e120bdc0e502f6515c0338bf914421b94376818110ba053c0e0c6ed10ca13cc48c862f25da28c404441818bb62d245d584d110d21d8428088d5136e0d6c37b8525094a12449b4942482f7216c072800102f62dfc0c083bd07522c445248b2883032cfc218886510c6292c42d8725030218cc0e081910c92070c17e8b29066629245884181967e10c43779365149215ea0bdc06717f205ec431886509e61a1431785db030202220bdcbf90f1e2d2433f86dd11c90396072835502f6083a0fac401076212a423281f5062d096641681e6841f0ae41f3840114ca01d40fb840914ca01d410782ce83cf01740f342358a0213cc1db8a31095a3a5a107ca3d14ca2f0496e82058a0226dc27d87610bb648ac46a82c3050e12949d4849082f703941aa83e70002216c42e886310ca0b3c0bd807483fb12a42328a49084507d65028422835f2194431863309e6265c00384ad0d3a156405885fe82f71b9416785db057210040da9389073e13945248557084608bc1d780f7881248ac5208635180214ca072c3d501ee2d745ac8b5302321f3c0728a6500ea2d6c3b094df2aea176c48e83ab1f0a0682072cb5d0bb6290c1ea908110c6219403a86e527120eac07289ce81ef23cc0bd80f7035e295c5bd868514ca01d40fb81c5174107862b285671ba507163178c6b147a176c84e8bc10a0213ec14388d520ea1da44e385251482424c2b38302835f03dc0bd800109fa06bc3428a4b0f9e246c48e8bc1197610ec21b81bb16fa2a14a6f8037159a08bc160913c83770eb43e7878f00ea1774a2a8501097a13ec4f284db0362234431a9075148203841db87750d3a17fa0d8c5dd11aa0a1c25284910efa19cc6e441af800213f43928067147a176c31787cf213a2f0427984fb13e219a403496110b7a12944518771050e23520d3c20f04b103de0bd83d5000213f442e886310ca03dc5bd8ba10bb601d43729201036a4e240cec4bd001a07d207bc86510c6217407b8b7d14b6053c31785db17f202242798181834e28c207bc7cf10ca218c42e885b07aa13f403a85dd036a18cc04989b7136603dc525868524560604588822f148218d46008524830309ec524825b1c122ca207bc1b50c5e4e2437284370bca379407b885682f7297c5d18b7f2a3a1a140bd8a65147a01d40fb8bab0ec21e6c93e848882f72e8c5bf862f2202297c9158bf902f62eac4348761058613cc25884fb1f0a235472b899105de0d44139417b8f1e01d413384390ced057e27492d502b300f48ea414996ba36ac5a4413fa89636ac5028af081b720ac416864901b6113c4698e0e827713a432991d51ec21fd4382803d187a188c96a964b023a0c6c8a683f681f3129414340ed894a18bc1a88287068e13ec09492ec8187039c84b40898f9e0eb42ed886510c6))))) (q (q (q (ReplayFast.packedGroup 6 0x11d41fd8b2282bf21c441f894700ee13dc3608915288a173c58481598fde04e20a4c9470c5212540fc89830ebe24447ab413f87f60f5a09dc91507f2511423a85cf0f61000646d800081f35a645998b1b093e2eaa076d42108a6102a05ec16506f502be3e181c480d30d2c3178f85198e1da46f08518806317743728d41240242745fc891f17820672003c4010762119418b85690845000600383e701821004000803100d204fc167885d015e36ac06440af857204fc16783e701f202f42ee8d130ec20d3c05782c11c4902be1bb8d0b069e02360da915b17822b32034c00707d613941f380c1000200c448e80c10802216c42e82cf12e2436a003c685000d003e0768afe800f003c000803101f2194c3018725000e290c5b18b59011a0ddc09f8b5b21021d847438d0b1ba2130c0578b3b23de595c48e80370d9e11143128937046a045c0348af30c921ab2057c3d5017a515448e891b038e0682046c00716b22d8c000803101f2003c59280af17ee2cec05e94550bba503448e891b038e140427d808d16b61d842e68d0a811b31a405e8a430c0613f43c7813b09b62c34117808d036102be0038b2516b22d8c52180010062003c42d908102be436c586821d103e209c176822f256618cc046ca410c69001e000803101f2194c04680af1752056409f8bb1000e343c261814902f7153430f41498ec217741f988d4800f02bc000803102b204fc5d88ba9001e03e432984fd10b6001c298854d0d5616843c084df205e188428295a7023a409c3ac413f827e05ec0a44159811a02bc5a78ba9000200c407c865316720d4c5458ec501e609140ac818117621d8468784c30c4a4e942a6418199c6436c0bdc887007905660008031011a02bc5a78b391d8a09145458ba90ca6216c86d8bb10ec203cc5a7835311aa177406ec54d0c4102be04680010062003c05780dd2b7e2474649885b027e2e8206ec65301ba36ac48d86cf02923a3454b4149827e524c67140dd81f22f04392885b10ba218c09f8b471932591c06e81b50c66064432482fd15fe0ccc076c5691631037629885be815f30dc7cb944b19261b3c0578b45165e2e845768a8a815f324c07c8cd91782180c39291d5168e32645988353266629a431981c30c920642046c001006203e40078725017a02345358ba90bba03745d8876101da056468784c326e62c1c32480db1c1e052435d858111462294350941f08d602ba0accbb1175202f407c84fd000f21843b085dd14d6180c39288d519760d440038149160e15a4590833311da0d8c10441498bba036c70786a1052103b60468ba9006203745d88b39030a02f2003c85f0bba10140d280070a4a1a84252867d031617fa06ec08d175229ac000803101f2003c274813b164208bc71582450f6e216c1208dd905b603b2046c031017a000407c800f0c0613f43929455036a2f0427d896f18d203740468149174251ec6498221085209141c8839901e6045c57e83d30c92039c13d930482930ddc64c8bc128aa06d427989f109f626c428084fd0e4a05ec48d85dd02b21d840a48d0a82b317743678c690c06136c0ac417b993251545e081b509f631a428089b707aa180c27e872510ba136c2ee817b035e01a4350867d0cf2062c29d84a50bfd05ee2ee8c990d9e05660d886351482427c3ba810f15fd0236301808d165e37bc5d0408d8d9232645e09455036a13cc4f884fb1362023448e84372d2e1d8468585dd0293001c0bd88d4811b3264a2a8bc1036a13ec634850110ba246426d8b31069632ec0d8907519ce3824046863501ea0e9206ec0310002037409f885b1d2a186209fc4e92146056206ec0310002037494a8b2f0d9e10dc0e740dd800200c409d84e9001e03e405e8bc128aa06d427989f10a02265c1ea860309fa1c9406e885b1236247421b8a3b037503763db821d103e50444128827030e14e42b686090bba12b434e8d5e801f2d741d98ba316ba2edc0008031001e19fc06e40f98ca61ee40fb84e9118103765a486030e4a40dc36791d5175603749b2829e81bb1d8448e886914d201ae2ee8ff4801f00c400080bd00d6003c2bf86e91236247c68e885b08525a645d590c102be0f4c18f406b83ee04ec2ab400f801e00c405e85dd1746180c00084fd12361b3c375891d283210e427d89b118d247545d587611a1e4fe446a89ad1816069a007cba314be00c400084fd10b6030c03586d901ba2eac434850109f613cc4ce800f03b615a458d80df845e1f62007cc6910b61b6405e85dd1746297c30187250d7604fc58d800f01f2584435084a50bf6037c28c40f99746297c07c83b7024e2a0c0f89014827f02f42ee856901f102f6365884d017903e65d1876114be1bc407c88d481bb0004018885b01862e8c3c7815f04ce4adc58d40c38f7234040fb406b96665a6442d8ba3000200c432986d901862eac06e806b1635040e23d8fcb08ed03760cb824f01e6343468f86c881871e3c251826680d72cccb4c8a5f02762eac3b092510696216446a4031818602ec01880c301822ea45db87cf170a18bc63c8b6300021c9403580dd153e269c416882b01ca04fc91f8b2102062ec43b08c74827f160c2c29200820703045db8b6314d62814076c0db160d03965a780c10c5e2d8c5358c3716724bb46d783b7133e18146c640dd81862ea4018806b169e) (ReplayFast.packedGroup 6 0x2da45248b15146e3a8a02cca531af203fc859403d80022e640b8886510b62e545ab8a53165a15c421b83a9007a016412287b721b6130c5b48e49112e012a02cc0010e9d012e27e8c911af2017c46788d10c6a26bc37d403d8752294c5e28c8d16f20eac0e04015a4320ed4353916e801f19045ab400b8f9e0eb45e0878b25c632ec28086150cca56f2000c0010106002c20080c111b60ae4007801501920d341fd803d1f8a108c2b49209062d00f606482cf0ec204041aa40158002002c060800f11b620fc0418947240a016448a94450b9e00f41aa80150c5a05240258356807b251c48a94450b9e029401e909f012e1d6ca3a80951d32072c9f583930526233202cc001107e04ea00ac355107e48140cb800f059e10044a3891507f251142e780150282216c75481b300b219845394059862e48241aa86e508120d441a7892308721bdc79d40159bf60d5a007c40102be0324218834d01c9002e04188db00162ea45b1800f0c5e192402c8b85160e2d3c2b48f36801f002c00088db175207bc05d8b6314d620fc0418947112623cc00a8b4f07e60fec83b8fc52b9201845908c510ad22ec45c2800f03c225a200ac001001602ec46d8ba903de2d8c535883f128e224c47983d502be065c5d885dd0d76058c3b0800f12d20b2c03093b704621b0462d877d122a2dd424d84a50bee51142e882870afa266429c921c801f1d843bd8779052229343a183510d2e4c0c1b7400b8002236c41f8083128e002c3148645002a01640078b5916b62cec08c876100d614c42a682e91229003e000800b0c8a00540078059800220fc02c813b8d82244409cc2bf0135016641f92050c52251c0c5404b9d52050200ac00111b6020c4a3815f18a20f8c3f6801316d62d44a7a8b0e8017000404188db128e0054005805914862d645ad8b3b00961ef43b0834d13c232ec7fa8231045e41dc2ee85db0caa0ed4586853116a62f742b4854d2ace2b6a02cc00101060054005800f9126003c0da805924fa456c28089b5002610c4084c34d07f6444c6c44059ac8e2d1c37988e4801f20fc4a38013086240dc6d586cf10b632dc0ad400b91b620fc4a3889311e6065c90285dd0016290c5ac8b5b00961ef43b0922b11aa1aec0b1810906a2245414883f9288a25a416c82dd0b9e316c3be837516a2129407381410a2e2bcc1248875034219841878b0c80171a140cb88db001e49f40da915b09f631a441f9205128e04ec2148f530d822454a2285cf0016307402c8139012e216c75488af09fa29941108661048a11e2005c5cf0aa60fe493e81b522b614044db84f318c617741ea837704f6058c1da800d029e2dec79d8a6514261e4c00582c2829f00f42b4875b15fa077c0738d9706e9003627d850124561ef4030810b063a0034143400f91b6065c2ee883f240a251c5d0814f24561aec09d8163021210a448a83f9288a173c0c88aff001e016409c80971d521984457419181ce507c0f48374801f09ec0078aff16fa0f142d140158002020c46d883f128e224c479878f10e2057c628881f07c63f2415787b90fda004c0c88a4316b22c345a89077045e414c00a90832152290403289688323000441f8947112610c481b8dab19b21b3c0ad81b50dcd056e29885a1122a056c1d1418b922a511420f85cf246a1d7c3aa81f9007a3aa40a0816c830b0a1c21240a58ca61e044a385d104ca006422981850ebe0294674890f1df506163608911056d058e2ee86a12b71042634b86c1068217e416584a50261025e11680588107000404180c109ca236c1f5834b095220fc200894701ca0b3c0c580c907f6144c21181911d8a2a2c04b816304ae125c1ee81851d5a0594084913318c226420c8c0c907d60d2c41f83dd03220abc2af844283170ae43b0834b274a065a0c2c6e50a7a248c1ab885b0ba2201c46140e5907e1004438815f103e03241578ca281070004041818b01ca236c0ce8b39176206145d4419d8002020c0c580e5033a2d64592818516b50686329883f240a0994228419d8002020c0c580e50952224c0ce8c371d6a06845978f81166106860bd944b1fd20e043cc87950f221774845419d81ca12a441f8947240a00f40ce8b2f14762cc42ee87bd0ec204ec46a8429087610e401b8f5309f61b041439567094a2c9c3be864506c906762548437027720fc4a3891d10b613dc360813a8317000441f8083128e21c40af905b103e30dc15788db03e61ee43f7821d0f6e130c00984a903162d645a88b0d095608bc50c922b0f6a49dc66a90531c921584098418b80263ad4651417b836a041696788e481cb251c298854d0d561684ab382e302f6189c32b8a2c8107236c25487250316041461b8eb501062d8c5d48c79170a2ce45d8935119ce07bc3b0862f19060392041c00109523ad463b8c3719b2247c367819127122ca45be85dd0105064641f89470a6224542d98012820b062c0c88ba9170a041459c4197907e251c29880032a050646000883f240a251c0c5819108525a5c7a986c1122a511400181970282216c28e8a650579065e0cb843706962d640d18b52832f2c9c29e8b28832300040c5891f123a1b3c42d84f70d8a4e245948a8511dd062e00088930f1e057c61b818116c6011c5d48f37169d060675a84a9289633640c08b530d7e2c920c0ceb509521bbc13382ff259e)) (q (ReplayFast.packedGroup 6 0x5400081711236002c00a8001083210040b886cf0daa36ac0648029002e167c2f040298b2a177a00ac8db0029005e5fe94450272020200ac00b05720f9c000817110b6217400a82cf0832100425481f508ca0ec41ab8423089a0c5c31f87b7087e130c1aa85412301005600081710016100400a800b07ce00040b8885d059e2194431885b0832100469d83eb002e10a4218843b019200a434c802d0bba40ec18b90c11c2e0d5a016c4190d320c941aa85db2076390442b40299c7a186c20f868c802f000448f8170802b0f9c431885b083210242a086d50dc22464017863301920fec23a84770a1226ec44d88990e5e1cac25683ba8017236c00a800102e2002c5218b5716ba2d648408b5b123606fc68587610dc21b7c48e813306f20c1c1a689ce801700540fb800102e223cc0208c99002e00a4016800b1742246c37086df0c82012c48e927d007a00d2025c0d12b7900f635385b925c900d64a1895d2c4e1034270400b91e600040b880150082005c0fb8029005a190464c800a805b005c0fb8c9917462eac48d87610c821e6c65d891d24fa1dac332810b2b7a3f7c366402991e600040b880150082005c0fb8c990c8200a442e800b174100a60008171002a216c4798041002e07dc64c8ba3175620444338869005200b4b2b802f169100b643488670dc2246465d850901de1852014c81116fe1e2c102401783ee32645cc8b9720b22e545e08cbb0ec2537c6498037123602bc6e8843b086e24dc11a808d01d223b200ac8db000205c4014891b000205c401e801516ba2d640148f01002e010401686cf0dbe00d459d802f0296221c4428643013900d63e791ef006900a600b8377007a000400a8b5d16b21f3c320817110b6218c4328029008200d459d802f0d320f04653403594864c04ad5834d20ee32ec21f861504623052014c01516ba00040b8886510c6216c00b803d16b21f3c32082f116a6176c8c0922f09861edc1228269161a0104a8f822f05120a2c1d5832f0051005e01e8001002a05c400b8f011dc62cec016802f110e221400c81eb02fa066c2cc8595102a206ca22809a805b0bc448d4017802a2c9401e800116ba2d643208a4302e2216c00b8035008200b201acf95167600bc34c8163208a176439b402f9c7a186c2cf841f02ee168414d81ea805b0d2c432886310b61f3c36786e1123218cc0498cbb1bb626cc33280f30df6345404e4017802a00040b8803d16b2290c1788b530bb63d0c00b4015807a00040b88015005e00b46d58b451e0200d402581eb058a221c37e404b82960f8457e40359e5e2cba016c03d009600040b887cf008200b40208058805f00040b88015007a012c0179501123500be0008171008201aa00ac03d0c82012c3c7800107da05c442d805f06ee019402080890c0600bc52b8083206e2d1404a80150662103423a847d085207b40ea8eed02960b148a1803503d50256431818e8107219436786e1123218cc00289b515fa04240a58b44805f21944318641012a20b441588971b0e18cc041802d805e00ac01693d0812b1904950800a8113216c3c7806b16f6540413c903709862d141598e3d09fa00c430d859f083e05dc2e596c5122901ae32080750015017e025800102e22194431885b007a1904035805f165e10dc1d48c9f1c124d44284824521b61edc2968b6b098616ec283850d1b0e129c014405f800205c401e864100be28ec020800a80bf219443184370752017c416882b113211ec12881e480d7012c0008171007a01ac5978d4516f501ae03a800102e22194431803d0c8201ac416882b112e361c319808383ca05a203ac067149501ae3e7800102e200f4950805f16520104044405f8f9e4a841d480598c82002a025c03d1746297c0008171009636ac5a48059008201ac02f852d08d22dbc255878b1976247437c84290872142c28086650de1017e274805f110e221478081eb047e0062035d699123901660b8813d1235012e01e8ba30f1e00040b8885b00b2012c02f846916de5c74020878b04ce0bdc21c82ff0de607ac23d8b4902960e6a02fd0db1a0213a4138826f21822c0476981eb0c4e546408f84eb0239012e000803d0c82216c5d18a5f0f1e05c447996991666089402f824506121edc86d84c316de3924b8e804b0b6a099c9f786e1243225a202fcb33000238240b8404b90b62e8c52f84fd0dae012a02cc85b007a190452f800102e223cc09e8b7f2a3a0164032805f0aba460490c8041098625a43db82dd05b209141348289163501963dc8d090aad017e42d86411746297c3c78fdf2302440490c84c30f6e1eb4122826916360a841de84fd27560edc4ef84d922f630e202cd699123d00f646d800102e22e645ab8a53172a00f448e891b0d0210dc3678b2d00b2017c06d814b15f5017ea00805f162a52ac5b44059923a10a47a9891b0d9e10ec5e087cf14a62f145bc866f0d7a427403a81870c3602042ca819a807b216c0008b99172a1f3c5ab8171007a0164032822718322da402f88970a0e130c3db824b0f5901963e790db1492091458a83bd27ed017e3e7864509560eec6bc8c91119e23443b2876303320184087813101c2019202cc86510c6216c5ca8a530f1e2f146468b7917f212f428084f313ca27d402c8a312c2212ac252822709b229248c08b15077a070202cc7cf00b2) (q (ReplayFast.packedGroup 6 0xd2c5928b2d003e2ca2001c001116a00041c680030bba0ae41f5834b025a183a044c231081a0492001c001116a000449d89170112000c31480930cda31e43178b3f150a3fd2001c08900021a141c68917004207dc64c80931d6a0254a2e8429274a000c5ac8b2f17422d1461a93511b1202f485840038ec2000c5d5409583ee326463c867111aa2a140018b2f174255fc10c40038eca1d8c3b08b5b16622d1c1fd842b00063b12049c93b2a0e257c38390651edd0226096800081070e3415c83fd06ad007e2aa800a801b06dc005c6990bf217ec36894cf016a412c326918d09fe07fa001c3530d1e2a6c1ef81650969000647980010016000c00f800d0802106406086d50bba1a6481d831701060c9431f835720b60ca4167842308ca50dc3e0822f2afa17740da915b01ee06f2041c8f3286e030420c840901060094064408387aa1a6436a81b5006b424c01a400d803e002c000800d18320c9482d88db02d6003c03ccc1d193219045ca8b1501be2e5a006c001003e000c005800d11b62e7c8228b070bba1a642fc803f01c2058c5b1855514d62ea406786bb0e8612946c48b4f00f200d62ee85f9094a48ac29f803480f32e7c020803f01c229ac36785490da6005c1948bb100f22c82035c6990105003647980010016000c00f88db1126003403582f5010501ae449802500d500365298b57172a06d42ee922b02c6003484985fb0bf20d1c3a184a500c2362428c96551332022401a400d96ae003421890b10cea40da006c0410d76058c2ee8b57036a294c1bb88931686022438c891f01262e5c8ad81bd076e003411893b70bee106a049c91b0e32224c3c78267213a5c745bc905b16d1022635d81630bba48ac5ab81b514a61b3c37486e516f2005c5cb927d015a140408583b481071b542ee85f1109e00cc2fc86790e32456c2418ac080d71a6436a85dd0be201aa00fc8db003d01ae02f884e803f000c005800111e6007c200841901824e9c1f5401f8952224c00f8a6b16c62e7c5d48b391102177401f869903de0d2c07480e1098217e43d2840d095a25a41da88e30ef5007e449801f00d6011c69d800e80d74a542b885dd10221a642f8884e803f12a444986d516ae2e5459685dd0696007a014d05b1831007e21b88d50ec205ea001c8db0005005636f86e110b2024a001c00b002a100400f80290006032481b80c080530054000841901821004005801f0006032421890c5062e1b3c2a08117205e189c32d800301920304218802905c63e642cc4029800601ac064401f802a0304272891f002a0fac1a584a909ca030400084190802002c44986cf0a821b840148083003e032428983fb07ba11d46d58305059a1f442b9401f907e185ca2288b7003d020e005883f000221c404a905b103e2074064914b1fc21fbc55d8e7d118e0d0c16440298d9e00a200ac00b00020054001808314862d8c5ab8b59167601ac5ad9301234a01041a6809c8107002c00a800311260004479808314d62e7c5d48881169e07bc0358bb10082565c1f9806120ea0fec1b795c901c20a444b48fdf18f203541948b748107002c00a8083000610c400940838016005400180830112004c8d280a50a6902260058015000600040208089168e02361fd827c8113000c035801281070054000800b00062d0c48f8dab008204fa035cc511fc1000e41f861700d61654001406b9c6251141f883f508aa0afc00c80810a22167c2e5401f805216842cf8080802b002c000801518320c94440860320b6011c00783a9086e007c0dc83530c822e5c0a9806a803f000400a8047110210dc00f40478c822cb200fc001002a002c04d8880802b002c000801516c62e7c5d48b39008e2ec43b083a903de29ac44988f30696012ca16927f1976235404182910cca19544b48561070e007c2c78c7281070ea41a5838104aa30d41c1828d067a50b4025876124fe2354148866501aa25a470e898d12aa2a1a023c00b0002011c04a9596802b002c44980010082094400a8097186e3ad40418b5716b22c9459d8b5b0ec20e047fa930100e62162041c08328961e2c66c808910d2140404680a5936a042204bc01500020104128800b012e2d5c5ac8b2516b60d2c04d8447089202763b087bd00e632ec46a86650a01024e36f86e10962024c4c889c5020607b439591990bf5025e00580150002010412880970f16026cb4b8439086e01cc27d8501165e012c3de87611976199430a88d504623004143409b907e247448f885b0d9e198c24683110b3e18c204bcb95165a2e5c3b0843724fa0bb47c28a68802b0004020800b107e224c3c78871103e0abc04a8c3728963e5c0c080970d9e180c5ab8b2516761b8400a40979d6a0104a2580970f1623947a282ff0d5e2c8a04bcca316850256005883f10e2207427c86630c2e01dc2468631288a0fc466d859f062102365918b45147e0ea43b08153123e1b7c370853501de13ec31b808d11aa2164964408d91a6278c3e9408996622d1c1d483531f2a1b840824083972a2cb45a18b9707520d4c3b0815326f201ae9998a6880671a9c019405f8d321b540de81b5132e00d62ee803480b3216c25040358bf602c487a402f8f16235447e80c70e7607b44c0402d9c224de40638106802f052c04e84d7023e21f400c90e509e20c6200ad00b038603cc093809c8017) (ReplayFast.packedGroup 6 0x9ec6f480be82b325841f541459dd613546d38145032d0346413905b10e201dc40e80d12296056203fc0cd02750006000807e837f000413641bd80020d720ddc001072d06e6000838882eb00040ba41938002064a0dbc0012a0906c600082f2835f000420941a780024a0a01dc0010075069600094f883470004655415d800205720d0c0010d0d067600089d2833700045fd41998002564a0cbc0010a45064600083cc83170004870418780024eba0c2c0012ad504be000812e830700042a1418180023e4a0bfc00109e905ee000950e82ef0004a924169800212620b2c0012bf90586000904e82bf0004ab64099800202620adc00114e1054e0008f72829f000453341498002117a0a0c001074d04fe0008b36827700041be413980022d82099c00106c104b60008b04824b00045da411d80022eba08dc0011739042e0008bbc821300045b9410780022e0a082c001163d04060008b4c81ff00042f940f78672196448c838081df07ac2888598803700043fa801b08b60d72072c0012636579c122826908260f0c59b40c384d2030c728856b0dfd037e41786a311ed03761f480dc81b70b8406ac5e71a4d03462f688c2819f2d5c59684370edd031e04385ca818705f408f858d08aa3a640ee40bf80022d845a6904f069a0fec6d590370d5e1d0417f87d1137e4d4419b40bd8bc61b945328ccd07561c6413340b990e217443f685768137177404d40b585020882048c091277a079a058c6970b4202960bb8f550c2d02761dc86450f5238d4707810f11aa12741a78351050e145c2128417051e23e204ac5db11aa0d441a78f850586260472b409387561082044c08516a6050c59440858bb6275484e83ab076e253c28084a31649020e128880c80f3000421340718a9a4752032c17d00c30b849208514809f1b6c3ff9200807300e43fa84e90b1a2102023c5bb0269010e0f5803480733d8486e801b145a47942828598806b137c027401f8c8a2dba008c4fb0a0214641db869d212500361a7834d11a2319c16184fb06921e844d89021034d002e54f8ab9138d000e0f08967081a3d2a000c8db0002000c005800d0042106419285290572004416784190c7e0d5c19285290802102400f832901be108a00fc2cf0ec20e342ee8f0707d500461f3863f06ae0e342ee82b9080210240d581f504460fac2118557069608bc1b4845d15ae0dc452083b50bea2942006c0010042002c0008011071a0ae40018419001a0b3c3b086990bba17ec1af88d4802300041c6800b08020ae40018419001a0f9c0fb8011059e1a642ee84091ba2058c35d90930bf2109452687a5094a0a1c413836d07f20fec0648d07246602e40b0832280230b3c34c83eb095217741a5907502fe1d8420484c1149a374484985f907f628c41a387a5131609549f0400d8002002c0018419080200342548465076201c418b8295140a020a006c0010006002c01083e7071a106434c85dd0572100420481630d7641141fe90930bf20c5c1ab87a5094a003450284230aae0ccc425896d13a1003615c87a507d60d2c0448125068e0fe41fd82030eca0324006877b0f72155c441801b0f5a116c271861c801b209c441881f055e085412282470f5e1fd4211400b8006000400f800b064a003c0b5835900f1002e001804100020e34479800b0bba318c0b1800d16ae0bd45ac8b5b1fbe424c2fc80350ec21ef452687a5094a2d747fa893f030a00e2006c00100060104005801f001a00841c68c6302c62e545d085550d32424c2ee85f9174607dc6028011008e010a008c7670ed21494008840513b6468c4bd84ae808f0e348228afd0d3217741bb891711aa3fd46138b45280e115c1a494211561010e2ee8b950d3217e40b18b7b012a1b4467d918d1fea00cc4f68678801b000c020800b00020e34006803580420002006c1630bba07dc0068699007e155484985f90f4a362401a8061012500d62ee86990bf2129435d816318c60a1c01a899913d61b4c042400d8bba02745cc400b803e0ddc0018001071a1e3c021800d16b22e5401f80e715fa15540058b7b087e0d62006c001003e000c01080430f1e0ddc1c6804716ae0bd47bf83fd16a243041788b530e6e003405a4047910601941c68041008e02761d6809382c6024c91588d506a20d1c15340478f1e0ddc1c68b9908d21554524800b06b22dfa021c917035631e200fc003008200041c688f3003e18a429483251832011c1a585dd0c822e5446a8761172e13a41418622803f0084020838d04a2007c2ee804316b22e5464f8b2f17462e8434c8555180a0a3484984fb0137331c25f88d48087058c2ee81f70d76010c5ab82f5164a2d6c01f85f906961d8452687431fea00e2021c5dd0085007e1c685dd110600841c68917003d025e34c8c050bf21b44a6792db231a00cc6b1401f8082058c3c78251003e025c5ab82f5164a2d645ae9045007e0ff47bf90930bf20d2c35d922b0f9e2d4425284c10262145c11182d704922c3204bc16304a2010c5ca8c9f165e2e8c34c855511aa424c2fc8c051572025c0618526812f121c8d1895d12f6046c45583130392084410984330619010e915809311aa0d2c5968b330d320eb453a401f803e02540498b5705ea0bc45a983fd008619e204acb9503062dea049c8d10d7601849158763026202fc1b8401f91aa)))) (q (q (ReplayFast.packedGroup 6 0x4bfa046c139036a456c0a7819d027e339c48f834b01ea331c07b4089827209ec3928893024e03b40ce813f02060d2c83a81f080c3224c044852b00c1022644980ed010619145238b5112c22c9a043c11d26ba2d6a035ca4b10190186519880c809f005c035806102720fec0b0811d029e005423a804f08ed01ae06680618046005202fc48f0275015e8298104809f17741a6836f01c23fd466387690a4a1eaa01fc00500f21fe42e8883d1d5215e44638265050a0062019c10702c24e22012c4810215008e67b8100802b001403c8015004a030401f8023009e0d54200831708e600ca01fc0ff004b01e400a87e3000a0094011803f0abe05f404680790ba20b842a3851510a202e43f183431d0500fe02787e310fa00fc02b85470a2a214403580890031015e01f887d010e008c3f1854f00bd00fe43e87e30ba200fc28a843d067e0d0c83982ab01f900fe2e8806100ae0aa401f40618bd650ac2a782a504c60c42027c0230fc6013c2af817d00c202362cc91ff1a4901860fc817d0abe1f8c2e8866106761d5c4288515248211540308e82809f1f8c43e804f00d6006404385470a2a2144044c33f118a1d34463408790fa1f8c00c802300be031c3f188510a3618aa035c0230fc617242a7805f0a8e1454428843d0146018617581d280bf021c069404f8ba21984172803f8556013a011c7e31aaa00fc011804f05c2151c438883d0c61013e3f180fd0b5500fe3f18d550a9a01c455d801902fa0b842cc85470a2a02cc428823a804b005c00a878f1126009441b8139020e04040b080bf17f21abc19388e4806b42744a74025800a005403c87e3004a20dc09681392ac20402012c65701b900560028079002a009409d8409018210044b0803387d600be41e80a50a5e481428f80610031009600a800500f200940858a6b16c610440178b85096635b447c86970d66209c3b688930a5e169c9028a7909f2141400c82cb27de157c04084290b160c42017c0050a9a042c5b180b11ad9009600a800500f220f429792050032009408e8b5b1ada1a5c1704025800a01e441e80150a5e481400c81b3004a02943928893005e053c09c8107033204bc87f927d096212f427989f913ea25ac0198109034a1f24aca8eb323d21704283849d12ca03ec09f8035025900ce0978139000a01e441e852f240a006405287f9006603bc01a845502ca394c24d81d8806713f4097872504f600a4029812d030e059487785630d6900be01987a900ea05b441e852f240a00642af80a5005e168401a851505960222019c76d107a14bc90280a5112600cc01f802f8a5e00642af802e807f049c01a80750f5200fc208814317e635b493e87411652159c53c909d17fe025201fc7a900ea2d4c08c8b0d164a2ab404240359c6200642af81f902261a22019c7f90ba220f429794650032157c014802f806600bc6b6403396a62bcc6fa802f8d2e00d2014c5d10401009641e852f014a15342d085990a8e14542828631057e3aa4a72808a802b005400bc20d0215005607f8015000a005c09c810102c2023200bc725019a446c59d8b47147e2cfc4ea81a721fe23e4359894f05ba0b647018315041249f444440159126001441b854d0272040405f834d07f609ec97f80ef213e04b2002c099000a046c5ab935d000a046c5ab8411173e294c00a80291ada23e435980cd019e1dbc5a18741087203645bc8c8d213a10842798e03133a0a3c0f84005802a01e44498005009e1b5400b81390c8200fc34c85f101d2038487a8025211a059c4cb839e802f1e3c00b802f00bd005e5e28032800b013c00a800500f21f8c03580171fc204040a087e31aaa0364090819d05ce247442d811080d70054002814100f21f8ca7b882700d503466b6921680d721c41b94005800a013e0cf810a800b050403c80150fc601ac0028017809e041a002c015028201ac449827b017e00a409c878b00f21f8c3018d55157600640f5817d002e16840ce813f0d2e336448e834b212600142cd406b80f21f8c6f4806b00523d2462882510d523ac4044406b9aaa2aec0f5801902fa168434b80d111ed017e0198a6b101900a6014832480671a6c36a891b0e3217c48468266805f30644e48528802b026401980151fc201e43b68893005e2e5c08d8a5316862d5c58a84111b6a1f2c47d8b2d0d621acc34f94f724fa1d0453c80d904562ffc5bc8315006e0252017c893002a3f84320806b02ee047409c805f24fa00bc07780d9814a0362077c19d02fd036671880ef01b101ae32086a900d6069a00ac0150133064c2004015802a00ce085819f173d00564498141032e00545cb811b14a62d5c2088033019e49f43a0811b16ae35b434f86b30d621a5c20888f914a601e43b68893014a16a453c8e3101b22ffc16e803516f232349bc8a410d9e182c1a786f680672d5c529811b02d6258459640159126065c320806b023a224c09c927d005e0f5402f814104f601e405285a9002900be039810702f6066404c8d45230229fc48d80330f2600ba00ac13924fa0f5402f814f0c0603640ce813f123e0d2c1c0801519cd036671880430032054c22a83f080d701e43b693270d5223ec1fc82df196a474c3d485af16a6224c0358a79014a15842b28d590e6a180436780d901ce1664579850514ed065e0cb811b14a61a043b78b56832f) (ReplayFast.packedGroup 6 0x16144a740d1817e246c36791b4817f000405f40c7961a474c58a4025824e0ddc000817104f6031c01284fd002a001e00386a901a1034e0008b9923a62d7204fc00101a62dfa012c00102e20094011800125862f1499580d325ba036404f8a5b16b62e5ca86818f0e25027e14e809f1782148206ccb692bf62db2069d32b16f2292c5a98f4917821e2c043402380022eac09e8b6f00462dfa063c00102e25084214891d0346416405fd1d3210102f600080bd0302047205ec0cd028d02e62a6856e816f141406940b584920cbc1db40b38d9e0c42047c4850a761b8c04740ad86963cfc9958d23015902c68ea84e90e0a210a056d40d05da01ea055c05523e25034176889528a61402054c69f0bba51540558055281a0bb428040a581ce06b419a407d800204b40b884a900f204fc1a587e718f613a403e885b251a1ecc082815f223a247410d8f26811b31ec831808c81430154280409580ee010a046c4e90fce370c1e3862681134cac7a48087a5c614048e583b680fb31bc63d824510b60e1448d80f30a6d01eea2a80df14f90086995805514ba18cc01040758aca259a035c54d213d012636387c301be4cac42e8c931c8a515448d81c714960edc1da8441084a273428089951aca26aca068aaf04a60c1c02487d50ab608cc468876706da0dc429d88f5243901869958055009f217448d81c7139a013c22583072c42024202fc441084a26ac14393790ed204c4119837080b727340244059a656016a023cc930f86217448d81c7265629743d480590696111c63b893708da011a02dc34b18ee011a02cca3b009e01569958a5d0f520eda027c1c7139a27fc31d844a80931f0c42e8c9312361bac22580b7049a02448c185030f45011e3e1885d281a0082022cf0f003a0f6201dc7c310ba324c0228d77088e0082017c85d1b823f242e3885d1926246c37086df005e4cac7a48d77146600ec4e74045a5c61f0c42e8d411aee37043708047076e273c4ef8307044100ee03693bd060e279405a402f8dbe1b8442e864b0e5a02dc09a84fb139e093c634822080531a7c849809a80430edc4bb863d1155006608e8c93024900560bd8174800f00045e280750f5241645bc8b99039a32349958091012500060008007004221c41e440078042000400c800700420d5400a800109521194211807900520d5c31684090276224c066880d005e0322011c639004500965e2817b020e04740848023853a165a003c0010952005400380218d0a000200cc3170762100200ac099008200060108000800b2fc45924001802a018400a80110002006400a8005020e06749c440059126020c08c81890c5e00ea000c0190002005403c8025000a1254011804507a601849c484290b4501162ee87e31a1200fe1348d6f0d8625d41cc40238bba0d5408390b515ed00160128001003201e400a800500460184008878f00f2224c0b6803f020e299402c8f3a807f02f403540238fc6008c019cd091ade0f143618ee8804b006400b80150026033401940238ba206a200cc079000a000400a8019007e009401183d30e0a1f8c6a780a323aa14ac05088931466013c024885b0f5e091410e8045104e05341fc88f9027204fc1a592c8809f20340854049923a20340ce40458fc60874504878d097206440a6402580f200140008015003200fc011883d10e21f8c6aa8fd71cfa05e48f28f2d01e201f42a8881c804701e40028001002a006401f87e30e0a47540128049004601146a783d300aa013c4138da302722a9c0964055a65e216ca25811f0729013e02283d3048a0f440278eb50829013e08f826f07265604078807d00f612e411e878c8093017c0644045804a011442d944b1b2a2472022c7af1a12091461b8eb50702105201fc0a10fc63554323401980f21f8c6aa887d0032170c15d8cf50f4e31ec7eb87af1576146c25d824500b60f3c01f8045009e214402483f6809f1f8c46380a903b1011675a8045104e004c02f92d70272557c09640459d6a01e43f188c701521e34009821f00be06fc88d8aa0807f1f8c7eb8657008a055431080eb10a218aa000c0150002004609d935d08010006000801500c200440a7811d0272041c372938921fe06ec48d84390876134c3c987148023224c9ae801080531fe42e8866100520a5c02a83c50b4a12dc8dd808103f61712008ca4302322032000c01500c200540438001007e06cc0278015000a02340a781390212177432282ad02c6456c93e80ad09f626744df83b5081a0044096865701121e040774011821e1a549044001802a021c00280790ff2174401f804f002a029409c8001012a02c407740018bba053c32981b300021e04096813f0c92383c1a586a125fe2354663840d0ed2456c93e801081630f4c05140a5800a00fc00a935d0149028e08f8590812b1c1405140018ca61c140fc811500aa1d5c0008094814b1c140cd85dd1c1e2bcc051c11519dd025625b96f302a100fe00a803f00c3042c9ae8b62807f00540438061007e00540028725011a053c09c8109020a49f40da80ad133a19141568163076a1034196822b08fa2b0c0f8408d91261a7c6b68a4316a219144064061802a021c01f8603009e00540028061029e04e408487c922b649f40da80ad09f626744df898f011204b4328808d06ee038c2ee82ad021e0ed424e840d050e)) (q (ReplayFast.packedGroup 6 0x4740008125071a1774014801d0eda04fc1a58cc711aa00dc1fd81010cba008c01d82ad0d3a04247078653025a04ac228403b803200140148001000e12a403c876d023a049409f834b071a177466388d5006e0fec080840d0ed241d43e1814f12ce04c42128ca9135208ccacd8dd90852011201bc76906961f0c0a78a5504ee0dbc07085250416101417d4019803200a600384a900f21db4002838d000204e45ad8b5d14862c941a580df1e7e4cac21289d9033600a404d864501c2197a011c00102660512003c00702760064200400d8002390c0d84007800a0e3400080790eda001c011814f023a04943e1801d006e04bc0838c6702c600341fc83fb081a040422b865d03623bfc42d8f6f021a06cc0b28075138d00360008023024a001c002811d071a00dc0978163020e319c3e1868500f200740a7876d06ee245c01d810108ae19740d8885b1ede06cc4e3800311a2501c006403b800a0e342ee8685069a3fd4625868f198e0dbc3b48690806f00140118001000e01e400e87df02661c0c01b83f907f6040422b934307e248cca358f6f02de074415f881b01161884313808109261d443a5857c806f00140008023024a04743e187df02661c0c03c80370202115c9a180451ede4e7c08f82450ab61e8c46884c325fe188c32b812c806f00040028023024a04743e18007071a17743ef8133029e1a1403c876d069a3fd46c48c4b198e4bfc1b7812d01c215a402b820a80330064002402f8e4e0e32011c005000e00669ae838c800f00141c6800102722d6c5ae8a4301be4cac3638425000e2d4c0cd81190e4e4bdc1b18028800f00140008139019a2cec22b838d0fbe04cc38191e728d616b43238af2800b001c0008169000a01fc0648015000e04ec20082cf00020f9c060835510ba102402a8bc1147a4b742804015827610046b6935d0d2e153405b8024800f000400384a900f21db400c810b17622edc5358b6316721f0c208834b04ee23ec52a8f3f26562fcc146882f002a10941db8f0913521404119824f01ae48fa00cc0070952001439280010032008c01b8b5b14862c94840802f04be27543d48058806f008c0038019006e296c0a18b30806f1044254885d0f8601bc649891b11f610dc21c86b10d6628ec21283b70d9a2fcc4d487890f3648fc1039236805f12a45ad8b25019a02a40234023800e12a400c800114be008a003c0050002001c08580bb17622edc5358b6300f22fd43e1841111f6033434b932b17e62d3c413882f002a1a7c359852f084a169c2828025170a31ac02f8287235e25f2012c54d0172010c1888e3b04723eb200ac4cb04c206541db4007800a000403c876d000e053c0dc8139023a04940d1891b002a02bc08340158002049464986cf08521f0c3928603002a04b408b8657073234d431240158272000409281b9192610e40e387c30c92039c012802f002a0cc420685d705ba0dd2017c649038e031402e88a308d6159461f4025a0ea058c4688592802b071c0a7806d076e2844280883b0319001e3428377000e009400287252656005452d8b5b16fa297401a4015a65621743e18c93123600bc2088d6d17e649f469f8567113e01544a78789002900be64987c3019a01e43b68a4316a6046402496cb00c10096002872500022eac52f8b5d16fe104487f89d51ada23e4359894f17f249f4004ce0305ba13cc18a9402800f0014003802f2656002452d8b5b16321dbc208874114ba015419987dd126618cc67888aa80134cac42e87c3192600242088d6d17e634fc2b38933113e33c400ac037247e0092004c001265600241bb872514862c3400a87a900aa016c035402f84f6001c03c876d000a0334995802f14b62d6c5a3841114ba227c0768cd7084a2bfc1a789a904660c52017d32b04f60ddc392885d0f86324c48d86cf213e00542088d6d17e634fc2b38933113e00dc012c2f9246d005664987c3265603345218af30f5201548f3804e800f00045ae8a5f00f21db4002889f26ba35b45f9806b0d622c042738314800b026400081710082001c00c800514a6033a002c00102e201040038019000a009413d8251019a008c0a1801516b50066000819d0031009600081710082001c07c932b1a465b0c0678f490dc2021ca068bc11649008e00096990ede2d72003c007008200040b885291466008c01281390236068409281a30f162f0491f9401009640542e9402584f602f41ea8fa50f960f4c294804114660ddc06994f7265621746498d41105e10a41c882450ab61e8c4688f3f0d9a2f040178b56804714a40208001146605c40118139023604740d08125034604b43c58bc100e605749a487c3009613cc01e896b12f6014a011c0bd07aa3e9429480411466034ca7b932b0f8620bc00a8b5715f650144a788d1006d00566498d41038e4cac7a4803b17820222003c377000205c40938025002a001c27e80230082027ca7b932b10324b74033882f129e2d5a00ac001002a05c2012c025024e01040008171017e053c09c811b023a04940d181050f86324c48d8641007a10e421d86df0a0213cc025837f016902fe08b80d10082000406394f701a620bc41880bf14a62d5c82c8b69247e16c44a740bf80024b0c05f8667123a246c21486cf073234d431340d1818e010400094f701a64cac41780d114a62d5c82c923f1236) (q (ReplayFast.packedGroup 6 0xc0054017a6c600143c792dd178238249b684fa801b001c3428001001e041c0978199024a04e403c876d000a1e3c00b810b071a058c04b8019020a0ccc094801b001a040200dc3fb069a1a3c6c4847d25fe07c44ce899f09e644041ed4019800a220c81f401786ee001c3428001001e041c0978199024a04e40a78079000a1e3c5fc92dd1782004c27d84b10a02263c4d889a3002204141999019002e018c0268019076e07842db8ea280332fe4206822b08fa48dc01681f0802f001403c8007001e0664083812f0002004c008812502722f045fc92dd09f627644b783d50eda042401880510fce049c0c1924d07a61a5c2b18027095e11fc059918c802300fc81f400f800e00040928079000a0044085838d001e1f743ed81050212088c058812d08b2046a007c0070022042c1c6800f027e0d2c09c868500f21db483a801702120ab400c8ad7029e0edc50a827b0002049409c80050f1e259c96f818b1d46161c4374019800e00440858685001e01e40828019000a17bc000888301ca08dc62094788033001c09f834b02721a1403c876d000a1e3c08081b702b60fec00c4017800e00440858005298e01e2008c00f0002001c0928079000a245c00887dd0fb604140848223016201f2008c007001e04fc09c8437069600140008125029e1a1403c907526a20bb448e8e0910b618cc1228c7b076e1edc08484a70b6e130c3228506801f001c0008125000a0044007801680231f743ed810529560422007c377000e00040928139029e1a1403c80050f1e2f04009801d020a0ccc0079455036a1774279850109f625ac4d890190022058c00d840d076e0ab434e8e0f00a1006e3428001001e001c09c81b5024a2f04a2a84f312d60ddc00280790026007408283330f1e13ec4d890190022058c4ce847d011a04241ce965a802319143248050801f001c09c8001024a001403c8013003a0414199800f0212004409683d301ce04dc9ce81568033362484883dc802f06ac0854013827200140008101030a2afc6d54009879606f2003c007082200bc003800117e6209c20888fb0d2e00240098005029205c400b935d16720d2c06a85e72b92157c0fc85a71cce496c3ad4009803e002400d8018803f007c0098007082223ec5f9802f104e1a5c0028001004a1a7c04a401f8042007c009800708221a1400288fb00361a5c5f991d31a46209c014401f8026001c2088079000a0004599802306962edc2f4838d0106272400f402981b6033a012cbb714d62ce445d8b4e8047245c00980070d0a000452f96990edd00860098eb5122e30dc00384110d0a0dbc015876e801b115c441800c803b40fc6b786c30245004e009935d000d006e00384110d0a23ec352932b1a7e1d045e0807a8013001c20886850002297c5bf84b31c5235b400488f88027004c1c680070822001400088fb0d2e2fcc413801b0032036c0b84019871a006c342800700324cac20888fb17e6159c4138d3f0d2e00144a7909d01b6027a00dc68500324cac003841111f62fcc2b38d3f019a005c01a8b3e8033000400384110d0a23ec5f985671a7e2edc5bf8819001342743b787410d66253c21c80088027001400380cd17e6209c009801900220f4c05180d4800f00140008b5d148600743ee87db161a2d440038b250042033459d80ab00362d8a010c00700021a145ae87a914860e345b1802116a6046499580848043001c002800116ba00743ed8b510fba2c341118038800f01e4002800116ba00743ed8b510fba2c34003903f1ade52ac50284c316a6046457985db0c224bfc079911b0d86360200ec00116ba00143428079019a2cec00e8b250042066c05688f716c6209c0b9865d110606bc246859d1b4d008600e8b250d0a00045ae8a4300aa267c0668b3b000e3cfc03c8005071a2d8ca0682ed0c26008431980890a022d4c13d863d16ae15fc090945916a2209c052864f15e5007652180070d0a000479f8b5d26562974231899b00da27bc0668b3b003a066c8f387270bba23dc57983f9104e008c5a992f72b0a023c90e4023800a01dc0d58b632646102c5ab401d8d0a00040668b3b16ba290c02a932b000e3cfc002838d16c600745a981191032176c1d58b57012618cc9de891d114a10a4413806501a900761c68b630d0a00040668b3b16ba290c02a899f14ba001c79f8005001e2d440088af3182a0064586860d03c6029200cc0c3000900460a5850b08a607aa007c005011a01e2003c00116ba001403c88d3069a0d2c59d8b25000e1ee43ee87db161a2d4481f82691ade00cca5586c30732130c24a8eaf16a5001e1a68351069e234c521800116ba4cac52e87a9084a118c28c899b000e066c39380cb06c6120c2ff40079486000446887a916ba4cac52e806d13de0d441a784250a320154469838d16c6001c5a9811910324b741d580930c66024424e84c5014d001e1a8834f148600041a68b3b06962c943d48b5d26562974212851908fe234c00383630022383c2fd8af300d6003a008c34d167623441a58b2506a20d3c52180010f522d749958a5d084a146423f800711a6001447a94f700e201ac5a8809d15e5001e03c88fb0d2e1aa40128b56800b00141c68011000e12a4002838d005200640a7811d027e17741a5828d003a04bc0838c6708c201a427d401d800a001c25480790032) (ReplayFast.packedGroup 3 0x604ec26e8001005e0302000c003080204ec002800107ce0d542048bf925ba2f04050400580061004204813b02b201e448b8001000600142388003080204ec6b680150d521062002c005207e09fc0914003800a000403c8007024a000c3dc87dd0fb60414084800b0012042a005c0070002049400187dd020a003c083812f033204e403c800b027e005c7c2400b800a00440094003800e1a14000800f020e049409c800d027e0d2c7c2936320ea000c96e84371a22351470483a5002d000e3428007027200040078107001a04fc1a5907526c604bc0cc8125029e01e43b680050f1e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 6 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h26 h42 h58 h59 h61 h64 h96 h117 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u53 := (R u117 Z2700 117)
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
  have u151 := (R Z3536 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z790 u96 96),Z3754,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1485,(R (R (R u42 Z2143 42) u58 58) u170 170)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z2841,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z958,Z3951,Z958,Z958⟩,(R u1 Z1644 1),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z487,(R (R (R Z3184 u58 58) u64 64) u190 190),Z487,Z487⟩,⟨(R u7 Z1122 7),Z4028,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1804,Z2413⟩,⟨⟨(R Z627 u69 69),Z3384,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4129,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u7 Z1962 7),(R (R Z2567 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u117 Z2750 117) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z847 26),Z3868,(R u26 Z847 26),(R u26 Z847 26)⟩,(R (R Z1528 u90 90) u96 96),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u71 Z311 71),Z2875,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z994,Z3971,Z994,Z994⟩,(R u42 Z1698 42),(R u42 Z2336 42)⟩,⟨⟨Z521,(R (R (R Z3236 u59 59) u64 64) u191 191),Z521,Z521⟩,⟨(R u71 Z1156 71),Z4047,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1835,Z2433⟩,⟨⟨(R u70 Z667 70),Z3471,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u26 Z1378 26),Z4147,(R u26 Z1378 26),(R u26 Z1378 26)⟩,(R u71 Z2000 71),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u117 Z2782 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z896 u90 90),Z3912,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1547,(R u42 Z2235 42)⟩,⟨⟨(R u1 Z376 1),Z2905,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,(R Z3989 u96 96),Z1041,Z1041⟩,(R Z1745 u106 106),Z2369⟩,⟨⟨Z559,Z3298,Z559,Z559⟩,⟨Z1196,Z4081,Z1196,Z1196⟩,(R u117 Z1881 117),Z2464⟩,⟨⟨(R u7 Z701 7),Z3546,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1395,Z2035,Z2651⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2813,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z926,Z3932,Z926,Z926⟩,(R Z1581 u96 96),Z2267⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R u122 Z3089 122),(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1086 70),Z4009,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1774,Z2392⟩,⟨⟨Z592,Z3323,Z592,Z592⟩,⟨(R u26 Z1274 26),(R Z4100 u96 96),(R u26 Z1274 26),(R u26 Z1274 26)⟩,(R u6 Z1921 6),(R u57 Z2490 57)⟩,⟨⟨Z745,Z3645,Z745,Z745⟩,(R (R Z1452 u61 61) u157 157),(R u57 (R u42 Z2074 42) 57),Z2667⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2693,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z800 1),Z3773,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1490,Z2188⟩,⟨⟨(R u7 Z293 7),(R u117 Z2846 117),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z973 u148 148),Z3955,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1653 1),Z2311⟩,⟨⟨Z496,Z3198,Z496,Z496⟩,⟨(R u7 Z1129 7),Z4033,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1821 u164 164),Z2418⟩,⟨⟨(R u6 Z635 6),Z3390,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4133,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R u7 Z1971 7),(R u122 Z2582 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2764,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u26 Z854 26),Z3898,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1534,Z2223⟩,⟨⟨Z315,(R (R Z2883 u64 64) u184 184),Z315,Z315⟩,⟨Z1001,Z3975,Z1001,Z1001⟩,Z1705,(R u42 Z2341 42)⟩,⟨⟨Z528,Z3247,Z528,Z528⟩,⟨Z1170,Z4067,Z1170,Z1170⟩,Z1842,Z2437⟩,⟨⟨(R u70 Z674 70),Z3491,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1382,Z4152,Z1382,Z1382⟩,Z2005,Z2630⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u117 Z2786 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3916,Z902,Z902⟩,Z1553,(R u42 Z2239 42)⟩,⟨⟨(R u1 Z383 1),Z2909,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z3995,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1751,(R Z2378 u106 106)⟩,⟨⟨Z567,Z3307,Z567,Z567⟩,⟨(R Z1214 u96 96),Z4086,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1889,Z2471⟩,⟨⟨(R u71 Z714 71),Z3602,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1411,Z2045,Z2655⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2824,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z933,Z3936,Z933,Z933⟩,(R Z1585 u96 96),(R Z2272 u106 106)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),(R u122 Z3093 122),(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨(R u70 Z1095 70),Z4013,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1780,Z2396⟩,⟨⟨(R Z602 u5 5),Z3328,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u26 Z1283 26),Z4105,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R u70 Z1935 70),(R u57 Z2503 57)⟩,⟨⟨Z752,Z3663,Z752,Z752⟩,Z1457,(R u57 Z2081 57),Z2677⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2698,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z808 1),Z3817,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u26 Z1494 26),(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u7 Z297 7),Z2857,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z981,Z3961,Z981,Z981⟩,(R Z1661 u161 161),(R Z2326 u125 125)⟩,⟨⟨Z504,(R u122 Z3203 122),Z504,Z504⟩,⟨(R u71 Z1142 71),Z4038,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1826,Z2422⟩,⟨⟨(R u6 Z644 6),Z3427,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4138,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1977 7),Z2601⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2768,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u26 Z863 26),Z3902,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1538,(R u42 Z2227 42)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2891,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1005,Z3979,Z1005,Z1005⟩,Z1720,(R u42 Z2346 42)⟩,⟨⟨Z537,(R (R Z3260 u123 123) u125 125),Z537,Z537⟩,⟨Z1178,Z4071,Z1178,Z1178⟩,Z1848,Z2444⟩,⟨⟨Z682,Z3501,Z682,Z682⟩,⟨(R u26 Z1387 26),Z4157,(R u26 Z1387 26),(R u26 Z1387 26)⟩,Z2017,(R Z2643 u113 113)⟩⟩,⟨⟨⟨Z163,Z2791,Z163,Z163⟩,⟨Z909,Z3922,Z909,Z909⟩,Z1560,Z2243⟩,⟨⟨(R u65 Z396 65),(R u57 Z2927 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z3999,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1758,Z2383⟩,⟨⟨Z575,(R Z3315 u96 96),Z575,Z575⟩,⟨(R u57 (R u26 Z1226 26) 57),(R Z4090 u96 96),(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R Z1900 u69 69),Z2478⟩,⟨⟨(R u71 Z723 71),Z3611,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1424 u90 90) u96 96),Z2054,Z2659⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u117 Z2833 117),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z942,Z3941,Z942,Z942⟩,Z1595,Z2276⟩,⟨⟨(R (R Z473 u90 90) u106 106),(R Z3103 u123 123),(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u70 Z1102 70),Z4018,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1789,Z2404⟩,⟨⟨Z610,Z3355,Z610,Z610⟩,⟨(R (R (R u26 Z1293 26) u58 58) u154 154),Z4110,(R (R (R u26 Z1293 26) u58 58) u154 154),(R (R (R u26 Z1293 26) u58 58) u154 154)⟩,(R u70 Z1944 70),Z2547⟩,⟨⟨Z761,Z3689,Z761,Z761⟩,(R (R Z1477 u89 89) u125 125),(R u42 Z2126 42),Z2681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z2736 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z824 65),Z3824,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u26 Z1500 26),Z2203⟩,⟨⟨(R u71 Z303 71),Z2863,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z986,Z3965,Z986,Z986⟩,(R (R Z1687 u105 105) u113 113),(R u42 Z2330 42)⟩,⟨⟨Z512,Z3231,Z512,Z512⟩,⟨(R u71 Z1150 71),Z4042,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1831,Z2429⟩,⟨⟨(R u6 Z651 6),Z3445,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4143,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2613⟩⟩,⟨⟨⟨Z88,(R Z2777 u53 53),Z88,Z88⟩,⟨Z878,Z3906,Z878,Z878⟩,Z1543,Z2231⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2900,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u117 Z1034 117),Z3985,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R Z1741 u106 106),Z2358⟩,⟨⟨(R Z552 u140 140),Z3292,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1187,Z4076,Z1187,Z1187⟩,Z1852,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z694 7),Z3521,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u26 Z1391 26),Z4165,(R u26 Z1391 26),(R u26 Z1391 26)⟩,Z2025,Z2647⟩⟩,⟨⟨⟨Z189,Z2805,Z189,Z189⟩,⟨Z919,Z3926,Z919,Z919⟩,Z1575,Z2257⟩,⟨⟨Z421,(R u122 (R u121 Z2974 121) 122),Z421,Z421⟩,⟨(R u6 Z1073 6),Z4003,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1769,Z2387⟩,⟨⟨Z579,Z3319,Z579,Z579⟩,⟨(R u57 Z1234 57),(R Z4095 u96 96),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1914 6),Z2484⟩,⟨⟨(R u71 Z730 71),Z3635,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1434,Z2062,Z2663⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2837,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z950,Z3945,Z950,Z950⟩,(R (R Z1611 u64 64) u160 160),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z480,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z480,Z480⟩,⟨(R u7 Z1113 7),Z4023,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1797,Z2409⟩,⟨⟨Z618,Z3376,Z618,Z618⟩,⟨Z1333,Z4124,Z1333,Z1333⟩,(R u70 Z1950 70),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z772,Z3746,Z772,Z772⟩,Z1481,(R (R (R u42 Z2138 42) u58 58) u170 170),Z2685⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z792,Z3756,Z792,Z792⟩,(R u26 Z1486 26),Z2170⟩,⟨⟨(R u7 Z285 7),(R u117 Z2843 117),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z963,Z3952,Z963,Z963⟩,(R u1 Z1647 1),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z490,(R u122 Z3195 122),Z490,Z490⟩,⟨(R u7 Z1124 7),Z4029,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1806,Z2414⟩,⟨⟨(R Z628 u69 69),Z3385,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4130,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u7 Z1965 7),(R u122 Z2578 122)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u117 (R Z2751 u113 113) 117) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z3895,Z849,Z849⟩,(R (R Z1529 u90 90) u96 96),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 Z312 71),(R (R Z2880 u64 64) u184 184),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z3972,Z998,Z998⟩,Z1699,Z2337⟩,⟨⟨Z522,(R (R (R Z3237 u59 59) u61 61) u191 191),Z522,Z522⟩,⟨Z1158,Z4063,Z1158,Z1158⟩,Z1837,Z2434⟩,⟨⟨(R u70 Z668 70),Z3472,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u26 Z1379 26),Z4149,(R u26 Z1379 26),(R u26 Z1379 26)⟩,(R u71 Z2002 71),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u117 Z2783 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z897 u90 90),(R Z3913 u96 96),(R Z897 u90 90),(R Z897 u90 90)⟩,Z1549,(R u42 Z2236 42)⟩,⟨⟨(R u1 Z377 1),Z2906,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1043 117),(R Z3990 u96 96),(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1746,Z2371⟩,⟨⟨Z560,Z3301,Z560,Z560⟩,⟨Z1202,Z4082,Z1202,Z1202⟩,Z1883,Z2467⟩,⟨⟨(R u7 Z703 7),Z3548,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1400,Z2038,Z2652⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2814,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z928,Z3933,Z928,Z928⟩,(R Z1582 u96 96),Z2268⟩,⟨⟨(R u26 Z433 26),(R u122 Z3090 122),(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1089 70),Z4010,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1775,Z2393⟩,⟨⟨Z596,Z3324,Z596,Z596⟩,⟨(R u26 Z1275 26),(R Z4101 u96 96),(R u26 Z1275 26),(R u26 Z1275 26)⟩,(R u6 Z1923 6),(R u57 Z2496 57)⟩,⟨⟨Z746,Z3647,Z746,Z746⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2076 57),Z2674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2694,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z802 1),Z3810,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u7 Z294 7),(R u117 Z2847 117),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z975 u148 148),Z3956,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1655 1),Z2317⟩,⟨⟨Z500,Z3200,Z500,Z500⟩,⟨(R u7 Z1130 7),Z4034,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1823 u164 164),Z2419⟩,⟨⟨(R u6 Z638 6),Z3422,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1353,Z4134,Z1353,Z1353⟩,(R u7 Z1973 7),(R u122 Z2585 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2765,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u26 Z856 26),Z3899,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1535,(R u42 Z2224 42)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z2884 u64 64) u184 184),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1002,Z3976,Z1002,Z1002⟩,(R u42 Z1707 42),(R u42 Z2342 42)⟩,⟨⟨Z530,Z3257,Z530,Z530⟩,⟨Z1172,Z4068,Z1172,Z1172⟩,Z1845,Z2439⟩,⟨⟨(R u70 Z676 70),Z3495,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1384,Z4154,Z1384,Z1384⟩,Z2011,Z2639⟩⟩,⟨⟨⟨Z141,(R u117 Z2787 117),Z141,Z141⟩,⟨Z903,Z3919,Z903,Z903⟩,Z1555,Z2240⟩,⟨⟨(R u1 Z385 1),Z2910,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1057,Z3996,Z1057,Z1057⟩,Z1752,(R Z2380 u106 106)⟩,⟨⟨Z569,(R Z3312 u96 96),Z569,Z569⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4087,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R u117 Z1890 117),Z2473⟩,⟨⟨(R u71 Z717 71),Z3606,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,Z2048,Z2656⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z2829 u53 53),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z935,Z3937,Z935,Z935⟩,Z1589,(R Z2273 u106 106)⟩,⟨⟨Z448,(R u122 Z3094 122),Z448,Z448⟩,⟨(R u70 Z1097 70),Z4014,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1783,Z2398⟩,⟨⟨(R Z604 u5 5),Z3351,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u26 Z1286 26),Z4106,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R u70 Z1938 70),(R Z2511 u53 53)⟩,⟨⟨Z755,Z3665,Z755,Z755⟩,Z1462,(R u57 Z2083 57),Z2678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2699,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z811 1),Z3818,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1496,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2859,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z982,Z3962,Z982,Z982⟩,(R u65 Z1670 65),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z506,Z3204,Z506,Z506⟩,⟨(R u71 Z1144 71),Z4039,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1828,Z2424⟩,⟨⟨(R u6 Z647 6),Z3430,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4139,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1978 7),Z2606⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2770,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z868,Z3903,Z868,Z868⟩,Z1539,Z2228⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2895,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3980,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1722,(R u42 Z2348 42)⟩,⟨⟨Z538,(R Z3261 u125 125),Z538,Z538⟩,⟨Z1181,Z4073,Z1181,Z1181⟩,Z1849,Z2450⟩,⟨⟨Z686,Z3505,Z686,Z686⟩,⟨(R u26 Z1388 26),Z4162,(R u26 Z1388 26),(R u26 Z1388 26)⟩,Z2019,(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨Z164,Z2792,Z164,Z164⟩,⟨Z911,Z3923,Z911,Z911⟩,Z1571,Z2254⟩,⟨⟨(R u65 Z399 65),(R u57 Z2928 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z4000,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1760,Z2384⟩,⟨⟨Z576,(R Z3316 u96 96),Z576,Z576⟩,⟨(R u57 Z1229 57),(R Z4092 u96 96),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1905,Z2480⟩,⟨⟨(R u71 Z726 71),Z3613,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1427 u90 90) u96 96),Z2059,Z2660⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u117 Z2834 117),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z945,Z3942,Z945,Z945⟩,Z1601,Z2278⟩,⟨⟨Z474,Z3158,Z474,Z474⟩,⟨(R u70 Z1103 70),(R Z4019 u96 96),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1794,Z2406⟩,⟨⟨Z612,Z3372,Z612,Z612⟩,⟨(R (R (R u26 Z1294 26) u58 58) u154 154),Z4111,(R (R (R u26 Z1294 26) u58 58) u154 154),(R (R (R u26 Z1294 26) u58 58) u154 154)⟩,(R u70 Z1946 70),Z2548⟩,⟨⟨Z763,Z3690,Z763,Z763⟩,(R Z1478 u125 125),(R u42 Z2130 42),Z2682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u117 Z2742 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z3825,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1505,Z2205⟩,⟨⟨(R u71 Z308 71),Z2866,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z990,Z3966,Z990,Z990⟩,Z1693,Z2332⟩,⟨⟨Z513,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z513,Z513⟩,⟨(R u71 Z1152 71),Z4044,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1832,Z2430⟩,⟨⟨(R u6 Z653 6),Z3446,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1375,Z4144,Z1375,Z1375⟩,(R u71 Z1994 71),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2778 u53 53),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z3909,Z884,Z884⟩,Z1544,Z2232⟩,⟨⟨Z368,Z2901,Z368,Z368⟩,⟨Z1035,Z3986,Z1035,Z1035⟩,Z1742,Z2359⟩,⟨⟨(R Z553 u140 140),Z3293,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1189,(R Z4077 u96 96),Z1189,Z1189⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z695 7),Z3522,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1392,Z4166,Z1392,Z1392⟩,Z2028,Z2648⟩⟩,⟨⟨⟨Z190,Z2806,Z190,Z190⟩,⟨Z921,Z3927,Z921,Z921⟩,Z1576,Z2258⟩,⟨⟨(R u26 Z424 26),(R u122 (R u121 Z2977 121) 122),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u6 Z1074 6),Z4004,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1771,Z2388⟩,⟨⟨Z580,Z3320,Z580,Z580⟩,⟨(R u57 Z1235 57),(R Z4096 u96 96),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1915 6),Z2485⟩,⟨⟨(R u71 Z732 71),Z3641,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1449 u157 157),(R u57 (R u42 Z2067 42) 57),Z2664⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2838,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z3946,Z951,Z951⟩,(R (R Z1612 u64 64) u160 160),(R Z2298 u173 173)⟩,⟨⟨Z481,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z481,Z481⟩,⟨(R u7 Z1116 7),Z4024,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1798,Z2410⟩,⟨⟨Z619,Z3378,Z619,Z619⟩,⟨Z1334,Z4125,Z1334,Z1334⟩,(R u70 Z1951 70),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z778,Z3749,Z778,Z778⟩,(R u26 Z1482 26),(R (R (R u42 Z2140 42) u58 58) u170 170),Z2686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2691,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z795 1),Z3757,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u26 Z1487 26),Z2181⟩,⟨⟨(R u7 Z286 7),(R u117 Z2844 117),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z964,(R Z3953 u96 96),Z964,Z964⟩,(R u1 Z1649 1),Z2304⟩,⟨⟨Z493,(R u122 Z3196 122),Z493,Z493⟩,⟨(R u7 Z1126 7),Z4030,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1812,Z2415⟩,⟨⟨(R Z632 u69 69),Z3386,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4131,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u7 Z1967 7),Z2579⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u26 Z850 26),Z3896,(R u26 Z850 26),(R u26 Z850 26)⟩,(R (R Z1530 u90 90) u96 96),(R Z2221 u123 123)⟩,⟨⟨(R u71 Z313 71),(R (R Z2881 u64 64) u184 184),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z3973,Z999,Z999⟩,(R u42 Z1701 42),Z2339⟩,⟨⟨Z526,Z3245,Z526,Z526⟩,⟨Z1163,(R Z4064 u96 96),Z1163,Z1163⟩,Z1839,Z2435⟩,⟨⟨(R u70 Z670 70),Z3488,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1380,Z4150,Z1380,Z1380⟩,(R u71 Z2003 71),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u117 Z2784 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,(R Z3914 u96 96),Z898,Z898⟩,Z1550,(R u42 Z2237 42)⟩,⟨⟨(R u1 Z379 1),Z2907,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1045 117),Z3991,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1748,(R Z2376 u106 106)⟩,⟨⟨Z561,Z3302,Z561,Z561⟩,⟨(R Z1210 u96 96),Z4083,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u117 Z1884 117),Z2469⟩,⟨⟨(R u7 Z704 7),Z3550,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1409,Z2042,Z2653⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2815,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z929,Z3934,Z929,Z929⟩,(R Z1583 u96 96),Z2269⟩,⟨⟨(R u42 Z434 42),(R u122 Z3091 122),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1091 70),Z4011,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1777,Z2394⟩,⟨⟨Z599,Z3325,Z599,Z599⟩,⟨(R u26 Z1277 26),Z4103,(R u26 Z1277 26),(R u26 Z1277 26)⟩,(R u6 Z1924 6),(R u57 Z2497 57)⟩,⟨⟨Z749,Z3651,Z749,Z749⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2078 57),Z2675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2695,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z804 1),Z3811,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1492 26),(R Z2192 u171 171)⟩,⟨⟨(R u7 Z295 7),Z2849,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z976 u148 148),Z3959,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1656 1),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z501,(R u122 Z3201 122),Z501,Z501⟩,⟨(R Z1132 u151 151),(R Z4035 u96 96),(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R Z1824 u164 164),Z2420⟩,⟨⟨(R u6 Z641 6),Z3424,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1356,Z4136,Z1356,Z1356⟩,(R u7 Z1974 7),(R Z2590 u113 113)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2766,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z858,Z3900,Z858,Z858⟩,Z1536,(R u42 Z2225 42)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z2885 u64 64) u184 184),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1003,Z3977,Z1003,Z1003⟩,(R u42 Z1710 42),Z2343⟩,⟨⟨Z532,(R (R Z3258 u123 123) u125 125),Z532,Z532⟩,⟨Z1174,Z4069,Z1174,Z1174⟩,Z1846,Z2440⟩,⟨⟨(R u70 Z677 70),Z3498,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1385,Z4155,Z1385,Z1385⟩,Z2012,(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨Z161,(R u117 Z2788 117),Z161,Z161⟩,⟨Z905,Z3920,Z905,Z905⟩,Z1558,Z2241⟩,⟨⟨(R u1 Z386 1),Z2911,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),Z3997,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1754,(R Z2381 u106 106)⟩,⟨⟨Z570,(R Z3313 u96 96),Z570,Z570⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4088,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R u117 Z1892 117),Z2475⟩,⟨⟨(R u71 Z720 71),Z3608,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1422 u90 90) u96 96),Z2049,Z2657⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2830 u53 53),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z937,Z3938,Z937,Z937⟩,Z1590,Z2274⟩,⟨⟨(R (R Z471 u90 90) u106 106),Z3095,(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,⟨(R u70 Z1099 70),Z4015,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1784,Z2399⟩,⟨⟨Z607,Z3352,Z607,Z607⟩,⟨(R (R (R u26 Z1291 26) u58 58) u154 154),Z4107,(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R (R u26 Z1291 26) u58 58) u154 154)⟩,(R u70 Z1940 70),Z2541⟩,⟨⟨Z758,Z3666,Z758,Z758⟩,Z1468,(R u42 Z2122 42),Z2679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u117 Z2729 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z814 u145 145),Z3820,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1497,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u71 Z301 71),Z2860,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z983,Z3963,Z983,Z983⟩,(R u65 Z1673 65),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z507,(R Z3208 u125 125),Z507,Z507⟩,⟨(R u71 Z1146 71),Z4040,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1829,Z2425⟩,⟨⟨(R u6 Z648 6),Z3441,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4140,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1988 71),Z2607⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2771,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z3904,Z872,Z872⟩,Z1540,Z2229⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2896,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3981,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1725,Z2353⟩,⟨⟨(R Z550 u140 140),(R (R Z3263 u123 123) u125 125),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1184,Z4074,Z1184,Z1184⟩,Z1850,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z688 7),Z3517,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u26 Z1389 26),Z4163,(R u26 Z1389 26),(R u26 Z1389 26)⟩,Z2022,(R Z2645 u123 123)⟩⟩,⟨⟨⟨Z187,Z2793,Z187,Z187⟩,⟨Z913,Z3924,Z913,Z913⟩,Z1572,Z2255⟩,⟨⟨(R u65 Z405 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z4001,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1763,Z2385⟩,⟨⟨Z577,Z3317,Z577,Z577⟩,⟨(R u57 Z1231 57),(R Z4093 u96 96),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1909 6),Z2482⟩,⟨⟨(R u71 Z727 71),Z3632,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,Z2060,Z2661⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u117 Z2835 117),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z947,Z3943,Z947,Z947⟩,(R (R Z1609 u64 64) u160 160),Z2280⟩,⟨⟨Z477,Z3178,Z477,Z477⟩,⟨Z1105,Z4020,Z1105,Z1105⟩,Z1795,Z2407⟩,⟨⟨Z613,Z3373,Z613,Z613⟩,⟨(R (R (R u26 Z1295 26) u58 58) u154 154),Z4112,(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R (R u26 Z1295 26) u58 58) u154 154)⟩,(R u70 Z1947 70),Z2551⟩,⟨⟨Z766,Z3696,Z766,Z766⟩,(R (R Z1479 u89 89) u125 125),(R u42 Z2132 42),Z2683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u117 (R Z2747 u113 113) 117) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3854,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1516,Z2214⟩,⟨⟨(R u71 Z309 71),Z2869,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z991,Z3967,Z991,Z991⟩,(R u42 Z1695 42),(R u42 Z2334 42)⟩,⟨⟨Z516,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z516,Z516⟩,⟨(R u71 Z1153 71),Z4045,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1833,Z2431⟩,⟨⟨(R u70 Z661 70),Z3469,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u26 Z1376 26),Z4145,(R u26 Z1376 26),(R u26 Z1376 26)⟩,(R u71 Z1997 71),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u117 Z2780 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z892 u90 90),Z3910,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1545,Z2233⟩,⟨⟨(R u1 Z370 1),Z2902,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1037 117),Z3987,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R Z1743 u106 106),Z2363⟩,⟨⟨Z557,Z3295,Z557,Z557⟩,⟨Z1190,Z4078,Z1190,Z1190⟩,(R (R Z1876 u5 5) u53 53),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 Z697 7),Z3524,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1393,Z4167,Z1393,Z1393⟩,Z2033,Z2649⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2811,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z924,Z3928,Z924,Z924⟩,Z1578,Z2259⟩,⟨⟨(R u42 Z425 42),(R u122 (R (R Z2998 u90 90) u106 106) 122),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u6 Z1076 6),Z4007,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1772,Z2389⟩,⟨⟨Z586,Z3321,Z586,Z586⟩,⟨(R u26 Z1271 26),(R Z4098 u96 96),(R u26 Z1271 26),(R u26 Z1271 26)⟩,(R u6 Z1918 6),Z2486⟩,⟨⟨Z735,Z3642,Z735,Z735⟩,(R (R Z1450 u61 61) u157 157),(R u57 (R u42 Z2070 42) 57),Z2665⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2839,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z952,Z3949,Z952,Z952⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z484,(R (R (R Z3182 u61 61) u64 64) u190 190),Z484,Z484⟩,⟨(R u7 Z1118 7),Z4025,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1799,Z2411⟩,⟨⟨Z622,Z3380,Z622,Z622⟩,⟨Z1336,Z4126,Z1336,Z1336⟩,Z1952,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z786 u96 96),Z3750,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1483,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2692,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z798 1),Z3769,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u26 Z1488 26),Z2185⟩,⟨⟨(R u7 Z287 7),(R u117 Z2845 117),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z972 u148 148),(R Z3954 u96 96),(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1650 1),Z2306⟩,⟨⟨Z495,(R u122 Z3197 122),Z495,Z495⟩,⟨(R u7 Z1127 7),Z4031,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1820 u164 164),Z2416⟩,⟨⟨Z633,Z3388,Z633,Z633⟩,⟨(R (R Z1347 u59 59) u155 155),Z4132,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u7 Z1968 7),(R u122 Z2581 122)⟩⟩,⟨⟨⟨Z35,Z2753,Z35,Z35⟩,⟨Z852,Z3897,Z852,Z852⟩,(R (R Z1533 u90 90) u96 96),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2882 u184 184),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,Z3974,Z1000,Z1000⟩,(R u42 Z1704 42),(R u42 Z2340 42)⟩,⟨⟨Z527,Z3246,Z527,Z527⟩,⟨Z1168,Z4065,Z1168,Z1168⟩,Z1841,Z2436⟩,⟨⟨(R u70 Z673 70),Z3489,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1381,Z4151,Z1381,Z1381⟩,(R u71 Z2004 71),Z2626⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u117 Z2785 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z900,Z3915,Z900,Z900⟩,Z1552,(R u42 Z2238 42)⟩,⟨⟨(R u1 Z382 1),Z2908,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u117 Z1048 117),Z3992,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1749,(R Z2377 u106 106)⟩,⟨⟨Z563,Z3304,Z563,Z563⟩,⟨(R Z1213 u96 96),Z4084,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u117 Z1886 117),Z2470⟩,⟨⟨(R u7 Z706 7),Z3583,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1410,Z2043,Z2654⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2823,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z931,Z3935,Z931,Z931⟩,(R Z1584 u96 96),(R Z2270 u106 106)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),(R u122 Z3092 122),(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u70 Z1093 70),Z4012,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1778,Z2395⟩,⟨⟨(R Z601 u5 5),Z3327,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u26 Z1281 26),Z4104,(R u26 Z1281 26),(R u26 Z1281 26)⟩,(R u6 Z1925 6),(R u57 Z2502 57)⟩,⟨⟨Z751,Z3661,Z751,Z751⟩,Z1456,(R u57 Z2080 57),Z2676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2697,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z806 1),Z3816,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u26 Z1493 26),(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R u7 Z296 7),Z2850,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z977 u148 148),Z3960,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1659 1),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z503,(R u122 Z3202 122),Z503,Z503⟩,⟨(R u71 Z1139 71),Z4036,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1825 u164 164),Z2421⟩,⟨⟨(R u6 Z642 6),Z3425,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1365,Z4137,Z1365,Z1365⟩,(R u7 Z1976 7),Z2594⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2767,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u26 Z860 26),Z3901,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1537,(R u42 Z2226 42)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2890,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1004,Z3978,Z1004,Z1004⟩,Z1716,Z2345⟩,⟨⟨Z534,(R (R Z3259 u123 123) u125 125),Z534,Z534⟩,⟨Z1176,Z4070,Z1176,Z1176⟩,Z1847,Z2442⟩,⟨⟨(R u70 Z679 70),Z3500,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u26 Z1386 26),Z4156,(R u26 Z1386 26),(R u26 Z1386 26)⟩,Z2016,(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨Z162,Z2790,Z162,Z162⟩,⟨Z907,Z3921,Z907,Z907⟩,Z1559,Z2242⟩,⟨⟨(R Z391 u137 137),(R u57 Z2926 57),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1063 6),Z3998,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1757,Z2382⟩,⟨⟨Z574,(R Z3314 u96 96),Z574,Z574⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4089,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R u117 Z1895 117),Z2477⟩,⟨⟨(R u71 Z721 71),Z3610,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1423 u90 90) u96 96),Z2051,Z2658⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2832 u53 53),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z939,Z3940,Z939,Z939⟩,Z1592,(R Z2275 u106 106)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3096,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u70 Z1100 70),Z4017,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1786,Z2401⟩,⟨⟨Z609,Z3353,Z609,Z609⟩,⟨(R (R (R u26 Z1292 26) u58 58) u154 154),Z4109,(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R (R u26 Z1292 26) u58 58) u154 154)⟩,(R u70 Z1941 70),Z2545⟩,⟨⟨Z760,Z3670,Z760,Z760⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2124 42),Z2680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u117 Z2730 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z821 65),Z3823,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u26 Z1499 26),Z2201⟩,⟨⟨(R u71 Z302 71),Z2862,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z984,Z3964,Z984,Z984⟩,(R u65 Z1679 65),Z2329⟩,⟨⟨Z510,Z3211,Z510,Z510⟩,⟨(R u71 Z1148 71),Z4041,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1830,Z2427⟩,⟨⟨(R u6 Z650 6),Z3443,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1373 u123 123),Z4141,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1991 71),Z2610⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2776 u53 53),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z3905,Z875,Z875⟩,Z1541,Z2230⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2897,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1032,Z3982,Z1032,Z1032⟩,Z1731,Z2357⟩,⟨⟨(R Z551 u140 140),Z3291,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1186,Z4075,Z1186,Z1186⟩,Z1851,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u7 Z691 7),Z3519,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u26 Z1390 26),Z4164,(R u26 Z1390 26),(R u26 Z1390 26)⟩,Z2023,(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨Z188,Z2794,Z188,Z188⟩,⟨Z916,Z3925,Z916,Z916⟩,Z1573,Z2256⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u122 (R u121 Z2973 121) 122),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1071 6),Z4002,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1768,Z2386⟩,⟨⟨Z578,Z3318,Z578,Z578⟩,⟨(R u57 Z1232 57),(R Z4094 u96 96),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1912 6),Z2483⟩,⟨⟨(R u71 Z729 71),Z3633,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1431,Z2061,Z2662⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u117 Z2836 117),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z949,Z3944,Z949,Z949⟩,(R (R Z1610 u64 64) u160 160),Z2283⟩,⟨⟨Z478,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z478,Z478⟩,⟨Z1110,Z4022,Z1110,Z1110⟩,Z1796,Z2408⟩,⟨⟨Z616,Z3375,Z616,Z616⟩,⟨Z1322,Z4123,Z1322,Z1322⟩,(R u70 Z1949 70),Z2560⟩,⟨⟨Z769,Z3743,Z769,Z769⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2135 42),Z2684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u117 (R Z2748 u113 113) 117) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z3866,Z845,Z845⟩,Z1517,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u71 Z310 71),Z2872,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z992,Z3968,Z992,Z992⟩,Z1696,(R u42 Z2335 42)⟩,⟨⟨Z519,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z519,Z519⟩,⟨(R u71 Z1155 71),Z4046,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1834,Z2432⟩,⟨⟨(R u70 Z664 70),Z3470,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u26 Z1377 26),Z4146,(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R u71 Z1999 71),(R Z2617 u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u117 Z2781 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z895 u90 90),Z3911,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1546,(R u42 Z2234 42)⟩,⟨⟨(R u1 Z373 1),Z2903,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u117 Z1039 117),Z3988,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R Z1744 u106 106),Z2365⟩,⟨⟨Z558,Z3296,Z558,Z558⟩,⟨Z1193,Z4080,Z1193,Z1193⟩,Z1879,Z2462⟩,⟨⟨(R u7 Z700 7),Z3545,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1394,Z2034,Z2650⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2812,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3931,Z925,Z925⟩,Z1579,Z2266⟩,⟨⟨(R u42 Z428 42),Z3052,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u6 Z1077 6),Z4008,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1773,Z2390⟩,⟨⟨Z590,Z3322,Z590,Z590⟩,⟨(R u26 Z1272 26),(R Z4099 u96 96),(R u26 Z1272 26),(R u26 Z1272 26)⟩,(R u6 Z1920 6),Z2487⟩,⟨⟨Z739,Z3644,Z739,Z739⟩,(R (R Z1451 u61 61) u157 157),(R u57 (R u42 Z2072 42) 57),Z2666⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2840,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z957,Z3950,Z957,Z957⟩,Z1640,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z486,(R (R (R Z3183 u58 58) u61 61) u190 190),Z486,Z486⟩,⟨(R u7 Z1120 7),Z4026,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1800,Z2412⟩,⟨⟨Z625,Z3382,Z625,Z625⟩,⟨Z1339,Z4128,Z1339,Z1339⟩,Z1958,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z789 u96 96),Z3752,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1484,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314595 ok2314595)
