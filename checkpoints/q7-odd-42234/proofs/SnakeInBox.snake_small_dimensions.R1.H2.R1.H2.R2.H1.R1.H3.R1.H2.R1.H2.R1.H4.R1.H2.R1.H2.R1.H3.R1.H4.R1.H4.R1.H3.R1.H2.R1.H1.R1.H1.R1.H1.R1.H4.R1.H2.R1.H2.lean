import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2475951 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 129758144315562) (lf 155655) (lf 155655)) (node (lf 3422855203) (lf 3195205) (lf 3422855203) (lf 3422855203)) (node (lf 11584825526706189451290) (lf 119860189937736) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 121510599237781)) (node (node (lf 385055) (lf 1974385) (lf 385055) (lf 385055)) (node (lf 89464347826474012186542088) (lf 3375473) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 3825606689) (lf 121510733373595)) (node (node (lf 47832446984211) (lf 140203773386943) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906218149) (lf 16644087928) (lf 15906218149) (lf 15906218149)) (lf 44535120453701) (lf 140202833862863)) (node (node (lf 2214830107) (lf 3178785) (lf 2214830107) (lf 2214830107)) (node (lf 12685058197) (lf 17046683665) (lf 12685058197) (lf 12685058197)) (lf 5436465227) (lf 13208364209366475784230))) (node (node (node (lf 873787397950718084) (lf 893005) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3557072931) (lf 3342667) (lf 3557072931) (lf 3557072931)) (node (lf 4094124085) (lf 123159664394326) (lf 4094124085) (lf 4094124085)) (lf 1540278906820018198)) (node (node (lf 270353) (lf 16175177961) (lf 270353) (lf 270353)) (node (lf 6789194545579406164104) (lf 3375485) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 6241869853)) (node (node (lf 7896026202252887867526) (lf 3227907) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819243183) (lf 12483354682) (lf 12819243183) (lf 12819243183)) (lf 119311039013001) (lf 1585320401457348688)) (node (node (lf 12684894365) (lf 3457321) (lf 12684894365) (lf 12684894365)) (node (lf 105015642742935) (lf 98967321215016) (lf 105015642742935) (lf 105015642742935)) (lf 16040714443) (lf 66528037642343))) (node (node (node (lf 1237127) (lf 69826572574799) (lf 1237127) (lf 1237127)) (node (lf 30239321546787) (lf 3490135) (lf 30239321546787) (lf 30239321546787)) (node (lf 1564735) (lf 139653010145376) (lf 1564735) (lf 1564735)) (lf 136904298930391)) (node (node (lf 5570256915) (lf 16644735156) (lf 5570256915) (lf 5570256915)) (node (lf 129204361732267) (lf 1089543) (lf 129204361732267) (lf 129204361732267)) (lf 117111747322053) (lf 1008927827197329612)) (node (node (lf 88520954912905) (lf 3244301) (lf 88520954912905) (lf 88520954912905)) (node (lf 91882494582086001678942224) (lf 16107233392) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129206509478091) (lf 843875)) (node (node (lf 6375858207) (lf 3375413) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136281) (lf 116560312827956) (lf 66524279136281) (lf 66524279136281)) (lf 123709085573321) (lf 136905372803303))) (node (node (node (lf 630829) (lf 132507192058063) (lf 630829) (lf 630829)) (node (lf 100617059360931) (lf 3391845) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 9150593986187843240088)) (node (node (lf 83418980732527781374738436) (lf 25502253148) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234859) (lf 13422862408) (lf 7315234859) (lf 7315234859)) (lf 113812943986883) (lf 52232909938767)) (node (node (lf 50031738707987) (lf 3227927) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840787) (lf 14227767313) (lf 3959840787) (lf 3959840787)) (lf 7315529805) (lf 7315431461)) (node (node (lf 6509830175) (lf 3522875) (lf 6509830175) (lf 6509830175)) (node (lf 136901614297257) (lf 128655075131446) (lf 136901614297257) (lf 136901614297257)) (lf 5839151171) (lf 59930565173323)))) (node (node (node (node (lf 548883) (lf 7584194667) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 3227975) (lf 6644097059) (lf 6644097059)) (node (lf 105015911211163) (lf 131954818023496) (lf 105015911211163) (lf 105015911211163)) (lf 121510330671253)) (node (node (lf 1302673) (lf 62129722499121) (lf 1302673) (lf 1302673)) (node (lf 101716168335525) (lf 3482023) (lf 101716168335525) (lf 101716168335525)) (lf 1441185969377509408) (lf 122060556427418)) (node (node (lf 87421443301523) (lf 17114734817) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719403) (lf 1187847) (lf 3288719403) (lf 3288719403)) (lf 12101532526851584983048) (lf 122610245099679)) (node (node (lf 2214830101) (lf 3359011) (lf 2214830101) (lf 2214830101)) (node (lf 31339772796951) (lf 100065759117336) (lf 31339772796951) (lf 31339772796951)) (lf 5302214727) (lf 131407143297191))) (node (node (node (lf 303109) (lf 131957302051020) (lf 303109) (lf 303109)) (node (lf 3557138469) (lf 3342673) (lf 3557138469) (lf 3557138469)) (node (lf 4094074909) (lf 136353804124246) (lf 4094074909) (lf 4094074909)) (lf 122610110881943)) (node (node (lf 1319057) (lf 16175145169) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123400) (lf 3473789) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4899512387) (lf 6510321741)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 14228185172) (lf 16040452267) (lf 16040452267)) (lf 8560262138234951729288) (lf 1585320401323032608)) (node (node (lf 14832607389) (lf 3195179) (lf 14832607389) (lf 14832607389)) (node (lf 855785096552431766) (lf 116559507521576) (lf 855785096552431766) (lf 855785096552431766)) (lf 8781650092566125297862) (lf 66527500754985))) (node (node (node (lf 40134926082057) (lf 61030076833839) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540153895) (lf 3490139) (lf 56628540153895) (lf 56628540153895)) (node (lf 8523341883) (lf 139653412798566) (lf 8523341883) (lf 8523341883)) (lf 136903762043033)) (node (node (lf 10403111059) (lf 991288) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 1187973) (lf 102816082649251) (lf 102816082649251)) (lf 954875284611965060) (lf 995415378645057692)) (node (node (lf 7969714099905612644488) (lf 3162383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030833321) (lf 17046757502) (lf 132503030833321) (lf 132503030833321)) (lf 120410416439491) (lf 7181492323)) (node (node (lf 12819112095) (lf 3506485) (lf 12819112095) (lf 12819112095)) (node (lf 31339638497305) (lf 126455917625396) (lf 31339638497305) (lf 31339638497305)) (lf 132505178579145) (lf 136904835915945))) (node (node (node (lf 1679505) (lf 140203773485287) (lf 1679505) (lf 1679505)) (node (lf 6715398561535624495238) (lf 3539301) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866527) (lf 1794139)) (node (node (lf 117108525670547) (lf 208914457788476) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009381) (lf 14362386518) (lf 4094009381) (lf 4094009381)) (lf 127007486189767) (lf 69825364451359)) (node (node (lf 102815008792731) (lf 3424537) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834789) (lf 14630469649) (lf 33538661834789) (lf 33538661834789)) (lf 14027432139) (lf 1603340847549022244)) (node (node (lf 6509830169) (lf 3375425) (lf 6509830169) (lf 6509830169)) (node (lf 136901614280857) (lf 109963645616186) (lf 136901614280857) (lf 136901614280857)) (lf 102157552558725185994768402) (lf 13355938164705535475786)))) (node (node (node (node (lf 1335429) (lf 7315742765) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 3424585) (lf 11208532131) (lf 11208532131)) (node (lf 103366643761306) (lf 119860995244116) (lf 103366643761306) (lf 103366643761306)) (lf 1761367)) (node (node (lf 1433735) (lf 111225344864161882050265136) (lf 1433735) (lf 1433735)) (node (lf 97318121824393) (lf 3424627) (lf 97318121824393) (lf 97318121824393)) (lf 5033730115) (lf 1810525)) (node (node (lf 118208171548823) (lf 17047683296) (lf 118208171548823) (lf 118208171548823)) (node (lf 3154468903) (lf 10201653272) (lf 3154468903) (lf 3154468903)) (lf 110514274869385) (lf 140202699579551)) (node (node (lf 6241361941) (lf 3309861) (lf 6241361941) (lf 6241361941)) (node (lf 93694038668630720082395158) (lf 117657945423896) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7449731143) (lf 127558852591782))) (node (node (node (lf 1351813) (lf 1957999) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 3424597) (lf 99517413499043) (lf 99517413499043)) (node (lf 4094074925) (lf 128657491050586) (lf 4094074925) (lf 4094074925)) (lf 118761685827734)) (node (node (lf 1543675923) (lf 8892402629997261095088) (lf 1543675923) (lf 1543675923)) (node (lf 58827026571307) (lf 3383707) (lf 58827026571307) (lf 58827026571307)) (lf 46734412161093) (lf 105180088500219139439820828)) (node (node (lf 10330428896601853558792) (lf 3514795) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8781505959783715651750) (lf 14630838362) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979623499) (lf 15101321377)) (node (node (lf 2214846487) (lf 3457325) (lf 2214846487) (lf 2214846487)) (node (lf 31339772813353) (lf 126455112319016) (lf 31339772813353) (lf 31339772813353)) (lf 53331750395977) (lf 7584161833))) (node (node (node (lf 6198790635083801870468) (lf 69826438291503) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88858040197222780681601030) (lf 3342687) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8523341871) (lf 136355548954736) (lf 8523341871) (lf 8523341871)) (lf 136903762026697)) (node (node (lf 46730922074131) (lf 2040025) (lf 46730922074131) (lf 46730922074131)) (node (lf 837765199746654370) (lf 11275378728) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834058006599) (lf 53332690034767)) (node (node (lf 7969822190145161560200) (lf 3293455) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3691421747) (lf 11275477032) (lf 3691421747) (lf 3691421747)) (lf 981897982156300482) (lf 7181459491)) (node (node (lf 14966579355) (lf 3424567) (lf 14966579355) (lf 14966579355)) (node (lf 8120639529) (lf 139650057355316) (lf 8120639529) (lf 8120639529)) (lf 8855378520966094717072) (lf 132506789159081))) (node (node (node (lf 1417373) (lf 140203773485231) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 3457383) (lf 1384489) (lf 1384489)) (lf 1144019321196298414) (lf 52232909905947)) (node (node (lf 6641530511650192507012) (lf 210015244632158) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686315) (lf 15033475168) (lf 11879686315) (lf 11879686315)) (lf 127008023044291) (lf 105785658228184424664121374)) (node (node (lf 120409073885339) (lf 3162395) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339638464533) (lf 15435874321) (lf 31339638464533) (lf 31339638464533)) (lf 14027432133) (lf 61029942616103)) (node (node (lf 123705863938201) (lf 3522881) (lf 123705863938201) (lf 123705863938201)) (node (lf 1116994424494424216) (lf 123157785346106) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 51132995510293) (lf 13355938164155175485482)))) (node (node (node (node (lf 1597575) (lf 7584194637) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 3195211) (lf 1351717) (lf 1351717)) (node (lf 4094124077) (lf 131955623329876) (lf 4094124077) (lf 4094124077)) (lf 52232641372183)) (node (node (lf 1695919) (lf 16175194349) (lf 1695919) (lf 1695919)) (node (lf 97318121808009) (lf 3252619) (lf 97318121808009) (lf 97318121808009)) (lf 6644392003) (lf 53332555816989)) (node (node (lf 118209782145171) (lf 3162371) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449468967) (lf 12080701492) (lf 7449468967) (lf 7449468967)) (lf 128107132035269) (lf 1843297)) (node (node (lf 10537361557) (lf 3309863) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835849238) (lf 128653061865496) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966989007) (lf 7584161895))) (node (node (node (lf 188423) (lf 62129856929839) (lf 188423) (lf 188423)) (node (lf 810740302977712260) (lf 3359063) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 103916332548268) (lf 126458870415456) (lf 103916332548268) (lf 103916332548268)) (lf 119311441764553)) (node (node (lf 1812127763) (lf 203416228479026) (lf 1812127763) (lf 1812127763)) (node (lf 10994520702001000833058) (lf 3506559) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926090784102505085681668) (lf 121510733455565)) (node (node (lf 101715631349911) (lf 3211529) (lf 101715631349911) (lf 101715631349911)) (node (lf 7583703087) (lf 15436144742) (lf 7583703087) (lf 7583703087)) (lf 12175328513094859710530) (lf 15101304993)) (node (node (lf 4228112411) (lf 3309873) (lf 4228112411) (lf 4228112411)) (node (lf 3825655833) (lf 139649252048936) (lf 3825655833) (lf 3825655833)) (lf 101553310987325458780586000) (lf 66528037642313))) (node (node (node (lf 368657) (lf 140203907735787) (lf 368657) (lf 368657)) (node (lf 127004935774371) (lf 3473761) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705567) (lf 123709622395033)) (node (node (lf 46731190542357) (lf 16711884985) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944579064422562) (lf 12214902838) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687883331) (lf 69825498701911)) (node (node (lf 32437539397651) (lf 3195157) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959873587) (lf 12215001142) (lf 3959873587) (lf 3959873587)) (lf 5436448843) (lf 7315677221)) (node (node (lf 8191210140627843104918) (lf 3178809) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974313) (lf 117659958689846) (lf 101717107974313) (lf 101717107974313)) (lf 6107603027) (lf 1117020816129196200))) (node (node (node (lf 253969) (lf 9372026984762366017710) (lf 253969) (lf 253969)) (node (lf 57727649128485) (lf 3457387) (lf 57727649128485) (lf 57727649128485)) (lf 4228358193) (lf 12765561280206010400794)) (node (node (lf 47830433718291) (lf 1720444884026638398) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686309) (lf 15704563818) (lf 11879686309) (lf 11879686309)) (lf 8486466154191170060422) (lf 123710025195679)) (node (node (lf 120409073868947) (lf 3490077) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464594523139899412) (lf 16107044881) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480325) (lf 13208364209916567371846)) (node (node (lf 1008894837687255184) (lf 3424579) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 34638576115755) (lf 136351925076026) (lf 34638576115755) (lf 34638576115755)) (lf 12544200348022960848916) (lf 131407411765419))))) (node (node (node (node (node (lf 286727) (lf 130857655943338) (lf 286727) (lf 286727)) (node (lf 6644080675) (lf 3342661) (lf 6644080675) (lf 6644080675)) (node (lf 11584834533905444192282) (lf 123158724870216) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14564368581)) (node (node (lf 647199) (lf 62129856946225) (lf 647199) (lf 647199)) (node (lf 89464347826477860678582280) (lf 3408241) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1441185969646010416) (lf 122610245001371)) (node (node (lf 47832447049751) (lf 140203706269886) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906349229) (lf 17046683653) (lf 15906349229) (lf 15906349229)) (lf 57729796874311) (lf 140202833862815)) (node (node (lf 1946378261) (lf 3211553) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163456660) (lf 17046839422) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436465223) (lf 131407277777095))) (node (node (node (lf 1089541) (lf 892973) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 3178833) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094124077) (lf 126458199326806) (lf 4094124077) (lf 4094124077)) (lf 1540282755446259734)) (node (node (lf 401425) (lf 132507057856689) (lf 401425) (lf 401425)) (node (lf 8560118009301034123428) (lf 3391869) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 111063963566275) (lf 53332555767885)) (node (node (lf 7896026205551489900678) (lf 3260675) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040468655) (lf 13422362631) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769540) (lf 1585320401457348640)) (node (node (lf 14832378013) (lf 3506473) (lf 14832378013) (lf 14832378013)) (node (lf 104465954168998) (lf 100066832859176) (lf 104465954168998) (lf 104465954168998)) (lf 14966972615) (lf 62129454243913))) (node (node (node (lf 1368199) (lf 69826572574767) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 3539287) (lf 56627600613411) (lf 56627600613411)) (node (lf 4228341815) (lf 128658296356966) (lf 4228341815) (lf 4228341815)) (lf 123709622509721)) (node (node (lf 82814444134824463330082835) (lf 2039929) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102815948431523) (lf 1106053) (lf 102815948431523) (lf 102815948431523)) (lf 918844288368394372) (lf 8265136760400524181660)) (node (node (lf 119307817394325) (lf 3260685) (lf 119307817394325) (lf 119307817394325)) (node (lf 97318524526761) (lf 16643981319) (lf 97318524526761) (lf 97318524526761)) (lf 120410282221763) (lf 876643)) (node (node (lf 86441664369572614550798358) (lf 3391797) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 3825639465) (lf 117659824472116) (lf 3825639465) (lf 3825639465)) (lf 132505178595529) (lf 132506789404873))) (node (node (node (lf 9887797121271134814212) (lf 132507192058031) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338427555) (lf 3424613) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309471) (lf 9150562459341049888920)) (node (node (lf 86321931657363) (lf 25502253116) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703013) (lf 14227767301) (lf 3288703013) (lf 3288703013)) (lf 118210990497987) (lf 69825364451415)) (node (node (lf 10404224882845128286226) (lf 3277079) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 92484965266054652776169490) (lf 14228267092) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6241755205) (lf 1603340847951921220)) (node (node (lf 2214830105) (lf 3277119) (lf 2214830105) (lf 2214830105)) (node (lf 136901614297241) (lf 131953610063926) (lf 136901614297241) (lf 136901614297241)) (lf 5839151123) (lf 59930565173291)))) (node (node (node (node (lf 548899) (lf 62129722712109) (lf 548899) (lf 548899)) (node (lf 3422904355) (lf 3342663) (lf 3422904355) (lf 3422904355)) (node (lf 104466222637226) (lf 136352864600136) (lf 104466222637226) (lf 104466222637226)) (lf 14832803989)) (node (node (lf 1433745) (lf 62129454063665) (lf 1433745) (lf 1433745)) (node (lf 92919941079177) (lf 3539313) (lf 92919941079177) (lf 92919941079177)) (lf 1441184869865881632) (lf 999920078253801626)) (node (node (lf 100615582834835) (lf 16712081633) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719399) (lf 1105937) (lf 3288719399) (lf 3288719399)) (lf 12101532530700077023240) (lf 140202699612367)) (node (node (lf 4093911069) (lf 3178789) (lf 4093911069) (lf 4093911069)) (node (lf 34638307680295) (lf 102264782405656) (lf 34638307680295) (lf 34638307680295)) (lf 6375989323) (lf 130857454854342))) (node (node (node (lf 565253) (lf 131957302050988) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 3342675) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 499765) (lf 139652339056726) (lf 499765) (lf 499765)) (lf 122609976533143)) (node (node (lf 1450129) (lf 16175145137) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034107016) (lf 3506557) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734412128323) (lf 6510321693)) (node (node (lf 13745439023113) (lf 3416479) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226791) (lf 14362001415) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443769480) (lf 15101321437)) (node (node (lf 8117414157133615939732) (lf 3244331) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104465886920854) (lf 117659019165736) (lf 104465886920854) (lf 104465886920854)) (lf 1712209) (lf 57731273269289))) (node (node (node (lf 79790579942186610048679940) (lf 69826438324303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003266595) (lf 3277149) (lf 56628003266595) (lf 56628003266595)) (node (lf 4228309039) (lf 131957099724906) (lf 4228309039) (lf 4228309039)) (lf 123709622493385)) (node (node (lf 84672462880915) (lf 8121024568) (lf 84672462880915) (lf 84672462880915)) (node (lf 129204361715875) (lf 10200743941) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 1008927826794610844)) (node (node (lf 7969822190145161576596) (lf 3211535) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 797232803100295312) (lf 10200743953) (lf 797232803100295312) (lf 797232803100295312)) (lf 129206509461699) (lf 6913024067)) (node (node (lf 14966595743) (lf 3522869) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119913) (lf 128654940913716) (lf 66524279119913) (lf 66524279119913)) (lf 132506252353741) (lf 128108608430249))) (node (node (node (lf 1286277) (lf 131407411994831) (lf 1286277) (lf 1286277)) (node (lf 8486285992611741450374) (lf 3359079) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833775) (lf 52233044189259)) (node (node (lf 99516339658901) (lf 208914457788476) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234853) (lf 14630469637) (lf 7315234853) (lf 7315234853)) (lf 127008023060679) (lf 69825364418639)) (node (node (lf 120407194837147) (lf 3473689) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834773) (lf 14630920282) (lf 33538661834773) (lf 33538661834773)) (lf 13758980293) (lf 1603340847951675428)) (node (node (lf 87046200935750735069642768) (lf 3408193) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136901614182553) (lf 116560715481146) (lf 136901614182553) (lf 136901614182553)) (lf 1744981) (lf 13355938164705535475754)))) (node (node (node (node (lf 1597573) (lf 7315742797) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 3457353) (lf 11476967587) (lf 11476967587)) (node (lf 104466155389082) (lf 123159530176596) (lf 104466155389082) (lf 104466155389082)) (lf 52232641470535)) (node (node (lf 1695879) (lf 13577312605488510795824) (lf 1695879) (lf 1695879)) (node (lf 128104984289447) (lf 3473779) (lf 128104984289447) (lf 128104984289447)) (lf 5570601027) (lf 53332555817045)) (node (node (lf 118209782161559) (lf 17047617760) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243499) (lf 11274616839) (lf 4228243499) (lf 4228243499)) (lf 114912455614601) (lf 8265145767599913156766)) (node (node (lf 6241624093) (lf 3326245) (lf 6241624093) (lf 6241624093)) (node (lf 11437260579666835947558) (lf 119856968712216) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449862223) (lf 1071984270166769830))) (node (node (node (lf 1613957) (lf 62129856929895) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 3473749) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074909) (lf 131956025983066) (lf 4094074909) (lf 4094074909)) (lf 999917878962077846)) (node (node (lf 1812111379) (lf 811091) (lf 1812111379) (lf 1812111379)) (node (lf 58827831877675) (lf 3408255) (lf 58827831877675) (lf 58827831877675)) (lf 5167980613) (lf 123709890978005)) (node (node (lf 10330428900450345598984) (lf 3547567) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1450033) (lf 15033171975) (lf 1450033) (lf 1450033)) (lf 58829979639883) (lf 15101305049)) (node (node (lf 4228128799) (lf 3178801) (lf 4228128799) (lf 4228128799)) (node (lf 31339772813337) (lf 128654135607336) (lf 31339772813337) (lf 31339772813337)) (lf 62127843418185) (lf 8121032777))) (node (node (node (lf 7379382255801213173892) (lf 110620845065368920025317422) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811084653856798556166) (lf 3375457) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523341855) (lf 139654083887216) (lf 8523341855) (lf 8523341855)) (lf 119311307448473)) (node (node (lf 46731190509587) (lf 2039993) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053937981860438178) (lf 12080021509) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151028807) (lf 69825498701915)) (node (node (lf 1269787) (lf 3326223) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 12080021521) (lf 3959857203) (lf 3959857203)) (lf 1053955576194228418) (lf 7047241797)) (node (node (lf 12819095703) (lf 3473719) (lf 12819095703) (lf 12819095703)) (node (lf 8120639513) (lf 102266795671606) (lf 8120639513) (lf 8120639513)) (lf 8855446076609906966672) (lf 136904835670185))) (node (node (node (lf 1679517) (lf 140203773452495) (lf 1679517) (lf 1679517)) (node (lf 26940786663461) (lf 3359083) (lf 26940786663461) (lf 26940786663461)) (lf 1144019321196298398) (lf 12765570287955625001034)) (node (node (lf 7822230220957683957892) (lf 210015244632126) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11611234469) (lf 15435874309) (lf 11611234469) (lf 11611234469)) (lf 127008023109831) (lf 123710025195735)) (node (node (lf 102815008776339) (lf 3195163) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782372) (lf 15436226662) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832771277) (lf 61029808365607)) (node (node (lf 725166411895472272) (lf 3547567) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1531963) (lf 126456320278586) (lf 1531963) (lf 1531963)) (lf 1531274456545771588) (lf 131407546245323)))) (node (node (node (node (lf 1335443) (lf 7584194605) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 3244363) (lf 29139809902627) (lf 29139809902627)) (node (lf 499771) (lf 136353669906516) (lf 499771) (lf 499771)) (lf 1540282755446358086)) (node (node (lf 927837191354318982) (lf 16175194345) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160357) (lf 3449251) (lf 128105521160357) (lf 128105521160357)) (lf 97322144410151951708749891) (lf 51133398294605)) (node (node (lf 118209782210711) (lf 3187075) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449600047) (lf 12214255623) (lf 7449600047) (lf 7449600047)) (lf 114912455598217) (lf 53332690051153)) (node (node (lf 12684861595) (lf 3375401) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579116744491030) (lf 131951596797976) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040730831) (lf 8121032807))) (node (node (node (lf 319495) (lf 69826572574823) (lf 319495) (lf 319495)) (node (lf 810742502000967812) (lf 3408215) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 103916332548252) (lf 128657893703776) (lf 103916332548252) (lf 103916332548252)) (lf 136903762043093)) (node (node (lf 3422740499) (lf 2040021) (lf 3422740499) (lf 3422740499)) (node (lf 10994736874783114616866) (lf 3539327) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 112713432342723) (lf 121510733455517)) (node (node (lf 119307817394327) (lf 3227913) (lf 119307817394327) (lf 119307817394327)) (node (lf 3288703017) (lf 15704342535) (lf 3288703017) (lf 3288703017)) (lf 12175328519692063703115) (lf 15101272225)) (node (node (lf 6375596059) (lf 3162419) (lf 6375596059) (lf 6375596059)) (node (lf 8120639543) (lf 100067638165556) (lf 8120639543) (lf 8120639543)) (lf 101553901283135817486237712) (lf 66528037642281))) (node (node (node (lf 630801) (lf 132507192090831) (lf 630801) (lf 630801)) (node (lf 100617059377319) (lf 3490145) (lf 100617059377319) (lf 100617059377319)) (lf 69823216672815) (lf 136904298930329)) (node (node (lf 46732801155093) (lf 16712016089) (lf 46732801155093) (lf 46732801155093)) (node (lf 1417261) (lf 12482723845) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 53332690001951)) (node (node (lf 50029725442067) (lf 3227925) (lf 50029725442067) (lf 50029725442067)) (node (lf 3691405347) (lf 12482723857) (lf 3691405347) (lf 3691405347)) (lf 5167996997) (lf 6644342821)) (node (node (lf 1318945) (lf 3359035) (lf 1318945) (lf 1318945)) (node (lf 101717107974297) (lf 119858981978166) (lf 101717107974297) (lf 101717107974297)) (lf 5704933443) (lf 1117024664621220008))) (node (node (node (lf 385041) (lf 8855513644349823500462) (lf 385041) (lf 385041)) (node (lf 89462576903014139050622984) (lf 3285391) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4228358177) (lf 12765570287405265141786)) (node (node (lf 30238650343447) (lf 17114718431) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685025453) (lf 16107044869) (lf 12685025453) (lf 12685025453)) (lf 8486466157489772093574) (lf 123710025162959)) (node (node (lf 837756402579759250) (lf 3522845) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608667668) (lf 16107315312) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 13208364209916567371814)) (node (node (lf 1335331) (lf 3457347) (lf 1335331) (lf 1335331)) (node (lf 11584834534455804051498) (lf 139650460008506) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1531274456545656852) (lf 130857723322570))))) (node (node (node (node (node (lf 548871) (lf 1941613) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 3162439) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559963) (lf 126457259802696) (lf 105016045559963) (lf 105016045559963)) (lf 14564368533)) (node (node (lf 647215) (lf 62129856913489) (lf 647215) (lf 647215)) (node (lf 89464347826477860678565896) (lf 3441009) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1441185969646010400) (lf 122060556427466)) (node (node (lf 84022336846697872777953286) (lf 17114800369) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8707709976289488486564) (lf 17046741118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12101532530700077023300) (lf 122610245099727)) (node (node (lf 4093878299) (lf 3244321) (lf 4093878299) (lf 4093878299)) (node (lf 1499191) (lf 92369177608216) (lf 1499191) (lf 1499191)) (lf 6376005711) (lf 131407277777063))) (node (node (node (lf 73733) (lf 132507057873101) (lf 73733) (lf 73733)) (node (lf 3020234789) (lf 3211601) (lf 3020234789) (lf 3020234789)) (node (lf 4094124061) (lf 128657222615126) (lf 4094124061) (lf 4094124061)) (lf 12617996332616565440534)) (node (node (lf 663569) (lf 16175177937) (lf 663569) (lf 663569)) (node (lf 8560081976655523119240) (lf 3416479) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1613893) (lf 6510321749)) (node (node (lf 7896026205551422750854) (lf 3293443) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11745452199) (lf 13422878792) (lf 11745452199) (lf 11745452199)) (lf 7969930299079227113608) (lf 12986944728738600452128)) (node (node (lf 12684861589) (lf 3522857) (lf 12684861589) (lf 12684861589)) (node (lf 104465954168982) (lf 102265856147496) (lf 104465954168982) (lf 104465954168982)) (lf 16040714439) (lf 62129454243881))) (node (node (node (lf 1630343) (lf 69826438324327) (lf 1630343) (lf 1630343)) (node (lf 30239724216359) (lf 3359067) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228341807) (lf 131956831289446) (lf 4228341807) (lf 4228341807)) (lf 136903762043081)) (node (node (lf 10134659219) (lf 991336) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 1187845) (lf 129204227498147) (lf 129204227498147)) (lf 954873085387358340) (lf 1008927827197329564)) (node (node (lf 101715094446217) (lf 3293453) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030849709) (lf 16644104312) (lf 132503030849709) (lf 132503030849709)) (lf 129206375243971) (lf 811075)) (node (node (lf 10805829787) (lf 3424565) (lf 10805829787) (lf 10805829787)) (node (lf 3825639449) (lf 119858847760436) (lf 3825639449) (lf 3825639449)) (lf 132506252353743) (lf 132506789404841))) (node (node (node (lf 1286289) (lf 140203907735759) (lf 1286289) (lf 1286289)) (node (lf 127005875298467) (lf 3457381) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866551) (lf 9150593986187843141784)) (node (node (lf 99516071190675) (lf 25502122044) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094042157) (lf 14228168788) (lf 4094042157) (lf 4094042157)) (lf 127007083520195) (lf 52232909938719)) (node (node (lf 10404368998033204142098) (lf 3326231) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 14362001425) (lf 1482805) (lf 1482805)) (lf 7315497029) (lf 1603340847951921188)) (node (node (lf 53328528777241) (lf 3309887) (lf 53328528777241) (lf 53328528777241)) (node (lf 101716973658265) (lf 136351656640566) (lf 101716973658265) (lf 101716973658265)) (lf 6107586627) (lf 61030076801099)))) (node (node (node (node (lf 9518817198302440767492) (lf 893035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644129827) (lf 3375433) (lf 6644129827) (lf 6644129827)) (node (lf 104466222637210) (lf 139651399532616) (lf 104466222637210) (lf 104466222637210)) (lf 14295802005)) (node (node (lf 1695889) (lf 13577312605488510992464) (lf 1695889) (lf 1695889)) (node (lf 128104447402149) (lf 3359091) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 120960977551514)) (node (node (lf 118207768879251) (lf 139654621692128) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228259887) (lf 1187975) (lf 4228259887) (lf 4228259887)) (lf 12101532530700077006856) (lf 140202699612319)) (node (node (lf 6241394717) (lf 3195173) (lf 6241394717) (lf 6241394717)) (node (lf 30239992635415) (lf 109961363914776) (lf 30239992635415) (lf 30239992635415)) (lf 7449731147) (lf 130857454854310))) (node (node (node (lf 1122437) (lf 130307833036972) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 3375445) (lf 95119098552483) (lf 95119098552483)) (node (lf 499757) (lf 123159932829786) (lf 499757) (lf 499757)) (lf 122060287959238)) (node (node (lf 1712273) (lf 132506789224625) (lf 1712273) (lf 1712273)) (node (lf 1400875) (lf 3539325) (lf 1400875) (lf 1400875)) (lf 5167947843) (lf 6241820749)) (node (node (lf 18143619768329) (lf 3449251) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040452263) (lf 14362402902) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443753096) (lf 15101321433)) (node (node (lf 1302559) (lf 3260715) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 119858042454056) (lf 1515577) (lf 1515577)) (lf 53331750412361) (lf 8121098345))) (node (node (node (lf 79791760605864921497911300) (lf 69826438324271) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540137507) (lf 3162463) (lf 56628540137507) (lf 56628540137507)) (node (lf 4228309023) (lf 136355146301546) (lf 4228309023) (lf 4228309023)) (lf 136904298930389)) (node (node (lf 1220629) (lf 8121024568) (lf 1220629) (lf 1220629)) (node (lf 129205167055019) (lf 10201636888) (lf 129205167055019) (lf 129205167055019)) (lf 47833655337027) (lf 1826911)) (node (node (lf 7969822186296669536392) (lf 3244303) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1080961229026328720) (lf 10201735192) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 129207314800843) (lf 6913024035)) (node (node (lf 10671579287) (lf 3359031) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119897) (lf 131953475846196) (lf 66524279119897) (lf 66524279119897)) (lf 132506252353737) (lf 136905372803273))) (node (node (node (lf 1417349) (lf 131407411994799) (lf 1417349) (lf 1417349)) (node (lf 8486322024707362447494) (lf 3408231) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551833759) (lf 51133398278171)) (node (node (lf 117108525703317) (lf 2089087) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315365933) (lf 14630821978) (lf 7315365933) (lf 7315365933)) (lf 118211393151171) (lf 69825364418591)) (node (node (lf 102814874558611) (lf 3490073) (lf 102814874558611) (lf 102814874558611)) (node (lf 29140480991253) (lf 15033171985) (lf 29140480991253) (lf 29140480991253)) (lf 14832738507) (lf 1892455)) (node (node (lf 88521357631641) (lf 3440961) (lf 88521357631641) (lf 88521357631641)) (node (lf 1116994424628740264) (lf 117660227125306) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 51132995624981) (lf 13355938164705535279146)))) (node (node (node (node (lf 1204359) (lf 7315742765) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 3490121) (lf 11476983971) (lf 11476983971)) (node (lf 1548349) (lf 126458065109076) (lf 1548349) (lf 1548349)) (lf 52232641470487)) (node (node (lf 1433759) (lf 13577312605488242360368) (lf 1433759) (lf 1433759)) (node (lf 128105521160359) (lf 3506547) (lf 128105521160359) (lf 128105521160359)) (lf 5033746499) (lf 53332555817037)) (node (node (lf 100615985488019) (lf 139654621692128) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468971) (lf 11275395112) (lf 7449468971) (lf 7449468971)) (lf 128107668906183) (lf 9371954918371161129118)) (node (node (lf 85837127663781805736280084) (lf 3211559) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579666835947542) (lf 123155503644696) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027448523) (lf 130857387475110))) (node (node (node (lf 1105927) (lf 69826572574827) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 3490133) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103916399665325) (lf 136354072559706) (lf 103916399665325) (lf 103916399665325)) (lf 122060220711062)) (node (node (lf 3422724115) (lf 811059) (lf 3422724115) (lf 3422724115)) (node (lf 58827831894059) (lf 3441023) (lf 58827831894059) (lf 58827831894059)) (lf 5704851525) (lf 123709890977997)) (node (node (lf 10330428900450345582600) (lf 3383707) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3288719405) (lf 15033491552) (lf 3288719405) (lf 3288719405)) (lf 58829979607107) (lf 123709890961569)) (node (node (lf 6375612447) (lf 3211569) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136309) (lf 131952670539816) (lf 66524279136309) (lf 66524279136309)) (lf 62128917192781) (lf 8121032745))) (node (node (node (lf 7379454313395251101828) (lf 110621361574202983892762670) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218610196643) (lf 3408225) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823216705591) (lf 139654620758136) (lf 69823216705591) (lf 69823216705591)) (lf 136903762026649)) (node (node (lf 46732801122323) (lf 16712016089) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944579064430763) (lf 12080685108) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687899719) (lf 53332690034719)) (node (node (lf 32437673631771) (lf 3522835) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557187619) (lf 12080783412) (lf 3557187619) (lf 3557187619)) (lf 1053962173398212802) (lf 7047241765)) (node (node (lf 14966579351) (lf 3506487) (lf 14966579351) (lf 14966579351)) (node (lf 66524279021593) (lf 109963377180726) (lf 66524279021593) (lf 66524279021593)) (lf 8855446076609906933904) (lf 1117024664621465800))) (node (node (node (lf 1679533) (lf 140203773452463) (lf 1679533) (lf 1679533)) (node (lf 57727112241189) (lf 3391851) (lf 57727112241189) (lf 57727112241189)) (lf 1144019321196232862) (lf 12765570287955625000986)) (node (node (lf 7822230220957885309060) (lf 210015244501054) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12684992683) (lf 15436128358) (lf 12684992683) (lf 12684992683)) (lf 7896134315035445444742) (lf 123710025195727)) (node (node (lf 120407194820755) (lf 3244315) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782356) (lf 15704342545) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906513101) (lf 56631493189671)) (node (node (lf 1008894837821505680) (lf 3359043) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 34638710399027) (lf 128655343566906) (lf 34638710399027) (lf 34638710399027)) (lf 1531274456545771540) (lf 131407546245291)))) (node (node (node (node (lf 1597587) (lf 7584194637) (lf 1597587) (lf 1597587)) (node (lf 2751766563) (lf 3260747) (lf 2751766563) (lf 2751766563)) (node (lf 33539064504365) (lf 139652204838996) (lf 33539064504365) (lf 33539064504365)) (lf 12617996332616565440534)) (node (node (lf 1187857) (lf 16175194321) (lf 1187857) (lf 1187857)) (node (lf 101716705222793) (lf 3187075) (lf 101716705222793) (lf 101716705222793)) (lf 13356277955) (lf 6241869909)) (node (node (lf 6715326495144419672198) (lf 3195139) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702699) (lf 12214919222) (lf 11879702699) (lf 11879702699)) (lf 128107668906181) (lf 53332689952801)) (node (node (lf 14832345243) (lf 3408169) (lf 14832345243) (lf 14832345243)) (node (lf 105015777091751) (lf 136349643374616) (lf 105015777091751) (lf 105015777091751)) (lf 13893198023) (lf 7047274569))) (node (node (node (lf 581639) (lf 62129856897103) (lf 581639) (lf 581639)) (node (lf 810742502202318980) (lf 3424599) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 103916332482716) (lf 131956428636256) (lf 103916332482716) (lf 103916332482716)) (lf 119311441764505)) (node (node (lf 5570224147) (lf 2039989) (lf 5570224147) (lf 5570224147)) (node (lf 96218878664867) (lf 57349) (lf 96218878664867) (lf 96218878664867)) (lf 117111478853827) (lf 123709890928845)) (node (node (lf 119307280507017) (lf 3178765) (lf 119307280507017) (lf 119307280507017)) (node (lf 7583703085) (lf 15704580202) (lf 7583703085) (lf 7583703085)) (lf 113813212455107) (lf 15101206689)) (node (node (lf 4228112407) (lf 3195187) (lf 4228112407) (lf 4228112407)) (node (lf 31339772715033) (lf 102266661453876) (lf 31339772715033) (lf 31339772715033)) (lf 101553901350691461298487312) (lf 62129453998121))) (node (node (node (lf 368669) (lf 132507192090799) (lf 368669) (lf 368669)) (node (lf 127005338443943) (lf 3514795) (lf 127005338443943) (lf 127005338443943)) (lf 69823216672799) (lf 136903761928345)) (node (node (lf 46732801187861) (lf 16712016057) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703019) (lf 12483338298) (lf 3288703019) (lf 3288703019)) (lf 98530627489893313900199942) (lf 69825498701903)) (node (node (lf 50031738724379) (lf 3277077) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405331) (lf 13422362641) (lf 3691405331) (lf 3691405331)) (lf 5436448837) (lf 7315726405)) (node (node (lf 2214846493) (lf 3391803) (lf 2214846493) (lf 2214846493)) (node (lf 136901614297269) (lf 123157516910646) (lf 136901614297269) (lf 136901614297269)) (lf 5704933395) (lf 1925227))) (node (node (node (lf 647185) (lf 9372026984762365821102) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582308) (lf 3309935) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4228259873) (lf 122610379350219)) (node (node (lf 47830836387863) (lf 17114718399) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906250925) (lf 16107217008) (lf 15906250925) (lf 15906250925)) (lf 8486466157489704943750) (lf 140202833862871)) (node (node (lf 981871590655615122) (lf 3408159) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685090997) (lf 16643981329) (lf 12685090997) (lf 12685090997)) (lf 8707854109071898132676) (lf 13208337187768711561254)) (node (node (lf 2617548835) (lf 3490115) (lf 2617548835) (lf 2617548835)) (node (lf 11584834534455804051482) (lf 116561655005256) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 121510599237829) (lf 130857723322538))))) (node (node (node (node (node (lf 286739) (lf 7584194667) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 3211591) (lf 3422871587) (lf 3422871587)) (node (lf 103916399583387) (lf 128656283091016) (lf 103916399583387) (lf 103916399583387)) (lf 14832804037)) (node (node (lf 9961593105864873607174) (lf 62129856716849) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121824421) (lf 3457393) (lf 97318121824421) (lf 97318121824421)) (lf 1441185969645944864) (lf 999920078253801626)) (node (node (lf 84023517438318590189256710) (lf 17114800353) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1433647) (lf 139271) (lf 1433647) (lf 1433647)) (lf 99135754491495030974873608) (lf 140202699612375)) (node (node (lf 6241361947) (lf 3277089) (lf 6241361947) (lf 6241361947)) (node (lf 31339772796967) (lf 98966247473176) (lf 31339772796967) (lf 31339772796967)) (lf 7449747535) (lf 128108608413863))) (node (node (node (lf 172037) (lf 132507057873069) (lf 172037) (lf 172037)) (node (lf 3557105701) (lf 3244369) (lf 3557105701) (lf 3557105701)) (node (lf 4094074925) (lf 131955757547606) (lf 4094074925) (lf 4094074925)) (lf 122610110881991)) (node (node (lf 1187977) (lf 16175177905) (lf 1187977) (lf 1187977)) (node (lf 8560118005452542083208) (lf 3441021) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734143692867) (lf 53332555767837)) (node (node (lf 1253401) (lf 3326211) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 14227767303) (lf 12819226795) (lf 12819226795)) (lf 8560226109437932765320) (lf 1585320401457250336)) (node (node (lf 14832345237) (lf 3162411) (lf 14832345237) (lf 14832345237)) (node (lf 101167352037526) (lf 109962437656616) (lf 101167352037526) (lf 101167352037526)) (lf 16040845519) (lf 66527500755017))) (node (node (node (lf 1122313) (lf 61030076833871) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 3391835) (lf 56628003282983) (lf 56628003282983)) (node (lf 4228341791) (lf 136354877866086) (lf 4228341791) (lf 4228341791)) (lf 119311441666201)) (node (node (lf 10403094675) (lf 8121024568) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 1089553) (lf 129205167038635) (lf 129205167038635)) (lf 954875284410613892) (lf 1008927827197264028)) (node (node (lf 6789122479188201341064) (lf 3326221) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030849705) (lf 17046683655) (lf 132503030849705) (lf 132503030849705)) (lf 129207314784459) (lf 811043)) (node (node (lf 10805829783) (lf 3473717) (lf 10805829783) (lf 10805829783)) (node (lf 8120639541) (lf 123157382692916) (lf 8120639541) (lf 8120639541)) (lf 123709085556937) (lf 136904835915977))) (node (node (node (lf 1417361) (lf 140203907735727) (lf 1417361) (lf 1417361)) (node (lf 127005875364007) (lf 3506533) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866543) (lf 9150593986187708924056)) (node (node (lf 117108257235091) (lf 208914457788476) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315267629) (lf 14362001413) (lf 7315267629) (lf 7315267629)) (lf 118211393167559) (lf 69825364451407)) (node (node (lf 87421711769747) (lf 3408153) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339638579221) (lf 14362484822) (lf 31339638579221) (lf 31339638579221)) (lf 7315628109) (lf 1603338648525766692)) (node (node (lf 6509830173) (lf 3350935) (lf 6509830173) (lf 6509830173)) (node (lf 136901614280873) (lf 139650191573046) (lf 136901614280873) (lf 136901614280873)) (lf 6107586579) (lf 61030076801067)))) (node (node (node (node (lf 1204357) (lf 7315742797) (lf 1204357) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 3408201) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 855787295844155546) (lf 117661971955796) (lf 855787295844155546) (lf 855787295844155546)) (lf 990910679573102740)) (node (node (lf 1302663) (lf 13577312605488510992432) (lf 1302663) (lf 1302663)) (node (lf 101716705222823) (lf 3391859) (lf 101716705222823) (lf 101716705222823)) (lf 4765294659) (lf 122060489179290)) (node (node (lf 100615985504407) (lf 17047683312) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449485359) (lf 10200743943) (lf 7449485359) (lf 7449485359)) (lf 128106595147973) (lf 140202699579599)) (node (node (lf 4093878293) (lf 3227941) (lf 4093878293) (lf 4093878293)) (node (lf 34638307581975) (lf 116558433779736) (lf 34638307581975) (lf 34638307581975)) (lf 6375989319) (lf 1071984270166769830))) (node (node (node (lf 1220741) (lf 131957301805228) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 3391829) (lf 99517145063587) (lf 99517145063587)) (node (lf 499741) (lf 126458467762266) (lf 499741) (lf 499741)) (lf 122060287959190)) (node (node (lf 1204243) (lf 16174948529) (lf 1204243) (lf 1204243)) (node (lf 32438747504683) (lf 3359103) (lf 32438747504683) (lf 32438747504683)) (lf 5704818755) (lf 6241820701)) (node (node (lf 10330428900450345598996) (lf 3482023) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040583343) (lf 14630469639) (lf 16040583343) (lf 16040583343)) (lf 1663051) (lf 15101321425)) (node (node (lf 2214846491) (lf 3309867) (lf 2214846491) (lf 2214846491)) (node (lf 3825655861) (lf 123156577386536) (lf 3825655861) (lf 3825655861)) (lf 62128917192783) (lf 7584161865))) (node (node (node (lf 110512261243017) (lf 69826438291535) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540203047) (lf 3318163) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341879) (lf 139653681234026) (lf 8523341879) (lf 8523341879)) (lf 123709622493337)) (node (node (lf 29138736029715) (lf 2040041) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167022243) (lf 11274616837) (lf 129205167022243) (lf 129205167022243)) (lf 56629748359235) (lf 53332690034775)) (node (node (lf 7969822190145161576584) (lf 3260687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1080961229026295952) (lf 11274616849) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 129207314768067) (lf 7181459523)) (node (node (lf 12819095707) (lf 3408183) (lf 12819095707) (lf 12819095707)) (node (lf 3825541145) (lf 136351522422836) (lf 3825541145) (lf 3825541145)) (lf 8265082710607389065360) (lf 136905372803241))) (node (node (node (lf 1679493) (lf 140203773485263) (lf 1679493) (lf 1679493)) (node (lf 8486322024707295297670) (lf 3424615) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 860289795624386718) (lf 52232909905995)) (node (node (lf 117110136316053) (lf 69826438225983) (lf 117110136316053) (lf 117110136316053)) (node (lf 90673421238059478307651620) (lf 15033171973) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127007486173379) (lf 105784551419033653416149022)) (node (node (lf 120407060603027) (lf 3522841) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286629) (lf 15033573472) (lf 33538930286629) (lf 33538930286629)) (lf 15906480331) (lf 61029942616135)) (node (node (lf 123705863954585) (lf 3473729) (lf 123705863954585) (lf 123705863954585)) (node (lf 1116994424628740248) (lf 119859250413626) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 46734814781461) (lf 13355929156955920744490)))) (node (node (node (node (lf 1335431) (lf 925805) (lf 1335431) (lf 1335431)) (node (lf 93469629776035) (lf 3162443) (lf 93469629776035) (lf 93469629776035)) (node (lf 4094124085) (lf 128657088397396) (lf 4094124085) (lf 4094124085)) (lf 47834326425623)) (node (node (lf 1695903) (lf 13577312604388730732592) (lf 1695903) (lf 1695903)) (node (lf 128104447402121) (lf 3539315) (lf 128104447402121) (lf 128104447402121)) (lf 5570617411) (lf 6510321755)) (node (node (lf 118208171532435) (lf 16644964576) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243495) (lf 12080021511) (lf 4228243495) (lf 4228243495)) (lf 128106595147913) (lf 9371954918370892693662)) (node (node (lf 10805813403) (lf 3227943) (lf 10805813403) (lf 10805813403)) (node (lf 11437233557518980268054) (lf 126454038577176) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027448519) (lf 1908841))) (node (node (node (lf 73735) (lf 62129856929871) (lf 73735) (lf 73735)) (node (lf 774711505958748292) (lf 3539285) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 103916399665309) (lf 139652607492186) (lf 103916399665309) (lf 103916399665309)) (lf 123709622509781)) (node (node (lf 5570207763) (lf 679987) (lf 5570207763) (lf 5570207763)) (node (lf 58827831861283) (lf 3473791) (lf 58827831861283) (lf 58827831861283)) (lf 5704884293) (lf 123709890977949)) (node (node (lf 101715094462613) (lf 3178761) (lf 101715094462613) (lf 101715094462613)) (node (lf 3288719401) (lf 15435874311) (lf 3288719401) (lf 3288719401)) (lf 12175256455500821782594) (lf 15101305041)) (node (node (lf 2080595991) (lf 3244337) (lf 2080595991) (lf 2080595991)) (node (lf 3825655849) (lf 136350717116456) (lf 3825655849) (lf 3825655849)) (lf 62128917192777) (lf 7047028777))) (node (node (node (lf 237585) (lf 132507192090855) (lf 237585) (lf 237585)) (node (lf 100616656707747) (lf 3440993) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705583) (lf 136904298930377)) (node (node (lf 29139004497941) (lf 16712016057) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944578930204834) (lf 12214255621) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 47834057990211) (lf 53332690001999)) (node (node (lf 50029859676187) (lf 3178773) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557187603) (lf 12214255633) (lf 3557187603) (lf 3557187603)) (lf 1679437) (lf 7315677253)) (node (node (lf 14966841503) (lf 3522871) (lf 14966841503) (lf 14966841503)) (node (lf 94300641405253634983526424) (lf 116560447045686) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 5839167571) (lf 1117024664621465768))) (node (node (node (lf 918828892453732484) (lf 9372026984762366017742) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31339370061861) (lf 3441003) (lf 31339370061861) (lf 31339370061861)) (lf 1144019320927797406) (lf 12765570287955624935450)) (node (node (lf 1237015) (lf 1720444884026638398) (lf 1237015) (lf 1237015)) (node (lf 15906218155) (lf 15704342533) (lf 15906218155) (lf 15906218155)) (lf 8486430125394151096454) (lf 140202833862875)) (node (node (lf 120409073901723) (lf 3277083) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363446580124630417428) (lf 15704662122) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738501) (lf 61029808136231)) (node (node (lf 1008894837821472912) (lf 3391811) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 33539064487979) (lf 131953878499386) (lf 33539064487979) (lf 33539064487979)) (lf 1531270608053633044) (lf 130307900137643)))) (node (node (node (node (lf 1597603) (lf 7584194605) (lf 1597603) (lf 1597603)) (node (lf 3020202019) (lf 3293515) (lf 3020202019) (lf 3020202019)) (node (lf 33539064504349) (lf 119861129461846) (lf 33539064504349) (lf 33539064504349)) (lf 1540282755446358038)) (node (node (lf 139273) (lf 16175194289) (lf 139273) (lf 139273)) (node (lf 128105521225897) (lf 3219847) (lf 128105521225897) (lf 128105521225897)) (lf 13624713411) (lf 51133398294557)) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702695) (lf 12482723847) (lf 11879702695) (lf 11879702695)) (lf 128106595131529) (lf 53332555735073)) (node (node (lf 10805813397) (lf 3424553) (lf 10805813397) (lf 10805813397)) (node (lf 105015777091735) (lf 139648178307096) (lf 105015777091735) (lf 105015777091735)) (lf 14966972619) (lf 7047274537))) (node (node (node (lf 1122439) (lf 62129856897071) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 3473751) (lf 1368103) (lf 1368103)) (node (lf 103915929829532) (lf 136354475212896) (lf 103915929829532) (lf 103915929829532)) (lf 123709622509769)) (node (node (lf 3422773267) (lf 1745077) (lf 3422773267) (lf 3422773267)) (node (lf 102816082665643) (lf 1105925) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 123709890928797)) (node (node (lf 119309428007063) (lf 3195149) (lf 119309428007063) (lf 119309428007063)) (node (lf 7583703081) (lf 16107044871) (lf 7583703081) (lf 7583703081)) (lf 120410416455883) (lf 8302034753247350751392)) (node (node (lf 6375596055) (lf 3227955) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136297) (lf 109963242962996) (lf 66524279136297) (lf 66524279136297)) (lf 114912858317001) (lf 66527500509225))) (node (node (node (lf 630813) (lf 140203907735783) (lf 630813) (lf 630813)) (node (lf 127005875314855) (lf 3375461) (lf 127005875314855) (lf 127005875314855)) (lf 96114251522628260181950494) (lf 9150593986187843240136)) (node (node (lf 83417800140907063963435012) (lf 16711884985) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3020251173) (lf 13422362629) (lf 3020251173) (lf 3020251173)) (lf 98531217785703672605851654) (lf 69825498701855)) (node (node (lf 50031738740763) (lf 3211543) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840803) (lf 13422960712) (lf 3959840803) (lf 3959840803)) (lf 6241787981) (lf 7315726373)) (node (node (lf 2214846489) (lf 3440955) (lf 2214846489) (lf 2214846489)) (node (lf 101717107875993) (lf 126456051843126) (lf 101717107875993) (lf 101717107875993)) (lf 6107619411) (lf 61030211084331))) (node (node (node (lf 647175) (lf 9372026984762097385646) (lf 647175) (lf 647175)) (node (lf 89464347790445215167578120) (lf 3342703) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 4094107681) (lf 122610379350171)) (node (node (lf 47832447000599) (lf 17114587327) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992677) (lf 16643981317) (lf 12684992677) (lf 12684992677)) (lf 1646665) (lf 123710025162911)) (node (node (lf 1286173) (lf 3522847) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 16644186232) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 13208364209916567142438)) (node (node (lf 2885984291) (lf 3178821) (lf 2885984291) (lf 2885984291)) (node (lf 11584834534455803985946) (lf 117661166649416) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14832836821) (lf 1071986469458493610))))))
set_option maxRecDepth 524288 in
private def p2475951 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3e1c78aff126233b2699c8f51a5f353c4704931875a03dc1d783c315ae2b3c6978ae711760e941d38ae30882097c2158af312622bbc485890715f62c0c6428d331a9f341c5504d2f88fa2b2c07b8ac5157e19246b74d2b9b3a1df2676cd2b15fd270e3cb87c71b350e3e57f88bd15a603dc1c789c315de242c4838afb1606353c2208cec938722f46c78ad2871f22f4569847d159600a401383e307d6237456b8acf06a20ddc4e089c3126a24ac557899d13d60e3c581844f1a5e23cc11f824910621e34579438f805200944828afb067e09ec1c78db18856120a6d7c6d91b51363e45d8ae308561a946c74dad9b221da26c7c029004e363a6d5c42b1a0536a622788f49b4f135436c8da59af2368e67b861a9b432a6c51e4d9f994a186a51ccab11471367666f8a5e9b3734045794d9789aa1de26b8c3cd119111f623e8aff1ad70f4c4644d678b0a359a526ca9d149934fe01580271a7d354e1c784889a870f04464495394a224a6043892912a511f66b5847c99b310841fe4a2f9b2223c223eccd901fe03dc56b8a2f15de242c4838afb1606350c6958029004e0094215837b1a9e270c220847d125626741d283ab07c208fc6a94d439a5610ac6b84a2f83d2009c012813512ce24ac5178d4299b32b9c07b8cd911a2365a6ccca2f154a29526cbcac5157e0ee41e283cf15ae2b4c5678d4b19ce096c318862f0b46075c04d4d41893a13da676c44f074a2b5a66ccae701ee00ac013802519da2c0c4838aef03d204d44b38969125624b45178a571b2e33646a04d978d9a1c1c391869715d533b6676844101ee113c56b8d9591a60e92698c84f11e133b6573802b004e009467686410c762bbc6ca8ae299db009c0128ced1606241c57781e9026a25a449689ed090a10ac6954ced95ce03dc45d8ae31b2e2bbc6768d311459365e0158027004a36560f4813512ce24ac5178d3e9a6324d45578d310c5d364e0bc8412934b24cc4d2499f9536267a6c8cd0714bd363e1bd8d8d9b1223926c5caaf126a297c3b34d01805600a46804d8998e22712498c6a5126235426c3cc711461361641d8d838e821de26c0c7410ef935fe3a0883b0f321dea6bec25f0f1935ee232840c9af31b6447a4d7789d61e2a6bac25f1a3135ce6838a529ae300a40138025026a0dec6b289669adf18bc31883a7074a075c2d18d6d8656026a6b5c3c51a5524c651a88e512622aaa6b4cd6513d5359e2c388f09acb2a944e14ced99da2bac6b1c6f30c5d29865528a609ac3323c4cd496d94ba25b267dccfb1571357e4228780939b273455889e892e32a744b84d5d91ea164c4794d5b8e0e1a224a5c08702ca252c4b9ca9f12e5356640b879919b5355e30d859111e1355649a8aaf11e9354e13d8ace9a9f00a4013842b06f627044e18d4f1389354601580271a99353e49a892b125a2abc4f58aa711e6120c44188e29a9b175c2fb4d4b87ba0e924d0c41b11c924be49789a09a9322e44e08ab11519351e3828d458a9a1a3a6a1c02b004e22ec6a0cae31a7f1a942fd4d3d89e218d269dcaa5154534e634b892b1546239269bcd07138134d612f83a699db00ac0138cec9a67242c479883b15f534c636688f49a5f00a4013835106ee0e4c696cc8f138134ae45e8ad29a531b4c47a4d278d9a18ba692c6370dfa18ba691c7090c6934861f083a69a3f153c3474d1d8d661a224e5c9331395346e49a8aaf11e534661ec83a69a2f24c451a4d15925629843b34d138bee29965328a89146534461bb8d0f946a343652e89c89a172a945174d099962271a683cab1155d341638386349a071a5c4724d018e821d9a4cbca99132d33fe1fd89db926a276a67ec029004e0dda675c4eb19d533ee2848a159262285267cc4db0c36164c3bc4cf7947a2a6c55a4cf589d61e42504ca99141133ce26a850899e3177c37084db0c3533be30d84cb0f2133b62ec85f699d718e43184ce98bb22b8a673c3dd074d339627587c70f21338e4bb89ad94f626b2670c35308420dca66fcab114d5337625a876699b71d043b24cd98c7618ba66bc351155e2ad449a892d138227a44e88375090a04a41ca4cd586120ae2660c5a51981334e43a85a5013533461678802999f1d0c40387ea999b09643e487909997215c4014cc98e8620343f44cc78e86203464187e9198b2a84661cab114e53306197809a997f20cc61c4cbd8ade1a3265dc103020231e265ccb9501b62f1a65bc9d314e32a245384cb588d21c444814cb382f21a22658c92f14c932be07f8394995b12d42f94ca5994a28e2655c91f01aa32a648e800c994f24ac51785f4994b24d45164c91801a08a46484ca38ffa200c181856f00ed32861958216993f252c49fc063123e24fa64ec8330ef5326e48d80d5123324640064c998a9e200264bc0d5192b0374649c00d1923018c48c8a9d1279323e55889cc991b252454e8a2299171534644c70b0d09321e22a88f2990b205c641c42b11c53206275862c98ff12d46014c7d89c231ee2a484a298f309341278c77801a021c48e8a9f129531d64a5808698e72384638c92d154d31be24f87fa98db09643c84c6b822618c2634c7a1118d319e275825f0f2131963d688c698c7013c1534c618776232262fc7a1118931765e487a11799316e1e88ba298b30eec1e38bba98af315c623879918a1315e3cd87ad1889) (ReplayFast.packedGroup 6 0x399c10c8e2f16a13c9621580db078a37ac5538a9b146227141ba88b70be93c8e78c8b7f00ca01a4790c8bb0d953c7e40b8d851e3b3b144704a119536284278ccb6700ca01a476788c91e323a8c3654f1b8c72320278cce610e6618bc0898df49e2f062c3914e898e9221147444f15954e27441ca4dbd906236f24ebc9f313ad3c4e54d8ab511e53c4653887789e1f215c6f94f0d803a032471f4f0b969a044c5ac4f09803a13c408e86349e0f1d0440b8df89e0b205c4704f03896a17ea780c3bb118d3bfe22088f29df316dc364c1e90e511b0e03280690d861b2275cc4d51cf3186c3bc8e7194e228fa686c7970f9e39c2361ced70d86019403486c71cf2343474c8b7a9a1b242c5bf83c71d46343273cc06500d21b1c5b586911df239e477f8b7e9cf3242c73c8b7b16ce1ebc3cc8eb89dff3be43cb80ad0d86019403486c716d6029c34887b318ca1e6c5af8b7b16e614ac48484cb09d62e0c5b386e30bbe3bec77ec8e1147a2a9a77dc0ad0156201440688b110ae2dda73cc5df00ce01a4485890716f620bc5c188170dc623845508ab1148a2abc33988f11c9214bc73c4ef991763bde4638b7e9deb09643c64ef380920a02778c8310ff53bbe41888f29ddb11041d14a3d953628f430d4eeb95122a1a738ce710ef539762db85049a1b39745aa46c38e661b0a51aca351a1a0dd2774c44911e53b9e4038ee29dcb368c4784ee38e861d924a6c94d010d1b0e03280690bfe1b0a770cd730e453b7e1ea8e0316a13b763d38b7294b7297452d4edb9012238276cc01d02f238fa766ccc50fd524ae4958aa311c139867308ecd1daf22ec5bf4d8d9b1a0dca76acaa711c93b4e0f48e5b1d8f3b1c3914ed18842239272ec3bb07a639ac5ac8b4d021603bc72e4ecf98c22d62765cecb08193b366b58b4d1cc202a40538e690bfe182c0a84ecb882a2392764c79711893b1e51c8a529d8b337c5504ec391ca089c760caad13960dca75fcaaf1d7b2ac45404ebb90fe1fea75ccb731d222d7a75bcd4f11c93ad66a788f09cbf02b405387970f66397a759c42b1d631c8c4728eaf9a762952756c0a9014e044c1f1814e9d571f245a84ea990663a9e3a487789d4b0d441b94e5189963942751c0a9014e0eb41dd83d316b22d34089863d029d3a860898dc89d3f11ec3914e9d844e336a74dcb7f1d331eb44624e97906223c2496ca6f125a2ad44784e9584e6223a749c7b9118924d649a8aaf1b513a4605680a71d1f13ac3e386450a553a360f487229d17036c1bb4e8984921dea743c5b70e413a162278da907263a0e55a89d195362742740cab51cff2a6c5374e7d844e0dcc6848cdc9cf72ae468b85f29cf320c43fd8b769cef044c0a74e75948229744ea4e7394762a945474e7184922d42737c5d709aa12d430d8ca50be539b605680a7011a2c340348ac909fa131c2934e6b8152029c1d683d3029e2d32734c3ad1191367e6cf8e449ccf10ac732c22706f5398e19f82829cc301a4032872b0d95397e2968b5e9cbb02a40538089161a047c09283db02a1232e3df88ca9cb703fc30f4e598a562d7a725ce4b06e9395e19f888e9cab20c44584e538bae17ca728c8310ef1393e05580a707c23772726c90516f5392e51c89c09c9320d44784e47888223d2722c5d70be9380e05580a7075a0f047014e4384ca1e52720c2650f2138fe2a9868e9a53112469449f195761214499c93313e138f62a9868c9c7721143bc4e39906a38de36c88f09c6b175c35285f51b0e23a2719c8e918e331c45314e318b6e225a717c0ab014e0f841554e2d8f362312715c8450ef538a63da88c49c4f12cc3b14e258bc22462711c0ff1c43110c1ca4e1f8d4a238270ec80d11c5386e2ed85dd1925203e3a1880f096e1d8a70cc743100e1eb43b14e1783c6035c0974ca9801a265448eca9f1239247e48f84af1951327e64f80869c2b0b8c2414e13815a02ac034806710be20b44584e1185d20b8c2454e0f86a20e52706c0d706e9353606d8d4c9c17105c2424e098f36232a703c3c719c124f649e80629c0b24ac5518dea9c070aa412f8b589be737cc4688b7e9c03175c6ffc0db0be937ce0348067105a37cc05680ab118623143cb879b0f5a2dcc5bd88b110be24426fec7cb07aa2d426fdc7b31bf312d43b14df78f6623126f9cdf311a22dfc3d98b5f0cb237d66b58b4c9be723446f8c8c516fd37be4958aa31905246e68987629233246c48c4ded89aa186a6f5c42b11c937a606d83749bcf12d43b18a650be53796043885312a2293c53e4de385660adc33a867302ba058429a8531192537866848764942f2a7450b443b893e15ac2634439887601c421c4ddf91ca2a8449a8aaf190d377612f82a89bb7218c6ecc2630f1936fe2798dbe9baf13c46eb878b0c6a218c430811b0135375e00f84f10f161e4443182689bab15dc2634dcd9b9a1ebc3d88ba69ba71e646114dd18f6e30326e7c3c9009204d26e6cc090f6e2ed2539ca73180a1edc5d84a738f3a1e7c5d3466f91d22a8449a8a73151a1fa433788b89b9713a43c54dc98c7a18c26e3c7c30f1937161e388c89b8709541534dc184ae0e9a509ca89142536fe430878a9b7b08fc3ca4dbb8d9e1c8a6dcc4cb0f2936de3d988c69b6b08fc1c94db388aa35e26cdc80d15ed363e18784889adf113c4794ced847e1e32498c23f074d)) (q (ReplayFast.packedGroup 6 0x27e424d497b93fa126a4bcc9f509350d8e4de836292ab26ec1b14951937e0d8a177c9b105dd083e4c4820e838725fc0e1494f92fa070a0cac97b0329251e4bc819481872554061408792a2021a4a1c94f010d018e4a380629283250403149279286018a006c92700192496492800c9247248c00649219242003266bc3b319ad39f63db8e7c9cbf1d0472f4de78f3a379a6ebc0191bad32ee01c8cba98f300ec63c4f65808a3d92783c7a31e0d3c2600c8f089ccf0f0c7334e17878a385a6afc7491abd3e561f58f949d3b1e7c74e4ff7876a2322669c04519a5041e01c81068683028c1a041eb814207aa070c02701c108ae014822a820b00e408242538076094a128c03b04a1137601e84dc89bf00f426f44b9805612e22dcc0a50b71012e012804a8b7b02942de45bb814a16ea026c0250099037e01380de9f430bcc7d04ff381563fca756c6491d5935060228d409c9f1f247274dd5806637522eac0ad0ba913f602284fc89eb011427a44f9808a13e227dc04509f513de02284f6898b00cc2624055807e01522e7c0ad0b9d174e05685d28ba302b42e840f1805e03c2079c02f01e50d2e055834a869f02ac1a741f3815207ca0fbc0a903ed014601f805083f302a40fc4053807e014a66ac2dd19a933060228cc0823b010408e411f8082047a091c04102450486020812084db010c1364269808609a2092c041024903d601780f4869b02ac1a6423d806208f20fac0a903e909be021826e84d7010c13544c78066131a261c0330985132601984c8847700c411d4237806208da11cc031047108d601882349f4700bc7d14e738ad639ca21dc03308753fd645a835b04561d927f9c2f106993fc60f483c509093fbe0d486cb1fdb01d421f4feb8a9a1a127f4c4f30f293f9e75f88f29fcb15343fd4fe38a0222327f0c3931d0623ca7efc54d10d61fea7eec04f0a553f6e2a685a894f32a2453c4fd988b623ca7ebc04f02a13f561b989c5953627127e9c6e3182129d65528a749fa30afc1984fcf83a210327e6c5df181d3f2e412882700ed25264a480869f9315043fd4fc785ee0b4a753c4d51d4d3f1636685ab0e4d3f0e3558fc1886623927dfc31b06320e4a7dec45d1f771b7c47a4fb981ae10cc1ba4fb783220dd24a2c063149e25127dac6e31f67177c30d4fb191661d8a7d7c80911c53eb634b8c109f570d4407f83b3072e39d43114f779eee223248ec91d00193ea634b8eda9f4f0b342054a01953e28027d2c807182d3e8e063819901e53e86109823a9f3f013c0a34f9d842a102a7cdc5b9108632327ccc4cb0f153e5e75f888e9f2b013c32e814e9f271a5c4704f91872e086411f82a29f1f353c4714aa3954a2a8c4714f8d9062240a7c5c24d0e9a1dea7c4c84511e13e1e2dd8c8d991a021a7c2c2cf08153e0e38389029f030ccc11f82a09eff12942d585249efb205c4714ebd911a29ae75e8a6a9ef7177c6084f79911e3dde4718f759a762a0a415c4130816066c6514829905201d44154a05953a28127b9c25f074529be54d8a6f0ef53dc61ac845507f911ce13283aa88e311cc04a84709edf1e9c4624f17954e295c3558f1711c93db622e8f6b8dda23d27b4c8b51e2223ca7b3c77f1e273c4c5374f6589ea165c2d288b09ec7075c23a4f618b6e20cc3d1880911193d7e20d8bf49bcf1d046f34f5d876e3d6e1ac8f5988860e4a547ca8f117135b60218d6c995b17646564f5786a60d445e94f4f844e3d3c74e4f55968a026a7a9c1d30c693d463a087431885252654e89489e9f34241b94e73893e154a72fc7791b3a1d8a701c8b91ce6186a518c85f16f51b0e3618a871be11b0e3618b83150e2dfc03280690f5a2dec48486cb0c0e17fc72f46c396e62a1c5bf8f190d861a447a78b6f0d662d8c2eb88c50f2e1eb43d987b516f62d7c5a88efb11c22a9c54d8a310be623242528e031cbe19645a64f4f950e1c6447689109e8f132c7a34f4d810e04144a78a7b12c53d2e1a983729e9317cc53287669e8f03dc3104f4588ca0eaa7a1c351195d3cd640688e09e430cfc44b4f1f8d222682639c76314c731cc5314f1d9e3a1de272cc7990ec52a1e78c8a8716e602b4053806500d21a4445d86cb120e2e0c39988cf12162dec3cc8f1f0996135472c4a8780ca01a47908f350d8602b40538ac900d21acc5438b5f0cae14ac29684e5098d3cfe54d8a310be52a1e78c8a870d861acc5b185d71e6a18440338b0d011a01a434884ff1e7e215c5bd8f3d902e3cf27a0ca9b14613cfe3c584f50a9e1fec485882e9e6b1b0c78c86910f821f1c5bd8b5f102e3cd45b786b316c6175c79ec4b51e7717cc79ccc7314613cde55388e09e6b01a403287191e413cce446892b15052a1e467806500d22a1c4858f20950f2a1c557c8bb16c52a1e5bb8b7b101201a403286910bd61b2c470890715522a845c18a89156220d45438aaf11e6113c5ac8e4f16a23cc619f87b1111d3cbe63887649e5b2a6c5314f2387720e524b4ca9b12d13c467888ab69e333c8c78c8b7f16ce0194034863b0c821b2a795c44f1e4d3c8e7918f191dad3c8e7308b671e322dfc31780f71e462d6403280690d221b2c4838b83089e3c9c794c8bd16a93c9e1a88deb075e3c52791cb671e322dfc36186911e461acc3208b631d5a2d3446788bd16aa10ac06d83c51bd62a9c54d89c506f6) (ReplayFast.packedGroup 6 0x9f2255c5db095617ca4b0c3951f7e258408350f39ace1c82878d0e3057543be06a85f69d5b2d645a68ead16cd43b625a876aa1d720d461250e982ca338c15d50e78e863092872c5b50e49438e2ed874f1375438606d8ff121bf35a41ba50dd858a1ff286dc5d70c3d436620b81e10909435e2eb89baa1ab0d4c20f90d381ba0dd2868c019002a010a867c37503060ff2866c9a918e9432e024850ca19320642da888ca18f089c3b5507f957624cc55989dd156a27141a98449082e41fa4a5c315129543162cf8e72a1871ed446350c190ae1e2a85fc9e1157542f635386a3127d10761a9841ca1770ddc45985ef0ecd344606d8d111bfd42e62c08538a16f176c2ee8918a16b1a8c84e50b39d0e2e6a858c0db170942be2f38920a15b0f4446350ab96e22cdc64f50a98a021c82853c63d214b044c31750a38bca27e2850c247048631da84fc5ab0e4142762d88720a1370f2c4645081976e42046285099867e120a84bc1130749107620e822306e542562f385e502be31da849cc4b0b6e301a848ca171279423e6cc85f2a11b296c390508b99ee23c2844cd791fe2421e4998abaa10b16b464f508386b20edc1c95081867e0f0c241507f86ea0ff47f88485030202cc0d7816501c225d64ad8974a0fb11541ca507b8e9221144fc8ab311e141e62d284f4a0ef0cfc718507588b2115c64f507381c241c6491895ca0df0d6482f42ef844a106419d82b305dd41b60b08c92a0d702940508726a0d31d043a18bf310d22fd25b5cb6b0032005400b8a2a957f0cfc55f506786a627e2832c9f31986378c3f5504fa09e058a177c81105dd418e3a0874720b925864b0894ca0c33fe482fc9f91565416e3a387450e8200f42f98e45096a035482d505d807a162482dc4df001a282a82cc6a320af12dc2f950559242286a829cbc50d9e2f0a828cc1318221b3c6074d3788922c3469b88f4a09f25cc63a504d98ea256406f504b8bbe187a824c3d1078e2e82823d047077e0f2c5dd504797420ed45d14b0d882e2c32822d045208e30b43718c20a08f1b4c36c8c1ea08b310461586cf186d410e1ac8392a0830b043ff503f987e1a5c61a503d8e1e1c4400c503b8b32168c29550398886106c2415037859e20aa81ac5b50b5e327a819ce2d184540c65468c61152140be07f8622a05b20345f0502b98821a5c61b502986520cb410b502784c61e52812c2cf1f961ff2811cfcb0ff5408604c859f10062b24168501f8f861e2a80ec045008218c280dc1d5024540665c58ff91711405e0f48724a02b168c27e4e2b8e9238aa809cc3b0d2e30c2800d0012023112447a5009a012403e4068c4ea01b20cc3f4500b83a205ea804cffd189d401e7a89005901a1d8a801c41b1c3940066d48bd29fff29ec7fec7430ec53fee40b880d18953fe622a88f49feb025438b4ff38126023c38b4fa1913622843fd4f4f83aa047a730c4c10a4936160ea8124997f32fc61d4055814e01525a4cb4917460ee45c24b49879e0edc5c44b45972603fc5ed4b119cc21ae45884b4182320e9259eca2b0d2e2a3a59cc49f097e2c9259ac421102e2c64598cd8911c52cb6039817a9653011402187948c2f185c1cb4b258ff62b244174235842608d2590c7bb118d2c765c383e317752c661138ce0962b1e645d84b118cfa1aec5648076961b0d4c1e18b0b844e0dca57cc443076e120a576c54f09452b263fd82f710052b0e0f483cf091508d61798234957f0d6422183b704920e4c558c9cd09052a961128cda953f0d447fa4a9d8f3e3d3a54dc7991b09008657e8020952b2ba454a4a9395ca2a4a548cad915212a3e5788a8e951b2c045464a89960a2a2253dcaf914f529765708a5c949f2b545274a49959a2922523caf5148d29165688a4494832b745204a2b95da28aa04dcac90135287e5648a1e943b2b1c50e403f805a00fa01acac10069279e01189e6953300c47d04a97863a3fca02ac02d00a90146016805080a700b4029404b813e012a026c09f0099012e01b804a809b00dc026409b9586026a00cc0190135005e00b809a802b005404d40219682008254acb2d00412a4e594802095232c740104a8f966a0082546cb4500412a265a4802094f72cf40104a5d964a0082527cb19004129265888020948f2ce40104a45962a0082520cb21004128ae5988020943f2c340104a1d96160082048c0910041023e0478020808b011401040438086008201fc03f004100d601a802093cf2afc010409381260082020c0410041018e4f38062801b279c006499393ce264a4b2c9e712c9021e5278086924b293c4924a19949e287a4a1ca7b1285249e53d8926924729ec49149fd94f628724a8ca9912a1248654c8920931f2a644c74961953225824adca9912b524ee54c893a86c72a7c1b149fb953e28624d4ca9f1351263654f898c92b32a7c4ac4955953a25524d3ca9d134d26ee54d89ba92fb2a6c4be49f9954a2a3a4bfcaa512fd27de5528a4693bb2a944ee49b1956226c24bccab112f1083e558820e93e72ac452241c393e6070a0cac9f30329030e4f980c293c327cc4f0496f93e625ba4bdca5d12f5251e52e894693eb297452449bf94ba290224dca8909350bbe54482ee91732a5c45c49bd952a22e24ddca91117126c654688b893132a4c45c45e9945617a224dc9fb093525fe4fb849a92fb))) (q (q (ReplayFast.packedGroup 6 0x420620b90808447088c5e88ba1178e473c22491f10d9a1b645e191e923ce2ab469d893323d62e1c8b79167076e2eea8f8c449178e47a447a51ef89aa47b63bc88b30c3547ae1e79172a3d32acc69d91e793421a9445d8bc084ef121413b8486a3cb1aac8f1c42511c9478621191df903e238a8eecda11e82436c0948e449d2b35fc40b8e9519b5476e2528e52a3b33d046d08a5b1c8a458c86d51d79d5e23828eac30f06320a0a8e9c8c5179d47461e781e90911473e1118bcf2092088c4648bcea39b191c85251cb8e9a090c3bd51c9893e15ac2615169889245a28e2c6d31789088e1118bb9078647128e3ceaf0e4947165dc909b18aa2c644e58aad1da2310435291c3917630728ddd14f1da145fe26a8504927724ec4a0515183d2038289dc5d90be51d3e3a78920899b13348df513583ce0644391512f8162041a3f1c7411891088e1a9891104462ccc5778b6d175e108422483c31176304c89788f51aba23cc89a87e322762a9c5508aad138a276c49990d507fa12140dd8987930e07aa89dcaef16da2ccc768869d14a22c32897c3c308420d4c55a8ab31576271469d89dd1266435476883fd090a1a7435681af22751f8e2108353079247144e089cb13b62ab41fe8ed103761a74897420d841a1f8a899c9c506e944a61139133222d41fe066814c844724441a9842104462d3c58991a317521a947688aa7154227144ed8d07089245841fe83fb11ea35e46ae88f303760c543668bab18ea25cc8949181075e2e148958ba29f8734ec4e7494b8b6e2e9a111c42112220d4c8d1844922c2252c7e186a51da22a9c5508aad13a2276c683893307fa23d46bc8d5d11e606ec36691bb0446028c57c91c29f87252c8b08c11078641fc7e188f51af245443669140929710841a9917f079245844a5907f11e946ee01c803b161e2cac1cd912b1635088e1a98aa113b60fec18a83fd154e27148dd8087128631d44d78977044617748878165043644b28bfc6a5238a454e6c48ed092970f248bf835322a645845718b27129547161e48de8a3872d2c5ab912b16c947066c48374a2ff2d8435280db22fd3c46556893322d5134e42784d31e2234c28dfc5e10c3546f669d8d26a377009c0148378a3733b447578720a36f1a5c76851b5814a40d28c0c3c5230146ce0a6814f033e07d28d8c0f721b546be26591ad8bae186a8d5c7c71aed46a650384dca34f191464051a593e6294a8d1c8bb122146468c88684a34345741fe51958d3246528cfc7431899467655d8933233711248ccc4171fe1465e41a8c3ca32b057433a5193809214228c8c1d10d19261e4a18986a31f099c3ca518d84c20e8a8c5c78b184546260cc80c701e1461e4ee89ea9f6f0d4c20f8fb6a30b159c49f5183a08e2322706c353083e38328c0c35321c145fe05280a1013e1ca409a896914ad45f682488c8a2f70ab43fe51798846238c17083faa2ef116422b8c74a2eb208c552507d86b241f28b9c44922d545c607481aaa2df35e447a8bc30d9a44aa8b6c5690b9d45ae20d916983d212128b3d12b0c922eec1ac8d26a2cb2d5400a8019002e293a8b1c1290e453eb63528faca2c31a5c3698ed122bf353c47a4b078a7228840318b07001945760db80b902c9456e0e086d718e945663a0879f0ecd455e35889271495455600b8a44a28b005c54650cf97ca45145ce4fc386a610847e18aa7154227144ed90cea2a32d84571866906a610848a888f5156a2acc4e289d11a7627741ca8ed107fa06dc354913aa2a32c9c5b08ae30cd20d4c36c91511296303c69d8b8f0c92349a8a9cfc31b123ee24a5c6dd0dbe0d4c2109151154e2a844e289db1a0e0dd41fe83fb11e6033c4a551518dba1b7c1a984211da2238c3548cff127e31d489a88f3156a2acc4e289dd22760ff267fc35319fd453e5558a5b0e454276354909ca29b31c4471514b8162178c30f5149908a311a8a3c5ad0e4d451636686d9214e30a23f1c7e30575450e013802508fa04c28a0cbd7171e44ac607513f8226053289ec5e30172187a89dc353083a0dd449380b3227325dc0b2513783661c8a89ac35308420c541fd89df138a2c62111c353154e2a844e289bb13b60ff41fd820d0fce0aec02e822302ca44ce06a8378a26325c449e512f86a610844a1894912ee44bc76888e30d5a1abc49e8cff883a0b8467f89c0a25f0d4c5538aa1138a276c89483fca25b03741bc512b8c924292894c35321aa0dd406a8164a24f177406a85f4a24b29c44c44d578dd6355a891c5910c35368e3758da31a6143ce36e90f2a2431d0c5e5511f979a20ec5e4511d979620d45e6511b81b204d288cc7c31aed445e3a387451239445636c90da94a30f0c20b844906a627044e48d6513b6341c68b89eb07fa0fec47988f5090a120c0dd83150b26060419d894918ea24a44c0893d12e629440f581650dde036c2f18e450ac617da889cc3d106a30ea888d0bd1bfe443e2ed85dd12391c7e4e4896d1a2e271c5098cb101b6012425a90f71b9e1c7c28644ab929231d44a68921127a42f4255510d842a0b42693c9cf15660e5447a80f71a4d438620b90e0a217175c615510988862f9a883ca351c8944164d88a5f0ec9440e08991018c8e13ac31850ff84ca13cc86850fd813e028c14250fb87fa43e60a98688a1ef12d43db85f31166337287ac30f0632) (ReplayFast.packedGroup 6 0x103296fc7411c054b7635688e09a5b34b41ba52db8b1a4b662488536a47b176491e51378db644da96bc1030c3d4b460bb92d10d1d4b563868684a5a705dc34452d18ff2104a8fdc7b123f548f606d923ca1b318f408e4fbb888e436222cc4591f754b3e244818b0905157e2ae855f1ca54b369658485031a062472252cb8326063c72252c98c8e18ba963c3391f7e223a67fc6eb19fd4b1619985ab112d4b0e20d88e2a5831b3c74352bf90ea026a95ec2cd0ff94aee2278392a56f34ec95b88e0a573215c88c52b79a1627e43ab85f2a56b232454652b381ee076c0a352b190ce219404d52afa16e262c11552ad80d600bc0168151029a04440fa52ab8e8a1d1c48c471f844e1c7c1bb52a980da00b401882a705560c7c1a65203896a33741bb88b324054a9e19f827ca54b1e5c0098011001e241c4858b05004216cc40b8c8315ea2a9c3e492a3a4aa291289fc02f005a44fa950c3c514912cc65988374a53f2a9c471529d867e2be294dc4d51d51392e2eb80db1c96396a94cc2270f620cfc92589ed09054a5e0a8814d038e07d294ac1e91c024a4e6cc8722a52307a4947c42b0e523abc475528d9556296c746528b8efa03f48505289902e0082943c0dd250b12dc2578c92a50726c45504ca58bae396c6528dfea503051c46f8148a4ff076c391527d8b3e1a3293dc1cf08dd49e60a39277839607d293ac6d9200149ce411842d11d53b8e1148ee2a4e301cc038882ca4df1884738ce710ef949b63e6852ca4d7136426d8c76a4d3275c45c526782e21a32932c5d701b628d42fb52638b9a14aa930c49d09f9497e2ef89baa4bb104c17a843ea4b7103417a8412a4b30d442158a9ca4af106c55f43118622081415c525588560f0c113924a9e2b113c1a88f151905494e3d88743106a1d8c928cf31249f298454151fb8e8647ec773524d885e078c24551f191c62384217842d0abe47c2925cf2d138a1d94924c8b506e5491e232840a8973156c25c5245a3f61d8a921cb6f002e005454752418d121a3c0d4856d00ed48fe3a38355137532461108c909ddb23cc11f8eec9d2b10c4500c82311c51c6e3a3835513f116ce40b87410f3220ec74a88f30b661de45368e7f1a762a144718479111d16ce41d8e9511e648fc22088f10f321d0440b803d0b66163c38d8a8515063cb473f8d3b19b61d8c6808d7f11c2238c247823f0ac6064c1748fe31402281c26e8613248128062b1823f03fa1104500891d09721774920c8c513762df41c5836916ae2d4c91bc3dd07453f8e01e92368e3720ec74a88f10b1e16cc01e88f3247e07043cc8741102e47e444689491252288c5058fe30ec632c455488e10abe1c6c2dc4fe38b1e123c2ae84dd0db216e274ac83b0f321d0440b8ab515662adc7968e7f1a763bac66d87631a0235fc74a88e111c647e417481fd0ac6064c4a28991190608aa2d9c83b0f321d0440b85b311e22ad455b8f2d1dd63f8c3b145b389aa132c41d87990d9a16cc8fc8b65150a3cb47838b61118a2df431d862c8b6720ec3cc88172482223c2d98d0114be32c46838aa911e611e44715241807a20ec3cc8741102e2a145418a811e5a34ec6838cdb0ec6340447088e311e60ba42598193247e48de49f92368b6700f441d87990e82205c446888f0b6614043b18a5f1962341c55488f311c2238c91f923703260b9449f523f90761e6440b8317061a35fc535888ea47b108434e8d0f86ea343c2fa523b8e1e21cc4815239839a047291bc58f246b070463a5233872a0c5c1cb523184be0f84153522f819e0d5c1ba522d88560f144e28f2d06f60dcc06b80cf116a0d543b287671042208c2548c92a44f013c2944c9d8e923272912c01700320102911c6e71a6144b642b878c9643176433a4acf84462c845da844916262b3c5a7842106a6489491188f508ae23cc6ae883524322a9c55089c513b60fec1fe81bb1286021c63a8977135e48a41bc912d01aa05942ec9117137548969129227176d48ae1e280e0a45307fc16f82baa44f22ec5d45225975210841a9922311ea1b3490c8aa113b60ff40a98c65208e0f345c290a717561b8c68e8baca44710845598ee59a763df267fc84109a23b92590cb21244233fa68dcd1b154148861e18b34a25344a463a521f830e455a878cda10c4133fe69b844916f22bec59f921d078610841a98cff154e2a844e289db1a0e33841ba841d07f60ff44798d5d043603540dd8315129a021c49089af21e133fe21083531da2238c35686af19fe24fc58c89c113b6341c1fd83fd11e635740dd831518e91f7e4ef8ab50fbd487645d8c18a4371d2c4dd521988423df290bc6eb185132ae87187511955485640b888c8fbf0fec3ef88f2a4272ad46d090daa4232a844f98672a41f2784556520d9a2e26f2905c339090548263a189ba9bd30f146f452078a1e127426149538f623b9a377c9530ddd4816250859d09e947be6d091ee9dcf089c77352039a1e17da900c8f11c9220ec62151ff8dfe1bec8684e199c3247f66c88e48a3f732c44c451f9814a028c44a445788ae47de42188f2a1fb089c87e51f5807a00e431051f38e9227e28f8c5b923d3018c514512d86a6107c8964c9b993624f28f3c4b71032431a8e7c7432103201c3b14b21a39e11241e18b0d1aca27ac5909080a39f426c628516f81b617da8b3c63f1901)) (q (ReplayFast.packedGroup 6 0x1bc1d183ab02260fc298fc99504a14c5e18b9316840f081c0fe8372a62f0c2c241530f86ba17744fc52f78b0616f2940c7290b0a16ea56cc0b11925129e07f90da848b12bc2f9406f894e01bc56a8ad90776091285acafd12162bc26c7c69d11c9129e0378ad51192091645e8b008413176434e85f480df2b641048b05089e363c0379335157624cc253406f80de2ba41228af104122c149988ad89b1f01bc574824515e2082458286d915b2113c97b8acd06a20ebc5638ac1005e00b401192811b8a2c0432a865d15ca2b842eb930f139e27544e88d0b1aca26fc52d89ed156a4b3486d931f216a385447c80f7020624fc0a38c7503b6363a987cad906a2091497b8acd25020824582930f089e0ebc035802f005a0e5407b814703b607d40e29335157624cc98b5335848a2b640378ae904122c146d78af0a6632744995cab51b5d4c4e6838daea61f4cc40e492f7159a00b401781d30292051c940c8df26250826037824525ee2b341b2802f005a004c008800f04122904989930f250211a49955333867e4cb62db8894a5030d94122800f002600441048a4126264c3c97b8acd005e00b49409331001e004c008820914820d940e6932ca6630d94122800f002600441048a4126264c3c03792f7159a00bc016932b824a4a0298ec8df028d4c3e036806b03ea07240e2932a894f2b6412292f7159a0d441d7806b005e00b41ca80f7094e0522982c467081538562138e1506e51e4e12e8792a60703540614a7d882a1032253c1db03ea07240e293168413003c009801104122a4c45d930484132b64221806f048a2bc497b8acd06a20ebc017802d002600440078209261e4c0c58083eb148a1a947938a7d01ee4c747054209848a2bc410489cf1a764c1a104d2f7159a01bc574824515e23714580865d15c22b642218351075e410c1ca81010bae105c5638ac100461a947688aa715422ab47a089c51376276c49992cd1ca63d2c10483fb0962129c16f8c92a60f1a94768406fa5ee2b3456c83af00260044007930700dd4cbe42c891680df4bdc566824500de0444035802f005a4c62996c06d00d64caa98bcad9075e004c008800f090a382c20a9316a633052493b862ea56b03dc793406f95b20ebc0098011001e01bc95a52ad8d4a37aa037cad900de2c14227824500d607d497b8acd06a20ebc017802d0c92052407b9319072942663e2878c80df4bdc56682452132003c00980110e0e28ac5788ad906a20ebc0378ae50d264c0c5808649255a0fac2158ec3148901be0358033005e01bc31e86c70c1d4cae21f840ca6530b34209493b9276012a98dc58f0ef14c1e32492b4a133091403581f525ee2b3456c836500da004c008800f087e4c6c84c8649260d426612292f7159a2b64017802d0026004400792ad029203dc983842b25ee2b3456c8351075e004c008800f07d629141ca89d1120a27b484c8020a57f21cc95f531b95b201b40098011001e11042218a4108164c6c481424595b20ebc007801100260914582890725694b9e70289ea848b003c008801308564bdc5668245152a190c56c8351075e2b1c560802f005a113c98c839501ee05240ed848513da27a44e28d0706ea23cc6ae92e70162258298cc42b158e2b0401189cf13a234ec6b289ed156a320c6f583731b62121447a88f31aba0bac2b3818d061e06d464f531598ca0082988c3250ff94be64cb8252a2530cbc23b4245a62a091497c4b0b859a119c2094a7d885627b44e28b0a848b09140098011001e4bdc56693150c22196c98783eb148a4c4457285d715b20d441d7836500da01ac227843f264e35747b6912914fa0e4a894cac7158210ac01189cf1aca44a44fc4a7d8026004400792f7159a184498783eb148a2b641248241158e2b0422793271aba3db40438a7d18ea23cc2158351075e00bc0168023072a4c640808149123a076c24289ed13d6438c69d8c8510a54c9e215844f06a20ebc55a8abb138a2744499837307264c961398db0a6471a74371915f1bd509160098011001e4bdc56693150c22196c98783eb148a2b641a883af08960cdc122839313a227b46d8532186a20ebc22681030729434e21490d2a63f1bac268861aa63b076c0a44e0b875e110c705531b8652026c43782d2a6332b643088351075e004c008800f01ee04940e6839503a6110c98bc40d14814c560098011001e2a346308ad8a627004c008800f26094c4656c92f7159a0d441d780130022003c327842b261a1a443598a2b0bbe22ec5468deb154e27144dd83730eaa231a987c02f005a003c0a68151038e0492986c033005e183a985c4af12414c2647a8d5d0ddd4c1e6308a8ca60b2a34981cff715b14bde0098011001e4bdc6b88a8ca6031b3c72d52f795b20d441d780130022003c97b8af125f64bfe21580db0d4a4bd297ec90515f9451e36b9146a5f722ec5494a3581b628d470052f788562b6497b8ae901fe0d441d788bb15ca036c1ba89c1191e0e5422792f9920e2c1297bc64111762b9406d8ad906a20ebc21583751aca241c582844f1a4d4bd61ba89c525e72a9c6f552e38f9a4b8a978c81711d51c7e06d871ea407089c3db9202a5df20d466752ed84d21e52975c84b12914ba62ce8794a5cf11741ca81bf11e94b9622e80fb07294b8e019802d0b9a18fc29652e18da623d433a844102a6) (ReplayFast.packedGroup 6 0x4acc6e78a5d0c8a18bc7e2926c94a300bc03780130022003c9bd8a5100d63da4382936100260044007802f006201bc56e92b187c64cc27b4c06d160a294403780130022003c522879f005e00c4958844126c20e7c31a84cb09ce3da457088cd16020f741f188bb149e292438f8ae4a56301bc0098011001e1db401780312562026413583ab02264afa958c76d00de004c008800f005e00c495892bfa6f62b72958c06f0026044c85286350c8e13da56ec011001e004c527806f148a1e7c3a08a4907e222ec57280db0136259c53692b3266e1dea04dc22714c2359474e915906f60ddc176842926f101b60358a5100de004c008800f148a1db4018806d08ca1c1c99a890310624ac495f80210756044c52492fb15e24e0456e8415248e0ca404d935705a54e064f78eeb102e3cc297dc0130022003c483933094a301ac03780130022003c522802f14a245a69bd8ad49f1b1ccc3444add802600440078a4503d22b0c242833f08822bf499a92b11205294656e80310f3e2c346b288cd1602004c007801106a61d0420d88bb15ca39f452e864500de00bc1f18a4913d6271c5388669158e2b040118f8d160a45a45284f8d80de1d04383862d0c5e132c1cf8f8d0ef101ae0098011001e2914515806b15ba1d0401892fb26fa2b5297dc0130022003c5868353218627044d88b010bb24bea85ac41706a62a72035c00f002600445158a450f3e00bc018806f00d611042328b0526fa293c11390b519b6430c5348b0113960f8c45d8a4915ca4dfe06d936388560dea85ac011001e004c5278a45005e00c40378a7d07c622ec5248ae501b64d8c55988f511e61b4c41d90b4a6c717641138741158e008c5308d0b1aca27e48ac85f506f61594257869f084e4d8a53ec011001e004c998406b801e01ac3b6933502fa004c0088a2b148a1e7c017803100de4df45278a7d1392345c4668b0107c622ec5248ae501b608229bec00f00260044017806f26f70f74998ce2d151929f60098011001e2914017803100de0d94113933107c622ec5248ae501b629f41bd5379958e008c2b29377895e4d8e9b1893ca6631db4008933104d60c94209533580de004404a811b26694dd608d83aaa6e710cc06b837aa6e31bac698536f8b660082988c26b065a4c4297ec5df25f94da61139203116a33729b3c84511e54d9625487450ecd4d8e560802306ae0d5448c536180de118c230809aa2ff16ac2e68ae1096a45fa9a2c8af05554bf6371861ea56701bc0098011001e03dc089934514914aa60f4812e805f004c0078011005e35fa952c4511fc54a8e41887fca27f076c7cf402f805e2bc4008800f002622f45278907160a242c9528021255244fc3d88a44a27f004c008800f0b66205c6428af5154e4d84951402f8022003c00988bd149e4a84572871925662c149b18acd227e00bc32e8ae915c212d421586a51ca63d0455392f125f94d8e9598b050022003c00988bd149e01bc9508ae50062036c0f49363074a03dc09789671a164d7e352935ea6c701bc220846523022b72017c06b005e00b494b52b38022003c00988bd149e4a8457280310d4a37ac5538aab1e82368452d92b3152a44fc524935fa5fe22dc6ff52b3805e00b436c8e01222a1c8c9598acca54322ec950534d88a6327a9a0c6e311e94a86009800f002235fe6bf8a8ca4df177c367861e9aff2324018c0130022003c0188a931afe2a3445f934c9aff0eb40098011001e22f452792a100d600bc016865502a2053498681c70e7207d2018d341154e368473f935f16024d8c01883ad002600440078d7f26ca2c14568936726c21f4c523926f15c144fe89f806ea6c70044007801326be2c0445e92a1149d4d060098011001e4d7c58088bd149e4a849a08b0526c629b451d935f160200c46bf513f8c9244fa018c011001e004c1d688bd149e01bc035802f005a0f0c5689371006135fe008800f00260eb445e8a4f00de0e941d180f7022608fc57483c315a24d8452393691afe1f3c57e53418022003c00983ad26be2c0445e8a4f07860f145688acd26c2291c9a0936724de1f4c52e534180de01ac017802d08da00c41d0814726de0532018c06d005a00c415082a70f9e4d42937c79d0e8201bc1d283a301ee044c11f8ae90bae135493752bf80224afc9a0536d8d4a394a9b1c011001e004c1d6935f160222f4527806f00d600bc016803126da0f0c1e28ad1159a4d8c15393718742051c0a681c926df196c0fa536d8022003c009935f160222f4527936d078629129b6c06f26be2c041d683a3074a4d8c12d92a90022003c00988bd149e01bc1e28acd021e026c6418deb100a203434e8a7b14564dae2a6885b0ff54da62eb8033005a004c008800f222a188457884cb09aa297432b8528a6cf0eb448292a8a6cb00440078013117a0f0c52753638026003c0089361148e29843e787d300423c1c570536180de00b401892318f9248c29afc3ad00de00b40188e2d15ea38a4568825f1d920a9a9aec5d70c414d6e34293598b4e1fea9abc86f0e16240a9aac1b3036a23d29a9c3a10c694d46190834ca69f226c481534d878e293a9a5c1130c86358a9a4c46512054d1e195826aa68b07a406d812ea68720cc99f5341865a09aa99fc33f08563de299ec33f09064cee47193399a7627aa99bc23f07554cd613583aaa663)))) (q (q (q (ReplayFast.packedGroup 6 0x20c43c540ef9d924e445b98611015a029c034852b0a5a127426388c9015602a4053808b011202341d68edf169a053c0a880c5024a03bc50f826522ca0aa41e58b50a7231844462876d015a029c04687970f4e4e345af538f8d0a2daa9c6c52b24c214b29c5c4fd09421fea6f0c7b7044e37845865389900e1fa230bc8b70c2d4e1e5e98bfb1d122fd29c2c3a7268e0e9257cc44306b22be48c383faa7070b3c4004437886a10dc03b5381925229fa650c7f306023284415537d88ce21c448151f7861a47da9bdc8e111ca2074212893ca517337c51c91ed0c36188c42788b30bc2178c94551ed99be28e48f64df9900e37e29bcc57b035201da857c5e5215d4dde0cb817aa6c727dc3398b2111ea16340dc80b303060c6c4a1894d18ea25dc490911702c60d7c4fc504f8cf619cc0dc8187209d4d8679689c524921d9a99bc7c5266b09743c64e279042389a0c5d09d0e421c8c2d6818b193d4cc65ac8017002a0064548530d91e635749aa830f18e94bee01580290ed54b7e3c692df0f154b8e2728044a5bf13941328044a57f1d64924527da4fa1a2295ec0dd246a366472252b38d26345c4df89f51ca619d433991bf02c627f629c89fd12ed29265a680170032005452452b186a24b7a950c35124b30ebc1c952418b6a1a8c570523583ce1a9c39140f1834a03c2912c8331795480e5d08bc917762f3455f8bbca3ff0cf464f51bf891e46fa8c9c8690f15003e0079240a2ff003c8ff5169801e489287fc00f21fd434600790d0a04b003c8125037801e40da048c00f01213fce0078ff2a047003c8114b11801e2c42047c00f011d010600780408127003c0494043801e010a80ec00f2039011600780449653003c594482b801e20aa7e5c00f1f9501de00780769947003c651515996120274562911181b607a40188a51026a444449c804ca2a706a40ce840ea1eb0ec492c50a18af2130a7e2c6e311e13da62b785529aff194c0a44d138ad61542676c19b02f5324616c8304960b205c66d4b0185e60b42578c00f15e12bf61da88c695eb161491a4af1906220ec5948a4695c31b6439048eb885623aa566c4b7095e324213ec741158e01bc566827c954b18842c7861e80df336c552806e84fb428463a827d05ce24fa566c24721ea1dea563c22500df0874649403184420d541bb402f8bae008e06d8ae08027046c1d24011a2a63382007c06f002600440078031005e008c56683e307be2b1c5464ae990da4af256aca2515a3012486592f70a11008e01880130022003c017806f00462b541ee8a8d07b22b1e8618a449583208c21688e294fb073408f4023801e004c008802325422a4a035caa7190500ce3d89254805b1f146be402381b60d94093806b15ea00bc0188033005a004c008800f0046109c52889c71aca3bac49789eb14fa29141f8833b158e2b0c5708af114ba195c3e3852d0b56173456880208047036c0188ac1044e008c51b89cb26c5008e018806b15ea036c560802f06ca049c13883f1158e008c2fb4ae18f6e12d46899368958f089c0098011001e22dc2eb8377152a271c5638cb124062b82011cac1005e0d94093827107e2237c06d80311582089c0358af5005e0d94093827107e2004c0078011096a29743e3802315062674019802d0a5a16ac5688afd0b9a4d7c5784ad1844e01ac57a8031067e1ec444a827d106233b2563c7c7006600b427586450a51008e56380231a1635941bb837b116e10a42fb84b726ed2b065688a7d80260044007806f005e0f846bf406b805e01bc0098011001e01ac1f0933094a3109c114837a8c9b135430cc5df0d9e186a04dc7090c5d01b627b863480d7004c008800f266219340368af10d4a01ac5748013001e0044037802f07c6292432683dd149e036c018806d15e207a4522809b12ce04bc07c80fd0bae1e7c3a08a6d147633e41138ac71582008c94a8f490c3212bc850877c8c9b004c008800f152622ec53e406d80260044007806d1456193454988bb266119360098011001e29143cf802f006201bc528864d14d2272c4668b0107ba0f8c5278a49044e4dfa528c79f005e00c403780130022003c4ce88cd16020f741f18a4f1492036c04d464d802600440078a45005e01bc326822722d11936009800f00221934524806b15d2177c522879f0e8200bc018806f158e2b04011915919ba12bc52e8e2d16020f7432b8a4f14a2036c2d585cd0136008451d8a6d15060cfc67c8ae504fa2254850877701f21882572c0fd15c9070e0af844703852b9637290da8c9b004c008800f005e4ac4037406d80260044007802f00de01b457292b100260044007802f00de4dec009800f002229240358ae9148a00bc0188a4f07e2036c04d8a0f15ba297432b864c95bb1e7c26a84b52325193601880130022003c5228a4f1492036c04d8a83141e00bc1f8806b15d21e7c3268021067e29442d58817112d2946019802d11ba14b2326c033005a45fc936406d8d664c34326864f117e0fc2035c0130022003c017806f006201ac0368b0514a22bc4379934b26f6004c00780111492291452783f111761904572862f0c5a036c07b84cb0136259c53681311536012457e92e314b929460368b0500de004c008800f148a00bc0188033005a294441d8afd26fa293c7168b0107c622ec5248ae503d2036c04d896714aa) (ReplayFast.packedGroup 6 0x22ec5b185d71a1a1a9477e8f3d09962d7c3e3878aa4c31eec5b780ad01561f04458878b100a132c5578efd8db2175c3528efca2b337c43dd8b6f0db2184407780ad014e02343b6883b16f622ec5b186a51cde2d7c32e87cd24da49842954df196fe37c47168b728ac3159c2b087289be32dfc0778831009637c446242e585ca0d0281ac6df1e1f114c47a4df18f2e1ed49e640ef809637c43cb8c6716ce45645bf87b50f361eb40778b5116e62dec7878d7c98cf1e5c03392e518ce2dfc9958b730f3e2d441f08e2f206a08ea995cc6716fe393c7488b510f6e2d7a633c7970f6a1e6c3d98b5116e6319c5af52e58f2e02ac05388bd16fe1ed43cd8b5116e60f646ee4df1a2b237c2920c7410ef54566025838511762d8c3dd8b6f0116022404688bd1d8245945538aa11e82341c71b8ead1df70f149af4ecf87c6047a760c7bb16de022c044808d117622f45b192ad22c9343640b8b7b0f823bea543c211046d24de40d893c8153113c3a0879f04923c4c3bd404b96b2012c5a883b7089e1eec5b788ed015a02ac0458089011a3b3c7608817101a2dec5bb893711621e5c48888db150e1f0446e87cd16e62d7c3a082491a1a213c42880a9156a37f46d78da916d62d9c3668685141a18b2054c44f161202a4053809d158a274473f92bb07321df41ad835d01ee133c0a78921169a03ec4a64d0d8f8234345b950bd906a3f9e7f38f309d831eec5ac804b16a23b045aa88ed117a2442767cb5900962d441db8ecf11922dfa767cb5900962d444028f291d830edc113835114df10ac7608c82926f20c442b88f316e62ad43a0879f00d70924537404b96b202b4055804b16f624dc4188ecf16fe1f3c458880500d63ca2444c6971a5e37f2035c44f111201aa81ac0ab014e0aac10882a89d4702ac0538067117a234c15582a9042208ea6fec6d31b51283625084f6926f2d6449b8c6116fd24de5ac844f11e6012c5bd8b59089e24dc55a488991122aba49bc7cf16b222ec5b18f29111327444e280ab014e0ebc1a892a1047e0a94154821907d63a2c5a6404b91021eec476804b1229134631e862e809722ec02584d1169a0fac32488bd00c9134602588bb16c62d6422787bb16de2c2404e808b01122b1404681e90772134436686dd0dbe1b4c5b5888913da295c242848905ca0ce463a90bd0e5240d42148f2891132d641dc87bb16de049c5438089142222242db87af096a14142658635023a03243444889938a25a47a087bb16de09c48ac8f2889a30ee43dd8b6f03d209c4227809d158a36a455a8ab915763cb44e88a5b126648d43938485091216d42d782e511124f8c445894125ca263c54f404b91762d8c5ac87bb16de2d9c36c85d700962d3472d84819b424caa025c8bb16c61eec5b78b670bae1b641388b59089e0274562812707d64e6432e8b5f0b6e1ebc25a8937145a294c5408a0d09a217cc393850d0902012c40d90bd127124de3dd8b6f0db2341c51c88f91bda186c4188b7309961f243c544d18f762dbc2db86d9161202745168a53150227a450692cd0e4e4904286850503c2012c268893727c6252442188949beb37f476f47bb8f762d8c76b87bb16c63a8c3dd8b6301de193c6fa4ea396ce3a8c464539582fa103276ec8f5037a187a735c42f1ccf1abc47247bb9cce39ac32c8b5f0f762dfc9ca8edd118912c635684b10be539ae3dd8b7f01de2d9c73588c88f771eec5c18e670bd602b40548a870cb61cfc36688bd01160224046916500ca0f8c1f58b5916a24f969938da880cb02a4053806502a2053c06280f2a72b399c46488c518c20f443cb8b59272a2d429f1cb09013a2b148ffc33923fd4f8640f833d111d1eee4838b7f12122dec73388c50f2e1e843dd93df96e62d44630939516b14a2e33988e10a5e20143fd4add95ba13549458a0c9ddf11047774f19842a104a733cf19169a37d45bf89071706399c5ac8f2927bb0ee406d842b06a234b49e94e679bea2dfc044808b011a2d349ee8b731c9e2d449ef916501b6399c485881716f5399e6418aa7138a399a9efcdf5117a2dfa9eecdf516fe241c5c1890b0b662dea7ecc8431fb14ebe07e86ed0c3d448e2c991229aaf28e46838d569e3302b4054808b011202345b38f191bea2dfc320873f0de62dac34e85d9275d4f6e6f593d99b0e08229d7c90b16f64ebc5b98e911e7a2d7a6dbcdb716bd4f5e34e913aa7ab10b424145858b0a164c44653d3889e32ba9e8c54f0d094f3e2978684a79b35f45a853cb98ea07f448e4f0b844e4592735c3bb1cd60f4c7854481890238c29e4c2e709054f1e1d5829507494f160ef8484a78705e420853c1901a1d928f4d1e90b754efe51285baa77b205c63953bb8d4a3cee4048f3aa7731a7447053b787ce0aa29daccb1155232129d9d33909093b860f48ee0a7631a9476d53af920e16cc5c14df98f5e37e29d6c1790d194eae7b086a5150634ec76d53a98b6e12d4446924f0ec534367898d0ca74f1a949d2c4b518e54e8e5308a3aa74327e44e78caea73f177c82f9340a73b20c4434888f10122dda9cdc12502914e6605480a701124e5a9cac0ab014e097c1ef82a8a72331d4216893e9f333e6430d40ef81de2d7c9c88b730c2202ac05480a701123b2446288c90f7e0eb476f8b51169a0aa40a8814f04be4e529cbc151029e4e560628124a727)) (q (ReplayFast.packedGroup 6 0x3cf25aac9a300962e0c40b8e4c960b4ce494e4ac58762089c8638d091e952abe10982369463220448b4a1f859e1ff24d1cb7f118a2dfc0338b4d0f2e1e6c3da93de912b10ac361d255253d04d66858a6102690f5612b83a2814f006c0794067814e32c4554806716e6012c5c1808b011202347168b7f120a2dec45e8c8522c90c36341840c815b1214245830d0681029e0538b7b00962e0c482806716e638b45bf40a7814e1eec44080ab9176245a053c06716e61e645828219102e1eec5b787410156029c0458089011a2d8c9d38b5f015a3a6c45e88d907aa45941558e9d16a102b63dd8b6f00ce2dcc3cc88170e824e9c5af8763094a2c1405680a70a5a3a6c1eac08b011202343e988bd1e162d42034c7d30a59019e3618b7f00ce2d7c03487cb16a20f5444a41359f6217ca034c6c316fe04d40338b5f00962e0c0938edf00d2217c6e346c39e5204d45b1806716be28c40258b830d8621a44d18b7f1d221f1c5b3878b0bae287c5a88e4f16b20ee407f8351072e39d47364a1f80962e0c0338b5f13462dfc4828b7b1d222d9c686813516c628c41e482270f62287c45a876514d226949534a1f8bae1eec5b786a51a21268e0258b830d8621a409a806716be049c46183cd00d222563e18dc680d31eec05680a700d21e2c6bb84e50cc2131c29646c3826a019c5af804b170622545bf83cd0d862d443e58e131b8d225605680a700d21f1c6f98d2b0a591b0e1e490c2826b019c5af88bb16fe04d46f883d304be430c5a8413591762dfc6a18b58813b0d441cb406794621db4361804b17061eec5b7806700d213fc5aa8df516f638bc5bf809d16a21f24417813516ee1d0c5578285896a1a949de41358116019c046806910d21ff43fd878d0f16128412c910d09ea287c2a881791ab502763dd8b6f03d216dc04e8ac5079e012419f82850506268c497899f12da28544f78a85026a432c2858ac323a2225c44a818f09660bb418d8fe29c5f2d546db4df596aa012c5c1890516fe36de1e988cc96ab012c5c187b30f5e39345bf4a3180962e0c11f8b5516be36dc3cb87af14621e326dbcdb716b20ee411f8df50f1a38bc3e08ef69c5f36dc5ac83b916f638bc7514eab8e8e07f43b24855a7022152717cb7b1c5e2a145aa8df51a1a08fc3c687c916a21eec5b7907716bd38be3dd8b6f16aa2d7c2db823f1bea1e54265878d1b6e2d641dc8a110a1631940248eab16fd37d60258b831b6e2d641dc8b5516be1eec5b7883110be21a45bd8b770b6e1d0c403888d150a3cb46fc8c651dae2d8a6dbc7bb16de2d545af804b170636dc5bf8e4f16a21edc6fa883110be21a45bd8b770b6e0cfc3a18895150a3cb46fc8aae9beb2d545af8db716fe393c5a880490f6e1eec5b7823f0f2a1e3426587c116f616dc2858a11150a205c7904ca9995209426dbc3d31b6e2d5611f8b5516b237c66f88b7f1bea012c5c18d6116f63a8c6f8c04b170635845bd87bb16de022c044808d1c9e1f1c5a8878d067e1ec4418886916ee201c4478a8515163cb449991d108820e8c1ee8ee722c92d565aa804b17060ee411f8d6116f603fc5b38e911d452d560258b83077208fc6b08b7b1be222d445b835116aa38bc7514e6d899613ac3108b669c5f012c5c18d6116f602b40538e910f8e2d9c3c6879110d2132c5bb8621100e28ec5308e2f16a21ec46f98763094a14b2717c0ab014e4eda6f8c23f1c5e39b46f88b7e9cdb2d8c0258b831d221f1c5b3878d0f22175c43484cb16ee18843a189f9147538be0258b831ac22dec71782191cda3a8e6328b7e9cdb012c5c18d6116f602b405580a70ca21f1c296878d054a12944348b5116ee0cfc3d888170e861d8c927939c9c5f012c5c18d6116f61db436187bb16de02b4053808b011202340348df116fe3a4432887c716ce14b43c688fb094a12f44348b770aa6205c3a1876914be28e4937938e9be3012c5c18d611b8f31945bd4d6190be371a633c8f3062e4902500c42314012b764108c9e8ec30e5c6b0828081df3adc479404b809603bc6f887611c9e2dcc41d8b7b0f9e3a8a3b0cdf116a222ec3b08b671be203bc05680a700d22d8c56e8b7310762dec6338b5f0c8a1f349368d2b8a5612742634c678f762dbc6f880ef15ba2dcc352883b16f61d04025876116ce319c41880ad01564e9440288cf11612b7602583851be21d847568b6718ce03bc41887bb16de46ac5af8049096a2b7486585090b6e132c5bd8b098f821e2a56ecdf11d82283a3b0c0ef1be220c43dd8b6f015a02ac36c9159169a39b45af8d2b16a21d841428b6316f62b745b987c10f1622c426588051df92b763db87bb16de1b64584809d158a2b72695ce6d16be37c40778831009602b405580a71c9e0f845b9883b0e821e7426a8b7b0f9e38bc45882a90432201411f8d2b0ec91d8645d8df0850b1edc02483cf03d20cfc2db872714ae29644cf8a111dd60a1486587611c6139b66f888bb0f762dbc8ac8b4d03d21b6402580ef1be2022c044808d16c6498473683dd22ca1a9494a526190621eec5b780ad0156393c3e98b7310762dec45886a5100a475c3914e6d96c64564308804b01de37c4418926101122dcc41d8b7b0f9a39b400e801f023e4e12930c5d70f762dbc36c87c70f16132c30d8a3b1d8334ec760515981de37c441887bb16de45645b9926116f6) (ReplayFast.packedGroup 6 0x463455385550a0a48e42d287f48aab4e748c68aad12662a9c73f862f01ee18b426586110b3a12842aa855100e601d42b7843f24a620c447e87f910e24e9c2059389023604449c793df97762e1c5de93a98772110c8b5525392061ff40e9832727114636470905d902e37ac5e647f58c5e3fec82e93890222201407b88bb102e463460c450591764e049ce862f11a6233c26588bd11c22a9c7968a111cfe1414414905d0fea4e242d2925310062a6454b93a52752305461c8c45180a39763d784b51cb94ea674e93a927a71e743cc8c08a7531d043b1877d047e0a8c5d384b517514e965e68bc117923c1c5df47f59cfe18bc07b861103a6046c08881cd120620c43fa8413271e2f349d28bc8a71f27149ce8f57216a10ac79383af08860dd45f580db17154e26019801522d1417643889030bab0c9c40145058baa22f49c088bb273a23845538e7f11a6233c265850509ce138c2e984c70a5a417460a8c190e821e643bc8ea910621fec60b505d806622f445d88cf11a64e74282862f01ee3cb44e28e7f231a4294088810d009e45a44708aa120ba2f245ef8bb10856089c5bd505d8e824ea441889030ff6119c82e9224a31b39fc7a088bb273a22f49ef93e30e821e643bc8ea91062240c3fd844122ea2f2c7938be08bab22ec9c0939d0d8218bc46984cb117a01cc03a843f27121754271918d271e02540e98111039a0d34481840d106221ec40088e11532384c55382a11e8239fc9d493b7a7c630529d4c74127514e3e0198073117a01d445d939d0d8218bc46981f5271e350400d8119002a08ec9db85ab0afa12944708aa727a63cb47a093df27c64f9e3a08e58a7c72f2461c8efb172d4f7e5e68c3d1df62e6a9e9cc1518324f363a0879927794ede45d939d11a622f49e688fd08ce4d4468687fb054223845538aa915423cb473f8eeb1ea24edc912905d1b8d48965e69225179141767ab89b10bb2417461753cd91764e744698903106221c4191832d054223845538aa91cfe3bac9dbcf51275231145d887b111194ea63bc879f0f322ed29d3cc39187a4e963a087990ef14e767d68c130d3a30b26a0c03322d240746a0811ca71f04340798150a31b1444289857c9a8345d48c645d58baa35042be5389a4a6165c27684c50af94e06019862f119e22ec45e932b26be1a3c34281cd019206743488fef0d9605ec2bd9389271e14b427384e3270245a29c7c8d3119e132c45d88bd0a0b14146228c3d1832012c604538980663fec91c938326fa169400c901c8a0b205c9c48bc9182a30e460288eb0b6e1ebc25a8aa7142214129c4c8170e821e649c4938f1782304c4758aa715523cb473f92551dd635643be8ba91c62086411f939986660a8a9c7c7990e8212d49de5389977e23ac5538e7f1d521de47788c06992b176c1108c94a70300fc23393698592102a9afd3370d1e1a140ce85730d954cde2ca85690ba54cae21d868f0d0a06742bb86caa24b4494754529383d24a4c6ff52ff84b60e8a954c0db078a4aa2972c1f503ee067c027814ca54f00cc166882aa5370b1c94cc1a5087d49ae2d185990b3e148c59285790ff549861568802a4a71c3c696c4e70c5932be6968cae9a933524586523d8a5214ac2b884c6a47320143fd8ffaa3cf0c8415451d983a633028bac03308da11ac68680170032005480e916911b20e9a8acc4a50a5144366138bab0856205c1e18a9ca1a3013c15450cb865a28da861c11b0c5d42d685a862f023604445dd8bdd17ae3a8c5c450b597b2303c5e18c21074a043c855cea3172128de0198a36a0ef00cc388903d002e0054998804300820eaa831cfad11c1417674e8baca0b7054c20950218bae416a803c81721e93ca63ce8f2880971e74025471f87921c7a7d8c80724a52b3e4768ace9e870ee49e94e4b86a2392a771c7dd200d21e61d98f4290ef204477146c590ee026443c46c18d8201cc3624f298e824e9278ac7af27513c2e1e192989def205c7bc42858f5e0a12773c7b726d11c7e3db871e958f00a45634acd80522b3276fc03d24d52b3e1b28ace9daf0d4c91e4ec1875e3c52725c3b31c953af657990aa9d5b1d0c9c44ea5878642d2751c3c525fd3a6e3d891e69d23125482e4e6d8932418a72dc5a7204138ee3a48e3a9c9f1e7c8ba4e4d8f464a6a6fcc7431bf138be431933695eb029457a44b990d21e52170c49109710836170820c9c270c948864a0d8b3a2832580c2131601381606492389beb14a42cb852c9be700cc00b80150032291a6f8cf3d17a9371e45d8ba917d6488460c4d6d9b96356a53ec0c914f9356e01980150032005c5944d43976e097c6234d2b81ce032a686c0331ad928de00b90d092df25bc51b4c6d8dae186a5c1c45520852dfe2158b7b875e3a925bbd1e520e92dbe36986970e412d9e6858e5296c716dc3d188331d7a4a6a5afc46507452d5608983db074d2d4655391d915552d362108b3094df036c1d983749347106c94e49359c0a28ea3ddc6dd1a61185e1a883af14dd023627a8c6c811724d455040898842238a033c44f2541019630b8e5a8067268c45d89a3117a00ca025c741274d00ce0258b8313461eec5b78b630d4a24145bd8b5f16aa019c5a6808b011202348b2806511d60fac553803316a12d7e4d18067169a1eec5b786550c9219745b18b6716be2dce3528b598bae))) (q (q (ReplayFast.packedGroup 6 0x132c92093bd111a223c10c823f094a16ac199827317421f4c15188d90a4511e644088bd0e8622ec5e08479179216cc3cc8bd1285e241c4688bc70a0a1a949d58bc31e6a4ef45df85d727fe12949e5542f88f222f45e485b317a21e643ee8881244a20343a18ad311762f0458b9435177e241c5e393f30d4a3cd49de93eb154e2aa425284af1e5a39fc7758a791ab249043bc888f1992333c10c820105be08fc26582730a5e0ab410b84a30456293c4c580af123111e645e8479285e2f4223cc479117a203445d8bc1286e1e2c2659435177e46ac5e183f71dfa2f1aa1ac8bd0e8622ec5e084b5050a1ebca1a5437917a1d0c45d8bc10f2e1f1c5df84b5050a50d69de9433978e1a741fb8bc50de62f0aa18c1d70f1a1e2c2d18d0ca85f22f43a188bb1782241c4678bc70f161a941428f35177e2aac8d5828288f322f4406874311762f0423c8bd11206241c46788d311a22f1c3c5828527ee2efa23cc83508f23324297942d1e6a2aa45508eeb1a0e233c45e8835101a23cc7988ba1089e35f45dd542d917a22ec5e086910d3a1a145e24479917a20d44068b5315a622ec5e08a7714f229d47968aa9156e2a0c6fc8edb1c3a2efc35291ab178623cc72486eb23e211e44495429917a50a45e4942b919e1e2aa14cbcb0eda2114912890517a1509e16488bd087e102aa12c03302f205c40bb854d0a8e153c8b28077149e0b2ca0687fd065e40a4a11c2ff0815508679688bb117a2f042eb84af0ec625f43cb84cb09b21e2c5e4541f84160aeaa0ec2db00ed506e37688f5037a1892a0cc4d5108a397aa07c8bd101a1d0c55a8ab3137634ec53a8e1d0fde1054156940ea81b00cc2a7854702e205e403b8ca101210fde45e83f7120e2f421fbc8bd07ee5032a0bc40d1779505696192ef9a9e404282dc84501510fde48583f69bcb341c4f988f511e219cc18d858d1bc90fde45e905b0d9a22ec5e085d716a62c5c5e6881707ee2f2c9778bc50d3a23845538aa11e82341c4f988f511e219cc33a831b108214bc0dc8b2518ea155c4fd82450a714bbe45e86cd0dea1be48b292ef1542341c47a8441254e504e8088bbca5df22f437a86f922ca2f3440b88e3082a4bbc401868308224b0c5de541184c6085a977c32520cb233c3c643f7917a205c36688bb17821d0c7248ab515663cb44dd8d3b14ea37e447188e125de2efc20a869d055a0fdc3e38bc5177a1e3437a86f91a1a102a82dc6cd117622f45e085d71062169c82d906517a223c455a8ab31a7629d4a04869d178a1be48b28329065e218c4368bcd1ff62f2c97788e30e8610544dd940f88160fdc5de540991c23cd440b8bcb10ae2f32832c5a70e0621d48b2505b8b4e20c436688bb117a2f042eb8b5315a62c5c5e48741281e2f4438186f7120250248b28bc5179a0ca4438869d102e2f2c76d8aa113e6419433a905b1779503e45e940d979216cca05c90b179950262d3870310ce4592802c7432009501e25a84d5280b1e7472f54038d9a22f445d87190db21b3c5e88bc52656464e45d88bd17821a942eb8905179a4ffc40b88cf11a2148c5df84b500963cec5e49193179550065de93f586b24faa6a9cbbd06b22eea141c8bd11762f045e185d7137e132c30d86d905062f44545c90517990a0e45e88bb1782132c68b89bf0bae1b3431088d30505145e2b68552850703dc44093ff117a22ec5e084cb102e3bf45e886a51ca612d45df85d70bea033425293f5177603fc5c3865d029605340ed80470a2e013c5d087b127f20cfc1db8f31150a2a2c4cf89331aa60a0a9fac8bd11762f0425a8bbf094a0e94235846d22ca13a446893f4a7ff22f45e688bb17821a9438c88170b564d7c5e28f931d5e4fea9fecc810a094fee36787209de322f45e487410f323aa43bc8ef117954fe641888d3120622f45e688170a464fd49fbc8bb117a2f04352878d09d213ac1958a371786074c0e4846908da175c5de8bbb06b2106c71a92b7019a27ac0a593dea7eb22ec45e8bc10d4a1c645e6881717924fcc2828bc311c24f2e45e8799102e1d045a98ad311762f0458b8aa71e5a3d046d08e7f1ab21d8c2fa8cf9095e233c29184cb0c421de430d877d037e02c441f93caa7e722ec45e8bc10bae17645e18bc50c8a1c1c28253f1875e38829f7c7410d4a205c9f6c5d727d74a0c47053e997ee2e945f9900717a54e061138ba4a4072ef420d9202a4a7074c23750b58d1e1a140ce817a9a8310ec99b87f58a46128427e4505917622f4316862f119e1414995935f2702167450684a10a5a1fd448181d31a1a45d49c4832706423504086804f203a085c11e80750602494c2a94d41806618b4250859d0c5e234c46788bb117a35040288e0500360a8c344823b0ada3e4603886ca9e6f2f345e38bc1177a106c40b86a52406239c0278aad12664f7a3fac033117618b431785052656233c9af9381141a14b402384a10b3a234c07b84cb0c2222f441888fd0fea025408d8111039a21ec02886890a8e1fe434886cb082601c41a68f371f22205c5e64f91a74e22ec45e8f57216a3b447c88aa6a74f205c5fb4f379e6e25a473f93a727d22eec5c381e9077204ca9f4cf571f2242d29c7c0db16993e464e889c508560ebc7c88b7a8feb4e2443883290aa601cc03a856d087e1a242058555819205ea282c8bb273a18b426588bd11a6) (ReplayFast.packedGroup 6 0x58a1fbc8bd00de2f4436688f111ea0c6c6f18b5311762f0458b872121e61c8c2f9855d26aa12d44a48bbf144646ac2dd85b3179106f645e806f17a2378c3668b5311762f0458b85d707ee2f1c4708aa715422aac7a08da11a0e355c52d8e45222a38dc6bc8723229606f4094831b03124132037c90500dd38e62eb85d917861c1c5e24d4183ae22f41398bcb0ff61ff42cf832722c901be45e8907178e378c36688bb17822f3440b806f16a32efc25a87af026b3a1c09a8a5480df01bc5a887c728612d4603781d7117a2f3440b890717924fcc3a08e3917862d443e98ba11a824594233846b2405350645e8907178e22ec5e08bcd0f321d0440b8de30d9a09cc5e58ad30afe1c2c2cf8bc5164a3e4c2ab93eb277a2a9c55084af1e5a3d046d089f31ab2393c7228b210ce608048a58183160d2d4645e8907178e22ec5e08bcd102e01bc9f98bc90e8238e45e181d71bc61b341398bcb1a821c2c9358bc50cba3e4c5a88b869a8322f41398bcb117634348b283270642119c23588031e6e480c6a088d9055138e60eb8de3117a1c3c8ba91651776119ca00406f917a2f3440b8907178e378c366827317962d4c56988bb17822c5c46788d311a249ac71c8bc927e61d043cc93cb0e0e1c445e2918d22ca2a9c55092a727d64ef479689f3177a0d641b084b7095e46545dd806f0746096c5d053cb917a2f345e487990e8209cc5e5926b178e378c3668ad311762f0458b8bc31a821fec59285750af2148c2658e790c3620fc51d8da11a76295c93987210e4648d40f091b49c7322f44678de30d9a22ec5e091ab0f162f0c26585d70c3628ec69d918c84e722f41398bcd120a38e28e2c645141938e645e880d0fba22ec5e08bd1238a2f0c71c8bc70d4a1b6423c8efd1062132ca1451c5917a09cc5e6943f279650dc322862f117a509c31684e722ca07345e88c811792211445d8bc10d4a11e4a1c91c4a86f4f2c45e8bd1101a1d0c45d8bc1177e12d4a1b8bc9108a1e743b18a5f1962330c5548cc90a5e50b44705437917a09cc5e69437287f242c5e3543d9dd250ee6a792c2a8731a3c344852f0d2233246628f34a86f22f41398bcd0f8222ec5e08bbf096a509c9e5880d0e861f7435288e1154e2aa47968f4114f21d8c3b48e530bf617cc3db8219178603342ec8ba11b7e2f148b29433286e073434786890a5e15b4664855310621284a145437806618bc31a88d90c9213c40298045286b09641535433822e50be0ba80caa84f22f41398bcd101a1d0c45d8bc11c722f1c35288e1154e3cb4a138bbf096a012c3b18bc90f6e38bc5d05427a85e22f44068bd111762f0471c8bc70d4a23845508d07155609cc5e6943317922114a138e370c8a2f0aa19d1190506407aa13c8bd17a2203445d8bc11c722f1c35288e11542341c5548a79012a4f2c4229367199238dc23c84410a5e2f0c369862d0c5e2f1427186850d1e067406486cb216a011403a9426a85f22f44068bd111762f0471c8bc70d4a23845508d07155229e45538e7f060e4f2c1398bcd0e862d4c5698b171062218c3f58e3717922f0c025936708f22efc0e086dd0c8a31d44a6862d132e132c71d8d5f0f3e0814128910f07164faaa0ec6410c59503e6838ee8a80b12d4a0253cb917a2f441398bcd2796503c4228bc90f821e343c59431283a02547178ddb064a242c2d188bd0e2e1c542788223149e364c5de541d917a503c4228bc9279609cc5e687c10f16168c6f1880d11762f041fc9165178e23845538aab1e820a0c88c8709177e32b45e243f9917a0fdc1fc8bc30df64592a07cde30d9a11e29fec2670f194f2e6f186cd106211e271cc8bd04e6502a6f1c8bd11762f04352943288f33ad479a43f9917a0fdc37f8bc284e71f7445e888108f20fe42d382730d8a21f4a1b8095065a50d43c88bbf09d62f0c1fb871684e711e41fc85a70d9a20c445e8b5315a622ec5e08b171202241c5e386a504e63cd443a8aa91542459453c89f30e221c340e88ccf17862f1415685d71bc6104c5de43f99c72241c1fc53ab865e22f445d8bc10d221a74a168bc50b42476e34481cf22c90fe623c8831117a1d0c45d8bc107f22efc25a8df90f5e297c9de8cc3285a14bc66443f9917a2f443ee847911021b1471c883116a62b4c45d8bc1162e195c6408bc30bae476c26585a510fa0c1c194832f07f21ab4357942d0a5e3324a078a7911e623c455481c10dd64e4470e43f9806622ec45e8bc10bae38e423c8831101a1d0c5a98b171e6a4fac5538aa91542368453c8d071992333c47988f1283614bc10583f90dc61bac5de8bc518ea102c20986851352066c35a941d0571476e45d88bd17821f7423c88810d8a38e432b8c811786175c3e38791065a21f42d0859b285a148c2528f3a9c7311e444088bd0e861f7445d8bc1178e1a941428f35177e2a8468391db17a21b1471c91a71785476e45e8bc711762f043528f3515562a9c7a08743050a2efc4408ef117860a0c8ed91929de319149fe471d8d4a3cd45548a79199e332455089f31dd62a9c7968aab101a1d0c9de880f0eca223444784af03fe0b7c2d78309236a31d44d489fb221e247466a853702c2034c8ca84250e3a251a139c8bd08f220c445d8bc10d4a3cd45548a79199214bc7758aa71cfe3cb43a18285177e1f744408829101a2f2477887991ab2)) (q (ReplayFast.packedGroup 6 0xc745de8f238546088a699c8bb117a2f04352806f0c5e09cc5e5811b022e40741678bbd27be4ce44d04b5180de191431684e70c5e03dc45e827317960a0c5e6890517a220c48c687f922ca044408d81cd03a62e1c5dd8413177a11541ac8c87156a274479148f780de191431684e309ce18bc45e8273179604440869165059640723a9c753100a234445d88bd17822efc47b8bc70d4a2f243ce84b504e62f2c0378283179a1d04317862d099628343fd8831231a216c3bc916514da0734685868f0be617645e248f7917a0a0ca054753917a2f245df879d11762f0425a874100de012c3b18bc719621904554862d11c22834a16428380de22f445d8bc11102205c1418bc30ea62f242d98bd1120e2f1c778804b177d1d4e3a988bd05062f0c40b806f1a6632045a888f7177d34ce45e8283178622ec5e086410c8a2f1c5df86a511ed1d4e3a988bd05062f0c440806f179216cc5e88505920e23442824753917a0a0c5e1888100de09cc5e588bb178246ac5df88f70d221a74a168753178a509434448f7917a1ebc45d8bc1096a4dda3a9c06f117a09cc5e588bb17821a44352869d285a2f1c5e2854d0a8e153c6994283917a205c141875317a216cc5e488bb178201bc348869d178a09cc5e5942d0d1250945a888f70dda1bac5de81530a5e2d4c5698b172586112420d8aa71542341c4ed845707fa253445a835f06c250844904b51917a1d4c5e8806f285a22ec5e0869d178a09cc5e586910d1250945de854d106246349d5916524d62eeca1d8c868ea722f445d8bc10d4a3e6a141c8bd11762f045ac8bbf006622ec45e8bc10bae23dc40b88e1154e2a845558f411b42341c2f985f5019a0a0c5e3865727962f442d986e30dd61bb45e48bc50f8e1d4c26584e90c4203dc8fb878d16a22eec96f8267285e00525a8c8bd11ee205c4708aab05062f1c32b88bb17822a9c7a085d70bea4f2c5e885b317921f1c6d085f30dd61bb43718bc50ea6132c3108aa11a0e13a407b91f70f1a02c4257827317962d4c5698b17089e03fc4798b8710862d4463a832b254e247488b8bbd06be4faa8fbc06f117a09cc5e58831231a1e24479916508824b441d58bbd08aa2eea3a9c8bd0b662f243e388bb178212bc252881711c22a846838aa91dd601bc1398bcb16a62b4c58b87910f16148c196883110d616ac8b288f3111a224c220875323ee4b449f58c75177a0d7c05a891ca79722f447b881711c22aac1418f9b920e2f1a141c6110506500a71cc45506b20e6a5a8c8bd178e16cc5e487c70f1613a48b281ef09ca1e3427f888104e62f2c45d8f9516a2011410a88030ffa151c417807101e6234c0a54b51917a2e843d88bc703de205c4708aa11a0e2aa47758aa71e8201bc5a988bb17822c5c0ba80cb03b2033422085f911e612dc7cd8f2091ef22f440b88bb178223dc71c8b5111c22a9c6d093cb1786175c5ac8bbf0f8e3e629e5c8f7117a22ec5e08e3916a246ac5df84b50f5e4dde9de91db91663cf28c9c109011d2d4645e88f700de2d444818bd1102e09cc5e588bb17821a4434e942d178a1a24a129415177934ce34485d1119e1e2c27a86411ac61cfc0e680c926ed2d4645e8b5117a2110471c88f7102e233c3c6878b065634cc03788bd11762f04348869d285a2f142ce91da96a338e447b88bd102e22ec5e08907119e234c4688bc70f161a949fb8b509c7322f440b888100de22ec5e08bc90e8216cc3cc8bd1120e233c4688bc70a0a012c5e18bbf0bae4ffc71c93f90a46132c73c4e39917622f45e08bc70d4a38e247bc8bd04e62f2c47b8bd110d22f243cc87411062220403788bb1782241c4688bc70a0a1a945e185d71cf2132c8c98e39894a4ef247bc8bd04e62f2c8c68831102e01bc2d98bc910d6459471c8bbb279611049d58d2f11ed4f2e45e85b31792205c93588e115523bac7988ba125670f847b9526b80de22f41398bcb11762f04348869d285a2f14344854f039a41360ba8473011d38e645e806f11762f040458da90d221a745598bc51a761a2496181771779378e775888e87f33ad447043f784462ef2037c8bd00de169c1398bcb231a45940e881d71bc61b341fb8bbb07f22f3442c904d17a10fe645e8273179601bc8c683f9178e0fdc5dd85a722ca06b44188de30d9a22ec5e0881701162f4471c88690e1a1c445e48bc511c22f0c3a0879915422aac73c93bd1362296c91a84db096e0d641ae92b28117022c470518d90da21c442e8ee197922f442d98bcc87ef22f403785a71062378c1fb8bcd102e46345548eeb1e622e841f08d412196459419783a29a8307540eb83a487ef0e1403785a71062378c36688bd04e62f2c42e885907f245945e88bc703aa075c1d288f11dc22c720dec2f1069501be45e8273179606f440287fb0b3e0fdc8b281d103aa35040378bd11bc61b3446983a5177641366d48ab31a7623944d08415282d0fde45e8273179606f440287fd1532205c5e6806f064a0c741668bbd07ee088c3e788d305450fde45e81bd102e502a0dec8bd00de2f446f186cd04e62f2c4708aa11a0e23d422081bd178e41341fc41bd917a01bc5e886cd1bc623845508d0711ea11040de8bc304e62f2c45d8bc107ee17645e287050e124594826d2a708922ef21fbc8bd1bc623845508d071556296c5538f41037a0fdc5e14f37817e) (ReplayFast.packedGroup 6 0x9243d5877ca75716742508550a6ef007c2a582d2a5bf00cc2a3807702b31adc0b5868881a71f243c640c3927e24740698159018533d63e58cf4a5a304641d5526b812a026427a91d3803a047a89bc875120515560e68554949717fc34446b18e8638744068f35109a1d94713819305d2249c49f8a4b18ea1b7c37486b0a21f106c5de507182e21042791c4411af131764228bca8f731f4486843f581ce04340a5427380de2f3c4628f23006609cc197910f178601bc5e788c50f2e23241fa8cc122ca169c6df862d17921e9c5df864707810fd61d6806f179e075c0e9862f0c6a0f4c5c38647177e1e9c5e48789074e44da139c273221e2f0c0378bcf118a23241fa8bc90f4e1ea45df8ba107820eb4323804f07762eec852811303ae4b940a743f580de2f3c462879707ea2322139d10f178601bc5e788c50f2e2324139907087830f4c5c3427380661ee45e6806f179e0cbc13983c117921e9c5df863f0c5a476431743c1865e09cc1d6806f179e21848b281d30c5e18d43218789170e0e9c1e08bba8f731e5c0378bcf11021ee462e8bbf1aee18fc19782731901443e0378bcf118a443c8e987ad05062f442208831179249ac5e388f3156634ec1978bcd10c245940eb81c900de2f3c3d9940911822efc348864b0b9a1cfa935c06f179e0a0c5e8844110621b6447c8ab31a760cbc3d69409179a1a4434b8861178a45948fbc1d723d3073c34451d380de38b45e74da58bae36921fac3f51afa41228c6cbcf226f0eec5dd510f80de2f3c46488c50f2e41c61dd9049177635f4837ce2d17913c8e3d68bcc9a6741c406f4b51809e149a3dfc249049a08aa1facbbb00de0eec5e742dd885a0cf4241428391fa01bc5e7828308da0fd2141c2dd0506459216ec06f179e11ac1fa428385060b740378bcf07eb31845dd42dd80de2f3c16e879b17910b763cb806f179e1e2c6be84e917421efc5df428380de474a139c6fb0dfe4592037c8bd05062f3416e87c104e62f2c42b878d218201bc4828bd107ea23444858bc70db22f0c6df84f10c5e2d4440287fd064a08548b28cfb822e023a5a8c8bd11762f041418bcd04e62f2c16e885707ea01bc4828bd112162f1c36c8bc322322efc25a88d10c5e03dc35287c10f1a08fc4708aa71e5a3d044e885f3116622dc3b187b7174235f45dd844f07351d4e5538f411ca5157e0e980ca87eb2344019855f117a0fd45e188bb17820a0c5e6827317960b7442b9119177e12d43e090c109e2132c3c6806f120a2f4431781110236045c0e98b871776407481b8259177a2e847fc87b7009233ea2afc2dd117a0a0c5e687c107ea2f0c6df82731796215c3c689051a1a459471792a7231a2ef21fac8bd05062f3445d8bc107ea1a94a1f43f5917a09cc5e58283179a24145e882dd0f82430426588bb1782175c30d8da1156a23d422088f1147634ec685885716a62b4c58b83f5256d0b7645e8283179a24145e88b5315a622ec5e08b1717920b745e187530d4a1b6473788f71af238dc9b8885116a229545709137125228a42dd88211e72157a5a8c8bd05ba2f0c1398bcb05062f344828bd10ea622ec5e08ad316a62f2447b8e37106235e422086d90d4a175c3a08b171a1634ec4fc83f59ca6391447088e5095e4d8c402841507ea2f143fd8bbd284a103247bc6a50db239bc2eb8ab515662ae47a08da11a76296c7298e450c3623844728ae1096e063c26d882323d11d4e45e8283287e2f3214ec033053a014216ec8bd00de0a0c5e6890517a22f243a08b5315a622ec5e08b170ea619143e6862f0c5a03dc27384e311ee34cc16e9165035a046c0e6811703a62eec209901d177a07ec5a842dd8066191445e8283179a1f34037862d09ce138c47b8d3304e62f2c42e87fd1006209c412855105ba2ef4a12800f08210b7601988bd04e62f2c3228283179a1f34037862d09ce138c47b8d3310ba200c3fe88250aa23f2c183862f120a2f443a08b5315a622ec5e08b1705ba1a2434886b711c22f1c5538aa115563d046838a5b08b243cc63a906f03f60d7c527811917761154791506fa21e4fac2f98361123d0b7601988bd00de0a0c5e6827317962414322885d0ffa3f2c401862d09ce138c412855120de2e1c41383070c5e2f445a98b1702a60324702901d04c2085c11e827107c20e8c48584412586106ca0a8bc715422ab436f86dd03d2276c499808707fe121c4dc82dd068141be45d88bd20de1a247d181971f3646364858222a0df1adc0d181a704463e6e1f58fd69e4703dc45e806f05062f344828bd10e822d4c56988bb178202bc06486890d221adc47093eb178e2a9c55085db13a2341c1cd8d5d1f7a31e2699c8bd04e62f2c1418bcd120a2a646999165059a0c9418e8bbd11a6242c7914d3380de18bc07b88bd04e62f2c1418bcd120a2f443a08b5315a622ec5e08b17035a046c0e68117177640740fd82cf177a2d4622a835916a21a4434e868917892d4647093eb154e2a842ee85db13a2341c490839b11e6357418c894c91ef01bc322862d09c6139c31788bd04e62f2c1418bcd120a2f443a088bb1782201447b87fb100220c48c691650236073408b8bbb0d1e40745e282cf0bb22ef48378c8691ef201403786450c5a138c27388bd05062f343e68273179624145a887fd11a62a6447b890b178e34cc8b282cd064a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x314c61386d91879480662284d518110a6ea9a829b003e12943cb84c7087613142b8850f0f8e4804a9e552b9f62310a900c6f50e0a4e0c366844100de54aca998ab32a624804a9fd53f185554cea998c18a7774eec628553f98824db460e53bb989a306c9dd8c3eaa7b4e0c36285a8aa7730a436c8c3eaa732ed4628909b179954de6c88762aa6b0a6c487553398a62de46228afb184e30f447b88f4aa6328b45198d07196223d4804552f92a62ea214dc29b11761c2ca96c43b0d090a6e14d840524f954ae7fd8dee90f3273c4628be5173a21e4614429faa562f3a14dc70b08ca025c00f801b122e1a1429f859d0b2a10ec261927d0c9618b445f860d0a3e10240b8873f024a01dc0f9814d07da0a7c14d8304aa572eec5e6952987763192a93c3ad076a0e9c998552582e20694208552398f20e4aa90c57b0ff5547e03b85472045547621b9070aa37074c0e68412aa330cac23b5517839a03240924281844e0f0c140551594ea29b2a89c2472a2321243bd550f8dfe1beca5fc017297d44963a49124992b337489385fb192a17ca032ca3b139e0192a86d27d1ce61a32a85c85b10ba4e22a84ce530be6176460f5435845e50d2a83c361136154164348902aa0703340a84117822e18d2a80c8691aed53fe1198382a9fb18b431784f302224e2249dc1e703d224ea4f2c9e508bd41b60ae906ca92f13aca4b54fb8876149a675cf1b19d61c443879388a9f3042c1f854f788da1c0c48154f590124cfaa79c953100e4942a65c1d108263f3c17a82d2a0ef523c38788ff11f641dca54c2670756532c3159026a91f523c00d94bd295211ac23694aaa95352f4481878925a1523ea478903299e11cca688634a91f11ac23688fd295252ac6ad8093291e53c61d08794a9df2aa464154ed88420224a75d20f07f953a63498dfea9cf10847d754e58c7234b2a71c25b07555386235846d003140f681e94df84b60ea2a6cc3df29b153763e5945ea99b52f438894cca91f0064276948ea8bf21cca2f54db8b46240aa6cc46d29af043c1d4509990be4262a6ac54f0ff5534e06d8b30a9a313c402254cf82365242a66d4bd0e1e0052a65d37507564b44a4894c100814dd62369374a99310ac24254c787be01540a454c5a1961e42a61c79510c2218c00b54c189e21e52a5fc01500322a2288dc1e3223552f608c8634a9774e241d354b990da21ac9c454b790c2218c9c454b5931e2502a59c71102361e2431a54b18a9e0b42a57c3d91ee552b619f8f78a95713c42798015008952a6132801710e63fa2a53c019002a005c54a4de39012378a29ec53d0b5215c425154a593420ff434890f89a73106c8b58d3913d5528e433886522d14bde28492f70a19528615482a705f20d32a4fc86f120552761ec92fea93734ec7c954998f1a099c6b654978f961e3aa4ac59709e9524e133846b0745524643988752711197e02a865f0299523e81e8634a91b0e0c0a381a103e91cee0a68147032e1cec0fa52df8df24b7aa45c85d29130d1c45854878f362bf2975c84d25d53a7e74f8d78a90b1a7433c530d8132025c03b817d0a9a46141a788290609461645588a106092b66344868502e2151c03b4773889e1dcc3a58ad885cf10ac4f68aa7156a36c42428c831bd60b9c986818d2309520e4018ac91c2535a62418d6906e552061f183e100a151fe1e983bb1711423e34984b5211e4fea56cc42b075e0d444798ab515662aec4e289d11a7624cc1c983951bd6320c70a8375040e06442b38ad8a8fb11ac89b442588060ffc1af8361084a108c649492d908a24b4715547b867e474283cc78d20f21e42a07d40f154151e61658016a8ef110c95054758a62327aa39c44f17b151c61328476a8df11945af890307560f7c7a7546d8e8638744068ecca7930bb49e4546b93ba3dc2a34c85b10ba0052a33c7fb10020ca442d9154a8cb1e6c3da8bb0994330fc3498c34806700cc650537980664de2007c033001d45fe019917ea2d300cc8b450ff806643fa812c033204940de0199036a04700cc81140178066005a00ac033002900660198018a07b00cc81e482b806620aa7e5c0331f95375e0198dd699a700cc669405180660142029c03300a533060198cc080ef00cc03b4ca38066328aa31c03308161034163817100ed51863e1886128bf13a43c7545d806628dc00a8019002e01143c7545b90be35843c584e91a1939de1ef8e76a8b300cc35d86b900ed515e1e38c6882730e8c09c83aaa8ab25040aa894ca7831d0c9e0545385fe08eaa28cd250dfa18dc08c811b120618b42d2938928120ca4209819b02f9513e1ef9096a89b0f149175145806600648a24f5580661c2c3868f54a89300cca2487110e1e0052a25c80d1e51512601987110e1e005c81e8a8ca88f113c6295445889e0e5221bc033086d510e0d4843ca8834ce4961543f8d4a3cd2a1dc1e10db6453aa1cc0330f8e149c291865d00a150de31686350c8e04728aac033003245528ecc033074e1e448ec878ca85f230ca16cc57118950a637e8916a84f1684a12c68f1a0a1a14a10c19d0aa9505e5ef8be52817317c5f1540988ce102c19489029f9f075c7e746bd80661af435f8076a8073a0492054018d721a32168c8010ff60ca416853ff8066005c00a801914814fe64ac895ea7ef0c9c16853f394e22adc41d8e36a797) (ReplayFast.packedGroup 6 0x264acf84a50f2e1e547a888bf2a6d567e287959ea3472cb439d91a312162cb48fb873b08ea0cbcad0809923461bcc366832b094a568c3cb84412ada401445f83c704e5568e3e1959f0f295626ac49010ab4302647398684ab3f127427a55798192047a39dc8ff165a54340e7826d0d0a39cc2b585a1093e165404c859d0986024c16c851d0a3e03240b78077117e22ecabc846f039e0a0c48b873f03e61cec1ce83df0f2a1f5aabcc8ab0fa208e421c8304aa5b08e41825081a03a3fca7ffc7c925d9386600a8020965b09b45969081119e3ffc21d955d088212943cb952d0d0a1b34acc94bf003200548a28a7b1c320082a96c4a50f2e54b43669599003200548a284c50fa240141e891549fff10ecaae84a50f2e11946449331003200542628a7b101a3ffc52f8cdf118a45143e687c70fa600848aa8df32ad7092464e5081965a10ecaae826d08820cbc1958467064e0c84230868d0d0a05e4202817121020242ab3c3c7075e2f92986c9d1118e383c5f250819f6212943cb930d097601dc18282192ace42043e387d32af142063669080aacf1f343e187d12ad54c3636687972abe42043ca88bd261955966278c53201230ac6248c0d14be337c7265081a10223148cf555f8d9a1e5c46789110de61cb439890052abe1f14ab7555f875a01549cb8b48a00b559c4639004965b10ecaae955f08ea10ecaae8c892aca006400a8b2d098d56761118beaab3730746278c0d18a631043a18284ab331b3437a954311ea2acc69d88c52b2b306c626943f187d4206aa188f5156a3cb44628c4d21023142ac5c8c517f1557e21d868d0d0a5654aaf55718bae47ea141c0c70505557e21d868d0d0a23fc04a958b0d9a11042528797121e1f1c3e9957111ea2ad45598f2d1a76557c03755978ec6491465895872a8d4eee60d8c290bae4eeaacac0952b16147c28e832b094a1f0c3e68797088223fcab6847112221bcc39888c7075a0e9c064811f05060542ac9cffb11c5564660e8c0d1892403c0258c40ab1f16cc628558b898a132400e8b2cab0714642b884c89fef01cc03a843c9f63143c24e84c484db09b48fb80172aee3ec445d8ff6a61b3d443cb930d0f9e54de7fd93b52a6e23d2aa0cf2d0ec54ed65e88c53276a4022986d0f511ea2ad4796829aa1eb2f445f38bb91892403c87a4ff7a61a3ec41368e730d0a47dc00b846108ce1104ac188bf0f2e1294ab686cd2a822f447fb8be6ab074c341368fb123ee005c2338e730d0a1b3423084410f2e560410c958b0f9622fcaa79582ab174c341368fb123ee005cac084671ce61a143668461065e007c22084c300ea562c3ed9529045e23d414f92392b1b37bc559558b8f8a22fc11e558398aa313447a8d9127814c3613691f7261a005aabdc62709e94c36abb8fb111764c34ac18441094a55eaac4d08723d5561e55492c2ab0b1bcc488530d865e4c342879026a61b09b4739801f261a130aac1d57704da39cc47f8684ab030cacabec2c9042d55ce2338469002d3ec6ab9826d003e11042528797087613149c1868503ae005c23384611f6255f43e987cd2af31b347a8957911ea2ad47968ffb0ec555f60eb801708ce55f2abfd47f118d54a6a948c54aafb4e0c220957b8f2e55baa94cc532a522f9a7d8c7970f861f1c3e59543118a31445db8fb1189954aea958c44aaf32ee46248c4f18a62f9c804824914be337c64e5577865e0c9c3fe557593ba3362ab9c01f098e10ec986c073261955c65dc8c4917f6313c629833f1066106c77b556f918a55b68a48c54aad73d4436687970ece297c68388f52ad32ee47148c54aacf297c68388f5118e3152ab2c8ff0d0d5586499947aa61b4c34aaec1d7039e1a1a986c01b02f61a3293ec46d08d6005a16ac097013211d2141c19902f509b604b826d013211d4986826d0132025c00d8441094a1c2c645868524fa14fc2ce85a10b2a05ec0388199032e557428e851f0c5a1cfc45f88bb0506558448b82d508821e5c3e8823d08de085c1d08d7f2aca27acaa48bb717f230fc5ce83c322d55596530829aaac70d4c66c556180361e5c3e187cb1c8604946bf887914c234ecaafcffb0112431c5d2555d803e130aaadcbc917862f2c7268bbeaab305340a7819f01e5555e3a4877aaaab30e45f98bc923322e5aaa9cbf7179a30f48c08b9aaaa330642eb8c26aa9b305c3a48c14aa8f2fb42eb8beaa61b09b404c8097003e006c263843b00e605ec23a868b8e161a2a136d547117609b214dcf510ece3b8c5e58227176509b6aa3930d0b3e1e5c14d826d2a861b3422088f5156a3cb4aa6554fa08e231aaa6c797094a4e0caa5c8c5200b4014626530d8536551c93e840504da05c4204801f0036110425287970d0a14fc2a684c300ee1f0c3e8930d046254d4aa49149989a311c9b38d911dc534568a48c4c84db49f40b88099012e007c3cb84650e163224645853f0b3a130c28e851f0f861f443168f5104da242400d8465024a007c2618409088212940fa88bf0c1a0a0c10b8d7f0432345443c55478536007caa387cd0989552682488ccaa8f0a6c00f84a50f2e10ec26287c32706110434286cd0e165504aa15545918a3132aa1c8c518a9550647a8ab52a7b3cb44628ee3189954d662a8bb921362f4214dd53511760a6aa99cc390db2308a803cbb918922f448038be6aa63)) (q (ReplayFast.packedGroup 6 0x582663992d50d0a1a24b008e730ad6165421d851d0fa2025c04c873f117e065c21c807702f6006c11c82d92309581e5fc8c4d18162edc5e78743101a3782b02c6371ac5580e2248bf2ac03472426185770d0957a66bc9367187556965fc84492ad9562e2248bf498e70a54488429797f22f9422a956c852b0a5428e8909052e143caf987d10a3e09b46395545802a05ea96ac6b31ba931ce6398797269e1c343858e7325aa181ca8681530506545c45f83ed029a5804ad252d5894a375426388c12b161a3403980751fee0eb4141817b0706006c11b429784da31cc3cb82950fa24b5425295450536203414b52d5894a22fc6ea84c708764b54346807302f6155400d9385075a562ea0088cd189950064068ee3052f32c4ac3958a852b09b463984a50f2e472426184c50fb201cc03a85772802322496a868502a60a0c0bd85550dee006c00a82d710ce0d1c1988295052e096c45f9277028e5694a9e89ed154e31bcab395e917f238245f955a5918a2fe46268bcf06a65692639c7970f861f1442f91c90986131402a8f83120601cc03a94011156242438692770e16054c0bd801b002a0b5c198823f04ce22fc1f68603272e31ccb00cb492c022714aa78bf9176e2c645e7560193da2a9c637958b2bd30224221902caadf239479a8f5e98e72d2463989d12a9e2fe48218be498e7277c4f68c6f2ac6562a637d3df178d1cee39d883b106a310a39dcc45108a312a136c26d0c0e1cecaf48c6f2ade09b42bb8691094a1e5c63984c8abab1bd42d455cd8aee5752ab7c73b2bd231bc1368691094a1e5cab78fdb918a5732637c49f100255dc63784090d1e075c7ed51cfab92231462691cf18a1573662687432b9957fe3b18cb114c22aa4541888f1e6a312aafec4670e160062ab7c26d2ade1cecaf4849f093a1acc48888a92bf956161638800aadf09b42bb84c90f861cecaf4849f093a560cafe8441094a1e5cac2868f08123264ab755998b520062ac2c73b2bd2127c24e95832bfa09b40eb95852aee31bc42d8018ab0b075c22087972b32561400c55fd88ce11a400c870b10ca16a2afdc7d1098557e661286d91875573e0eb95ceabef005cad155e984da181caf455f581fe3c9aaf9c7070c5957c6abb82c70ffa20042a6887eabdf102434755ed83a64e22af5cd3b1bd6575aaf4cdd504d9396e00f89011cb6075c00c55e79c6e2fb2af2cbf91da22f3a480c01d0a9e2402af1cc41183a2f449498b9eabc31adc03b55c5982e571460e55d7979a3b6c5e555c79542341c46288f318a957169b38c149ec33dd47b0555baab62f32ae0c217012155765db8c5129ea2f3a7edc5a700311ceeaae826d0e7619f4ae095c68e7709b439d95c50d663f6caeb8912abbb311c3a095ccabaf1acc3e689109fb709b4aae873b2b8a12f430485190aee481c25295d728b21acc7ed88fd28b24374aee95df83a6073c065808ea41f1084768920f07f55776abb846eabb71acc48b4fdb8d221e5c236846b122e1f1c7ed886f24fa576a7edcfdb21ba576e00a8df3004257663a093bcabaf09b4aae857710b231bcaeac607098d1cee2bb84c92392130c35d868f003a1ceaae9c8c51ea95576aae860704d957467fd892aab9f025c0e78e730d1d57369de8c50ab93299c68b88c51836394c614555d84da15dc2648dd508761a4422084a50f2e5574ae481d72b9a00646399598ab9b1a443cb958518e71f343e38c72aa5754ac5d855858132075cac2872b0e2d572613695c59baa10ec00e890192021a3a639cffb1ea231caae1d541154d557600e890111fe1a3a480c19d0e77073c0bd426dab9a24048fb95c92aba570cade873b04da1e5cae784bd01262a24ae287cd0f8e00842d98df2ab8b024cae255cfa3921a342048800ab9b23fcaae55cb97c62ed49938bcca00f401c629555da3ee572439d826d27a232cc56c8685058e4724aae87fd0122024c3cb95cd2b89557639d95c915b20b1c47e87fc9203572439d826d087655749d686852b961fec48085a700321e5c26280932b7e57363e687c710fd572e1978c6f012157268fb873b2aee11d48fb873b04da23fcabb86891fd605ec03893f70ffa23f423a55c783ae571a7f5cfeb0029571e47f8474ab8b23148a255c3aaee1ceaac7cc552b1e311aae0c32f0ff556fe4628a8cab5b32ccad68684ab7b00542cf93aca9cf2fe46268c5129ce2f3aaddc8e50d4a305c7d78c18ab730d4ca7655b78c6a18b43248e04a70f2fcc9c38ba4ab6b21f46ad511da23a2f42a9bc62f2a6e18b2ad9cbf9179e0d4c1fe5143a2862b2aad8cc4f1012314aad7cc1b17f231346148c47179e0d4c2eb874920be4d9aaa5c149073e0542802c22317f52cb604c846e8e772cb439d826d2a1a05e4ad68685080a05c420491f7088212943cb954b2b5e11dc1908091097a12fc03b8305119e1b343cb956f2b621f6c119829f2ace4012ad8c7c5117e08e2ad7c79708ce322400c8a7b0e8620343b18cb11552320c45f9164aa97119445d86cd08821294aa555ad9ce6127c04955aba7022ef2ad4c6372b41317662e8bc8a83330a4623880d2831569e6158c0d201e312472fc4d51cbd569640694ecab471c1400c80152039552eaa188f5156a3cb4aa555a18c5e18b49c495378232468e27680448e771cec59691f7088211d4197832b2b421b348d189130de6) (ReplayFast.packedGroup 6 0x3132b51c917046f131c03a8139098a09b421d93ad094a1e5cb5187d12d4a5aac7a88219046e084c20584150ece32c45548e1d2d5b31347148bb2ad571e5c252813908764eb4b5184c50fa25a9448496a7275a1e5cab486850dea56fc00b957d04c22314b55505b982a2ea460b905b17ad5aae8a496a9889e2f92b52d3832b7d5a8e09c843b2d4e3ec4ac193ad0fae5a8c55f9383045e1b14aea96a4ad4f05dc37c8686ad4b55f412a936ead471bdc34256a1906a2f8aabed57d002d5a7642c951ead274e0c04996618ff6146443f560bacc2047a7fac0991fe92afe0488093011e4dba09cc13911762afaaecc26707453aee5dc969317a12afeb4e8139098a1f1c3e987cd098e01cc21d8dd52bb209b475d8797157e23741d285550d194e1e5538aa11e5a39fc683960b190e4e1ab4ec8bd0271495e3598912957f495cb4e8acf08362f345e48ba1157e2eeab4fc2972a1a39cc04b8282ad3b2e945f98bfb17ee2ef45fa883b29e93aee28c935b1d75495e5fd8c4918a62ee492b8be6abb304e4aec87c7117613129f4d3e917795a6e1138010ad2f2ec45868bc8ad233f0c4d055d9827222ec09c84a50f2e13147d8851d0f9a1f4caf99691117a5a5c60a95d918315a662eb8f48ad2f5a145538f411ca6308caec8c26ad23241cb3488bd2d22305460c969597522f04b49c8171d495a46b4586a5175e48845e3568f867e3bdab46cac518295a2e3528c3cad1357cc3c18f82a5df4bbc4d0568797f2503ea0789a087970f2c4634f5d84923d72b42c8e5083637ac5de5683883610ac5de56818d221d4c4d0567f821e4e22b3ec8e511c23d7c40489a117ed59ee3798684acf303fc83e5677874604dc1d5567588922fa2b39ca3727120ea2b38c809111d59be5fb8acf179959b60648040acd7088c5f85109a2122feab34cbf12ccf1a945f5566183aa5982b32d53b18a9598e5fd95b1258559860e68686a217442c60e55e79dd2579c5f8565f8df21a2444d8ff6a6b715349ad565da8f2085a9acc54d26b1596e1e38bd0acb34ffc80894beacaf153437a8684ab831ff486595c110fd5956344868d0e1639cab29cc391b2e300ab28c05307de0a82b27c40107fa0c4c15d564d97da5904768564b8e1a09b49a75649802a05bcb1a4cfd99fa2b4ab23c2610755591660a8c0f1bda2ff2b21d06b16d9590661086a5181d52d6a5a822aac7f110c5f1563d88862f5ab1dc35917c958e66ad9637a04e2ca2b11c24f02023b7a062c0c500812b163528c388a331fec1948800827304e45629623121e4b5437b8c8b2c021a14344851d0a32151c39f81c5032e5514b1ad62900ed4dbe00a8df3002e4dbca5f56338582024412a8216ac630a54048562f845a085ab16c1f51afd58ae5fb8ed1179958a6438962785821ff2b12c175011d588e09c8916ac2b54147ef870d11f612e43fe83251ab52b1609c826d2b9a2b14b0a890eac2355e4b08562198e20222b0ad5cd094a1e5cb0a961d117e1c2c38395d32b3e587c46294e72a7a2a9aabcc25b07460eac1ef9578ac3f21d412e8794958b04e43ed850f0a3a1f5c1368797121e1294af99609117e1304a86961d1ff6574c43a8795204e0c9418f8267012208e40b78077060a1054aa78bf9176e2f945628bceac3b240cac58684ac13129421d96090d09586e379862cac3316cc5f1429faace0a7ab0bc5d72489585625287971baa131421d8fb10a3a1a14af996098dee569e46293baab17168473953118dee245a398c44f17a50b462108400852b51e43fe413982720a5496a8910852b0a5439895fb0fa201cc03a856b2c021a34805801b05a11cc609c829504da45a43e187311136411e8c885471fee4c443444ff782d605d47fb80768e631cc4418885d28d2216c865950b297e45546f983ab01524cc2398c7fb0ffa15342a3843b28f222fc3068439208e02441608077122205bc3448731035553e61d583a329f20102988c6f912210a5e34282970d1945a68e487d910ae1fea09cd5cd0271411e00a9155228a426c8b24139827209b414a90470a3a143caf989090fa2147c42c87970ff64d3c21d870d0d0622fc306843907da45a49cb81ab2036547c06590dd2b16293a8b4c3ed03b607dc0a680f72a9e2fe45db8be5179e110c1db8e0b261a27b27fbd0dd011d04e613682951fee411c48487d1191621649a7870d1f421ff421d8683117e183421c81392a3e43741609311002a45a41d5413980e206ac709813903ed562e522909b1519411e14a885923921fea6a9cf571aa53fde3e191c91f4136466128c3b2b1635e2639c3a5074601041309388945f11545eb43bf844e2e8a14bc1d105050a5614a87972c1231cc14b87c30fa21294ab486cd077e31346238ee3108a28ba1dfc3bf118e22fc82443bfa5aa1be437a8e73098e1a3403a807320160a0c00d82371fee231c1d6838320910a5e14a960918e64b5413684a50f2e130c262807300ea569c1df87c5052d0efe3668797077e411c5fc8c4d17ca20347fc8d911ff9411e46388bf208d0efe62a8bb917ce0efc46655a78de61bd473986f9094a1e5cb0a87d90d1a402caa2801b068e096c16b833110625694ad356158d1a1554aa2961384ce0eaab08c01522d228dc1d54297852e550aad2c8c52b490a5e4628296ac1f0eecab38bbaac1b313c8048c711e69582e5f0902d1ff9))) (q (q (ReplayFast.packedGroup 6 0xbc5cc553d80e6402c3464237919e08da1a1c351153908de11b849f06861a12a94c8c517f23134a9d880d28295236454873ea8030fc41d24343846e127c2b58343291942b6a0090aca91b12943cb8ec917f23134406958719623ff2a33cc3f0d4a4bbaa2bc2d3276b0c9419487948ec32f041138ba8880f2f2c60b8c3b25522e621a1c237093e15ac8c8849d0f2e101c385870700320d0cb0484bd0faa12feb0f87da868708dc24f868d02e215ac20387070dee46443858019093a09b4252879710ce49dc1a187c50f2a08fc1928267097e102c20a90ad118a306c6148c3f1c3a361c9b644bf8f861f1402a8797097e102c21b83ed0c1a180c0a888c50ec10d0e25287971ea20d0ca468219276a12ec4628c4d188e302c60d9467187d4ed603b82bf068a0c1421b88c08687219c2528797097a12fc3ec8077068656b4a2b51fd863e0c12203c237093e15ac346817123221b3413684a50f2e101ca9e8ffb276a565425d87db118252bc8fe9528ab2b1e5c2529655003209b403b82bf118210dc20553b5897a1f6c2528ffb04da1e5caca9529295e4ed2acac6cd23fb23146268c5123fa3ff2ab4c8f5194a3924b57553d880e1e5c9adc8c52b1d101e11b849f0ad64644346826d094a1e5c44d88ab2b2a1f0c3e2953d080e2444ab486f500320cc4133935aaa7b56543e287c31156226c0b8849d003e09b4a9e840b2bf601d4169955f864a1e529add55f26b65aa2afdc8bf099154f6a9e84bf118154f600f823900ee54f41825595894a1e5caca95ad882a2314b65559f84b60cc2acac26d0f2e550c20582ad1ea212943cb8ec9189a311c771880d108a297c66187eaaa7b0afcb1b8018a9df175c6f65467901a012aa2bc2bf051a0c129adc8c7208f0eec62d47618ec22f92814cd07194b36a45f0456ba3224d6c28c80188a3b2f346138c192d4a2f8c6528b9a861b32c4a774237919e147409c823704da1e5c814830d2a7a15aca2b430dab3e411c28e902926b60c34b3088fb0ff50c361368139061a40a2823c1390a3a519c82395fb0ad61a34203889b0ffd411ea33826d027214748149595046e1e5c8235595a7061a0c7d85047ab2a54f43418413059a1fe4b5f90472b79519e28e8139046e09b43cb8f8528ce57ec2b596c8a8cf40a428e8139046e09b43cb9466ab2b4df4b5f5467861a519aa2bd53d0d063ec420982c7059a01dc0d296c728ae56f2a33d3ad2322519c54683cb149d54f634684071001515e0ea80caa6fb1c340bc8b0b2b7940a628e959f027208dc13686850d122b642b5854d058e40a4afd840b058e05dc65982ff2b8205dc9be8017228a37cc8b29457004140a611b851d02722b64163868902ee1a142a6826d0f2e102c65982ff2d7e40dc8148016aa6b2164481541984aa0cc228ec1392a6a43148c896cd2b3e1474ad6826d094a1e5ca9e87d12b2a102c16480170e0a550c4628c4d2832302aacad6cd2a7a57ec03a8237027254d486296c50d1954f611b81392a6a431434681712322567cad6826d094a1e5c3ec96d108163e7411a82c32afa01dc37a84c12a7a23145539594ada3129420a95492d9554d6b66959f0a3a08dc3cb96010d0a1f4429795352a922f3c6268c47108a331ab67c5d720f55b3628e890eacab1c1437a95a695fb1cec478451d8a3a04e4ad6959f046e09b43cb96cd2caa05c425295d310ce0b242058415087e0d1419882612d462bf2b66c26d2c39147609c95ad2b3e09b43cb87d70faa147428795f32caa05dcb0e870b002e09540b89609098201dc11696b8ad975a8c62655ad827208dc13687972b5a4314b64d3ad2d8f2a3452796b5118d5b160b8843ead87113c5f056b58082010c1d683b507522a42acfc13904da567c7ef8ae92d6a0b3c00b96c182ee104a8b4c7c30f8a45a2b5ad59f02722ba47ef82370f2e5ad43e591c9275a46445468a4f00860104a9388c6ad6b567c09c8ae9046e1e5cb5a96bf02f24eb4ade843b03aa183406556bf951a293c1e58a44ad6b32ccadf559f82725ad43e19601239246443cb82370f8a4eb4acf95bf098601d411e96bb2c6f1bd44884afd989a2f2c57e8be08ec330a45e78bb718162e741a882270762012407f8760ab3f1f0c8e493ad0f2e322442f87072b3e58dcae956b5827208dc136950d02ee05e4b5a890e9f2f392441a8f96ad7b168c2d38794ad6b5874383870b2b3e5ad400b88752c715ad638596b4ad7755f41318016ad6b2a34527804300820244b5a56b98586085ab5bc35117c6254c5d14ecd90123b347d7428d851a0cc2b5ac0212a4e3192b59cbcf189a10acb5156b18122024c04795b48e9f1d3c4a656afa88e2f8ab55c44f17bd35366128d4d17315a96b458c18ad1329d43f5561588563eba7d8c2cf082508de45f8dd5046e14742624237917a08da1c0c6a5182d08de26282370f860e0448684c5046e1f0c7d8826d0f2e5a24b0a96088703131411b87c308761e5c1c096a50f86243ab52d67b2c110e0609c843b275a1e5cb524237846e0e0448856a39dc631c470e50ad989a42b45d9564b908a23dc71b55c9802e0984abe438184da04e421d8797094a4eb411b84c52d4656fc9c18f510a3e3ec4644964b2be6005c164840b291a08641c0548d8ece2314ae48c1b0d4a30fa1c0c415002e55f4130812507020df4a4696ab2a7a2a9c70e56abaafe) (ReplayFast.packedGroup 6 0x1b34ba287dd16fa2d0c57f8797228a2fe4224841b2e821abc356893f2e8e2ad455989d11cfe3d741238be52e865cb490b57478836112436687dd16fa2d0c57f8d5d11e62144ba18c75139e1bb47ae8c292e5a2f92ba2ce4f18e22b02ba1ca6113ba393c4a2893f135e31d40dd83ff283e0ff2ba0cbf908361b343ee874116fa2d0c57f87970cd22394a078aa71542164c4288f2d13a25c647ae8be52e5a30a437685d718ea26c44fd836106be14ec48e8edf095e25f28a2c4372e8232cc9e88685151a153416795d1082205dc8a25741abc20b1c64c93c308222a343409382ae7f516456c56e98a9e5ba2b9ec8250a8e172426086b90af95cee1b08edeae73192c3598d1d291a595c9e888a11136065c0e281392e2207cc14a860f01ce0112b9bc01522a95cd62c18778ae67288c2dd51e38d5e478ab98c82502725c7ab97d719127d5cb631f8d630236542c4509728ae5716ec39457298c5a18bc27384e302320a54b6b57278dba1b7c63a893f0d5610bc4724247848e21449205725886e518ab91c5670ec55c861638076ae3f20942a3971d8d6a15f29eac03d00761df2733c5470af90cee19d93d4955f10cc73342f385e62aba9a6ce6b26995c6e005824309ba1df2b8cc4b710421d8ab8bc58b25b142464788ab314ea34ec55a8f2d08f24f047718e1d1992158c17481930b12184e84892d8892f163c309849709b90d8e4fd89a906c520460e287f1832e07ca1b1c363001214dc3f487f110220c42b8ac84514da2acc71d88f109961b3431c862cae2729d469d8f35279e3322b88cd1d0b9a192c359948d114207140cb813903e614940a0860e9ddb3bb4aab570f8232138c0224de39dd20cfc6f18ab6ae1b0f441e98b84a127312c61d9093111902e61ac956327e206dc05c8c78ae171be4344570994f22adab83c6af0d5a24f2a56c41b29595c160858040ae071d2c3bc45e9801a17a2b80c6350a2a18ba951c19d0d1d45760b78688837f277c55a83fb11e60ab49514133837e04ca2dec97322b906d6210835307f504ce0da81328a131424285855d0b795bfe0f18c9ea2ef27ec8bb56fd82a656cab7dc8f511e25abc41d96aaadf31cec479555b956a2acc73f8d3b1906556ab54d6a918a95bdea2c8688adeb154c9d656f38d06128c04856f197fa1a9460155bdab7a32caa94d529191157e62318461002d32de1248e8906a232dc95d4d559a0e3554a9993672bf15bbe209833102ee005ab76d57703ae5b4243fd383059e085c2a687fd065a21fa697cd2f11e55bae50c89aea6b705e49ad8cb2add3138c25156e7a79e1fa2b72c6890d0a05c42a18076a79f1a449e756e382f232cc92d840d0d1e5164af081a90ada1b2ab6ac1711e11003e92d800f08195b4e63e8092ada300548a25661abc22b62b06d5771f4d578635a95e0abff4dacae8806d02ee1a3c506862d0c6a044433355d1aaee560aad6cfef081d56965068634ab072174953406d80324e24036554390a22522a94c54901254e1e2a480189f2301d47c8535b8d1e15b421b91cf881a104419382d2a2d324844d54fdb8f2e550a784c2ff087d2436347817905860afc02284ed1a4515de399862c846f311c71d8c4c827308dc2bb84c70272181cb6a426dab5a2a9a09cc26d098e243409c9505269e08dc3488797094a3f6a691c01902ee1a3a09cc4c7121a08dc78481391a4645a44874d238aee481c24f868f033a155400e817b1a461a443cb91cf0d6654a4aa151cf894a1e5c26487c3239d3c2611b8607046e15dc263890d0d2212943cb843b09921f0c99586b700ee56147ed45c58c5a190c78444c7ada224342e284c7120e4caa263d35b2da208dc2bb84c90b8a1f4cb6984c7003e007421d890d0d2209b4252879726561a3c35b855502f6025c04a966104d62374b0683a90e764e1cab7535bada208dc2bb84c90b8a1f4cb6984c72b0610ec903890d0d2209b4252879726561a3c35b817700ee561436285a900320afc3628ffb1ea25834ae8873b2a5629b43bd823f06620cccaff45c5ada208dc4868691094a1e5c99585c512122314aee45c5846e15dcb6884c7121a4cac35b843b0d1e007434884a50b8a05ec04b935b1f4259829adc7972b4a58322e2c79726b65b4411b857709921f4421d84c7121a4cac35b80772b0a007c903826d094a1e5cb71843708160bcc48a85c4adc75524b5956e188562f3a2e2c89b0b89245648a826aadbf112488456dd982616dc5fe56db8e6657caacccba904922f5a456cdeb179517163478177115a17147e880188b8b1714aea48ad915a0d14acc56d98e82365ab6bc045008218cab6ac7c709915b4e3e684c8ab4f2ed45fb8bcd1736089c1e48010a3fb2ea460b94f317812436467890ca15b4bbc5f84915864a47f2486d6d1122a12943cb96d3215a569c383890ca15b08dc2bb96d12da61b2c0d489150cfe09b4252879709921f0c3e8840d21595b4e3958236ada3181c11b56cd979e2fe421096caa6b349545534915ad9a08dc33e93590a3258dc00c870d1f422452b66c23704da04e42bb84c72d9319fc92d9458ad8f0b0c209560b87c6582ab5fd5bb187659f47d796a4aa833d44aa056558e0a1c2400c56378dea1be400c560997ba1a945eb4381870230eaafdcffb156a56b67969595ab2a3ff45e555959ffa431c5d9402f980e2ecc6128bcb182e)) (q (ReplayFast.packedGroup 6 0x4e461f86dd0dbe2ddc5538f2d1cfe389c72881170d561d9a08bcaa113b62a9c4e28aab187e1b7c36e966505b60d4c21087dd188e2df45a18aff0d9a1d9c64a8be5219e429c7dc80d703ca014c1d68379128e08640a982a10d1e351c12d8257146e283408b8a8c992b0d4c21084551bbe3dc40da88510306021c1bc89af24512dde36e8bcf17f20d4c5be8b4315fe1b34af286910d521a245bb91e502a655d455944d1979e2df45a18aff0d9a1f443cb973f104e0d24af7953b22ba2f9417f83512d52559c173930d13a226ec07b8615254230a411f84d12ca125e645f84248ecf24f483a894910a2571a212cec9188e1d0409787d118161e5c60d84b5192a10945e787671d2a208cae1476795fe2d0c5be8bf906a61d043b38aa71e5a3d044dd8e2719ba17742ed82211242250435780dd1e051d9e5fc8353084212d43a088e50d5a25e43b38a5f14d226c44e585ed06f125e65be8aaf15fe24f44d3897106a6108425a87dd0e822d0c3348979044228b485b89bb13be593c0dd90ef02c910964508ec90cd21e5c097827115fe2d0c5be8c470fa2302c60d8c9517f20d942128c3f0d9a362c0acd4b102b1109625a87412e821a940258823212247945538aa11e5a3d0473f89db0849424625a8741156a2acc7968f411cfe2774212ccdd084a17ca0acc1392bc205626c5cec9192a1b3409787d100e2362cb328f910d121a142aa95a49e3f20c46ef4d8b85b60d945fc812f0fa2302c60d84b5188e1d045be8b4315fe1b3413887970cd226445538aa11e5a3d0473f89db1c4e337421285f313761abc1af94b4884b4abc2ed81fd03fe49044778593084a06ec89c499185b60d945fc87d11816306c25a8b7d15fe09c43cb8f1f27a25cbc9618e6b151a20844a281fb21ba2644418822b1b163ba264acec9183604bc3e88c0b188e2df45a18aff0d9a1e5c8488bcf18ce30fc45091f32cc1319e25a87410dba1b7cba086a50096319c4118aa71e5a3d0464a4c678e823a54557893d12922144aa18a6d1566319aaa1c4b514c2342c64a51f3979e04bc3e88c0b096a311c3a08b7d16862bfc3cb82db23e637ac5538f2d1e82389c64a4e1b8bf617cc06e8e1aa3e754ec3488cb32e722a32848c8a1025e1f4476486cd212257fcb324d37904e34da8f2c6dd0dbe47945bb893d2a8623ca8aec2c727865d2c5464159a3e601dc0ac915d151925e625a8741155e088449e90b7142e26c41ab8919099e25e42c5853aa42f485c3475753979610845fa46b19a7629842f586cd101a5c4c97d884510962dc459b86b118095d46049855282b30564ba65139916e177495781fd03fe4904477885108060fec4a1818522715d3e74a893cae9b4dacb2fd65f002d52c600f94b0acbf217414a4e518a9e128c72890229fd701c403a86b31a3a4f44b2f817b28d2589c7f5574b845a0b14182573991364372b97c6892cae05d400a94692c4d5ca62a78ac8ae3f06ec377571593422fcab88c9a117d155b64d08a40a12304e48f988ab21212a3e54986a5151d157eb71855f002954ee2a7936b2ba2348aa8ec1710d1d542ea8e8076a3e7172cb8f4d37886a0d2469b5091886e598469bc2c704660c12097c8a1025d25f651296ec86c73a345ce412f9d921f643cb866912fa0c3409786690f2e0c343668c4d188e2114b898a6d2e2a08dca9d84cb2e210c366238c4d108a2df457f909111e23a0411b412f98362edc3ec8c4d101a311c422943d17f204bc1868e9c825f311c626884501522f94ba286cd0e822df457f87970cd20fcc1b18c291a6e5c4cb808c3f12ce29b455980f702265d0411b951326ce2e747f181e9079e03640974363988e313442280a92e8a1d045be8b4315fe1bac37685d706c6114463a89a92a160ae48e5820b23e629b2a85c80d0fd651b453b842f1e5a5cba1b1cc47189a21143a08b7d168655b49b384b7156a2acc73f89bb14ea38aca8991cb06c631d269bcc47189a211431f97130c5a29b4265823692fb1f64764897d176e2f3c113974b2a1634dc5fc9729122157beaf796e329aa216c42e96d12e5b05dc92d96f6a9ab40dca6a8a8cabdf118c23096d10a9a216caf787feae531accb9c96570df25744b68550b979e2edc36697392cca18e4a858be507622f3cb70972caa175c0408d950b2e515d2e4be88c0ae9305e4b718d4708261c241668014ae8f11449a6572d96fa2d0c57f8be52d522dec4e282e692fb22fc4be5145909e136c3bc497d9d92311c4be87d89dff490411f83a292fb306c3ee8741176e2df45a18aff0f2e19a4ba28eff228a2fe4a0a901125de208455a8ab30d5e1a944e88e7f00c6250461f8f5d14422f94b968c2912fa14ec2c4884f0ef15cb6379972c92fb1d042eb89f906c20d7c49084af09b225f28a2d14512215d0e23184612da15bb663a85bb03c21c928a2c5cd2e625c948a286f52dd93bfe09c86cd1dfe151c2e4857d2e621a44b3296e90d1e054c90b8bf90892106c4d0940f154220c44ed87ff055a0ffa90bd38302f22a3277fc6cd2e8a306c09c874116fa2d0c57f8797242e30fcb3286a50dba1b7cb7497412e8e3bfc5fc89a1154e2ab44e889331eba47ac5f291cd17393bfeb9297431dfd5d1eba28ab5156639fc69d82472e4d5d0e5be8b4315fe20c44288c75127e05fc03b86cb21ba32cc546574190425c646388e1ea42f) (ReplayFast.packedGroup 6 0x21244238eab01721a2445f96fc817311045fc841b16fa2d0c57f945905b6399c5f2835901720ff43df898f28a9399e138844117f22df45a18aff070a094445f899728aa56ca160c11711fe11049a68bf8840b106c69d89dd25860fec402917a81d3045c7648c4d10b2311c450915514da0814386870711fe3d54ba680e90fb222fc450870d2e9a04e442c843904722c442b591f281d330a445588a10f2e1f4460584d51b0208fc19882c128b252c40744205822e3b2462695351d9230fc62688a1022e4554a838a6d139e04e4454885917f2311c7338205176e4dac7ae8be508da550e23596d0840b30a43a087970fa2302c26a96d91b020c6445f82049ccf15ac7338c8b0d123fdcabb96d0840b2fe45e78353088231345a18aff0d22516448095e5241e0b6c86e8a8d154e081405789bb057617848b45507822e21647648bf91f0611049a6d46713d6273c8cc8353173a18f4853862f17ca03dc9f85155914221645fc841b1a7635944ee89a10d2215ac9a691550e1a23fc7aa974d01d253565db8b0d28cf22fc5e740e99152228409c8e670fa222fc21c80e8a2ab1a2445f815322aa56ca9a6c7071f061a2445f84412df94c360818c9ea5b711949a752af9e6a3b8c70e880d278200ac2b1841503260ba4205893d055a285c3f592db0fdd4a6e36d9234a3d34d2465a8f832e02119c9c484e7286e006c6598f9126b50e363be838d136143668f4862d26924362933cbfd17fe2efc2eb85ca9c7f551400c8e3ea4870d641fe5003aade59a48018380a3d35c04ad2515588824d3a146c467206e024209dc01522ca426c8aa40e981220a3403b816f01d2183c0d586650276032a146c8ab23d20b0414651f3ae7a02448f4807702de03a430781ab0ca607da8f4c2c1230915ae2a7856aa2ef3384637515dac8226845f651498e1a47a289cca8f2ad943be0868040a19f26845f8430b94e23bac41f92410616223a85dc0d5159942460d881ea93e327c49b350718e82336c56687629f733ee45e65041858e4f0a54dce8115353fae0bc80929fb748d45664fb9949a2fda6b7cee91ade2f4a744c3c717912936224841706a606fa49cc65907ca03ac0f88fd68de32b24b9f404d927a24fc52689390de201340994e518b6630f26efcb4107aa2afa6c5c2cf042d045e08b890e992b44a45924b778b663062502c5b3184d28066fb8c54932324f44bfd0b72a0e24624bcc93d127e252451281e12e55251e3a0893d127e09f45028919144a5bb436d971a84630b0c1189184880310042238164822f045c7ed423786a21d0411383b11d1208dc5364767a0e205c4358c3270819172e1a989b08a13033472244cd8bae2f5a263c01924850c367e5885d208108de5308d65217627e20e0cdf7180905665f88353178d04be5ff86d9180504ae05280a10e51045e3cb8669022e04ac764830c825704ac488412da06e535454688271f96153ca2c926682571e5c09787d11d92302c08b8c470e82134c5be8aff02b217ac33487190b9630a426a812b17f2404455a8ab31e5a27146d08e7f1a7627747138d81047e280445f8ded099a188c5e795e5116e03dc65d915717ca3edc0c383ad19b211041d4412b825e1f447648c0b188e05642e58c2909aa1accb2b81c10f2e045c3a084d316fa2bfc26388bf02562ad46d08e7f1b02365c3588831099a188c65d8be52e8640dc11b8a8d0e5a5b8a095cbcf09aa1acc38c874109a62df45a18271110223c447a883110a2110411b864f173a5b84b5483c508a624a40438a2913721d9c4f58a0f147614246f68623025a04ac45b80ad10462cc23b3cd3b1906201439695ee8d63153c72881710d761a322e5c6b30de618dcb3d84d1941a18b2263c4c72392499c7e542378c1e518c94d882a82b31f7408b812f0fa21e5c3348ec915fe2d0c5be8c471816306c3a084d302b22f3c11b8a3b156623c447a883109a240445fc44d18882306c60594ef18525d2445094d4846f12d43a08a611a763374b8c8e95155e088449e8941142e42dc29d89f906ae2484267897e82b3306c11b8bf902b20b2e559901082b3306c3a08bf90f2e1f4460584b514c234ec3b1880520222ad46d094ef1852519c379899102b108de3e88c0b046e28ec55988f111ea20c42209725104a5354a779749185108de69b87970fa2302c3a084d3096a29846858d3b19ba5c643b1821905d608dc55a8ab91b42296ca778c29059630fc35288e50e4617ec20a80cd070607a418bc3e517390b2e3799660846f2df45a18aff11e223d4428934c83cb389c45984b08383172cb984117825e1f443cb86691d922d0c5be8c4718161d0408b8c4d101a21140f28c1b117e2f3c0e08bf92d9a022425984a9154e2aa45508e7f14f2341c11b87e911e6163c8bb8536838331342128c47108a1d046058b7d16862bfc1f986b114da2acc11b8e2b11e6163c18b81c1010e25244d782ca884b21dc6388e9485972034188946d0fd610cc53b893d1e5a389a0f2cc47189a21144068b7d168612d4025940522923b8c72f858f0382297c3778cdf062e38aa08bcec9188e1d04366812f084a25e45e784d117f20d4c08b94592dee4f4434281530a8e153403b816b02de5b44546885d068e0b2ca0c974d08822014a76411797f22f3c6238741025e1f446058b7d16862bfc366879705b601c441383491fd6)))) (q (q (q (ReplayFast.packedGroup 6 0x309c6108bff181e5cae40b804a8ea73024b5284b50ea6485a7c0cc1318322ff42db881709aa4b0c5538aa91e5a284473f8eeb1ab2142c6c08e310432011c7c057258b662fdab91d53325dd562636c9588ae373a0c1cc4e7d87860d4c73e56fd8422010aaeec8bd04455716b78812f25dd369e20d84491b4e2b9c5b28b2b1322303a804cbed17d62fa45f89669201145a68b4862e822f233c08b55419b222114af34e5fa87e31c47fe4a65896a299472f8c2518760e04804c6d91cdd397e40688452a82397c553964111c12996a9f8a6520110a6e25a829a945f28bc5f554218c82358c8b4c62d141a055285dcc2b108a309277fcf511b2e29b45388a61156e23ccae284b52011317662e8bd09503305c4228c1c8fab1ad429f86848527331496140c386b21d042eb89891172491453884b7095e1de43bd8f8b09b6093c65d80c318e9055634294210d1d045e76480b9022e19a43cb8c5117f21f5c1388154822f3b2454087dd188e1d0405c87d50fae2fe46288797102e4b0c20d8aa715425b3479689db1ab21d8c8b489170526045c438886f2da211b46238e7f10621e5c46083d91dfd330e06e90ba950302e47648bf90cd21e5c62887d704e257740aa499399862a020aacc4d100e311c419874116fa2d0c57f92c308363bdc5538aa92d963b34b66833d1e5a3bac53c82b71ab22234806855d0922160496c8a211326018c494800d0456111c0aa835729d95bb6aa1963b1375577676480b918a2205c5fc81170f2e5bb4628881717f21f7462387410d221fe447095dd255e2a9c5548aa12a863cb44ed8d590616106c8b456ed99161a240a995432dcf53ac5f253ed8d4a4fb2a75c35908364b0c22194eaaa87245ca7b9543120545a65a18aff17ca0d6422183fd07f626ec0ff9229092603048b450d7a1ae30a2b66c339107e3bdab56c5a10aa55946072808ea55330f460c8bcd25522e6ab07c3bb17c157ceaf98c14965b025c59655ff88d6240aaf9c8331d5957beb0788c8a1d3120c2428309035e43a2671cce302c9571e5eb8bbb1bfe2e22ad2c5632e4556663a08bc8aaeb105c5e6556d87b6047aa9dc5a50b42128c0495535812e025443d55218c860472a89d34d2bc21a127f2c86f1fc94b7eaf092df0d09541e0f8873ea84f1694a134f0d81923c34347856d0d115356297900ca963139caf95455852a5924048500d8e9240329a6c54d159149067629240a5b75b9c47052af8a9a2c92951d289029e4e5c2359388a51307240e9814ea487205c961521791c2239420d93a6a3e7005400b9288a2f73114b468f048ff3151ca9042938d661a149e88d1d0fe61fe409c917b25be05d445f808f087208b410b82932e9547a60e78902a2f71acc68e864b22ab0a0c30750d98af61a12074c0e9188d3a9e23496e3011d399e60a8ac52e2932a60e281972a8925e65f98bdf0836490a4a3c56d0d1d1efe5f5959920862f5a118d16508424ffa05ccec9022e02e41188f5512f2313423383070e0e1bdc3668c470e822df43cb86690f7e251c45f8a551476203461f8c290e822df457f87971836175c352943f1cde436c30d872327d62a9c60580bb03623cb43e88edf278208745db47bf989a20346238797179e5b8464196cb154e3cb46d08e7f24aa1efc5db497991425742096cf5510ce119c09696c926f908c608b8231269d251e5308d3b14ea4aba44dc54d04ee4a8c64546f18a9a1bc2118c1171d9202e423384692da221942bf844125b62f94623874116fa2d0c57f88810f2e22844848c3f0462306c352936b189a2034a1f804b154e2aac5568c0b1e5a3d044cf89d11cfe296c49987d12e324f047718bb7044a12bc1db82491d3a544c1cc8393179e02ec8f48947259a30a2118c8a1022e3b2405c846708d25b44432844125b62f94623889b189a25e4614823106a2519a118c46708d25b44450889b189a20342bf844125b632a465986890d0a54a40b88405081214fc03b9185046208b45e796e1176e559c54e4ca9901a1d043488f3527d62a9c55685e1138a274449988bf195125e62bf8be5188e045c3cb94e5181625e43488f35154e2ab479689c513a224cc77184a9117e2f3c1a88ca997ca2df457f8bcf2dc2559c79392a1090a0dd405881b118f125e66598685141a436244dc54d2a76485a13bcfcb26d502e608b89091d92311c08b80b90f2e306c3a08bf9083630fc35288e5154e3cb4b8c8aab14b639fc6d08f4115422d0c57f8881113609dc7c18c2926da175c72284b5095e26c467c80b506be247451285bb269e1b343904277913622843cb8c1b0e822fe420d8c3f0d4a23945538f2d2e322ab44998aab14b639fc4e88b7d16862bfc44084411322302c3e88bb71eba393c5f2846d08d65b442bf8fe52d5a544c9e0897903ce09da4c8c7410d4a23945538f2d2e322a844ed8f41096a337402585f30bf6208c45b85db07fa0fec0c181ff132103a67ae8be4817303a43cb8ec917f2106c70e8aa71e5a39fc6d089c52d4620346238117113602e47c1934f0d9a3d5418394d50f7f30a45be8b4315fe1e5c13887d11816135475384a91bda360431188470bc63aac160ccbb195102e607487971d922fe420d8e1d154e3cb455089db1cfe27444e28d3b2d4630fc623811711fe0b04a6a8c2908821e5c9e0880d17f2106c3e88c0b09aa3a9c25984a91b02) (ReplayFast.packedGroup 6 0x5e0c1fb4add87c20fac93a47bf875a0f741f383e924ea59a435287be810b02145778b3316da304c5f88c410836112456e88bd178e05648d08b95225619245ee862f075e03dc8f5c2e723cb27449f851a1878a036c899d13305cd2b760428c3918821d045f88c1316da2ccc5778c210bae22f45e3815920ce26ec5598aa72bce4dc48088c831cd62b0442886ed15b926b61ac89f9139e3d0a042c8bd010a26b45f98c1518925a34b01971517920d4c7518d3b172e44ac3248bdf21f70ebc6934cd9af262f424d6c085117a26b45fd8c1d17a20d4c3528ea3173e44ac3248be722124ad431749ad810a22f4457811713c21a94b428aa71e5a3d04633862f0c5a01bc344932b0d0a45a47d180c90aaa0734250859d2dae01cc0bf81970aa65d344d68805114a3a742968efb174a013c5c54c678d4a5a145538f410c8a192469f8c67162e2d4c5de8bbf08925e1a4f0cbeb15c62d845938bc106a61124344815319b253b44ee89e11042208c5598aad23ca4042042c085219f5a34b9150098bae369e80890671565021645e88af1102045c3349009010a42b435296851b4e2a8468389db00de579caa0868926561a14bc1883127a2054c2a6835305a213f41568523114a1ff2856d00917d6303c5e08353083611246bc8ab313ba43ea804cbfb183a442c5e883530d4a37ac3a09282810b02143528da70cba1d04ae29783177902165f58c0f2f16106c36c86ab0d5250544118ae316c2018c5148945137224f44b88c1d2c821b648088abb12662ae452d8ab313ba2ad46d08449201213fc32e9589171e09c40f48727090e16ec0428340a0135904b78964509aa22dc8d086229e4f289c2dd4da7a0125e3445b8da6915f1a443348f27115e2ccc5b68c1317e2310485690cf0e82106c224940f0b262a9c550885113b647ac45e8158a3d70ff44dd81bb0bae1bba793c691182a3124b0197232e2a2a9c7a088bd11a201bc9f1862f225603dc7938bde915f1a4445788bd11a2234c03791690c5a18bc69684e302aa15b42a986cb02fe069c0d189ad17d65a142158aa71e82271477d8b8b22563f5c5e995ab16f526b611183531fae47acbc984490e820d4c3ee86692d0a483c5538aa1055a26ec68389db0bba11647748cd902ca20c442889770ffa26b440292292f330d4cb42841b27d62a9c79689c50ed217bc1bc57978f3e4f02bc3c41b13231e744c848af9f221a4444081172f16234445e88d300de4cacbc188af2f2d5e0ebc58adb16b62fb45fd95470db223dcb4288f11af22a9c42884531e82368491f91271dbe186a457c22306a622bcbc65275af165e1cbc592752f0522be027926d0a52170c45784fd0556007c11d57978e825716ae28b9f17a25e561a98ea2ab8b5714bc4c35321555716bc48bc29b4f57143ce8da6af273a8c5cf4ce3875a19a4bc98ce32d0a10ac5538f41138a3bec5c5912b07d6354c9c0837299c75e4c1d6822307d60f843a08ce317ce4424793579397d656741f591eaaf175e2c5f54c6798ce2fac5c596852f23361c77d4c67a3d60d4cb428aa71e8234fc7518b0f171a2d2c3ce8b9f18ce4bba855d685154e26ec2eb90aaaf1b5e2cbc8978b08925e32788cbf3189230e4b018b971e225c528bbcb9f23022f42671c4491aa65a1420d8aa715422ab44e289bb1a0e276c49985dd26ce116447983fb07fa4f7c8bb88512452435467151eb983a2e3c5e096852672466a3dfcc1d2c7a2ea45c787bf139a47aabc1cbe722165e0a93ac44924ea4bbc4d086d9155a2e4449983b922d549d656b8b5717b223dc93a5791a2163034bc7c741096a5dcabc6d5c50e8212d43ce97730836175c5738b6516562642bc5cc1d181e5e2636c92eeaf0f2b6c5ad978717d95c8e5f9972318915e1e5fd8bd32f0b23dc6d7578393421d041ac9282ab1330745d48c0f2b122e3a11bcc1318822f1c5d78c3b17ba1e7c11b578197da303c610918117215dfe4999198aefb2f0c5d594f318495dee7988ba0aaa7554c60c5779803a5ab4347577797a230345dc871f173d5dd61118bf2aee748342f94d498e823522bb8c4b51e915dbe60b8c25222a30ea85ec80721795db660a968d16b15dae1d883c917112ac655892a0ad2b4e2400a9558a8d72a9c64245e9844217a29f9c15328d547be71b93f323de2ad2901d2031aa64fa4b4a881725862a9c79689d11d3a4fc45d157698e822fdcaa88bb5179a35261a98d4893871f4c3cb8f812d2a205c4e19669174a2ef492a8aa711d5270e40b87410fa61e5c9618aa715522aac7968a5b138635643b19719095e4434185929aa21b2f0c1a9910ca53739fc3a093d51b42175c4dd815906c20d4c1af8ba116a6247467c8ac7253631d2b4acbf7176a5a945e69267844e0f0c0084f8198325a545f54753ae5e3e043a9881724ce2fc40258be8a4cf205c3a092c3154e2a847968f0724cd3e067c08beaa80b5da42d99759183a5014606576998a63064604873b2809480650285b316ee30249009404aecf1a243428a0d2b6d5d961d88b349d775d94b9885b31d755d96b378c52aec71ce40a557618af620babafcc0d16b230aabaecc1d185628d45cf575b811e024c0488e3eaeb31cec4198c4eaeaf005c70c43f9825e5bc41fc5755983a5d2e25a8c0caacb307460684b52ac93bde19e8ef6ae93151cb9cc6b50d095cc6b928bfaae5f)) (q (ReplayFast.packedGroup 6 0x91aad5c6092d3d531ea63814a9de3241c77853fb8d264feaa12c707284951462329450a8b71f0ca2d4b4d86a62d329f8c35127e14c0e2ee9302861b01c4186428d90e20a32ac4c76d2eb14df69be8cb285a30d4c168557b8c6e586a480c90127a155360eb95fcaa831764a7443f58c7a0fd287fc26721fd543e1f996dea9db156cb8b54d38b4655eaa10c6fd2a1d4dde04c9376a5b322fc1394d138ab64b6224fc49f1a254de61819378907f24fc49e8c75107e2462a07c3530d4a4a0c76853f38b5e1c829f4c0a10146122a9f1c6db27bf0784391483f907e092c3bd538f907e4c5c3bd48f988a2214447c53719b8a41ba96ac849049e555a95ac6d91f114a6e1a08486a4eb02ccb275269a5065a12917cbc11ae22e3a8c0d67518062efc8c08b8ca17f112477490bf2ac5471631791c50c69487e6078b8f1c462f5a901c6450c5e5c3c316471f979a2e6c604871f176947ae4038f14846f08dc61c51e5af022f0a870cbd717762f748708b88a3b707a44f85173a2e630728bdd17b0f561e8c5da517b98121e945d34f619832305c7b095baa2e72f445fd8c412f2a2e7a712c5e31c4944366c38e00995f036c1d98cae9f3719747cd50ad889242b287cc3af07722e1a867cbd327ba2e2a855c74925053ee66098c0f183a2f0475dcb8f0892466c8438d7892f32f0420d954d2d7e172c55048af965a240a3f8c1a303b11efe2218b888e6f58f45eb8b8f0772304c6078bd7171e45ac4e68e22810b021445787bf0e6e0214a108737010a184445787190cd21fc46228c15102e4b0c5508d0713b6241c624960312f244ac5cb8b71166e2bcc86749799892580c6228b71166e5bec4bc84571aba5c7a3f8c737010a507427184e70c8218bc07b88af022e241c7dc912b2156046408d96d726de31cc45e826106420c9c75d82a92c5e144caf0873f0fe21a227dccfb90b66205c5f392c3117a0d6455391e517a13ee66298afb167e2de45f1963f00de39461ac83af23d533fe1ac84210766499239bc8af010a1cdc3dfcbf3120e5cc239bce51115e021439b8fb9188a308c60288170836175c3d784b516b24b0c35786ad154e2a847968d0713b643b43b188b5120e312467f960308ae50541fd86ed05be3af239bc8af010a045c32b910d1f72311440b841b25862a9c55089c513b6241c45e806f18925a5c1a99603009e0ff487c87370f7e14b2886c0851ca23ee45798b3716e22e5c4838c492c06433e03790ad88360d4c8d04e2386b20ee47114fb9810a22bc3a089071f7255442d9910aa1570f841ee8eba9f7322f4037841b06a626ec55395932586201440b8fb918a539464578085182a2ddc4838c1c966b132c2d58522915f242c04247bf8a56127496a40238792008a2f7d179243e0ff2042c8bd1ca2021459a81171e224cac9af88af166a3c443df83ad0bde2fc461e8159178e2e5440b938e915f39440428b35225619241f5862f01ee480a2f7c6a5075a42b4322852d290217bc5e693df26723c122f7cd530d4a17bc7518b8a8bdf354c3a0841b1da222bc55388170f3226ec59885ef27792cd61d68bf3188a2f248678b3507d62ec2788c7bf21561efc3a08f1107d60f8cbb48d5327d2205c9f6910c9e231d043528f11179a2b4c5de8bc31e0a205c3cc841b154e2aac9f696cd277a3cb452d8d53096e12bc6ac83e125353c46352842b11ca2a9c7a08efb2f122e2a3dfcbeb18262f0460c8f81190a0f841f58aad2c7a5dfc5c740859ca202147888ef122d219243df90cf97e6305461c8bc92f2a2e5a3dfcf11010a394477891690c921efc8568bf1187a05645e38b950836205c1e294d2a15b1a948568aa72c565cacb8850ad9e5a3d049d28efb17363c1c5c647bf9e221844728866917d62b8c5938bc118323e0420d88170e821e6464283530f7e2a9c5c78f2d138a26ec1e2922f1ab21d8c2f4c4930bd13c467288f11182630e4855cc3d02b230845e387410bae3d769418c849e23394408b8f1117e6311460a917b1792308c55383531d465db44e28b97180a0fa4b4b4f118e82394408b8f5d0d4a5a145538f411e5a3c4445b90ab17ee2ef46ac836d0be942ae1a9806e9ebb2fac5718b61164e303c5e08c191f02106c3a08799190a0d4cb668753154e2aac55683e91e5a27144dd8a5b12662e3c6ac85e10bc60f147f88e0d03d208a4110891d1f7646d48ad87269e231a94b428aa71376551c2eb910d17865cbc1f490aa9ca324140424ce386b249a47ae4c67802a006485a96ad00e615b40bd8688810b02144894b1d9872394462049e1a3b60a12457cd53179a2f8c5cd962b08420ecc06d91c08f7f045c32483e922d10fde1a993ec87d31974027932b26be14b2042c8af010a0fdc1f487bf15de2ccc5b68c1317e23104224841b13c22f1c0ac822323420fac5ca49e198820f741f38bdd175e3d744e793f30d110fa61d68c492d1a580cb8a8f111a7644ac32483e91aa6349c5ef47bf87ee021445787bf13c21a94b428aa71e822c745e890051df60fac5cf4b1d8d4a5a145568933154e27441d68c670c5e03dc6718bbd22e641f458e49e193c230723dfc3dd07d25d9c34486451c0a18ba1fbc085075a22bc44090cf07ee2bbc5998b6d18262fc46208c210e8211242eb87bf178e056456ec9bb05cd1efe1ee83e917ba26b45ca43f78f7e42b43528add0446) (ReplayFast.packedGroup 6 0x694065959691ef24140378881118616ecaf395fd2c9223dc18384610ece003cb0886c38d8659046118c25175637ac406879f26b11b0e7a88f230bae1b0ca998c392d1a310c5d88deb08f220341138aa710964fb47968f41247e0d5c87b891e8d873d44361879d14c91b0e8358c3b175e10ac406879f0d8541ae2eb86a50db2368c83d835506ae247e36c86a50bae37ac5538aab1e82368452d905926da35448fa906b123e25f283dc9b120f62a844564f23982a304c5408c171c6e5c4c55948f7802a37cc4e18a372712006400b84c7294e0eac4f38a1d11ee3c8ab24d5e7189230746158c41297e442c35284610ece10ac3a0800f189e403c4728e352c224fac553836d17723cb4bcb55fd918616ecaf3890500de2204afe96492c061d9c77fd64d1dfe592cb208c23184a512c5ff4eff981e30545eb8a8117fa113c3ce8efeac9b5934b25964118462f646f590bb089e346ab25c5d72cea0d445ef8bdd15ae2d5cb258be08ecf57444138fcb15b23fbc3b356759ea226c45508c83101a0e04456564d981e304c5eb94df1b5e113c21593270d22335c5d48689171e3e8c7cd5649802a37cc4e18019002e131ca53933113ce2874bc255fd920a01bc46185bb189230746158c41297e2f9c352842b06a20ebc883975d019a2a74b018f9b181a5644afe804aac0707d40d08766953b2f9c1d78351085631245dc90f5153a57f640295d0abcf02540bb86890d1e15b47f78f910d9610440d3855f2b2f565c2a9801f05a5565e2a782cf011d537e6078c1317ae30746d7938b9a9e37aa946cb77183941861ac90608b774a346238741251a06fc5fc85bb183509be15582a7063e09ba2ddcc290bae30fc6238b4316fa2bfc20d91790d4a268436b86db154e2aac7a090d714b64db482c8e4506c20d7c25a84af123a248c5128c7512ba55e42dd872903d2079c06f528d837e01ba8bcc6a50bae26845538aab1e8236844dd8a5b1aa24db472291f5237e0d841af92350e4624640f4895701bd369e7578e868bb74a344d041bf8aea06fc2ed86f717f2306c61485d7188e1b343a08da718a9176e2ba8c470e82176a2f7c3df29bd176eaf38575837e15d42ed85ef0e822fca2f7c8b50dee1bd437c87190d9a19a42f7874115e62dc46f98c49060e580c977941511ea1ab43578ab31a7627748bc81b5128a26bc106500999ee53ba562c7732575176e0df85750dee1b342ed8c1518462fcc8048c488bb706fc2ba86f70bb62fec48597248bb706fc2ba86f70d9a0d4c38c86690bde2b145b28c2b15ce2cac9778449082e1ab43579011156a2acc4e289bb1a7627742ee85db0bda45e41fd8379128207fc4904ac58bae0d4c4d88aa12586242c6d3881718a517be1a98b6115c6307420b92ef089250548088567156634ec4ee85ee8aeb06fc2ba8741184630543668ac518722fcc57988b31bd62a9c8dc8f411b42186c2c190208aeb15d46118bf3182a175ca078c38a0e73a745da4fdb9c022e7a7ddcd4f1ff1270e00a8019138515d62ba81be9f03197402787d320761c5c0ea81cb1f293d862f683749e23005400c801714b938361e28b889387005c5494979875e2dec1ba822120e51d4e4198c168aeb1b34afe857517da2fac5f89669257a10ac5fb8b5b163e4e9c4728799154e3cb47a0912720e115d6afe89132bfa1b342ba835306ca1d4caa885d70bba2d94b20964d165630846e98aab102e5e64acb8a5b1fb51d4e1a9940f136230f45508c848aeb1c2c1a995fd06ca30644bc8e0d18323c447c088170f321d4cacb89c30cba013c25288fb0a5214b49c585750ba5383620d86cd171e0f1464288170f3255e45538aab155a492c4e28a5b126608a47064979964e2b8c6098c0f18320d9420d89792d7e3d8460b8aa7155220244198f2d14f2403476682b71c4a27fc1708e589c1b2c9c5718c13171e0f140f48e0d1f7646d439355fd86ca2204afe8bf12cd22414bc155fd8d9a0d4c48295fd2c92175c4dd940f156a40446205649ac824bbc61555fd86a61b343348c1d16c2303c6098ae325de4044a0a84490d22159c3558ab5156626ec69d89dd0bc6558c8bc8153127a1a344b8859f02ca06b438b41bf837e02143a08c469fbb19642e68fdc837f021460d8bf906a630a42eb89b1154232140df55af888e558a0dfc08517f2105c60d8c290bae0d4c4d88aa111c620144dd95fd06ca58b462a8449037e56bab16c90918a157f60428c470e8257f2b15c0dd0d4e17d240dc81b0452336aafec0852bcf30fc6148c1b0bae503c5fc53638bb24d8a8d0c42b23414dee8f0937a9bc720d46f155c5809e58b27f2c1751fc9549e9c49526995f0d4465755a38e12568a012c0a1004952a623594a8a997075ca6555bb8f3a5b62ab5c7a52ad552162ec9484a6070d5c981558991025622a91c39502060404a91427d8f3e09f2888c3c522214d8e0139362831741ac0c5426d9b9a09b28f8c0a523e139462278e50aad323b4ab4455f82f2157a3b9c03b0ee5423e2eb908e95630ebc5584fe59fca5922907c353241d549e51b95269b47136c6d14a9fa5f62a7aabcc7992d990c2e3cc830a996f0f0c65b45c589e217129b7c0952af124ee00c936e804b009449d54a990ea52a2a65c095299550363fb940c9b8f371c0374033859e00ca95ec6a7257947ce00c91f291371c2c44d42478f3e))) (q (q (ReplayFast.packedGroup 6 0x310c5e58c4b0e3a2eca75fcebf266557de38287092bed5b6623092feadaf31145d888071e615b361d783b7174153ce5dc8c4f2b1253cab5fcbbb17c22f8ca798ba29c1f0ebc707569f97c2201c5f1569982f24e1408c8461019610340d280f4a3b7113c8ed4f9797c22f8c7cb8ba2ad2f18b431784a11c0a1a3ab3ac46108c624eab29c2ff047959363168a0d0d09592e3178d2d2bce0472b24c32305515906181843e997b0c0c65e4dc182263702ad1c6492256425c23095a2a70b44ac08983e3212e1c14afc9384ac4734341d3530b8082010c1d3520da41a37fa909d2131f114a6e7a089bb0be60d741ad930a9f7b113c4798d5d1f7a36a4428972718ea021c556893f137224cc0f3842f25350d9e45e8366abfb4ce456155e988ca0f52af1c35d124129ae5358c48ab63306460e8c17217a2ea26cfc5d71b3d0426072810901953bfe14680172ae63bfa946d28d182932f641797611979565e3868ea6aad7175c3528ed2a39f10dc03b8171239d3e5e19f8f9694d7314c6278be7177256c4ac487a52ad629ac72b532d8f464cb2a99c30f06360c645584f45946e4e247a29330aa3b0404310549fa4b60b4aa1dc44b06721222936c4d92e0549460b88412958b0d441d78ac511ed47d61a889baa2bf304c5938b6115c62ff4b6e8e3123fe078436d8726a20f2204489507b8d561aa48ff471da4a23a72281cf4112d2271488843678a06230c2dd836717922f0c5e08bc7179a16cc5e8871d051a0dc479191648e3b2f245e687990d4a2b4c58b8b531796575c912943b0e393c8e2348efe851b0a340bc8b0a9dff05dc7d880950e1a3a9c1f4c54f1a450a3643882cd051a153c40143718e164d5c2a6886f19121a3c7c8976108121ffa1b3c5031226140c7918367118616ec385932b26be19a41b8964118463084613972f1bd6205c3cc8aa71e82495477d8bab17221f4c1f4437186e230e461e874120f61e646429349154e20c42d28e7f11a2233c291965286e310ac2eb857f0d4a37ac5538aa915563cb47a089c51b4248fc53c8a5b26da3bec69f962b0bea449c8fa93e3095e12d40068923141628844b18d1306e22dc426f8cc30c422dec08243718e8241ec1b884652692527c4188c4b1ff61fa21b8c42b102e1e649788d5920e22ab41b8893327d10d9e791850306ce59046118c21184e5cbc6f58741102e1e645538aa9277a49547968f411dd612945d58d591df61f4c10c8b910cba013c1f582ab258a14b21b3cf230a06175c1b38af3166e2dc461c968d188a10ac6f58b59102e38d45538aab01aa036c7a089c51b4248fc52d936d27c612bc661800d12462dec5058963020a188455284de86cf3c8c28188c30b7641ec2328367187a205c3cc8c85154e49545d783e11dfd0d9e83d846508561d042eb86a51bd62a9c5568f2d1e82368491f89bb12664db477d8d3f2c563914893905923ea12bc1b3836d12424fa46ac89411736393c1f18bb51dff2d7c1d2825b1dfd41ee3a085d720f630f45ee8c8521770d44941507b8e82175c3528deb154e3cb47a089bb1c8a0d441b68d5917c53c8e28188c30b76303c60a8f23183141ae7c897609e471e6440b842b0e822c9c5b08ae32af232145538f2d1cfe49546ac8ba9044235545eb846507c22d7c1d2823f04b6327477f9357182d3bfe9c4870d2bcd355673f89d106a24c844dd85e10bc63b7c4908779107a253263ecfcf24b64a640654ae1938a25e256ec3af13a2368499092a1072a588c30d40bd86a2113c1d788f71f7a0e544798d5d017a258248fc8f511e21104418903691ef0d4422783af15b91b0e60e8c410d4a30ac8838b81168e3d044e2953f19860dca281c8c30b7601bc48288f701321b0c36685990b46169c48f85032c82303c6118c211bd62a9c5508f411a0e3bec6d488f51f122e445ec8441184a0f8c1d1903726d609ac4028f8100962ffa281c06f120a1b0c47b85990b46247c2cf86cd0afe220446185bb0a0609dc9b58171100a1a347f7840d088223e68af8c828a073d4447c8c1518725a3462185d70a0523e663e842b11f230ec5708f8891f31a946f58e6f154241ac68388f898fb304c5408c17085638dc570cd4f1c39247e3668c49183a30ac620910b0d4a1d0473795e3181a19743e68f810a462ee425282270f3e5a62361c8f7120a01bc46185bb26563bfc87b907b0d8659046078c23184230946f590bb101a2a9c5508cc700963cb47a08d070a5e2ffc74e8efb26ce1a3c63e8bab172211040bc926d15291b0e037890511ee230c2dd932b21ee41ec77f88811ea215fc0378f230bae1b0ca998c392d1a310c281c479085637ac406884d154e2aac9f68efd1c6a3cb491f8a5b06ae0db43b28ae10a06247a361c06f1e46175c7a888451bd61b0c5538aa11e8235542f98451096a41ac60148458d220e0434288450a5e331a361c4ff00de230c2dd8f231ea24cac6f58aa715423d046838e012bd2110422896e320d61b0cb698b9524db0fac1ea507ba0f630aa87bc54d2a3a09da83dc42b183a31043528c49201e56446f58e350b862a9c06d8f2d173e3a7432e8bb9009e49b277fc8f70132025c482806f1102230c2dd8477001e05c413b81f51ea23bfc7facc1d1882442c5f3900f0d4a29961a893ea91ef241446185bb11ee1c5c7fa8fcf03a207540eb8fef0826496c346843f00e6) (ReplayFast.packedGroup 6 0x5b8c7d8808e87d3025404b83e886cf05dc231925b2bc25c2a036c36700da24143838504945f28dca5d48f981b60de246cc07300e220ba422c32d10051d9e5408c14847b2bdc59d8b75193d08de02280410c6903cea29840a80db0d9c03680850d9a01bc45e80f3046e192411e82232eea40145f58bd30e8238ea11ec36700da021436688bd01e608dc03787090e0a244c1f5823d20062a9c55089d11a0e4004b2c91092b2221145f3423d846e1d9c4e78ab3200259648848be7047a21161a392a1047e1ee23b3cd3b13ba320cb4288050d2259a4ba6856b2a1e06d489c82ad28d21ff2079c8bd00de0d9c03680850e121c143b386b101e659aa358c11307c61ac23b3c8bd00de0d9c03680850e121c1436683e1108a096c1d18767074e044c8b98a9d20051d9e22088450ece45cc47c9576908b11d4b3947ab868e096c154476782261ac6b119096847b2fec8848c49183a31045818b4717025e1c6064237a2e65c9c8008ab3157634ec49996850d4a28ba079d59d044602f62038b8a80db244c1b380bd00de22f411e806d0d9a1c1438487ab01e608dcb9791a320b503ce38487050d9a03ca036c23d117a01bc1b3806d0c8a02f44898767046e43d482d975d154e3cb47a88e3b17be2e8c66c8be0847b22f4037891300da1f341b38645017a4e140288845047a1b34afb84612d3223642718529094a31746248bb9189e10ac3584c5d953a10ac1c04a9d954e2a847a08d07276e3e2460b8c3b1df62e6246cd23d203a18acb23423d917a19149018d2d2bce57e4ae48a99284608f2422cc5d2bee1d9a358c79f2d45174e35884108b634cac31796e921dd01b605e891306ce01bc45e85b100da08dcac8905b194a19242e9406d80da1b34382870901e61eae54e94be81e703cc4228dc08b6302f44898367270a236445e806f08561eac1c08aa71e5a3d049db8cb70b622ebc61d8cd9901a3a7265bc8bd00de2b8c5b08b27171e29cc3b0922c8b631a942d895a291b322f41b3806d0e0a1c2462e95f72caa005c00a88d92615317623095828f572ff460196f10b622e322e9c0bd1f7a113c2e98bc917422efc62e8bcb04921eac4798e811c55174e35285b1172e2e345c28b990f5632da203c6a50b6103ce5ee8baf27ca2f1a05ec91306ce02f445e8407183a31042e9862917ce4a9466c87050e1203ca2e9c407188230741b38913017a22f431490f71ec1101e1b38913017a191445e84070c524a9436687050e1203cc2e9972681e7191445e83eb009e5a541a396030f723e540a88325021a549407952a58c8a22f4b258d2d0c5a18bc1f595e709c604349c4901d068e09543dc45d3a54a30545eb85d3089e5caa952cf510d4a3ef471d808b251f20345e5440786ce244c3e780bd0c8a22f4037862921ee5c9c3b386cd0e0a1c242038dc08ecf1d9c696862f2bce4e2287bc645117a0fac02790f70ece34b4af39694a1ef013c38287092d2a560c1a38d0d0f7118a632283e10c5243dcb6c91db9a5a471608d9388880f3ef46d48ab3157234ec52d84069f7b1a945dd85b1171102f645e8913017a310460e8c49181a012c402959106ce01b4ae8936b0e1252fa7b0ccd917cd02f645e80bc9c2f2a84683972e87032394471880d0701101e3528e1f0e421c8c40285ab03d2522c52440bd880e244c1b38e17017a19240378ca5182e2f5c2158e1d089e0d441d791bc994b3d446528e3b17bd32967a88ca51c770d44215844f075e349c69d8d6513f23d844724ca597ba2f54816804a817b5c9c05e8c1517be2e5c6528bc8817b5c9c05e8c17171e2f5c5e0971f0856476a05ed727122609c444083670c221a9405e8ab31a764bca70bc36700de01b436687050e12385c6e0cbd71b82270a70bc84517ba131c6e0c44f2ba223e640288f8908b1a946f58aa11a0e36a447a93310882560a036c76700d9140e11d826e817b1d0405e85030f3a3ca4ba088230b622d4c58b8ad31f7a2eea2d8d7911bd502f65c38acb16962c3c5c48deb1f8602f2203c91306ce0f84b6c8dc100de22f4314806d080e305461c8b9718865e44a1f440786ce43dc07b891307c25b6445e862900da01bc6e0840715c62d846098c1715022e3c5fe81e9101a5c4c1e2879d08562114947896714da27c421284790b62385c9528e3a880f0d9c87b80f712260f84b6c88bd0c5201b46e08271080e5d628d1cab31a765d7287bc62907c2348431a91c5074a095c34784631a1a05e48d1462987c25b6431495f680db43dcaf3806caebb1a9497957599826300c5e38c3b108a512a314c3e12db218a2203c6a52b46140c9798aa712d2512c20352f391c2203445645038d4a2c8c5ae8adf177e140c97955a3971a512c5cc4dc187c23704ad14cd999b22f42b97c5d32d5623d2b95cb8f178210ac66b570384320a92b4bc62d0c5e5a5c2739702ae4f304c5778b3316da2f745ca8bc7089e5c961a891a0994b0d4475145d39f1232922b8c52b0a5215c42e9517797f6442460e917718815c8e5f88c13172a2f1c20b8de8945f28bc5c78bc123322faab8fcb8f07722f5a8c0d18117d15c5e61e8c031bf230eab8ace0f17815c466738d0d1a955c3e51b94a0a2f745ec6228bb10f7a3012b81ce050a2f1a3c28b868899b30d4466c564b8c5e34b4786964a8c531c143848629146e3482b6bd6d7188547f68fe8c18adbf)) (q (ReplayFast.packedGroup 6 0x1c7e3c68263042a5b04a2e46c58d8a00bc38f8c19106a3072017cb49005d1c7e38f919718811c7ebbb88350e3d1b168fe8b49005e1b1461e8c21178e55c45d746c5969200bcbbb871f2efa17542eb8daf24122ad22eacbd717ba2f545f087431e2915d63c890cb0f1513b63e484f5199a13b22b5c5a10b3a1e2a27cc78d0b4a1e42276c4f500861e42019c033120e01b214dca85154e395c76d8bb2810b43e4706403380da230c03780330aea1bcc042403380da242c019806d0c821bcc14d8d2d0c5e13e49c484ed283a138c45e806f251a15ac220951922520c842ea9697200e18a63e983eb21a1175629e96612be22c94038964110fd15ae54e86f30c5e13e49c496e30ee608dc3628f5105924f4c12a8e3b14d513e60bb81d3001d13b645e92030c52046cafc95c9046a468c205429b806601b4379941d0996190445e964d141a1a4435a829b12161a3c0bb905f192a1dca14dc06d121601b401986f3283a283434781770c825934af0890d0d2218bc946829b2cea33041d095371592085cb178f511ff608645398f2f11c10a6e379941d141a1a3c0bb86412c9a57844868691117a01bc2058773082a3fec4738aa71e5a13b4539829b24aa2e9a276c3e106ce13b46ef403380da242c019436789f601369c48d20806722f4037806d0e3219a4946803309fe0d9c36686f50df224ec27c856b04e213ec54e936b06a229bc026456b9ff62b64ac68afc89f70f84b6c44f98df21bd449d88bd09f20b3427d85d5270a44a451a44fb8816104c0b8867f0d0659042b54367a51a01bc27d8f5106ce2a741a88a6f22163d746294a6f953a3d4450285d71376113c55a96f886cf13ec3628033117a01bc036836714de1104230967526aa2adc7258ad8956f01b4b3a85c10cae1f4c57b817908122adc55f859d04ae1a14b1795e095ef1a2434795cd151316742914a6f80da0d9c27d8ffb1ea21b14019928d00de003cb718a6f15b21cec5448ab709961674342869115ed2ade2e086572baa10ec4678522951301bc56c873b117a3fec7a88a89156e1a442658af7a21a23841f18aa715520e8c73f8eeb047e1e04b6b4ad9989253cc6294ab7adc6003c1b38ffb1ea222f40378a890d221a0488688e107c62a9c6398f2d09461294a958e5920e52a2639d8ffb0d0a14bc66396de94df0f84b08936f07aa4d5455f44fb917a01b427d853d0ee631749c2832f146b20bc1818b2510ff50342e947738a7a003cb71817128c63704b208f0910fe2afa29ec0750d6a2b6227dc06d0066195c94688bd00de0d9c27d84412cea1704b2b854d0d221ad4af08b252be220c466088050a7a28d46248ab718a514f63e985230a561294027910d18924f3462944fb80da0d9c01988bd001e05c47d184fb0a7a595c2a686b52bc2518cb2095848a7b24ec16692a70816432c95244fb87c258441d296570e723e6c53e4033a51a22f403680330d9a1bd437c8e81127638ac27c8ffb196d13e623092a7059a432c6c983ab07460f8c7a74033a51a22f403780330d8a2bdc7fd8a05194a175c220844f1906003cb718a9d154e05dc6d084fb07c213e47a383a489f71cec7fd917b21ee480460244f987c258441ea8abf0a9214f426484a2806701b445e8a6f006613e427d8a8927a100ce9f280330baa31749c284c9059a20bc180830315da56049e1877280675b8c9798cd900663e1481b8a89219649429f2d3e50baa31749c284c9059a20bc180830315da4f0cb1953e5adc64bcc66c8033059e40dcaf08a89219658ba537c06d117a0d9c01986b72bc20b1c544967514de5b8cb208f091b825702544d5e1058e1adc35a869115121534537964110014f4eb77840b08260becb62505f9ff62a7482f94051891417e227905ea21b2814523910d11c14edeb20840aa74b0bdc9e145d58d6a151cb5391290baa11da2b5d3ad0ad65a4a9d1c7490fd54b4e3d28e5698bb11dc37c817725a6317496f5385aaee57c423b95e10df22b62803ce4b200d49961248fe0a0bf5be4af58ab29a9b353460b4e4b9ff61cec51a4ab78e3a2ee251ac8f315662adc69d8eeb11c610acbbd8bcc93930d4482f404d989230ac5818b8118a62f445cf879921f2205c215835124ca28d452e8e4b096e1abc4e389c919623bac4b6881b0b0a01329b5c6570fa6013c1f5938d0e7a4e5a9aac5c109c24e1caea52f38df21412952d6e3013237040489251aafa468e11a9139a4a23c227c7cf8f11e943de796829aa1eb0d2c17882fb0815416e180823a9ecf025404c83292196104c20596d505493d8617b964108213c1e65982c9057e5b940484e81989230ac8858c0d18a637b49d18f069c572a7494696fb140a2ad455985d71e5a34ec9d2835113761d046428c449a430f846908d0d074932deaad8afc899b13345ec4a95aa2a1fa2544c441251a57c49578805106234bc65b4a6fabc241047c28cd8940b28146114a5d86a229ba523cb970b662e6a019ccb30d0a595c56c8cd9002e00ccb0682ff10fd1dce5278a931522297401089e7006a291c54a8a1d15121e8c41d84d50bae113c47b87731ecd37062a793d12bc24de4ac24cd9957e153c9e886b509922c94576953b09f532de6248c2b280e3032652c73b2ab623ca64fd35509093176af882c726f2104257bcc4927a6559254ecbe72c322f7a540c351075e4bd2282c3e902ee) (q (ReplayFast.packedGroup 6 0x238418286570a562a9c5548aad0812520477583a501ee10ac64a490d8f1620c416d8691094a01bc26486570a5610ac4864d238f1620c42528153117a0fcc20a840500de3fec26486570a562434028826923fa0f8c47283a5154e2aa455680f71dd632569818d23192a03ba691cc531e622ee264acf41192a17e42298451004e48fc690874316762dd463b4d219e5a1da41b689ba921b3fec12f804f11ca2a9c5548f2d1e8229e46a68cc90e8651b43b482211a3e03bc18982b9135e286429b805b1219347e60e8fdb1855243622784531636021a17fc54d10d6544a15fc12f12160afa161c2c7104e1ff20a8c301223a0544ba5959484270844109878d14d6102a0a8c1512542243215fc2bf025e0bfc01988cf058531cead893c118e50b0e00f851702ee005c16488bd15ee102c00f8ccd0aa61a1434786b702ee0b0a65bd4d128390afe46782be94df0c0466496c3189d0afe17f812f006629cc4a394d1008a29bc25084e50d225784691809515ee32dc09795e1057e1adc348840b00661e3441888bd082a3c240378cd907d20eac1d183e324d533661918f6705460fac0294cb7857e22f418f826704ba3fec41482391b9a0c1420a806f07d223945538aa11e5a341caca8ad92b6212d46068b73981220d46034ad9ad5e157c60e910b1e7a30322afc8ef2ad10fa68fe83012d5e5df42eb96bf16b20d4460391fb174d0bfe46782fe86030fa41808bd087d33364180c8f315663b94ae542ff87d20b3c09780332cc201c4037830108822bdc0bb868908221a4420a8ca305fe20c410b82591a3d0c062828ad906025aea1f4c8cf07d114f6594854f16490fa609780330a7a598445e8071196e02541f492f3011e157c0e980f516e619246b14cb795ee5b8c558854f003221b45924b73806604bc29e88bd2cc201c45b982c7012a0fa4979808f23ee157c22081d30392410434880f5082a328c0378831196e1e4427a8f951a3f03bc66ccc531772205c7854cb780de08fc0778c5317ce205c9508fc311d52dce5b98af715b25904a314b7388c64bca4a3c179128e32ca097c03312261f040978cb71bb62dcc04b947109f133360398fec99832f749508bc6996f00cc48987c116e621842b5878b0d1e13bc7f54b73922604bc01987c116e62bda652cbd1189e1d0c7fa41a99f221b2c16981a927853256aa885d721d65df263dc54d10d6334262ec5a10b3a390a4a3c9471db12dce45e95e695ef15d46868cc10f1929ae197887c921b5a84b5f415182a22f822bdc7e92e1223ca2b9c32b0f2904be019812f0f8215ec6df85728af704bcb7180330f8215ec04b809910c213e46b6878b09de024c12c82151f3a104c0b887c121ea3d9445e96408af700cc3e085738ae6376c00b800f82ee003a090c12103f207622b9d6e300661f045358ab114de24342508d230d1e218c0b8878d0d960c7c2bd857311612ac602180450f2129be342868902ee15d4250804494d75b8c56c88571f962ca40b88d1e921b3e4401987c10f221e2c43190cb05a605dc45e95ac8d8b13a4a1c456d89de31ea1c0d6092b8d04be019812f07025b8c835932b0d8a025c2798fdf0c5a18d42b68649023a235472046c5806604bcb71932b070241ac362856d117a579c7f793692b6915b67c896b129a2128c2b686cb28ae454a362d6e30a0a2ba41fcc019002e08da1c0ccb30d0a1a241c084f318ba1684adb8e43046d0e066598689117a05c40bb83812b6a3c1c2058f092d76534431688d514e50e06344817102ee1a1465993d10a8e08dca3182c39e125aea097c90d0132025c019812f0f8e13a46b6859b05865b8c1c0801f199a3754a1c4381a6565b4a161c90d006604bc3e3826d8ad61a120a8cbcb18965b0c5d9833f156104be4868099012e00cc03788bd001e05c47d181f5025e1a441368f911fde3fec20588e105a6085455384f91e5a1f2446a88d700aa05441d18af6825f243404b800f02e207d445e8fa32dc600cc5358c5d0d0a04bc7fd80930b3a15ac45b8ccd14de23543628055273509b68358fde825f00cc4868a6b2b3620a47fd8c5d098a32cc0498b73292a16742be868702e201dc161840b082a3c241c096b9154209641328d0704da55a41fc812f11de12d4ad84b73ab363fec0198ccd14de37345b983f9223a0d446418aa704da3cb44dd87430eb6305c639d0ed180d0fe67fd8dcd16e60fe48fe84b5089e57ec4794c5d8132025c9c3868496e72f645ee86d91f2d29be1328e4308e60e8c2d0960a94d732cc43593d1206e024a486c033117a5b8caf3890d0f8e29ac8358fef15b2102cada8a7305924b8a535c033121a1f1c0078171117a579cb718a6b2b6a29cc78384e5008a102c7849410921b22f4af3800f02e207d4037803314de1a448358fef121a102c7fd95b5064a0ca447080d30f1a2a9c02a88d511ae3cb45b94a6f917a579c007817103ea5b8c037803314d61a147fd95b51e0e320c2058aa71e123cb4b5d96b1094229cc53788d511ae01545b9d5d9272e2bde36296b7005d2b66b71850515d228d600c8017008a28d255bd4df17812436b7180330a0a2ba400c890c94e71e443c5832d10f929be3e4825d0f2129aeb7180330a0a4f4448687c7146a011481b886d002d28d6a629638921b13d4b1c886d002e270c78884c7294e2dcc010487f906a305a3b9d1131881) (ReplayFast.packedGroup 6 0x392e596846f1a1a479a570c3af0836022459894eb154e060c5704065954e34ec6d08065205d2a8e20d8aa3139d38f607f89cc9c5703fc0f48e0d888627326efcdb118dd27361ca89cd299137064f68aa711d631ba6a2c70b1a8935363e081a89a4706942b5868e99b321b499a4cbd90d64aba65bc4f50ae9325612f83e118fb47647b94ad9977a433c5f5490d97ee2e945fa94f5177923765f48bf70f7a2e9246ac56b094215d243fc86d100500be079802f10fb1c3438fc469001d15ce0bb84c988d215ca017c0f3120a00ba0d4c85f28b900be079803310fe00bc1c284650e3e132400e8179035210343858f4529260a341ee887c8e3f1194239826529222d7c46e878c899303cc01783850066132456c870b1e8a2374a4944c9805e0e14079803311aa1c2c7a2887527f900be467802e8603007c00b84f510ea409a17fc8071bf2493c790402f81e60c04385803305fe00bc00a846709910bfe00b957310ea1c7a017c87f01e60c043838c7d024a1c2c3668033192a21d4233828d01221e2c26584a10f1a0afc45e823f04ba015448682ff005e01bc6078bd71f562e3a486d5ad0d190bfe0b88fa3121a49dc98e402f9b9a3fec28e802f00de320c5538f2d05fe37e4b784c9580322ac263ec0f306021c2c0198c7b11f6517263dc875012213943c5430190fe03cc0198a6f0352233c1804ad980661f1c43f81a9006603cc5378ad90032131c6ad89c31e220084418886914f631ce3a191ea95b300cc049932b0ad906a601980f314de006c0bc8cb3002a1a3c2a6853f035129be2339136860322f41804a6b91c23cf45568c03174e55845c6430191aa005c01980f310e61e2c279812509f209646b68c7b0ad60c02486c1711f4607d40a443019b9a3fec02a806f11a2234c34295590d220c0401788e1154e3cb417f952e91ab03cc0198ab109de2bdc89b801889df21cc277878a90ff241c079487d999a3fbcb7a462793a2383a309c8071e1515ce04a855e8427376c00b412f9d6e23c2079c12f006603cc3e081a50426007c6ed80170df205dc0eb8fcf1f6222f47f78ccd1c79084e019812f01e61f040d288bd0426215c86082c32a3e05c42b986f90c262ac42a791911fde3f3a2cdcbd9099a186a2b9caf70b365172109c033025e03cc109809502ee075c2af42138f82069457b821315620054264c2bf1b25084e3e081a5003a242c43f41a58b46169c3c5415198a61ebc60640f5984e554430d40f382a204bc3668033117a03cc07a87c90f8e235c0d2817703ae35047d8890c834b00cc0978151117a03cc07a87c70f9201bc36680172d760b2456c9653081657e426440f581ea02540bb81d71f6221f438f40f595ee005cb5d82c915b244e410940f3806622f40a8812f01e61e5c3e488d501ea2b640d281770c26023c2a7919120d61fec09c878315d9069600a801914d503d646a80f3025e20a409c94cb00661f1c3e48055117a054409787172b6a15cc31394d10c5605e406588d72c06174c0d2814f01e915ce2b9803291ab00cc07987c90f2e22f40a8812f11aa29bc56ccae910da0b344018683197a174a537c6f92c6e0054535d1651ab65cdc010883123e64cfa46ac12f0df200cc07987c70f9222f40a886cd2b6a23543c3890d11ae11841d1490d89922f345e88bcb17762e8422790bc899313247fd8c8291ab03cc0198829027215ce0a8812f276a15cc6c996f3082515ce535857281e703cc489487f8e2e53442ba461383aa075c63e455fa93e104a079c03302a204bc37c857515ee157c079859b90da0b344018d930a9e01122afc6f92c6e005455840f38066054409786f915ee15d437988bd2b6a0afc6c98045093a1394250832301e608e42af95d91d9e584a2afc8291ff604bc36684c911c2564c34884150d1a0c140b880770e5e15f2191c323063e1e32264caa715423cb46839569183a314c6278df918190afe19283290f1903ce09780330df20544ada8af70aea22f412e80d30652364c02284e5065203cc66c4151806604bc2d385a30f161f1c3e487052d7a15fc04c8097117a0afc63d826508ee054215fc033117a04bc2d185a70f16167c37a8099012e235415f8fdf164a41ac2bc95bd0ada420215fc7050dea026404b8829027215b47f995bd1f223fbc16993c2825f04bc48582be860313245e641518cd208fc10a8f9d082605c46e684151ff6238c5508d07154e2744796843f05b60544b5783010b36157cbaa95948b37238c5548a791dd62a9c79691fd14de47e435786ad25f6184caca430191c62a846838ad9060105466e6815086030c048fe96af2efa2d64b5f844f1819132660c955100472e6c5da802318110bfe7968f4105fe56521f4c87f18310bfe25a8bff1c022e3215fc8cf006604bc15f86c5099201bc45e801f05fe026404b84f90ad608fc12c82650d0a11dc34895cd1f3a166c20a83e88d8b13cca0e43e99b9a3fec1f488e1154e2a8479689d11a0e2b640a8c1512b61166e2e086c4899300cc15f88bd025e0bfc2648829027215b4b5880330f8e1f243cb806f2dc632cc22086912b623fec4708aa71e5a565463984b5044e2e9a264c12f00660afc45e82ff0afe02641f9866909f215ac342868f0d221ad4af0815302f20b6c0498cb7091a13bc251878b094a20c42cd8d23121a0d3c134806f1ff620a4264823923fa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x40de1c2934924b6219c43281771e8940c600b9030996f240c23584be96c7219c233890294970d1481b45d18e1a1c2c38386cd011a22ec2e886f1811a07022f7ce2d1be5070671681c08ba35b441838c29181622fc160453d81ee08fc65d83ab17c90b06623879d204e1354626874916fa2d0c57f8bcf2dc2320cb658aa7154212a47968da11cfe49548f693c11bda188c3be884703fa178c16044bf98b223221fac017059255cc205426d88d617ba11bcc4d18a220246058c29189a30fc6288b63188d0236046826d0a7a226c48487072a0a12fc48088691176174434886bb28b21ae47e585cf0ffa4374abb82f1046e356c45888bf08da07243cb87c507da0fd45a488c5176e2fe4b4d8bce8ba3226ca82890110d21a1434490930a8e073c45094551ab514f6136808d0e0e541425f89012c0202ac35996051a3a18dc0e99154897f21a43838a6f0de232d46ad426d811a1c1c136885f1f0612fc04a90f70f8a420225fc08d097e09b442f853d0d721744332c707013213cc30094bd1f6117467c18d0d0e0e1e542788fdb0bfe18ba29ec26d097e023442f8f830e0e22ec84987c5221912fe136808d10be1c1c5379073196a356c27986350c5a18f47028a4a852705d428b426d811a02ac38396051a3a55ec06481cd09e613c466980451fb655cc7c1408d811a09b435986f71a3a322c9e89505039e13d468684b884db0234434826d0526541448080ab113613d425c878b1a1a0cac3e288a1039e11b43fe96f7058a09a2149c08d10d209b445d870b0e1a101458882931c5e1994180c8691f42153c27a84b9064a22843fe42938e161c34180808d10d22c44202826d11760a4c27a801d0a9e54f429e4293897e15d2046c293196e09b445d90cf0d66347434281530a5e424c89b8903121220c44398ffb1ebe319c6548a8302ea02346e688c518a2395c5db408d8d66023425085430f22174412f873f0c9e44e4b738bf8a27351fc46450eb90be245a867d0cf117609b4875910d917e4432889c9030c022bda886d17d2c0d43ae65b829321ee09b486890eaa1ef025c7e150d192064344235825f28ba16743c750eb996e240c149826d0d1e073c6be90d1a0be11ba867c85f0155424e342856b21250236046808ea1271a240e78af690f31acc05542938f2e09b414987c510f1421600d843905b1420604b81cf08da145c347801f09424bb243cc8bb21250a4e45d95db11761f6c3cb8cb704da1a1429791c901563fec43c9081106223146268c5117f20a4c7564f5f9a7629d4ac98cc91ebd420634486851206073c237825f25d2356a43cc8bb0d121e5c04a91370506110423592d90c1e37bc3278878996f3fd442f88bb0dee1c3438586cd04da4204a2e905f196e1a44a2c82db210a401c60587b7176d32de7fa870d0e16217c840945d11761bdc82f826d0ccb32dc02a801d11aa1e2c3c682970d1a1274133860f02f6545c45f83ed0cca065c0a35085860e231457f8b4316fa302c6148c4d187e1d0cab78aa715563cb452d8e270e461c849f181e7210942f669d956ea12722fc4629606a10322ec7fa87c504da22fc7649606a0f704e4a86927102f5417e43a9334a0832edc5fc8be52eca2f3a7f9cbd5253a2e9a7e8c80923ad15f647d840484db09b4434828d080a1bc4a8284691ab51016385870d1ab509b6820885f0afa29bc136934f08d222ec202869120e61f143cb88bf2a923fca2b6c56d003110163428689196605c42028409270e356c594859d0a7e530c03b96fd230915f61368797117615f4ae988ab88ce5b222bec70d0e160c04820885f0afa356c0488179275a174c2a988bf199915f6820826d10be55347b288ab114222a42be86830942557c209457d8272128c346857d0f0e05c47e88076a08309b445d87db1fea29bc3cb80ab0d6634743428cb302ee0c8e191830104b221cc9744323aa524102136c8bb064629bc839905f10be240c234945d09de09b4a2e869128b20c0c3c688bf04e60964ab388c91fe7302c6268bb7204e1d0c79a87b71fe62a9a181c09302f21a3c2ca859d0f1e09a41a488b106064e9282fc32320be02aa839ca6f070a4d2423288732e5a3d1282fca6f11761acc68e868502ee15ac78896d10f66410646296d086471c2c38686f71fea217ca2e88ff117e0afc1918413081605c4b208ccd206f173c4585027901a3132803c7b30f6a2e9a7ffcbe5179e5b34b708b309feb22ec9884ff39e5a1d94aa78227179d1efe3df8b8a9fdb2c3468489529fd707a48dd4fdb82aa154c28b80730aa932de385870d196d3f3e0f384849f87240c0e785170d1e12843c54ea7812a240c0e785170d1e007c2508ffe92973734ab78aa91dd629e46649092915f223472b894a8c0321cc4574123803a05e4753812319661804065412188d205dc0904d4586a210ac6a2429b9b9a0a6c7968fc3150634ec47595d685b30b64a964fb19f6242d27e1cdcd21262234bbd895312962eba7d8d38718ba5d427cbca7d07553e161e18b849ecf1c2c38688ff25fe59ca7b2c70b0e1a00627a3cbe3179a3cbe2158a809e2b10ac4758351075e4702784cf2d1ab13b96385886f0de13b6600a8019007d35168e088ea949f0a34acb8a4f22ca05e46a24ecf8b6e295454191470e4e1ca471886db20f53ade49e8e2584423892740c7b127793966b8790cb2c91) (ReplayFast.packedGroup 6 0x4dc2e045c78a52013c28745c191761c1c23380cd0b8231345e790272dc2311c70e8aa71e5a3a745db936f17ca559c1a88b308b831c1c233870d0e1612fcb08850fa8ca552214fcb5321fa2d3a09bc5cf1ac2098c04840c7868e567a055c13701561bdc35986850a8e22ec0468d1d1916192c14f816f26fa031c0ba860f2a8a22fc25288711fca240c402827308d63c74287956718ae231a14fc8bf026e02ac37b8d1d011a1acc64593d1053e22ec32585c1094a171c79192df011e47dc0e281cd058a541439f8c571d8a146c3068d7f2a9258bc12b957e8b8f28dc00b8045097233122e0c13701561bdc68e808d0d66322c9e8829f1176192c30791890b823c8c0e781cd2a0a349462b811709fa14a40278145074a334c2e345c1a2ca5b4400b952726290a7e04a8871053e17027f2cfe52c525bda842c04f271941063da8bb49e3b343457b92070f293b1662888170a1d331662b95be96231c34385801710e22c42287cc51179e2fe4623962127cd1016386870b10d258e42028b290a1e3762632c8170e823c72378cec51b01181604b854d2169171e8208c508b830254146817a8a2b559c8c6429f80e601c4592882f0a9e58c20f9c46b29c5066630281410196406c8c782670de10506b1c8b290a2a376209bc08d117602ac35986f70c9634743428829026e1294260958b1ce604e404b80990b82167439f852b032e07cc03b88bf009e0d3c2b58141210a05ea0a0cc572a724d2414f8c652d6504de05586f70d661a1445d808d1ff63474325860f117e03340cc9189026e0a0c2aa809503de0c5c0e7873f1206171cb56801f09ca33146a98141179e5b84ab38b30998b59dc1d28785028a14a20a0cc59118e1e5c3c88529009e09a209bc08d01561acc37b864b0d0a183c68e88bf231214bc45d8ffb02ee05047a88c57026e334c6268c51188e5b844198cc4826f429c09b4cd398b2231a0a0c6f71a3a05dc046864b0d66183c45f91890d0a29bc2b68cd30aa61704274873f02821492669c6f714de14fc2e38cd31ab544362ce84a10a2d3fd6b698f0700ee5d440b580189e0f01cc2a1808f02f53b9678393048247023431c86530036048a662c7e9198a564a669ca6f19a6005c76c85249c4b1d0c71285ca9d6f128480a45638ac6157439046f18a2a1e322e7c4e5094514660288526846f039c329860e811b02344848ff4811b22ec37882371d6e3fd442c8ee517f2023408b8519012e3fdc45f86910d76516435c8bcf2bca3f2c2e78aa7116227141a48a4b961a2eda28cc8bb0de208dc75b8ff510b23b9404681170a321aeca2c86b91f96226c52596d08a3322ec37882371d6e3fd442c8ee517f2023408b8c8b0d125b440a988bf0a32240c5e78805088256e27faceb7015608dc77286b31916451c45d86f1011a3fd46148c0b188e31445fc910d102e20c4ac38a712b75451e05582371d6e3b94ba486b3191622ec3788d1d02a64f445fc96d110e2550c5f29455100a53aa886c8bb0de208dc05586b319163adcaa18be51a3a054c6288ee517f2205ca7550cf902e56e2772c6f1046e22ec1468ee5219b3c8cb684ff7a7a21a14344854702d63f2c7fb50cb90b20b0cb9f4ff5a7a21a2427b81cd1a093ade45d82370e161bdc7fa8859011a1bc47aa812d0e0e1b3445f80b9188e2fe475b8bcea1270c743fe4eb786a6302c61484d516fa2d0c57f87410f3a380c28c88051d6e561c6588e269d6f20147e5958702fe32c43b282291d6d39363ff82f11161146628c87fd22da0c744584d979b8a459254ad1e126720b722e8c3db074908de2e8808d046e1acc3428a0d2af6174411b86b30d0a14bc04688bb0de2302c6268c47185258b43a4883310122a5472645e99d12232218bd53523d104de9a484650b42562c86583a32c220eac1f881370c9e183a11bc23711761bc461f85d1011a0c5c8b48bf9122e106c2ff88bb011a45a431e8b9d0d0a1a2450681530c6a073406494a31f06110445f8425979e56cc8c38ff0862f08dc30888bb0de202346238c4d181617442f5866901560c5c3489459206e409c3ce88bf17ca311c3a48b4315fe2f3cb708deb154e559c79689c506a22a041b993eb1dc602dc2f44317811a1a143448cb32c9a28340bb863d0c6a3814a519348846f22fc11b42c197ca03a47118317176d08de45d86f1046e2fe40468c29189a311c3a48c3f18162df45a18aff179e0d4c16086912bca49a45538aab0bc2178c7968e7f14b64f8c3ce93c12b760884424884718ed0b0645d86f1046e2fe40468c29189a311c3a48c3f1816174434481531b2e1aa43558bcf188e31345be8b4315fe409c3ce95b9084a111449f915b0581365e5fc8bcf06a6106c61f8b7d16862bfcaf2926915422aac2f085e313b6296c16895b327c60ad415b891d22b631d42d68720846f1bc445d808d046e30a46238c0b0ba2365c3489459206e2f9445f8c4d0e922df457f8bcf2dc237ac1a88a81154e26ec05b89d11cfe178499084d50f3a56ec6c0884718f1365e1f986f11176023411b8c29189a311c3a48c0b16fa2d0c2e886850d1232cc2978177117e409c5e78b630f3a320cb688425154e2aa42bf88652a52274473f8a79269207ec6cb87ef17ca212415c9321219940de2329036a1030d2411982aaa0e731845ef42fb82f2251cbbc868f0b2a22c417882fb2785)) (q (ReplayFast.packedGroup 6 0x47609080ab0872032402188bb011a0b5c3428689023a4624307863914fa048c09c886518ce05d40e783ab074a226444f83f104ae0a246488ff48273048c0218689011a02ac45d82d702421a1408e91890c1e18e453e81530192240c220846d04e6516c9c381392a8a170c29f859d00ee149c0288349116220146f789eb2aaa38b40cccc3f2dc210945ce413980e601c493885530b8616744588527053a0d2c14883a6824702340218689015622ec16b81210d0a04740a983f4823b194c307811d01da0a0c2aa81cf0c5e240c44e885f0fe9048606480431176023405582d70272066435d9459206e0af409182f710ca04841a242f79176023405582d700860664a2c9037024604e415e80c907da0bda091c0ab011a048c28142f7a8b21aec34882d7068a170c1a183491162590417b840b0a3f110428f82728687014429384e922722d245e790272dc22f946238343176d0666064804311761a143448cb302ee4e1c0cc96ad0b4201d46668017068a0b4c9234199811a02ac45d82d7008603240cc863902724d244818521888209ccab39139187e30a45ce8be503d20d4471e451fa27230a45ce95f517c904e602188bb011a02ac16b86530a0604e40bb83ed0d1e443444e85228a07251c0bc811d0d1d04e602180ab011a22ec16b80c90ca60664a2c90370d761a4409c43ed88d2240a09cc65303ea0d142e1852d009e04e4a7283ed019a04940a54139897e04e21a2c019206106663428689196605dc9c3811d002e154c0228ed90b92398208ec5c31511032645d80ab0086023404c809510ce032435d81992bfe047400e8f0d0a2e054c141826307e90af604686392d2d098e0fa865304c5047645d808d01560b5c43380c9012a010c0cc90b50d7605ec886878b2bfe1a440328297023a34142e342978ca6489a0ccc0ab00862d8a09ccbcf204e2f94ab38d448193010c0558867012a026445d808d05ae1a143448903064211ac233945b0506183c32983ef00ca140c725817b0a4200747b488b080cb143c8138198808722fc02186070271010e055870b0e1a010c00a808d027254340b780650192054c86282971176219c93b8603057a08e41fa42d78f8602e215ec4c100ee0d146bf814b2b8a147c288851b075a0fb48c788b1100a0664130d465118d06665e78bf9188e3a945db4139917e02ac385870d0086005409c9459068a0074455867f0d2222ec43387070d9a02342ff860b0196066480d846b046e02e480a85290a4601442d5825b0b820eb44648c3f179e46e45fc423784ce35820ccc043027219fc30580cb01ee17fc385870d002a007445580ab0d2222ec43387070d9a0234085819901724054294804f217a143c4e78bf901d22eda0ccd01f1c5e132c85e8a3b0c46460c61441398e16010c386801500ca023411b80ab10ce007400d8707117604e4235823914fa0314346860f0aa6066403a85c90172405416b8527018e014211cc46b047104e638580430e1a0054032808d046e1c1c45d8d53027206a661f8bcf17f230a45f28b9d2ace38aa09cc043011a08dc89c4065803a05e49d68467081a33342a94043917e1c3438580ab1176010c7aa88c50f2e1e6c0d48df28087023402184bd117602ac38388670122019434886bb28b219fc3048345057a03c413092770272171e85e89cf22722fe461485c717c9098623396c681e311ac130833080cb010ca868153011a12f404888bb0e0e03c47a78065032e0fd689c8bf9204e5b9a0cbc46b2c8d019645d87070156219c386870b0d9a119c1fa82c9082a4f4c11f826104aa2d2489c8c4d18522f945ce80651c3903c6021950d011a12f404880ab10ce129445d870d0e0e03c4ad5907b201637640cb8139122a143c5db96e1188e1e7cb6541398ca6361409bc14b1afe013c1f640f1811a194c05588670e1a1c2c38388bb08ce0fd40b882c92c8210fc93b93d302720d14130825511620fb428d939680871c3438580ab011a22ec0218f551eca005c76c804522ca426c52287d10a52194c6b88a488087023405580430cfa04dc7a888bb01721c1c35d86910e1a1b342f580f10b9e2bfc5a18c4d187e2f3c5fc8c29204e311c79a835324d217842f18ea5154e2edc4e88ae117ca24547f58b9c95c30d4c7118ae08b9f04dc28785cf122a3d3c0f945cf8b9e44e248ac3df009e1eaa2e7c65324ee36143058263ab8a0fb40a540f19156010e05588bb011a050405c870701e2010c1318bcf17f230a48138be52ace2d3404480cd154e183c4e886530b8f388c5ce4043815610e4383808d117611ac0218f4f047307cca0040438ca6183c14b80ed2cee3adc130804304b6148c11c8543114a245403b4263815622ec05c8707011a098c89c45c185462a641984503868e01c493888b10a42140c12a82a884c7194c30782971d6e171a0a0cd610f86098c63d40f1860e22ec055870d0e161c1c366808d01e2183c3298f4f0282170457f8b7d189a2f3c61490272dc2311c5ce8e1d154e3cb44e289d11b423a74a268bb703e62f945bd9321205e088476f45c1811a03c430787070ca63d3c23385c108260c941d591388b831c1c04680f10c1e194c7a784670e1a1c2c45d85c12c2250022e0c08d01e2183c32991388283219c0a0901f094204da078c5c1231203c42e945c188ce03b42e0925d0ba51706055808d0d06) (ReplayFast.packedGroup 6 0x103418e84370b9222c49bc856f275906660a0804303320bec15e8c0b176e1edc17b42fb983638a45d442f7987e302c81384b51cbe3132160c8c918350af680388c484c7010c46041998f8a417a0a0c7070086245c019802f04c60b040a088bd18961d0c5fb9551179a0d4c17d8bb5161a2714553900282831c1c48b80430066098c01788bd057a066417f87970d9a050443a82f685ff05043d88ba48333305c0cc8bea858305046e64263922e010c01780330e0e098c60c955118962fdc3a182c1117a312c3a18bcd06a60bec5da8227161a271c6588ffb0ec90bee61388750d9a04b42658e02858330240a084b5176a0b0411c8be306b25a2cbb942c1aaea39f45e642638086245c017803304c622f415ecbf510ea2f2c91081a91765098e48b804300661c1c0178263117a0af209bc9d11b4204dc1c942bd90ea1b3415e87c70582050417bd3fd1aa60bec22182f717862eac20b861285ef175c3a182f685f72eec7f68ba285ef110cb668e031172132c4eb8db50f1d0b065f88bbd0e86201c0a093810eca32c4554943e857b050415e8bbf17d22e9cb789266857b3fec15e8df91962561a15ecbf1174a16dc17f42638086245c0178033182e2fac45e819884730f74a494199978221d43a1880703322ff43e393fd1782105cb1e8f0b175206a612e80d2833337845d481418f92417a09dc8330bae1d2473c84d909b62df457f8a3b14da436c29e8c9c82731d0c2e54137847e175c6dc861a825b1f2c3c94123981242a407a41219bf63022078d6dd183102ae61c8c13180653bc610408dae2e304a021c0ab121222fc09694590156010c42c86bb1f964374b948691024203c445d808d024604e4047813b120611040e4846d24a604dc14b413b920607242369253227204de32980e7026d04e602188bb011a02ac16b8121025a2164a2c86bb1f9604e46cb96d08273170c2a68e4c825b22fc0218c8b024203c405588591fee459445d8dc52da1048e86580aa8243023405580432e7a048435d8140824322fc09080f10d12054c02193d101562164aff828d012a0264046973d11762f3c5fc8be5088656e44029454824302ac078804310b232da08ec09501322bdca8240f1917e010c055811d01e2516433e830c823b22ec386870b1b2e3d52078c0ab025a10e4046811d097a1c3438580432e7a2164306814101e207dc0cc81ab01221a0ca3c880281e302ac021808d2e7a050408e860d0c0604b421c84bd11761c34385870705ae21640788bcf17f20d4c090974d28aa02440d58d2b03b603dc08595671c1a2f92090c805114a4b0c55389c5161a2edc66c908481e302ac021808d2e7a050442c8123023a183447f80f102de032c08584be81e3023425e80ab0e1a1c2c42c8405012251e4a0c80f1024104b6046811d097a1c3438588bb01560b5c0218859025a0a3477f8a4f1e8a5174a438df2823b1c3438588bb011a02ac16b804310b2047409c86bb28b22c4433e8fcb061a1ffc7aa8a371db22c0417882a5027504e645d870d0e1623fc09c8f551eca459400a80172d6a232209cc0ab011a010cb9e813902833f2cb1a41398e1a010c09c81f70156023408e84390e0e22ec0cc811f028208e46a99371035106660b79170827302ac04686530c1e03b47e596292d39048e4539092823b1c3438588bb0156010c096828d019331847a24043917e010a032c2c117f1010e04680c9098212f402180ab1176048cad5819910be562c43388650d0a1a3c0aa8ca90d221aecaa28065023a573cbad82630272095c1d54263809e35fa0ccc123011a032426088bb0156010c16b81990d221aec13181392bfe240c22095cf05ed098e06481990bfa1aec09195ab011a130425e8043117602ac16b89032b9e07d4131846b2a9638fc288851b009e16a4032868128be3ec41d08d2a84c72cb47ed82628333032409180ab011a22ec02182d70d0a1a247398153057a587422081991b964dc215ec08d008603243428e730156170c04c80970b3a048c45d82d70ca614ac0278d6d00c9048e04680c9097a010c05588bb0246562c43388650d0a1a3c4a3945902ee40dc8184123811a032426088bb0156010c16b934902461a4435d94590c120fb417d8263057a147c48142fba69202ac046834308ce4e24a729517024a3d8417d4343a6925b8c7c181248247010c9a4808d019222ec05582d70d0a1a24739859d0ad605dc0b885c329ca545c09185212c39048e32982630a5603340278121179e409c5f283511ffd048662c8260823b0a4c71f40c982460474a2c82db0d721aec34881210192010c0558881011a22ec09c8343120620c442f88651c7e0d1431c90c2868b0194138937115fe2d0c6268c3f179e2fe461496e1173a5794b8983c503d22a844f58011015a38944d9434382420474348812302721ae435d80c9117602ac021808d05ae110423682f79c7e0a5c464917d05120a767168e88852f30fc5e78bf9173a579499c91988513097ca2f41399176010c15e85c682470234329811d0d721aec09080c9008622ec05582d70246429c09c8e3f08da240c42f889d210a019209cc5c30a5a148c02784e900c9048e0468653024222ec05582d70246217c032804f113a14b2091c08d0242032402188bb01560b5c09190f700ca0a5c09c81cf04e7443434741398086240a091c46f1205))) (q (q (ReplayFast.packedGroup 6 0x2e418186010a42217c481846f118a1e5c7e14303922e231409a885f0172240c234879728ba13bc6308dc50f6a2eec5d185cb01260c0c9ad45e98d4624f22e7cc5f0bd1136e26d85ce8c170cf4405888e8c1311b493e94e11c31181e6e28bcc8c07201c41c82b51cae264c66745d1821e17422ffc03d00724d7459545fd84be53722f1c9491232040455245cf8dae46b2007c00f1e89101600a84048b97096427c45c78b8e410462845c78f621eb45db45c18b8231443d98c088b831eb43d78c0a8b635a7c2ea457d896a302a2aacc7f182510164e184c70032005c7888a7b18e6008209dc8d10c5d04d60218135006602e4017813a847353ac5f1413f8aaa2fc209dc09510ea44dc23588cf222504d605c840508d608e40218c1b187e1a9405c813b080a119c5fc89a1155a24cc55089db154e274420d8917185211045be8b4315fe02545f2835907fa4ea40a98b9d0d1204d4480857d1baa045c62380e9176e26446058647009e16c429688a52e9904d6347846717f20cac19780950132145c88681351a0a18b408b80e9027a04fc7258bb6880b10144814301803a0c0229ecd3b13ba14f22bec11d114255da11cc0b9122e219caff823904c514f620d94a4847302e409d853d122e219c11c8f828aab2f7461d880d29d514f648b88672bfe0d0a294cbeb17e239745f4452198c22f8a28fcc61282d146e5f8844317b9109674c8df71811101643389168603138ca1b413b860e02e402186690c220c042128c470b760a3423384050275140e62687490bae1a945be8b4315fe409ca1f93ed154e0d741ad8da125360fd44a68edf18d904ee6268c1b187e2df45a1861118a204ec9dd93b110121b5c36d8aa9125229e45108d132019109618080b9084a219caff8262884b0c04a16440590ce240a1fac6db25ad0c060218611012a02e489b891714de21d4235830107ea30fc60d8bf9189a2f9481385d70e861a949fa4301a26e0cac04c811d1ac20c021fac8c50f2e444a1f6c3a32ada0eaa1eec3ab07460f6c786811e86ff4cdca7d431d9c5a305217fcf9f176d08e604c80951d922bda09ac01d026a1e5211bcc611d322f8a09ac4a1216902e602186cd0e0e1c2c38680b913863d94a538a37002a131c00b803f0bae011409a80331a9a12e40108a7b151e3b6c5ac8f3b15563c442528a5b0f8e08da09ac70d0e1602e42638707294e010c4e186cd1eaa04d46f98c611e8a4ffc3a08dc522f108de84f85268283459468c9736826b15f405cc141017204d4021803310e2099c83241358472050405c804300660664482828d060e1c3438587070d9a04d411b915d17b2309c5d5841b160908de02186cd0e0e1c2c386830702820a3405c8033120a08e409a80430066066443882372d162f8c5da963f13420d641db8137154d08de20d80430066066443882370d4a26845538aab155a3d046d08a5b12664db47438721094a3fcc2d591af28710b5e01c8f4c846f2f745d7835908860b5c4d1413597e22c7c5ad8bf717da59a409a84cb235a28ec6d08d0b1a76295c9f98236826b2fdc2ba93a70f2e1f1c5f484b5026908e60a080b9008600cc0cc8905051a2fac60c8ba905fe08e49108bc085ff010c05c80330282241460c819917520a345f5841b10e22f5cb1e8359253a0b5e10289ea83331f2466c40b980861c1c0cc8141051a16ec131846b0172308c6e288c517861ea4a4e8baa8173010c38381990d9a050414685bb122e02e416b826308d638b4733968d154e35ac6e28f411b422e5c5e48e4521b6232418e83db293a033407b865e85af010c3838141051a16ec131846b182a23143d387a917fa2ea448a949d245d098e7169072846f35445f88bf72cd248d49b693e30e42158c8da82ff23bd06660218707028221c4146870b0d9a245c1318c3f1852306c5fc85d70d4a26845508199046e099c180878c84c705047178871118a23243cb83bb0f1a099c62d4255a5862faa0ccca39191e30a45f2861b0886132c25c961f047e420c5db413b989a306c6148c3f18a24ec469d87990275062e25787b1158e4f020a0c141120a05043838043033202e40c582550b76098c6b58b91119231841e88bd9122a2eaa131c1990e0e010c12a85bb0316050405c86cd04c60d9416b88c9118a0c743d48741119235ac1dd837f22f22e945c5891517a50dfe5d78b95122a2f7218ecd6b07760f445cb8bdf122a2ec217fc6a5246a4f8c9c842d7919231841e883d317ae2ea448a8b8e84ab062c27f8707033205040218881060e1b3412a8b4316fa313461f8c29188e306c35285d7287e2a9c5558f411b42296c82c91ad0e424f8c26d8f8684ab0504233818b0e0e066405c88670e1a0b5c17f88c9118a0eb4a328347063a44e4092804f0f724204155832504aa473c205807306fe49e216bd17d11920eb47b38c588317066438383070d9a0b5c1ee8aff168630fc6148c4718161a94a778a3b1b4234ec52b88e527c610b40c543dd833207021a2c79b0f66301216bc04303320b5a18ec25b28dd0b5e60d8c151ede2ff2160c73717d50666021870702821b34131819905ae376c63d82ff05820d9418e8c4d187e30a45fc874322f10c76433831d1cd2524a18ec31d0996407a18ec31d068731845ec431da35a28ec186cd3b20050b0660d82c1075a0eeca498bd685ff219c23381791b26) (ReplayFast.packedGroup 6 0x319214bc20702f630fc0218c1b0d4a08145fc800f026a02e4334950510d213cc27584411ab612ac48b81ad03a62f944d0841b1fee18bc1ac8aa715423e443338f4113a2276cb4e812707fa0fec0bf82ad0ffa22842be878d0bf608fc05992a102ca25d406f420782f630fc0218c1b0d4a08145fc800f026a02e410394271f06110417b8d05284a152417d81170e0e268420d94cd02260e7c1d08aad151a2e7414b893303d245ac24383cf06662edc11782a285f7081c007820505ee509429f80970cc90bde007820702f6313461f804318361a9427384f31816512c623420782f63134007813501725b4425f8f831062081c623887b1102010c0bd8c3f18361a941028bf913422aac52d8aa914f2106c0d68b7d1686003c05c944b28da332460582b50a5e188c342868f173a3e440b581e900ee1ca42ab85811f0d0a664ee9562840b02e414c93490e3e02e409a829905f6081214cc17b001e04d40218299219a21bc2a68d4726ae0dc4668817102f210243868a8c853305ec61f804318361a9400781350172409c102809705320bdc6238f2918160c04a1b801b0e150bde05c8135001e05ec0218c1b122e081414c8097265615b4385801b286e36fc3cb82f685330a642738c4718161e7417b429989e613c4b6881770a2d05ee18180b9001e16eca138f830e6e245c2f78793022e010c04b813526561ea46829425299a044c1cf853f0b2a1a8c293805102f61a247c894430d9620b40d3829882f701441418ced02f649c414cc8b105320e0c9b847a9a84e3e0c48b85ef0f26025c02184e70b3a1a8c85a86850d1e055400d8f9128860a0c0b788c103ea2d541ed8383028e0a2c9a34793812e13cc332853f28491cde05c800f0b761c1c181c5bb01720c0c9a4871f90ca245a181c5bb001e010c181886f0a9a351c9ab837119a205c40bc840901261c367e58c9886070c0c131470b826a02e4021809319663e44169935b1fde4f0a383d427165a3e0a341d71517ad16ee007813501720ac42dd86830db711b409c46a38086199c8b446838d0616ec05c8135001e0ac479181391202074c68284f70c4644e2341c5bb017204d400782b10086541443481d30392073c48b91191a0a18bc34786890cce151c36581a72866534432f80551cd2051a32fc2592131188e08892c88a5314a45fb45bb801e02e409a82b10b76046c25f85e39cd20e922ddc20704c515ce1c29076840f003c05c8135056212fc10345059d262f5225fc1d3039e09cc68243f9a99e52cc682847325a2534217fcbf117ea2fdc6398be8856300541fc4205801e04d405c89470ae60fe2007c043001e0ac425f85bb10d208142f18916840b003c15880b9008612fc2dd9505120211044348bf91852306c61f81352da212ac0e981c917ca0d6448b82050d4a14144e789a10f1a1e2c7118aa7047e13d45ce8f411eb239141d683b7019a0bfa25fc2b1001e02e425f89170bdf153443786050d1e05bc81145e38a9a332c9a68fa11c261e32290d1e12e0e4dea25fc0b9026a003c25f84ab027211b42f744bf84c60ac40078135017254144348d5b1202494c0e489170a0a43043c684f5097e232489c83ad208e0964b288f9e8a0b21a43e187c5114213d43fe84b90a07085413444db98262f048cc8b8e89575414434846d1ab50ac600781350172010c15884ab21990ac6007813501720bec15844ab90de1534644868f1f2205c43fc807685f70e1423293570a0a3d12158c00f0562226c48b42b1856211a409a8c6126610ac605c800f02734cbc4814137928224f449085e3020248ca007c0b90086003c09b85bb05622f949a4891710ca04e2158c043026e003c60d8c3f18520bec51d8c4709b619a462687490bae1a945a18aff0a0650fc4248aa715523d0494d8a791ca6286c6898cc8827304d405c871f2da104de05c8043001e30fc61482fb139e313460d86a5040e110409b836502722fe420d89a1154e2a847a089db1c8a394c158891708da516c2be42b198522d0c57f8be51c460d641fe83fb21c6060c05982b71a6504e605c82070882010c0078c29187e306c352813505f629549f18a3b13d631342eb8669122e11942348be52da215fc09c943f0e860ee41db8aa7154226c45ce8bb71e820e243e28e530c4212942be84cb0b862d4209ccc4d0bae1a945be8b4315fe409ca1f8743154e2aa494d8f4114f2286c4a68e53259a4164689894105621fba09bc043001e30a461f8c1b0d4a31342eb8bcf1bd62a8409b813917f1081e8758902826f010c0078c1b187e1a945e78deb154e3d048938c290bae58ac4e296e101720bec52a93e313d6273c5be8b4315fe245c42f934912062f94ab3844106a24a8409b8e15040e4c5c36b84aa85f731340218c1b1a7650fa007c6232066003c31182fb0a4204d43418e2d0afe23142eb838500862bcc59b8c392d1a399c5f9865f1ad62a9c5508a3b14aa3d049f18e531ea226c43d984af06c20d7c00689231416258c26f81050c411a0e9b88e2d0cff37cc6b5846d0ba22e5a33ece2d1871197e021830c8c471484764891710be02e4481846d118a35f4a2d90068c27240c23690d119110bee2908043063a010c48b885f05f623241e88d7d17510bee3e282fa801f14841c2813501724d24232891710ca003a290c52104c515ce2b98177003e145a290ca31026a)) (q (ReplayFast.packedGroup 6 0x486279923b08ca068a064c0c902410c0e00c8015002e29ea090c00f12123a6462540c98192003c484804301723a645fb8c19083623241e383bb07a22f345f18bb5285a52bc12f86091ff6564ca6e8743154e3cb409042ff903a4b72064c00f121250b4064800f0dee21cc9a4809712120bfc39c873311920eb4a3f93970776411c5f1804f0a090bfe00786f7019221cc9a488c918b2411c10bc0b9012e56f4a948873001e1bdc48185cb04b208bc3cb87cb042e0c8c204868a819302e443e80c885ef4d242d085a52db659ea102c1791a4504d6404800f0dee34ec53a8edb279e403205cc095001e1bdc48480b9040a3134628880905b2054c09a8bf9258653ac5548be514f211acaff9137065a311c968900d0a5e42d209ac0b9001e08144848c51189a202437b846714de04d47c18c47155220c43a48a790fd214bcb3d86912db6132c17b42d9801e1bdc34482730aed081600789090dee08142359137285908e67348b5e840b02e40078909040a08e404a8099001e1bdc2e28fdb1ac6190c89c4205801e242437b8a6f040a312cb078c691885081600789090dee29bc1028be318ae3c02102c00f0dee025405c84672dc6068c26582d90f423aa41028a6c85b3003c37b8a6f20e5068e00786f71a0a548431640b98086003c48480b903460b6417f8303037e2f3a181c5cf0c0d0bfe00786f72bfe0cb4235809501320f7216cc00f0dee068caff832d065220c423580b912120254b718b5f08260fb41d6936f119231346238c51179e2edc404871c834702e4021800f1212068c60d8c4d18522f946238c510bae1d2440482d917f20d6494192c285b302e40d18c47189a003c4848c51106620243a48be50086306c37b813528122a9c55490d714f20d443f48bcf0a5e5ce421b42c1954e585211cd07318c2502a102cd3b0269068e00780b91212147a09ac00f0dee3b6c7d78691082a3b9205cc043001e242437b8a6f10ea57fc7fd8237183631346148be517f2175c1ac92c30e864a0a007c00f0172010c01981a310d25414482802f026a08e493d9253040a1a2431782c111b61e32102c043001e00bc09a80b90066068ca828869120a08e493d82050f8e1e3434482c19f2241ac70987fc847312ac2a68fdf21b232f2102c043001e02e401981a310d200bca828901040a13d4a1542078836268c99c88e6840b010c01786010065068e021800f006602e410281a3097e081c1fc8043001e00cc05c82050346081c42f8831234e00bc2028043001e00cc05c82050346081c42f8ffb234e20c4259802f06060bfc11c844306b2054c139868f1a0a18b429780f711b63d7c3c889cf047e0e6a0d1c37111fa068c0078905040a010c017803301724cac9af838105b21a443448153039a071409f82c10cba22f446984399f46052a160c6a505810e0604b83811fb6413428b43818f8e139464a943885b3003c48280b900864d7c995837103463fec1028097005e00cc21c8fdb0a2e054c0e288bd11a623446a98fa3029604fc16082d91b8253ac7a084cd070110e63e384e511a2148a16ccbed20d24fb214bc74327d5068e1b888fd001e24141028097008600bc019813501724cac14b81a30d221a248c882d90537128427a41a3808602e49958831001e081404b802f006604d429f82d90a2e1a3c344852f0a863d7c36589670346076407b810f053622f4954429b9ff610e43c888bd04be0a6a21ccffb0f92252a16cc829039a05d40b58d4b08e610e404784a31e0e01dc16c85498f92325229fc00f040a20c4021802f1ff600cc05c878904e648dc0e683a907c60f8414d95a6852f0dc4418800f120a010c01780b9052e101634896690d12054c11c42978086003c4828ffb06e220c425988fd040a025c01780330172101418182970472054c139868f0d1214bc7af89cf0a2e150c1ac84430d961e440d1823f03b203dc1cd44b38baa2f8a11ccffb04723feca7585b086073064078830317f91016467800e86e3003c10280b9040f240c2368097008600cc7538fc2840b010c007802f006604d410288fd040e1e4c6ad4207840a003c0218033026a23f410382fb8f8e35b2103c043001e00bc09a820508de23f4482803301724cac2b682070d221a141b88c5d24f9081e00789051ff6010c01782fb183203c45fe820706071ebc79942fb8086003c019813501724cac2b6890526be3fec017820508de23f422082fb1c860dc418185a9012614fc34086cb034e22f406583a102161e3caa987c923ca175c5354303802a145c18190b486e320a4021802f0d121a1418180930a7e05bc03b8371117a10e416c4371808600bc01987c90c250b661a782d886070054783855285f7010c007802f120a0a5c05c8ffb040a11041398153001e56e40374297aa8e2fdc79e8be8840f3fec5718b61164e304c6078c1718322ff4b3e8743106e1ebc5548aab1a764ef47758a5b1d9e12cc0f3915e840b003c0218033026a02e44818905106221cc20280150032005c0bdc7c7156104e64df8620801f003c05c8207026a05ec10282fb2da20a5c68281d302710bee021886f0a9a351c645860502de1b2c86c87fa852f081c0bd813501725b4436d813502f65b4414b8207187e010c60d86a5040a2fe400780b917ca245c42c8ff70272396c4d084f7155a188c49993a917390bde6288c4718ae) (ReplayFast.packedGroup 6 0x11caa1813502ea077441896d1035a30a4623841b18a22df457f8c570e82205cabc958711c632c45388aa71ab21de486b82012e75011e064823717f202e45f2844306b2011cb68810900ca04841b880f70222273c71080c387722e72032c00f1212032411b81090dee011cb688bf917ca0d642218043183630a40df8bcf0186240c1b8927b24a607244e78e2300ca2e743448c290d221ccc4d0814b154e03347a08e44818706b420d8c511062315c77b8c4718a22df45a18aff18ae205c0614109808e003c11b80b90dee541493d925302123e346b141098192003c11b8bf9121231445f280b906b2110c434837113d6268c5db89cf008e1bdca82927b12025b446148e23173a045c3c6823f04b24a845948109179d045e0648c290172003c37b9505121231440218c1b0f96302c5ac86912291011e064800f046e2fe45f283590886010c4848c5101721bdc04a887112060dc44e789eb141e268c5db811d022e011c09080f71c420eb41dc8e4b173a013c09e9168808f311c5f28bf9183630a40df8e23179e2e740328e4b008e013c62b857d19e6302a08ec0c9001e08dc5fc890918a202e40218359088621c41b889eb13462edc37b8903060e106c60d8b4315fe1f7408e95770f2e1f2c2be880529d6238c0a98aa715421a247968f4113b61a443b5876307f6080c4598745245217e44d780b3124908de06480b9051a4332064c0b90192003c37b81a390de1f5448492ae8193003c48480b90dee03240ba81a30c12081446483c707a62f342e88b9a840b0064bab41dd801e1bdc0ba81350242046c15841a38172032462f81a282834e2451b81408347003c37b8175026a232433f8e8882eb21c4aff4135aa0a11ac2554121801e1bdc6b18d050c7e1ccc9e884f68193003c4848236817305d40648c4d001e242462888090172048417b8bf90f264b0c623838115521ccc53c94d52cf5048605c82d901923134007890918a205d404b86f70e0e05e40d181210996139c6238c0b026a1e8c5368ea881730324626800f1212314440481dd188e20cc1828be501722edc3d2833f25a652b47bc8a8317f2105453a9247055a4e8a05cc0c9060a2f9457f8043183631340ba800f1212314461481dd188e081441988090afe2d0c33480b9154e2aa47968e7f14f240349d1820b069e2fe41b08322869f03240218c1b189a05d4007890918a230a40ee8c47040a2024419830517ca02e45548a792746082c553900d1e5a15fc33483f31dd61e649f3830b27c2344cb7582b8817303240078c4d121231444048175012e02e4b0a8edb25862f3c3488bf907b256f4af49528860b032457f8043183631340ba800f1212314461481dd188e08141ad835d106620242bf8b430cd20c145538aa91e5a39fc53c900d06471e649f3926d20aa344a182c0c915fe2df40218c1b189a003c4848c5118520774623820506b20d6c1ae8b431f5e0bfc735842d127a269c48c84d918ae20cc4048ea914da39fc53a8a8527463354b38420590661d242eb8809137629dc553832283bb0324626800f12123144404804302ea15fc60d8b7d16861bdc38c887312061104102846517f2106c9618aa715422ab479689db12660c145db833f0906121c1e7834f06c220249618aa91dd62a9c79687b11e42180c0ee434f87fa0fec15a8216860b17f41cf41dd9bf2062c40785b903ba323210bc1af0302261a102c00f0dee05d44398903019230a44848c51012e02e40218b2d17ca085c27782050b961e2c6b6878d0ad60d3c5db85971816084410a87bd07ba0d445e78829098a5c74a85843706090f76064800f17ca0f745db420582ea13bc00786f710e6240c59680c9040a2a3210bc0c917ca003c37b817510e6240c2208043183630a44848c51189a2df45a18797042e2edc1db833f07f20d741ad8405154e2ab47968933259e062e404880f03163ff2202c0c9001e24246288bb7067e05d40218c1b189a15fc5be8b4315fe1c647d782ff1cd610b44a089210f2e202425787db1ffa13fc53091f11506225a1fcc0c9001e2f945db879707bb1bdc0ba887312061104626890918a22024021857f18362df45a18aff0e860f721f6c5ab1e410f761db85d7137627e49f589ed150a273c35786ad06760e54963930c842f1e5c0648be5001e1bdc0ba887312062cb40218c1b1852175c626890918a220243e5857d18161d0c5ac92450d220d4410b8bce82eb02e406496d1189a003c37b890918a220241ee82d9097e054c18b81cd02ea05dc6828bf929a253ac2398be487bb0324626800f121231444048043183602e437b8c290bae0f745fc92c3154e0fb4623887b0e925bb21f6c0c9001e31344848c511012010c1ee8bf925862aa47758aa7138a106c60d80b92da21bdc1f6954310620fe47988bb687f311b412f94d9295e2e745e783531bd10fb6064800f189a2424628880900864b0c5538c1b1852175c5f2835924110f7606480b910fa5b421cfcdf918150dc600786f70a790c8e00786f725b5032606480b906460b6400789090dee0dc408b83170562509c3838f8326960e0431f873300a659ec2ce8d05073e0e84a50917b11890e0600786f7296245a21b8c2d9001e1bdc3c982b1097e07340ba8d631a0a190ca68847322710c8e064800f0dee02e416c8177056205e4090890928590bde00786f705ed)))) (q (q (q (ReplayFast.packedGroup 6 0x142c561947b0e4e1584176831b08523f8a1b8c019002a005c80e42318032005c00a823111360dc2118c8bb11324cc4a53801700320054022803f04623c4443d84c71526175c267865d14921204a5f800f16d61a4c13e44cf802e006400a8045007e08c478887cd24790dc61188f11002e006400a8045007e21ec9c48a3719ca191401983710c65120607f8481222908c645d823084fb1b3c7694231920a005c00c8015152608c43e0803316d637cc44c93310f9e5cdca5f85d9076e1d0425a8019002e005450e89e7006a1a740548de70be65e3c4278821145a28cc7a0835d1a0e337c658892f154e36a49e58e6b0dd2133c13e4231802e006400a8a93096a22649988045146e242c48284c7297e2a3c4538a2b006603cc3c788bd148208c478f48a78bb239ec6fe48999216241444c489b8c76407244cca2f098e52fc44c8a4903d24e2451b8ce722ca0f1400c8017002a237c80e94a7075611046bc9087299121ee32b887a91330f8c517487d889e0ebc1a8854290f71f349314371920a1c520a0c019002e00544648c6107a20f1c0a08a90821b191c02783e5022204341b8804490ef1a9460e484782220434109804090172efc2f58719171a202c0078c012de22116aa088299b0e37aa40cc62b03aa15d2120c3c3067e089c2278da906a23a1455a8d6904823cb44e289bb084e10a474d83770e8a326a405cc0d177e17ac38c8b8d230203cc60085d90d261b4c949480781b217d23fad36311e11f56a2090388f73440488c8111296d1ed629988470fd10dae5b4800f1701063e69d8d0b0bb2363c47085f305da063c2b2893d124e25743da80df06d64aac4fc47b5816a4ada004c00901665214590858b0a711ea636c86cf17ce003c5ed47a1a11a2ae23bbc33f0f4616dc02481e90e52295c52c899f14223bac731850b0eee4cb23c9c8e118e2431a3c8d24b253d1ce65ab8ad716362e245dd8bd7215a036c56c8209005e2f6a39bc90518811cce5508d0720011cc6132878c8e3f00bc61b471d96ce28ea38bd461271112ee0f484ba88f7239423d88f48e27308434b8c1e8e1b341c6fe451f984a203428f470b9842175c60947078db2369237bc6e323591b6e885800f07b919962eb89ac87bb19941ee8c0e8daf4424a8787308d87203461846a3968a307a345c4b5123519fe2278bda8ccb0f747bd461397223a3461046098836239a303c6ff0c8218ba302c10f03da03ac0a345ef86a217ba301c42b1661180692d9299081917f66d4844f0c4e2ad22f7c41721be382a2f4cbdd17762e248cd8bd28bab2f1c5ee844f1c1d173e07b814a8b971a5c6d38f9282a3054450045c5903224da0a8c4ff2eaa30747a081510b8a31042e78227044208a45dc87cf0b9630745c08b471606442c2ec90b7186e08dc3248b9f01b63c0c35385e88b9f3d0460e84ff2eaa171462085cf138a3cb466e87971ba22ee42e588b72216176461b802f046e2fec3248b9f084223e22e7c8b30b971a942f945c59216054627f9755183a3d047968b81168e2c0c629815103ca205c3b1876b11661d1c3a28229192e17da2ddc2270f62205c92545b1938a3d041e28127183a29746f480db17ce0d4c1bd8bfb01e630dcaa08c410b62089c5dc45b18cae03cc61b8c1d09f61a7468f942123b618ba2bbc8ff207915b685283a7074a1bfc37d8d0c8aa71d444fc4543885644ca29ec6930d9e31147378c090fa61974027853d17c639bc60487410bbe01bc1a892b12ee614fe26591588a7b1a4c36783eb117a14fc5e683a501ee14f229fc693117a2f341f186cf0e3215246228e6f0a7a302407b865d1f2a0724972453d8bbe1d0486d8a3b1a1634ec4fc820906d6239228fcbd929d62fb2286c483090a0cdcb7f45059c26211226bc1d5096513164948a0b0bae436c30d8f4d0012137a25fcc1b19420f742fa44bba29e3e4a1cfc4bb003213841cf44b38e26003c38b44ab8e1e18b2202cc51188e327462643f987ba4e742fa43dd8bb2175c60f4371803e08bc6e1801706e2139c91e439f8b7e149a1c0ca0518550dc60208125069f08bc12b82a686473dcc12f91d8860b29849e0822110ee34ec3a18f351c3a56941b4843313f22504857915685ef0d9403742d98bb230da012ca331a16284c52a850d004a1ca2158c10d29a21e52146c62f02220ac211bcc1d0cd200cc0798bfb00de32545f38421046e242c8848c53075e2a546428817169a2a9c5508aad29d6033406d80d501ba3cb44e289db12662e7c5bd81b51c16088487481db1bf23e6c606423783ba00cc03780f317f632545f38421183a31043528ed1154e271452e8b9f155a24cc1a98913075e2a047058e2f0d8603340ed8dbf02960444a5f41dd87c208dc079910907ce2f445f38c1d07d62e7c5fd8417195e0774615423787ce2f4460e83e117ce0fac5cf80db186e10ac34e8a8083bb2f445f38351173e30740798bfb082e37a44e08c8f27e203dc6b19176837f094c4ca8999123a021c2f086d709ae186a0d1d0011a9e5a1209ec42b067e4b9c24141358856113c6f582e7155a27144e8893306e64c9495d4121878a113c7a1811d93a20b9a08bc5df260104265fc8b4d179d032645d8032817308fc3c74065836606c41ca404786b63a42021c57d1835003e0078907001e1bdc05c81a30192003c11b8bf90086242460d80b90dee) (ReplayFast.packedGroup 6 0x55045e54c7b972e30bc61c94e9179131ce12c8cf498db2fbc5f58b8b2a822ef2634c53328e9319e193918f053621fa632c4d51ce237b262dcb85096a45ba62cc5eb096a13b46009541177d28ae5158c1097eb30bc2ec8c1496df2f642ef8bda938f2f6c6008bad178a2e4c4e38c108197032c0474b6b9aa643845e940b9899602e208acbfb06a62f42020c11500810b6616c8c1c96cf308c3718c2e96c719143e384eb234e169e2d38a349433162c15c89af1432021c37494ec881f34ec4fb88e50cea10540a9840e96a320345d94b4590ca4d22276c4ed171d1e863d09010967b2f0c82986d9001e2f42381c3030c590d2e1a588b08e031c043814b2d8b4e12ca381c70300292ca62d181d500292c4658283ad07c2232462a4139827226f2582c25f0f8a31f257ec3df29ad2bc600f907890bb3abc960485b90b6217400a488da422238241ec799107a5cd444640ef91e603bc559869d1a763df46194525812e1492570cbc517a22eec5e18bc10dc61a7404544ad923a12b449f4ad990d63fa22b7c7fd100615bc2a849c9939236a2561c46126512afe3498c369563197402787d32ab23e5400e92e5012e13f42b84285916617646168c33050a3002552cc090b66301254acf2d1e8226ec66e836d0bf12a466568c0893fb307c4fe8a9117fd2a4e208840b039e11da548cd73152127f66fe8c2a8b034f8c39081630b0227f2548ce87184d2a3e5e28c2d25262e4a546c46908ce0052544c7110029042e5e68b87178e3be45df407392162bf445d88bd006623d4478891f088220c41d292a70216043c00a808f0a962c940398ccd272929ee7d1860081e330746098c1101e22dba535d3d92771293e34b92111f251d2e3a590a2845b528404a8e58806b08b401a962e9493139425e8522948b5a1c62a4a4189e228de31686fb146b18c440c862c838f071c39f4a31973e20d45cc4575834a15d23f9c56f27561fca517c6d31f7528ae3698c12943b21ac43680148ccf18d431784eb0ccd024e0eb8f52812320d4628408f811e024c0488014941f23843718fba8fe71fcc3c54a05aeaa54fa500c857104a22c42b487fa93cf097c3e2912c938f036c11383b106a23a2c6848ee6938717ac62088772a7e3d045538ed09383306c34e8c3490c7218c4308014935b45fc31a499389d6587c67542779a8e15343828685033a21ac7ef8ac904ee5d824c8c4e9203d261e0078c1e92eb1f14134496b825e31524a7cc33184e2f345cd8c3d0d9e07a434b8eb292971c3c38884eb025a00524a3cbed06b22f6249dc3db212d24de42f9118803319640278018923717649f54901a68233dc97e410d89c60432144c46b08da0a2400a48f993e62a8246dc04f214a044c73b81cb25c922ae01c803b013a2c6a453c8f1063623d244dc7c10f922b3a44cc5b70d2e3cca409cbe30f322f7a3bbc88309151d4e23680148ac31d4c60c4525813211da276c4b51719133e6cc85f4898f177c33a43e78b6e423a1b8cc111c8a307a034c04f00d10c0e81d857085fb37e45f042ed902e3e4a118c6ad102623820a0c0fb073101ae11090af13f1013617e834c808b26cc01fc1e3015900d617882a480431a4c2ec8d10803317343e8852a802b00540a096d0802f09244798fe1156a22d40354015807e5cdc18194bf271200d48b297112662113c00b8015003208c401091f315e23f9a01fc03522ca0c0c1188019002e005401f83e72e1e1f2455f403585da529c18194bf008a131c00c8017002a287401f89e7006a4e241b8804d26620d4443e8121019a29241f5865b02990dc618194bf002e005400c823100424e2451b9737067e0f0c1b8844f264e2bc4479437195220eac578844111e6421c6d84303808a241c263429982be077c22386e501fa0a644a7417ba5fa1b8c84540458462005c00c8015008a00fc38c83031e2205ec6f987c706e215c2240cf331efe4ef20bdc17b001e2dac1818f110e32005c00a801904620084022803f167a0dc42b887970fa647ccb9b87411f264ef455484a51dd60fb4292437182f6003c00c8017002a1c6459e82ed294e2dac36785df06063c449c48a370cba19445248a932ad64a4c1b8417b802a005c00c83031e2205ec118893a86e32a44673916486070bb4a538017002a00641188021060637cc3d18371297e1b6441d91ee86e3005c00a8019046200841818df30b6e0bb438c94a7001e2dac367864d1b42295c59e87208607005c00a801909fe0bb418184ed14890c0e00b8019002a0dc45498303090252fa181c0170032005402288bf22ca08c40108a370972133c1818f451fda2902240c2ed294e1b6424044cf86a20bb4a538019002e00540228231004228dc00784b916d60c0c2ef91fa8903005c00c80150462008457888f1002e005400c823100421ebc75f4371802e005400c823100421ebc2db82ed294e423c515800f297e1b645788ebf11e10bb61b888db05da4cc41b88641098e192452486451e22005c00c801511362a4c1188021090237cc0198b6b0d26133cb9b83bd0eed133e00b8019002a133c118803f2e1d133e46f83708903005451a42ed802e006400a930b06e2192452480170032005444d8a93271228dc673916501b6190426382310042191478885b7143a279c1f0973703d20cfc02487bd1b9e25ac4b48eeb142627b452b8e312666)) (q (ReplayFast.packedGroup 6 0x1db40938b79167e2bec2f58205094a12d4604865d1226131461980f32cde0fac2a48069009e2f8c39e950310f9131621585d70dc64c8c6c7844f08a611445538aa11b42355c26242058942309c2eb85f30bee033434885eb06ca03d46298b79167e2bec34e89131866196c0798bf72cde226c1f5813f0a923364b2b8be3040a39440f785ce89eb1a94414936c87f3089c21c42e386a2089c88240f5801e30cc2508907187a1a5c17180f507c62d7c23284f50f0a097c1d2879712062ed445e84d7179a167c6f5923926b103d61f988bb01e9048e21583511d8503d65f184a1186630f434b8c270d9e177c0938b7915f630641fc8a3b14aa49bc07a83f5246a1c8c39080f70202132c0ed85ab0a3e394c25281231f2a50e228fca2d1e8227cc55386730cea363c2ac8163085a44c21fccc19186630f434b8b79167e2bec685818f07f113d65af846504ce0e9408794912712536c3c542e3801e30cc4838c3d0d2e2fdc0378deb154e27147a0835306ca128461385df161a2ed445d8c19195a394c171875724d1128645e8bcd061a12840078c33120e30f434b8deb154e3d0445d8a911831128645e83f717c62f341a88c530c922de459f8afb288e0ebc173842b1a4e271469d88bb11c6306495f8e3a88730b9c2158fd487ef0f8c32490a518d610e45a083f68873192463584f3214a075c35843f7a9a218ac239430d8f8e034a13bc033013604fc13b819900290b8e5bc8b3f15f609c41b2800f18661a5c7c98aa715522ab44e28a7912660b8c625830d075a0fac1f08b9b17c63d1c0f4842b27522dec06b80cf2992122c708844d08960d0463489b3134e4aac1108cd50fdd0c361718c4b001e30cc6048f93154e3d0418689c512d22de459f8afb04e222ec60c8743222217645cd837f23ea2f8a1bfc8bb18321c641bf42e3801e30cc6048f93154e3d0418689c512d21f4c5bc8b3f15f61c6413882e311763064888842b1736013c18f821916f62f8c1bfc54911b614f4613431f85560a9c54b831f069a013403a880127560dfa171c00f18663e4c5538aad1266271434b87d3167e2bec38c827106ca0eb41f583e117362f8c0f4842b129e0d44a64848b06e6540422582e3068231144db8741044242bc9f5430d8cba19445cd954118310a4e2329096850f27fc50189a7129224640318cd50daa179c8ca42838eda0322139d14d0ed508ee431878e82ab2f743d48bd8827f22ec090c033010a04fc090883103520552090c0330f92021409f80d3001e197411b8549117a03cc2a1890b024105563e480d3001e35b43c6878b04b2139404782930df23e0209fc0330f9208ec0d48d7d001e03cc01987c9010a09cc00a8155197a22f40078dbf1a46054c09f41558f920fac32d86f50ad6348c342815505065d8a139c08507d600cc3e4800f012e0a1c32d890b03de1be445e8a7304e6073421c4287801e00cc042809b04761f2407988bd194a0a1c36683f720010a1e04b800f194a1b5c3c6878b047e132c27a84a1027e054c3438691156e0a1c55a8ab313a234ec660870722b90a1e6528d530dae36448008743200649a455384cd0e1627449508b3c827f329436b813f061a2acc6bc851e84770214019800f01e620c411d890b117a218c143854301371924088809a8a8732946b783f7861a2aca143c3eb021e34d211dc0330a92021401987c9001e03cc65e865b046e04867fd806f2b1a35ba069cb631aed02166628033010a048406991a7292e1c2443140d3801e03cc01988bd0a921b5c662805304760ccc06983ad1216400c55689331bbd08ee0298121117a00cc0428549198a1f24154890b075a003c07986d71aa645cc8018b6b1a76237c6934121801e03cc01988bd0a921b5c6a981211989034e00780f3006622f42a486d71aa633143e480d3054e048611f890b22e6400c5538aad13a224cc2f4925918dd034e6628033050e227c0694085917a00cc3e4800f01e60fdc029808507c2097c9188ddd15e20be411d40859aa602145718b61164e30746078b8f02422f02042c08517a22ef45c39121178619945dd40858dae02145fd8b9f2eaa30ac67f8be6810b354c0428ae316c22c9c6078b8f024304845eb40859aa602142a180db0fbe40b43014543961e2d2c5658b99171a2e4417385430e86203425a85d71a411f7e21580db1bd24f7430189c5184a1f7c5f643f7917a3324662800f01e6242c8018aa71542341c6c88743101a0fdc6698fb917d5334e6698c21080e2f0a669cd071e82175c4dd81591df61b64a0943f7971e2e2c5ca8b8707ee2e42664c0330f92003c07982370cae45ca662c8bd0066003c07985491ff633246698d53198a036c1e28602999333245cd4cd3983a2fac1f4943c99932e7c518943d1715331688e8bd1287a2ef265ec00f12250a4e00e8097052532de278878a802f1db45d08bd1223e113c00b4cb3981a0544a3547938f7a12d43c9413586a20f0c09a4caf8786321421585bb154d1e4e40b879299534e749ed4ca7973e32869568d871bfd32761a88d10993711548b04c999bfe13b42f94c97979a443cb478ba09923291c5cf4967a2361a7c6538966991b322c7c28b8699170f141e78ba0991343e40428bba98fb3abc6c7487198fa30ea437c86f10e2005263fc6932a822a446fc8b8c98fb31f460b4abf957e307263ecb991862) (ReplayFast.packedGroup 6 0x330c1108f4113a23bac2948bed2a8e4db46908bf10eaa445c48392c7132a094c6694529875e0d441b2838500e61924186852917e2241c5fd86d71a4d123666280730f8202f445d8beb026e2d6c58f836508560d441d781231bd63cbc6c68ba5154e330c4858f4117e24db465280d317d904de64985eb2cce22f409b413181f203442fb896f026104de03981370f822fdc3e48ba5195e2ef209bcbbd17e201cc56d8b5b163e318c09b8bed0c82241c5208bfb0d3a2fbc3798d630d8a03dc2468bd30dae0ebc31382e6891b01cc08c811b04ca084c64a878d11ba20c4a5c890c826f318c2eb8611177a01cc56d8b5b163e1a7435786ad17de003c5fd8ce517a61b5c6a98cd3075e0b9c21c823f03fa27144e88da10f1a41e49908831091a04dc47990871c29318e6728c6299cf13acb0d4ce5870a02f2631c69d17de003c5fd8bbd00e62b6c5ad8b1f17a61b5c6a983af023a10e48d0823f04322e2c3c6883111e64c9c5d283eb18c52fa641d8be899a72fec5e98adb16b62c7c36b811c99931b3c763864c80e722ec0394cc5917a2ef2039c07317f62fcc0198beb17de17643a08adb16b62c7c03788f7017901ce45e8033177a24140394be987860d44227926480e72fbc5f98bf70f321d045ad8b1f274e5cc46428aa71e5a1d949f3890717e21a5c03988bb1e2a330c5f5452997d22ef46418aa71bee2fe4508842b0e321f246528bf70b6e1ebc7bb88310f16132c45d8528994b2fa45538df717f227446628ca517dd33163e48bbd001e04fc5fd89e7225a2f4c6a9823f075e4aea652caa71bee2fe47a08697195a324e45d8bea98df299c68b8e5298db164c18789488107176433a86730012058c04185389897114c7b540bd80e6241c0398bd3121601bc5fb9731195e2fcc2a48ba480e7312c5fc88bb00de59a49c58c4b17f222ecb34806f17e22f4c05e800f18da2fb45f88bef0d9e2fac2ec966915b62d6c58f8deb252a4af46548aa715422aac5c580d51e5a3d046d0923f13e6296c9b68cad235a19cc39084a5159a2fa42658e910b56356403987cd0cba148a636c00f00de22ec45e8c6f22ea1c3c6f58aa71e8244ac6364c6f917622f46ca800f17de044c6368f41120a2a9c1768bf6817b312c5fc88bb2cd22fac0378bf117a631bc5f680bd0e2b22ec1f183f70c92044c84b80330c6242942d181d70e2931be5fd88bb17d601bc56d8b5b163e175c36c8d79088231bc5c583e3074a03dc88a8a3b1b42342c69d871b224e4db474a8f17250931be45d8beb080e01ba625cbd3189631bc6498ca51ae22ef2652c25f07b252bc76491d899272e2c1ef88c51c5a1e5c1918bf298df38b45f94c4b9c522e920c7cd0b031e08225bbc3df16d7191c46d437786ae03541bb49999332094a256d1170eca1d8c11084ac8fdb1eb45f1474f8fda1fbc41c88370e9d2d8e37192ee82cf01040b380ca9683190c8524b398bb23cfa280c5010be520fe9ea883e8943009c250450d879e143208ec3af0239259e06c8966939b0d444e64af191da5bea55bcd51204120f63a0883c827b0f0c09e45ef875e17ba18bc1d1062d05660ac9722952f1e949a14a91878a4dfa3dac7490f6908de0078236950321a46b6481b8f32206a0bec00f28a105b643487fa811f05b4047416782ce023a0b9c173011d046608c808e81c7038c04740e781ce023a072c0e5011d05e60bc808e815f02bc047401d803a05f200dc01b02f9047e00d811e824b006c0924a7388da3432526d3d91b1d18ce27386470c6527fe1dc80db1a89253e34993de91bf026404a84b302e91ce639c8bd8913714f44a748778d2e09f62ef827c8fbf14f45cd4687971a2e5434390b28f5331ec60a478595f62cfc5bc8c530a7a2f345cd8be3288e5c9460c47579eea38c239ecded18011c1e37194728d631e947904687972a1b4c5c9465190ee3102301c6a51bfd17a666c856c8b9f2d041ea808e82df05bc047456d802a21ac6b642058c221c6436782052a61150e1a8978e8a7b03cc45d80331866306434e807315223d0455384c59bd601ba1bfc1130ad908160078c3281eb472459c90a10ff501ce32e80f3188a03d41f5820517c622ec0378c19006610ac3a08c3306fe17646c78c3d154e2a8448389bb1a0e314c1a9973100e61b3437190a5184d0816037820501e631143a084c5186603d41388b3f15f610ac1a883af1bd62a046c68aa7155a03341148221137624cc7cd90af03b6147e4db80ac898b03cc064420581e6131434e921c81eb147c0078c3301ea1a5c10240f5976a03d45f1806f02470edc091411d823a4a8228fc0f52d5e314c5da8be316f22cfc57d806f07f30edc1a883f881eb2ed40798c4516f22cfc57d879f117a2f3421583c3044e03d44838c532e8a22ec5bb8033186617646c7869d154e36344e2923f26c20d5c149d28706f503d645e8bcd07c603d45da80f3188a30f414984c5819230ca149c227078610ac3cf8b79167e2bec34b8deb1b1a2a9c55088b706aa0d5c79689c524aa4d844f98e4f06f6208425086d30d9e314c1498c26894319d433981830922324a07ac06f176a2fdc07a8c53001e30cc0798c451a9217646e34205920e30f207acbf7159e01ba079c2051e8222ec45e8c19154e03d46298bcd190610ac4028d8f186603cc5fb8a4d1ff50816037921d06ca03d462984a1184e))) (q (q (ReplayFast.packedGroup 6 0x77ca6447779106207440f8777249a077c11e4d1989963ed268bcc33106a30c22b0c5611829070e07e81c29a2332bc03747578eae3b6a684d589189134166028833180d03b6076860e99ff2a9c5558f4114b603c414285f4810b4e740368691010a33fa672c7c90332215c6df8ce51fee0052042c7c91c5e36fc0428ce5002a215c7fb4cff8d224e7401780730ca201b42a4960908aa5a9467f819919ca1a240378153219d33fe09f939c99e7215c3fe4cd38f963772662d1890c013296070800724e91b8637086e5129932863e58d7c837b0afc0de88b0993f1b3c8b1926e993705340cf9276802f2f245d088ed179a1e9400b4c9798661f7caa08bcc952f10ac64b8809152e3ebc5a78b1317522eb45538f2d1e821e646ac8ffd1986082264bccaf1765318e2d98caf17612e965d28c5297d71a749de4ba5995e2ee25bac351089e46f4641401797922eecb66801696771a844a04a9790122a5a584c4150842102c0394981865e57b2456d76b170e0ef45dd47bb9d2218921ffd66f00e623b440b822325861c64039966f159e2f0c5d087b116a62c5c5508aad1a0e276c49984572d06325c224833f189621042418487129231d464582171bc626044d483fd07fe07ac02e941e8f1f1f246be46c38d2e177c52787e527d5180e5d38895177d063e64d817ba04e22ec301900f02f6326c813880d16ea2cec7a88d9b17d600cc36185d90f1e23dc0c7478f97d6326c813817b00661b0c2ec869d0c06403c3c78b09174a20345ba8ffb1ea240b445e928f115a2a9c550890b1b4226ec6838c630e2a5dbc1ab90350f761b4c45382d69613326c8138cf31936409c0bd85eb00661b0c7fd890b1611180e7fd8603193738b43c74c81809e0d3c2e686591fba14b424e80e52e0a05325f6c6ff21850c663be83190ef12f4e2298c9e96a34ecc4724b09826e01ba544c0e70299232e3878a8890c31a847e0478f82f633fa0c7c8bd251d05ee0c790271176063c8138ffb1216318c0bd902d0f1e403c5f588bd19a65d74361870d8e1a2a823c7cffb031e180e4829026831f05ec630902c82f705ec3018b51177a063c43045178b461674342448d8d3a367a0c7cffb0f82063c3c58ffb117a4a3c301848d17da145c80784cb1216318c6408223126a01cc361861d917600ba301c18f1a11145e7fd860308da11ac00a8905204e145c46446039ff624140bd90271b8a4a3ca578602891b12343c7817b1ff6187487f83ab074632941d687c10f8a409c4658b508c3b123408d83a511a6123408d83ab04be2d441d283ad10c205ea246c61d0f1e13cc584801508da118c7fd8bd304be2ef464d8c63091a244264dc11b0c0e345a5e9c18f0f192c260c782670f1a18767fd87c50c3a1f04813448d917a123464d928e90f71bec37f801490c3232c813478f9ff6063c3c78b09204d1e3e7fd818f0c3a1f1412f878e8c3b180c0bd418f9ff6063c30e460396a22ef4465418f9ff6218c0c78bed02360fdc45e8ba5251e181c6318c9b00e6118c1d587890c62101c31d8bea831f21ec7fd8861117a4a3c42f900f1062318c6408e37156a2acc55c8f411b42296cb2188bb18c618445f58cd30bae1a943018d510bfe063c361487b9ff6242c430cffb0c3b218c68290268a2f3fec430802d177905ee7fd8bd302f6144e430899082f72f4c30e8ffb0a2e05ec2898bbd1ff61f0c6318d17117a0f8c94783a519362bdc23180728c3b2f4c2898bbd174a187468b8cc517da318c45e928f117621ea49ac5df0d2e24d430d487b97d6175c3528ca08c3b3fec28bc513177a242c68b417b998a144c5de8ffb0f8605ec26584e909ca21ec53e88c9204e22f4947890b01ee2fb463184d70a2e1b0c36785df0d2e24d430e487b821e084cb82417b998a144c5de8ffb0f86344408780510f1620c442f80f717da3fec0bd887b1a2f2324813417ba01e05ec46486c3204e22ec6694d119ff6218c80f4cc59ff61f0c2758e411a22046c6624d1189d6440c5d286310c8a35ac81345139ff6201428983e11cd2409a684c02d1ff5144e12f94610f863dcc69a81d3002a218c19087ab025a144c4584d0591922ef4682810f1aea0f1c9474d0587a62e92672c7090e0a005264dcce5193533fe4068c429937326c1b287190445326e672900f1a0a2fb464d813f0d85326e64d8cff078a2e92682c71919024bbc3528cf299ff326c5d28ed719e722ec5f54c9b9ff633cc81689051936403a67ace831b6533ce4858ced920a1c52675c69d031d33964828ffa99a7003c45e802f0242088c0394cc590c632dc08c4ca589e213cc08d82130231154e1ad855299270f7c6494c958c6218b40888574908f13c427988469927044c69a4c818db2318e4068c3a97df1bb476e4bed901a30925f5c80d182d2f4e4068c06977b2d441e883c300de409a5d2c80d17312e2e5c581cd00352e2eb3681cd00392d6e60b93b918612c7e31b84f30c592b6e49e85c504521daa4ffc0b722a125be698884f263524368ec83a291bb1ba478746278e82298469d89f91ab20da447145a78856363a294cd7709d6169c64040bd89961862039c073017904de06d8ca880e712340398b8b11762fac09b93a713fe3312039c06f06a20d941c2848d17ee22ec5f5813700e61db456d8b5b163e4e9cb4183af190a32bc78a8d8d154e2aa469d8ba501aa) (ReplayFast.packedGroup 6 0x21c64108a632e3121760f1842f16a120d62d98b66903319d440b88e11542341c5538f4111e223d44538841037231d44fd88190ab612bc29c48199d0217e405991169003353c9dc47e78d3a2d8a383c7070cfd1ef67e98c0e8e77394c2528721166a46b2240c8bb17721cec45e8bd109021ef23f2c7e505d91ef65a38b03170231243cf8c1d188200cc55f8293844e0f0c2158deb112a3634553882306ae0d544e2829326c112065dc88bd17a2089c3de84ff0e763104581876d078610ac45d8c1d0ca2048c6c68deb200a2f9c45b835706aa2a9c550802f194e36844f98c3707ee30ac82284808fcb3c2455341bd837a1ff23dec8bb0e760c0e32888bd17a210ac76a830317a11dce039875788424bd23a8c90b18a51d3e08886068e7701bc4858ba48b431ff440085a10aa11c7e34e86e3025d1c76205846308c20052304c44f1a365852240d1ad1d2219ca07ec8bd17a203f455388bb02a2303445e8bd1174a22ec07e8aa7117a2f4421585b1173e244c32b871d0db630746278c53101239fc04687d3046e013c61b869d0e8618242a48c490f323aa426584808e3b22ec4898c4f117a2f4407e8aa71e5a307438e8c3705b21a7438f8c0d0e76190462988090e86254c5dc81dd06fe29945f3473b97a22e7c21585b08e3f05445e8471d8c822f440198ce706051b0e38a8609a3ea2f9a07ec609238503e607e80f918ed18266278c53101217ac36188e0821722f45e8408d84ee0234483873b04ba313c41c8837021601bc4838c2b10122e045a3961508560d441d78aa7166227449908c7511762c0c5a386db183a32ac4dd410b811a09dc085860900dd1b0eb31869d0e3d18264838be70a922e92181c15118190236181825d04ee30ac046810b119e20c4361860917b11b0e45e825d06061b0c5d5873b195e2f0a361c25d0606308413b8c2b001e307c34b873b011a042c46788310d8619741f5804f035201bca50878b1ada3cbc12c84e5232641fa361cc2b172222f4610800f183e1a5c5e1883514610c0e48988cf02160234361871d04ba1cec13b806f001e22ec9ce86db05121db41b28a3108562a9c5558aad1e8227144e88a5b12661d3c1a883af264222ac67e93e9060654cc6188c1710aa16bc9fd430394622ab4499842b075e4fa455389d111560c0a3a7cbdb17ae571c72993fb0cba013c25285ab0a591c76361810b0e761c743b9428985124aca38ec00f185a177c61d806f0a9228c45ee874321751b0e046810b0e7609dc46788310e3a2ecc5dc8baf001e2eb4361860917451b0e3678809117a2e841a886c28e3b344439d4711813202542598a6e8c134ff46b688d308da350448142c1851252ba0c5c71d2359023612e810b0e7609dc4678913001e062c45d806f0db64e747fd836d0eda23845538aab1e5a296c046812b0c124b046038adf05822f52304caeb165e30c41818bda86db2ffc79e8c0e860720244188a3106a22a9c55489bb13a2368453c87510fca1f9c990878b0e9e132ca8e42c18d9e3e4c3618a4f154e0d741ad8da11d22186a0c5c10b04ba22ec2a482770db6244c007873b273a062c61d8c130aaa3cea0c5d39d03160b0479e8c1685834e741608ba917562eb442e93b085830cfc3de88090ead062e6038b2316ba2ff45ff8ba718021b3c9d88aa715422aac7968f4113e6296c722867527f648d405988850315097608588bb0e7609dc41891ab00de09746278c0d02a20b0212ec8d3119e2344085806f117a20c43c584f323561e3445d873b001e241c2b087111196206487f825d00aa0c0c64d814e86074e747fd83031e72271c046887118fe0db22b0c78b09e618bc48181d315ed0a161428c9886db2e3cb6e929086074e7453142079012081a085c10b117609dc39d8d09120e32fc0078a4d117a48946f58aa71e5a20cc4418b99085630c42b08a970bb20fac1818c070cba3fec7a889bb0f321d941a8836d17c238d446d8c24860709dc39d8b5b1a11042e39d82771a12241c65f800f149a310c617880906062e5c08581e918461b3c2ef827d0e462f7c52a8d3b13ee1824473867517e610540a98d7a86071cec621880904ee34244838cbf001e2934467883100de2d341f588bb0ac22fd45b98d050cba013c7a8940f27d62fcc1a88bdf08ca13ec9a483a516520c0a5b9c2770e76342445d8b5b8ac2003c4838cbf149a27825a6cbb1195e1cea085c73b10662e5c13b8d09001e30bc4838cbf117a042a526ccbf20261a5c4198c2e946337acb0a901282171a5c39d88cf1062049c4418a31244a3f444838d77021528c639d8697110620d476d4883979637ac41ac3c515562ab452d8933106210ac0f494c90916110444389030eef1b34392473b84ee1f7c629800f120e30cc61e8697117a2f346f58aa71e823bec90e43e9a33a34a213bc8bb07d209dc3ef88ed117a447406d8b7915f62cfc856842b17ee00bc5268d1684ef09dc45d83e884ef20d413b8d11176509de2f58777106a1cec4678831110632dc32491ab192a09dc0d48b7309e6345c3c680150d3a096467d89e10c0e30ea441c5eb106a1cec61285491ff604fc5ad8d1715421b8c814481f989633dc9d74777917a22ec1f4883511da28c44208843223a207c34e8c31005e01ccba9835301b60f146f48b4d1aca27ac3bb481f91da447445d83e911da3c94518481d88a6)) (q (ReplayFast.packedGroup 6 0x8f45b2409f846e0eec5ab815116da028405286d90e4e29643d6809e846f0eec5ab83c716a605445b680a3169e01f403d807900b6028402b80a500b20dac1218b650d9e1c9c52b8da124de03dc6ba823684870f1c5a983bb16ae0f4c5a580a3169e01f403d807900b6015c02c823d96aa097c11bcc5f1d79027e7758a13013e47e20c8c0a1014a1b4c34b91c711c905460a883bb16ad05460a883d3169505461d68151078e2d4a04fc83101462d3c04f80a510762dc412f87951afa132c3e5850b16b905460a888c501462d3c3cb8c810f5a2de20a8cdf716b9028e0c8806f00f201ec02c807d00ae016c0518ebd04e20d941e1842b27d227b44cf879f053d028e051815116a6016403e805b00f6015c03c823d101a08da095c6a523ae04aa11bc42b0786077699d93e882a338a445e8b7c8147064445e80a3014a05445bc88170f62225c5a9815116f21ec440b81dc82a32d4c0a8912d047e08dc215892f13de0f0c9f44237844e028c04f83c304f5077692a8a84832338a45be4187847e44b20a8c1511d922df20a8c7970146027c052806f0f821f1c45d822716f22d745b08817096a431c5338a6914c228544d28a830a0e09fc44884cb1b79042e5978fc5165503f68e582431b02164426e40c1a5021c8a044c151090222ec044806f0856195c0858c1d018230dc6c78aa70b622e7c0278aa91dd63cb462987d303ba205c07e8c490f324f9c6ac84a5043201a496282aa81fb02240a8865711761204037842b021630740608c371b1e2a9c2d88b9f0fa61a7407e81990a9215b45f381ef1e5e03347cd415181121d4445e8bd1117632ca085c90b0113022448940f3a08a1cea060c0330f9208da044c0c1188212043e788bb183a08dc32882d90112042c45d80c109021f3c11b82d90ca237ac55380f302a2303436180d30fc503ce5558a5b154e3d0406084810f9e22ec11b8c37183a3104615953f27f612942d580691409030645d8c41183a0c0c322865d0db61944044cca700dd020631f8ce680d701ac08a818718aa0d942f780812cb617b2040c5ef00d6061c0c8802901e6277469d842106a63104681808911ca0bac2b389270eb225dc4fc80c10102001c0ff84008e37129430745ef80d6061c08a8c551aca34ec210836511ca596c7db40c19a761084472819113ba06d4ab181ff0181061e69d8089084223940c889dd06a611240da956303fe061c3ac89f9018319b4040c1911a760224175842111ca159c0798029128a26bc493897713ba0d4c70e964f0182059404081b9162117b61a980f3032200a469d842111ca02242b3875913f20bac4a289af0e3227746b283750bda455c2f7866d0006254cb2745ef832234ec04482eb084223942b3802901e617bc59d43cd828e052c32c8054841b046406541919aca0d4c21083791a7623940c880271e9608342f680b7245634ec21088e50112159c079895d1d2a249a106cd6506a610841bc8d3b11ca06440448567004e3d2c08a80f313f208341e680cf16864aacba7420d86a634ec044818f0fba359421083791a76108447281910112159c01380f313ba0d4c74a871b124e25144bb895d135e3294b27869d1a762abc21088e5011227741a985ed01aa27e40b281b9036a558c59a820c8bdf34ec21088e5011227741a985ef13852c4691481b480d7371403549c38eb227e2035cd3b00d60454044881718a1254e69d80890fba063a456cb4315fe31da035c90900d517be33690af03fe0b42035c00f022a359469d806b0bde30d2035c00f022a03cc69d84210112239474a8d030ace40fc3508b3315de25046b2842106a60f1c70392bf00d504564a98907022a34ec0448905102e22b24a9c115076a34ec210808912a6205c3a84517822a0ed469d84210a2e30dc6c78c1c8a2f045469d8907138504561da8d651a761084007848101921f2445d8237183a2d340078481027e06643e481151622215c8608be70a2e2974a5f8b9f23223fdc32e854f29a52d3690c8c52915b30f48db8c3287670d944568ba307662e1259ac08102c92c66210835306ea33841b28b1921621d824e1d39d1da10ed64ee8d3b06a6320c2248deb100a06d4ab182ad1386063c59a8cf3117630540198741076a304259acd3b084217ac9838d8f166a33cc0194b35921630b24e1cd3b06a6359421088bb190a30646f487de81e703cc5b089c3160722ec5be49c39aca34ec2f7c089078e381c3af88cc876b19b44fc40f39a763b442f58d650d4a1a745b68b69076a2df401985ef01b62d2c69d890b248603ca2f7c5eb00660284210835306f2089c5a785490bde2d5a1dac69d16d21a945b68d6508420d4c6b88b4b1386175c2f68b6506ea4d2c1da8b56938734ec044835313f235943ac8e0690f319cc73691ac822b003c08a9257001e120401987c9046e307408a8c530d22244c32b86412ebd0456007887917ce120434887cf1176307445e802f046e2f445fd81150cb619743249755138504560078bd1005e045460e8b9f01b60ecc3b94879801e120443c8b11019121e643c800f09022afe2a48032952f43bc6b14a638b5e1b44390494f8daa253a526c747138f0d7c4d84953a056239246dc1130756099c46d801491cf5764b3f83a491b7190c5f648858cba1cea399c733242d220e22793408e0f23c438388f2848f091c42884511e25) (q (ReplayFast.packedGroup 6 0x23145a181910c4a28fc5388d8083231b8c3678089120e2cca0b4c283027738b45a140f186b6578a071c49113f6203429c40a5981e1a4c61040a1951e304204ec2d508ea0cbc633409b967a2f1a042c2cf058e05cc0b4854500ed01f6050836c80f3288429c4069a73a0a1201ac0591176152445e806f011206643e4806921821e2c3c2886b002a01e40698a350c82192404e80350e124cac57640798f9201a43c588310a92016445e88bb21821e14044807b156634ec052406980b222ec2a488bd00de02243e484cb00d2322403c807d225a08fc042861d07ba026c1a88c890856019c4e78d3b1aca27e495f88e281372f645c48bd717b6036c371848c80fb02243c2807d10621e3411f8c85154e3d044e880670e71021603986d71eae009408a89cf243e2e0c4558ad723422e2203ec07d0f0901e603481990f9213c427980d3002a014c03c80350c0e33ec12c88d3294100d62a48059117a22ec3c287c901a6014c644806f0112066404e802f01363d5cb418259006a02146c6834d2e0502769ce8f05155633fc52d80f101b61a1a04dccfb191200bcb128f572d06032c04280cd25e901e60cc80150a9222ec02c87c910ae44b412c8cfb0c0e01e4017870919ca589423887f90fe21b2a03cccfb0c0e215c45e8c8911764e7409d88bb117a01bca1881d10196033453d8f570ee501a6265854900b206643e483eb00d202743c6823f04b201e44858191196e52ac324809b022218bc0e881cb0196053c0718291204628049d54191811222ec037812b139e28ec03381550b3504ae45d806f1a7604546f580730c3a4e7203cc4cb117622f403780890f0a01e40528aa715423cb47a089d11b42341c03d88431082019c0128b1b15ae2f642668bd717aa506c25884b50f5e2d644a486af15b50296642806e80f301e4a55409d917622f403780891062215c4358785002a01e403ec07b156634ec642407b8e0e00bc6b740798222181c489406987d61f2402784e509d201a442b8789045901a602783eb0cba1f240cc856d251222ec45e80590f1a09648c98f95029a07b40f78a7b1226408c7e5843b0ffa01a4580934480b306643e4800f120e21a43c7878b0f1a132c11f825900f201ec09388bb07d624143ef807d00de22f404e805901472a6482d87fc813b01cc47686db001e241c9ce811506da273c04e947702a9028630d818b147636842aa8d3b14ae3a1c1768c0080fb01ec09387c910d20fac48287df117606643c7878d04b201e4483800f00de22f4468807d11da1b6c007939d06da23b436d800f273a21a43c6823f0f16132c04e86cd02aa54141a88817088211a400a856b09de200c2048f15019a032c07b86211cea0e6a04ec61b147634ec21592f080fb013c2b6805925122a64415407b80f6241c3e488690f1e1e2c265878d047e066403c800f00fa30b460f86a317b6027404fc8bd178902760f48fab03ba1b34220950480fb01ec48387c910d21e3c0cc8079001e01f45b7815517ba1a5c0f4872314aa34ec4fb86730a5e3e4c402816c80fb01ec48387c9033201e41dc807d1842177c3e4819910d21e3403c8907184201ec07f878b099608fc3108a4313ae0274037407d80f60ee448387c9033201e434b827d00fa184c3669505120a11046138ef917fe15b42348d3900e501f634b827d14aa34ec6f588bd178501ee48387c910d21e2c265819900f2003c5c88b9517261b3c45e8935170d01e643488cb11a2158202dc8cb29f90166027831e80af1ab482b4025813e2df4095802501922da2012c057004a2d9404f8b7d0142029416c8b6d047a1a5c3928a571e8222ec5b0954100dd015e03c807b00b201f402b805b02563af404f8b7d03222e040518b6d12160a7a051c02516ca027c5be812b169609fc0198b6903222e043718b610d3a01e403d805900fa015c02d8ebd01462d3c05080a527f6332452b8b5d1e8236843e9865d009e4db429f91ac83232d2c13f8b61013e2df4095803316d21a740518b4f07d601e403d805900fa015c02d8ebd004a2d9405080a5120e2db411e93fb1992295c5ae8da1117a24148d88ab0804b027c5be88bb05b22db4095809f16fa2d840198b69032200945ae419196c2027c5be812b00662da416c8b6d0d260284052806f085637ac0c88aab1702296c48287771de10b6604f8b7d00f201ec02c807d00ae016c0958ebd120e242c5c0829f8b662de2012c4b500f201ec02c807d00ae016c0958ebd0f3a028c0528693004a32b20eec3af139904ae04f8b7d01462d3c0958b6d117a2d4c2a48b57013e2df44858b79102e10ac1d781dc825704ac0518b4f013e2df40508549117a2d5c5a9844f075e10ac5a886a511762d82095cb81013e2df44828b79013e2df45c0890716da09fc5b08817025509fe04f8b0284f71cac307408f811e01da121c3d904be52bc3e591d8847b1b3c36c836a813f027c46441518df634b204fc3bb16ae028c5a7809f16f205445c08e2d16e208de12f909882a30f1c5a983bb16ae05445b6807d00f601e402d80a100ae029402c823716ca1b643938a531a0e08f47168ebc847b028c5a78e47295d08de1e38b5307762d5c1e98b4b02a20eb40518b4f00fa01ec03c805b00ae01645aa825f1d7a23143d38b6b16b9027e1e38b5307762d5c1e98b4b01462d3c03e807b00f2016c02b8059013e) (ReplayFast.packedGroup 6 0x19fc0468d2e92473c940374921a80623ca48ec1e91d6108b6029822c8f1f026404a84b284a30c0c4cb8250848322dc66f8a39048105260f7919302911c4e15a82b30f1d081e5ec8bab184a1c4c10348ab849222aa48cc09910ca0d2a47bc3e529fd22b62328f971af508161028c268bab2e546108bdd01fe17523d8c8ad0f622c52456cbb50f3e311243bcb9b184e30cc43b8be2915737f474192ba8ea711ac3a94217842e1212451cdbf10c64ff400a4091811a024243ec4370ba51cee0c788e08123024462643bf86a20efa136c11304da512234cc10b136119ee61f8c292cca1b3c0078c34871b19ec33b853f0d3209fa120c38d0c4102ae52d873a80f3018c03c4017811241145788ab513a236841ee8f411122187c07b89bb1572296c29e80172c8a02ac30d82410d264b045318bbf156a1cf67a08ab684831cf461740178a7a022443e80170e820902448d0450112308460f8c23181e309c5e195410d26113c7078be9172227f407b8bab10fb0fac5584855893220fe1cb8976885310a47e748358e823052415c741184519061d782e713a2190240cc32f04b90bae25a8cdd0ec60bac38347f985b20972120c3dd15e62d9c60a824117611fd6b068a928fe316cc5d840f187021b8c41a8c32800300040784025804a22b2370c001004a1b823f1c001004a33aa07cc001004a03e23d3c001004a4c22149c02500020a4a143c001004a0a1a3c7c025000231a2256c025000212b23c2c025000231b2250c001004a12821fcc02500020fe208ec001004a047221cc025000210e209ac001004a04d23bbc001004a28622e2c0250b891dce00080250fe91d76012800110a91d460008025250906fe0008025037d1ce6000802510f9143600080250a190c1601280010609090601280010481085e0008025042d1c1e01294b48a43009429046f1804a548a16bc02505ad1bbe0128adc8d9700044bc46c3804a20fa351c001004a3552343c00125351946012800111ed19060008025158918ee000802523fd17fe0008025215917f6000897e8bdf00940008cc28bdb009400090708bd30004012897c8b63009400086ee8b37000401297468b2300940008e1a8aef0004012906c85cf009400082e68acf00049554561800200949754555800200946f2454580020094827453f800242ba28cc001004a2b1a285c001004a2b32283c00115e913be0008025245912360128ede8903000488b4409804a000483a4401800246d21dcc001004a25821cdc00112490036000800c872f0004491436b800224721a6c001004a4252198c00112410cbe0008918863f00040128c7486070004012894c85b300940008948853f00040128928850b00040128942810f00040128086850700944934281804a2512031c02500c509fe012894084fb009449f425d804a24f211ec025197507760128c78833300940008ae717862eac09a8bd8832300940008bbf15be2e9c09a8bd4831b23d42278ba28257311c3a0812a830b196428c4169976e31348138c471c665e5a095c12b188d04ee451833082572fe45db8ce317c9042eb1d8bf880ff31545fc8c4717ca1d04830403d8f9617a201bc02500021a742ec8817111a23845508d0713e6392440c4001806e2d0c03f80371686000474c8b3e800300dc5a180011bee2c8a000c03d162600dc5a188c900022cdc3e2803716860f1c1dd8b171636097c6ba891528c259fa01ec037168600f4464407f9ad62c3a01ec03707a22d0a01dc6fd22cd00e63e584eb0c8e325201bc8bb007a00dc51c85ff164d00de550803d165600ec01c8037163601fc59988bd162e0d441d7839713a22ad40858daf168d042e0078dab165d01fe01b8b1b007a1c644838b4700de00942278b2b13d22a8401d8039157a019c2fe8deb19060ebc0ee89d50dc606349e48567137e17fc8ab4037954200dc45e8b171216320c40b8b3e806f2ccc03788bb164e266c5508a2d007a2cac0008b37007600dc2a48b1305021a949b6875d11d500f601e8b3300fe18ec3248b0f164e22f42038b1680ff000459b803900fe2cfc48288bd168e2c5c0858b2f02562c4c2a4813f163633943488f2a8257000459b87c102561edc09d412b917a2c5c01e803b006e0a04095899c821700f45998001166e00ec01b80390d2e1b4c6f585fd154e2aac58d899f14b60fdc2a48b0f00a22c4c80b82810b561edc7478b2280ff00f40008b37110201fc58987c9197a2cbc085813b8a522c8a085c03d1666000459b881711021ebc44c825d00b2244a03fc7b1102e220401e8b3300022cdc19f8913001e2cbc7c98aa91dd6395c718883123562c8a01ec90712162d1c59f881700fe00f4589407f80022cdc01c8549117a2c6c7608b16807b32bc45e8b16800b1bec5a04001827600145a380010b662cfa000c06f000a2d1c3a080011656242c59988bb11a22c9c2038e3b161e1c5458d4005807600f40078907120a2cbc5998b3f0f321bc417640038b4615dc27b4001832200045a38003120a1e6459f400380060642000c1910002000e3cd8b42800300f401d8169165e177c01c86e30c4a28fc5388d5f147627dc69d807f000a000c0008abd02162ccc34b86730cea3e4c472882310420614583410b807a05a459785df00721b8c3128da1156a1844085883b12162cfa0c8c169165e177c01d8039007a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd943e9815907d6013c051826e859717ac0fc802f014201bc0228089007205620fcc06f008a02242f580730a2e2acc0fc82cb0da6027c18680328597400404441f9808a01bc0449307154e3d042f585171566295451d83650fa61a940368ff9099a571c4428bd882b30d943528deb0e1a3ef20abc365011201143528deb080e3ef455093131721011645e85eb03f205643e380330142176461c8741273a011458e87d3175e1e5c61e8817178e055c1718bdc82b301142f582cb006630e458e80a1273a17640ac8bdd008a30f43cc8741102e07e427f8aef11c24ef49f58aa7155212bc25b835b06ba00047968e7f1dd60cbc513883d131616e43588897067a2a7a0acc0a10bd64e7445e8157808a30f440b81f90bd62f1c0ab946b178e3cb44e28e9d175e3bc45bb88cb09f605620abc5d9008a30f43cc8741102e2bbc0368c8508564fac9de8627154e2a84abc835506ae12bc5368a831e5a27cc19885ed107a19d40ab83028e171d0440b8a2d14663d044d88cb1154e35641b488e8859701144898045187a07e416588bd05122f1c6578bae859717ac165939d014217640228c3d102e07e45ee850318761d0c45e8a65178d140e02c8502859732f4022c8bd03f20b2c2f587cd0c8a14a401980a10bb21c2c65c8b95273a01bc4408aef08560f146f592f5154e2ab41aa83571e82271449985f91522294425782270a160cbc022470b8f9a19142948c3900de1c2c6768bdc8e171d0457786510e6d17fe4148e0085971cdc16580a10bd61c2c0368c21117a2f1c09b893e859717ac036800f005e022445e807305962f1a0fccaef0bd622f45e381f9187a25045ca8cb9120a02244a1802f0bfd250e2f58ca9014125060fc8c3d120a049c04489410c92250c38a8bdc928722f45e38aef089e0d441d78e3b08721d645ba4941917a2f1c2f58c2100da1c2c49f802f00e60b2e28b82ca927f10ac57785eb01424e7465493230fc604bc06a8453089e114451d912305ae4bf22ffc5ff00e507e649f81f9188124fe476910683f3003c61685d90bd64e7479e8c02833f067c0fc493d98b62e9a497c5350a620acc40c4121824200ca3b9ca3b1b42342c55a8e530bea12bc3b9492982e61032493c4b70d36394a492c8dd114e0c7a090c0350241248e2b0825c8f9f359c16c97328db333d483e46a380c628a2337d0a518d61b342658a9b11e119ae059867481030204019461d8f3229b45418d831f1620f41b591a8891f1e643a089f9131244944de924514da2a0c53c830b091e27d47c5883d0c160a1a281c00f10d21e343c584e909ca15bc102c3250a05026e6268c51188e1d244198ecc80db01b48228115124624141028caf013516164d4831e840b081461e409b917a026a09fc19b1715045608a892504e201b40509045120a1d0445e889b0136205c3cc8c8508562a9c5548aa12af23cb473f8eeb27ce35646808585044204fc61086d506060c7c29f861d23ea2494128877c8c3b123c1b58357136104fe73f85df0dca1a8c4dd825106ae12343be4115917a01b4822854902aa016436c8905011a226c04d8809085628c45548a7906a23ab436c806d208a241404680a10cd61d0c33740c981aa037440c406d801e244c044861d00e601b40aa89270f9e032445e809b022a273c033823f225a04fa493c61d124e01ca036c61d00e601b4493c00f2bb901b645d854900d9249661c867f1845248e5d7867f175523ae1cd89988db330ec612867f8db21b3c044800f01410dce11083728b931a440f6c0cd0e3504960278fd7029a07b409245bf8fa217242964507984e0e04176898685f313a42e1852a838b07140e6814e85c30884170800d14050a1e419900d27464324447828705c10aa602783df0a0e01dc6fa84bd054e095cb828a88854f0a9c17c82a88a0f13042df852c89eb40ec26b84b30396053a1b8c7d119010c6e05088c5186903be1e78e8d06e249348e8842d04fa0c6c28340a181de2eb40508d1118650dc6afe88e281432414050429783362b0a050c0a1185a242c45e8bc501de2eb46578c32826b205c99e40f390820c7a050c297013f02242f58719273a02845ed80ef175a2bac09a809e814317ac38c80a1273a1c544918b928143307c0508c01096a13d404f40a1983e1c6482285eb07ba22f4037939d0bd61c640778bad15d602841498deb0cba1e5c055caa715563d046d080aa81df027c45d80f3273a241c4758371185e0224608842b0a9200d433f808d01dd23ae45d80f30b23242c9ce4371917603cc9ce8907011216cc4858c3281e703cc14bc8bb182103ce4928c2d12462e4c14b8c330f9e24142c88c2f117a2f146f58aa715563d046d08a5b06e2300432e803901e50dc614b8c33120a02242c88c2f117a2f146f58aa71e82248c5c984b52a1217cc32483f711660dc22c8caeb0e8223ac6008f290f3a208c410809f096a37ac5538f2d1e823374110859091d70a5c619890501121d043e78925185a248c5c9865d00de37ac5538aab1e82368452d88eb01e703cc60f48eb96ee0dc671d8bda852f24946168923172617ac40b8297185e012c600806f11d62a9c7968f411ab24f9c2f78f1506e22ddc5ed4297924a30b44918b93052e307c01c89e118010a5e40b85d70a9201bc01a8bdb18620d4414b4925921630cc48380890b66205c6178549006a) (ReplayFast.packedGroup 6 0x1b4022807d01de2eecab58bc281df01f4010800f01420114352884480fb01a402d806d0042003c05085d9008a17ac5c48b97170e0d443a089bb154e0bb4482851c80b701a4010800f0142011435285eb00b601f403781371712048c5c2407d917a008402c805b0bd601f40368069001e02842ec80450d4a1cec5538aab1e82271452d85f50be6571c7468b870bde2dfa03ec05b0042003c05085d9008a01f402c818f015622f43528f3918b217ca055c64509d618b447d894a80fb008402d805100fa241400780a10bb2011435288bd00de202c4f0802280fb1f1c32284eb120a1c0a02dc05b0f8e1974294802100b61f1c32e890501de01f41f5804f09ea240c89b887329421e242b8407d80da0114010805b0f8e1974482853d00d2140c04688bd0d4a5df4055873a80b701a4010800f01420114037805b00da241429e88cf0bd6176400786a500fa0db46f884cb06a21e2c434818f0e76293c9f68aa70b121cf202dc06f117a03bc010800f01420114324923b00b624144678875035244dc15f853d1b9a32dc366856f161206d40c7860281df008400780450d4a06940e2864900b6026404a887506560c9c57b8905298215bc077853c838b0694010800f0142176402286a500da241447e88cf0a7a1e2c265807c834b01a4010800f008a1a942f587c70a06063c8318aa71e821f1c32e89050a7a140c186800f11fa234c3c5878d09d2343423481c903a601cc0a58f950a12081a03ec5eb00f903be3e4808d0e763dd43cb82e280d300840e288ff038a03bc1f18069119e069447341c580d203bc1f18021038a21cc144c75311cd07160108289269201a4a3e80450d4a24142a492171556296c0e242e3831e22ba0e2c0ef0042241429e804500d20fdc03686a51d0e11b422082fb174e04f40e2428992060082077c069004203bc14482cba952232a144c02100d2523c077c2f7008a00840778905001e0284176889a81df0114352806d1556296c0108289120a03ba144c0450d4a2aac52d806d0c261c842d5872300422a9c03485b7001e02842ec8f410be612946d091dd235a2e3426587c7051250e20d7c1af004106d63528c7d1d0d06be482853c81df3a343ef406983f20084034806d001e02842ec80450d4a22f4037889b01de10ac6c78aa113b627cc339852f035e110423288fd00e6503c0da92611ea106be1d280f70bb21a946c78eb1154e2a845558f2d1e82368473f89f314b634fc2f991272c5649bc339867514c6158c248882b1846374c0d7881b0d8503be45e81f907c60f846468021001e02842ec80450d4a0b2c5538aa915562ab47a08eeb14b624cc64b8c7b01de10ac77d82cf8b762e12077c6a5170e2e8456981e90f4a0cfc40b80570e5203bc44742cba0ba3e4a034c2cb11a201bc010800f008a1a942f582cf120a3bc44148068859f234c01082cf00de003c05085eb0e1e232c3158753120a0e8c12d832500a22c244678d8f0ae22a9c7a08068859f18bc38787531b290b2e01083e30c92044c8529097074e1c3c539400398d6000c85241f9920a008204fc5d9154e2a845558f4113e6296c2fa86751d1a48d405980de8043011404485eb00de0084039802f01421b4c2ec86a50bd637ac2158aa1025e341c4f988a711ba19cc33a858d063e25cc0c08ca8804301bc48988810042011435285eb0a2e4c1c5598aa1013e01bc1a988bd0112088c22c89b10a922afc7a880a10fba1b4c3a08554813f22f42f585d904462afc04f41b9977e036c5c641818166060c0b14157995a2f52092c08d1d6a1cea010c021008a02242f586a5024a060404f802f02ae1b5c5568d3b1af224cc0dc802f0dae01cc0448bd517fe0d649d48b8d0c92349c1d781c5917a2efa0dcc0450d4a02240108181013e055c5558a5b1542276c5538f410bd600bc36b8073024a12d48798d6f08b217cc2fd88b70bba106c1fe83fb03060c540b2c16512e60c7a0c0c12501121a943698181195a342c7a08a55154e11ec39141819bfa2f520abc5eb11ca00bc45e9682824b1a9402fcab31a761312010c04501121a942f581570066028436992ef008a04940ab8021110202242f5803301421b4c2ec84ff0d4a07145538aa11556341c4f98a5b11e223d445386730cea5aac2c681b90e820c7c4dd8973017e058c02f81810f9e1c920e2c1570bd600cc0508d8f085601ba0d1c687060505661de82271939008604485eb0066028436988bd153a3b841a880210a7a1fc41d888ab15e600da010ca9d06a217643528c910766036c90680210eb229aa0abc30d0f8e1db409284ff008a02242f586a500da055c39988bd005e066444d80a107ba0bb440b8aa7149e2b8477e8a6b247e009c06a8e9082af1db404485eb0d4a230c45e81990346175c01780a10ee61bdc93784cb071e43040c7873b149e2b845358aa701aa48fc7484125808a02242f586a50fa601bc1b281f9005e02842ec81590596055c32e83eb009e00d44898e2f0e760be455080151a0e27cc0e2928925c2496c2af8a7b024a10fa165c159008a02242f581f9005e0284369806f06ca1f4c35281570cba0fac02782cb1c2e1cea165c5d90bd60b2c00f891f059e48f455984fd0a4a103a165c26f28a6416c54c87f482b3011403786a527160b2c02280890bd607e401780a10da601bcb97891f01121b4cb9788f11062)) (q (ReplayFast.packedGroup 6 0x14f403e8081009a1d3c07880150192235c5208af7057e2c2440b80a30062376454b856e81930084011804d0e9e01f40788015010200dc02280550cb601bc48385eb019203bc156832506520494158814d1ac629ec05080730dae1a7490741258042008c026874f00fa03c400a80ef064a011411a96bb2cba5a0c0c7803081e31bec36240ef80de03245848021006e008c022807d009a020429e865b120e022405180ef100a1ff40c740ef8042241c044803700de008c32d80450a7a01f4040804d0146032401892a7159e01ca018c021120e238c5538f2d1a7600dc0228dcd0c06013404080230a7a196c03780310111028e6e6886d031e564c3018aa71a76028a064c5eb004200dc011804500fa0134040853d00aa196c037890701124a2429291292a3211c423b94c1005e0c9c0508c850ade1a745538d3b0322028e7968030809b008c29e80450042241c077804c8103008c29e80450042196c483808907c60dfc07783fe80fb008c29e804500de00dc2f58021120e022401987f1154a028434e8792808b0084011865b00de00dc2f589070112048448583eb014214f42ec869d0b66205c9dc8aa71a76011455284b50f5e2d6454a882b06fe029c5ef40458042241c04485eb02420284011890b0a7a205c9dc8aa11a0e2a9c7968d3b0cb601bc01b80350a9209dc03d8031180e18245ea4031814e0bf2011c5eb00460484050803114d617ac09080a10d3a00dc0108817008a2a9c7a08f0300f901160c78035102e17ac09080a10d3a176403780370042239402284b500fb242c604404592163024622879d0e823d241b4978e806317ac01181210142176403780370372036c25a803127722a9c69087430e822e6401a8b96806301bc06d8021102e242c5cd402380de00dc010807d0142176434e8031154e4ee440b890b004500c67968f41138a011449e82270102036c1e485f900620dec1bb937308621d42040c227008a17ac5c684ed0f6e431c2fc8cdd26ca028a03ec06f006e17ac017807306a610840408aa71e5a271403e8acb171a2e1427687b7044e431c66e936506f2028e41188210e8e032203ec08100fa2a9a040c5eb005e01cc0378021120e022490c890b2cdd01f603785eb005e01cc4e28c8b163101a625a87b71ff900de010890b0042241c01b8073011201bc567803700e601bc1a980210bd601a404080a1120e195c45e96830112363c5508d07154e271469d807d1bd2291c05383eb06fe2a7203ec07306a6241c0449167007215243668de9203101a603785eb0042241c45e8037011201cc28b804d156601ec01980f1202101361ff8088806f17ac010890700d2242c45e802f01421a742ec8089006e1f4c03e8f05154e2a847a089c51a0e27cc037813707d6013c03d80f12df6049448f867309f614bc74b80a30ff60134155407b8112152401a808d00f504de0508021120e10ac09b83811722152452e8bd8826f1a74010890701121b8c7008da9148e15245c4407d984e2f3429e85ff173500de0108907011217ac034890b117a00bc050869d006e3b84631853d00f900de01085eb00d2242c45e802f01421a7401b80ef00fb323403e8bcc81df008448380890bd600bc050869d0bb23c145508d0713e603bc37193411f8a04943398675088220c429781530ff6103446c964081df04dc5e140378042241c04485eb00d2242c45e802f01421a7429e8f051542341c01b80ef00de04de6578baa81df0f8c3e385eb0042242c01780a10d3a241c04486e326823f14092844110624a9c47380970ad900de34e85d91e0a2a9c7a080451542341c0cc86e3006e063203ecdeb08562a9c7a089c500fa38045488227175501f616787de80d3008448585eb004222f401780a10d3a195c483808900d201f47708deb1a7605440538a9d17da0d9a053c351089e43ea03ec7d30cae14a2034c0210cae01a43e3852880d301bc2f5802f01421a7401089070112318c57d8bb50f620a4a02dc08d24821cea022c02b004e17e2010c8bd008a008400780a100d2016c03e861101de07e435280a717be2bcc622835105da278440b842b195e0ebc7978ea3034a2a9c5558c051b1a2ec406680dd01aa2e5c3a387451e5a274452d875504523e6c25680c903b6056487240a7808a008400780a100d2016c03e80ef03f2176435285eb0e8204dc0ab87d30c8a06941a8835710262f8c3f2870b277a0864ae3850b07d6013c0bf826f014e4a5a0d2c021001e02842ec80450d4a48349f588170fbd05664af86d10daa0c7c083923282af1764352874102ae2a9c1768be30a8630220abc5d91e8226ec1a88156826f01a4010800f0142176402286a5026e2f8c29e8bb502b22e6a09bc741102e1f941df93ea81df01f4308805b00d2008400780a1008a2eec5e48ad32b322a2c2ec86a505da278440b87990fca2a9c5548d3b27d64ef41008e7f1dd60c2c1ae84af096e00341b5883d0c3a288418f88330daa14e4527407d80b601a4010800f0142176402286a500da01f444080ef026e2eec5e48ad32b320bb440b93ef0f322a9c5548aa1149e3684343830b048216241fa8302826f176435292ad154e2a845558f411b4227cc52d8d3f0bea4db4893926f0ce619d47438723237e04dc0d889bb281e06041aa883e826f46b48938e6c81df2f645e18507105642ea03ec1af00d2) (ReplayFast.packedGroup 6 0x132417d407d805e0284069811d011201f4609939d1bfa2acc69d88bd1bd62f0203ec0891216034c08e8035182e023460c860906f5016602c88bd178200bc05080d3023a230c4858c13273a37ac5508d071bfa056a02cc0d3023a22f45e0835100b22ea401a8c171186023460c96150c122a841ff8035182e00bc3a187af17fa02ac1ee89b080b30dec1388035182e034c08e8365101a1d8430b403580b2008448388bb00fa00d402c8067804222ec5d4890b1a22306202fc2cd15d21fcc43f4059917a22ec010805f00ce241460c861118262b8c01780a1273a034c08e83f317820d446f5842b075e3cbc5538aa115562ab46c689d11cfe27cc52d893300b230540d280650166110408386cd0da2240c181831f106228244b98181027e060c45985e5035207747c587810f46125a0c1c9bb0cf2080c24c8330827f0d442f387411375041e08385e70cd5041e1d7813f020e405c0f485b50b5e103a083c10701c104fe0f381830e4a122c33a85af110e222c45985e503ba1dea083c95714c60b62059cbc1075e1a0c21480231fe203849fc810680cb01942268b5080b301643b04067804222ec571802f01424e74069811d07e60f740368c0f117a2f041a88deb08560ebc7978aa7154236344e889bb13e64c8410186750ce602cc42a818080bf008445d802f273a034c08e80891456017c6d44017811204746d48abb12662ad44e889c5089e019c5e385d519820d445bd83af002e0fac11f821909061f249cc406784e20284052811d07ba02246d48ab51b42274430f81010206230c1c78abb126627143498bc106a22dec1d789c900ce04fc1019317037d04fe3b680a1011204fc3a58ab315e1086e248855b0b0104fe82283dd0112047400b8af119122ad47a0896913a236843d4914311224aec30f8da30479034e45d80d2824b085409f8f9c81e33e4c471842b178d034e10d88bd01e200843b08ba915c600bc03783f3195e306448287c107922e3c09280d311462ff408d87b709de181c5538376824b0224010802f175232bc60c876d07e604921e4c089004230643b683f7024b0f743de890b15c602849ce8c131bd604945508d0711ba155210dc8bd01e200843b08ba9005e02840378c150f3e03bc2158caf273a30646f58895154e2a844108823138a27cc10d83c31b1a24149b08e650e2a22dc1ab8355208a128210dc021005e028403780ef273a37ac55089f31a0e03c45d48caf183222f43b08ae3171e0f244828089145600420adc90507fd04be2658934824b37ac21583c3154204bc68389f31096049433a8673002224940ad853504360daa21fcfc900ed03c61f08457160a03c20d0d223124903c6017802108ae242c48280891456304c9ce80a107c222f4037842b1bd603c40978aa715421c5441887671b42341c4f983dd2c8a0b0c47a92e10cba110421f81a114f63f5a22bc02108ae241c2a4928c88af008460c8817005e4e744708aa71b4239fc489802108ca4acc60a87410f320f8423283a501ee4acc60a8b5f047e304c27d802f01421dec4189349119649bc607437b917a2f02013c02700520dea207c63b075e122ca1d84270ff1101e0398bf887ff022462a43fd8a6a14c440c43f584fa4efa011c0b500450f8e49d875302261c3c319404d809a14da1dfc357066106260c4837487670c0487743b189e608ea1cad24726920b3446543939c121e6c1d689312aad0e060cd801a86ef4e746f5436f917e4e721b6c72f11610b3e38e813f827e104a047d7210b41021616682c7010a00542a09377011d028605082ce86d3208413e431b9c8653c44d6427788ae0b6429040a1814230d413b83d1175909de1b483ad014230d418d87970f3630bc1b68bdb295e09dc6ba436d81420eec61a4369814230d41e38bc486cf1d941b788e2864f21ec5a0430d889a0c7a17ec701122d094e755825283fb49b43a0877b0ef207f4246836b26424c7a17bc13f0815071689a81c482cb105c1a989ed13d627144ee837507f6558c18a81bb0166060c0b242e393660d020d9c46510ca2cb426b81d103650b3e05088c918690ac6257875b000226c214dc4eb0c6909de1d091d884df5b8404d424190ae22c20e3c1d5038d08d604389e4840f04745f28df717a907e63a08d81063209420e2c4010e4d047645d802117ad00466f58d8908563634008837b116e0d5433a8673025e060c2c6811c83730d541ab89c526c227cc250837a836b34ec4fb928a8367532c78c83aa836332b460541af87ca3f5c7cf864701ee49bc61441a999d214fa0d2c24f08960e4a0ccc4830366122a0c6c63f031906460f5848a831b13ac3e18e41148204643184159972e2ddc6024157804230520a7c5310d3619ca09bc1e71d61049649289591bd62aac52d8aa7138a10ac08e800706aa0dd474680e0823b37ac55089f311ea114c453842b124a0c0c4b9853f0cea060497a835702c503c62158021117604846098b8f273a28ac48e40ef91760202064c1df08a627c2058c44f0239028e46e922305b10206483802100fb242c946403f88562a9c4e2944d078a3cb474e8741155a24cc3ce876309de389c254822904420cbc4d9803f04b901361988a1a808b15ac14d4021917a008201bc8012681008e0588394804300844858022806307bc087814e8047011401080230cb601bc01b89070112))) (q (q (ReplayFast.packedGroup 6 0x232c5508c2913e6131a00ec00308ca0e941d683ab001e007410a8f9d04ae104c036841506fa0c5c4848261207e2edc5e7822702d10076001801d1ea211941d283ad075608fc135808907b23fec02c8c571062036c53b8aa72b261054b7092471c120ab43f58c4281b7000c73f88c7080900760018465074a0eb41d5800f013202540cb81f3065a0c949a4840b08260df40cd83f1199a230400e80e701b61e3c484872b0e5a315c30784a504c2031a06dc00f1d4218f437e84f726321b1c288860e81a70eb41ec8260818f000cb5940b3800651b462640718abe01c417b408988ca0e941ec83ab04ae031c14793c7121202cca6588cb0366022425940c7a4e23f1c9db40b38006242423283a507be0f641d5825f075a0fcc1c293491062219400a81ad11925b84001800f014223b46269027188e30fc81f8b9d11c651b40f48aa916a229e418987b50469029687a88b08113166445840858006557462640718abe0b4c0388b8a80e7546c036406f801e11940928b5f075a07ec07b88c90006003c0508aff189a30a481f867b187e177c8258a3b1b4227dca4d86750ce620543f089f91e2e02fc1fe406d88160e0420940678ffa02143fd40658c3216e202cc00305fa240a01ac00305fa5412019c29f14fd00be1668461018d009e1e383c08043000c61f8b9d179e0f1469c4017921e000e02c8003004222ec6074003806600bc0398003023a110c03783af004e274482188c3002e0ffc00780a10bbe22f46a9803513761dd445d8156806b019c33f8a3c806700bc0398003023a110c03783af004e2744821823f1186005c1ff800f0142177c033867f1b4201943e48cee804f019c01780731186005c1ff800f014201bc20b8aa71a05005e017807300ca019c00b8ab51a5222ec09080a0802f01bc001811d00ce0ebc0178073082e110c02c8017004e1b4c36e803317223fc466b80888067016401380670dbe1b7436980170006047401780730886274403783af117a354c20b89c506ea008c83e812711760ee48978c0f217e257c86985bc804f000c08e806f005e01cc0368ff8802f01bc001811d075e00bc0398417138a3d2c110844313a222f46a9837500464aec013806700ca09c402c867f020e36cc5598abb126610a400b80a50bd61b2c2f0874520cd005e001811d00de0ebc01780730886019c07784171b662aec49984830666382c0ed89c5004e3d2c11489d1264222f46a992bb262e041c3ef8429080219fc11f907d01ee08641ba80cd11da019402c803507d6052c15186550f921e840198016814b36cc55d8933075e105c98b8ab51b421b6408081030886056c2eb86ef037d019645d806481130594774406581a6003c0508003023a00bc039844301de22f403380210d2e30645e0813d17510166017807301a6003c0508611117a000c6a9811d00ce0084b4186971a062a9c55689c513a224cc45d963d17820ebc1ba80650165000e01080031176045460a400381de487445e88bb1782019c06d85b7014a1db427f80590112000c0078035005e01cc5c7939d00d62954364400387c2044c32480028113029445e876d01de019c0178073011222ec60c8bc1006620ec05083e9171e192433740598eda016206dc76d014a03bc01788bb17fa4a346e38ef107c223fc97f88ca814b03bc0178073117601bc1a9811500660f74052853d004220d47ae40a5917600d408a803307ba0284037802f00e6060c5c88c0f014a0f1406d4183805e01cc03784171176045401980a107ba0d4c07780670cfe008460c8ae3182a2e3c41a81e9078a0a6445c898913761e644e58933196229c452b8375271e206c0e2415b9d76303a08ac0ef005e15240108dc681b70d4c5c880db082e343a083c449211103be48280d3805e01cc45e8035044600d40448021005e01cc45e806711762f04035844913d62acc26d919b202235e436681152282192405340ab801e0282046c38d0d2a19da03ec7eb0e261fa203dd01100db01ac5594067806a008445d8c1280b71d04941924280b3008401a802f00e622ec6098ba900663eb44d08aa7138a2c34037403580de019c01088bb15c600bc0398907011203bc1da8ab31216306401a8b8f0cb6152408e807b102e0ebc5ba4035805e01cc4838089076a27ac4e7841b08920f1424280350a92047201ac3c520fa04a439c402f804201f445d8c0f00b2305401a8c1715c600bc05083dd1ea2034c08e818f020e023460c928d0f32241c6099051273a01b4055949b149e123c9de805b15522a844f58a830a6614d41ad838b070e093c53c89f305ba0a1a083c0351176016460b802f00fa241404487670f7a164423c40ab89fe22ec01780a1020e0f9c055413f8b0a0ae2083c07d01a630f429e8876810322fc5e4407d91760164040802100b2305401a8c1715c600bc050861101a60474609807d011a30647d280ab0f3213fc45e8bc106a2123c2f285e70c3a298453a93e719b60b84af940ab806a30647d2808d1826016460a802f01422ff43ce889880fb00d4069811d120a02240c7888880db30647d48c1280b322ec0108035182e00bc05080d3023a016403e890718264e74482808d183220247d488991e662aa45508bfd0b563bac4f987c72ce2395c1998ba901560f74607806d0e2219d47698153171e0fac32e804f0c520aac29582110f12) (ReplayFast.packedGroup 6 0xe5c4b140eb81de2a9c5558da114b62314464903328ca1e6c1d68c391d121a5c6fb926f01d636ec60280f7227d04f61318003188e40fc614810b0e8204962ef93ea823b000c0618fcb02fe209c41288051212216400780a11102047409e8c3f188e40fc0778741154e2a8455689c51266049434c85d9022a055e45f8c1a824b000c0618bf9104e2094402890910b204945e7806f1d4a2ddc5db413d84c604940018113001e23048538dc9119623fc9d5850507550496089800f12762d5447f8e1310064eac31a411d8006003c0508909100a030c0978125023a3f2c0bf888101de1a5c5538aab155a3d0452d893302422bfc5fc8c47173a008420d81e9090e22fc60d87230e521764025894f00ae1b4406083f514460cd416c412f800630fc61c8b950f3636da092c441100a216448186cd001e028434b949b14aa047c090cd6b1c5a2e5a08fc00306c50476001800f0142047428d87bf293635ac4f58bf927522f9208ec085227203c60018c3f17f234e45ce40efa5863e4c5f840c39f96216400780c301e232d407788a100be098a078c0c3023a098c0618909100a216400780a12692119446f86cd1142047c0788aa71b4223241d683a501ee412c716918a81e323841b780f0823f119459485e2823b030c4848825100a216400780a10e2222843c584cb023a2a34a2e890303a21b3408f8d7b13ce10dc8be411f823e04847d98342824324ac51d411f80064e7445f95ee823b2164450878b0186168c4c89349022f318410340c380060fcc7e5817f100a242442c800f01421f744408c3f1f2640fc5538aa115562ab44e28da113e6296c499811701861d043a28c47023a30a433d80710cea047c3e18c0b227a42742c0411f80062164484867b1f3230a208ec003110221644848fcb187e003c81f80a1100a3e4c55389c5155a24cc08b80c30e82311c65a88a100bf017c6df8014822f000c0bf800f014217642ef8c1b185203bc45f811580062f942f285e70bb222dc57f96e1179e14540918b7f0d96088411481e90a7e147a061c003001e02844028909187e3e4c55089f3154e3d0481f88251f9621649f580c3114a03bc5f28351179e10dc0838903151a04543fb88bf0b52306c27381b0822b10440a986790a5e200a083c8cb11fe3e9a077d349072a0a5c46540c380062014484800f207e4fac0508c3f1f262aac52d8aa113e62a9c6d083f31f9605fc41288590fba30a433d80710cea054c05f80c31af6228421b80ef188e1c8430d855909b21602077c003179e19ec6148c3f001e0284097878a8187000c4028909001e40fc9f580a1187e3e4c55089f30cf619d405f815300e230a45558a5b154e36847a08f2d07e63f2c0bf88250fba2f9408b8351173a2f3c0758437081a11a40618c4728b6034e45f8c0b195a306a061c003185230fc5f28117173a19ec6f68c0b01861e7c5db927f035d030e10d876281330fd439040958e8a15da047c7d1210902263e8804f0cb24e32042c00328fe030c5f240738356023a038c003001e028461485df0cf640fc339406f8006216400780a1181630fc81f806f2692429c5fc8c1b083623942ec8aa71e82010c2f9406f80060e144768aff0d9a232c47f826d060e24ec5db8bcf2dc2239475883c3007e2a9c0f381e113d629544e2909d0e4216b416c828504ba278c20e845f067500860018bcf10b2003c484903f187e2e7401081e90d9a46ea01fc003001e34ec484903f11c90086001800f0142240c9a4844117f22424010401d807e003c232801d00de01c40928238807f000c042800f08ca0074037807100e60ab401f8c4d233e000c62880592dc220c476640858006003c232801d00de01c40928b5f075a00fc45f83db07b20df402c85c71af622b40e694cf002a3d442d284ab122e18fc4638bb718a227040218e8080df0074232800f01320b3c1928b5f00de02141ed837d11590216001800f003a119404c82cf06524d24037878f0e5a1cac19282c91182022430780952e0a12748c78084812b000c460800f003a119404c82cf06524d24037878f0e5a1cac19280890c1e2d7c04a91d3115a0fc466684c3010a1f2c15f4089acee3312042c003001e00742328099059e0c945af83ad055a00fc62b88c704dd01be001800f003a119404c82cf06524d24a14803f80060074232800f01422424042803f117e4e74037809910ce0b3c9a483250d9a1e3c5af811301a6409c61f84bb173901be232800f00e204945af83db06fa35ec45681cd11962d1400a403f800600744848465001e230401f80710112219400a811b00dd0226001800f08ca0074460803f00e204945af83ad031e021448480a126920754465806d023e232455383df188e2edc5e78f2d1d3900fe001818f010a3d44484888108ca003c050809910ce0b3c9a482ad064a0b24036878f16be2aa408c81130c560eb453c88c915fe31346238bcf173a1fbc01f852f181612f4251408592121194007885f26920754165878f096601c409296bc803b11941d283ad11920072036c18f01e1007600184650756007412f8bb7204e099c239855f02a6003c03685c718a202249a48831010a3cc445f8a83138234ec39d40db8006245a044c003003a11941d5826708e6157c0a9902700da532c38088cb165a0162036c003001e0284484885f187e40fc9a48f930d9a)) (q (ReplayFast.packedGroup 6 0x19ec60d80791cde020403a84a50132394a04fc8ed0db6003c9ce80a1013e38b4579409f863a19f404f86cf2065027e6e28d6b0fc629543918721119211fc4728aa71542027c7a089f312ae54243398a170ac6124485c4079800623b436d800f273a02844408aff187e311c614867b183601d40408e6f18161f4404c9509095e029452b8a551b4234ec4fb8cf124e601e403840a580062bfc3908e8d0b562e743f1804f147602f42934099945a342c7a08a3914aa2a9c678872124e60fd2041c00311da1b6c007939d01421f740788aff187e311c614867b014a306c5db80750e820204737879f052601cc12e827f22f225c450b895b080e287c0578083145a342c66f8a3914aa33e404c40838006306c33d8c3f097e542406f84af1d1a469404140938ce619e40dd8f36807f017c01080c31212216401f8093014b000c3fd854b0a5e007c0078071024240fc4fa8067151a2aac765403f8006008402f80c312122164007803f117e02947168bb7179e40fc091812b17ca287c46f846504d653e2052c8bf001e242402f8021014a4dc40018c3f0cf65b845ce903f123902960018271117e003c050890900be008401f88591102029461f8c292dc22f3c81f87410bbe23945538aad1b4226ec499864d06a6034c605840707be1f44027865309ea4d22052c05f012738b401f4081885e04da03ac8212936293c52a85590e4101ce9398c711c9d01be82585df017644f44de89f50ce900fe0018c471b8a0202010c90900be01cc0108263118a232471687b307a60562010c00300e609c402f8909001e02844408c3f207e01d4b70803f13d6034c0628bf9014a0084049806e81a7000cb7088e5154e27145e78c470e822bfc5f2851506a22dec4dd82210452045429f81e70a3d03160398859269200bc46540a5800601d4b70803f13d6003c484903f187e01cc02f80a111022fe4052802104da429a052c00317f25b844728aa7138a2a845e78c470e821a645f28515022a110c21440758006003c484903f00e6017c050888100ea2fe44d08aa71e82034c001903f117e024e00184ff187e2fe44d08aab14b62a9c7a08aa1188e1d0457f8c1b0bb21a645bb8b9d129e015c2f9820903d23a3425780d901a2030439486d114460fd416c832f055e0d7c10f824b041d01d600180730186242442c800f143e32d469b80750d9a240c9a48a8d0126302c27394e50b860c0405286350d8216a40fb80c52cda150403b84370355024e001885900ea1b349a48be500be0d940078909207e311c61f8aff00e609c40508093085e10b445f8c1b0bb2012c410811c8127000c4728aa71e82024a03ac00310b22424061800f207e01d49a48be500be240c5468365188e01cc13880a11102041c47288e124e610bc41088bf00062bfc13f857f0e8230fc60d85d9023a0fd4390868714ad04763a0879d2f1e5dc41ad8706820f000c007903f187e02845538aab1e82296c45f8c1b195a3a346058b9d014b139c323862c812732b40ab4075801e02844658107059a2c2c20a87ff02a6239429788f90ced01ce42c807300ea4a9c001807500be24240078093023a04ac49d80a5172a30fc1e98260814b000c03a800f10b2242402f89030d9a024c08e812b127602945fc85db173904ae001812b0a1e2f3a095c0032d0a2a9c4e2850f14962fe208ec00f0142242402f811d0d2e000c61f8baf178e51941e5411d9212003c1b740938006024c08e903e8127024c08ed04704c1024e0018bf9176e5a44074407580e6030cabb40738006017c42c88cb120601cc049801503a601d4b8087d881d7000c095407590b201cc061800f01d64eac03a8569069503ae42c80c30ff5024e001805f01862164273859d0b2e1f643ff88b105e22462039c8591196240c0398093151a030c42c87fb05860472049c8591196240c04988591206017c484800f014203ac31a411d8b2a2462075c441022603ac078d46511890296b86826080e7000c42c88cb1206110402f80c31212003c050879711521f640398a1f014a5c0408988c501d7000c5db8b9d079e03c2052c8cb1206024e049846e80e7000c3ec87971196240c220800f2e0218b404986470c7207dc00a939d0d8216a42a581192cda031423788c500062d242a58541187e2e740f48b51082a01ca02fc0c310b2003c0758a1f15d2029465a88cb2956017c9a489750971029600180c310b203ac50f806715d205b42978909001e029402292050f8a12e41348d7b082a047481f807111f2239208ec859018605b408e80a58006030c0758ae910b2287c0b68909001e26446b087c3203e2a042728a8d093e4eac4948903140233342b480a51652072c148828f117e16fc33080e51f3d04767648045808a1e2a075c0c302da14bc42c87fd1212003c0758e13064a085403a93ab21821e5c3e28269023a2314090c003001e2fe481f807111f2268208ec8cb26a6240a075c0031212003c0508d61213244b43cb88c517f240fc6058bb713422a9c7a089c5195a2c34a338c1a8187003c41380c301d622843f9912d1c26332a075c0c31212003c08e80eb025e04840018bf9207e2e7433d85da81d7000c00780a112122014061811d027a0e147e5812701d62bfc61f8bf9188e40fc614867b01de106c3a085df29363ac45538aa11376293451d81e106c23ecc825810509b2) (ReplayFast.packedGroup 6 0xcc42bb869f0dc22c82013c3ad004e412469a810f043512663a18c16892f05dc16782f889230eec3d98bd4891f14d4012446185962d02193d44f08c20c9a242c3c50786020c0f0813688ff009c0f0904888fb1b9c2c4867288f70b2c3164473859618ba172c48905ca1212237c9d1021604744dd94450e8e1d14080441fa12212220f9c0a50186175c20f4165878a05941e181f30105117e18f82d904fa171425b93e683e707cc09b412d89d604b443d916688270d54128432989d618fc8b38c730f961bfc43d8a410c6204b4b368119065244a4209445b827e4d9a225ca2308950c6e230819b10d613cc18d8ad888b32b0c00a4457859e0052226c01502ee0be2225c5c50b7218ec44b4445a95e35d40e9809c806700cc429441fa75e020a0c4c353083e0622215c9a704b90efe1aa83be82bf057cad74429888a482a0f3c1e713fd107698b88ea882f0cd41d681d50786055c5af43e98a8a212c3f4428b853a02840fac3e902ee216a0f9c3df03e5051e1d283a708da2a1c0fa828b028d103e0e6824b00bd1006241848503be10021eac0a1218a0be212bc22f04ad0f461e98b8c86430f445dc425784ae0f541d382a103a60c8423a415583960eec0aa4405800656ec040440183c618ea1fbc6d5063d0c36225830c87eb1f740bd812b0fd224bc3f54005800a066c46d43f1855e0bea1f7c17b02460314052804318de01a21f5c69d12350fa60b883e7204a05e21f3c2a30ff50f8622d8851049e24821eec53f24360cc2146c6430519096612c8d8a81e7210c07943c990d60f221c7c1bb063e1e9c0b08671090226ea146c87b05190ba61c78f70824b1d8c3b5874705d200a2081c12501850406081810100490f2e0628115025e072c2e5436794c234ec1b343c9855e1fea1e0c04515920e5c17d43b9872e0ede15782cd05f50ed61e280828767136419743b1abb247141d243af82f20be21d5c01510c6463a1d4c9c70bf90e7627884a2872f0b041648076872b05dc206438f82a60be20dfc1bf214d0e3633991a50e450c4e06181cb2d9d04fe189813e86df0dbc2f9438ba14a18bc31183b2870f0d44203801d02390e0629782fa86ff1584479437da95e35d43e2825f05aa046c4c0821329820462154c2d3055200521bdc5d90d26133c74643778d4e201a1bace8d025d0dc604c8165078600b409b418b89b212bc0c5436f9b323a320b6c16d031d0bd60918809022905b619a800f10d205b49fe846b2bb21e5c1d688cd102e04520b6c16d001e036a0b6c80510d21ff40b6800f29ee1c0401a8015269215ac2ce854b18ba4fdc58087970f2a0bd41ce838301ca205c5cd8db702290d8e0c792c2869f336401a434b8dfa0c0465a8a6f002904162c185df09be282c4b28105227a19d21a1c749262e544219ac0990667084446441b58d3a17640da432d8bb24a0c6c7432ba08e04741db8136864b1f0c486431d84ca243218cc7c504be0ec20a8c15100290b5e5aa832b127507c60f882c90e7d001e3be831904a2001c16b42998dc60a6207ec79f01f9024e45b80928387077c0e14067943e019a18bc3db0c090c0637d8b1e803719a400d42fd8cd21542050c68d01410bee34280a085f31a2405042f7ac4a02820bcc179014105be0b780a085e31ae405042e18d76028216ec681014105ae0b580a082e305c4050417782ee0282169c70901410b3e37c80a0859b1bd405042cb8de60282164c6b701410b0635a80a0857f1acc05042af8a9a0282154c70501410a8e2a780a0853b151c05042998bbe1dca14bc44f0c8103f600580fc852717644b34291a5f612b2004c69d00110a3e32982a883871b940e14287878a2072098c5dd026109be4068e5e829f17640a740e38aca038a0c2c1850a4503e623e80f884db0f6c1b8402b80561d42014c0290e0d09ae43d95a884c31f0c17c424b8f960b0211ec3d9069d08e6321837e846b1a4c65642238fa224520a8c63f02a1087e3f6811c842b013c32c80310429086e431802c842b097c027821a84230f1c10841f3809e1f2c0f94211a09207541d683d3170e08541088df7177e013c14e821b8f9634d40f987ab0e2d08560ea904904be0a72108c29d03aa0f1c1e98b87021e41241d68d34841f1a3c050420784ae0ea2101c463074907deb3080a083e7097c66982a726a23dca0f0cb4110f6096c08983df074d077635289e08007000c68a41d5800614520e6c0030b8d072e001867a838b000c34c409b8006026a0dfc00304d9042e001810a8367000c33340258006009203fc00300fd06c6001919e835f000c52241ab800625aa0d4c0030b81042600181088087000c02141a5800615f20cdc0032e8503a600180e8832f000c86b418380065aa20b4c0032dc10596001956682b7000cac741598006539a0abc0031a8504f600183f0826f000c5db412f800630fa095c00315fd048e0018c4c8243000c1f7411d80062f9208ac00318a1041e001891081a7000c46040c58006302a061c003185102f60018662814b000c60d409980062f3a041c003173902060018c4680f3000c3ed407580061f5a02fc00318ad00fe001800f122100862eb86a511ca3ac45538aa103d207847a08da11a0e355c2fa861f229636a445382d6801f000c3ee888111da003c05088591212030c02f8021007e4e7436d8083013e2bfc61f8c471852)))) (q (q (q (ReplayFast.packedGroup 6 0x2043a0812b0682093406185df0dc605cc0478083015a320c7c78aa708a2114c4e28da1247e51342468fb4805b2204095842105c5008e00b88c902d20ffc0f38719013204ac06985eb016e1db4016811d03060fe41a880b10e720b9c09b84391e5a27443e28221004603840bd812303621d8c182865113d6124c20e40e18256061c058402d816e1db4464812b01320ffc0b4888105c6101c0f380d3000a030c0168137044e2254402817b101a215c12687fb0586019c0de920523921af40628795047e0384307864f09ae020c4cd8ef281c303343008e6508822714173402d9192034c0f3812b01320ffc0b4888105c6101c05b800501861c642f589e702f6048c0d88c830f220c145538aa9154208844f58ab3138a29e44f98bd3005a020ca2680c70dc6177c9a08fc5114e212c24783e8818f086c06940058c6e0c040028bed03360ec400a8e2f027902de46483ff013204ac0408741016e030c063811d03060d4414b82e70bc2274473f91450de1031e46483ff025602640b4888105c6031c05b80c301021d0420381e701a617ac12686e30bbe05cc0768137044e22541239745104206e4350836904fe06844ad8ab51576271473f89bb126639948a2835701c20a1c18f40ed9192030c06981e7025602640b4888105c6101c063824d0bbe1b8c1c280810e8209c419380ec82e7101c1ff86910d7a23940d58827058e2a9c5508831109e21443ff89bb1a0e27cc29783570a8a23d2076c2711192030c06981e7025602640b4888105c6101c063824d0bbe1b8c1c280810e8203b40418173015a031426a84d31d72380c632881f04d505ce6418f8f154e11047968cc50e361d8a056c5cd049a2014056809708c6071c662860f097a130417e938302e6032a056c7d10b9a2014a45882304e2220442d801506861fec0bf859f06d21cfc4da81a103b6421c05640ed81a6079c464812b013205a444082e3080e031c12680810e82023c062802f100a3f2c64184b502fe0efc553402f81a600bc231810f03de531c30081d100ce227439f402f90b600bc00a87fb068647240764343858610fa047c5cd0fa2013c047828f2076541a0dcc8e51b1a2a9c0dc8aa0864f193c3258da30106031440f84d51d723194701826b90a2104a126c2bf0499031e464808102d2079c38c80990256034c2f5817b0246000c06384b50f220c1466380b3044227ac5368ab3068612a2126c49703ea0edc22c40b791920204095809907fe05a444082e3080e079c0698637016e2fb41268137112a20140bd885b143e5744135424d825622041718407049a020438c85eb064e020c1a0817b0246000c25a8791060a032466380b304422acc299845a868318dc5f6885b005e21ecad080150c5a1674668424d8c6e0afc165847b16820bec2598a0c816f0ffc095811d03060fe41a883e101621ce414b82e70872093405b89d10452383c07b84f70bca14fc19789b7068236c44f58d3b11c62184410825c89ef18dc23942e386a601ac22489eb156623d46d888f308722f4c3c2830f044e08a417143ab859e0eaa27ac1bb0ce5079e06d88c9025e041c0558697013204ac06985eb1102003c0bd81b1070e1cec9f58aad0bce17944998169166236341138229044214fc19789b712ae079c05644ef8f2e35f2254c7771f110efe7968e270eca1d8c13f8221095214fc1df89ba86233e244968ab306225a221b4c82306d10bc615f82fa85170bc4412828a89db11949b78b0a805f216c01744d18596134417d43df84be2d7c1ef88ac89bf1f2c01e8469069d0f5637e8f1a86db48143ca4347892e00f2169c34706d9086e15f84970435051615f85cd1492039c0a28857225a06f428993fd04ca3f2c30681670029051615f80e707aa05dc0bc88630e61039e3e1864b0b9a2924169860f00a2051418e80e689b70a8c40144d79472341c2ef86e31f8a355c5f788a70065133e16d822914a21af492480cd0e361da2169c7c30b9a0b4a266c0e70c1d06f642b85cd0f8606f2263c0ab0d3a32842b980c516b2030a262c1b1070e26c2218c4310452492a261c31f01e6359c90a402187fe04bc0e58021018512fe8a6876889772d041da438786a60e1a19ecf2d1e821da419e85f488671ab443840dd88661abc06e92f4896b10c4114879083eb05c47e581f489670b2c31f85cd0e7e204417c43f9823a0ffc095818307f100b612f821b005a3bbc57e4213842605e2256c2fb05460eba240c2cb22cd0cf6357802a811b17942f3836b069a0ff419e808c889b0294021961687ef18fc1fb42d38c9614b214dc29b0f9613ac169857487e30aa41f8429b98e60a6c01e8e0519f60a8c10743f187e21132225c7cb1aed109e1818eab25f11066240876287ef2fb40a8439d8bb23f321c6c229084e2dea1bdc64301050cf636883f6820b1a4c2f985f50d9e186493793fb193e46fc2808104833312bc015832f067a10640cc844a86eb0ac4181436f884a0c4e20788c4841b1e6c61c41818bb2342c0c040bb825e029434985d903d20dec1ba836f071a033452a84a5008614bc4fb839d0f8613ac5908e4102a60832026c12f0256030c0e5831324264ad46d180bb156a2acc7a08da114ea41648d693a30fd21364105804c8957289c060418193ee17d40c08b208947354457344a18f2e35f40e6449f830623ca198c4af0056) (ReplayFast.packedGroup 6 0x59403580ab078604dc0ea83c50106324c08a88170796034c0d48353190a2a9c4e28f2d02d2193c0738aa113b6030c2ef876d02ae04ac4dd923f098a1d1443484b9240a2c944018557055a15dc168406b866602640358ab3012a0f0c09b81d500b20f140418c9301861db40ab800502ca0ffc224807b1dd2034c9a086cd039620c41b682f0812b0ccc04c8095023a0d4402c80cf07fe02ac002811502d2034c0f38817195e32145988137154e2a8455680cd138a27444998b7f0442035c20380ed0186177c26289bb10d2137c07a874501aa240c2208a8d0906383c2bf8339020103b619980d7080e02640028115195e04dc0f380d3012a033c1ff80591a4a0f5431b86fd06020d2ca48862d02221e0c3c481210459035e1998095023a02640028115190a2a9c4e28b7f195e04dc40b80d306a2033c1ff80ab00b253ac06b81a90eaa264c081866d1375035e19980cf07fe02ac0028115102e025408e94eb02c202646428aa7138a2ab44998e0b031205a42148aa113b6057c221838d13a23cb41a88b31195e079c38c80590eda0a444c1899503d6094c094839081ab1cb413d40958666001408a8099190a2a844ed8aa700b21db46578157026e205c06783ff015604ac06a80c30bbe131491f886909721284650920508622c944018557199a0ab41ef840706a60b4404a89ba81ab0ccc06783ff0ae60162067c00511da005a02cc0d3000a017c09f833500b20ccc08e83510102001408a80ab019e030c2ef87411eb9033e09f833500b20ccc08e83510102001408a81690256075405581e71a4a1d0440b8c8501ee2a9c55489d11cfe492c4dd8eeb1c1e08842f385e5107a0dac186409b906620249d192d51f160ae202cc13f066a02ac0028333022a020404d80c30bbe035c06a83ad07860f1409b808300b2033c2034059800a119427683a500b2043c43740d58666020400281150f32035406b40dda54e016206bc13f01560ccc04d80c30bbe020419a800502460e1c00e90ab02b1035609f80ab0666026c06185df0102001408a816902560cd406a84650e82205c6578c852af2189c09b8aa7139e29b427689bb249601641ab883103f903561998005022a020404d813f0156030c2ef8407066a033e1a9805a81370ccc0408005022a05a409f83350156033c05285a7154e27140a286fd01aa12ec04d40d58dfa1e8c0628b41010637a41c3817507ed026e0028333027e0cd405580cf014a169c5548a791dd6020408a81690256035c17a8123070e007404d81091066403430580dd080e0adc06a83fc81af04fc0a286fd06660cd405580cf014a169c5538e7f138a02040b480d7080e4d24418886f26ea046c11f877b0efe22d42658de906f618c206bc1450e320014199813f066a02ac06780a50b4e2ab44998aa113b62a9c4e2869d010204540b4812b06a64354076815f065a37a406a874d01060f740f0898502ce04da067c333027e0cd406783c3078a04dc0df8082819f0ccc0408005022a05a4095813f066a02ac0a2817d0dfa101c853806b010627ac0b982f50246026c0ac81090e9220cc15b8aa9019e035c53c83f482e71bf431b862d1a4a046c002817510de0054481857f0b3a110420085571649059e19f8190828b001406d413f800a005a09ec2cb03ed03b61a9875681cf0b6c11486bd06f207b43b5408f84fa03ca036cf9311c21a74609402f858e0e5a013c497076e0052002c00503aa00bc3b6802701320dc41e183c51062215c42f8863026e055c041817b07fe2bf4231943d080d009e00281d5004e00be0178909005e0cd400780ab000a07540698f5104220f0c0368387026e0f145538083037e497c061402f800a03b404c83b501da026400283c3026e039c061808107fe04ac083871903aa034c2f5808f018a1e740178123080a0c14536402f81da020407380c3000a07540838099078604dc069808f018a13543ce87410c9e05a41ff8385027a101c12685df0dc605cc269802f100a320c1b38f8f154e29b42288453247e09446c0413d8e82193c224835300d601ec9cf8a6d0d9a1bb437582bf05e207e48e482a303f61332076c0ed20dd023e32780890fa20a3c35f808e81db0f1c00240e7800a075408380e7090a0262073c107000a11fc0ea40e18d2e304a063c863293102de40088f08163046c10140ad8c8628dc4238472814f34ec53a88e10fd21a441c040898b9a0222016c69100470b2c1db82fb141a0a8c31a811b2cbe0462010c021014900461708076800b001448481e6800b00b444080230f2e23241ff81e7013204ac069816905c6101c0538005015a030c09b82270f6e031432581450dc602c40bd81b119062a9c5508f2d138a341c4f987691cca172400840b18b9a192c5248857225a4ff416181bd04ca35b435e8fcb01ce18340b340a782560ffc08e818306a20384173817b036226ec6418ec11f1e34ec30a80c30c6e029a056c8c902560264440816905c6101c0f380d313ce0014063817b0186320c3718aa11a0e23c441884ee805b2324040802307fe0264095802d023a0d440c180b108721dc43af958d11e500b60f380d31192008c040879d018a192c3cf83ff013200b40b480ad02f6048c00180b31906331c5538aa1155a3cb44e28d071266133c5e988f126ce162c09f835506e502b60b4809907fe04dc325802d080e)) (q (ReplayFast.packedGroup 6 0x2ad49618e6b07f635bc1b48315063d001e01c85d7024e09c43a08385038203143ce84d50866368c10486ed000e0d7c0fc81d1029229b2003c7411312001c09c41d182561e743a081d11b3a07e2104d0092021080e01c806b014a07dc38c8407083602043a083ff0c220784321811d02160cb416581fb018a1e741f081fd04061a440d789a1109e2a842d889db03763dc2101c64309a107f601c811d080e106c80092ef15661a444ee82e883f717343e88019009e14b424e843b1baa0bea0fbc039080e00fc0fac03907fe05ec001943c82e300e40b880a483d700e4052978f018905c66f380c482cb00e41ff8123000611e2095c039025502e641880b88073059401c970d119105960b288c9118a00e43d6817082cb05946b581ea82cb00e40b280d5227107c6625856083db0d6c4cc41eb918a00e43d98b8c82cb232446280390f3605920b8c3d3173505a60b4840d081605c4b9041e7a54e00d2083c1e32596122a017c107058e2b2416e8410804f009c083802e83b303d412c41ab9a261fa20bcc7c50596033424b88d510c63bd41d7417782ee1f0ca30823b2d7613940bc4011851607d40b485d308220fc41638010830f1ba422e88f4807306ac4628039030e23220d5c8c503ce076401c80e1039a08540d440dd803a11940d5886f01b9079e462803900bd076601c80da824b4e0c072405980b20492002c40f0009075e12b800482db01640b641d591ee00120e8c05905d5071e1258004838309b400240e581ca00120dfc93b000906e618b8004821b0434002402980b200a20d5c5d10009069e02c9178833f24e4002419da93a00120c8d4350009063e6ba8004831352bc0024169886e00120aac05912a1051e02c895482530164115411780b20f5a06fc05901bd041e21a8004820b08cc00240f5845e0012078c3d9000903861ed8004813f0f940024039813e242401c809f001e007405588ed031e03c442f80f50e2201ac07086db00da231408b88c915421e5c823815513e6197c33a8153099235b207ac0f1013e003c01c801d0f72045a078c09f001e00e400e8262804f0e5c013409f813e0af404f80f1208e2322017c1f5005e009e013800481e300e404f80ad01e103be40281bd031d009e0fa8026815b02b4002402f805e1042056c7c3018e118c2e8409f81de231404f80ac81df041c00280d704da098a056c491119102863e280ac804f0284013829d10f9033616582fa813f00141f2879706460d1201cc8c90072027c6fb83d0813f0014094803911920214b86824b02d10266289828880ef2ce45534039800a04a44648039208e0dbc01c82bd119200e40949047075a23143cb9465018e144c23688e68073232403b80f5119201dc01c8187118900e600284ff119201dc09480ab001e24240c788bf01de03845538aa115563d046d089f314b6098c3b6803902aa0e7404c8675013e26c424c90e7227a21e204fc12901560e7446480e102aa19d44a3904b071206dc5ee810517ad01de04f842500ee2424094409f800a04a403b8909049650ba03bc077084a01dc0948237038101de00281290626001402788c9075a1f44840823d0252092c0078223117e02ac80188c5154e3d040c48209019a01dc04f820c80ef001421e80770706051c087839f2e09027e00280590252034c05588bf073a03840079003154e3d04125818f118a06242f984a51ea24fac10480b51556296c73f8da1009e1f4411e8223024e05fc18b80df002a25642bf85c30a4e132c270809f129e1864b82831f184621241c941898f363052089c113000904a60948016830f0eec10f416790d60abc5644129919204a40b38107208e021406b80f58922231206bc0050f8a24e406b8fcb01e905f600280e52326052a094c8c9075a059c58281072e1a0c8409482bc82eb0b34157815e825300141d687c30b9a196428980c7063a239c0f7810f03ae11040a5873f01ca1a44272878b218220c45de8d2e8227425c16b82d51ec6044c69e812882e70df4002416784c6059c078416b8d9a07c2003ca71000d059e464816702d338b40b24167800a041c13681c082cb0f4c5cb4161859a115a0afc20f05f606748114159800a0f6412f8d75192653040298257023104ce024813323aa1e9a0abc25d08120dfa076c0ed11c1052669d91e281c31a740704145888a00120a1c3e7028601dcb1382c505ee00520a1c3e702d60a540b7413f8156041a094c00512762d541328d0d01ca577a090c8570f8a0f02065c7c510ae1e2c65b8e2f1dea52ac1548cfb05ee18bc0ec80cb05f2050c39a819e821300e414d40f78486001207ac0050b9a19641f2804f210214b42bc882c81db1a7412a40d7800a17343e1865907ca013c00c943504c2139406b80e50291039e120834910ae1ff4709912c81af218ca44801480831f0c8968265018e4304272804101aa0b3c17b81bd05f2032c0d38fca81ab001412f83d90649034e1f18004819f111c9e2409989462b8a04ac461012a12cc1648fca812b18fc5f6847b08e6216c27384e3052a0462048cbd30a1901ee2c9830f0b6101ae45f800480b30d94002c00500b21db4199809902d2045404a83ad03aa0f0c1e281370106324c061806b082e3dcc1ff84410336034c40b8c851f1e2a840e586e31a0e0afc47983b7012101ae1998407000a01641998099012a) (ReplayFast.packedGroup 6 0x1fc04a844f0492217413e825d063e028c07d971a812b04ac3a0879f0bb21a7403f8433079e091cba2809510ba09f412e827f063e25c450b80a30dd22ad455989bb1a7627dc5908093017e05540058f350a71025609597450e82114c2cd831f06062a9c556827d14123d0473f89bb085e078c06c81951e0602fc07e815480ff488c4278ab5156639fc4fb847d0ef100b609584530d3a17642cd831f154e2a841b48f4113e603642fc80e30ce5004601c802300220064003808100d600e4095827101061d041ff80a50bb21a74016807f023a02140c180950dd21b9c42e80a710a234bc479882310422ad4343827e814f04ac34e885d0bb20c0c18f8369029a4ee204ac69d0bb236a40458ab51566208c7a089bb1a764c3c1ad8e6b005644ea03fc63f01e22fb4b6c8150805b00e4052869d0bb21d04062804302e207ac3ce913b2ee2208c4108f4104022a9c7358028804700e400887190c22001c040874107fe0b2c01380eb024605ec00184410306114c22880a714da2acc7c485b10b1e25bc6af879f047e04dc07883a2802300e409780110d2e01fc1ff4011807200640418011026e0f3c1ff8081048e5d143cf812f000e0fcc01f8039025602043a083ff024605ec001802308a6032436f8d2f03260c44354842a804700e41ff800302f6048c040874100461cec0b28aa715521b747968a79063e3b8c3f489fb1a25008e09586ab0d520a0413e89af063e1b741884011807204bc1ff8095007209c400c8083025e07a40408741110200440428183007e00e409583ff0102048c0bd800313e24d9c6978193085a2acc55d86a9050229d449989b90fd6122418482e4802300e40038019010604bc0f480810e820ffc44080f101625b6400a82a90022029401f86a5024605ec001873b02ca512c69780a715521b7c2288a55156629e439487e90ab21f3a008c039000e02043a083ff00225394091817b00060314053879d14da2acc7764019807202041ff8023003204dc3cf9745048e01ac0528125005a047405488310006213c095869d0bb21d0421981390dd20c0c18f827d1cd605363438aa6827336a40da8ab2824b00e4011800701021d041ff8461030603aa00cc12b0072008c093800701021d041ff827100d60784052811d030603ac09c86e90dce049400c87e302462acc9b34125807202943a080c500861e741f08303063e263c09295c327710496095882306d239ac2178aa7065a3cb41ad812919b9006604f806b0c8617343e88019009e067c296810d09c63f2c21d8125029904e60958039014a078408e81271b521f8c55940eb807202041658027024605ec00180e9a6ce029c55940958d2e01fe369803f02c9008e01c812f07fe020401181370f3e01ac052803f0d4a048c001816504de02a436681a5239a0472011c039025e0ffc0408023030601ac052803f0d4a05ec0018d2e804700e4097806b16ee029401f80c502f6012a003c039025602043a083ff080e112400381370f3e5d14123807f0106008c06180950dc64d04a0a92ef156a2aec41086a11cfe070c13e9145063d025601c8023000e04dc09c806b0149008e01c8007026e01fc04183cf07fe020412381f70e32101c224841b0c22008c08e80e901d6273c4e88d3b13ba27b455a89a11ee2033c33687a6804700e4095807f01060ffc0408007026e5d143cf84070892106c3a0806b014a10cc011869d1b1e06bc9778aad109e1ba4499850c804700e4040840703ea07dc003813700fe01ac3088083079e0ffc123879f0e32112420d8741012a010c0a4880500461a440d7816f25dd0526ae192c280ff00e4003813703ee1c6420383ff024e01fc01680c300d602943f38139825600e406185d701021e7c3a083ff0866091c20381f50fba04e40d792ef1342213c3768aa715522a8414f8197149a28841b0848d004a14ec257849a827300e409580810f3e1d041ff84330186091cba286af04fa04e405ec6ed0dd60c7a03fc039010204dc12384490836047419580e90152273c4e8884f13ba27b410b8f70805b038411c40078072101c040874107fe01ac0528007010600b408e807f0cca030a03fc039000e00b4042811d080e07d4040806b010601fc0fb871907fe112420d8611059607f405e80c50f3a0f840a48691035e05be5a8884f03be16c20a4c2cb019a0be45068e050c6902f601c85cd09661f440e7402d80720204035800700fe02940fb840703ea00b406181390d9a05bc0218053017a5a0407883b705f60be4151881114fa52340a487ab002905be01c85cd0fa205bc0e7c691072e06bc41383491ca905be07883b705f60be41518a7d0292005412d83a6829303c40e7820705ed04e601c812b018602043a083ff202250549778ab5104620843578da1032e09748d6836106be0eca016c03901e2001c035808100fe07dc38c840703ea0ffc308809500a6075c01681390d220e5c0d78827020a0d24418884f10a20a841f385b104b6173c0d684748273025416580cd00460be4151816f1f9500b601c81f7010201ac03f840703ea02541ff941525de2014016407f807202941ff840708361d04196869d0bb2363c1b0835f035e4bbc553884f10a21ba47a082450049001e01c812b00d602940fb83ff080e112420d80810e82080c06185d7000e042c0e2807f032e2a8437686eb13be))) (q (q (ReplayFast.packedGroup 6 0x30c2eb801f0086008408e818300aa1f7442b8027009a101c09b832b00fa0ab43fe880529d65054a1e81bb0dd60c54019407d8072101c20d810b023a2be41fd833713be27742378ab31ab9015601c8183023a02942eb83ff024605ec0d880630d5a1abc02a8ac1154e2a847a089bb1a0e17dc1ae804b12ae037a02ac0390256047405285d704fe09744ad804b156a2acc7a0930f01be17da026c039023a02ac06183ff00061db444087dd004e101c085841b009a2014a7592c3282a50f40dd8aa10dd600cc4ed831507f5013600188570f8a04841698160804300e40958019018601ac052801f018a010c2eb8127027e0084091817b0362001c09b87b707de01a492284330d161abc65880b501be2aa44ae8ac10505008600180e10156215c4f3802702ea0154473809d021e07bc0dc83cd074e3f2c13283e701c9007e01c806b014a006406185d70156049c09f83ff0006035c077801f023a060c01081230362008c0268063807204ac0d88123014a175c39d8d2f01162a9c426884b0dda068a026c0390656047409b85cd00061f0c03580a50186175c05587190d221ab4357804d0be2125c25284af030a13a42728015060e018c03e8ab5156634ec987855315820cf203ec0390256060c08e83ff1aba312c025830304ba00049418ac080c7086428c96bb015d013601c812b0306047406180a50d5a1abc01687630ed209d41128279014e09744c1804b156a2aec4e88933083e0e62025c03907fe07c424f402d8072060c06183ff14be29a46838933093e3574625833b109a029c18f4023807206c4203810b25060d8a010c0390006035c32c85cd01560ffc01381bd080e3f2c0b59414803f00e400187c30cb20384056831d018e101c0f7817d287a13949c94019807204ac09f80ab07fe01ac05280030f7211840508643018a010c08e8183065604dc23d84730f6e132c27984f10222211c877828d0f0e0064091817b03623ff42198a6714d232c453089331552349c19d8e6b0e7622dc13f869100020334297897a8033000c43180ab004e0a54a3c84710275004601c80a5025e1a941ff80c303963a7c010400f807204ac03580a5023a0ef402481310f6e175c440840702161154b3c93a1139e274c2b38a611a16284c51181e515a1001e00180f11609000e0018909000d002e01c81cb023e04ba003c0390256000c055812f0d2e020400781230e9205ec44088e1154e2aa45558f4114f2296c3da806b014a1764025800b023a001c061892727f61a1c7934007807204ac00c800b023a000c007817b010204bc03580a5009602ac2ec81230d2e23845548a790f6a2a9c73f8f2d1542220430880110daa001c09b879f2f2e4b541ba8ee2803300e4095800b023a000c007817b010204bc03580a5009602ac2ec869711c22aac52d8aa71e82048c3a48881010607a402b86870955001e01c8003001e05ec040812f00d6029402580c50fa2220405581230016047430880110d9a001c323809f009e0e2c00f80f5247a0aac086889f196a46ca008c12b0e920fac1ae835b0bb21a5c4708aa914f21ed45558a5b154227cc5538e7f149e053c29a836b140e17a426e8849049e1e02005c0390006003c0bd8081025e01ac052804b018a048c3a4801d080e002c06980c30396069a005c0390256000c007817b010204bc03580a5009602ac2ec81230d2e23845548a790f6a2aac52d8aa71e821d24440808303d20ddc02b894f018201f4511884905b1001e01c812b023a020434b88e1155229e43da8aa113e6276c3a484070216071420d844329d60fec0ae82b3056e0ad40464003807204ac1ff80810e82001c1f980110186000c2ef86e300d6029434e81650fba006409b879f2e8a091c219807f00162ad45598da11a7627dc9dc8e6b164219cc1b48063063e28840db853909b21892005c12b00721a7406186e30bbe02046d48c4b26820684181859b13f62a9c550819713e62c8433980bf0a72002c0aa4019825600e4035801101860ffc00186e3014a1a740b2803f010239bc06285cd000e0fcc3a087d100321c7c7e280b7082a10b42178ab51566201441082831b42065c4fb948b12ee2c840a980bf081a058c0d681f3038211da00cc0390022030c1ff80030dc601ac052869d02ca1f742ef800707e602043a08831109e214400c8083103e0a640c58285053e3ed44bb8a210ede06042198ab30a724d0444688230059006601c801101860ffc00186e3010201ac052869d1cde03140b2803f000e02240cf8fcb0685000e01c80110186001c1f980810e820ffc03580a50032048c0bd8003004604dc3cf9745048e10cc02681650dda1bac051831e809b04ac35780a7050226bc05e8310804700e404083ff002201ac0038019024605ec0018023018602942eb8741009a020c40f8da30146025418f40a3807202942eb8da302f6048c3a089fb0146029c39d8aa715523d0453c81ab1ca5029e09586ad0d5e09f2051c03902f6048c3a08ac1085a2aa455080b314f2341c16f87e91f1253b425f4095860e11440b080e8809b00e4040800700d600640bd8011018602941ff8003280e031409180230112196416681fa804700e406180a50bae1d040264019804e00fa008c0390256001c1f980810e820ffc30880190106008c00881370f3e5d1412383cf00d602942ec869d0866) (ReplayFast.packedGroup 6 0x1a741f588e1277a2a9c55484af1e5a3d046d08e7f0616336c7228ae519f208040688024801f000c01c80070256056c055800b0026030c2ef800f0e3203c413884ff01021d0440b805f070a049c06e806b009e196420380ed014a00c420d814900b62aa45508aad002a55e425784b706c20d7c77589f3075224cc2bf833113b2017408b81988027003c078815108da004a007c46b0339002e00180da800f000c01c81148007003c48480390256002c08e800700d602941ff81830006030c4418901156603fc3f140038072002c0c183ff00d60294003869d0006007c4708d2f154e20c488c8f410031007e01c812b0006002c0c183ff001e047403580a5000e1a743b68881100a05ec40688231042215c95c801f00861b9c374913b145a3d046838c8f13e62a9c47989a111ca39ac0198407082a0974183806712e21fec206852f0a4a024c14680851f7d007e01c81390149003e01c812b0016047403580a5000e1a74001876d025e00fc0bd81b111c2007c4448aa715420ffc6d089f3001e030c0e5810300e201bc02391ac801f00e4003806b007e05ec005811d025e22241ff801f018a24dc001400b807201ac003800f0016010c052869d00ee238200fc039014a04bc0368d870469002e0078007003e00e4061800301aa1f0c03580a50d3a23845538aa115563d046d08d0714b6394c252800b0b9a24240c28d1907fd002e0358003001600440708098803f00e400180d50f86001c0359103031a13ac0418e4101761b340d98dd70231003e01c806b014a001c34e80030eda22040bd880d02da279c01f83ff026e03bc06280430042007c0074021807204ac3db806b02f600fc38c8821014a001c34e888101060f3c024913b052628cc1b48a1315a9007e01c80e1037e0c6c0894019808644ea007c0c31ca6135c5164007807201ac05280ab07fe04fc00c8083003e030c2eb8007023a060c04280ff00420314021800f024605ec0d8806327421ab4357835d06b6009c09b802d00d1009e01c806b014a175c00182710f8a00ac014400f80720314061871901560ffc013804d001e04da010c0390256007c06180190106001c08e80ff010a02ac0c183ff00d6000c05285d7103e04fc3e180210082101c013812303624e841ae835b005601f40258561065e2ad42bd849521e100ae01c8183023a0ffc5538aa113a2368468383990c4202e424f402980720294560807d005200ac6d6804a80832a8cb3c4021807204fc2e680030f8620140bd80ef004e039a003c039003e030c0358019010604fc38c80a51102001c09b8021024605ec02080c500860fbc02487b700d21ab45338cb1142a2aa497b8ac1014e2892020c0390256008409180190106007c0038137079e02ac1ff806b014a030c2eb881f00aa12dc0298041154e2a845568f411a0e24cc96688f30676248a020c03900d602ac1ff80030032007c0618083014a175c40f813f000e04dc1e780210082101c2e687c300aa12940c284e9033613940bd88e3082a10341ca821280a700e409f8019003e001c2e680030f8601542528185099601ac05284af004206c40bd81230186175c055808307fe11440298aa715522a846d089bb14f2355c30d862111de03e410587ea80ab00e4095806b01560ffc00c801f0186020c05285d7103e001c09b83cf004201040d8817b02460e1402a807b00fa2a9c5568f4112664b3402b833b04b901f60958ac11cd608c412e407b807202942b088f3156a3cb47a089bb0ed217dc05a821d028d015601c8021036205ec00c801f000e04dc04180ab07fe01ac05280c30bae207c2288053154e2a847968f411aae1da4729831f044a029a029c0390256110403580ab07fe000c00c801f0186020c05285d7103e001c09b83cf00420104203817b02462b0447182310b3610542bf871d081a0e54179817704ce0052020c039025605ec09180a50bae0d8c224943d154e2aa45508aad10963d041778d0712664b3402b8156804300e400c8083027e007c0038137079e030c0358003014a009c0208407018a010c20d80490f6e04c401088051f964b0c0a4827302fe2a9c3a28f2d1e82079428c40218072031400188570ff60f2490283ab0041007e01c806b00060064041813f0e3202ac1ff80a50c221204062804300aa04740c1808500a604dc3db801f024605ec0348a5f14ce29a4683896d134a127c0998da8803f00e409b811d0006120406282cb0c22020c38c8027080e106c00f807a80a700e400c8055010a02ac0c1811d027e000c24080530c22020c38c83ff0f8a01f4091817b00f6101c0bc8691072e1cec697810506922a9c550884d054a274468387a7047e050203dc03901560ffca7587d5282a50f40dd807a80fb02ac001802708e2032a02ac039025601ac09f80030902010c06282cb0032020c38c80ab014a2204010812302f606c402a8137079e01243db80690866299c658896d142a2aa488d8ad115821a8a02ac0390006063c0c4817302360c640cd4021807204ac38c80ab07fe01ac052800313ce009c09b8407079e1edc20d8449003e4b0c0a48273154e2a8455688b3044a3d04683893309623574048401f82561edc1e7800310ae057c14e82af1102201441087fd02860be434888e510ba2a9c1b48a1115a9006601c813f01560ffc03580a500061db444081270032)) (q (ReplayFast.packedGroup 6 0x29e40138ccf1d5a12bc25b85331d2200044d58a2719aa0194449400d8022002c0038009002e00e409580130186177c00a81b100d6029434e873b277a2a9c5548aa11e5a3bac53c93c12ce2333c0ff800d07e6007466a811d056226aa006c011003e001c01c8017001a002400980c30bbe005420394ad026e071c01140198352006200ac009000e002c0018017003e00e4008812b001e06c44188837107201ac05285d90d3a1cec5538aa11e5a3d046d089f31bf2031400a8005023a0084061810306b60d7401384af0202000400d8024804f00e400893d7014900860068003039a04b406d40158016001c00f8009002e00e4008812b001e01ac05281b10d3a4ef4257873b154e3cb49e0880f1bf2031455089f31b42176441c883707d6080400980c3002a007408e82b106ba0404181801b8dc21eec0104015802e0034095801100720804203810b06c2071c1988225026d004e008800b0012000c00b800d0072001c03580a50d3a1cec5538f2d1bf2031401d80da802302ac00b400b801200e40914009801a000c0048017001600445468013097213e427480788027001c00680390006005c0048137002211040058465065604d420a846908ce21a4055820504d21ff420888d900350046001800d002e002c43481e68017000c0038039001a005c4348009026e101c00580790f1a490c5568933134604742b980452905002e0018039000e003c203801711da205c00481cd026e1f740059243083652b45548aad1dd624cc79089a30b56161c08e801101060f3c06784290eb9004600380390006003443494f7001204dc19f865901c2524c01a8701002a110427485a90a96121c25c8e4303b60e84072814a8013001c01c8009015601ac05285d90d3a00a400680030012137c0038039001202ac00f840700d602942ec869d11c22a9c4e88029000e00340018039001221a4263811d0f96112c01e878d0186025c11f834f01b6388c7ad81c901060eb40278659254500260018039000e04ac1ff801f04e21f7400880270056047403580a50bb21a749dc8aa715522a847968f411dd6341c4f98fd9030e00b406281a9008643b400984c30bf21d1c4c689fb083204a40308008805b00e400683ff0022007c03580a527722a846838027005604744448883025e0ca4061402b801a00e400f818904be01ac0188441014a2b6401b80c2804f00e4003812b00220ffc00f87dd080e01ac05285d90d3a4ee45538aa11a0e276c015811d021611540138a0f1fb2321c7fc8a4d030e3574079838f13523dc42018423057500ae0038039001a029407b80299e7a0312013c007145e0bb2008c003000e00e41ff801f04e2004406281a9004e01ac052804303ba04bc0148031030600ac697802d11e500ae00680070072077409781d9106200ac06182cb027a00bc256402b801a00e400381d903ba04bc0148031023a007c1388b5900561a4435686af1e5a12b402c86cd1f1d00c6006803903360622014c00d02ce0ee2013c003000e00e400881a9018a0ffc00f840700520474085806b014a010c0ee803110862104013941529d606ec2d8403188aa007c1388d2f190e00b635686af156a2acc7968d3b00b2238a013c003000e00e40078841108602940d4801f04e2175c22680270e8a1d1c79689d11b42040430f8e390dda109a014c00d0022063c0c481d3143a05640a24011801a00e41ff801f01ee047408480c3030600a40ec806b014a00b469788f30d222ad42568da10d9a129c0088082805b00340038039001e03dc1ff8183005201ac0528109018604741388843108200ac4e88da1002207cc0418085010e03fc7a181ed07310046006803901ee076403580a5021204743e583ff009e027c0168aa11556341c52d8da900221b3432c84ad05820e5c0b482a725125462016c039001a007c70f88e1025e1a441a3402b8256001c5538ab51cd62b0417f8f6d011d00a60038039001a000c07b8109018604743e5801f080e042c921841b287a50545538aa11062072c4e889db1e860fec04182ad009e027c0cf880309b6328c3fe8191053a03940ea882e804f001c0958aa7156a3db413b401f902e001a007c76d001b000c0958039000e003c08e808102b6017c40b87410156007c1f9806b014a1a741f593bd11c20d741ad84af096e2a9c5548aa10736003473f8eeb14f20c2c4f989af144220f401280210a7220cc305809a80431a742ec84f52909007e0018039000e04ac0ad80ab102e017c007811d0102101c08592430836110ca75805b154e2aa455095791e5a39fc77589db19b620f41fd81ff0699005e0018016801f000c01c805f01021d040ad80ab001e006603580138072001c052804317d5003e00180390256001c0ad80ab01021d0440b805f001e04dc19f80130186177c00c8083079e01ac052869d11c201cc5538aa9155a3cb47a08da11cfe0c2c499810715ca33e422f40198006001c095803902b602ac00980c30bbe003c09b80810e82205c02f80dd080e490c20d814900b62a9c5548aa12af20d841af8f2d1dd627cc7278f210aba01ac19880a48027000c01c8007001e04dc005807502b602ac0408741102e017c069863f00a201ac052869d11c24ef455484a51dd60fb4296400f8006001c01c815b015602043a0881700be002c00980c30bbe003c041806b014a) (q (ReplayFast.packedGroup 1 0x60018017001200e4005800f0256001c00f80110026030c00a81b109fe0034002811d00d6029434e83eb0e760d641ad835d154e2aa47a08da11dd6) (ReplayFast.packedGroup 0 0x180390022002400081b10031))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475951 : (runProg 6 (evenMask 217) (s2475951,get4 s2475951 0) p2475951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h50 h58 h59 h61 h62 h122 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475951 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z2751 u113 113) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z800 1),Z3633,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1453 u61 61),Z4104,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2156⟩,⟨⟨(R u7 Z295 7),Z2859,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z975,Z3826,Z975,Z975⟩,(R u32 Z1604 32),Z2311⟩,⟨⟨Z490,Z3257,Z490,Z490⟩,⟨(R u70 Z1102 70),Z3934,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1800,Z2416⟩,⟨⟨(R u6 Z635 6),Z3469,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u122 Z1314 122),Z4013,(R u122 Z1314 122),(R u122 Z1314 122)⟩,(R u7 Z1962 7),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u62 (R u50 Z2770 50) 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u50 Z854 50),Z3670,(R u50 Z854 50),(R u50 Z854 50)⟩,⟨(R u62 Z1488 62),Z4124,(R u62 Z1488 62),(R u62 Z1488 62)⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z2896 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z998,Z3873,Z998,Z998⟩,(R u65 Z1679 65),(R u62 Z2339 62)⟩,⟨⟨Z524,Z3321,Z524,Z524⟩,⟨(R u71 Z1144 71),Z3952,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1843,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3512,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1365,Z4032,Z1365,Z1365⟩,(R u71 Z2000 71),Z2652⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2814,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z900,Z3722,Z900,Z900⟩,⟨Z1534,Z4146,Z1534,Z1534⟩,Z2255⟩,⟨⟨(R u1 Z386 1),(R (R u122 (R Z2998 u114 114) 122) u126 126),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1034,Z3897,Z1034,Z1034⟩,Z1730,(R Z2376 u126 126)⟩,⟨⟨Z564,Z3375,Z564,Z564⟩,⟨Z1186,Z3972,Z1186,Z1186⟩,Z1881,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u7 Z706 7),Z3563,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1385,Z4052,Z1385,Z1385⟩,Z2042,Z2678⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2838,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z935,Z3776,Z935,Z935⟩,Z1571,Z2272⟩,⟨⟨Z443,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z443,Z443⟩,⟨(R u6 Z1067 6),Z3916,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1773,Z2393⟩,⟨⟨Z599,Z3425,Z599,Z599⟩,⟨(R u57 Z1235 57),Z3993,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1921 6),(R u50 Z2560 50)⟩,⟨⟨(R u32 Z749 32),Z3596,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨Z1410,Z4072,Z1410,Z1410⟩,(R u57 Z2078 57),Z2706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u62 Z2755 62),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z808 1),Z3645,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1468,Z4109,Z1468,Z1468⟩,Z2161⟩,⟨⟨(R u71 Z301 71),Z2875,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z979,Z3830,Z979,Z979⟩,(R (R u32 Z1612 32) u64 64),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z501,(R u128 Z3298 128),Z501,Z501⟩,⟨(R u7 Z1113 7),Z3940,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1823 u44 44),Z2421⟩,⟨⟨(R u6 Z644 6),Z3477,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1325,Z4017,Z1325,Z1325⟩,(R u7 Z1971 7),Z2639⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2800 u114 114) u126 126),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u50 Z863 50),Z3696,(R u50 Z863 50),(R u50 Z863 50)⟩,⟨(R u32 Z1493 32),Z4129,(R u32 Z1493 32),(R u32 Z1493 32)⟩,Z2203⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 Z2902 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1002,Z3877,Z1002,Z1002⟩,(R u50 Z1696 50),(R u62 Z2343 62)⟩,⟨⟨Z528,Z3328,Z528,Z528⟩,⟨(R u71 Z1152 71),Z3958,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1849,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u70 Z679 70),Z3519,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1373 u123 123),Z4037,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2005,Z2656⟩⟩,⟨⟨⟨Z161,Z2819,Z161,Z161⟩,⟨Z907,Z3739,Z907,Z907⟩,⟨(R u32 Z1538 32),Z4157,(R u32 Z1538 32),(R u32 Z1538 32)⟩,Z2259⟩,⟨⟨(R u65 Z405 65),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z3902,Z1041,Z1041⟩,(R Z1745 u114 114),(R Z2380 u126 126)⟩,⟨⟨Z575,Z3382,Z575,Z575⟩,⟨Z1202,Z3978,Z1202,Z1202⟩,Z1889,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z720 71),Z3569,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1389,Z4057,Z1389,Z1389⟩,Z2049,Z2682⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2843,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z945,Z3783,Z945,Z945⟩,Z1576,Z2276⟩,⟨⟨Z454,(R u62 (R (R Z3183 u58 58) u61 61) 62),Z454,Z454⟩,⟨(R u6 Z1074 6),Z3920,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1778,Z2398⟩,⟨⟨Z609,Z3434,Z609,Z609⟩,⟨Z1274,Z3997,Z1274,Z1274⟩,(R u70 Z1935 70),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u32 Z758 32),Z3614,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨Z1417,Z4078,Z1417,Z1417⟩,Z2086,(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u50 Z2760 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),Z3654,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4114,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2170⟩,⟨⟨(R u71 Z309 71),Z2882,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z983,Z3837,Z983,Z983⟩,(R u1 Z1647 1),Z2329⟩,⟨⟨Z507,(R u128 (R (R Z3313 u96 96) u126 126) 128),Z507,Z507⟩,⟨(R u7 Z1122 7),Z3944,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1829,Z2427⟩,⟨⟨(R u6 Z651 6),Z3495,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1343,Z4022,Z1343,Z1343⟩,(R u7 Z1977 7),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2806,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3710,Z876,Z876⟩,⟨(R u62 Z1499 62),Z4135,(R u62 Z1499 62),(R u62 Z1499 62)⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u1 Z370 1),Z2908,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1008,Z3881,Z1008,Z1008⟩,Z1704,Z2351⟩,⟨⟨(R Z551 u44 44),Z3337,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1158,Z3962,Z1158,Z1158⟩,Z1860,(R u128 Z2471 128)⟩,⟨⟨(R u7 Z691 7),Z3531,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1377,Z4042,Z1377,Z1377⟩,Z2022,(R u50 Z2660 50)⟩⟩,⟨⟨⟨Z188,Z2824,Z188,Z188⟩,⟨Z919,Z3757,Z919,Z919⟩,⟨(R u32 Z1543 32),Z4162,(R u32 Z1543 32),(R u32 Z1543 32)⟩,Z2263⟩,⟨⟨Z425,(R u128 (R u122 Z3090 122) 128),Z425,Z425⟩,⟨(R Z1051 u69 69),Z3906,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1751,Z2384⟩,⟨⟨Z579,Z3388,Z579,Z579⟩,⟨(R u57 Z1220 57),Z3982,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1900 u69 69),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z727 71),Z3575,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u32 Z1393 32),Z4062,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2060,Z2692⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2847,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z3789,Z951,Z951⟩,(R Z1582 u96 96),Z2289⟩,⟨⟨Z468,(R (R (R Z3232 u59 59) u61 61) u64 64),Z468,Z468⟩,⟨(R u70 Z1086 70),Z3924,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1786,Z2406⟩,⟨⟨Z616,Z3441,Z616,Z616⟩,⟨Z1283,Z4003,Z1283,Z1283⟩,(R u70 Z1944 70),Z2601⟩,⟨⟨Z778,Z3619,Z778,Z778⟩,⟨(R Z1427 u96 96),Z4082,(R Z1427 u96 96),(R Z1427 u96 96)⟩,Z2135,(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u50 Z2765 50),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z3663,Z845,Z845⟩,⟨(R u32 Z1483 32),Z4119,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2188⟩,⟨⟨(R u71 Z313 71),(R u128 Z2887 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z989,Z3854,Z989,Z989⟩,(R u1 Z1659 1),Z2333⟩,⟨⟨Z516,Z3317,Z516,Z516⟩,⟨(R u7 Z1129 7),Z3948,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1837,Z2435⟩,⟨⟨(R u70 Z664 70),Z3505,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1347 u59 59),Z4027,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1993 71),(R u50 Z2648 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2810,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z895 u114 114),Z3716,(R Z895 u114 114),(R Z895 u114 114)⟩,⟨(R (R Z1529 u96 96) u126 126),Z4141,(R (R Z1529 u96 96) u126 126),(R (R Z1529 u96 96) u126 126)⟩,Z2251⟩,⟨⟨(R u1 Z379 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1025 u5 5),Z3885,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1715,Z2360⟩,⟨⟨Z559,Z3352,Z559,Z559⟩,⟨(R u32 Z1172 32),Z3968,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R Z1875 u5 5),(R u128 Z2477 128)⟩,⟨⟨(R u7 Z700 7),Z3550,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u32 Z1381 32),Z4047,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2033,Z2664⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2834,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z928,Z3761,Z928,Z928⟩,Z1550,Z2267⟩,⟨⟨Z434,(R u122 Z3094 122),Z434,Z434⟩,⟨(R Z1056 u69 69),Z3910,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1760,Z2388⟩,⟨⟨Z586,Z3413,Z586,Z586⟩,⟨(R u57 Z1229 57),Z3986,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1909 6),(R u50 Z2548 50)⟩,⟨⟨Z735,Z3581,Z735,Z735⟩,⟨Z1403,Z4067,Z1403,Z1403⟩,(R u57 Z2070 57),(R Z2697 u114 114)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2854,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z964,Z3806,Z964,Z964⟩,(R u32 Z1589 32),(R Z2301 u61 61)⟩,⟨⟨Z478,(R (R Z3236 u59 59) u64 64),Z478,Z478⟩,⟨(R u70 Z1095 70),Z3930,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1796,Z2412⟩,⟨⟨Z625,Z3456,Z625,Z625⟩,⟨(R Z1294 u58 58),Z4007,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1950 70),(R Z2615 u59 59)⟩,⟨⟨(R Z791 u96 96),Z3625,(R Z791 u96 96),(R Z791 u96 96)⟩,⟨Z1439,Z4087,Z1439,Z1439⟩,(R Z2142 u58 58),Z2742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2752 u113 113) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z802 1),Z3641,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1454 u61 61),Z4105,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u122 Z2157 122)⟩,⟨⟨(R u7 Z296 7),Z2863,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z976,Z3827,Z976,Z976⟩,(R (R u32 Z1609 32) u64 64),Z2317⟩,⟨⟨Z493,(R (R Z3263 u123 123) u125 125),Z493,Z493⟩,⟨(R u70 Z1103 70),Z3937,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1805,Z2418⟩,⟨⟨(R u6 Z638 6),Z3470,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1316 u89 89),Z4014,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u7 Z1965 7),Z2626⟩⟩,⟨⟨⟨Z35,(R u62 (R u50 Z2771 50) 62),Z35,Z35⟩,⟨Z856,Z3689,Z856,Z856⟩,⟨(R u62 Z1490 62),Z4126,(R u62 Z1490 62),(R u62 Z1490 62)⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2898,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z999,Z3874,Z999,Z999⟩,(R (R Z1687 u105 105) u113 113),Z2340⟩,⟨⟨Z525,Z3323,Z525,Z525⟩,⟨(R u71 Z1146 71),Z3955,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1846,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z674 70),Z3514,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4033,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2002 71),Z2653⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2815,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,Z3724,Z902,Z902⟩,⟨(R u32 Z1535 32),Z4153,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2256⟩,⟨⟨Z391,Z3052,Z391,Z391⟩,⟨Z1035,Z3898,Z1035,Z1035⟩,(R Z1742 u114 114),Z2377⟩,⟨⟨Z566,Z3376,Z566,Z566⟩,⟨Z1190,Z3973,Z1190,Z1190⟩,Z1883,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z709,Z3564,Z709,Z709⟩,⟨(R u32 Z1386 32),Z4053,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2043,Z2679⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2839,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z937,Z3778,Z937,Z937⟩,Z1572,Z2273⟩,⟨⟨Z448,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z448,Z448⟩,⟨(R u6 Z1069 6),Z3917,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1774,Z2394⟩,⟨⟨(R Z601 u5 5),Z3427,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1237,Z3994,Z1237,Z1237⟩,(R u6 Z1923 6),(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u32 Z751 32),Z3610,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1411,Z4073,Z1411,Z1411⟩,(R u57 Z2080 57),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z809 1),Z3651,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4110,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u122 Z2162 122)⟩,⟨⟨(R u71 Z302 71),Z2878,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z980,Z3832,Z980,Z980⟩,(R (R u32 Z1613 32) u64 64),(R Z2326 u125 125)⟩,⟨⟨Z503,(R u128 Z3307 128),Z503,Z503⟩,⟨(R u7 Z1116 7),Z3941,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1824 u44 44),Z2422⟩,⟨⟨(R u6 Z647 6),Z3488,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1333,Z4018,Z1333,Z1333⟩,(R u7 Z1973 7),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2801 u114 114) u126 126),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z3706,Z866,Z866⟩,⟨(R u62 (R u32 Z1494 32) 62),Z4131,(R u62 (R u32 Z1494 32) 62),(R u62 (R u32 Z1494 32) 62)⟩,Z2214⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 Z2903 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1003,Z3878,Z1003,Z1003⟩,Z1698,(R u62 Z2345 62)⟩,⟨⟨Z529,Z3331,Z529,Z529⟩,⟨(R u71 Z1153 71),Z3959,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1850,(R u128 Z2464 128)⟩,⟨⟨Z682,Z3521,Z682,Z682⟩,⟨(R (R Z1374 u89 89) u123 123),Z4038,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2011,Z2657⟩⟩,⟨⟨⟨Z162,Z2820,Z162,Z162⟩,⟨Z911,Z3746,Z911,Z911⟩,⟨(R u32 Z1539 32),Z4158,(R u32 Z1539 32),(R u32 Z1539 32)⟩,Z2260⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1043,Z3903,Z1043,Z1043⟩,Z1746,(R Z2381 u126 126)⟩,⟨⟨Z576,Z3384,Z576,Z576⟩,⟨(R Z1210 u96 96),Z3979,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1890,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z721 71),Z3570,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1390,Z4058,Z1390,Z1390⟩,Z2051,Z2683⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2844,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z947,Z3784,Z947,Z947⟩,Z1578,Z2278⟩,⟨⟨Z459,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z459,Z459⟩,⟨(R u6 Z1076 6),Z3921,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1780,Z2399⟩,⟨⟨Z610,Z3436,Z610,Z610⟩,⟨Z1275,Z3998,Z1275,Z1275⟩,(R u70 Z1938 70),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z761,Z3615,Z761,Z761⟩,⟨Z1421,Z4079,Z1421,Z1421⟩,Z2117,(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 Z2761 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z3656,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4115,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2181⟩,⟨⟨(R u71 Z310 71),(R Z2883 u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z984,Z3839,Z984,Z984⟩,(R u1 Z1649 1),Z2330⟩,⟨⟨Z510,(R u128 (R (R Z3314 u96 96) u126 126) 128),Z510,Z510⟩,⟨(R u7 Z1124 7),Z3945,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1832,Z2430⟩,⟨⟨(R u6 Z653 6),Z3496,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1344 u59 59),Z4023,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1978 7),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2807,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3712,Z882,Z882⟩,⟨(R u62 Z1500 62),Z4136,(R u62 Z1500 62),(R u62 Z1500 62)⟩,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z373 1),(R u57 Z2926 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1013,Z3882,Z1013,Z1013⟩,(R u50 Z1705 50),Z2356⟩,⟨⟨(R Z552 u44 44),Z3339,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1163,Z3963,Z1163,Z1163⟩,Z1866,(R u128 Z2473 128)⟩,⟨⟨(R u7 Z694 7),Z3545,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1378,Z4043,Z1378,Z1378⟩,Z2023,(R u50 Z2661 50)⟩⟩,⟨⟨⟨Z189,Z2829,Z189,Z189⟩,⟨Z921,Z3758,Z921,Z921⟩,⟨(R u32 Z1544 32),Z4164,(R u32 Z1544 32),(R u32 Z1544 32)⟩,Z2264⟩,⟨⟨Z428,(R u128 (R u122 Z3091 122) 128),Z428,Z428⟩,⟨(R Z1053 u69 69),Z3907,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1752,Z2385⟩,⟨⟨Z580,Z3390,Z580,Z580⟩,⟨(R u57 Z1223 57),Z3983,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1901 u69 69),(R u50 Z2544 50)⟩,⟨⟨(R u71 Z729 71),Z3577,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u32 Z1394 32),Z4063,(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2061,Z2693⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2849,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z952,Z3801,Z952,Z952⟩,(R Z1583 u96 96),(R Z2297 u61 61)⟩,⟨⟨Z472,(R (R (R Z3233 u59 59) u61 61) u64 64),Z472,Z472⟩,⟨(R u70 Z1089 70),Z3927,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1789,Z2409⟩,⟨⟨Z618,Z3443,Z618,Z618⟩,⟨(R Z1291 u58 58),Z4004,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1946 70),Z2607⟩,⟨⟨(R Z786 u96 96),Z3620,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨Z1428,Z4084,Z1428,Z1428⟩,(R (R Z2138 u44 44) u58 58),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u50 Z2766 50),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z847,Z3665,Z847,Z847⟩,⟨(R u62 (R u32 Z1485 32) 62),Z4120,(R u62 (R u32 Z1485 32) 62),(R u62 (R u32 Z1485 32) 62)⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z2890 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z992,Z3861,Z992,Z992⟩,Z1661,Z2334⟩,⟨⟨Z519,Z3318,Z519,Z519⟩,⟨(R u7 Z1130 7),Z3949,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1838,Z2437⟩,⟨⟨(R u70 Z667 70),Z3508,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1348 u59 59),Z4028,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1994 71),(R u50 Z2649 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2811,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z896 u114 114),Z3718,(R Z896 u114 114),(R Z896 u114 114)⟩,⟨(R (R Z1530 u96 96) u126 126),Z4142,(R (R Z1530 u96 96) u126 126),(R (R Z1530 u96 96) u126 126)⟩,Z2252⟩,⟨⟨(R u1 Z382 1),(R u122 (R u121 Z2975 121) 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1027 u5 5),Z3886,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1720,Z2362⟩,⟨⟨Z560,Z3353,Z560,Z560⟩,⟨(R u32 Z1174 32),Z3969,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R Z1876 u5 5),(R u128 Z2480 128)⟩,⟨⟨(R u7 Z701 7),Z3553,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1382 32),Z4048,(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2034,Z2665⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2835,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z929,Z3762,Z929,Z929⟩,Z1552,Z2268⟩,⟨⟨Z437,(R u128 Z3095 128),Z437,Z437⟩,⟨Z1057,Z3911,Z1057,Z1057⟩,Z1763,Z2389⟩,⟨⟨Z587,Z3415,Z587,Z587⟩,⟨(R u57 Z1231 57),Z3987,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1912 6),(R u50 Z2551 50)⟩,⟨⟨Z739,Z3589,Z739,Z739⟩,⟨Z1404,Z4068,Z1404,Z1404⟩,(R u57 Z2072 57),(R Z2699 u114 114)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2855,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z972,Z3823,Z972,Z972⟩,(R u32 Z1590 32),(R Z2302 u61 61)⟩,⟨⟨Z480,(R u128 Z3245 128),Z480,Z480⟩,⟨(R u70 Z1097 70),Z3931,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1797,Z2413⟩,⟨⟨(R Z627 u69 69),Z3458,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1295 u58 58),Z4008,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),(R Z2616 u59 59)⟩,⟨⟨Z792,Z3627,Z792,Z792⟩,⟨(R Z1450 u61 61),Z4089,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2143 u44 44) u58 58),(R (R Z2747 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2753,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z804 1),Z3642,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1457,Z4107,Z1457,Z1457⟩,(R u122 Z2159 122)⟩,⟨⟨(R u7 Z297 7),Z2865,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z977,Z3828,Z977,Z977⟩,(R (R u32 Z1610 32) u64 64),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z495,(R u128 Z3295 128),Z495,Z495⟩,⟨Z1105,Z3938,Z1105,Z1105⟩,(R Z1820 u44 44),Z2419⟩,⟨⟨(R u6 Z641 6),Z3471,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1322,Z4015,Z1322,Z1322⟩,(R u7 Z1967 7),Z2627⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2782,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u50 Z858 50),Z3690,(R u50 Z858 50),(R u50 Z858 50)⟩,⟨(R u62 Z1491 62),Z4127,(R u62 Z1491 62),(R u62 Z1491 62)⟩,(R Z2196 u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 Z2899 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1000,Z3875,Z1000,Z1000⟩,Z1693,(R u62 Z2341 62)⟩,⟨⟨Z526,Z3325,Z526,Z526⟩,⟨(R u71 Z1148 71),Z3956,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1847,(R Z2459 u64 64)⟩,⟨⟨(R u70 Z676 70),Z3515,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4034,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z2003 71),Z2654⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2817,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z903,Z3733,Z903,Z903⟩,⟨(R u32 Z1536 32),Z4154,(R u32 Z1536 32),(R u32 Z1536 32)⟩,Z2257⟩,⟨⟨(R u65 Z396 65),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z3900,Z1037,Z1037⟩,(R Z1743 u114 114),(R Z2378 u126 126)⟩,⟨⟨Z567,Z3378,Z567,Z567⟩,⟨Z1193,Z3974,Z1193,Z1193⟩,Z1884,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u71 Z714 71),Z3566,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u32 Z1387 32),Z4054,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2045,Z2680⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2840,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z939,Z3780,Z939,Z939⟩,Z1573,Z2274⟩,⟨⟨Z450,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z450,Z450⟩,⟨(R u6 Z1071 6),Z3918,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1775,Z2395⟩,⟨⟨(R Z602 u5 5),Z3430,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z3995,Z1269,Z1269⟩,(R u6 Z1924 6),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z752,Z3611,Z752,Z752⟩,⟨Z1415,Z4074,Z1415,Z1415⟩,(R u57 Z2081 57),Z2712⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u62 (R u50 Z2758 50) 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z811 1),Z3652,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4112,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u122 Z2163 122)⟩,⟨⟨(R u71 Z303 71),(R Z2880 u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z981,Z3833,Z981,Z981⟩,Z1640,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z504,(R u128 (R Z3311 u126 126) 128),Z504,Z504⟩,⟨(R u7 Z1118 7),Z3942,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1825 u44 44),Z2424⟩,⟨⟨(R u6 Z648 6),Z3489,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1336,Z4020,Z1336,Z1336⟩,(R u7 Z1974 7),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2804 u114 114) u126 126),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,Z3707,Z872,Z872⟩,⟨(R u62 (R u32 Z1496 32) 62),Z4132,(R u62 (R u32 Z1496 32) 62),(R u62 (R u32 Z1496 32) 62)⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2904,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1004,Z3879,Z1004,Z1004⟩,(R u50 Z1699 50),(R u62 Z2346 62)⟩,⟨⟨Z532,Z3333,Z532,Z532⟩,⟨(R u71 Z1155 71),Z3960,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1851,(R u128 Z2467 128)⟩,⟨⟨Z686,Z3522,Z686,Z686⟩,⟨Z1375,Z4039,Z1375,Z1375⟩,Z2016,(R u50 Z2658 50)⟩⟩,⟨⟨⟨Z164,Z2821,Z164,Z164⟩,⟨Z913,Z3750,Z913,Z913⟩,⟨(R u32 Z1540 32),Z4159,(R u32 Z1540 32),(R u32 Z1540 32)⟩,Z2261⟩,⟨⟨Z421,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),Z421,Z421⟩,⟨Z1045,Z3904,Z1045,Z1045⟩,Z1748,Z2382⟩,⟨⟨Z577,Z3385,Z577,Z577⟩,⟨(R Z1213 u96 96),Z3980,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1892,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z723 71),Z3572,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1391,Z4059,Z1391,Z1391⟩,Z2054,Z2690⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2845,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z949,Z3786,Z949,Z949⟩,Z1579,Z2283⟩,⟨⟨Z460,Z3211,Z460,Z460⟩,⟨(R u6 Z1077 6),Z3922,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1783,Z2401⟩,⟨⟨Z612,Z3437,Z612,Z612⟩,⟨Z1277,Z3999,Z1277,Z1277⟩,(R u70 Z1940 70),Z2594⟩,⟨⟨Z766,Z3616,Z766,Z766⟩,⟨(R Z1423 u96 96),Z4080,(R Z1423 u96 96),(R Z1423 u96 96)⟩,Z2124,(R Z2724 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 Z2762 62),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z3658,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1481,Z4117,Z1481,Z1481⟩,Z2183⟩,⟨⟨(R u71 Z311 71),(R Z2884 u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z986,Z3840,Z986,Z986⟩,(R u1 Z1653 1),Z2331⟩,⟨⟨Z512,(R u128 (R Z3315 u96 96) 128),Z512,Z512⟩,⟨(R u7 Z1126 7),Z3946,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1833,Z2432⟩,⟨⟨Z656,Z3500,Z656,Z656⟩,⟨(R Z1345 u59 59),Z4024,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1988 71),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨Z88,Z2808,Z88,Z88⟩,⟨Z892,Z3713,Z892,Z892⟩,⟨Z1512,Z4137,Z1512,Z1512⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u1 Z376 1),(R u57 Z2927 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1019,Z3883,Z1019,Z1019⟩,(R u50 Z1707 50),Z2357⟩,⟨⟨(R Z553 u44 44),Z3341,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u32 Z1165 32),Z3964,(R u32 Z1165 32),(R u32 Z1165 32)⟩,Z1869,Z2474⟩,⟨⟨(R u7 Z695 7),Z3546,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1379,Z4044,Z1379,Z1379⟩,Z2025,(R u50 Z2662 50)⟩⟩,⟨⟨⟨Z190,Z2832,Z190,Z190⟩,⟨Z925,Z3759,Z925,Z925⟩,⟨Z1547,Z4166,Z1547,Z1547⟩,Z2265⟩,⟨⟨Z431,(R u122 Z3092 122),Z431,Z431⟩,⟨(R Z1054 u69 69),Z3908,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1754,Z2386⟩,⟨⟨Z583,Z3410,Z583,Z583⟩,⟨(R u57 Z1225 57),Z3984,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1904 u69 69),(R u50 Z2545 50)⟩,⟨⟨(R u71 Z730 71),Z3578,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1395,Z4065,Z1395,Z1395⟩,Z2062,(R Z2694 u114 114)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2850,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z955,Z3803,Z955,Z955⟩,(R Z1584 u96 96),(R Z2299 u61 61)⟩,⟨⟨Z473,(R (R (R Z3234 u59 59) u61 61) u64 64),Z473,Z473⟩,⟨(R u70 Z1091 70),Z3928,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1794,Z2410⟩,⟨⟨Z619,Z3445,Z619,Z619⟩,⟨(R Z1292 u58 58),Z4005,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1947 70),Z2610⟩,⟨⟨(R Z789 u96 96),Z3621,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨Z1429,Z4085,Z1429,Z1429⟩,(R (R Z2140 u44 44) u58 58),Z2730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u62 Z2767 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z849 50),Z3666,(R u50 Z849 50),(R u50 Z849 50)⟩,⟨Z1486,Z4122,Z1486,Z1486⟩,(R Z2192 u44 44)⟩,⟨⟨Z315,(R u128 Z2893 128),Z315,Z315⟩,⟨Z994,Z3866,Z994,Z994⟩,(R u65 Z1670 65),(R u62 Z2335 62)⟩,⟨⟨Z521,Z3319,Z521,Z521⟩,⟨(R u71 Z1139 71),Z3950,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1839,Z2444⟩,⟨⟨(R u70 Z668 70),Z3509,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1353,Z4029,Z1353,Z1353⟩,(R u71 Z1997 71),(R u50 Z2650 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2812,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z897 u114 114),Z3719,(R Z897 u114 114),(R Z897 u114 114)⟩,⟨(R (R Z1531 u96 96) u126 126),Z4143,(R (R Z1531 u96 96) u126 126),(R (R Z1531 u96 96) u126 126)⟩,Z2253⟩,⟨⟨(R u1 Z383 1),(R u122 (R u121 Z2976 121) 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1031,Z3895,Z1031,Z1031⟩,Z1721,Z2366⟩,⟨⟨Z562,Z3372,Z562,Z562⟩,⟨(R u32 Z1178 32),Z3970,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1879,(R u128 Z2481 128)⟩,⟨⟨(R u7 Z703 7),Z3555,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1383,Z4049,Z1383,Z1383⟩,Z2035,Z2666⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2836,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z931,Z3763,Z931,Z931⟩,Z1553,Z2269⟩,⟨⟨Z440,(R u128 Z3096 128),Z440,Z440⟩,⟨(R u6 Z1060 6),Z3912,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1768,Z2390⟩,⟨⟨Z590,Z3417,Z590,Z590⟩,⟨(R u57 Z1232 57),Z3991,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1918 6),(R u50 Z2553 50)⟩,⟨⟨(R u32 Z742 32),Z3591,(R u32 Z742 32),(R u32 Z742 32)⟩,⟨Z1405,Z4069,Z1405,Z1405⟩,(R u57 Z2074 57),Z2700⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2856,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z973,Z3824,Z973,Z973⟩,(R u32 Z1595 32),Z2304⟩,⟨⟨Z481,(R u128 Z3246 128),Z481,Z481⟩,⟨(R u70 Z1099 70),Z3932,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1798,Z2414⟩,⟨⟨(R Z628 u69 69),Z3462,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u122 Z1308 122),Z4009,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1952,(R Z2618 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3629,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1451 u61 61),Z4102,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2154,(R (R Z2748 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u50 Z2754 50),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z806 1),Z3644,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1462,Z4108,Z1462,Z1462⟩,(R u122 Z2160 122)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2869,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z978,Z3829,Z978,Z978⟩,(R (R u32 Z1611 32) u64 64),(R Z2324 u105 105)⟩,⟨⟨Z496,(R u128 Z3296 128),Z496,Z496⟩,⟨Z1110,Z3939,Z1110,Z1110⟩,Z1822,Z2420⟩,⟨⟨(R u6 Z642 6),Z3472,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1324,Z4016,Z1324,Z1324⟩,(R u7 Z1968 7),Z2630⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2783,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u50 Z860 50),Z3691,(R u50 Z860 50),(R u50 Z860 50)⟩,⟨(R u32 Z1492 32),Z4128,(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2201⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 Z2900 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1001,Z3876,Z1001,Z1001⟩,Z1695,Z2342⟩,⟨⟨Z527,Z3327,Z527,Z527⟩,⟨(R u71 Z1150 71),Z3957,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1848,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u70 Z677 70),Z3517,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4036,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z2004 71),Z2655⟩⟩,⟨⟨⟨Z141,Z2818,Z141,Z141⟩,⟨Z905,Z3735,Z905,Z905⟩,⟨(R u32 Z1537 32),Z4155,(R u32 Z1537 32),(R u32 Z1537 32)⟩,Z2258⟩,⟨⟨(R u65 Z399 65),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z3901,Z1039,Z1039⟩,(R Z1744 u114 114),(R Z2379 u126 126)⟩,⟨⟨Z574,Z3380,Z574,Z574⟩,⟨Z1196,Z3977,Z1196,Z1196⟩,Z1886,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 Z717 71),Z3568,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1388 32),Z4055,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2048,Z2681⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2841,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z942,Z3782,Z942,Z942⟩,Z1575,Z2275⟩,⟨⟨Z451,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z451,Z451⟩,⟨(R u6 Z1073 6),Z3919,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1777,Z2396⟩,⟨⟨Z607,Z3433,Z607,Z607⟩,⟨Z1272,Z3996,Z1272,Z1272⟩,(R u6 Z1925 6),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u32 Z755 32),Z3613,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨Z1416,Z4076,Z1416,Z1416⟩,(R u57 Z2083 57),Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u50 Z2759 50),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z814,Z3653,Z814,Z814⟩,⟨(R Z1478 u125 125),Z4113,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2165 u105 105)⟩,⟨⟨(R u71 Z308 71),(R Z2881 u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z982,Z3835,Z982,Z982⟩,(R u1 Z1644 1),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z506,(R u128 (R (R Z3312 u96 96) u126 126) 128),Z506,Z506⟩,⟨(R u7 Z1120 7),Z3943,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1828,Z2425⟩,⟨⟨(R u6 Z650 6),Z3491,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1339,Z4021,Z1339,Z1339⟩,(R u7 Z1976 7),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2805 u114 114) u126 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3708,Z873,Z873⟩,⟨(R u62 (R u32 Z1497 32) 62),Z4134,(R u62 (R u32 Z1497 32) 62),(R u62 (R u32 Z1497 32) 62)⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z368,(R u128 Z2905 128),Z368,Z368⟩,⟨Z1006,Z3880,Z1006,Z1006⟩,(R u50 Z1701 50),(R u62 Z2348 62)⟩,⟨⟨(R Z550 u44 44),Z3335,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1156 71),Z3961,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1852,(R u128 Z2469 128)⟩,⟨⟨(R u7 Z688 7),Z3524,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u32 Z1376 32),Z4040,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2019,(R u50 Z2659 50)⟩⟩,⟨⟨⟨Z187,Z2823,Z187,Z187⟩,⟨Z916,Z3756,Z916,Z916⟩,⟨(R u32 Z1541 32),Z4161,(R u32 Z1541 32),(R u32 Z1541 32)⟩,Z2262⟩,⟨⟨Z424,(R u128 (R u122 Z3089 122) 128),Z424,Z424⟩,⟨Z1048,Z3905,Z1048,Z1048⟩,Z1749,Z2383⟩,⟨⟨Z578,Z3386,Z578,Z578⟩,⟨(R Z1214 u96 96),Z3981,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1895,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z726 71),Z3574,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u32 Z1392 32),Z4060,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2059,Z2691⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2846,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z950,Z3787,Z950,Z950⟩,(R Z1581 u96 96),Z2287⟩,⟨⟨Z463,Z3231,Z463,Z463⟩,⟨Z1079,Z3923,Z1079,Z1079⟩,Z1784,Z2404⟩,⟨⟨Z613,Z3439,Z613,Z613⟩,⟨Z1280,Z4000,Z1280,Z1280⟩,(R u70 Z1941 70),Z2600⟩,⟨⟨Z772,Z3617,Z772,Z772⟩,⟨(R Z1424 u96 96),Z4081,(R Z1424 u96 96),(R Z1424 u96 96)⟩,Z2126,(R Z2725 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u62 (R u50 Z2764 50) 62),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3661,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R u32 Z1482 32),Z4118,(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2185⟩,⟨⟨(R u71 Z312 71),(R Z2885 u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z987,Z3841,Z987,Z987⟩,(R u1 Z1655 1),(R u62 Z2332 62)⟩,⟨⟨Z513,(R u128 (R (R Z3316 u96 96) u126 126) 128),Z513,Z513⟩,⟨(R u7 Z1127 7),Z3947,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1835,Z2433⟩,⟨⟨(R u70 Z661 70),Z3501,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1346 u59 59),Z4026,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1991 71),Z2647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2809,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z894 u114 114),Z3715,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1513,Z4139,Z1513,Z1513⟩,Z2250⟩,⟨⟨(R u1 Z377 1),(R u57 Z2928 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1022,Z3884,Z1022,Z1022⟩,(R u50 Z1710 50),Z2359⟩,⟨⟨Z556,Z3351,Z556,Z556⟩,⟨(R u32 Z1168 32),Z3967,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1874 u5 5),(R u128 Z2475 128)⟩,⟨⟨(R u7 Z697 7),Z3547,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u32 Z1380 32),Z4045,(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2028,(R u50 Z2663 50)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2833,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z926,Z3760,Z926,Z926⟩,Z1549,Z2266⟩,⟨⟨Z433,(R u122 Z3093 122),Z433,Z433⟩,⟨(R Z1055 u69 69),Z3909,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1757,Z2387⟩,⟨⟨Z584,Z3412,Z584,Z584⟩,⟨(R u57 Z1226 57),Z3985,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1905,(R u50 Z2547 50)⟩,⟨⟨(R u71 Z732 71),Z3579,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1399,Z4066,Z1399,Z1399⟩,(R u57 Z2067 57),(R Z2695 u114 114)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2853,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z962,Z3805,Z962,Z962⟩,(R Z1585 u96 96),(R Z2300 u61 61)⟩,⟨⟨Z474,(R (R Z3235 u61 61) u64 64),Z474,Z474⟩,⟨(R u70 Z1093 70),Z3929,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1795,Z2411⟩,⟨⟨Z622,Z3446,Z622,Z622⟩,⟨(R Z1293 u58 58),Z4006,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1949 70),Z2613⟩,⟨⟨(R Z790 u96 96),Z3623,(R Z790 u96 96),(R Z790 u96 96)⟩,⟨Z1433,Z4086,Z1433,Z1433⟩,(R (R Z2141 u44 44) u58 58),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u62 Z2768 62),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 Z852 50),Z3668,(R u50 Z852 50),(R u50 Z852 50)⟩,⟨Z1487,Z4123,Z1487,Z1487⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 Z2894 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z995,Z3868,Z995,Z995⟩,(R u65 Z1673 65),Z2336⟩,⟨⟨Z522,Z3320,Z522,Z522⟩,⟨(R u71 Z1142 71),Z3951,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1841,Z2450⟩,⟨⟨(R u70 Z670 70),Z3510,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1354,Z4031,Z1354,Z1354⟩,(R u71 Z1999 71),(R u50 Z2651 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2813,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z3721,Z898,Z898⟩,⟨(R (R Z1533 u96 96) u126 126),Z4144,(R (R Z1533 u96 96) u126 126),(R (R Z1533 u96 96) u126 126)⟩,Z2254⟩,⟨⟨(R u1 Z385 1),(R u122 (R u121 Z2982 121) 122),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1032,Z3896,Z1032,Z1032⟩,Z1724,Z2368⟩,⟨⟨Z563,Z3373,Z563,Z563⟩,⟨(R u32 Z1181 32),Z3971,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1880,Z2483⟩,⟨⟨(R u7 Z704 7),Z3557,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1384,Z4051,Z1384,Z1384⟩,Z2038,Z2667⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2837,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z933,Z3775,Z933,Z933⟩,Z1560,Z2270⟩,⟨⟨Z442,(R u128 Z3097 128),Z442,Z442⟩,⟨(R u6 Z1063 6),Z3915,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1769,Z2392⟩,⟨⟨Z596,Z3424,Z596,Z596⟩,⟨(R u57 Z1234 57),Z3992,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1920 6),(R u50 Z2554 50)⟩,⟨⟨(R u32 Z745 32),Z3593,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1409,Z4071,Z1409,Z1409⟩,(R u57 Z2076 57),Z2704⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2857,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z974,Z3825,Z974,Z974⟩,(R u32 Z1599 32),Z2306⟩,⟨⟨Z484,(R u128 Z3247 128),Z484,Z484⟩,⟨(R u70 Z1100 70),Z3933,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1799,Z2415⟩,⟨⟨Z633,Z3467,Z633,Z633⟩,⟨Z1312,Z4010,Z1312,Z1312⟩,Z1958,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3632,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1452 u61 61),Z4103,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u122 Z2155 122),(R Z2750 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475951 ok2475951)
