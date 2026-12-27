import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2307654 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 104465886920854) (lf 139103322218653) (lf 92369177608216)) (node (lf 139273) (lf 140200686117023) (lf 130857387475110) (lf 126458467762266)) (node (lf 14832607389) (lf 110514274869385) (lf 140203706269886) (lf 14832607389)) (node (lf 6789194545579406164104) (lf 423386749323591702) (lf 15435874309) (lf 6789194545579406164104))) (node (node (lf 1122437) (lf 136902151184567) (lf 123710025162959) (lf 123156577386536)) (node (lf 85771907383428) (lf 869299194305118368) (lf 130857655943338) (lf 128658296356966)) (node (lf 123705863954585) (lf 58829979607107) (lf 1024065) (lf 123705863954585)) (node (lf 1417261) (lf 66526426882073) (lf 11275395112) (lf 1417261))) (node (node (lf 79791760605864921497911300) (lf 103366643761306) (lf 123710025113761) (lf 139650191573046)) (node (lf 6715326495144419672198) (lf 97926681079912863791333380) (lf 140203773485263) (lf 6715326495144419672198)) (node (lf 88255274378863047984037892) (lf 14027448523) (lf 3195149) (lf 88255274378863047984037892)) (node (lf 12819226795) (lf 136904298930329) (lf 15435874311) (lf 12819226795))) (node (node (lf 918828892453732484) (lf 139101174472861) (lf 6778560549) (lf 138551351017536)) (node (lf 120409073885339) (lf 118211393167559) (lf 16913465572) (lf 120409073885339)) (node (lf 127005338443943) (lf 1008921229322158224) (lf 1089553) (lf 127005338443943)) (node (lf 3959873587) (lf 1810525) (lf 13422960712) (lf 3959873587)))) (node (node (node (lf 1204359) (lf 3825655833) (lf 1826911) (lf 117657945423896)) (node (lf 1712273) (lf 140200551866543) (lf 136904835915977) (lf 139652607492186)) (node (lf 10805829783) (lf 128107132035269) (lf 8523849825) (lf 10805829783)) (node (lf 58827831877675) (lf 122060287959238) (lf 16643981317) (lf 58827831877675))) (node (node (lf 1105927) (lf 106115288604825) (lf 140202833862815) (lf 139649252048936)) (node (lf 47832447000599) (lf 1597507) (lf 1024107) (lf 136355146301546)) (node (lf 123708011454617) (lf 129207314800843) (lf 8120967233) (lf 123708011454617)) (node (lf 11611234469) (lf 8120901705) (lf 12885426183) (lf 11611234469))) (node (node (lf 237585) (lf 4094124077) (lf 1013431976714698912) (lf 128655343566906)) (node (lf 3246879172297385738248) (lf 918844288368394372) (lf 1144045712696983758) (lf 3246879172297385738248)) (node (lf 1026915284316102788) (lf 14966972619) (lf 3211535) (lf 1026915284316102788)) (node (lf 16040583343) (lf 1794139) (lf 16643981319) (lf 16040583343))) (node (node (lf 9961593105864873607174) (lf 1564735) (lf 127558718357668) (lf 136352864600136)) (node (lf 837756402579759250) (lf 127007486173379) (lf 16712016057) (lf 837756402579759250)) (node (lf 127005875364007) (lf 679955) (lf 12214255621) (lf 127005875364007)) (node (lf 30789681315860) (lf 8389369947) (lf 15033573472) (lf 30789681315860)))) (node (node (node (lf 1597587) (lf 66524279136297) (lf 53332690001951) (lf 128653061865496)) (node (lf 10403111059) (lf 7084410014100092207262) (lf 128108474212521) (lf 136354475212896)) (node (lf 12819095707) (lf 128107132035209) (lf 8523817025) (lf 12819095707)) (node (lf 102815948431523) (lf 122060220711062) (lf 17046683653) (lf 102815948431523))) (node (node (lf 581639) (lf 279256166205636650) (lf 140202699612367) (lf 117659958689846)) (node (lf 100615582834835) (lf 13624729795) (lf 1024101) (lf 139654620758136)) (node (lf 11476983971) (lf 14027432139) (lf 3195139) (lf 11476983971)) (node (lf 12684992677) (lf 123709622509769) (lf 14362001415) (lf 12684992677))) (node (node (lf 1286289) (lf 4362575901) (lf 7181475939) (lf 109964048269376)) (node (lf 7969714099905612644488) (lf 1026932878649892996) (lf 1144045712428351662) (lf 7969714099905612644488)) (node (lf 56628003282983) (lf 16040845519) (lf 3342685) (lf 56628003282983)) (node (lf 106114751783081) (lf 122610379350171) (lf 17046683655) (lf 106114751783081))) (node (node (lf 1302663) (lf 106115691405495) (lf 6912786470) (lf 123159664394326)) (node (lf 6241624093) (lf 8486430125394151096454) (lf 16980353213) (lf 6241624093)) (node (lf 1384489) (lf 5570600981) (lf 13422862408) (lf 1384489)) (node (lf 279253966913945638) (lf 6510321693) (lf 15704342545) (lf 279253966913945638)))) (node (node (node (lf 73733) (lf 8120639529) (lf 123710025195735) (lf 100066832859176)) (node (lf 172051) (lf 106115691421857) (lf 1049465172316979368) (lf 128658162139236)) (node (lf 14966841503) (lf 8560262142083443769480) (lf 1024121) (lf 14966841503)) (node (lf 129205167055019) (lf 8120901719) (lf 1187975) (lf 129205167055019))) (node (node (lf 1630343) (lf 105015911211163) (lf 8265145767599913156766) (lf 126456051843126)) (node (lf 118209782161559) (lf 6778560579) (lf 1024045) (lf 118209782161559)) (node (lf 6778298403) (lf 14832771277) (lf 3178761) (lf 6778298403)) (node (lf 11879702695) (lf 119311441666201) (lf 15033171975) (lf 11879702695))) (node (node (lf 1679493) (lf 139101174472891) (lf 6913024067) (lf 125357211287616)) (node (lf 7969822190145161560200) (lf 56630687948871) (lf 6577340466) (lf 7969822190145161560200)) (node (lf 96218610196643) (lf 123709085573321) (lf 1105925) (lf 96218610196643)) (node (lf 450611) (lf 122060556427418) (lf 12215001142) (lf 450611))) (node (node (lf 1695903) (lf 106115691372719) (lf 130857454854342) (lf 138552827412566)) (node (lf 14832345243) (lf 48383411142724) (lf 140203773386943) (lf 14832345243)) (node (lf 128104447402149) (lf 48384015106068) (lf 15033171973) (lf 128104447402149)) (node (lf 104465954168998) (lf 123709890977949) (lf 16912449553) (lf 104465954168998))))) (node (node (node (node (lf 1204357) (lf 1515577) (lf 1008927827197264028) (lf 100065759117336)) (node (lf 1187977) (lf 105015911309487) (lf 136904835916005) (lf 128657491050586)) (node (lf 1302559) (lf 128107132035271) (lf 140203706269886) (lf 1302559)) (node (lf 8560118009301034123428) (lf 396364601467912214) (lf 15436128358) (lf 8560118009301034123428))) (node (node (lf 1220741) (lf 101717107875993) (lf 140202833862871) (lf 125355600674856)) (node (lf 85772108734596) (lf 869299194305052832) (lf 15772237994) (lf 136354877866086)) (node (lf 123708011454623) (lf 120410282221763) (lf 8389402689) (lf 123708011454623)) (node (lf 4094009381) (lf 6510288969) (lf 12214255623) (lf 4094009381))) (node (node (lf 110512261243017) (lf 104466155389082) (lf 1013431976714764496) (lf 105565599039546)) (node (lf 7895918115861830975622) (lf 112713432342723) (lf 140203773485231) (lf 7895918115861830975622)) (node (lf 125905424130211) (lf 14027448519) (lf 3244301) (lf 125905424130211)) (node (lf 16040452267) (lf 136903761928345) (lf 15436144742) (lf 16040452267))) (node (node (lf 253969) (lf 864795044787617948) (lf 55531914428452) (lf 139650862661696)) (node (lf 102815008776339) (lf 127007486189767) (lf 2039929) (lf 102815008776339)) (node (lf 127005875314855) (lf 712787) (lf 1187973) (lf 127005875314855)) (node (lf 3422855189) (lf 6510321755) (lf 14362484822) (lf 3422855189)))) (node (node (node (lf 1335431) (lf 8120639543) (lf 53332690034775) (lf 123155503644696)) (node (lf 3025491222364862709779) (lf 140200551866527) (lf 136904835915945) (lf 125359358771296)) (node (lf 12819112095) (lf 128107668906181) (lf 8523849793) (lf 12819112095)) (node (lf 58827831861283) (lf 122060287959190) (lf 16644087928) (lf 58827831861283))) (node (node (lf 73735) (lf 136902151184553) (lf 122610245099727) (lf 102266795671606)) (node (lf 47832446984211) (lf 4765294659) (lf 8389484645) (lf 138554169589866)) (node (lf 8264866511433774596240) (lf 129207314768067) (lf 794689) (lf 8264866511433774596240)) (node (lf 12684992683) (lf 5973286937) (lf 12886007872) (lf 12684992683))) (node (node (lf 368657) (lf 4094124061) (lf 1013431976446263456) (lf 136351925076026)) (node (lf 3246879176145877762056) (lf 8412634141899923931268) (lf 1144045712696983726) (lf 3246879176145877762056)) (node (lf 1368103) (lf 16040714443) (lf 3227941) (lf 1368103)) (node (lf 8781505959783715651750) (lf 423388948615282762) (lf 16644104312) (lf 8781505959783715651750))) (node (node (lf 1302673) (lf 35738356244535) (lf 56631493189671) (lf 138551887888456)) (node (lf 981871590655615122) (lf 127008023044291) (lf 16711884985) (lf 981871590655615122)) (node (lf 6715398561535624495238) (lf 6107619411) (lf 12214902838) (lf 6715398561535624495238)) (node (lf 32989107224596) (lf 6241869853) (lf 15301640209) (lf 32989107224596)))) (node (node (node (lf 1597603) (lf 4362543145) (lf 52232909938767) (lf 136349643374616)) (node (lf 84672462880915) (lf 9371810785588751483038) (lf 136904835670185) (lf 138553498501216)) (node (lf 14966579355) (lf 7969930299079227113608) (lf 1040481) (lf 14966579355)) (node (lf 129205167038635) (lf 1777753) (lf 17046741118) (lf 129205167038635))) (node (node (lf 1122439) (lf 279256166205636634) (lf 140202699612319) (lf 119858981978166)) (node (lf 118207768879251) (lf 111063963566275) (lf 827469) (lf 139654889193596)) (node (lf 93469629776035) (lf 13758980293) (lf 3219847) (lf 93469629776035)) (node (lf 846773498580123812) (lf 136904298930391) (lf 14362402902) (lf 846773498580123812))) (node (node (lf 1417361) (lf 8389140541) (lf 6778806339) (lf 117660629778496)) (node (lf 7969822190145161576596) (lf 1630279) (lf 811091) (lf 7969822190145161576596)) (node (lf 56628540153895) (lf 8781650092566125297862) (lf 3252619) (lf 56628540153895)) (node (lf 106114751766697) (lf 122610245001371) (lf 17046757502) (lf 106114751766697))) (node (node (lf 1433735) (lf 106115691405487) (lf 131407277777095) (lf 125358687682646)) (node (lf 10805813403) (lf 8486466157489772093574) (lf 16980345020) (lf 10805813403)) (node (lf 30789077352484) (lf 6241689621) (lf 14362386518) (lf 30789077352484)) (node (lf 279253966913945622) (lf 105181121531399715726917660) (lf 15704662122) (lf 279253966913945622)))) (node (node (node (lf 172037) (lf 8120639513) (lf 123710025195727) (lf 102265856147496)) (node (lf 204821) (lf 106115691389089) (lf 1117020815994978472) (lf 136354743648356)) (node (lf 1318945) (lf 8560262142083443753096) (lf 8389599329) (lf 1318945)) (node (lf 129205167022243) (lf 5973401625) (lf 10200743943) (lf 129205167022243))) (node (node (lf 1122313) (lf 104466222637226) (lf 9371954918370892693662) (lf 128655075131446)) (node (lf 118208171532435) (lf 5167980613) (lf 140203773485287) (lf 118208171532435)) (node (lf 3020234789) (lf 14832738501) (lf 3211529) (lf 3020234789)) (node (lf 12819243183) (lf 136903762043033) (lf 15033491552) (lf 12819243183))) (node (node (lf 1417373) (lf 139100906021037) (lf 6913024035) (lf 126456722931776)) (node (lf 1269787) (lf 113812943986883) (lf 2072825) (lf 1269787)) (node (lf 100616656707747) (lf 123709085556937) (lf 1089543) (lf 100616656707747)) (node (lf 483379) (lf 999920078253801626) (lf 12483436602) (lf 483379))) (node (node (lf 1695919) (lf 106115691372703) (lf 130857454854310) (lf 139652339056726)) (node (lf 10805813397) (lf 396356904081195016) (lf 17114710238) (lf 10805813397)) (node (lf 128105521160359) (lf 50583441014804) (lf 15033475168) (lf 128105521160359)) (node (lf 104465954168982) (lf 139103053766861) (lf 16912621692) (lf 104465954168982))))) (node (node (node (node (lf 1335429) (lf 4362543159) (lf 1135028616763637916) (lf 105563317338136)) (node (lf 1319057) (lf 105015911309471) (lf 128108608659657) (lf 136354072559706)) (node (lf 4228112407) (lf 114912455614601) (lf 8523849849) (lf 4228112407)) (node (lf 8560118005452542083208) (lf 122610110881991) (lf 15704342533) (lf 8560118005452542083208))) (node (node (lf 1351813) (lf 136901614297257) (lf 123710025162911) (lf 136350717116456)) (node (lf 1237015) (lf 869299194036617376) (lf 130857655943338) (lf 138553901154406)) (node (lf 106113677893785) (lf 129207314784459) (lf 991329) (lf 106113677893785)) (node (lf 499757) (lf 8120967257) (lf 12214919222) (lf 499757))) (node (node (lf 6198790635083801870468) (lf 1548349) (lf 8302034753247350751392) (lf 123157785346106)) (node (lf 7896026205551422750854) (lf 125907571876035) (lf 140203773452495) (lf 7896026205551422750854)) (node (lf 774711505958748292) (lf 16040730831) (lf 3326221) (lf 774711505958748292)) (node (lf 12819226791) (lf 1117012018962432152) (lf 15704342535) (lf 12819226791))) (node (node (lf 385041) (lf 1135011022429847708) (lf 15638241477) (lf 123158724870216)) (node (lf 120409073901723) (lf 127008023060679) (lf 8120901689) (lf 120409073901723)) (node (lf 127005338427555) (lf 745555) (lf 10201636888) (lf 127005338427555)) (node (lf 32989107339300) (lf 68725987057755) (lf 14630920282) (lf 32989107339300)))) (node (node (node (lf 1597575) (lf 35737953558569) (lf 69825498701915) (lf 125354526933016)) (node (lf 10134659219) (lf 140200551833775) (lf 128108608430249) (lf 126458870415456)) (node (lf 14966595743) (lf 128106595131529) (lf 1040505) (lf 14966595743)) (node (lf 102816082665643) (lf 118761685827734) (lf 16912449541) (lf 102816082665643))) (node (node (lf 188423) (lf 136902151184537) (lf 140202699612375) (lf 105565330604086)) (node (lf 47832447049751) (lf 13356277955) (lf 7181475917) (lf 139653681234026)) (node (lf 8265006124671624773776) (lf 1053955576194228418) (lf 3162371) (lf 8265006124671624773776)) (node (lf 11879686309) (lf 8120901657) (lf 13422362631) (lf 11879686309))) (node (node (lf 630801) (lf 8389107771) (lf 1013430876934635680) (lf 138550948364346)) (node (lf 101715631349911) (lf 1026930679425286276) (lf 1076488969238724782) (lf 101715631349911)) (node (lf 30239321546787) (lf 14966972615) (lf 3350935) (lf 30239321546787)) (node (lf 97318524526761) (lf 423388948615282714) (lf 16912449543) (lf 97318524526761))) (node (node (lf 1433745) (lf 69823350956087) (lf 6913015878) (lf 139651399532616)) (node (lf 6241394717) (lf 127008023109831) (lf 136904768684216) (lf 6241394717)) (node (lf 8486285992611741450374) (lf 5839151123) (lf 12483338298) (lf 8486285992611741450374)) (node (lf 1499191) (lf 6510321741) (lf 15302008932) (lf 1499191)))) (node (node (node (lf 873787397950718084) (lf 8120705081) (lf 69825364451415) (lf 138548666662936)) (node (lf 1220629) (lf 9371810785588483047582) (lf 1117020816129425608) (lf 139653010145376)) (node (lf 12819095703) (lf 8560226109437932765320) (lf 1040449) (lf 12819095703)) (node (lf 102816082649251) (lf 6510288983) (lf 1187847) (lf 102816082649251))) (node (node (lf 1237127) (lf 105016045559963) (lf 140202699579599) (lf 123157516910646)) (node (lf 100615985504407) (lf 1613893) (lf 827437) (lf 100615985504407)) (node (lf 1351717) (lf 14832738507) (lf 3227907) (lf 1351717)) (node (lf 4228243495) (lf 123709622509721) (lf 14630469639) (lf 4228243495))) (node (node (lf 1679505) (lf 106115557187757) (lf 6778806307) (lf 119859653066816)) (node (lf 7969822186296669536392) (lf 56630687899719) (lf 811059) (lf 7969822186296669536392)) (node (lf 56628540137507) (lf 114912858317001) (lf 3187075) (lf 56628540137507)) (node (lf 797232803100295312) (lf 122060556427466) (lf 10201735192) (lf 797232803100295312))) (node (node (lf 1695879) (lf 106115691405471) (lf 131407277777063) (lf 128657222615126)) (node (lf 10537361557) (lf 8486466157489704943750) (lf 2089087) (lf 10537361557)) (node (lf 252224121671548936) (lf 50583441129540) (lf 14630469637) (lf 252224121671548936)) (node (lf 252231819058266134) (lf 123709890977997) (lf 16643981329) (lf 252231819058266134)))) (node (node (node (lf 303109) (lf 106115288719529) (lf 140202833862875) (lf 105564391079976)) (node (lf 237589) (lf 106115557105825) (lf 15973834954) (lf 138553766936676)) (node (lf 53330676293657) (lf 1663051) (lf 8389599297) (lf 53330676293657)) (node (lf 837765199746654370) (lf 66526426882121) (lf 10201653272) (lf 837765199746654370))) (node (node (lf 79790579942186610048679940) (lf 104466222637210) (lf 1843297) (lf 136351656640566)) (node (lf 118209782145171) (lf 6778593349) (lf 131407411994831) (lf 118209782145171)) (node (lf 6778331173) (lf 990906280989769924) (lf 3227913) (lf 6778331173)) (node (lf 16040468655) (lf 136904298930377) (lf 15301640199) (lf 16040468655))) (node (node (lf 1679517) (lf 139100906021021) (lf 1876069) (lf 128655746220096)) (node (lf 50031738724379) (lf 118210990497987) (lf 2040037) (lf 50031738724379)) (node (lf 127004935774371) (lf 941365585509941392) (lf 1106053) (lf 127004935774371)) (node (lf 417827) (lf 120960977551514) (lf 12885426193) (lf 417827))) (node (node (lf 927837191354318982) (lf 140200686117047) (lf 1071984270166769830) (lf 123159932829786)) (node (lf 12684861589) (lf 48383411126280) (lf 17114710206) (lf 12684861589)) (node (lf 128104984289445) (lf 1761367) (lf 15301640197) (lf 128104984289445)) (node (lf 101167352037526) (lf 139103053766813) (lf 17046683665) (lf 101167352037526))))) (node (node (node (node (lf 1597573) (lf 3825655849) (lf 1135030266232406172) (lf 109961363914776)) (node (lf 1450129) (lf 140200551866551) (lf 128108608659625) (lf 138553095848026)) (node (lf 10805829787) (lf 128107668906183) (lf 1040509) (lf 10805829787)) (node (lf 8560118009301034123400) (lf 122609976533143) (lf 15704563818) (lf 8560118009301034123400))) (node (node (lf 1613957) (lf 136901614297241) (lf 140202833862863) (lf 138549740404776)) (node (lf 47830433718291) (lf 869298094524989600) (lf 876645) (lf 139653412798566)) (node (lf 123708011454621) (lf 120410416439491) (lf 991297) (lf 123708011454621)) (node (lf 11879686315) (lf 6510288921) (lf 12483354682) (lf 11879686315))) (node (node (lf 7379454313395251101828) (lf 4362575931) (lf 1013431976714764448) (lf 125356808634426)) (node (lf 3246879176145877778452) (lf 125907840344261) (lf 140203773452463) (lf 3246879176145877778452)) (node (lf 1026915284114751620) (lf 13893198023) (lf 3162383) (lf 1026915284114751620)) (node (lf 16040452263) (lf 1117015867454455960) (lf 15704580202) (lf 16040452263))) (node (node (lf 647185) (lf 1135012671898615964) (lf 128108474179749) (lf 125357748158536)) (node (lf 120409073868947) (lf 118211393151171) (lf 16712016089) (lf 120409073868947)) (node (lf 127005875298467) (lf 680003) (lf 11275378728) (lf 127005875298467)) (node (lf 32989107339284) (lf 6241869901) (lf 15033171985) (lf 32989107339284)))) (node (node (node (lf 1335443) (lf 66524816023607) (lf 69825498701911) (lf 126454038577176)) (node (lf 10403094675) (lf 140200551833759) (lf 136904835899593) (lf 128657893703776)) (node (lf 10671579287) (lf 128107668971721) (lf 8523817057) (lf 10671579287)) (node (lf 129204361732267) (lf 999917878962077846) (lf 16912523388) (lf 129204361732267))) (node (node (lf 319495) (lf 136901614182553) (lf 122610245099679) (lf 109963377180726)) (node (lf 87421443301523) (lf 13624713411) (lf 7181475885) (lf 138555109113976)) (node (lf 11476967587) (lf 630853) (lf 3187075) (lf 11476967587)) (node (lf 12685025453) (lf 66526963769417) (lf 13422878792) (lf 12685025453))) (node (node (lf 9887797121271134814212) (lf 4362575917) (lf 6913040483) (lf 139650460008506)) (node (lf 6789122479188201341064) (lf 1026932878448541828) (lf 1144045712696787118) (lf 6789122479188201341064)) (node (lf 56627600613411) (lf 16040714439) (lf 3342661) (lf 56627600613411)) (node (lf 106114751783085) (lf 122610379350219) (lf 16912539772) (lf 106114751783085))) (node (node (lf 1695889) (lf 69823216705591) (lf 6913015846) (lf 119861129461846)) (node (lf 6241361941) (lf 7896134315035445444742) (lf 2072701) (lf 6241361941)) (node (lf 8486322024707295297670) (lf 6107586627) (lf 12885991488) (lf 8486322024707295297670)) (node (lf 34638307581975) (lf 8389402717) (lf 15436226662) (lf 34638307581975)))) (node (node (node (lf 1089541) (lf 3825541145) (lf 52232909938719) (lf 139648178307096)) (node (lf 1677893651) (lf 106115691421881) (lf 1117020816129425576) (lf 126459138850916)) (node (lf 14966579351) (lf 8560262138234951729288) (lf 8523620417) (lf 14966579351)) (node (lf 129204361715875) (lf 5973401673) (lf 1105937) (lf 129204361715875))) (node (node (lf 1368199) (lf 103916399583387) (lf 140202699579551) (lf 125356540198966)) (node (lf 118208171548823) (lf 55530236715075) (lf 1024077) (lf 118208171548823)) (node (lf 2751766563) (lf 14027432133) (lf 3326211) (lf 2751766563)) (node (lf 11879702699) (lf 136903762043081) (lf 14630838362) (lf 11879702699))) (node (node (lf 1286277) (lf 106115557187741) (lf 7181492323) (lf 123158187999296)) (node (lf 7969822190145161576584) (lf 56630687883331) (lf 679987) (lf 7969822190145161576584)) (node (lf 56628540203047) (lf 123709085573325) (lf 3219847) (lf 56628540203047)) (node (lf 864788446912544912) (lf 999920078253801626) (lf 11275477032) (lf 864788446912544912))) (node (node (lf 1433759) (lf 140200686117051) (lf 131407143297191) (lf 136353804124246)) (node (lf 12684861595) (lf 1646665) (lf 8523595838) (lf 12684861595)) (node (lf 30789077352456) (lf 50583441129492) (lf 14630821978) (lf 30789077352456)) (node (lf 279253966913847318) (lf 139103322218715) (lf 16644186232) (lf 279253966913847318)))) (node (node (node (lf 565253) (lf 106115288719513) (lf 123710025195679) (lf 119858042454056)) (node (lf 86321931657363) (lf 869299194305118384) (lf 15973834922) (lf 139653278580836)) (node (lf 106113677910169) (lf 58829979623499) (lf 1024097) (lf 106113677910169)) (node (lf 1053937981860438178) (lf 48934106505241) (lf 11274616839) (lf 1053937981860438178))) (node (node (lf 79791760533807327459983364) (lf 855787295844155546) (lf 123710025212121) (lf 138550679928886)) (node (lf 118209782210711) (lf 6778626117) (lf 131407411994799) (lf 118209782210711)) (node (lf 6778363941) (lf 6375989319) (lf 3178765) (lf 6778363941)) (node (lf 11745452199) (lf 123709622395033) (lf 15301927012) (lf 11745452199))) (node (node (lf 1679533) (lf 139101174472877) (lf 55531981545509) (lf 136352327729216)) (node (lf 50031738707987) (lf 127007083520195) (lf 2072805) (lf 50031738707987)) (node (lf 100617059377319) (lf 1008921229322190992) (lf 1187845) (lf 100617059377319)) (node (lf 417811) (lf 122060489179290) (lf 12886089792) (lf 417811))) (node (node (lf 1187857) (lf 140200686117039) (lf 127558852591782) (lf 125358956118106)) (node (lf 14832345237) (lf 128106595147973) (lf 17114579134) (lf 14832345237)) (node (lf 128104984289417) (lf 423386749323591750) (lf 15301910628) (lf 128104984289417)) (node (lf 855785096552431766) (lf 139103322218701) (lf 17046839422) (lf 855785096552431766))))))
set_option maxRecDepth 524288 in
private def p2307654 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28a0ebc08703ad05260128148825b0214096416f806e05ba0b6c03702d90b3e01382ce8597009c16542d1804e0b420a3c025028d05160128144811f008c04746ed86661bb239bc0270e6d1eb61d983888f570e843aa47a98202101c02f82668f4f010c06b47a585da12023d1c32909391e8619484bd09391e7e10486d68f3b010c06c479b81e60a823ccc1130479151e0c9823a80d3151c0344797883a13fa3c1c2d50f051e5620a836b06fd1e4e20c83888f23066411d40f589260f0c276408f811e03d4050478f825e051a3c6c043019d1e2e098823a8f13010c1e180d68f0f066c11d47838f0611b23c2c49309d91e0e26983828f03058c0fc423383c209bc119477f82ce08023bec1c3033d10061ff840100c1098e02e805f04c51de613d80b503f51dde13581f08e2b00dc38a477587460d943a9462b83b60764315476f851e1d9621b84fe8d43172c03e4555889e114435045478aaa151a376c2af065917fe29285e88be7076c0f245df850e08022ebc4db09ba17ec25885ec89e3066c25142f98656127208ec11d0bee136c17c43c7827a1bb217cc0b10112021402880550eee04742fb85e300a201541d98406823b178c08e85d90ef202c4043808505f20e4405284f1041607640f9826909fe0a8c2ff826d0bbd0be63bc877507260b4c3b782d30ef21d942f7411d8ef20be42f7811d05a61d9208ec3e101621d7c3ba877907ee0be41c984e30722029405c85d5078e047418f83910172175419582b3056a026c1bd411d8ebe0fdc2f484e30112021c04280830ac6015426f84f1059e086c18a809b092e031c08e85df043a0a9a17cc7790eea0e4c05885d7077202e42f0839105a60be22ebc75f0eea138c3bc83f7078e17541c983e10436137c2f6809b0ec60dec26b82b503d217cc2eb477b897613ea3bac7750ef314642fd47778896101a3bac0b10ebe0fdc2f483a507120b4c3b285ef0edf0b942f082f98eea0be23b2c7230ec91d7e0588089010a014402a875f0896100a3afc5e500a201541f0876f0ebe178c1d884050bc20d943b283930ea507be0f784708643080c190477185aa0e0a3afc76f0bca0dac1c983e10ee21d341ba875f077e17843bac2bd0ec91dce05487568ee3014402a84048edf014402a84028edb02940f945d7827a175a3b5c45708d91d860ec81e48163015402880b10ec2108c21684028ed3026c0f446e1889e1b823b0c7610e8216623b3c13d03c91d9626f85ec8ec70eb439c476181620154028840708321012058c06f00d61d84058843a8ec301540288761080e10742024761816217a426d85250bed176e1238232887f0d8c39e40b18bc60f840428083087e02c42ed85f707321d3404a80d10ebf026c2ea45db8bc6020c05880850bb6035c2ea839b07c21cea2edc0b10bc60f84042808304061d6c2ea80d1045e08b404a85d70bb6177a3aec13d03d11d6e1cd873a8bb7136c26e85fb0bda094c09e81ea8b33136c2fb40b1814a178c1b1840901621d6c2fb40b1881202942f18363016217541cd83808163021404180510ac616640588227014203622ccc0a5010a020c03585990bb203140ec800f011a024406c8203045e08b42eb85df00da014c0fa81f302a609a4136826b0bde17fc2ed84fd048612ec0cf475b87320e023acc3990eaf0d8c1c0475581520e023a9c2bd06e91d4620e84488e9f0d8c1ba474d86c60dda3a5c16709011d260b3847e8e8f0af417e474586ce0da4365474383c21362384c1d903e917ce0448083091a0b9418a45418a8201a2190c087010a085410583210bbd14fe04d87088a5f14fc027431f8be614bc18f47418a1a17fa39fc409089114be26f84a70bd914b6297852c8e7b0b541bf431f863e17ea39dc3630e710c8619085d88e73026c1bb432184fa0a9218fc4a90be5062e04d81e6831306240c583cd0796037406f8321063e1b2a39bc2af06660b3a37ec2610df91cd610e81f88e6713ec27f82810dc51cc619d82ce8da30ff4368472f84fa13fa396c2290252035a379c2e308f116262c484db0de51cae22b872985aa11b2379c58d09621bca393c0e704851c9622784d88e47113c2364721889e11ba38fc27103f51c76143823c8e3710d438cc4c509f51c5e17284788e2b071403e471388320e2a388c1c304851c3e172838e8e1b108c27f470b88ae11ba384c36306f11c1e215832907bd1c1612c823c8e07058c0fe4701885e0e4237fc32b07bd1bf612f80608b0315f42c0844f003e007423146fb885a0e4237cc4d706f11bde16c846c8deb0b4c1bf46f389ba15f2378c45709b1104e1b5841305b20dfa377c36506f11bb60ec820703d11bae15e84628dd30d9426c46e3869e1b8a373c19b09491b960ae848b08fd1b8e0e4807c8dc3054c23746df815a02ac0aa46dd84720f7a36dc28b086e140a369c53f0da51b6607383d88daf02a40f946d582a607c2369c4b5009d1b26000813f0d911b461fd80608a930d2c25145418a9214ce02785330a811b3e253868e8a5b14b400046cd8656128a365c0010d93013c29685550a7d1b1e19486c588620f52361c2e507111b0615e86648d7f141c286869309b61a422abc327056505560aa81570a63000403485310aae152235ec2af09391aee05c838c8d73058c23f462d8416085431646b58d6a1ade1d283990ce11ad633b83950d21) (ReplayFast.packedGroup 6 0x26c1e34017802e062400380050006165c28685928313000c00280070312078626d858e8313005c283859280b30f0440740178ad6001c002800300b220bc3e0858f107209a413b827f050201f421a8431084e152c1f2857306d6000c00280070b1e15b40f084090ac2156c00b87890b0e09340c4483980b213f23e0c56b00b220bc26f84fd0afe09fc14081d9107201f43c487c10b0d20be02c84fa90570a6c2234765815a0e0202cc007000a000c417828100b21d9400a40598ad620bc4208007000a000c41585970416076414080570046008402c88450aca047c27f84290866045c06782290aa6212c2c784df0afe100c427c13d109b1f4c0f2484b8a3615ea422c007000a000c4158597050213fc20487aa90570a040038005000613fc2048429086e045c086857b0ae620ac0118021045a033a420c82f1082210e14084fe9083001c0028003086610dc421482f8ad6015c003800500b2000c420807b04fe130c263832d105e211426f836506c620e42a5801507aa1c342034845800e000c002855d0b0e0764378482f9082130c4174839800e0014001836506c620e2420c07d098221044228586909309dc423c259047521160038005000612a426f858e9087152c1b58572908301f4260882f905e161a41fc1bd010d20f61b2837690770e643a64839802a10b42a548098252111c22483bf101120de0cc849e86e70dcc0f44835885201f2419c45308aa14b2418c15302e51d561b1839b0ea920be253857e905b0274365c2bf05721b2a415c5670ee70e543b9453185ae0b64298482987c61ce2413c36307361fea412c2ad05e9208e11e81ab04852086143823a903f17a400580090b3920761ec83df02020cd403046c982721b2240dc45503ba136240cc435098a140a40bc10f018106d60f981b503e9205604b81df03cd204e2488043062d2046005800d0069203e09480d88193026c064480d896213742f5480b89521aa2404c34103a9201e17f82ad05952016253867490071274158834705dd05d6015802f0b7a04f40ba411d810a022408e844881bf200c042808901621132045c36503b6026406f808a90070214044844a803314e400c480187ee106422342bb85761ffe1f383748ffb0ed43e347fb81360de2361c3b10d85053e22d814f08dd1fe6157833305951fde258869e8feb0d941ba47f386c61bd23f8c4b10c191fbe1db86c28fd71fac1ea47ed894e1aa23f5c11307b91fa60b484808f8b07843e247e7889e118a3f2c00b0aa51f8e0058596826f04dc36547e189ba1a7a3efc14b0e411f761e1848909d90bee15e82fa8fb704c40ce47d9803205d23ebc3630cf51f5615e83788fa70914279436986d202641bb47d188a219d2125c1db049602740f347cf801a002401b47cd86921bb2299c2b506f10fb61f883ed0a6508c610c81db04610dc60f484d306e2118a3e5c4db0d091f261f183650e710d9e1b383690a591ce61d387388f8f02e41c5436f86de1362124c0b903f508c6124813b03c906260c482308f8b09bc0f947c3890611e23e0c45109b1153e06f86ca807f179400680090016152a000c03f0002153a3dfc44f08a21a0425d86828f7b076c26c47bb87da0afc1ba47b986ca0e0230ec215043218723dbc219041618622d7c2470b5d1ed621a8437001912ae2ac84ab0aed1ece08980ea8f63070c0e381328f5f0594240478f8336127a3c4c34909391c1601c80350719174e08980e88b9f01dc21d45cb80ea01c421d45c7822e030a023c083008d170e25484b10d3116fe2c585f700c116ee05e81fa87cb152c1f2859c8b6f017407445b3807200dc24045a7825e169a2d7c1db04261d9a2d5c32b0565169e0d48144841b0784135820d0da910fe1cb843e802b15cc00a45a58ade16aa2d0c56b0b49163e2c785c28b3b15ec2dd45978b1616fa2c1c5930b6d15de2c385ae8ae315c42d345678aca16722aec5830b4115662bf85968aa7159c2ac454d8ada154a2a5c5770a991516138870480fb158c03e43618ac2152a019c021006500a62ad80288103005c2a24025804a0d82023c021008d011601080448033020400c403d810200f2020c081008100660158018807b00ac01e40418056010203ec55d00f90036006807c8017002c03e4009801201f200ac5b3002916ae2d580148b4b169400a45c38b9e00522ddc5bb002916fe2e580148b6f174c00a45af8b8e00522d3c5af002916762ce80148b43170c00a45978b7e00522acc5a10029154e2d380148a9b16dc00a454b8b2e0052039c073002901c60388014807300e400a4037806e0052019c033002900a601480148a8b156400a407580ea005201ac0350029013e2a6804e8003153400045358aa614d22a1c5530a9514f62a9853c809f151402745378a86013a000c537000114d629a80008dbf00b436f4155805e0552399c0390e6503d611780f48e6308bc3c442c1843e1de20a0c01d028100fe00f82c08033006401f403d803200f2020c01900810d860d4878e804f009c398435f81120d8217ac03905e90bbe01c82ee85e700e417942f180720bc2166c0270599011e019804686bb02241af41d581120d72050c0230141021e04381d48d7f144c35f404580660112095c08502551b8e01c86e2818300d406040c3806a030a0b5c03702d5031601a80c48593009c16440a38046)) (q (ReplayFast.packedGroup 6 0xe7e26d86a50b8e1a4c38280f50c7e137434e8627073e09f414386610b5e19321cfc4dd09b61a7438286a50b8e1a4c07a863f0d7213f427f84c10fbe0e7a364c28d07291ae638a86c909fa130c35c40f589b6137434e80f50cf21c5439d84c309fa09fc398473b89b61ae427582810e6314ac3304715886a1b5e26084fa8d73136c27f86b9086e13aa1cac4c309f903d6227839509fe13ec13481c9098213ac140828b0cc2193436b8615041a189c07a8714872b0e541b1840906fe0b6416b8409072a113c2fc858d0eae1b7c237470589ba136c2fb46fd83921332379c2e107111b5e10281d90dad171e26d86a509ba1a742e386fd09f6072437984eb09821662379c26909b61bcc33c84dd0d3a138c140828f022a042c14586610642193431582050e0a1b5c30a4705889e1c1438ac7290cd51c1639885af0c4d1bf626d86f30cf20d8c26e869d089e109c08c84eb051a0a2437cc62b09b1171e26d84dd0d3a13f427f8427085213ac261859889d70004005800d0012163a1cfc0010812136c33c83630d4a13740fc8201044a13ac2748227008a18542e3839f002219ac17a86f5862e0c6419b82ce8de71c3400083b308460e2c27d83890da3045437146c980020a3c146831f0016003400481dd078a13ac0fe46b9886a13fa2ffc1c7012d17ee05f838a812f000404b45f78b321a72265c001086e1ed400580090b2600dc01a82008993132403d84ca867f0eb4364401d803a0cfa298c0310a6117be1a887888bdb12ec24045e1837e1f6a042c347010915ce09785728baf024440b455d8002002c004800d0ab91696000800b001200342d24599894e1aaa2bfc6f30701158e048856287030004004800d0016031a190c63f09b618f218fc0010e29025e005832080db025c0f44001800217b426f85fb09ba01b2107c01101d107de04d820903cd056e0ad81f882f705bc08ec00f0141020e1e9823c8003000404185f6800300042ff40df84fa1cd2067c1d90f3d020e258808281130524099408585620bc2041c4db0bf501be10781f6800300042fd85d700db14642fb406b8262090a02bc21d0f01014e19583d480a3121c35c40018b321d042718089010a1b44224840901be0e4c041806d00d601bc02b811d09be0c7c01f836b000201442bf85e107021cf402980a50bde025425d80cf090211e40bd849a8da30fdc3af46c98436062c04d86f88bd308040bd81fa8bcb039c12045e381ce0f7208ec5e3084604721a2c3990689176606c80d7011a03122eac319104a0c6a1cfc39f0e79172e25886368b7f03cc07545b382c211ea2cac4c704fe13f22c9c5d90016002400685a08b17147433085110d651476282851d0cc5161e330864d0eee18fa2b3c2df0071157e2ea800b001a00242b3440183b21c92001c00310390f1600188108643000c3e74073800601ca155c0030b9501c60018070806b000c01a4075800601d201bc003006d077600187048073000c01c40c7800616ca058c0030801029e00186fc80ff000c36840618006018202ac1d909b1000606f836307320c84044808500da01ac03783bf0baa026c39d83e100ae1124063803f0812029c000837e80a71d341b1837907c20af42f680550bca015c2f483ef00a5015e04480850ea1015602b805389be17ea028c05500a601442df806f00d601b401f836b016210241c9837d078a17541bf8381014e000604d82f706d60c843b183e707d60de415587d30b2a01fc2af81e703d6077419f80008aff01bc035806d007e0dac20483930de908fe08080f9047d15ee07b80e88ae706a40ce456f84161d8219fc2bf05721b22066c383067e0e02063c381019a031a08dc21d04e21e0200bc003006e00d40ec81db0b42177c2a64007827207740f4400584fa08740ff4003800e0014001811b002e165a2b6c09b0a9515ae25f88368acb12ec27e4563821e030a127c24f027e07aa2b0c2f10721156e05f82008aa703a41ec454386d6150a2a5c13d0eba135437542b7856e114c2314543882a0e021f2c28709f907861b5840b0701046e08d857f000e000c00284b103c10f1e1b184d8868b0d8c1c1425387aa05061a8849c8243130421885028237001c002800309ba165c26f85190b1d042613e870c80fb0a1c2814017802e001c00280030a4e143429285a50b2615ec397827d00fa10a421184fd038e07e4100821f0185033608d873e80fb109c41a405786ca0fa41bb402188b6136200bc0210af6005c295856e8047150c0a04021802e15bc003800500060084290858e804300842c980170ade144426d858a80430f1c2b28003000e00140848015076a108c27d84ff00ae07241298021019a02dc03e844a80430ed42b18023004203441c781210dc5094e2b583c70aca000c0038005021200541da81d9002e15bc102802300421db406a4109868a136c0844057802e15bc2b58057000e0014001826904d613fc27e854d084e10a420e83e48277066414482428213001c00280030b1e005c2b78253068a001c0028003078e15941be83c1021208bc2a9856b03b2081426e87670afd04de09d8136868b005c003800500060d12084c0230042000c06a80d9021203121e3c017000e001400183c7068b165c293856e80fb0d1403e43e58f661c4403e43c7802e15bc0018005000e136c2c782530ad60764102818a8313) (ReplayFast.packedGroup 6 0x197a461c8c30a32148432f48c587320dd2461c6610a4e1aba067c6770c7a033c30944ab86a2003207cc0f9011212ac1e788b30232009c2f7800c9183002c45fc4eb00122202285c50b0d26145c330450b8a16142432b48bb80f2044437683de81f3022415a8737004e004407c888507be136c45d88bd87ee1afa45dc3f707c210b426d88b98d6a22de3a7880489570224013873700220f7c07cc0f9022203a2044c4650956022439b84a304720f7245ac48909a112ae23284ab0111226e32781db03cd12ae39b889b1166094c39b84aa9167072424e408988ca0222447c6d9111e0f521a4c0090692178a458c39107120eec2eb48af87320052456c4cf070122ae45386b30a1a1aba454c5070a42198a2edc1db0bb5226603d8290911f1bb415780748e5718fc33c80cf0c2918b610586408c3710ac00685b7801207721edc61b1119030e04880c281131cdc4478088853322042c742938e6e0f52131c62d0c7a081432f40898e6e226c19b808904c60f6c2db829311321cac185829909b61afe35f88258d2a149435846c5894e191a2dbc73711361b14255c29707b90f6e39b889b07b6226414b83d5083622421edc7370d8a0a5c1ed800d001212ac2754297801a00242db82ce84c7121439b808900ee07240e281bb07ba1cac186888504c6136c14b429989e60a6422642978902125c2798825052e0602131c0770e6e0f74442820f89e6098c07b820f059d229e28c85070d612296330852b0d25224e40586ae9123224c35985130d251cae16682d1002216da19bc309066e0b42242c2ff055a0b32233c6b30593145433040899122004c395808908ce08d4452800b01ca04641eb86ed064a066c164849f090a1342452c1c50a3b0654099423585120a2c00540898e56224400982cf0e6e0b3402f83d50232002c18f8195046a124c04442358232002c14482730a3a0f7411a84f291471fb434d472b88ca1caa1cfc1c9073d1cae00982cf0e6e017439548a18fee1aca395c72b1137046408883d68e57003c44d458b91261caa28dc58b0d62146c359489188ca224207dc4a90d5d035606a80d701f6028244fc4a90d1d227618582ff0711146e28d86949123224403c8737001e004c167805d113703a41ee43db88620f6a44cc73707b9162e2c588990d5d162e282850f0d25147628e858a91331424348472b8cd619e4355872b0d4915562aa869908ae1a5a449c5071125225e35588958e161a92449c51f0d2922462328890881f19dc207869091231cdc278888f87ba08d42798884911b114423146cf8d9e1a2a445c611094e1832444c5210a3e195a36ac1d90da9221e40886af0a4a1a4a442c5c30bed220e23282ce910312c42ac487f822a043c12140c5821e0244062426580ba017c132487d884a108442dc00b10b521ee19b833b089921e60e882790549147628e865f0a161ac22e5c5cb0c7d14ee1c4838b05da02dc1e2403d8a7600f2437c4b10c7d153e243847a81bb03742a7463b8c76129c31b471b886e10d404b44f98226090c3cc81ab033d132e38d8435086e132c27e828d0701132e38d8435098e13e4265471b8e361cbc27f828d051e21ba1c7c0b9076a0e3c38684fb051e1b8a43bc0b910eb087c0ff4873851a0a3c0064871884e13ea402c8050ce521be29385a490db20dc339486b85d600e2434c55910cf129c2bb4865875a0ea4303455b851e156a431c5ff08fd218610e870290bf09c411e485d814e13ca42dc009001a160a42cc6ad094e1a7a42bc4bf097a0f1242ac5270cc5214e21b80bf08ee0e42428c4a90aed005600680090016005229cc525103d010629c804083af12c435241ad830e06140d681d6909706b4043484587b20f54070832500c1151e12d8546832f065c0054841898e13f233ac4a90ce9095e12b825500c120e612e825b00c120de2588678800709c40fc40018002000a005c001001500260008008801b000400640b1800202c2399c0010e65029e00080a680ff000403f404580020112371c0010dc501860008060906b20bc34e84db0d3520be26f84dd0d5d0796000823b047a064c0708060834b04fc0d281e488fb000404b8009001a002c01c847c8ee30e743b848258362051a3f1c001001a1f8a350c001086210cc350481d89fa17fc1004339888e112c19c81d48fcb000400687e48da300040fe847f0da211ea40bc34b07be1bec1ea80f90e61204628c851f0d211e6608c8798901f071c0b5419d894612740e1819c8b17162c35740bd817a08023d8c1430f611f6e26385028e63043c39847b582321ed23e9c0e104811f3e0c9849e8f83108437947b582220f623d9c12908951e7e3ef82008e870d8c3a140bb817601c23c4c115012502be05780708eef045c08c81fa8edb057c39a4767823211ec23c834d063d1d860d8823a8e7b0e5c39e475f86560bba3aec3350659186e323813d0c351d5e1ef83d501f203a23a8c3890e830fbc1c5473f80b6101a39dc4b10c8d1cc604880e887df000427f86d109f50f16000800907890fa61f783e90cf90c1605980a101b10c06180830506790d760ca823a86830d04198835c8e0b1cdc1ef83d501f20cec20346b981fa099a2e3c3c70cf116be1b18400873f070424f40f589b61a942e386930e0a03d431f839f044a16bc27e84ff03f207ec26081170bfd16be26d827d0e61))) (q (q (ReplayFast.packedGroup 6 0x18439b8140821b04340b6412d889e1ca2067c48309120b42062c0c501060f3c067842d085604b424784890b9e0a52096c0830676119416840cf818a136c09684330862020c1e7833b08ca0b3c067800c82832384442412d818a136c06280830676119409684ab059e0b4424488d3064104b62328083079e009c18480cf8c062212062c083019e0fdc062842d0d7d031604180cf07ee1ad406283e1056a119445b410d837e04b2062c0c50026020c1e780890d9a05043018309001a10cc08683d7033a06ac0d382a303950f5e219819300fe146a062c8d90107020c26d80c48643221424182c50b150c361a884ce8613106c20f800c8587147c34542af847606dc14f41b38a161acc34a85230cc5020e04182af07aa020c1578011036603141ee87eb0af613ca062c083055e030c06240f981f2191a0d9c083055e02241ee87eb01c2033c23284f304b2094c21884fd001a131c0d94253841e1ac428a865e841f143442a41cb83961ac432f85170d21072e0e585110a1e195a0e5c6950a52198a0d9c4950586018412d84f282f3067c0df81c3090104b60dc81b2825709540c6861881a306340bc81b2819f119427040c38fd6094c301800c8107020c06184db018b119444240838186033c044808301a21b641ea83d9108a039411b81b109fe0ca406780c50a3a0f6a062c32900e6031424f40d18186136c04480cf025a119409581ca8107030c067808909b6020c06883d4818b134445a84830ff1020e04480cf0f0e119404181ca8187033c04480c3041e220c17f84df01890bfe455841d110d083e279872b1155031639b80c48397178c14c412d89e20f4c31140d186660792062c3dd046e128a061c0c3019e1f3423284850112125c24a84c9061222ac279825b04b2160c468873707ae106c1ee800b046e05640e5817d0265030e067832101c203943e6800f08ca121404482b5092e1254185830d05fe23744348409086210740058195047609144428849025a028406180c501a2083c19f888a90d322742c147cd819e119444787cd0bc621a22c1c3d507b20ccc0708060890b033c04484850f4215ac2c1819b0016165e07282428b07121445d8465019e23242cb850d0b05220e1ea83331105232639b85e2917702242b248b9869a0d44240489d832208ec12d8884890b11940678089059e0b3439b848500be12342f187eb07aa052444e88690a3a106c1a8888509021e2c12c88d0914b129c32c451d8a3a0594005489d886221a428e8475046520fe0c8813282f305e40e54731827a189a395c797110d1bb6039807500e222b2311c19b0485147628e800a8b9f127430184d08257119439b40cf819e136c09544ab80f6173a095c12b1122033c23282cd06160b3c02e8737066e009c09580890e621bb422681290c46228428384ab0e55188e11086228e6304ac233462383f61cc41ee412b8256136c067420d8c461964106863682570224067879708ca0b3c166805d00be124c44e84ff09fa0994219883f053e0a8c116812a913b1e5c444c8891149033e23280ce900b146447247c581521f123cdc097078a07fa376c41911391b1e0488034881f103c35843d7883e0f5c083844884a70ca41294619839e06ca1edc19707b5050619481408c130ca420d83d487b7127c2ff88c909a10c861ec83dd08621bb2165c6090cee0e6c309429781ee1e6a149c37901de0dd2119c3810f5e031a067c027019e01e43f586ed064a220a107c677100a18f2067c20f019d02360468034841f009c39b83db07a9033e165802701120a4c30c841d0836106437683dd019e1b1c24b40cf81b613bc15a82cf059a0cdc14b805d0616123439888b909e611341078245025208cc3258321019e1ac2119c7b70466216230cc0270526022430c84970e6e0f7435f8431085a1b1e06186c69103149436748058eaa184a363c62b0aaa0f1c40246198d7e0b2c013829308621bb41ee82970b2a083a301c49d0386128a165c885110e0b2c45545f38416086c30142cb804e107436382cb07aa0f641858309064a111408380f3050617cc03043db804e0b3c39b805d00be0f6a2f9c4c3031f063c24f45d389d609ae0058880818709ac0af81f90402088c06143db87ba174c007819c819f09bc067423387b617cc1198637027a186245cc16904011af634883a70c2512ae326826f0c7d0f6e32383db0c910b2e3fc82cb06760f52141c00901d109ae04b83c5040103e613586588113119407c88db0506022414ac4db11090a1620d83528113119407c88db01120a0e15784a3073e1af411c83df023212aa044c08906760b44185833711b60ab415780f907c20ad445d888507ee233447384c9050622e41428273001a10ac1a9428580fe096c14a81c107120f44120428385060a1445c48e791ba22e2466c8b9119a0e22472c5270cc1238e105863691c3064c25148bb823222ea3e8c7d10ce5186e2b58884850b0a141c4842b0016186a46fc42d11ba1b8c27d48dd885a0e2246dc08911b3119401348d7873e064c24f84a30652134246ac115078903e623280f8918b0d8c46248d3879e12741a884d091a3234428985150cad234634a852b0cc5233e1fc8060919b0464215831f001a072424048a986c619e2233c8a908cd232e0e484fa85370a6c22548c9826601ca304c3ad07321822463c6910a56) (ReplayFast.packedGroup 6 0x136c0d945218a4203d22a9c4dd0e75148629086450a46190a290c1db078e19c42918652834b010435181a50a42113c22b869b0d52137c45587070e5511ae384846b070515462a8885c834b0104351855309de069429045538082230a290c0410b16192a1bbc09d06ed0fc608c83f08a3712ec27d842709fa04641cf838089f312d42f144a181ce1282157c273055d124e00688c087e301dc27c43ef8e862012076c4c301d90e3e214884286a7087443c432188460e3a18bc41d09f50c1e29386568537108c43e4107820e16fa135c09d07e220ea0d2c44f1069055e22b87bb034a1bdc297806902ae1c2a020c4db09ba0102106c6030ae6128a020c20d04d601043d682d30d3a1c8c352404184d61a94106804105361ab434e844f077a13b411086628537119c07a826b841a09ac37e83b307160fbc3d6426b841a010413584b10d2e0a6c339866705aa1bf43b583210d310a6e14d878885870f0411684ec85370ef4276822d045601143cb8733108609fc415829b062e0d64006802684d712c42908658849b085c2b6420d912203d40ebc4b10585072e1db81ab022204540e583de8317002400687570ec2017419a85528083010426d804109ba075c02084dd031508161e2800901a9062e020874503160c1c1a9418b84d618ac3a280410316124c102869d0c4e18fc10381530b32146c2c342058082124c31584b10ce60d8c3788699064208320c5c6ad04d618ac3a280410962191c33386370ce60b54126876b0d320c8432c820511121e5c24b84fb09860a4408583390782062c306426b8e8a13ec13586dd074109ae2e1870704d51f360048558860f0c1c1db83ef07111d1602088910e8a1eb416986fd0e461a723a2c6fd0c9a1a743a286788f13141c34f46fd8a0e1fda356c69d0cd604b433c420d841a191a1a9c4ff0dfa13ec1a98715039206aa32fc2bd0cd9154619283f507a9146e27f84fb09821ab2190c4ff09f609fc14084c101e7002428d404180820c842a8852b01e61e22295c7cd0d2214ac32f84fb09fe13043c147cd8a4e195c27d84ff098613042cec2810016002400685250b391cae3c1872a8aa3230c02085510e561d0c3c145518aa20c823a1c5190d590c863a183210e8601043e6849111461d6c44046578a4a195a3e6c7430f13137c24a46fd89f61bf427f47439126010444388c30e861cbc3c487918a321aaa3c4c78908ae146433147898a321a923a1c74309f51bf639b86fc803b027400e41f3815607ca3c1c27f05020b9a3b0c34b06591d6e27d83f707aa0d2c37e84fe892f01e444c432189be125a079c3f7064213ec26084c301e60f623a2c44f0b051d0e39b86fd0e191d061a7834b056601d239fc07900ee133239bc34f102d09ae27f81c904d50e8627f81c907411c1e26087a284d721cc147826a8dbb130444245038222140a356c27f050213aa34ac00d04d7002413546638c9a19e43a1863e8aa30ca402084c109390a0e145833700e103ce08380f3050514fe1cc86788a37002c00685588a2b0a3427e43db87261ad446e842d0e810e8614784ea86a710b408a811107be0c1c0e540ed8f1e01ca061c32b0185032e21684fa816702cc01a404187920d4c24b849502e20bdc45584ef0a2a17f42c885d10d621a7c412820f0a4a154430b851b043619ec1d0809b0a7e1d6c00382bf05720f6c35684af009e03c40768815019614b4020462f848a096444d461983b6193a2f1c4b30bc614ba187c30f01b1178e00381e906ce11841bc401d813200721bdc4b306f514561a985150a1a1a6a28ac353092a22ac28685150cbe144c34887ed07b70fdc04183db10b9146e1fb83b10a35162e33b858386c61ef228dc4190a3515ee0c985e48ac306fc098816e8aa308a402183f702520efc39683211002106c20f85d910f20f12232c2150cb50f6e1ad83da87e7119414c404f809e15441f941d783ae1a5a28dc44306060e2228bc3f506b6110a287c7d301c2070411e450b873e0a92278c00d103d134612b827305450dc61b884d886f70dec1ba809d0e8912ae1148129054d128619b87890011121636e84a088db039c19b8707048610bc0cc800888cb13c43c3832504ad0ff612b81e487f300243f2407f8a8e01fa1edc32506790f5e12c84f2879f1164236430787220c1c1c541ef873a0b540f7878282ef082c317415182a205da1a4c3490db10d4e26f88aa826713c40cd81330652127c0e384d086470f641ea80e10646018219bc0e70db2208c11e83df039a040419a84068003208c000432784aa1e2c41f4001800208f2190c449061e111a173c0090fc50b3e0e6884484cf08042d0425b873e1e420e6c3f5119d05163b08144839702141c841ab801a0f142b0419184e221d2074c3270019034602f873e819f06c413340c587be039c0c8818d00720b9c0a0408989062212041c0d10112020c19d80ce8113022406284ff01d1050600680e507bd03a604188bd115503460a084db018a022427f84650e6e020c19d82cf018a05041ef83f707fa0044168830b100e0f8415a80d1071203a435a80790b9e22da068c4650e6e020c19d82cf018a05041ef807f066e201c044825b11c2039424b84c906a600340e680d082831194041833b059e0044168830b066e1cdc062870507be0fe40a080e9020e112a0a0c08306761194062870507f2)) (q (ReplayFast.packedGroup 6 0x136c029817901ca039c11c86cd024105e600084890906136c02983df07b20cd41958407073e03fc2508071024300d409040e989b6014c00085f10183031418f86e308f500de01b803908fd014e000805309b60cdc0bc80e900f20bb41c483910776030411081f909ba139c0b387050e8211e2074c4db02f2137444280e9000105e600084db02f206ae26e824c831b0ba42ab417982f212120c1c22b02c207440c141798002136c19b814102f204ac2b58489039905e626d84830255014e00084dd0356014c26d83370e0a063403c82ed0f420e241c88179077603042738748831b00040d584db066e1374382805301d205e419687a906ba22b20bcc0d10dda21ac1598335080e05e411f40e9866e05042b580cf801a002c01a40538db20f541ec805305da03a41a588b10e9600d2029c6d907b2136c07080e500a622b40c6823b019e1474435838909ce06ca029c3d901c203941ea86d900a60c9401a81e5019e14720d5c1ab09ba000426d824d8f422212074c07b00f203a41ea423383b218da0d5c00109b60cdc1968233091206ac3d4812b047622b40d981950acd08ce26d84dd046506ae26d81aa82570cdc0a0856b001a002c01c812a8467221419b84dd000205042b581cd801a04820d9c47f08f2071c26741ab89ba221419b84dd000205040298121091204ac01c817f8f1e12fc005412b90c608ca090c2ef046612fc2e940cb88f60594098859708f9031623f85ff08f1009624582ef0dca0092047c34b068e11e2020c47b069e11fa012c2ef006e11fa000c00109ba136c065841d09f601043cb86dd05160a2411a800d117d000606584e3000206cc20c80408003137426d80cb011e10641d987ad0716000409580c50de6145c1e282730049031620c838b0002048404283f5039a095c062823b04e209cc1e181ab02520d0c225412b811e032c20c84dd09b604ac44288d7059d04ae20c812a8003039408a8000826719b434f8629049a185a095c1331109023e26e84db01960c9c047817f0812106c20f825b077a172c249812b050a13a4157825707ea1134094864284b7137412d827301e600542ae85af0b25096e26e84db0506172c24c886d0eaa1fc20bfc3270196137426d817f077a145c012827504e6124c1ac84430b160732012c25700020cdc12d823b01ca0384264802484b711041fe417f89ba0c9c26d80cb110a0b440bf827507e505fe168825a811f032c13882210e3e07e40bf808f0836107c3cd408f844209c40658299011e04a41df851704ae0a820bfc1bf0372090c15281290ac5023e1108271019613740008299011e0b0c09483c102fe036214cc0010ac607ea099c44100020cdc07081e505e6033c09982988883017c1fa8844864f136c2334285877a161c161850882570d6c220825709a2143c0304025804a0184193812b05320a14249464390da1d543f8861485b70034005800910a10a161ac82db01d20a12304c41f02810c8e2af83f901e60934290418d8db206540c6832300e513460e784d089330b0c1168129078217640bfc49902fe0a9217fc22d02520bfa2bdc3630c610b461fa81cd04ae235c0e6857b0f0e0b421f9c6d900a60fca0fbc1d903ed096e36c8609108a0b44005825b036204ca179c32b00a623840e642d185320cac02983f505a212742d5874105e5162e46b888485071ab4352414181aa039419b862300e1035603b80790281032e06a85bf085a032c02041cb84ee13fa065c42d09b61d4414180cb09fe0a2414386e30b16072a141c0790db60a2c141873e8be301e4196458b8696162a2e2c13d06e115062c285c50be215022f1c57d0b7a17ac2a04035807200d41c845df8c7e076431f8615049308243b440ed8172089c07682488bab185434e8627049a19aa2e3c0bf0789162e45883de874f0e8c1d3860687870e241c58085078515c61ef875d07b1121626d843f89ba22121e1c5d707bd05260d8814882430e2404283d481db0c7c0fe40d581aa137433984db106d035626e82950ae2138c0d284db0b7e09dc27f848501da04ec09084090b16003427883c50b06002421f8773006614842af822d078603522dfc4db1121162e076800b046a0a0a090c0ed02420a0c2ae4583812e0f142ef8592879f208c0cf42d785ae0f3a09dc433051613fa076c0ed01ce04ea141c0e50c460a0a2b9c289046a0a2c00687cc850701dc21981410505148e144828b0b490506195814081db130c0cc80ed06561292242c43102420ca4260848481271e6441186b901250cb603b80e507b20f7c19a87a901a2101c12080ff0942148c1968013033d148e195819b00e10bfe1e085d8834b06940d986a30c96162c227869b09be0bfa0d9c1a50366148c20e84db0b061a9425885728b07136c227858309ba141c34e458784561e122c1c44f0fc115ce26e86968a47154c26d81db034a06cc2e3841d03b60f1c283867a8a1301142ea41b3834a06cc26d85830d1a1a9429185730a121a9a2b9c431086615cc2ae45238d4a1a34291865a8b07136c2c1844f09ba1a7434f85090d15160e21884330ae2113c2b6857384fe13f426184dd0aa915c626d88888adb0024006800b09ba15620d9c1a5036615b42b8867b0a2619c22b8c5830aa7136c2a9864c8adb10c421980f509ba1a542e1839584fe0e52290c009001a002c2b841b38a42) (ReplayFast.packedGroup 6 0x62e26c881b03d6077c29682510a5d028e24580a282f3045c0a3416186ca055e34384b10cfd051e21c8029087504ee1b283630cdd04460b081d1030d03ee1718355062903a63c081630da101b610d81df00d9033e1c580b7019d035626e84db1141021632f869e805300a404280010a361212042c0d50e0e03a4014841d01aa1dec04284fb09fe130c173828b034903a606a87070052107406a80e902f10216014841d0e1a0334067811502221c4c37d83df07620212074c029083a0fdc07484ff01f6149c2a885a481f7051c01440d582761aa40ab80fb01aa00a420e875a82af04ec07482e702ae224a09dc13b0316072e2778790838b0a1c27f41ab801a00240058576831712a409dc0e90052107409d870d09f606ac06786e30696237c39b86fb07be0ed414385d6827704ec0c58029083a07140ea872f11c9071609d8029083a072c472418b8052107406a817987de13fa09dc029083a1d6c0ab8029062e03a420e80d50276062a0abc029083a13fc0a3c3f70f6904ee014841d01aa13fc1fb80e90276137c1a4822a81d300a420e8317039213fa068c28d09fd0336465870c8183131c27d4029805203340008565097613ec0608146819b0334014852b01d21a82066c029072a0592014c029085a13ec27f81c90356033c39b802504ee0592014c029019a000406a815702f20344444417989e2147c27541578b2a2222066c8870053136c0b284df02ae05e401480cd034905e606a859509fe16743c14157805205940ab81a509be033629280cc81d310cc21880e90a71055e21984310b2a0a0a014c02509be0f6c12d8285039609642188433039a05e407480f305ce160c00484f1002a15741b08081005215dc1b1820b002e09ac0e28156850b00940b2425b804a035409d825b0b2a072c141c0e90a720b9a12dc25b09fa0a2429182e70a5213c212dc4c7060e0b9a12bc2b105dd0956429855a849b0eb41d2860a8357045408881ab0df5033e00480ce82d704c40b541d583aa1a9211fc20b0c6101a629b852f0a6a01a405581b4847b137c36241a98352067a11cc1630a9d033611c868e80d301a429680ab019908e633886450d160d8c0dc4235806200b41a285b081f303e431b422b846a00344338572844b19a415e869a83cb1b0434541d58d56115c33141c588221d920e0c48b0195030600084c3086610c421681c5038203042f684a509121d7a0e6c27f04b208ec0e184fc837311443de41ab83560f7a0d9c7e70d3906ae1a382b10ae1064611487a6831b1aac228869c830709fc261850082ff1cfc28141798016065411a823a82cb0c1c4634149898e16ca0a3c43108660e020a0c28d108104862b1820081d310c4219800c81ab10c438c40d18866210a065c4bf0b65028e0b182250da21e02041c4bf09490096012813b010502261458052810700940008083085a10c404484890196028c06380088197004c00582ef098e1eba051c0250106000404484830862031c06a4089804a020c21880010196022400482890145032e0058235098e032a044c025010610c40008089018f0a244204089801a00da041c0250002031c068808301121c6400540898002120c0688001004a031c04480d5801a0e0407984bb10cd03460008025018e1c6400440c785121f6a041c0830016022600087190049020e0128001006e020c06087db0019020e26282e908f1014e03b812a804b014c01284db083e2242012c00100a6020c01284db0112031c241856b0f42124a063c0930182031421d82eb070a11b40bf81dc8113000420c841b0112122c24184890ad6011c04b83c50646064417f408988360304062817f083603a406a402589b60004044800100a6024c06088ad018e1c9c06880c501060484009851d02ca090c11d84dd07a20f4c12b81490456061c1808025059a10641af833c824300040298093018222b40638727018a00e40a082df0476000404182c304aa13740a381830b861752051c0c70e4d024e1a6835108f1020e26d80530106137404980e50232188c44240938002028c04184dd0c36002a041c0010146014c090848302f215ac24980e5012601c4195849d010611cc2d5417982420224000412189ba04820a0c43b10d60312090c1210146014c0008885028210ec06280c108da21aa0a0c8850242000402980e50232024c01b832b0fd61ea411e4093822e0464049412b879e090a090c0010146014c20f80c50182035421f80e9897e06642528727065600e206ac41f0612002401b40d1837a06e423d40c7837e070c23d40a389b600040298351069a1f0c05180e91109028e0008053069a0d4423c87a10856106c03d807901060634155834901a21ea40cf85e480a7136c00081ab090a014c00080a30242122426d80c709ce0ce4085817e818f05040bf40a380020484244848300a6136c22081d50146031c2b58008818f031c25f8492818f0be406340a3859e016c26d807701aa182403884a10216028c1e0844a8243014c26d80010242182413a83268243030409540e986520482029c4db00a603a421f4121897a1b9a074c7a10001014e02980e9024209d4139800a8243136c00081210906221407484db00020cb40bf412180a6136c00080c104ea0cb2074c053000203a413a82730182048445640e989b600040748483110a048600084890906)))) (q (q (q (ReplayFast.packedGroup 6 0xa642a984b9005219fc119857d0b7a17ac34b826709b2116422d80dd0bb50a660d385c2818f210414c40c18182031c0c54317884a17ea0f2c43503c90c362aa84d904cf00a4133430984460c22062c38d071202dc062430981721c0a183c27904f6002a087c2170c2903ae075810f001d03ae363810f01d50c06176838885ff1b440fc42bb8576118a00bc3b5002d0be61f58374802f087c1734005800a005c27f417d85ca05f217ac45f06e50bce41d837506d220b2178c16300ae087436842ef844213b2175c2e50f250abe09c82af10350ba61b286f8847b08f432442bb83c613620f4c1df013207a2157c4d309ae0dc201cc0390d920a660c584fe82fb0ec40be428f873a0a6212ec02904b905fe089817e83e707640f941ed83da132a073c3a9055d01c6147888680a701c402940e380521efa038c0e300e1027e04f80708143039c038401180220282075c01101d5003e00780ea855f0d9415d428f91560a2e3648212815b105c0568758845f004c17a41bb872a13ec27f84c1050208ba01cc6c9051e00e20d3c15b05160a2401c415b89fe13f4261818a81970a9c0dd82a08123032c048410787160e441d882f0818704a41df84448123002c25e857e80ff09c4423854504b20abc14f82a10102069c38f815b012201c40cf810700fe030a0ddc1bb1095073605c822d03990b9e05c81cc85c702942a142db80b202542a540ed844e0eec3e386bb01da16ec16d40ed87761aec17687c7023203b216dc86b070e1dfa05ac0b50e0509361268716818313fc38c80c10516002a12ec287038a13f41a8873f099a20740e188210486097404880ea85a312a434142cd884613ea00ac3a70e720dd400a860c856701e409184250671042e085833885370a6c34742b18982130c005429b8c221f2434142838e360c3213ac3ff014d09a63bc800a84cf0d9433f424f89fa046427d424d876e122417287ef06a20542120c4ff0502002a0dec1bd048109260a384fc837b086c300861d0f6e080c0de850d0c5106f6094827d037a0a92109c72f071e084a0dec27d0e5e0e3c27e8427037a002a120c5250c4108e609483bf0899010602084788427109c00542118e2a1b243b7800a840b17bc005418b884e062a0a3c351028d037625b80dc831710a400540f1869a045c00540ab82761ef2036c213027a113c231824f03d20cbc15c84d70315001e1d6809b043612d40038379067e135c05540078136086c003846100da07ac07886ca83eb152424f41f1897a1e920f7c21d0e3d079621b800a83bb0dd426e81e4836b0764124419b833609020d5c45906dd0016140827f000905f61c4842102a30e341418388829f093435e40c58126031209ac8650c260eac3344105822e1762079c4bd097e002a03ac275001501ce0be82a680e301c403a807300150336198849c815703c427c40a9845a0eec2764097882a1a1a043c0a7054102060d38086806f08e401b816300a21b8c08a81fc802f10dc21a8016807f00b401787090b4500e600584270dad00d61b284150e7900ce147800a802b0af4303400d88460332005c033002a03ca004c0170aba0034158885b0012002c01c82b280670ac442d800b0012003401c8017040a157200bc22f05ce00142d280170a22216a002c00b001a0024040854d045e0b9c00283f904320f1404b80350daa00ca01ac22f05ce00141fc8009001a002c01a858f04320f1404b8269007e07641334081845e0b9c00283f90012003400580350b1e08640ed803f89be156422785c4806b08bc17380170a0a216a019c5a104e2080200bc00d0016002400a8559089e08bc173800507f2086400b85c48033054c108846f09aa07d40f8810508b211c40a781ef015202ac298852d0032054200ac22f05ce137c28c84ea800b00142d2822f0a4e0b9a002c00509e208bc29282e6800b08bc173850d000a0054006800b00120a6c01a4005845e0b9c0ee800d001600241b0803301020f1404b82b110b600a4002803f0b260dac00b820b09b206ac2ae845908b60b3414c81350a420b442af80a90f5601b41c181b5082e14c2168c3bf0e590b36158885b001a002c0048017005200fc1b584d9059a113c2ac41ab801600340048039012e17b423f81ab090e11442ac42cf816213ca166c2b110b60f1404b80050b26002c004800d002e00a401f836b09b208bc173820b03ba0dac006800b00120d840198081012e116414c852109220614114855f015211aa14cc41306d60b5414c87708567025c2f682da856308bc28682e6840b025c2f68204845f136c27584b10ad9081625381aa83bb0e4c005800d001200cc15980150736157c102800b001200340ee82b3002a0e5c290839b0abe080c113822f0b260fe4158848f091215642ae813d10610ac60ee800b001a00241598015006600e41c9839705621482159c393001a002c2db41dd80160024006839303ba22bc17342b189ba1bd2155c3b10e1d0a6636f8470850b096c3fa868685070e1c08b80c4817b0edc17284890712024c062811707190106407847e806f01441758163090e010411c80bd006e1dfc3d885c684d70ef42c341d583ca07541ba413b8fae00a409d425b8cd60af434e40df82be037a128c4b30da508ae1f4868707c61a4a0eac3a70cca0eac30541cd8f8e07f40fd842508420c7a0d2c1d90dd1) (ReplayFast.packedGroup 6 0xa0203ac0f900c61a22036c27300e9018e0ab850d0d0901662ca838f01f2011e262800a808b0d6c11c4041805a1ff201fc0390376097427f84c7031500d6014800905a100060eb8000805f187c01486288047008c0404025876a04a40174015811e095a001c4ff0eee0922000c06311220054000826b00c6119a000c001002a03740ab836509ba1a74001863f03b2009439286a4804b02f400a40038002005405e801509ba1a743988627000203740ab8365076e1634352844f103606cc25a84b3057201240368661039a043c0ab83650f7a07ac32682450319000600a84dd0d3a018c0018001091206241de84670b0e0b0c17787310bbd000e031801502ea000c1358890800705d403186b302ae19e426e869d0c4e000c30a839b004a1a9407a863f04420b8c0b04025802a018c001861509ba19e4454839b0d66025c1bf82d3008a05d42448891077a0bbc37a80130081000e00a8175045a000c3ee84dd0d3a1c843524003829600540ba822d0c4e22a426e869d0fba1a9422781530c7e000c3de8552802b137434e80590e62137434e866b002a00fc012815706ca096c2c6803501da19e41cb84b308c60adc25a845500920de201ac03f00c619ac012815711220f0400a82270d661a9401a804680b3005401f822700c600940ab866b0d66028c3528891006a0f04023c2e70cf100fe33584dd03aa009600a84dd0d3a0994398803f00c61acc1648189036e139c0008189002a088426e8265008e00942ea81290582016406b88570f460c1a0dbc4dd002a099416185d48313018c448401589ba1a740db81890c4e00542cc418982ea18fc0c48207045a05c4023866b09ba1a7403182db112106de31f800102ae0d9426e869d08021a920c4c4dd04b6185433583ab0312026c0ee41898c7e185426e869d031206dc31341d58c2a026c1d5825b03a9077600081d58dde055a0e5c0bb029103d637086a481bb09fc000406381ea137406e80630bed05ae24f81bf02d5037606e848901e9037633580dd0d260e8c014822b09ba0a120e0c0f701d5012604c809d009106de00a8294831b088438f8271052e217a0abc18d02ad05162d38144831b138c3e5417588ce03744444033851a00ca0b0c7df03f905563488677081e102c014868481231edc31282070c790126048806e80570124015837a82a3012401582f2800f00ac0248006829301241284137809200ac09b406d8056012403640198056012400c412380920a3a064c02b00921b2a034c02b009201a200ec04900560072027c049009d02ee0158832815f00ac1b340a980920fb2048c02b0a590206024853680df0124297404d8092055201fc18d04b6118a01bc48d012100c60db8080805f108c223402d88421094005402b815217240a880af0b3e01342e880a90b92048c2e0802f005a02ec01583090b52168c136806e8057048c2e080af0b3e02ec06285ad005616f41148037007d00ae05485c9075200ac01882fa807f168c01f80a90416172205dc0a9046a1722057c0a90b9208640ba81cb01750136026859f015e16c405485c90246170410c81ed007d013602685b9005216d41f180a90b9202bc2d88365024617043b1859b0612168c105803e809b02bc2d880a90b92048c2e0802b0062108c36185ad0752013424382fb0b79013605785b10246170421186c30b5a02a42e4804d0b36086c064404d876a052402640c9815217241d480c8818b123417283b9018902be05480ae82a3166c1d6821b019300ac01680c8824700bc01884708153137405485bc8177137c2e640af8b9200b40188344815312c426d85cc80cf0e643184065823e02bc0c8401589b6019c00a826b01510056032801500ce136c26e80d5091602ec16185070cf2096c4138614812f025c33c40bb89b602a60328890802b019c24580a900ca019c245824d01760bb40e0800b002a10bc2df812302a1005600a8123084a05461d98338802b136c26e822b02c200540ea40bb8916093426d80a309ba07043728479097a002c0a88393076602ec1158161002a077205dc701085e175c37f80ba80cf0c9c032c48b00c712ec119404d83ca14ea025c3e30ee9012602482c70be90126033806500c60134024804b0a1a17f429285e70a4e0a642ee85e304260e5417542138bfa03e41c7806700ca018c02680490096002c26082ea81bf037c10942c7901a0b1a175c4a70a810b1e26d85f8852f0a5c07540bf817e215a14cc4df0a3217e2144c48110ae07f2140c1d300c109fe1d882ea8397075c45381d709de230c13381d70396202c004c3950011060e21181830501072e133827f0396002607c838f09820022140c715071e002a0e5c4a9039509fe25484ef072a1e4207cc0f909f9099e40881d78a0e035426e80dd03ad09960518000836315ac00541af81aa18a410c86b081fb06c407e806082030d6c163831a80b30b0c1168129054a0a8413281af00c2040407e844d00b20c44023423389fa1d9c27d415789ba055a06ec4dd01b9042e03c810a81bb136c44280dd0a3612c407a41c9839223520ddc4fd09f60a240c5415b90e2093c28a800a81bb03740ad84e30b8620d206ec0dd04ee09fc13e82810c56062c00581bb04661314186423381ba03e613f818b09f5037606e80390529037606e84e31069037632c829901f2037428d85c281bb)) (q (ReplayFast.packedGroup 6 0x28c01380070022027c02d4007826200ec2e58639002204d42b480a301ea0964315808d04ea001a046c639089e004409a80a30ad202cc09c808d000f001c31a40b389b20df42bd408d814617cc07a8025010d00ee0468131013e18d4008813501460ebc01d8746813f03d4051850d00b21902046c00101ea080c08880a3004e03d4051808d007a021a046c0a30316021e28680d080ef035c082844680cb0c140c84047829e1272008c0a30be60044013c5250c690046051801106b2009c000804301ea0efc39681290406011c05b80fd0015011e03280a3000203d4101802700220d6c04383bf008604a406c872d00ee172c2488047030a050c04640778002010c1df80f50272028c39680a505a60d12032c00101ea080c051802700220d6c043835900860efc396812900ee002c05b809f00ca08bc0b7409f8002010c07a83bf0e5a028c0088359040604a4013835b010e01dc00580b701b202542e5881300ce15ec2994077808601dc0ac85d90b96030c05940118be6009c00080f50252080c04f801101fb074415240c385ba011a008c043077e1cb40948011022e00b42ec4011877e010c09480d90022030c07f817b00cb0efc0948043018a057416f80650bb1027e1df80430252036415281d300e6172c24881010632061418d806102860ab404f407381621132013c3bf0406000402180f50252036439681150bb206cc039831300221084016831f03a221ec0134073800203d4101835b06b2002c0e8831f004f061c0c080fd00e500461df804301860c6418980ff0922004401341b38002010c1df820301ea04a439681150bb20b841c3800b063e07440c38303089502d610c80b4835b18fc007864c8353054c05c419f87c220f40a940a1814205920c6c20900e905060c6806b105d02f6397827d017a050443b4195878e01ea0c6c0d5094e014a0c4c4d906ca02a20bfc0d50de201a20b3c16705fd05de09f800a8027134c009417589aa0bd201fc287007d05ce1e4840482d30f24201403587ba00d20b2c3d900690286050803481c3038401a40e581ca00d20b0c3fb0069057e20f803482af106c01a4155883200d20a9c3f70069053e194803482330cac01a410b864a00d2009c4d50025012610f82688037006c02440c98232042a00fc01f0191052e13c876c828b12341784141838e0a0a09fc3b10f81019e03380a280e301c407b4139847e01ea09bc79101a904d60bb807c8263238c02940d18c5a023a05ac1bd01b9011e16288128053011c232821b0c0a040c30e80f5040613941078039005200d4190865d0ca6115c394865100861c2c0a580b5051a03440ff8409014a1ee205ac1ad09222292023c10301ea02d4107815b0282011a05ac20301ea187410d80b50c0902e61ea803481231ff4016815f0172088c0fe400180020242097c00102a904ae000825280e300040384127800204d2087c001029d04360008224820700040b240f78002230a07ac00104c503b600088aa81d7000435f40e780020b2a071c001110d0376000862481b7000434840d580021aa2051c0010c79024e00086ae80fb0004334407b800219da03ac0010c2501a600086a280b7000424a405380021a6a026c0010935005600a84788027114c22a8068801f00042708001001e2084143804d04021e2c0df819f0146004c03a810c8027003c38e80db050e01341008821037e004c014803509ea014c0058819098a04ec03e840903160fa41e64053850e0134100800f0f16016a007c287009a08040078131037e08dc095400f809a014c0078287040211d41f2400f809a0a1c02985e904860804014817f001e05b403d881c80a70004026805300eb07bc4614053850e090c026820100a601d40bf881c80eb0a1c026820100a61dfc0b4800b00b701d40e24053850e00a403c807b001e05b4262809300f90136143802900a6013411d405380520a1c029805b03860f9202dc12b033e016c0754053850e00a406a819500a5035643f800e80a7014c0c581c480a7004c02980b9005212a414d406b8002202a029c01300a219d40528029006a078444f405180021ad2009c3e500260a1c028805300d61c44095406b805203ac02d80f70efa2082029c2870402052c2ff84c5112d0146009828700520144007c23b001e090a028c0130386002c1a881c4802701e40098117074201f2009c2870402004c03e83f1022601aa009c2870402052c355801300a61dfc44a4013850e0804009873f08ee11d402882550c4e03740148035050e07ec10182010296035206ec14508d10356000867906d60aa4357858d056a0b14335853f01ce0a4c1bc8099026e05ca065c00109c10226044803c800709f400184ff017a07e40e381e4817b13ec28a81e48003136c00040a9805200d2051c12f035101ce03980ca812f154c325408f81aa1ac2044c59503c900f62ca8719048100ae0b181f1060e015a003c2bd075e113c375813d027e04e401582fd000e02a401e40058e2a0e54002400f81ee003a03ac113011100d60ab8685006a149433e4063895e12b4037404d8382090a01ac1570d0a00d42938654806b023c34080630d1201d42ba80350cfe038c3908723094e1a0c0c1828b056219bc319810305ae0b640ec804d06da136201ac0630d12137c01a8686811f018c02c8688810f029c043829f024e) (ReplayFast.packedGroup 6 0xfc13a80b1039e0e7c151403f801a011442e402d8726039c093802b862e05da00fc2590021006e006806d0095001e26f800d000e143400d8017003e185c04d819f0c5e13ca00dc50d0d3e006c353844f0066001c02781a50c81006e286800d0066001c00d8017005600b4099401b8a1a001c019803b0002018434f805f0c8207641b285911036136400d8029007e02140ba817d091a0da40218628807f00fc1bc404f801a054c0288155005e059408581191012175c0834041891a05f201dc00d02a60144085885c803f06bc10d861702520d4c0204007800e00cc286813b0d3e1a9c01d801f0c321c9201dc44f00aa1902017c1530075007e006825904e2151403f88470f0e087c10e819902da0482003c00d003e143433d813b10b2013c0038203035e058c032805704f603cc4018288800f193c006869f000e092c02f802f0c5204f40f48042809f0034138804b8a8e02c401440438b22193c30c823100961362017c69f0b22046c430864f0c32029403384d8800f00342c8843d09de054c02e80270c9e1864003824b005e12cc118804f00862312033c08b0395012e05d806e808f012c0064007843a058c430805702960a2418380f1000d00fe04c81ca803f00fc1f0815301620d940d0850d0cf61a7c41d88c5013a026440d801e807f000401f80330a1a1644320867b02761a7c0238013815a018402f81d900261362023c59105ee10f4277805d0c9e092c0138037005e04f42598231036a013c0408151029a14f43ec4027804e0032021c4611099009e0af802710b900fe28685910c8219ec09d869f010a07643a7837901de02640a480bb09b100ce286885880530f5c006c4df001a040a009c4b500250036095800d005200e40a04029825602a4006836500a6028c0ec80290a361c94034402982820036095800d007200fc11e81db006615540c4400d801a04ac0548029034e18ac3748077089e149c32d4029825600342aa80a906ca007602384d8801b04ac06380c1092e00741c9802908460b3400681c905220aac0644029803a04ac1cc80a906ca146c03387d100a90076095851b018208f40548365003a19740dc8658803b00a403b82470c5618ec2538043003a15ba03bc5270cb100ce0ad80c7098a00ca031c063095e114415780af09b2077c00f837903c62232013c161004d01861b283eb06ed006e1f080b1033e0dd40d082b9003500b60308077097e00b203bc061017e0aaa030c2e50fd20182032c48d01d1007600e81e680c300b4361405d82a6017425f84bd00c2057c0054061897e12f400580e502c9017e1b282bf0ffd01763e7805d02be055c0d8405d82a606a408581191072018405080e1033501460aa81a880530854014404783b218ea021c4b509661614054836506f20a4c037809901760aea003c14f0171000604f8083000203d41018047000e017404780e3004b02a40218129077e1e7401280770bb203fc0b9842906b61eca012c3bf02521e7401280ff00a1017604f80070a0e024a003c0f5000e029c279800701ea000404180470096027c10180eb009602a40b4812501fe1e743c683930772029403d812f0f7101461dc804300c9001e04f80f50002020c023804b0086080c02e83e10676001c24680c5022203ec03d805100161d3408f80950f1a05e401e80ea800f01740b08365013e01a4277800703b21c9441a405d81ea13cc12c805f00ba000404180470086080c0668333018602cc10684a3033a158408e818503020c2c14e879c8187027c00080830086080c24680c302810336066809f01ea000404180470096010c067848d018a0c5403d812f00a21fca067c0cd067a027c07a80010106011c025806902820c7406d810b06ca0f8c1e5840d025e001404740cd81ea0004041804700960d041aa80cd023e002c30180b2819b011c07a80010106012c1a0809f00be080c066814109e6096402f805d00860834251819d0ac204741878184819b03d40008083008e012c1a084f304b2010c101848d0166030e10684a30bc20612025c01104ea08e41ad80a6808f027c06180cd019e035406d80d1013e03d400080830022096404b804700960ed403d8415000e01ce13784f68097020c07a81290002004413a80a704b2097c1308203088e01cc19883570166180c0ce800b023a045c069404781ea0004041801104b2097c0538275013e050401ac0470216067401a80b90226012a06ac0cd0a260342067c09f019a0344061800703b2020c00080f50406033c0538259012e09bc075827500d201f406b833106ae036403d82d50ed6173c06a40d982520ed419c802d02aa07441b282a5116605fa06bc1290892102427b40cf819a030c041800101ea004407540cd8152027c06180cd01b60f8c03e83a306ca13bc3a98834819b03d404f807d0106000426f801100b204c413a8069089e0094394807a8187027c0a080f5013e024c133800901d902de1da808c8167027c0a04047897a011a04fc20b000d023601680ce810f03340394083800e17cc0c6405b88420c02025c00b032e020a003c00709be028c28c863e8077053c0ab80b8802312ac0e982ce800f028c0438011026a04c40548007009618d2003c0f5007618fc0518007026217cc00082030252016425582a103a609dc058862b011900ee09884ef10dd009e08580b8800f))) (q (q (ReplayFast.packedGroup 5 0x3cc00a819c8017001c0018053002600740058363007601ea005c003002600bc00d809703b61c940348153004e03cc017800b0036003442e818f0069007600980070006007404b801b005202c40c981f4803b000c0038053003a004c05881db000a000c025808f06ca037409e876900ea007c3928069005601ec1da805b016e12fc0c7402b81461054039401f801a09d40028129043e0a9c150803103ea0c1a00ec00303b6014c002884f01b9004e26f8003000a004c051805301d602a41b28007003a10040344013800603ac0a0800d0e5e09f427e8351015213d406d86c90026012409d882900e9001626f8005000601ec1b1801f00d20034015821d00a6113c03f87bd012d00ae002800300a6007c0518069089e07640ca4023800601a403d812d00f9007e0018141003e00fc075401f801a007c0a28003003e008c0a0800d00fa058c10e8059011e001403d83970e6a0b041838289005e0b4c3ca402380060014011401f8056011c0018141001a00ac11481290006014c086801f02a600bc013800b03a2142a00fc003000a01ec1b180a303b2136400680590002007c002800300f6023c03e839706c6028c2c4809704de0be40f981ca8057000c002802b028201d40518001001a0164047800500f600dc03c801b0f8a025a015c003004701ec03a810d104d00461b2876307d60f9c0da81f70346008a002c4df00060014003802b00760d94020810d002201d409387fa802300340208129076a004415980a704be03cc043402b801a0014003800300a600cc048814b00ea00b404d802b00fa1f541b28153004e00bc005402b876200aa019c00300a601a42278005000e028c0d2804e800f000c0a040058006003407580130281000e26f8007001a13d4002803d00a2155412e8003021202ac11e400380a20034003803d000a09f427e873f0e5e000c0548147017a02d408785810d9e0d941f1876300c200cc0214051807a003400380050e5e09f427e8351015213d414582110d9205e409d804900a2010e34580430c1901463cf868d0c1e010e1f18762807b001c0068059000a09f42b28880803b003401e85950976093c0b588b90015000e0068007000a037c006821d000500160218007000a012c2aa84f500a204ec00e4051801a02a4386827705d1012e00680f9071e0ac2002c5250009004e38a839503ca0902002c001000e0034054868d06ca004c00286ce80870004003800d015213d402c808902761494009403f801a00f42ca84bb049e0812009c6b70d1618d42bc80130ce100ce0318610800f03ac26f850d000e0e6433d800d075a185c1d4866d02520e4c019813f011a) (ReplayFast.packedGroup 3 0x117400e800f000200540108010800b14640128027005a0012012c023004e146400981830056115c01280a8803b06ac091400184520002002c0a9001a0074009836b08ae0012012c365000900060008024805b0004038402b800204da014c00101ed009e00080ec80470004071401f8002163200ec0010d55006e000863e802f0004049401580021852009c0010d49003e000866a801b000433c400b8002189a003c00103b60764326863f0072003a002c00109b21ef40ec81ac8007032c000c4df0026001400180dd000e002c1018001042e01d400682c1002e007c03f800300a60014279885d04be0114026802302ce)) (q (ReplayFast.packedGroup 1 0x8c00480168003009c01180590a32007c0098025001a000400580050032006a000c02701521464012800d06d6008c0038013003e05c4002801b0006) (ReplayFast.packedGroup 0 0x290002005c0358001004e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307654 : (runProg 6 (evenMask 217) (s2307654,get4 s2307654 0) p2307654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  intro h26 h42 h54 h56 h58 h59 h61 h64 h120 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u118 := (R u54 Z2753 54)
  have u55 := (R u64 (R u56 (R u54 Z2861 54) 56) 64)
  have u52 := (R u64 (R u56 (R u54 Z2870 54) 56) 64)
  have u40 := (R u64 (R u56 (R u54 Z2873 54) 56) 64)
  have u24 := (R u64 (R u56 (R u54 Z2874 54) 56) 64)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2307654 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1374 u89 89) u123 123),Z2371,Z4015⟩,⟨(R u7 (R u6 Z316 6) 7),Z1570,(R (R Z2646 u113 113) u123 123),Z4134⟩,⟨(R u70 Z679 70),Z1829,(R (R Z3261 u125 125) u128 128),(R u70 Z679 70)⟩,⟨Z998,(R (R Z2193 u59 59) u171 171),Z3927,Z998⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1408,Z2413,Z4040⟩,⟨(R (R Z472 u90 90) u106 106),(R Z1636 u128 128),(R (R Z2750 u118 118) u125 125),Z4153⟩,⟨Z772,Z1869,(R u64 (R u56 Z3279 56) 64),Z772⟩,⟨Z1057,Z2233,Z3946,Z1057⟩⟩,⟨⟨Z164,(R (R Z1479 u89 89) u125 125),Z2470,Z4076⟩,⟨Z521,Z1716,Z2846,Z521⟩,⟨Z868,(R u71 Z1988 71),Z3373,Z868⟩,⟨(R u71 Z1150 71),Z2268,Z3967,(R u71 Z1150 71)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1523,(R u54 Z2560 54),Z4100⟩,⟨Z616,Z1777,(R u122 (R (R Z2998 u90 90) u106 106) 122),Z616⟩,⟨Z931,(R Z2062 u120 120),Z3901,Z931⟩,⟨(R u57 Z1229 57),Z2329,Z3992,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u26 Z1378 26),Z2382,Z4022⟩,⟨(R u71 (R u70 Z345 70) 71),Z1575,Z2681,Z4139⟩,⟨(R u71 Z717 71),Z1837,(R u64 Z3267 64),(R u71 Z717 71)⟩,⟨Z1013,(R (R Z2217 u105 105) u123 123),Z3933,Z1013⟩⟩,⟨⟨Z88,Z1418,Z2418,Z4047⟩,⟨Z484,Z1640,(R u56 (R u54 Z2755 54) 56),Z4159⟩,⟨Z784,Z1892,(R u64 Z3283 64),Z784⟩,⟨(R u70 Z1089 70),(R u42 Z2237 42),Z3953,(R u70 Z1089 70)⟩⟩,⟨⟨(R u6 Z255 6),(R u26 Z1486 26),(R Z2485 u128 128),Z4085⟩,⟨(R Z551 u140 140),(R Z1741 u106 106),(R Z2853 u120 120),(R Z551 u140 140)⟩,⟨(R Z897 u90 90),(R u71 Z1999 71),Z3384,(R Z897 u90 90)⟩,⟨(R u71 Z1156 71),Z2276,Z3973,(R u71 Z1156 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1534,(R (R Z2590 u113 113) u118 118),Z4110⟩,⟨(R Z627 u69 69),Z1784,(R u122 Z3093 122),(R Z627 u69 69)⟩,⟨Z942,(R u57 (R u42 Z2074 42) 57),Z3909,Z942⟩,⟨(R (R (R u26 Z1293 26) u58 58) u154 154),(R u42 Z2335 42),Z4000,(R (R (R u26 Z1293 26) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1384,Z2389,Z4027⟩,⟨(R u65 Z405 65),Z1581,Z2689,Z4144⟩,⟨(R u71 Z726 71),Z1844,(R u64 Z3271 64),(R u71 Z726 71)⟩,⟨Z1035,(R (R Z2222 u105 105) u123 123),Z3937,Z1035⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1450 u61 61) u157 157),Z2422,Z4067⟩,⟨Z503,(R u65 Z1679 65),(R u56 (R u54 Z2764 54) 56),Z4166⟩,⟨(R u65 Z830 65),(R u70 Z1935 70),Z3319,(R u65 Z830 65)⟩,⟨(R u70 Z1100 70),Z2254,Z3959,(R u70 Z1100 70)⟩⟩,⟨⟨(R u70 Z271 70),(R u26 Z1493 26),(R u57 Z2493 57),Z4090⟩,⟨Z575,(R Z1745 u106 106),(R Z2857 u120 120),Z575⟩,⟨Z905,(R u71 Z2004 71),Z3749,Z905⟩,⟨Z1194,Z2306,Z3977,Z1194⟩⟩,⟨⟨(R u71 Z308 71),Z1561,(R (R (R (R Z2619 u52 52) u55 55) u59 59) u179 179),Z4124⟩,⟨(R u6 Z653 6),Z1795,(R u122 Z3203 122),(R u6 Z653 6)⟩,⟨Z951,(R u42 Z2126 42),Z3916,Z951⟩,⟨(R (R Z1344 u59 59) u155 155),(R u42 Z2342 42),Z4005,(R (R Z1344 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u26 Z1390 26),Z2409,Z4033⟩,⟨(R u42 (R u26 Z431 26) 42),Z1616,(R Z2696 u120 120),Z4148⟩,⟨(R u71 Z732 71),Z1850,(R u64 (R u56 Z3275 56) 64),(R u71 Z732 71)⟩,⟨Z1045,(R u42 Z2226 42),Z3942,Z1045⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1468,Z2430,Z4071⟩,⟨Z510,(R u42 Z1701 42),(R u56 (R u54 Z2768 54) 56),Z510⟩,⟨(R u26 Z854 26),(R u70 Z1946 70),Z3351,(R u26 Z854 26)⟩,⟨(R u71 Z1142 71),Z2258,Z3963,(R u71 Z1142 71)⟩⟩,⟨⟨(R u70 Z276 70),Z1511,(R u57 Z2502 57),Z4095⟩,⟨Z579,Z1763,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z579⟩,⟨Z925,Z2042,Z3896,Z925⟩,⟨(R u57 (R u26 Z1220 26) 57),(R (R Z2325 u105 105) u125 125),Z3986,(R u57 (R u26 Z1220 26) 57)⟩⟩,⟨⟨(R u71 Z312 71),Z1565,(R (R Z2641 u113 113) u123 123),Z4130⟩,⟨(R u70 Z668 70),(R (R (R Z1820 u40 40) u52 52) u164 164),Z3257,(R u70 Z668 70)⟩,⟨Z981,(R (R (R u42 Z2141 42) u58 58) u170 170),Z3923,Z981⟩,⟨(R (R Z1370 u89 89) u123 123),Z2359,Z4011,(R (R Z1370 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1375,(R Z2377 u106 106),Z4017⟩,⟨(R u71 (R u70 Z342 70) 71),Z1571,Z2675,Z4135⟩,⟨Z686,Z1831,(R (R Z3263 u123 123) u125 125),Z686⟩,⟨Z999,(R (R Z2194 u59 59) u171 171),Z3928,Z999⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1409,Z2414,Z4041⟩,⟨(R (R Z473 u90 90) u106 106),(R Z1637 u128 128),(R (R (R Z2751 u113 113) u118 118) u125 125),Z4155⟩,⟨Z775,Z1883,(R u64 Z3280 64),Z775⟩,⟨(R u6 Z1074 6),(R u42 Z2234 42),Z3949,(R u6 Z1074 6)⟩⟩,⟨⟨Z187,(R (R Z1480 u89 89) u125 125),(R Z2482 u128 128),Z4077⟩,⟨Z522,Z1720,Z2847,Z522⟩,⟨Z875,(R u71 Z1991 71),Z3375,Z875⟩,⟨(R u71 Z1152 71),Z2269,Z3968,(R u71 Z1152 71)⟩⟩,⟨⟨(R u7 Z285 7),(R Z1528 u90 90),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4101⟩,⟨Z618,Z1778,Z3052,Z618⟩,⟨Z933,(R u57 (R u42 Z2067 42) 57),Z3902,Z933⟩,⟨(R u26 Z1277 26),(R u42 Z2330 42),Z3996,(R u26 Z1277 26)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u26 Z1379 26),Z2383,Z4024⟩,⟨(R Z391 u137 137),Z1576,Z2682,Z4140⟩,⟨(R u71 Z720 71),Z1839,(R u64 Z3268 64),(R u71 Z720 71)⟩,⟨Z1022,(R (R Z2219 u105 105) u123 123),Z3934,Z1022⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1419,Z2419,Z4063⟩,⟨Z490,(R u1 Z1644 1),(R u54 Z2758 54),Z4160⟩,⟨Z787,Z1895,(R u64 (R u56 Z3284 56) 64),Z787⟩,⟨(R u70 Z1091 70),(R u42 Z2238 42),Z3954,(R u70 Z1091 70)⟩⟩,⟨⟨(R u6 Z256 6),(R u26 Z1487 26),(R Z2486 u128 128),Z4087⟩,⟨(R Z553 u140 140),Z1742,(R Z2854 u120 120),(R Z553 u140 140)⟩,⟨Z898,(R u71 Z2000 71),Z3491,Z898⟩,⟨Z1158,(R (R Z2297 u61 61) u173 173),Z3974,Z1158⟩⟩,⟨⟨(R u71 Z301 71),Z1535,Z2610,Z4111⟩,⟨(R Z628 u69 69),Z1786,(R u122 Z3094 122),(R Z628 u69 69)⟩,⟨Z945,(R u57 Z2076 57),Z3910,Z945⟩,⟨(R (R (R u26 Z1295 26) u58 58) u154 154),(R u42 Z2336 42),Z4001,(R (R (R u26 Z1295 26) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u26 Z1386 26),Z2393,Z4029⟩,⟨(R (R Z417 u89 89) u105 105),Z1584,Z2693,Z4145⟩,⟨(R u71 Z727 71),Z1847,(R u64 (R u56 Z3272 56) 64),(R u71 Z727 71)⟩,⟨Z1039,Z2223,Z3938,Z1039⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1451 u61 61) u157 157),Z2424,Z4068⟩,⟨Z504,(R (R Z1687 u105 105) u113 113),(R u56 (R u54 Z2765 54) 56),Z4167⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1938 70),Z3320,(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1105 u118 118),Z2255,Z3960,(R Z1105 u118 118)⟩⟩,⟨⟨(R u70 Z272 70),(R u26 Z1494 26),(R u57 Z2496 57),Z4092⟩,⟨Z576,Z1746,(R u57 Z2926 57),Z576⟩,⟨Z907,Z2005,Z3854,Z907⟩,⟨Z1200,Z2317,Z3978,Z1200⟩⟩,⟨⟨(R u71 Z309 71),Z1562,Z2626,Z4125⟩,⟨(R u70 Z661 70),Z1797,(R (R (R Z3208 u118 118) u125 125) u128 128),(R u70 Z661 70)⟩,⟨(R (R (R Z973 u24 24) u52 52) u148 148),(R u42 Z2135 42),Z3920,(R (R (R Z973 u24 24) u52 52) u148 148)⟩,⟨(R (R Z1345 u59 59) u155 155),Z2353,Z4006,(R (R Z1345 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u26 Z1391 26),Z2410,Z4034⟩,⟨(R u42 (R u26 Z437 26) 42),Z1619,(R Z2699 u120 120),Z4150⟩,⟨Z739,Z1851,(R u64 Z3276 64),Z739⟩,⟨Z1048,(R u42 Z2227 42),Z3943,Z1048⟩⟩,⟨⟨Z141,(R (R Z1476 u89 89) u125 125),Z2433,Z4072⟩,⟨Z513,(R u42 Z1704 42),Z2843,Z513⟩,⟨(R u26 Z856 26),(R u70 Z1949 70),Z3352,(R u26 Z856 26)⟩,⟨(R u71 Z1144 71),Z2259,Z3964,(R u71 Z1144 71)⟩⟩,⟨⟨(R u70 Z277 70),Z1516,(R u57 Z2503 57),Z4096⟩,⟨Z580,Z1773,(R u122 (R u121 Z2973 121) 122),Z580⟩,⟨Z926,Z2048,Z3897,Z926⟩,⟨(R u57 (R u26 Z1223 26) 57),(R Z2326 u125 125),Z3988,(R u57 (R u26 Z1223 26) 57)⟩⟩,⟨⟨(R u71 Z313 71),Z1566,(R (R Z2642 u113 113) u123 123),Z4131⟩,⟨(R u70 Z670 70),(R (R Z1823 u52 52) u164 164),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u70 Z670 70)⟩,⟨Z986,(R (R (R u42 Z2143 42) u58 58) u170 170),Z3924,Z986⟩,⟨(R (R Z1371 u89 89) u123 123),Z2363,Z4012,(R (R Z1371 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u26 Z1376 26),(R Z2380 u106 106),Z4019⟩,⟨(R u71 (R u70 Z343 70) 71),Z1572,Z2676,Z4137⟩,⟨(R u7 Z703 7),Z1832,(R u64 Z3265 64),(R u7 Z703 7)⟩,⟨Z1001,Z2201,Z3929,Z1001⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1410,Z2415,Z4045⟩,⟨Z474,(R Z1638 u128 128),(R (R Z2752 u113 113) u125 125),Z4156⟩,⟨Z777,Z1886,(R u64 (R u56 Z3281 56) 64),Z777⟩,⟨(R u54 (R u6 Z1077 6) 54),(R u42 Z2235 42),Z3950,(R u54 (R u6 Z1077 6) 54)⟩⟩,⟨⟨Z188,Z1481,Z2483,Z4082⟩,⟨Z526,Z1722,Z2849,Z526⟩,⟨(R Z892 u90 90),(R u71 Z1994 71),Z3380,(R Z892 u90 90)⟩,⟨(R u71 Z1153 71),(R Z2273 u106 106),Z3969,(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 Z286 7),(R Z1532 u90 90),(R u122 Z2581 122),Z4105⟩,⟨Z622,Z1780,(R u64 Z3071 64),Z622⟩,⟨Z937,(R u57 (R u42 Z2070 42) 57),Z3904,Z937⟩,⟨(R (R (R u26 Z1291 26) u58 58) u154 154),Z2332,Z3998,(R (R (R u26 Z1291 26) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1380,Z2385,Z4025⟩,⟨(R u65 Z396 65),Z1578,Z2683,Z4141⟩,⟨(R u71 Z721 71),Z1841,(R u64 (R u56 Z3269 56) 64),(R u71 Z721 71)⟩,⟨Z1032,(R (R Z2220 u105 105) u123 123),Z3935,Z1032⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1420,Z2420,Z4064⟩,⟨Z493,(R u65 Z1670 65),(R u54 Z2759 54),Z4161⟩,⟨Z789,(R Z1901 u69 69),Z3317,Z789⟩,⟨(R u70 Z1095 70),(R u42 Z2239 42),Z3955,(R u70 Z1095 70)⟩⟩,⟨⟨(R u6 Z257 6),(R u26 Z1488 26),(R Z2487 u128 128),Z4088⟩,⟨Z559,(R Z1743 u106 106),(R Z2855 u120 120),Z559⟩,⟨Z900,(R u71 Z2002 71),Z3613,Z900⟩,⟨Z1190,(R (R Z2299 u61 61) u173 173),Z3975,Z1190⟩⟩,⟨⟨(R u71 Z302 71),Z1541,(R (R (R (R Z2615 u52 52) u55 55) u59 59) u179 179),Z4112⟩,⟨(R u6 Z648 6),Z1789,(R (R Z3103 u123 123) u128 128),(R u6 Z648 6)⟩,⟨Z947,(R u57 Z2080 57),Z3912,Z947⟩,⟨Z1322,(R u42 Z2340 42),Z4002,Z1322⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u26 Z1388 26),Z2394,Z4030⟩,⟨Z421,Z1585,(R Z2694 u120 120),Z4146⟩,⟨(R u71 Z729 71),Z1848,(R u64 (R u56 Z3273 56) 64),(R u71 Z729 71)⟩,⟨Z1041,(R u42 Z2224 42),Z3940,Z1041⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1457,Z2425,Z4069⟩,⟨Z506,Z1693,(R u56 (R u54 Z2766 54) 56),Z506⟩,⟨Z845,(R u70 Z1940 70),Z3321,Z845⟩,⟨(R u7 Z1127 7),Z2256,Z3961,(R u7 Z1127 7)⟩⟩,⟨⟨(R u70 Z273 70),Z1509,(R u57 Z2497 57),Z4093⟩,⟨Z577,Z1754,(R u57 Z2927 57),Z577⟩,⟨Z913,Z2038,Z3866,Z913⟩,⟨(R Z1212 u120 120),(R (R Z2323 u105 105) u125 125),Z3980,(R Z1212 u120 120)⟩⟩,⟨⟨(R u71 Z310 71),Z1563,Z2627,Z4127⟩,⟨(R u70 Z664 70),Z1798,Z3211,(R u70 Z664 70)⟩,⟨(R (R Z975 u52 52) u148 148),(R (R (R u42 Z2138 42) u58 58) u170 170),Z3921,(R (R Z975 u52 52) u148 148)⟩,⟨(R (R Z1346 u59 59) u155 155),Z2357,Z4009,(R (R Z1346 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1406,Z2411,Z4035⟩,⟨(R u42 (R u26 Z440 26) 42),Z1627,(R (R (R Z2747 u113 113) u118 118) u125 125),Z4151⟩,⟨Z758,Z1852,(R u64 Z3277 64),Z758⟩,⟨(R Z1051 u69 69),Z2231,Z3944,(R Z1051 u69 69)⟩⟩,⟨⟨Z162,(R (R Z1477 u89 89) u125 125),Z2435,Z4074⟩,⟨Z516,(R u42 Z1707 42),Z2844,Z516⟩,⟨(R u26 Z860 26),(R Z1952 u118 118),Z3353,(R u26 Z860 26)⟩,⟨(R u71 Z1146 71),Z2266,Z3965,(R u71 Z1146 71)⟩⟩,⟨⟨(R u70 Z278 70),Z1517,Z2541,Z4097⟩,⟨Z590,Z1774,(R u122 (R u121 Z2974 121) 122),Z590⟩,⟨Z928,(R Z2060 u120 120),Z3898,Z928⟩,⟨(R u57 (R u26 Z1225 26) 57),(R (R Z2327 u105 105) u125 125),Z3989,(R u57 (R u26 Z1225 26) 57)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1567,(R Z2643 u113 113),Z4132⟩,⟨(R u70 Z676 70),(R (R (R Z1825 u40 40) u52 52) u164 164),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u70 Z676 70)⟩,⟨Z990,Z2170,Z3925,Z990⟩,⟨(R (R Z1372 u89 89) u123 123),Z2365,Z4013,(R (R Z1372 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u26 Z1377 26),(R Z2381 u106 106),Z4020⟩,⟨(R u71 (R u70 Z344 70) 71),Z1573,Z2677,Z4138⟩,⟨(R u71 Z714 71),Z1833,(R u64 (R u56 Z3266 56) 64),(R u71 Z714 71)⟩,⟨Z1002,Z2214,Z3930,Z1002⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1411,Z2416,Z4046⟩,⟨Z478,(R Z1639 u128 128),(R u56 (R u54 Z2754 54) 56),Z4157⟩,⟨Z781,Z1889,(R u64 (R u56 Z3282 56) 64),Z781⟩,⟨(R u70 Z1086 70),(R u42 Z2236 42),Z3952,(R u70 Z1086 70)⟩⟩,⟨⟨Z190,(R u26 Z1482 26),(R Z2484 u128 128),Z4083⟩,⟨(R Z550 u140 140),Z1731,Z2850,(R Z550 u140 140)⟩,⟨(R Z896 u90 90),(R u71 Z1997 71),Z3382,(R Z896 u90 90)⟩,⟨(R u71 Z1155 71),(R Z2275 u106 106),Z3970,(R u71 Z1155 71)⟩⟩,⟨⟨(R u7 Z287 7),(R Z1533 u90 90),Z2583,Z4106⟩,⟨Z625,Z1783,(R u122 Z3092 122),Z625⟩,⟨Z939,(R u57 (R u42 Z2072 42) 57),Z3906,Z939⟩,⟨(R (R (R u26 Z1292 26) u58 58) u154 154),(R u42 Z2334 42),Z3999,(R (R (R u26 Z1292 26) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1382,Z2388,Z4026⟩,⟨(R u65 Z399 65),Z1579,Z2687,Z4142⟩,⟨(R u71 Z723 71),Z1842,(R u64 Z3270 64),(R u71 Z723 71)⟩,⟨Z1034,(R Z2221 u123 123),Z3936,Z1034⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1421,Z2421,Z4065⟩,⟨Z501,(R u65 Z1673 65),(R u54 Z2760 54),Z4165⟩,⟨(R u65 Z824 65),(R u54 (R u6 Z1924 6) 54),Z3318,(R u65 Z824 65)⟩,⟨(R u70 Z1097 70),Z2240,Z3956,(R u70 Z1097 70)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u26 Z1492 26),(R u57 Z2490 57),Z4089⟩,⟨Z574,(R Z1744 u106 106),(R Z2856 u120 120),Z574⟩,⟨Z902,(R u71 Z2003 71),Z3641,Z902⟩,⟨Z1191,Z2304,Z3976,Z1191⟩⟩,⟨⟨(R u71 Z303 71),Z1547,(R (R (R (R Z2616 u52 52) u55 55) u59 59) u179 179),Z4123⟩,⟨(R u6 Z651 6),Z1794,Z3158,(R u6 Z651 6)⟩,⟨Z950,(R u57 Z2081 57),Z3914,Z950⟩,⟨Z1339,(R u42 Z2341 42),Z4004,Z1339⟩⟩⟩,⟨⟨⟨Z35,(R u26 Z1389 26),Z2395,Z4031⟩,⟨(R u26 Z424 26),Z1614,(R Z2695 u120 120),Z4147⟩,⟨(R u71 Z730 71),Z1849,(R u64 Z3274 64),(R u71 Z730 71)⟩,⟨Z1043,(R u42 Z2225 42),Z3941,Z1043⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1462,Z2427,Z4070⟩,⟨Z507,Z1696,(R u56 (R u54 Z2767 54) 56),Z507⟩,⟨(R u26 Z847 26),(R u70 Z1944 70),Z3327,(R u26 Z847 26)⟩,⟨(R u71 Z1139 71),Z2257,Z3962,(R u71 Z1139 71)⟩⟩,⟨⟨(R u70 Z274 70),Z1510,(R u57 Z2499 57),Z4094⟩,⟨Z578,Z1760,(R u57 Z2928 57),Z578⟩,⟨Z916,Z2039,Z3868,Z916⟩,⟨(R Z1213 u120 120),(R Z2324 u105 105),Z3982,(R Z1213 u120 120)⟩⟩,⟨⟨(R u71 Z311 71),Z1564,Z2639,Z4129⟩,⟨(R u70 Z667 70),Z1799,(R (R (R (R Z3237 u55 55) u59 59) u61 61) u191 191),(R u70 Z667 70)⟩,⟨(R (R (R Z976 u24 24) u52 52) u148 148),(R (R (R u42 Z2140 42) u58 58) u170 170),Z3922,(R (R (R Z976 u24 24) u52 52) u148 148)⟩,⟨(R (R Z1347 u59 59) u155 155),Z2358,Z4010,(R (R Z1347 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1407,Z2412,Z4039⟩,⟨Z448,(R Z1635 u128 128),(R (R (R Z2748 u113 113) u118 118) u125 125),Z4152⟩,⟨Z771,Z1860,(R u64 (R u56 Z3278 56) 64),Z771⟩,⟨(R Z1053 u69 69),Z2232,Z3945,(R Z1053 u69 69)⟩⟩,⟨⟨Z163,(R Z1478 u125 125),Z2462,Z4075⟩,⟨Z519,(R u42 Z1710 42),Z2845,Z519⟩,⟨(R u26 Z863 26),(R u7 Z1976 7),Z3372,(R u26 Z863 26)⟩,⟨(R u71 Z1148 71),Z2267,Z3966,(R u71 Z1148 71)⟩⟩,⟨⟨(R u70 Z279 70),Z1522,Z2551,Z4099⟩,⟨Z599,Z1775,(R u122 (R u121 Z2977 121) 122),Z599⟩,⟨Z929,(R Z2061 u120 120),Z3900,Z929⟩,⟨(R u57 (R u26 Z1226 26) 57),(R (R Z2328 u105 105) u125 125),Z3990,(R u57 (R u26 Z1226 26) 57)⟩⟩,⟨⟨Z315,Z1569,(R (R Z2644 u113 113) u123 123),Z4133⟩,⟨(R u70 Z677 70),Z1828,(R (R (R Z3260 u123 123) u125 125) u128 128),(R u70 Z677 70)⟩,⟨Z996,(R (R Z2191 u59 59) u171 171),Z3926,Z996⟩,⟨(R Z1373 u123 123),Z2369,Z4014,(R Z1373 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307654 ok2307654)
