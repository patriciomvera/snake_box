import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2473645 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141303419347121) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 16644186232) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472885) (lf 119311441649815)) (node (node (lf 1695903) (lf 68727329366109) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 116561118134336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197630113) (lf 6241820701)) (node (node (lf 118208171532435) (lf 3178785) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 57729796874309) (lf 129757741613220)) (node (node (lf 10537361557) (lf 16107217008) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 7449731147) (lf 68727060930661))) (node (node (node (lf 303109) (lf 974899) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 138548666662936) (lf 100616656707747) (lf 100616656707747)) (lf 4362592311) (lf 48934106505241)) (node (node (lf 5570207763) (lf 1153060608667254972) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 117661971955796) (lf 12685025453) (lf 12685025453)) (lf 42336097181763) (lf 778331)) (node (node (lf 3246879176145877762056) (lf 3309887) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 103916265447589) (lf 128107132035269) (lf 66527500738601)) (node (node (lf 6375858207) (lf 12483354682) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 7583965263) (lf 139104127639725))) (node (node (node (lf 79790579942186610048679940) (lf 8121147479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 105565196386356) (lf 26940786647049) (lf 26940786647049)) (lf 864796144299327662) (lf 119311441666201)) (node (node (lf 86321931657363) (lf 141304157569216) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 136354072559706) (lf 16040468655) (lf 16040468655)) (lf 125907840311491) (lf 122610177917086)) (node (node (lf 7969714099905612644488) (lf 3187075) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091751) (lf 129206509478091) (lf 136905372803301)) (node (node (lf 4362346525) (lf 16107233392) (lf 4362346525) (lf 4362346525)) (lf 12819341499) (lf 5704933395) (lf 62129856929839))) (node (node (node (lf 1679493) (lf 141303956054201) (lf 1679493) (lf 1679493)) (node (lf 128104984289447) (lf 125356540198966) (lf 128104984289447) (lf 128104984289447)) (lf 292766964886405152) (lf 122610379350219)) (node (node (lf 47830433718291) (lf 3326221) (lf 47830433718291) (lf 47830433718291)) (lf 91882494582086001678942224) (lf 12027664488512300269574) (lf 59930430971973)) (node (node (lf 120409073885339) (lf 12483338298) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023607) (lf 14027432139) (lf 61030076604459)) (node (node (lf 11476983971) (lf 12886089792) (lf 11476983971) (lf 11476983971)) (lf 68723839311925) (lf 119311307415701) (lf 62129856913457)))) (node (node (node (node (lf 1335429) (lf 9445818464107210014928) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 98966247473176) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971869) (lf 118761685827734)) (node (node (lf 139273) (lf 68727262249020) (lf 139273) (lf 139273)) (node (lf 1053944578930204834) (lf 128655746220096) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595480224) (lf 68725718556701)) (node (node (lf 7895918115861830975622) (lf 3178789) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959840803) (lf 3837319124235667931144) (lf 15637995687)) (node (node (lf 12684894365) (lf 16912523388) (lf 12684894365) (lf 12684894365)) (lf 106115288719529) (lf 14027448519) (lf 68727060930605))) (node (node (node (lf 1351813) (lf 531488534281470002) (lf 1351813) (lf 1351813)) (node (lf 12282306727) (lf 105564391079976) (lf 12282306727) (lf 12282306727)) (lf 4228341807) (lf 5973385241)) (node (node (lf 10403094675) (lf 7919747166) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 131955623329876) (lf 15906349229) (lf 15906349229)) (lf 55531042021443) (lf 778319)) (node (node (lf 119307280507029) (lf 3342661) (lf 119307280507029) (lf 119307280507029)) (lf 103366442524836) (lf 8560262142083443769540) (lf 62129453998121)) (node (node (lf 14966595743) (lf 13422878792) (lf 14966595743) (lf 14966595743)) (lf 7084382990303170461848) (lf 101553901283135817486237712) (lf 139104396091597))) (node (node (node (lf 7379382255801213173892) (lf 7986667575) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2066251531580122365960) (lf 119858847760436) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 860289795624386718) (lf 136903762026649)) (node (node (lf 117108525670547) (lf 3195139) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (lf 125908377215173) (lf 6376103969)) (node (node (lf 7969822190145161560200) (lf 1187845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954168998) (lf 129207314768067) (lf 136904835899561)) (node (node (lf 106113677910173) (lf 16912539772) (lf 106113677910173) (lf 106113677910173)) (lf 1548349) (lf 6107586627) (lf 7449960495))) (node (node (node (lf 918828892453732484) (lf 140754200232120) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222821) (lf 138550679928886) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744829) (lf 14967070875)) (node (node (lf 47832446984211) (lf 3260687) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607919) (lf 13893181639) (lf 4280131071041755430948)) (node (node (lf 120409073868947) (lf 13422862408) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542185) (lf 14027432133) (lf 15906726059)) (node (node (lf 55528088969251) (lf 14228267092) (lf 55528088969251) (lf 55528088969251)) (lf 95509714816837451367415836) (lf 118761551593620) (lf 508967238281003056)))) (node (node (node (node (lf 1597575) (lf 9445818464106941382832) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 109961363914776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401632412) (lf 5973401685)) (node (node (lf 1187977) (lf 17249050845) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 116561655005256) (lf 7315267629) (lf 7315267629)) (lf 4765294659) (lf 139103053717709)) (node (node (lf 1253401) (lf 3195179) (lf 1253401) (lf 1253401)) (lf 33538930286613) (lf 119310502125765) (lf 15570878630)) (node (node (lf 14832607389) (lf 10201653272) (lf 14832607389) (lf 14832607389)) (lf 136901614297257) (lf 14966972619) (lf 132507057873125))) (node (node (node (lf 319495) (lf 8121131061) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 119858042454056) (lf 12282355879) (lf 12282355879)) (lf 96111964126363120197550110) (lf 8120901705)) (node (node (lf 29138736029715) (lf 64878568783934) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 125358687682646) (lf 4228259887) (lf 4228259887)) (lf 55531042086981) (lf 6376087631)) (node (node (lf 119307280507017) (lf 3178833) (lf 119307280507017) (lf 119307280507017)) (lf 846777897163456660) (lf 8560262142083443769480) (lf 15638241481)) (node (node (lf 12819095703) (lf 14362402902) (lf 12819095703) (lf 12819095703)) (lf 9150449853405299277976) (lf 132505178579145) (lf 9298240007368016167116))) (node (node (node (lf 630801) (lf 545000433883349080) (lf 630801) (lf 630801)) (node (lf 3837174995301750325256) (lf 136351522422836) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738356228129) (lf 1117012018962530456)) (node (node (lf 117110136316053) (lf 3350935) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 138554169589866) (lf 1450033) (lf 1450033)) (lf 8412670170696942895236) (lf 51683221176352)) (node (node (lf 50031738707987) (lf 10201636888) (lf 50031738707987) (lf 50031738707987)) (lf 104465886920854) (lf 1679437) (lf 132506789159081)) (node (node (lf 864779649745649808) (lf 11275477032) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723839311931) (lf 4280059004650550607940) (lf 16175194287))) (node (node (node (lf 9961593105864873607174) (lf 2072811) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 117660227125306) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691323553) (lf 6241869909)) (node (node (lf 84023517546408279781031942) (lf 3277077) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132504104607913) (lf 14430036163) (lf 4280131071041755185188)) (node (node (lf 1286173) (lf 14362386518) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 15906480325) (lf 68727060930667)) (node (node (lf 55528894308389) (lf 14630920282) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472891) (lf 4353854988144777773126) (lf 508966138500743216)))) (node (node (node (node (lf 873787397950718084) (lf 958547) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724216359) (lf 125354526933016) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244535) (lf 5973401673)) (node (node (lf 1204243) (lf 16980353213) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 128656283091016) (lf 11611234469) (lf 11611234469)) (lf 13624713411) (lf 1135028616360984732)) (node (node (lf 48930482233367) (lf 3178809) (lf 48930482233367) (lf 48930482233367)) (lf 4279914871868140961812) (lf 114912455614601) (lf 66528037642341)) (node (node (lf 4228128799) (lf 12080701492) (lf 4228128799) (lf 4228128799)) (lf 136902151184565) (lf 16040845519) (lf 139104127639781))) (node (node (node (lf 1368199) (lf 7852564565) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 136350717116456) (lf 22542605918217) (lf 22542605918217)) (lf 106115691372719) (lf 119311441764553)) (node (node (lf 46731190542357) (lf 141304224686273) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 138552827412566) (lf 7449600047) (lf 7449600047)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 119307280490633) (lf 3342701) (lf 119307280490633) (lf 119307280490633)) (lf 4353710855362368126998) (lf 58829979639883) (lf 16175145129)) (node (node (lf 1318945) (lf 15301927012) (lf 1318945) (lf 1318945)) (lf 279256166205636650) (lf 1080978823225868432) (lf 9298226494919463764140))) (node (node (node (lf 1417361) (lf 545000433077911608) (lf 1417361) (lf 1417361)) (node (lf 92919941079177) (lf 109963377180726) (lf 92919941079177) (lf 92919941079177)) (lf 2398355985748246003744) (lf 423388948615282762)) (node (node (lf 7822230220957683957892) (lf 3195149) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62125695672361) (lf 43435608825923) (lf 6778806339)) (node (node (lf 102815008792731) (lf 12080685108) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813337) (lf 7315529805) (lf 61030211084387)) (node (node (lf 2617548835) (lf 12215001142) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 4280059003001081724948) (lf 1974385))) (node (node (node (lf 1302663) (lf 1925307) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 131953878499386) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557105825) (lf 68725718605909)) (node (node (lf 100615985504407) (lf 3277079) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827497287824) (lf 44535120453701) (lf 130307497435301)) (node (node (lf 6241394717) (lf 15301910628) (lf 6241394717) (lf 6241394717)) (lf 66524816023577) (lf 5436465223) (lf 59930565189709)) (node (node (lf 99517145063587) (lf 15704662122) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 4353854988144777674774) (lf 141303419363537))))) (node (node (node (node (node (lf 548883) (lf 132507057660081) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 16912449553) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472877) (lf 122609976533143)) (node (node (lf 1695919) (lf 68727329366077) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 117660629778496) (lf 837765199746654370) (lf 837765199746654370)) (lf 7121298999747529801888) (lf 8389369933)) (node (node (lf 118209782145171) (lf 3211553) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 57729259970569) (lf 1062977070777794724)) (node (node (lf 12684861595) (lf 16643981317) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 7449731143) (lf 62129722662989))) (node (node (node (lf 565253) (lf 811091) (lf 565253) (lf 565253)) (node (lf 11342766243) (lf 98967321215016) (lf 11342766243) (lf 11342766243)) (lf 4362592303) (lf 66526426882073)) (node (node (lf 1812127763) (lf 7986864223) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 119860995244116) (lf 15906250925) (lf 15906250925)) (lf 46734143692867) (lf 6376054863)) (node (node (lf 88520954929301) (lf 3350935) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447573) (lf 128107668906181) (lf 57731139051561)) (node (node (lf 10805829787) (lf 12885426183) (lf 10805829787) (lf 10805829787)) (lf 136902151184553) (lf 5436448841) (lf 139104396091621))) (node (node (node (lf 79791760605864921497911300) (lf 8121147447) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 109963242962996) (lf 31338833158153) (lf 31338833158153)) (lf 864796144299327646) (lf 136903762043033)) (node (node (lf 99516071190675) (lf 141303889133760) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 138553095848026) (lf 11745452199) (lf 11745452199)) (lf 125908377182403) (lf 122609909481630)) (node (node (lf 7969822190145161576596) (lf 3219847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015777091735) (lf 120410282221763) (lf 132506789388489)) (node (node (lf 4362346521) (lf 16643981319) (lf 4362346521) (lf 4362346521)) (lf 12819325099) (lf 6107619411) (lf 7584211023))) (node (node (node (lf 1417373) (lf 136904835801273) (lf 1417373) (lf 1417373)) (node (lf 101716168335497) (lf 128655075131446) (lf 101716168335497) (lf 101716168335497)) (lf 106115691421881) (lf 14967087323)) (node (node (lf 30238650343447) (lf 3162383) (lf 30238650343447) (lf 30238650343447)) (lf 91882494649641645491191824) (lf 118210990497987) (lf 57731139018789)) (node (node (lf 102815008776339) (lf 12885426181) (lf 102815008776339) (lf 102815008776339)) (lf 31339772715033) (lf 13758980293) (lf 16040960235)) (node (node (lf 93469629776035) (lf 13422362641) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311901) (lf 121510330671253) (lf 62129856716849)))) (node (node (node (node (lf 1597573) (lf 9445818464107210014896) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 100065759117336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7084401006900703232156) (lf 999917878962077846)) (node (node (lf 270353) (lf 68727262117948) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 131954281152576) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933327044768) (lf 121510733455565)) (node (node (lf 7896026202252887867526) (lf 3162407) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3959840787) (lf 3837319128084159971336) (lf 16040648871)) (node (node (lf 14832378013) (lf 1187847) (lf 14832378013) (lf 14832378013)) (lf 106115288719513) (lf 14966989007) (lf 68726792429645))) (node (node (node (lf 1613957) (lf 8389599349) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 109962437656616) (lf 100617059360931) (lf 100617059360931)) (lf 4228341791) (lf 66526426865737)) (node (node (lf 10403111059) (lf 7919747134) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734412161093) (lf 778271)) (node (node (lf 88520954929289) (lf 3162439) (lf 88520954929289) (lf 88520954929289)) (lf 103366442524820) (lf 7969930299079227113608) (lf 66527500509225)) (node (node (lf 10671579287) (lf 14227767303) (lf 10671579287) (lf 10671579287)) (lf 9150449853405433594024) (lf 114912858317001) (lf 139104396091565))) (node (node (node (lf 7379454313395251101828) (lf 2039929) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174995301750325284) (lf 125356405981236) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1581121) (lf 136903761928345)) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 138553766936676) (lf 16040452263) (lf 16040452263)) (lf 125908377247941) (lf 6241853473)) (node (node (lf 1269787) (lf 1089553) (lf 1269787) (lf 1269787)) (lf 104465954168982) (lf 981897982156300482) (lf 128108474212521)) (node (node (lf 106113677910169) (lf 10200743953) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026805) (lf 6107586579) (lf 13503521126143666798638))) (node (node (node (lf 253969) (lf 136904768684216) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 105565599039546) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389105) (lf 14698504347)) (node (node (lf 47832447049751) (lf 3293455) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766697) (lf 14430052551) (lf 3984965149814424109092)) (node (node (lf 837756402579759250) (lf 14227767301) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542169) (lf 14832771277) (lf 1071986469458493610)) (node (node (lf 55528894275619) (lf 14362001425) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187765) (lf 120960574849172) (lf 4169459615997977296944)))) (node (node (node (node (lf 1335443) (lf 9445818463007429755056) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 116558433779736) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298010295745849426076) (lf 48934106603593)) (node (node (lf 1319057) (lf 17249050813) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 117661166649416) (lf 4094009381) (lf 4094009381)) (lf 5033730115) (lf 139103053717661)) (node (node (lf 18143619768341) (lf 3178801) (lf 18143619768341) (lf 18143619768341)) (lf 33538661720085) (lf 128106595147973) (lf 130857454583974)) (node (node (lf 8117414157133615939732) (lf 11274616839) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297241) (lf 16040714443) (lf 139104396091627))) (node (node (node (lf 581639) (lf 8389566565) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 125355600674856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691405495) (lf 5973286937)) (node (node (lf 46730922074131) (lf 64878568783934) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 128657222615126) (lf 7449468971) (lf 7449468971)) (lf 97926090784102505085681668) (lf 6376087583)) (node (node (lf 88520954912905) (lf 3342673) (lf 88520954912905) (lf 88520954912905)) (lf 1499191) (lf 8560262142083443753096) (lf 15638241449)) (node (node (lf 14966579351) (lf 14630469639) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 941365585509941392) (lf 9298240007368016167084))) (node (node (node (lf 630813) (lf 545000433883349048) (lf 630813) (lf 630813)) (node (lf 3837174995301750308872) (lf 138550545711156) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738356162593) (lf 1117012018962432152)) (node (node (lf 117110136348821) (lf 3178761) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695688745) (lf 136355548954736) (lf 62125695688745) (lf 62125695688745)) (lf 8412670172895966150788) (lf 51682952740896)) (node (node (lf 10404224882845128286226) (lf 11274616837) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 5167996997) (lf 136904835670185)) (node (node (lf 864779649745617040) (lf 12080021521) (lf 864779649745617040) (lf 864779649745617040)) (lf 33539064504365) (lf 3394597273064513765396) (lf 16040943823))) (node (node (node (lf 1302673) (lf 2072795) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 119859250413626) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744817) (lf 6241869901)) (node (node (lf 87421443301523) (lf 3162391) (lf 87421443301523) (lf 87421443301523)) (lf 7084346957107568115856) (lf 14430101703) (lf 130307766132933)) (node (node (lf 2214830107) (lf 14630469637) (lf 2214830107) (lf 2214830107)) (lf 66524279119897) (lf 15906611405) (lf 62129722712141)) (node (node (lf 55528894341157) (lf 15301640209) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665325) (lf 3468384250458863616022) (lf 141303419363565)))) (node (node (node (node (lf 1089541) (lf 958515) (lf 1089541) (lf 1089541)) (node (lf 10846892702916925472774) (lf 128653061865496) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 4362592315) (lf 8120901719)) (node (node (lf 1543675923) (lf 141304224653533) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 131954818023496) (lf 12684992683) (lf 12684992683)) (lf 13624729795) (lf 1826911)) (node (node (lf 3246879176145877778452) (lf 3211577) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4279896855820162596884) (lf 119310502125705) (lf 62129454227529)) (node (node (lf 6375612447) (lf 12214255623) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 8781650092566125297862) (lf 130307900350669))) (node (node (node (lf 1630343) (lf 7852564533) (lf 1630343) (lf 1630343)) (node (lf 57727112241189) (lf 138549740404776) (lf 57727112241189) (lf 57727112241189)) (lf 106115691372703) (lf 136903762043093)) (node (node (lf 46732801155093) (lf 141303956250817) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 125358956118106) (lf 11879702699) (lf 11879702699)) (lf 117111478853827) (lf 122610245099679)) (node (node (lf 119309428007061) (lf 3285391) (lf 119309428007061) (lf 119309428007061)) (lf 4353683833214512447510) (lf 58829979607107) (lf 16712016073)) (node (node (lf 2214846489) (lf 15704342535) (lf 2214846489) (lf 2214846489)) (lf 279256166205636634) (lf 5839167571) (lf 9298240007367613317292))) (node (node (node (lf 1679505) (lf 544999333566283832) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 116560447045686) (lf 128104447402149) (lf 128104447402149)) (lf 292768064666533936) (lf 423388948615282714)) (node (node (lf 7822230220957885309060) (lf 3244301) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 62126769446957) (lf 47833655337027) (lf 6778806307)) (node (node (lf 120407194837147) (lf 12214255621) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136309) (lf 6241755205) (lf 61030211084363)) (node (node (lf 3422871587) (lf 12482723857) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 4280059004650550493204) (lf 62129856946281))) (node (node (node (lf 1433735) (lf 1794235) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 136351925076026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728433) (lf 68725718605853)) (node (node (lf 118208171548823) (lf 3293463) (lf 118208171548823) (lf 118208171548823)) (lf 3691421747) (lf 48933166964805) (lf 129757943210180)) (node (node (lf 4093878293) (lf 15704342533) (lf 4093878293) (lf 4093878293)) (lf 66524279021593) (lf 6376005711) (lf 59930565189677)) (node (node (lf 125905424130211) (lf 16107044881) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 4353854987594686316566) (lf 141303419347177))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141303419314385) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 16912621692) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472861) (lf 122060287959238)) (node (node (lf 927837191354318982) (lf 68726792364093) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 119859653066816) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545776) (lf 8389369885)) (node (node (lf 118209782210711) (lf 3277089) (lf 118209782210711) (lf 118209782210711)) (lf 3691405347) (lf 3837319128084159971396) (lf 16040927431)) (node (node (lf 14832345243) (lf 16644087928) (lf 14832345243) (lf 14832345243)) (lf 101717107974297) (lf 7449862223) (lf 62129722662957))) (node (node (node (lf 1122437) (lf 811059) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 100066832859176) (lf 100617059377319) (lf 100617059377319)) (lf 4362592287) (lf 5973385289)) (node (node (lf 5570224147) (lf 7986733119) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 125358553464916) (lf 12684992677) (lf 12684992677)) (lf 55530236715075) (lf 778327)) (node (node (lf 84122774184073) (lf 3178821) (lf 84122774184073) (lf 84122774184073)) (lf 101716973625493) (lf 119310502109321) (lf 66528037642313)) (node (node (lf 10805829783) (lf 12886007872) (lf 10805829783) (lf 10805829783)) (lf 136902151184537) (lf 7583965261) (lf 132507057823949))) (node (node (node (lf 110512261243017) (lf 974935) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999397) (lf 116560312827956) (lf 57728185999397) (lf 57728185999397)) (lf 864796144299262110) (lf 136903762026697)) (node (node (lf 117108257235091) (lf 3162371) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 128658162139236) (lf 12819226795) (lf 12819226795)) (lf 117111747322053) (lf 6376104025)) (node (node (lf 7969822186296669536392) (lf 1105925) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107859607) (lf 120410416439491) (lf 132506789388457)) (node (node (lf 87045020344130017658339344) (lf 16644104312) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12819325083) (lf 5839151171) (lf 7584210991))) (node (node (node (lf 1679517) (lf 140754200363224) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 131953610063926) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421873) (lf 14832853195)) (node (node (lf 47830836387863) (lf 3211535) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 13490512067) (lf 59930162274341)) (node (node (lf 120407194820755) (lf 12885991488) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136297) (lf 14832738507) (lf 131407546245323)) (node (node (lf 1351717) (lf 13422960712) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 120960776315076) (lf 62129722499121)))) (node (node (node (node (lf 1204359) (lf 8892402629997261095088) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 102264782405656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401697964) (lf 122060220711062)) (node (node (lf 401425) (lf 68726725247036) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 136352327729216) (lf 1417261) (lf 1417261)) (lf 9445602263833815416992) (lf 139103053766869)) (node (node (lf 7896026205551489900678) (lf 3227943) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1482805) (lf 3837319128084159954952) (lf 15973810374)) (node (node (lf 12684861589) (lf 1187975) (lf 12684861589) (lf 12684861589)) (lf 136902151184567) (lf 16040730831) (lf 68726792429613))) (node (node (node (lf 73735) (lf 8121131109) (lf 73735) (lf 73735)) (node (lf 11745419427) (lf 116559507521576) (lf 11745419427) (lf 11745419427)) (lf 4228309039) (lf 48933972287513)) (node (node (lf 84672462880915) (lf 7919616062) (lf 84672462880915) (lf 84672462880915)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (lf 55530505183301) (lf 6376087639)) (node (node (lf 119307817394327) (lf 3227975) (lf 119307817394327) (lf 119307817394327)) (lf 101167217803412) (lf 8560226109437932765320) (lf 16175145189)) (node (node (lf 12819095707) (lf 14228185172) (lf 12819095707) (lf 12819095707)) (lf 9150418326558640242840) (lf 132505178595533) (lf 139104127590605))) (node (node (node (lf 237585) (lf 66528306077753) (lf 237585) (lf 237585)) (node (lf 3837138962656239321096) (lf 128654940913716) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 35738356260921) (lf 1117012018962530504)) (node (node (lf 99516339658901) (lf 3227907) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 131957099724906) (lf 16040583343) (lf 16040583343)) (lf 7822338331541218279556) (lf 51683221241936)) (node (node (lf 50031738724379) (lf 1187973) (lf 50031738724379) (lf 50031738724379)) (lf 101167352037526) (lf 1053955576194228418) (lf 136905372803273)) (node (node (lf 106113677893785) (lf 10201735192) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 1744981) (lf 16175194347))) (node (node (node (lf 385041) (lf 1153058409375531192) (lf 385041) (lf 385041)) (node (lf 101716168319113) (lf 109963645616186) (lf 101716168319113) (lf 101716168319113)) (lf 106115691389089) (lf 999920078253801626)) (node (node (lf 84022336846697872777953286) (lf 3326223) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030833321) (lf 118211393151171) (lf 4280113054993776934948)) (node (node (lf 981871590655615122) (lf 14228168788) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023605) (lf 15906513101) (lf 1941613)) (node (node (lf 29140078370853) (lf 14362484822) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187757) (lf 990910679573102740) (lf 508967238280806448)))) (node (node (node (node (lf 1597587) (lf 974965) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (lf 9298023808193998979228) (lf 66526426882133)) (node (node (lf 1450129) (lf 16980484317) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 119860189937736) (lf 7315365933) (lf 7315365933)) (lf 5570601027) (lf 995415378645057692)) (node (node (lf 18143619768329) (lf 3211569) (lf 18143619768329) (lf 18143619768329)) (lf 2213861519564692815892) (lf 119311039013063) (lf 15973531814)) (node (node (lf 1302559) (lf 11275395112) (lf 1302559) (lf 1302559)) (lf 106115288703145) (lf 14966972615) (lf 132507057873101))) (node (node (node (lf 1122439) (lf 8389566549) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 128654135607336) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 8120901657)) (node (node (lf 46732801122323) (lf 141304224751857) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 131955757547606) (lf 4228243495) (lf 4228243495)) (lf 97926681079912863791333380) (lf 6376054863)) (node (node (lf 119307817394325) (lf 3318163) (lf 119307817394325) (lf 119307817394325)) (lf 34638441930775) (lf 1663051) (lf 16712081641)) (node (node (lf 14966841503) (lf 14630838362) (lf 14966841503) (lf 14966841503)) (lf 34638710399019) (lf 1080978823360118928) (lf 8855504637150434525356))) (node (node (node (lf 9887797121271134814212) (lf 545000433883217976) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 102266795671606) (lf 97318121824421) (lf 97318121824421)) (lf 35738221944865) (lf 1117012018828214424)) (node (node (lf 6641530511650192507012) (lf 3211529) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446959) (lf 138554572243056) (lf 62126769446959) (lf 62126769446959)) (lf 8412670172896167501956) (lf 50583441113120)) (node (node (lf 10404368998033204142098) (lf 11275378728) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558581) (lf 5436448837) (lf 9150666052578913616040)) (node (node (lf 864779649611399312) (lf 12080783412) (lf 864779649611399312) (lf 864779649611399312)) (lf 33539064504349) (lf 4280059004650550607892) (lf 16040943791))) (node (node (node (lf 1433745) (lf 2072763) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 125356808634426) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171377) (lf 8389369947)) (node (node (lf 100615582834835) (lf 3211543) (lf 100615582834835) (lf 100615582834835)) (lf 8855234388183685070992) (lf 7896134315035445444742) (lf 130307766132901)) (node (node (lf 2214830101) (lf 14630821978) (lf 2214830101) (lf 2214830101)) (lf 35737953443865) (lf 8707854109071898132676) (lf 62129722712109)) (node (node (lf 88255274378863047984037892) (lf 15302008932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 4353854988144777773078) (lf 132507192107217)))) (node (node (node (node (lf 73733) (lf 974947) (lf 73733) (lf 73733)) (node (lf 10846928735012479320070) (lf 131951596797976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 35738356211759) (lf 5973401625)) (node (node (lf 1812111379) (lf 141304224653501) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 136352864600136) (lf 15906218155) (lf 15906218155)) (lf 111063963566275) (lf 6376087639)) (node (node (lf 3246879172297385738248) (lf 3277117) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 4279914870218672078868) (lf 128106595147913) (lf 62129454227497)) (node (node (lf 4228112407) (lf 12214919222) (lf 4228112407) (lf 4228112407)) (lf 136901614280873) (lf 1712209) (lf 130307900350637))) (node (node (node (lf 1122313) (lf 7852433461) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 100067638165556) (lf 57727649128487) (lf 57727649128487)) (lf 105015911309487) (lf 119311441764505)) (node (node (lf 46732801187861) (lf 141304157634800) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 128657491050586) (lf 11879702695) (lf 11879702695)) (lf 125907571876035) (lf 122610177982670)) (node (node (lf 119307817394313) (lf 3309935) (lf 119307817394313) (lf 119307817394313)) (lf 4353710855362368028694) (lf 113813212455107) (lf 16712016041)) (node (node (lf 4362346527) (lf 15704580202) (lf 4362346527) (lf 4362346527)) (lf 270248416591036442) (lf 6107603027) (lf 1957999))) (node (node (node (lf 1286277) (lf 141303956185305) (lf 1286277) (lf 1286277)) (node (lf 101716705222823) (lf 117659958689846) (lf 101716705222823) (lf 101716705222823)) (lf 292768064666533920) (lf 423388948615217178)) (node (node (lf 1237015) (lf 3260685) (lf 1237015) (lf 1237015)) (lf 62126769446953) (lf 47834058006599) (lf 13060772240729089523746)) (node (node (lf 102814874558611) (lf 12214902838) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558569) (lf 7315497029) (lf 61030211084331)) (node (node (lf 11208532131) (lf 12483436602) (lf 11208532131) (lf 11208532131)) (lf 35738221977645) (lf 121510599237829) (lf 62129856946257))) (node (node (node (lf 1695879) (lf 138554170359994) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 138550948364346) (lf 1400875) (lf 1400875)) (lf 141300197728417) (lf 6241820749)) (node (node (lf 118209782161559) (lf 3195163) (lf 118209782161559) (lf 118209782161559)) (lf 3959857203) (lf 57729796874311) (lf 129757943210148)) (node (node (lf 6241624093) (lf 15704563818) (lf 6241624093) (lf 6241624093)) (lf 94300641405253634983526424) (lf 7449747535) (lf 68726792478797)) (node (node (lf 99517413499043) (lf 16107315312) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138605) (lf 122610110881991) (lf 132507057856689))))) (node (node (node (node (node (lf 1204357) (lf 141303419314353) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 92369177608216) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971885) (lf 122060287959190)) (node (node (lf 1187857) (lf 68727262249052) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 125357211287616) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545760) (lf 68725718556749)) (node (node (lf 6715326495144419672198) (lf 3326241) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405331) (lf 3246987285079943315464) (lf 16040927399)) (node (node (lf 10805813397) (lf 16912449541) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 14027448523) (lf 68727060930637))) (node (node (node (lf 1220741) (lf 679987) (lf 1220741) (lf 1220741)) (node (lf 11745435815) (lf 102265856147496) (lf 11745435815) (lf 11745435815)) (lf 4228341815) (lf 8120901717)) (node (node (lf 10134659219) (lf 7449862207) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 128657088397396) (lf 15906218149) (lf 15906218149)) (lf 46734412128323) (lf 6376054815)) (node (node (lf 101715094462613) (lf 3227973) (lf 101715094462613) (lf 101715094462613)) (lf 103915996881045) (lf 128106595131529) (lf 66528037642281)) (node (node (lf 12819112095) (lf 13422362631) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 7583965257) (lf 132507057823917))) (node (node (node (lf 6198790635083801870468) (lf 974903) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112224777) (lf 117659824472116) (lf 57727112224777) (lf 57727112224777)) (lf 864796144030826654) (lf 119311307448473)) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 131956697071716) (lf 16040452267) (lf 16040452267)) (lf 125907840344261) (lf 6376104017)) (node (node (lf 7969822190145161576584) (lf 1089543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 129206509461699) (lf 136904835899593)) (node (node (lf 88521357631641) (lf 16912449543) (lf 88521357631641) (lf 88521357631641)) (lf 855787295844155546) (lf 5839151123) (lf 7449960527))) (node (node (node (lf 1679533) (lf 140754200363192) (lf 1679533) (lf 1679533)) (node (lf 128104447402121) (lf 136351656640566) (lf 128104447402121) (lf 128104447402121)) (lf 106115691421857) (lf 14832853147)) (node (node (lf 47832447000599) (lf 3244303) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849705) (lf 118211393167559) (lf 4280131071041755430980)) (node (node (lf 120409073901723) (lf 13422362629) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136281) (lf 15906480331) (lf 15906726091)) (node (node (lf 29139809902627) (lf 14227767313) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 120960776315028) (lf 508967238281003088)))) (node (node (node (node (lf 1335431) (lf 9445818464107209818288) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 105563317338136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401697948) (lf 1777753)) (node (node (lf 663569) (lf 17249050861) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 138551351017536) (lf 3288703013) (lf 3288703013)) (lf 1597507) (lf 121510733455517)) (node (node (lf 7896026205551422750854) (lf 3162411) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538661834789) (lf 114912455614661) (lf 15973810342)) (node (node (lf 14832345237) (lf 10200743943) (lf 14832345237) (lf 14832345237)) (lf 101717107875993) (lf 13893198023) (lf 110016824881924623227781164))) (node (node (node (lf 188423) (lf 8121131093) (lf 188423) (lf 188423)) (node (lf 12282290339) (lf 117659019165736) (lf 12282290339) (lf 12282290339)) (lf 4228309023) (lf 66526426865689)) (node (node (lf 1220629) (lf 7382745150) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 119861129461846) (lf 3288719399) (lf 3288719399)) (lf 55531042054213) (lf 52232909938719)) (node (node (lf 101715094462601) (lf 3342663) (lf 101715094462601) (lf 101715094462601)) (lf 103366241058964) (lf 8560262138234951729288) (lf 16712016101)) (node (node (lf 14966579355) (lf 14362001415) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433495704) (lf 132505178595529) (lf 139104127590573))) (node (node (node (lf 368657) (lf 66527500640313) (lf 368657) (lf 368657)) (node (lf 3837174991453258285064) (lf 131953475846196) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738356260897) (lf 977398781112287384)) (node (node (lf 117108525703317) (lf 3326211) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 136355146301546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412634141899923931268) (lf 51683221241888)) (node (node (lf 50031738740763) (lf 10200743941) (lf 50031738740763) (lf 50031738740763)) (lf 855785096552431766) (lf 1053962173398221003) (lf 136905372803241)) (node (node (lf 725166411895472272) (lf 11274616849) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738222026781) (lf 46734814781461) (lf 16175194319))) (node (node (node (lf 647185) (lf 1153058409375531192) (lf 647185) (lf 647185)) (node (lf 128105521160357) (lf 116560715481146) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744825) (lf 1810525)) (node (node (lf 84023517438318590189256710) (lf 3195157) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607917) (lf 13893165251) (lf 4280131069392286416932)) (node (node (lf 981886983952629915) (lf 14362001413) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339638497305) (lf 14832738501) (lf 62129722712165)) (node (node (lf 55528357437477) (lf 14630469649) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187741) (lf 1761367) (lf 508967238012370992)))) (node (node (node (node (lf 1597603) (lf 958563) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 119856968712216) (lf 30239321546787) (lf 30239321546787)) (lf 1564735) (lf 48934106603545)) (node (node (lf 1712273) (lf 16980484285) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 125357748158536) (lf 11879686315) (lf 11879686315)) (lf 13356277955) (lf 1135028616763637916)) (node (node (lf 31338296188951) (lf 3309873) (lf 31338296188951) (lf 31338296188951)) (lf 4279914871868140961828) (lf 128107132035271) (lf 1908841)) (node (node (lf 2214846487) (lf 12080021511) (lf 2214846487) (lf 2214846487)) (lf 106115288703129) (lf 16040714439) (lf 132507057873069))) (node (node (node (lf 1237127) (lf 8389566517) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 131952670539816) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 66526426767385)) (node (node (lf 29139004497941) (lf 141304224751809) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 136353804124246) (lf 7449468967) (lf 7449468967)) (lf 97926681115943859833552900) (lf 6376054815)) (node (node (lf 101715094446217) (lf 3309923) (lf 101715094446217) (lf 101715094446217)) (lf 4353710855362368127014) (lf 58829979623499) (lf 16175145161)) (node (node (lf 8191210140627843104918) (lf 15301640199) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399003) (lf 1080978823360086160) (lf 9298240007368015970476))) (node (node (node (lf 1286289) (lf 4464643554372395663416) (lf 1286289) (lf 1286289)) (node (lf 101716168335525) (lf 105565330604086) (lf 101716168335525) (lf 101716168335525)) (lf 35737953509409) (lf 1794139)) (node (node (lf 7822122132367603810436) (lf 3178765) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416605737) (lf 138555109113976) (lf 35737416605737) (lf 35737416605737)) (lf 1630279) (lf 7181475939)) (node (node (lf 87421711769747) (lf 12080021509) (lf 87421711769747) (lf 87421711769747)) (lf 31339772813353) (lf 6241787981) (lf 1925227)) (node (node (lf 1335331) (lf 12214255633) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 4280040988602572242964) (lf 1080995317913600174))) (node (node (node (lf 1695889) (lf 1925339) (lf 1695889) (lf 1695889)) (node (lf 8560118005452542083208) (lf 128655343566906) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728441) (lf 6241869853)) (node (node (lf 118207768879251) (lf 3227927) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827497320592) (lf 1646665) (lf 128108474179749)) (node (node (lf 4093911069) (lf 15301640197) (lf 4093911069) (lf 4093911069)) (lf 66524816023593) (lf 5436465227) (lf 68726792478821)) (node (node (lf 95119098552483) (lf 15704342545) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021045) (lf 4353827965996922093590) (lf 132507192107185)))) (node (node (node (node (lf 172037) (lf 974931) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 136349643374616) (lf 96218610196643) (lf 96218610196643)) (lf 35738356211743) (lf 66526426882121)) (node (node (lf 3422724115) (lf 141304224522429) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 138551887888456) (lf 11879686309) (lf 11879686309)) (lf 1613893) (lf 6376087631)) (node (node (lf 3246879176145877778440) (lf 3277119) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 4279914871868140847124) (lf 119311039013061) (lf 66527500738633)) (node (node (lf 6375596055) (lf 12482723847) (lf 6375596055) (lf 6375596055)) (lf 136901614280857) (lf 5436465225) (lf 139104127639757))) (node (node (node (lf 40134926082057) (lf 991351) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999399) (lf 102266661453876) (lf 57728185999399) (lf 57728185999399)) (lf 105015911309471) (lf 136903762043081)) (node (node (lf 83418980732527781374738436) (lf 141304157634752) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 131956025983066) (lf 12819243183) (lf 12819243183)) (lf 117111747289283) (lf 122610177982622)) (node (node (lf 6789122479188201341064) (lf 3252619) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4353710854812276670486) (lf 120410416455883) (lf 15638012073)) (node (node (lf 2214830105) (lf 16107044871) (lf 2214830105) (lf 2214830105)) (lf 279255615845777434) (lf 5704933443) (lf 7584211051))) (node (node (node (lf 1417349) (lf 141303956185273) (lf 1417349) (lf 1417349)) (node (lf 97318121824393) (lf 119858981978166) (lf 97318121824393) (lf 97318121824393)) (lf 292768064398032928) (lf 423388398255423514)) (node (node (lf 30238247673875) (lf 3293453) (lf 30238247673875) (lf 30238247673875)) (lf 91880723694654925561987088) (lf 12027628456416746422278) (lf 1876069)) (node (node (lf 120407060603027) (lf 12482723845) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558553) (lf 7315628109) (lf 59930565173291)) (node (node (lf 11476967587) (lf 12885426193) (lf 11476967587) (lf 11476967587)) (lf 35738221977629) (lf 121510599237781) (lf 62129856913489))) (node (node (node (lf 1433759) (lf 2072701) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 109964048269376) (lf 58827831861283) (lf 58827831861283)) (lf 141300197695665) (lf 8389369941)) (node (node (lf 100615985488019) (lf 3277083) (lf 100615985488019) (lf 100615985488019)) (lf 3557187619) (lf 44535120453641) (lf 127558718357668)) (node (node (lf 10805813403) (lf 16107044869) (lf 10805813403) (lf 10805813403)) (lf 94300641436780481776779288) (lf 5302214727) (lf 68726792478765)) (node (node (lf 125905692565667) (lf 16643981329) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138589) (lf 122610110881943) (lf 141303419347153))))))
set_option maxRecDepth 524288 in
private def p2473645 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x256c5ce896301ba255c1c0834d16ca0dec1148952983720fc4284b6588aa2d944c14b9d88aa260c1bc8c1c96cb2f6c2bec83f10a915ee2bd857c967f255c22a898317b6252400d8b65173a258c60d882d105e20ac4bb896b130e100461987af0f5a01a434980d30bce17ac37c8b3e9867252400d88a10d221a4c03482090e02178c1974b89872a2e2260dc45513060d9c5ed88d0973b0d9c60d4b6588aa260c4b78bdb01ba2e744b18c33130e22e44bf83671086215442c882f0e4a2d92619c45513060d9c5ed8bce98630fac1944c2f872a0bc42414b9d83862e72614c72510b52e7622a898306ce2f6c5e848ed86ce23464218854902f01c446888ec88ab2e74073895b17b6037422a881706a6008400f86f112ae0dac4b188b717fe261c4af8837176b0bf45da4b7d8b4e1b4a378cc2d175d11565ed80dd173a039c4ad8c2908aa306c4b186f112ae0e34433871700460074617883d107625ac4bb86450e822df2617c38d17fe257c17e8b788de32e74073895b01ba2f6c6148c1b12c60e34378445592b62f4422a8b6712c511565f6895700420074434886507221c5c4a982530042007c22a8314985b105c5e44c2992b62f440e18963116e0e344c38bff108a1a944af8c2d1852255a616c021168b20dc5a24c29971a2f3620b88ac973b25bc5ed80dd179a2e746148c2b86a621a25cecc2b0c7625ac5f18b9d12c52f8e011801f17c52e761af837512b62e744a94c2b86a6309e011801d0c1221ac26b87170e76309a5e6c96f17b62f34614c63b184b25ac011801f0ba619fc338898710e625ca5e6cc25183a258c5f4895716ce256c17d8bcc984f14244b34c2592de2f6c011801f184a18ec4b58c1b12c62f8e45b8be3130d30964b78bdb01ba3074611c963117625fc011801d0c12135c61089670b4e141a610c4eb0c11307e1c3886a983b2f6c60dc01f003a30660e1812097b718745ed4c178f4a01a260ac69b182720fc4564c11836a0b242224bdb92de03745ed4c0f85ba0932606c3e108b9302e39e8b7698131aa44584c0789921bea602c7a91025300e420885097cb1ea45f24bb587ae0c7240bcc0312c60d4c378895706de2e9c4a947e5976a25aa378c023004200745a5821510ce1c5c5d38953049a1cec397873512ce25dc4bf850d0fca1bae37588170de1300e1b5837512ae254c1148b4a98031a944564bff88660d2a5fec2290e1d2fee4bf8bf985ba094a5fbc4eb0e192fd6164808497e71a845f8c6750d9d2fbe39a886497db0e1c4344beb87a211722bec57d11512f86010801d0e2e2f825f4c39910d12f9e34d88a8979b008400f886910ca0e644ab872f17992f963d5806897c719fc2e94b95972a255a5f0c753176d2f7e1e4845c97bb1d344324bdb8c6618a45b24bd986060cda5ebc21516912f5634d88ac97a71d4c5bb4bd1803e00740904bcf90862f122edc8ad0b0a22aa2e9c5d31032176a47ec94311f92f364bb883b06352f2e418885497931a9442288ac978f14f424e4bc5905621525e1c7c311512f062008381090d2efe178848a977b210442a4bbb864e1c025dcc6ad11592ede1278952976b008c00f8bb09767132c0344bb18b76175a5d7c38706952eb61e8888a975712fc2f24ba98f5e01a25d3c73d174b0e8c4334ba383be0a125d0c4f10c192e7e31d886a973b0e445cc4b9b8c7621a25ccc22906992e5e1cc8866972b008400f8b9385f60c6a5c8c6a111592e3e34d8606971b0e041a54b8b8d7618325c4c2f109192e1e3de870e970b0e8c17882789707100c0344b8187060d325bfc8b710d12df64b38b7b92fe169c2864b798042007c18d4b77873a21aa5bac2070651243633a888a843b01c410e88e7127e24325b9c8b716e30e34433431f907a0c6a18ac31510360c7a5b7c82106352db64a48945087e10f40424b6b85fa008400f831b062a20f441b83cb12d6261c4b1863b16d322dc5b3c38d10d12d964b5896716c713ac5a74b61899214ca5afc72f10c92d76322886496b7135c2f84b5987322d5e45d886696ab13ac3884b5391ce24b649f892c96a30e045a64b4f8c7218225a6c40109192d2e1c3834c969313ac39d8710968f20c442b4b4585fa0f5c18b4b4385f60d5c18d4b41907212bc376489f81a20e7c44f832a967f132c2f0832f07fe2cf61fe8068967716f44144b398c76181a59bc6ff0dfa15c43d38068966b1bfc37e857109992cae2cb8b2a966720bc4284b3184461cf43884b2f8f9e0212596c83f11552cae1668084961720dc5854b298ede1b9a582cb0500092c9e05785d4964b02bc18d4b2381ce0ce2590c0e70be92c7e3208608963b239458dc0551197232c46c4b1986da2bda462c8c500092c5e0028055118a250446b4b1586c22bda3d0c60f10a11e7e3d0879f00d12c4e41883169623211c587c42711552c363c08b0b87c22222584c4eb0c092c1e2a2849c960b01c4464894311c92c0e472807096030c0c4144aff871e051a42dc85b102a216257ec0fd0c112bee2758af984521c4257bc82d0e32214a57ac82f10a92bce0fc832c95e303442f44aef95b62152576c4c9040e1bfa575c36d14ad2ba652b8ae786ee2892572c60f15b617942648ae38c3618c45494ae195be295c1b68a3c95bf0d6c1b08a4095bb186c5584adb95b6189c30d8aa095b72aac3088ab695b32144416882f1549) (ReplayFast.packedGroup 6 0x17da66ec097012a22d439a881299b7070c4f04cd981ce047a66bc63f0c76279425789e899ab22e45024cd3905a334636b876f0e321b9a464c9431191333e068864c963b2c740384ccd8d361b3a665c7b9101933262d387e6998f0bec19c4cc588422cb2661c39d04f5330605b8318997f070c3694cbd87961172589c36d05fa0f2c5894cbb8b7a32e633885d0996f1cfc38648d791ae015265ac35b13b132ce1ad88d099630f244454caf87ae222a656c27904522762655c5bb195302ec2ea4ca786f22152463c37310a9231646388c4994b105c1e484889947204c4fe4ca187c2222a64fc0bb063132763b88886993712bc3734b1f81fa2c7a64cc41b115d325e05d81f1192b0dbc18d4c938e6e2cbc3864c918dae323e3bb86e6881f12642b184d2881b103c031840c991b07741a2832c99170e24644c22904f12e0e2028b82990f15b42b486fa990b1f44116870e99070e241a44c8195921c6c63fc4eb1539311e2798c4698fb056c3364c7b8ade133263cc4f118ee1c3430687d10f9e04140424c77802e13c438687110fa208ca63ac56f09a5319e6338c7514561c7454b4c758e521c6c5194c738fa22042638c05900b6025c3dc881298cf319c5634c6f8e2e00a401589690e4631b637f897898d70dbc634c03f0241319e54d8723146d31964398c638d422b02630c6070a2a183262fc1a50362122262ec4010655316e274870c98b30ddc42d4c578c7a1822597c7d1165d315610a824e98a7187c6014c5185e21212627c83106da2ef2626c61b10a9312e110834c98931c5c4284c478f9e1c32621c83111a131064188852987f1c3c61ec71710a530ee3de88a89857183c42d4c25842a1c52607c22f06992f8e421885297af1cac42d4bb5842a0cda5bdc42717912db6307885496d71c844294b3f884222aa4a2c72710a5227e1cf88668fcb260c59f889f0fca0d4c22a894f0046007443388690e2e183c324864b12d6259c41c89770e822dea3f2c455129e1f94615489f967e260c4a28b6b113e255c41d883712ee261c3a488b712a60da44b1489f90ba227a5b5c35308aa253c06e886b0c92190c4b5896f107a20d44ab8987116e31044b14945967e260c4a2835301ba008400f8b6b17ae258c45b898716da256c5ff8bb512bd2db61ab8b6c97af0da45b64b6b86a62daa5dbc64310d525164ab8b3f06a6260c5b5894506a62dac38b80dd004200742258bb712b62ebc5a5821517ae25fc39e8c0f12a52f5e3a78bd6928b258c42e835308aa253c06e8949128a006c39e873b12ce012c0a280d112d618945f14bd790ba11544a780dd1292251400d874d0096051c0a28187034e07425dbc35d16db1cf44a94b6b88aa253c43587e58c1e190c3f2896e967f260c22a894f17ae255c5b58b6d107a25ac324886908aa253c32483a5074e258c4a98b3f10c92e56210833696db11544a78bd712ae2db44b78c25172a21a25b6c455129e190c61d8868967f008400e8717167d2dae4c18bd712ae11544a78b6b107a20ec41b896b12ee261c32488b712c62db44b78bb7184f1cbc4354bb787262fec4ad4b6d92c611544a7864901ba25244a2801b16722db443587470e92012c0a38145030e06a40e84b6d81ba2ce434d8455129e0e4c611895a96d7260c5b68b6a972b183c3f24b6d88aa253c5ca87e516da256c61d886b0e2e0374010801d069a08545db4b95987630f25c9c73b10d52db65eb8b9496d7260c22a894f01ba25bc3218c3b184e260c4b78c3b08aa253c321886b16d61cec312896696d7260c61d8bd712ae008400f8b9312de03744c1896b167211544a786430c1216544ad8b6b12be2db41a54c3b88aa253c5eb8957184b008400f83931726256a611c84718452f5e22a894f17ae30ec6128c3897f710845e44bdb8c1e21a25ebcc3f102a2f5c22a894f01ba2fec324896b106a261c45b89630d4a2f6c4564bfb987e11544a78c45113f2fec22a894f073e03744a48945003603440a28c4300961d244bb889f0bcd31161cf886a98870e7c43580d10e8e149c4bb85ed113f20cc44f8986987f11544a78c4312c630fc61d8be9184b11544a78649184930fe621896317ae11544a7839f01ba25244a2801b187e1f94435873d0e76012c0a280d117c625aa621cbd701ba31065ed8bc88fcb19243f24c3f97ae11544a7839f187b183c43586190e76259a61dc60f18730e7c4344c23884222b25fdc96b10722f86397897697b7105c2108baf12b52f5e5eb896f08aa253c1cf864310d203745ed8c2297af25bc22a894f073e190c435873d17f625ac312896717ae2f825fdc455129e0e7c32180dd1292251400d80d118422fea5edcbdb12dd2ede39e8bb697b711544a7839f0c862f6c4354bfb809605125edc7170042007439e8953167f1cd45fd445581ba11544c18b3f01ce256c5ed837b06e6254c4ab8c3784522e0248fc071086223a449d891e986b081c60ec7450df92f6e59f80e712b611544c18bdb01ba30744b18bbd1062255c6168b8c96df106c4564b3f88aa260c5ed8b6f167d30ce1b98b9d906215f25b7c37310622d94010801f16dd2d961b98bca967f25bc22a898301ba25244a2801b12ae2cfc4ad8b9d12c62e341c08439087602145b2882d105e20ac4bb896b130e1004195832901a6032c1048201003201a427684c1178d2d9622a8983167e)) (q (ReplayFast.packedGroup 6 0x19044f2871f168134965008503139a34642f7864d0a06273468c89e90b7620e4057813b0dbe183c04b80950122263402c894d1a4a1c5c3908cdf13a209e40ee821101860064272852d1a5b127c2eb4d2590821b7c56c4d198c1e192431e8647140227b44f2882d10821c7c4284cd78cfe221a281c2390dbe183c02d80591a32140c50287b91a4a280466b8d2c9a6b0e744334cd793f21b5c11c8cd713da1c5c04b80951a6219fc4f4864513ca1c6c4fe880d1a671ef46714d319066221a697c5bb0ba9335e4198cd69a5b27e436b8239140a20cc3744d25940a20cc4fc86d70dd220fc41987170e42274442a8d21812a02441a98367195933762dd88288a070444057860f00ee01cc4c6805b10e627c42a786a11a4a27a42f08503102a2064416883b1402275431d80cb13da04244c6894d0be217d426b80e7093a276400c822f1695140e30780af1a32348466e887313e234944f485e10a0534ae117871499b708bc3884503812a025c4fc860f047234944f486d70dd21bbc38b88111a561c5c088860f1a5a2804322886713ca0d4c391850313a204845d38cda9a5b27b438b860f012e0254048884b0e42194c5de89d10a5a0d4c38582789a5718ec31c8a010e3e279268bc05b00ae345a66bccd70ddd33766908cdd015e1b7c307805b00b21ed445088730cde177c4f889e91072349e2de85d49a4327e443a887313ba27c430786a11a4227f43df8d269a53070c5be4d27993222a44f0883f116e2802692c8390b7a348e33885d49a33183c4fc87770ede28144fe8d191a4322d445c8a0113c220b468fc83f194d347643a887313ba27c468dc41b1721346666e876d13f21ddc502805b00ae22844398d178bbe1a5266ec9f90c1e33745008d190eee281468d83270646337c68b4d1b99ba28041e480af0472346a68cccdd14020f2405782391a32346e4ea83730629346641689f90dae0c9c1918cdf0dd1345e416840113c20de4685c83f10ad337e04a80910e2e1c8413d89d099bb08e44fc86d719be27b431d8cd713d220e437789f90eda1ddc3b78cdd1409337e1e489f919be342c3b6876f19bb33744fe4d0b8792337c685883b13aa0fdc20089dd13c2343e20d8bc89a170f2466f811113f2342c11c89f90dae343c38b86e89a1f08e44fc86d70dd2025c04a8d0f13fa2114689c8111a231ef46384d0f8e2e015c4a6871b13ca191406d832310cd342e45a8cf993fa33de3df8ce3908a31c266fc9f90dc62812638c6a511511b8e4198ce6847716ec33f85d4847333dc5008d0b047208ea120cc7113c908ee0f28cf913a207c44ea89e10c1e08ec05786e313da09044e686490c9627a44f2883918e316ec22cc4af0bad09064f089d1047602bc37189ed03ca183c1ba8d1701ba039c19489d907920d2c20b81c306ea048412084588dc7183c31f864313ca27340e1803f06ea048211dc1e5065908e668589e119c633dc500860f06a6218c68789d5073a0e1c1cf89d113b2273437189dd08320c0c19c833701ce085411d823913da18fc66b89e50a12135c38846e399ee28044fc8ce31a16278468789d5073e27341c389d9073a2744431886119460d4c0f286df012a34444f680e71a2e02bc19783f71a2631c424f86e313fa337c16e8d0513c9345e3078d158386046a689c9f919461b5c36f809507ee2814638883313fa1c743734d1199ee28046718d0b13c2343c4ea839f139a0e744e8886310c20d4c0f286df0c1e025431f8cd713ca070c391803f0a1a04842d380af13fa0cbc1fb8c709a1f218c1a981e5012a02440f889d1072209d44ec821505f62e52685ccf71402342c1d1839913a207c44ea4d0b99ee28040f28cf913a2342c38b871d1a22219a685c9f919ee28046718d0b10ce343c688c8bb13f9343e3b787bf0fce22a42d386a513ca18fc4f64d0b93f233dc5008ce3012a024c42e848b0e6a27f43df8d09882e22aa67cc0950122342a671ccf7140207944fc8095012233e467189e11a1227540f889d10746342e39e827a9a13205436b8399108a27b466b83290802323c5024ce399f233dc50081e513f21b5c67189fd0ede342468589d103e20b7468389d513ca18fc32589ed139a070c424837508c227641e48d0d870e0ca2685c8151a02276442489ed19ae1b9a684c76f0e762794683873d13a1341e16e8d058b4e1fc2671ccf714020794307884513da18fc32189e5139a070c682874f10c627440f8803f06ea275467181209a0b33dc500884513da190c4e681c30c7e27940f2860f108e276468089d103e200fc1ba89d502420e1c6714d01812a02441c8827a99f333dc50081e5012a024438b884513da18fc4f2872313a209ec1c8884713b133de3078cf913c2079441f882d19ee215c1a9836106ee34044ec4cf7905a025404887170e4233dc4e84d03908627641a983771a03274404a8091045209c267fc417084e12241f889dc99fb0e042464cf983ca33e44e88cf3907e33ca67dc37b10b533e604a809119f2210c4ec8229071209c267cc82d012a0244428871719ef09ec67ac35310a933ce4168cf18e422142677c4ad0dcd33b625284db0a1133ae068832c99d319bc24f85ea99cf1ddc4444ce58b7e170458b4ce3815e0cb2670c735116a219a651c097012a1db43b78ca299bf19144f485bb0c1e025c0488863070e14b44ec84d71092) (q (ReplayFast.packedGroup 6 0x21645028beb1c3e2752710c777110d387e43d89dd1b630f5c6d24d5991762fba5f5c8591ab236ac5008db11b9e27344ec8beb084e377643d89dc97d727645028ddd17d637f645d8be897d727644f081c306be21ec5f589dc9bbb211c45589fd0f7e37726d8ca0513da36ac500885900ae016c33786991b6218ec5028dfd106620dc4fa89d517da0e1c460874110d537f650289e110f637f26d8c63b071a21ac6d888331c371cbc4fa4db18c760e3443488bb13fa36c44354ddd90ee27e26d8c72f1b7627d26d5c9ed1b560254048805700b620fc70a8a05105636c46ee8e1b10a21c5c34c8d9113c2322c4e8872b13ca387631c8b089c3736c46ee8a051c3320ac2be4ddd9b56183c30380fd0c6a27326d8c9d9140a36c4415883f1b56377442a4e1781960caa70ac87310b1377630786311bb9384e4e680fd13b138461e58d6c9c1f005427881070c1938363c08c9a9b63015c02d8db10d31382e1d084829bcf216434689e91a8b20fc6c34c498c62216a42ccdab10b219bc4f88de713ea382c5008c4913fa1c6441686a11b32279458489ed0c36306a624cde713ea382c500882d10b236ac4a6805b189220fc4f6860509e213ac26789e51a8a382631888509893382c5008de713ea20b4420861b1892382c5008e0913e21a744208c3b1b09382e7058e091bce27d442c887110ca27e438b8bef13fa1dbc3df873b1a3333244f24cff812a024c20b8cff1a32122a67fc095012633fa705c8911c1135d630c8d749c13015c02d86969c0f025c04a876d0eee20343e689f89c0b088c3874de780ae016c6f386969abf36c46af89d89c07108419c4e018f7a22aa6ffc72f0e1d37f65d689dc9bf718dc42d4df98e8e2d826fbc5c30d3a186c2f84de79122379a6f8c0ab0c0d379e6fb8a011be221644f8805700b619bc34a8de713fa37ec6fc8b61812e02445b04de7812e02546f34dfb8e6237e64f286a11b3137de3978859112221926f8cdf110e201d403b87d69beb1c943158b329be71e8c04b8095116a1d044094df18f461ef44f88097012a1cb440988b5140237be41f8ded8d4222a26f5c2071bc31ccc37f4da3883622aa6d0c8391a7d2d3604a809307322d326a6c2fd0631345e36b86e891cf239c0384ca38e4a21425a8c72d0df521664f880930122015c02d86950d2e345c5a88ca3027e0d4c3248a010c7a27b434e864713ca19bc6f0860f0d3a210445487bd1b0a1c5c42c4ca38c1e19bc4e68da31402191431d89e513da368445a869d0b86183c04b80951b061cd43e6886710261e8c4fa8d4d0e6a34e41c389d113aa1c8c41d8ca29b431a746d04da3939a1774307866f0d4220fc6d1863913ca2d944ea80950126366436789fd0386278445c8401091a2e241a98bd713a1368e41f86a11096273430789ed0ca6170c04b80910be2135c296871710a2216c416837b13ea1d2c4e84b5181ba368c5a84de98b8617d26d1c6a10c1e18f46d14b518d4203743078b511b4727b42e188450be92d464e6860f0cde18e431d89e514022d446d188b91bc12d46500883f139a30cc4ea8b5110ea22646b0832b065e27841d78207194e20b44fa4b51907e2d4468e89e09bcf1e8c4074de5884e22b26f1c82d0dd137866cc89fc9a430dec69089d09bbf170c34e85f49bbb2c244f24ddb905632726ecc9e91baf189c42a4dd58986374e37d8705093937463378bac9b9f024c048839f0c9236ba6e6c1e50dd1372e2e18b209b932c844e64dc7991627426e2c9cd01a20e5c0a44dc386c22f3a6e0c82b1b7f188c5de4dbd83e2093a6ddc781110d36e6039898d024e029c0834db7984627826dacd8113c936ce04b80910e2e1c8429984c913e936c6049809106a60d6c1b389d5139a18f46d7c0d1029136b63b688869a8b025c04887170e3e35126d5c07700e6198c3604da9886627726d3c3e11b4b20dc4454da39aa627826d0cd7513f9367e435838d11813676049809101fa366e1c981469b33169c31886cc9b2f0bf41e583169b2b0bec18b4d9381960cba6c8c09301220d4c1b0837913b2273407e863d028d363e07e8c569b1b18c442a4ca78c6a329a6c5c3ab01a20eba6c4c6431871361e3138b329b0b025c04a8811113620326c1c097012a22d439a881096a72d4c0384d81812e02446bfc4eb0e7618fc2984d7d8c7e21aa6bdc6291aa535e605d831a9aef18946bac5a70d9935ce05d8d718c5a12bc2e94d6f85f620a26b6c8391ad707c418b4d6985ba116a6b3c1f10dd5359604980911ac703f41c581469abf024c048835306e6357a6b0c095012601d40398b51089212226afc9cd1abb03f40a34d5b905e18bc6534b51812a024c5a84d5980b6015c34c4d578e2e08e26aac49f0ba1354e0e186ce9aa3024c048835306f2353e0a389cc9a9b2c844ec4d4b83e20c6a6a4c03f03e22fe2590c8491641351e16e8250995718446554d458a6627926a1c617107a32aa6a0c2dd0fd134fe25785d09a7b0f2418b45038eee1ba211cc23913f21b5c374876f0a0627f269dc5bb0ba134e604a80910722322269bc7bf1151349636b876f0dd1140e11c89f90dae1ba44fc87350a05328e11c89f90dae21844318ca30dd134661c689d88a071ddc65188b51409090630780af0a06273468c89e910723494321864b048227b2692ca0113f208e428189cd1a3227a436b8d2513da) (ReplayFast.packedGroup 6 0x210c42b8e099c122a42792c77111113c8e33a8aa29e43202c2b688109d6720cc41b8eb29e3f0b4413d4efd85f621240738efc9e0306e43694ec787463c64763885715223c0478c83a310ea2ab47628aa51e3b169c7854f1b8c8621a278ccec914b622ec78bcaa91e2b211c789c87b10f23c465518aa71e1f1a8469b4f0d8e9221aa785c7810fcd3c065d388bb1de72aa4770c7bf1de53b3e4f4896d1dc1215e7648a5b1d9e0d4c1d18aab0742284c1ca885714892326464800490af20c4421863510ad3bae33a8c9c85bf0b7c465c05511962452493c93f124d3b4605783189d9f3b2452d8ed110923bac5098ecf15563ad4311836710ad3b3e7678efb8ea6219a778cec914b6284c24283eb148a0d6472a848b03720f2407387531de23bec7804eeb9d9e3b2452d8ed1109217bc7818eea9e0b1dbc5534f038ea621b6325886c9ddf02a40c080d89ddb077c1084ee7808a04fa767cecf1d92296c76888490bde3b9c7768aa51dd612047778a131e061d2c4248f049e131ef4783c4d70e193c165c38c709e07039c424821504aa30c452282fb1dfb0d6419d4eef808a192c0a34ee98cea221a773cec914b63b4442485ef1dde3abc5228efd07920fc455688371dd20bec3a5884910d6192c50980e706b23b9c41b82fb1dfe09ca780c2fb04f63bfe0f283169dfb3b2452d8eef1d5e291476888490bde120c0dc8eeb05f61d2c424886b0c1e192c50980e706b20cec10a82791df700f408f4eef954a3bb67778ec914b63b4442485ef1dd23b2452d8eed1da13bce43c8aa69dd33b2c5554ecf9d92296c7748eaf148a3b444248875155a20dc7678a5b1ddb212445d8aa90d4a21e469b8aa69dd33ba417282eb08f626b476885ef1d923be408781ab1df629140858aa51dde3bb452d88491de63b3e7678aaa9df70f1c43c8ba318613be600980ab078e21e41424ee9954a3bb476885ef1df23b247688eef14b621247744ef9954a3bbc76489ad117622dc5548aad0f023bcc08681a51def120c77ac3c911113bce325886a9de3183c4354eef905a20cc55588b715593bb67648a5b1da221242f787531dd72aac75a8eca9dd32aac2f78eca9dcb121424583ef0352073a769c7bd0e193b4655084eb0e7e3b2452d8ed11afa2aac75a88430f421822768ced105ca2a8439f84eb1d92296c7608aab1d6a210c7728ed29dcf085419d4ee5935a27a4320804501f614c4042858b0c093b46550873f1d92296c4d689e9108e3b8c5098d7d1da1324e2758483192606a43064ee38e7e13ac320804504f214c411386090c0a03ec2c580849dc30f241f883ef07da2ab403485b111121db44094edf8ea618fc4364ed195563ad47684edd90ea22f276dc75310d53b661f584869daf1a6c3024ed5893e1bb2769ca131da30d9c4294ecf86b6214a766c1a302fe073a765cadb10a13b261c48ea89d8f2aa43a788669d8b1d244334ec38f022222760c7531af93afe27686049d7b151c24e4ebb8b862a8a75cc9e912da122c24188b907920fbc1f68aad111201a43b685b110193ade25e852e9d6b20b44188eb3954a3ac65228eaf840e30c2756c0691d57131c37d4c1786a60d6c52283eb09051ece3d38c168f631ec403387b2925725044954ea984520d22753c83f1a6d3a9638e8d409d472c444558ea18836295a74fc847108a297274eca55109229c274dc8411086297274cc22f06a13a5e03280630f693a562748710888706c40da8b388883110c03f84409d2710bc35b88ac9d23039c31085f69d1f0b7420d845a9d1b13d42c4859710193a2e21f8b2a9d131a4c34880689d0f1a8c36985790be13a16032806708153a0e0da84449d031dc43f34e7f8c2234ea73ec32d0652063406b4e7b887603e41a54e7994ee0f445444b35966a39de01586fe9ceb15b42d94e73860639c620c83369cdf1d3c69a4e6d895e2a52735c1fb0df939a63388e6790721742732c03f0a11398e2de8da097eb00e45fa4e61804e00ac2f44e5f8c4a16f469f4e5d8c7e2f7272dc7410e05396605d81209caf0bf417d8a549cab20f441d8aa49ca718ec2f34e51938a0212727c1b10c1939362e18828960321245804e4b83e21ba2471c94111c5392617e88289c8f12642a64e459582191454a4e43804e06345f24e41815e047271fc027005617aa6f3c6151665361641688509a23344c50089f517d621046f387170e3227f46888d849bcf344c6f38a009c7b21046c34e3b80e203b4474893b11f138e617e83169c6f22dc5a689d49c6b0bec5914e3385ba1fc2689c85910ee344a718c6fb0b7618446aa4e2f8d4a35d26fcc6451bf138b641a8dba9c4f18642dd8da09a2721644fc8d130e2e1cbc39a873b13ea27f44f286d70ede389c34689e91c5320e464d4e278ede19bc6988a049a27344c5f5885910ca38a47134e2b8c3a354a714c8bb13c22f2420d8ddc9c4f27e467c8bea9c2b1a9469b4d57906a221a689ce15140a344c39789f51066355a689ce150c1e2fac02b805b0cde344c34c8649139a389c45d89e10d4a354a689cd131c4f016c02c8e150f6e27f450280570d32177432286fb13ca27d4419871b0471344e5f58845012a025c6894e25908a22a2711c9e113a21ca46834beb90b221cc5f54e1f838611726d5c5a70c4a12bc2824b4383e22d0a5f5cbeb1b5628044f6805700b618ec34c4beb8cde)))) (q (q (ReplayFast.packedGroup 6 0x20dc7964f13908e3cca749c8471d253c0e41b8f389d2321247484d618802358277fc83f10a53bbe1d38f029d1700ec7454e958e623a5273dc38b1cf5313e1ad8c4289c3186c62740ef805e03ba171c08d05c50b8604682e0838b022c0e240bf803e02fa0fac02103e903c601780f081db00bc076421b8062086a26fc03309c112d601984de8047008c25a44b3804612ca25bc023096d010600e80408b53023c2d44043803a010a776c7471af93b9614c8eec9dc70e646184eaf872a3aba5a6c8b7169939d604b8e749b3b190c6ce4c7b805631ea69cc73d1a7131d60158c748b6f025c2db44f5807613d2268c02b09a1012e01a804a8b73025c2dc45b3812e16ca2dac0970b69035601380d481af009c06b40d9804e036217ac09505e90bce04a82f285f3025417c41d38126074a023c035008d075604981d4809300d402441cf8126073a595c03b1655041e01b8106821300dc084410d806e0432085c037021508ce01c8232821f00dc08744cd8056133206dc02701b50bde04a82f6842700a410941d181260742269c02b09a5133e01584ce89ab00ac26a421180520842106c0290419083e014820e841700a41054ecd81263b32767c0271ddd391e2b18e46881f00ac2074ec38c462c8275cc79b0df9305e0e1836b08b92cbe022814688ef1c64428425f84be26b44f48435086e021460b847705e22cbc39c88110b121c3275ac4f30e2911de554847704bd3ac60e6848c9c1316642c588109927202c2c68812982f097c60b873913d226b421b8435010a105c6238aee982f097c2378c1715563ad44d689e9086a10dc042843314b6105c64987331d5e3ac452282fb1c113ace5da870e9c132aa455588471c1213a42798a9115b6328a704c847176a1c42649caa5182e2aac554871904be11bc75a843314b6211c4d689e9086a10dc042841719263822673cb211425324e42384e90e7e3b4c4554c1784be22ec5548477886611da577cbc91541239620b8b2c84bf3b2452d825f05e23c5a42bc4970e21097e12f8a9110ae3b2452d8aef1556210c38f8aa51d6223941d083951426291431b8bca91cb3d1c12f8a9110ae2bbc555872515523b2452d89e9135a2cbc4218f1911ca122c0d481a50396305c32a860695df3c645d344779e2a296a12fcaef192611d417282f107d629141f88aad106e3b2452d82fb07da27a44b683ef00d20f2423b8f4710ae1c5c7598aa51d8a131c555835b04be165c3eb879b1dfe1c0a12fc4c70e22097c12a8ce69d67324c1788aa915de0fac52283f1155a20dc1e48ec299272bbc1f58a4507e22ab441b847710ae1c5c75c8aab19262a9438c8ecf1551324e23b8eb915de0fb44f4896d07de01a41f88aad07d6291442b87171d92324c1d08a1314b62aac1ad8843106e3acc2758f269d67131c388825704c6339e381856d0a59324e23b848b1d722bbc7648a5b1556210c1f788e5135a27a460b84eb1dc6073c77281a50c192bbe23b8c931e8e11dc2448ba71d92296c6738353072a29145778eb315512bbe5558831135a27a45978c5f03522bbc770c4eb0c193ace23b8ba715563b2452d88431e25339e23b848519273b2452d8ba715560bc44218f4288ef3d1c42b871713d225b464983c907e20fbc23b83ed155a3acc0348ee119ce2a9426388bd0fe61bea76ec2590a59339e555871915521f346734c939d92296c7708aab10863b7445c8aad10563d0455589e9135a3d1c59782f11d92296c42188e5090606946498c169dbb3b8476e4aef9556210c5774f49808a0522673cce7154d3d1e47288570e2e3b2452d89e91e323d1c5488847174e2aac3928aa905e2202c4088c17188e39d27a3c8e510ae1c5c7648a5b10f62a8c4238bf715423d1635688a89e873c4c5544edf842a3bf275cc3a31dbe3ae279ac3a31d893c9e550862310a93ac61a9835b1d613c667648a5b1e322aac42188e510f63c866f68aa29de718d45b24ef1840a1bf2770c3a31d92296c42388e510ae1c5c6be8c1798e22a82472c8e505e23bca472c85711ca1ef438b8c1707de27a44b683ed00d23c8455487db1e4d3ae65508ec51e063bc260bc8e51d92296c242835307460e841ca8aab142629144218831182e2a4431b8854982f23942428395148a0e8450987bd10ae1c5c7648a5b0e1e1c3410a84eb1dfa2a82472c8570e2e3b2452d8ee115520bc445d88b915562ab4423882b11ca11dc23e8c171d7236345484eb98f7a3ae2472cee1155222e455688bb155620ac7648a5b108e3d0c3188cf51e8d236679c87c700e223944a188d91e8a3cd27a3c8571dc22aa445d8aab1e861c7c552863111722ab44158ec914b6211c7578a4506b621527a2c77f0efa01527a1cec914b63b8455488b9155a22ec55582f10f7a215c38b8a9110f62a8c35086751e861c3424184eb03722b6c3674f439056211c7a0c3530742284c797c63510a93c9e1e483eb07e22914556883711113b1e26387028f2f1e543cb806891c7238c03848579d92296c7638aab1086215c5488f2f1e4d3cfe2ce86d29e4f3b1c5558eb51e4d3cf60dc86d49e77142c2868491096d3ce63428f3787ce222a79ac889110e0f9c1f2868300a90ade15c82b7066d3cce2178f318d5622b2797c3a1072a284c522863716c93cb605b83e70631237e02a893511bd3cae3568f298b8617c2793cec914b6) (ReplayFast.packedGroup 6 0x3fae4228aae9fd321145584fe79d3e207c42286710ba2175425780bb1526285439d89338726219a08acfbf022a29245228a470c2216f42fa88ad1eea037420d8a3d1fba290208acfbf022a2a945168aa113822a04499860f0c3a392450949339546170c2fa8f7501ba3f7452d41159f7e24cc5198ab1022a2aea7f2c4291c753f8e47b88e6822b18442e1867113e626dc2fa86cf115a3dd406e81b9032e10a420d8a61150e3f3c1c6848b06de0454433834f05a21c5c4bac21504a124ce7df893312ea28bc30885bd1fc317d44568f7501ba106c5128fdd145125d64ba860f0c2227043148a83142a39261d2886892eb3efc4258e4912e93f761c6834a9c9316f433885f10bea1b343f285790b7a392436d86d90066174469784af016a3f72724c5bd1c913f7e0e288cf12093f7625a8fcd800a24ba4bac1f113d626bc4e0867115063dd44568a5d085610a41c68fcc92673efc4d989ef14622b0c55789c10c2216ec499835306de285c43388690c962a542f888ad09ba10ac21488dd0e6a241455f85a71aee1b4c34081c49267270454285bb03e218444f8897513de26cc2f885f51eea22b445480dd14be10ac2148583071a205c433834f12661c5c10a824b049e0b44245848503722e0c36985510fc613fc2d44fdb8cfa3f6625885d09faf292434e8a469fa32a8c34e8aa09f8f2b6c7df8fc7155628e45648ac1156e294453d89c1151a0bf40f889ff13863e547e88353071635e450f4fc7907e3efc56d8cf51f8d3f564c789cb1f9e285a7e3cadb1f8e2aac51c89c313fe2b245608a7b156e29444e08fd115193f4e48081c49fa321144e0867103e222b421584291f9b3f341b78fcf8b7a19c436686cf0af6237448281c502e6196a7e6c6cf0372121c7e4c3c91c713f1e7e3857d1f9228ec5198a2d14623f2e338895513a220fc45487bd10a21c5c38c8a370d9a1b3c2ce81b91012121c2028be49f9320fc1b88a4514961c846c34fc78afa3f167e2837706da288a7e2ca2906e229027e1cfc306ca0dc451e4fc394460d6c5124fc186e221524e0c3cb13813efe35086a5155d3de67508f789f7b17a424b86089f7719d45604fb98b1616542984fb788320f4422d4fb594521c745454fb390aa214c56e87210c3628ba7d8c983138627fc5698a1f0d9e1b340df81bb1f5f16942d08b1c9f5b147c291880c9f57034c1ff832a9f53039c2fc4fa79f4e28941bd8a0a9f4f0d9c1b28a069f4b298c3bb8a609f4718c45154fa180ee01cc3604f9f8352073a7cec7b300d23e6e26587009f330b1c16581e29f2f08b438a4f9594ce3dd453d4f9395921b8c5674f918e861bea7c7c7370e193a6e74d88509f1b16542c8849c9f1700ec01b86089f1328347c3cf7514153e1653b8f7514c53e0e2c585b69f03070c3684f7f8cea2af27bec41b084e295a750c8ad1eea3a827bdcf7514ca34dc5314f7994d6308c52a4f778dae1b9a7adcf5b159a1ddc5634e77805239da7bac8471bc93dce3198f718b4e3dbe01f850a9edb1af42cc86c103661c143044f6b80fe1b0a35fc029004e0cb235ec6bf01021af27b4c07d00f21b0a7b3c1b302113d8e7b18f658c6218d45084f63943e18cc54e4f4d897614aa7a1cf4d1e853d8638e87271591012e048804a9ebf17a42f3856f0d2e062c0a4852700953d767ae8a2506be281a7aec37506ba282a7adc7710f022b127acc63514313d5e33a8aba9e9f285c0738a5e935326a47a788869eab3d4c34b85e49ea717a40c785e49ea3040c1a54f4f91120f5c33a8a489e9b186c31a8a149e97186c4ca4ee580263b927a3cdb1110e1e045254f43956e187450f4f41948e186c5284f3980ca05aa799c03b00721c524d6c1df13593cb6504839314793c9e0f88b449e2f29841c98a189dcb032c6b5c32d06560a9410649c9899e17924d4c9a9110d27163228b9293830bf41b48d6a937b10641ae845a8a93152424e49b98c8a26d63a3886a9363070c1ba8460935b0a6410549a98cea29ca4d2c61d1641268641c8f26933b184478b499990563bfa00cc981003126564b8899c932325b44cc498d92ca26524bec95d132125364c4898c928726144a1494192fa250249fc969127d24ee4ac893a926f254449b493592f224d2491c955124524464b08910921f25d4487490b929a242a01ac025006902160148ee4809700940254047804a011a024c025009101060448040808702240214041805a0102021c02d008500460088084801f003c042400d801a021200cc9c1003126764d88018933326b400c4995934a00624c8c99d003126364e480189287271400c4941937a006249fc9a9003124ee4cc8018926f264400c493593720062491c995003124464d08018921f26d400c490b931a006203dc07b003101e603c8018807700ec00c40398072006201ac035003101f603e8018806f00dc00c405592460152002c9230009241e491890680e324d403848fb926a23ea46ec93b11b9233e49d88ce919b24fc46648f7927e23da479c943122123be4a188ee91d7250448748e99282242a470c94111e51b7649b86dc80e323ac03848dd91d201c202ac8e100a9236e46d8054919f237402a4005919e0012466c8cd00093c9e36b8b3a9e331e046984c79802231e278bc835047531de0088c769d1b00ec7464e0f8022383a572c84b15c92c364198b0c9e2b)) (q (ReplayFast.packedGroup 6 0x28c47fa8717205a28e438f905b14553fd63509071147218ec5f78ff4a0e3419460d86351f46281c837c0fd16c541967e18852a02330f408a901115862b2c35090650e2e1c848168ad6a0cb2704547906515ae41ae31d8869071a4002808d06b20221a6c3508abb158218ec81687171c3a2fbc54a8abf0ede41b62d387bf0fcd404683590110e2e40b45648f610e4641b454e502d8c762192808d06b202207c4692902d0c723fc4836d06d15a540b64e088a90f8e07c43ab9071115a10a42158f751c720f4c837863b10d22fbc816506f938627fc54e906f00e200fc48b82e304a541c61a9835706de2e6c837ca8d14ce287c31e80fd20c618242ca8e7b0d8141ae83590650e2e416a836c73720b541ae832872120d31cac54b5067807e13ee0e1811e89f313ec27c86cca0cb0dc442950638c7a411e07e8606987b30f434d9047022a1a845188a49158238741b88d8d1529405e0e286d4987b411c08a901714a628ec56b8371187a22a43de8bf7153e4186318872b10a1417e2648b6309d617a4092852ea0bb235c82cc6732091412e07e80d4a093168c366502990e22a2280bcb6f2096412445490170f7a18c45fb89e514fe40a482c8d371535416e70e8b6317ee16640d986c0a0b339dc3d18c470df6414c265881317060bbc74488a0a093412c45490170f7a2fdc38684f320a641548249021194640a282bc6ff0df60a9c10550499152405c3df8a3715361cac82450558f462022829cc870b65412e82590530e6240a4318900ea0a7405c69b86310e5a1cc454d50518716413607e834aa0971c5c824c851202d411e08a863b16bd411616e89b0989b29fc1c68a5882e72b342d38a98822b3efc08a8c4d02e62ab45298ab9147618444568f75083629a454790411f822b5a820c72f16e1401e4568f75083629a45b88a8e82e7401c56d8fbf208221c40b98a4d115a3dd44548d37083628f43de8a4f208e29020b9cfbf200e2b6c820887102e60ecc4568f751152106c3de90451a6e4124338904b209a1e8c404904f8b3a1b32826cfc1146d412e7ca8a8d208e2b4a824ca5b15022aa4823c7a310161c3c37e82ef045e082a822ca351f822b3a821c87114994106820871710a22b02820c717115221c4396900d0ce2410c39887bf2081410e4288ad2a0832a646bb8acca01b2a9c69b8aa8a00f3efc8038871156622b4806841b150540fe6bb8a92a04f22b47ba841b147a2dc45205007a00e183c7f88ffea00f21c47df9027200e2af281ec49f03ca1bfa803c8ad200e106c54250279f7e409a81dc2332073005c0ee8b34a02716ec2f84fff8c2218645484c4d822a3efc6268fff15721cbc8008b711a1e2a3a804c7410df93ffe7df90091ffe404a81bc74710c940d616e836908b540ce1d2886ea0133efc80990272012343c5425031884e0ce2817c59709e940b67bd838d151540ae61d9018a04f170c813502990e22a62813c8a90f7a2d6c80c502190e22b3280cc72f0e19313608a901914a62b5c55c8c4d1475406680c8a2314a23d0481050259f8a2152810d021149e408e3938c1aa04340743d186fb0992290c80fc72b1835407638b8c1aa0333efc80c901391521ef44388ab31a6e404c55a50199f7e406445487bd10e228d469b9013146d40667df9018a037130c24e5019a02e31361b88c4ca02f22a43de900f1a6e2b4c809c7a30e5a1bec404870d0992132c2bcc5890b6504567df81151596292c2bc901199e22b227d9c2d30fdd33c64568f7508362984543838d10e2219c5628d370e6a2b1a2bccfb3146504561d981150af233c45298ad71f6628ea678ccf1156e28bc7d98a4699e340445118a511e8233c2808d011202628c47d98ac0a02b10ac2148b1ca0270bf472650118dae3e1436b8fb3201f21c45674fb386e23eca2bccfbf0af22ae45178a4713822a0c4388ab3201b3dd469b8a5d200a2ad22bcc5791462292456189c120172a14804c871200e2af2465c8cb05c5401e7ba8d3714be2afc802c38d20071cd443345799ffe15e2800cf7514d13ffe307861d115a3ffc20d8ffc9fff0ecc7bc8b531f113ff6434838d0726283a2bccc2d0af13fee324839310d115e62bc8a531792109c20d8a3d14820e3443888671fee29327fcc0dd06953fde69b8fe18e6a293a2bcc5c30af23f827facd37146d3e164388a348af315e45e44b538c9239222bcc2fd0b8620a40f885791382109c5478a69071a21a443389c50c921c5c39a8a9f14422b542d3836f007e094c36982d10372122a49ec5a70a151f9621387cb90e2298a2bcc6d70db2170c2f885f5033a3f743f286cd0af200cc21488a916a601c46ba893d0f951f962e185f50be21b5c33b87e5076621c47c247e59fba067436c87e516a53fce3228ff18e7621925a9c033085222a42c18b5309693f76047808b0da51f9626b803309ba1b6c36c89c1085222a43de819d10961f9406e870d0e6a3f744ef8a8b11ba2c0c2d3890511921b4c07081c49fdf1b5c4144115822a054e20b81529fcf2ac434e8aba9f8f27c4008800d001e243a0b9ca311f822b020a9cfbf115904567e38fbf022a29c45378611108a29cc2de867113b6267c2f885f50d9a1b3c45688a90af2065c15c88dd11fe196c0cb80a302e6054a08ac1151fd23fac7f68fe7108a291a7f6c84515413f9e7f3860f0c221894432873b1525) (q (ReplayFast.packedGroup 6 0x2b2458186a90bce17ac24f84c9153a167c87780b1007e43a426c8506a1df2aac05f8a1f0142026c31e85f5156d401e1eb89ff13ce401c4f98bc50c1e18c487589e2a1db186c5de50eb89921792874ce39213a079c58b40a38b8e028c2fa50e78986179204ec2fd213a0c64467809d11fe0552159c8ab05fa0f5c15983b8a1cb30846238b1f17ee03ec07b8c770fa2003c01b50e38c86411a870c1e70b7d17062e080b50ba9437e8608114a1bb160c2f850db8f1a1e2c58b50d9882e1a948268ab6a18319fc6d850b3871642ca858c6a92161129e47184a7160511663138bc4822b045422c90c0a1af1b5c52650d5949a1efc52750d38f7a2c42868c7bf115543064398a529fab12bc2844c978e6e2fda253c8d7094e232222ccc97218228ec22c8a211faa433e54790cd883642fa7ead08515ae02ec1b782fd1faa0c62864d083195216fe2df85c111913f5605d862907923f540f88acb2192430c0f88acb0e5e07942e688650c7e22ac3de90cba03213c459a50c9882e109c534838d16e2121c3a381b918d62a7a842c62916c940060f0828288b328ec800835306ae0dc41b48ad7151e116453481111406271c17e8e4910d22dc455c860f0c961a942dd8a9f0e5e2b2c0f8831d016a17c42fa84dd17923f962158fe488b328ec800837115ae0d5c5348369151e0d4c1888e4910d22dc455c860f0c9616ec54f872f08b22b2a800ca3b1bae2b5c8008a8f08362704565908521872f2455c50019476375c56b90c303e22b2c7248ab90d4a1cbc5b89000a18738e451d8dd721862b5a863ca69171f0ce445680dd171d431606e85f4a1870f247248ab90d4a22b41d2844b0222105c2138485090e29a41688ffd16e204b438b834f042a092a860c873022942fe1e58c16a17b192c81b50bb8d4a425a85cd0b7045e183435c90909843190461050b7845e13cc84850b5a12e2ada859c5cd209a2b6a7f1c089011a094a253c5bf094e1742672c2fd063202d44e189ff056f0ce415b8fe301dd173e0f88855138627fc5648ab701fa183430384d70c822a742e785d1093e1c022e7c02119ca173c2d18507048e1412858c57b0d9942be2dd86251a7d42b64ec89cd1b3a27b2855cab31c92286a854c63f1fe1429e56387bf1589429654487bf1515428e36b8ab2a1430e941c68a0aa13f25c47248950a13b0f4c0f68e38a137192c7f842d38fd21f9c1698faea1331d0443350978b7617d284ac2fd07aa417e05e8318992f045464b887320bd424e0d48488a12300440068038a0bf2ab451d8ad706e2417a479c8fd11e60a041de809d02a9423e3c8908aa11b00fc286508b8e5a1bf282fc85310aa1c5c390872b0c1e186c31a8acb153e2ae482f8a20a11316943f35087958a41ae69b8ac6a00f07c471c4fc986322154057860f0bcd325e08a8873155a28ec64b869b0d4a2ae431d902d167203747e4872f15953f264348fc905fa2704547838d206229a264bcc97200e2b2a7e4c35706d23f22803c72f200d325e5568a3b1382325c1ab8fc986de29a451086491ff9325e51d8aad13822a3c64b8ab916f629a45a98a21071a21a43228a9f007e401c38b8bc9082e07c47e4848505a2094a64bc9c120d51f965b78a80822b04543f28c97148a288c529908714a2189c6c388550e563f0c1bd8a4314122c7e2758b1ea10f292435090271fee410a7c3c7cd0e1933c63df8b10992f1f9408a8cf11f0e325a841c6810cfa2c6a7c3ccf106e2375c7c3508186e2375a7c3ccf106e22ab478dc85310aa1c5c390872b0e4e18d45528a911552284c2758bf70f461f4438886fd03ba2c7c1194c97992e2ab45618ad70d4222b47ba841b20fe29a45478a21071a3c6a64bcf870d421aac3548aa312e626cc4f78ac1192e2aec8408b0311c6421450b9083195202ec1b786810cfa235c1e981ed0629420e35085bf0b82420a842c64316bd420e4d989731192079c7ea5081885222ac3e4907299cb079c0f68ce4a01b181c805c0dd02353f5617e8fd4992f1a8434d82fd192e285c32188690c0e0d4c1c983a501ba297c7be83389fab0dbc6bc4f87915a106c7c3900b15813e1e456841b082e0ecc7c38aab1f2a2a3483f9051143d3e1e456841b085210ac806907f1f0e183c3218fd4a0ff19c42de8ca8a01b22b420d8f751502296c5b8900d10e22a9a806c7570e6a403283ec5bf0b822312724c6431c9141ee3918b40a0f31d0450e4f8790d23ff483c83a51f0d41e67ba8a56a0ef35dc50e505b8e5e2a1a82ac62514fd3f2e2d386330d9933c651d8a2d14621a846788a3911521ef47e58a3310e228d469b8a370e5a2fdc623905320a93f2e35088ad083628a420b862719ea3f2a678ca31145a19c42de8d1b145233c443483a5140e32a63148ca899e3183c32185d50176281a61ec69b01ba2ce23f2cc3d022a1f945258a53149233c48214ff596de2902678ca2319e22944390885310a23f0c1bd8631141241bc52145cb8b962332678c6a11fee40b23f2cc3d022a3fd482d87e519e22b2c83ac871158933c61b88b6a8fcb1f945658abb15921a8467847e58fca1a84561907390e22af2835d06b151d24b6319803f11ce142c286892d20e3124426f47e593823dd43f28ad7151e29a431d8b668fcb403c4e0863b10d222b43f2838d2051416e7fa8f85147540465b78a289feb30f408a90111466) (ReplayFast.packedGroup 6 0x15662ac8a490b7a1a8433f88ad11160edc32d45599446441c8898363147a3ab452885590ebe22b2889cead222628f4213867f115622b4872c88b110e0f641ed90e4a22728245288559179222b4523869b21c53ab6883835314463f147e1837b1d5a28245e488ad148e1a6c07e86070c82290c3958d86a22315842d94ead882e282433f888b110e0f243b68487090a073431389d512b2214438b87210e4e1cac5258a4f14860bbc756510f87a2387a883c45914a2156488388aca21b27540068011001e24ea883c45914a219fc44583db07b2221c2ac88ab21cb1aa435589d3132e255c8728b0316361df47e4475f8d521aac33f8bad1482221c44583db07b2274c4cb89570ebe2c6c58188ab21cb1f247e4c8771499156620d8a41084e28f41c684290856105c33f89d3132e255c445888707920f641ed848703721564314875f16362c0c35486ce8ebf1e2c3c38a4b21fe293a2acc41b148219fc5048e49148e1a9430886ce84a342c4471875f1202156480b409d84a20454493809d06de0d5c12881151f9243943708a5f1ff6285a872c09d06e204541288aee9e4719fc7914aef9f7636c204ec251022a0274493c6e1146102761288115013a1b844f789b312e6439224ac8db124e125204ecfc915de1b8404e4fd39fba42c436788e302ea3f4a04ec427136627bc52f8ffb013a285a577cfc90dc22bba86fc18b02912bbe5778ac09f93430455186e18cea36c224ac6a31606167c26e8ed10be2142c3708495096d3b462cf84dd0a0d1a8e0d086a316052bbe1eb82fd1b6219bc7e44251a1be04541288aef145a3b4488388aca217003c491510786a61a945179007173628e2803cfc306e63ff45034ed1915a1a9451782fd07ae36c433786c510aa28e47688e5295df2bbc803835306ae0dc41b79107115939465009063209a1aec35c84391ca144260078942a20f1a9422a90fb10d111565338455143d401e57786571e06313c5bcc8ad00030bf4352800116f223fc4eb89eb0c762e3a47fcf0305fa0acc0178339133500066d886c90d8a1a9434d9109000202244f590631672272c1ddc0dd023d00066d886ab07ae42743418f0305fa0acc467800111fe05541dd4c4fa21636c43379007115a36c488386c51306313c4ad510b9b6219bc80388ad1b621a6c35286c50d92441c884cbd112de418c4a751079b621b14159885513852bbe4a9910506d20dbc5408a131c922bba882c9ab13ce25ac872cf03115a0ace35486ab1b621a0c84e8b1b05662c0a4a9c96d13d22aac1b88855133218d43188adb0e2e1c9c5098a9121ca2aa2128d0df022a10ac2138429083609445168a251452441451c838d16e221a431d8a2f1e06264c4e7910712a62c0a824c6832091254e4a989cf07ae36c4444868322122c6a883c6a5220e22a2884c7890f1a28dc3a08a32a20f1f0c39a8a36a20b240c1b98427085210ac5169103944a281c7fe88a91326254c4e788d9220321dc51a50f791ea2c0c877c583014b17e42f880a501d93ff634d86a520c628ba481c427144a106c20b890317b718d45e249039452281c1c58bc50c3641345174251a1be0454128835321de44045ed842706de0d4c4818f7d16a6282a481c41b21ee3ff443386490c8a43ec4818a10a0f30c7488180be92071a944a789cb083610a421583d71b623c0c444868320f22c6c48150798f1a1e2483c8a18a20309441b7841b1502284c72491011541440e04d85c70be91d7e58d875f16054406352841b21ee10a421589e712d622a446c90f8a1ff1d045b850ef822a437c128836f06e20d4c877860f1556109c5338a1f082e0f5c6d8866f209a2adc7c9c619153a43ac43b8f92a1df045486f825111e30dc41b78aab084e299c50f8455083610a4215841705fa0f5c6d88f03111219bc341836f06e2287c4ff89c313062aac4788647153a240c4778b1b21de43c60f6831c9207240c58181c51d0f167c36948f186e20dbc50f89ff1386260c1a9904d156e43c40f8878d063a2c6c4678903160623c40e280bf0b8e3a1a878c371155627fc4e18983159243c487580af0bca2a7418e849f048a07b41218b1b0a1a43f62cf8b0288ab1a6c3529063156d094620d842709b20944307845513be2d9c4eb445589b20944307841b084e0bf41eb83191e4e02bc22a861d0c6643f4874c5e71e2b19bc6d848eb815e394a128c41b084e09444ef89e713ae0e34434863b13d60a063528fdc84a3106c21384170cae115404e802f005a00c44d1899b023e0e340dc848b10ce0b4438b8250813b0f5c17e8f15213a38e45bc8429085636c4341809d077a2de478a868311ae238c35488eb03ce43a414050fd94b62a045528aa115220e3477644558cae115287dc63b0c9228523afc6a9216215ec3418fdf0da511561eb8e3903ce0bf418c909d16f210a42158db11e062224341809d11ae233c47588f1017e028441483bd0ebe0a0200ec01f003a115408e50f990ee2a9a87bc9a313562d4c4c750f594b6284c8718aa0a1e7132438150d981fa051236ec38b21b11366214842b05fa0f5c6d88f030cde1a0c8038b791c72427418c8f2703ce237c46780af11e2136430786c521e218d405f8003014220a400086dca1e3179c55546dd8dba43a646c88a889b3401c17e8b79213a233c47883d7063202bc58d8f27085210ac5e28aab1386))))) (q (q (q (ReplayFast.packedGroup 6 0x36c44818a39022a027443f88bf09b20d5c1b78a67143e0d4c1eb866f1ca22adc478860f1f2523c64818115147213641ab836f08aa22b42e688f089b31364627d0c11555136626c8a38924f23247e44903822a240c1b8892712a74304516492792060dc408a892706e2401c1b9835b115a10a42159102920704544a98903115a2f143628db092a7045422c8953022a136678185cd09b2313a7f0c72d0f461bf27d8cacf0dae2b227c2c5a71aea05e43694b6581ba0ce208ac09d16ca22b420d811515ae2a3445c8ad31a6e403a2fdc0bf0006026c25a85fa8ab322b445487c31f9223bc17e855907a607b483c49458cee053432d4559885610a446e89050836156208acb651eea027408a88bf14d23bcc510838b147628847ba8a69115a105c4a2904d157125161b890ec848706bc056411596ca22b420d809d022a28a445c8a371a6e3e1208ac371128a02745b282431de622b420d8f75022a339443986bd1f8218c458f8cc08ebf071446e89048aaf1b4c2ab86ce84870dc45b288ad04860274779875f06e2251278dc181015203523afd0ed0ebd2d965b28c6515ad38e601f850b20e214326fac033005a24f44d34ce594ae22e45324cc194fe22e454d4b658d4a1a6c1218b650c62330455c8e1d153d330631886a10d3621cc7df8c7f9c3a2a523afc41b0ebd2d965b282428ebf109c08a875f11722a0c8318f7c96cb3f048038854918f295c50787dfa0c62a0a3afc115094f29948318ab4848b1cc45fb4243813a090c12288ad085610a420d84a7139e264c5188a39145a189c4638fce894f129c660907f210a2b02253c8ad08361d7c456841b085210ac7ba90811582270c4ff8a67143e3f3c3128adb163e2a72122c6a114622a8c8408ac08487027412184a7115a106c1228a3b147228b451486270d0222e451b8b651152273c45684290856264c3e188dd120a189c20d81c516661f7c3694245848a33041b788ad083610a421588a9210a2b5c4c189c313fe2a3445c8ad30f8631fa122c8ad083609143af4559838a3ebc3694245915222b420d84290856105c7ba82fd21022b5c4c189c313fe299c50f8a8d0ab222e456987c31606420c12283d303da2adc2dd831d016a37d2253c4a710e628ea63fcb03213a420a2e7c4d70a15129e3628fc110e62b5a122c417083641341c58a8c848702741d98243048a3dd47ca8a252102296a122c245147228b43139112848b0914660836f0d521aac17e8629017609448428ad71306270c5338427162242fc54688b915a61f142e78b02848b1a9412284a7011e022c4ff86270da9129e35286a90d561a6c8408ad71306270c5338ab7084e0d5c5888ce507960f541e98a8d11722b4c3e288e31f5e24040e286d50c1e189463f86048487027412184a71c7233041b788ad083610a48428ad7151a22e484e862902223ec2253c4a71c7328e48428a2c894f129c660cef31555170617e83d51981129e1b786a90d560bf431480bb04a238e4455908515ae260c4e190bf151a22e456987c50b82427484a831b03ce129a71cc0bb06de1aa417e90851306270c7e485cf9952438418d4243866602741218a3b139e264c51c8a2d140e189c2e788ad1152105c20d8a29071622e451b87c3209a28bc2dd85c11beb3f942fa45cf8c4e281c34d86a5145e03f43038641145637d451b88b92049090e04e8243115a106c2e7875f955a2aac540837111722aa436ec7271dfd173e456841b082e15647ee88a9115a106c20b83331f822b5c4e18a1f151a0e2c45c8ad30f8617047f2904d2169090e3528243048b2ab45558aa106e23c6a121c69b013a091436e88ab04860946047808b0da90916307862715b6411c50f42438d4a1a6c17e8fc115ae287c55b80fd0c0e183432084d7153a09441ea80bd212a0c741b4824504862a3428588b90b4e2b4a128cfc1143e2b5c352869b05fa094422583cb06d227044618e3906322b240f287a30b9d09467e08a1f0d4a09448408ab684a31aa4355869b01fa181c3208fc115ae270c5468a9d11722b4c3e285a711c6094236ec417083615647e08a8d0dba287a2acc627151a42cc50f42519202405a08aca21141e22e450e409d822a02743af825114921a841d98f75115a409c51e841b148241045258fe1135109462ac8a4504a2288a7fbc5952219094652486a1115a106c214842b082e3dd451e8a510cea0ecc4d4888b0eda0a541ed8ead04a20dec4cc42519482274c4cb895704a228227d9c7c51f653f26215842916052f6e2cf84dd0a151d7e04e81150ab229143af8bdb21ee409c7fb8fc8a22b15ec2c1850a9fc31e047f050f78cde1a6c35286c90d8a291c31d8b391ca621a406e80af06a6049c08d8a08a0630c0c81850e58836443a5edc559148a2eb45208bdb1eea409c51e90411e8e3f825edcbad14821a948728a47162218ec5b38a3c8ebf0274528811514461d7c1bd8bda8ebf28245288559148a274c4cb89570ebe1a0c34291151eea22b44548a3d082e10ac214841b14820e2c8268f41148e43dc58d83d911121dfc7e451158d361a943628a4720c6444e7e188548ebf28245288559148a274c4cb89571116221c5d683d907b629043af8f75115a28f420b842b085209461c58251220f41347a04ead8e2e1c843958a4b180e290a3afca090d361a9452390631f8621543188e1d1485) (ReplayFast.packedGroup 6 0x42742e0849483cf0f5c17e8861063202bc8744001822a13641eb887f05fa027445d81e70d361a840008fbf13e22afc31d84a711ba285c43590631ebe297c05783570631129e35089ef136625cc354836f1e0623cc15940018d4222ec36285fb094e23fc1ab800091ff42846d886a521f61a6c4d489270d521aac341868511560f5c3e28b0310d622243c4878117c22c6a253c6a50d3625fc4fd8a1d156a129c831835711fd17ee35290fb0d36109c85089a90bf636c24d4c98f1336418c4d745fb884e105c35286850d36249c35485fb1f91249e4e589d71203418c4f544a7894e2872362c6a106de00046d8842706de044435286a90d3619bc34186c50d922f44480890513363e4c4d749058b823f22480c9d71f2627aa47cc6051e2a156659c8e53014e313a0f3c4d903ce156437089b28ab3156445487c3115a13640f388f3876636c478189a90d0619d43c4897313de405246ec3a50dc2285a2acc09d022a13640f388bb0dc22afa0f3c115013a13640f385588b47023c7d74559917622b47ba841721421564019802d131e26fc4cd864910d61c5c5c9904d134e26bc2d386190a1515667ba90a1115a105c45d85590b4623722fdc66f0d06179c2fd80af1ca22c6a46ed0fb10d60f5c44487810e5e2864530904d156117ee4ad896f209a253a2d1c44b1eea428445d8559115a22a43e187bd085210ac2d1860f0c9221744e588dd11f21c3426b80a48b4727142fd8f030b4517ee4f186191fb9168e4358717138a10a421585cd07ae0bf47e488e3102e23bc480892f0b4618643978a9703e21e0418e86e9104617ea2d1c5cd0b4607c483c45a3984e3e1454b4559915a105c7ba8a65143a15648268ab48ab32874324886b0e2e0f5c17e8b9300962a6c30c872f158e07c418e80af028a17a406e849f0bea208c37641e786de195c08a809d117613647ba855903ce266c4d78f27071a18ec61389b683cf045426c809d1176195c2ac81e710ee3dea0f3c8a903ce1f0c69b836f1e4e22b41c688f313d627cc250c63b184d079e4548f75115a0bf41b783d712fe27ec5328ab5071a18ec4e2886b15361c5c319803f168a0c6488a81e701623f2446485c10942168c286455991523dd4456855914ca275c4cd8d370f8623ca2acc61d071a1564019802f0bf115661b788ad1152271430e87bd0ab23c9c69b87c311e6023c04489e313e6406439485ce91e70dbc5a281e7213a0f5c17e8319085210ac78188f31f9115661b782fd115a22a44e2861d0f7a0f5c4bf89fb153600fc2ac8b451e4e0c640f281e7158e02c480c86ff09ae127c2f88ed10b8a249a2accf270e5e2b1a26cc11505fa027426c8a3b116e28a420d85590d361a9451790bf140e190c8718a2506aa2e3a2acc8b72021136608a82fd013a15647e78aad09b22a3c20d8369217e28845b786a51572401c32190c689b322ec56a844b130e280c4e389050d361aac35486a51572136451090070c8629a4302835716221f1484e909516063ebc841875f09d61b543128a9e89b31a9455c86a90d5622ec56a8a03138e18a426c88ab0f7a1f1440b892f13122a7c2d38729007e42ca4c4c73b17ed136631480bb06de1a9455c86a911762b544c38a03138e0bf42138fc909b2262454f85a70e523f924c4ceed1a962b2a482c8bb15aa112c4c38a03138e22b47ba88a9082e10ac2148a6909b21ef43e188dd120a262454f862520b228848268f851571262650289890e761c3438784e509d208bc118894d20e3424482ac0ff06953f3e45b88b510e641c48408a81150a1a844d189df076622b47bc842b085241fc5078393172641547e74b938c962e4a6cdc0fd0c86366a7c2c5a70da63e140e250b3a11a142c25184dea0b31ca42d3862911521f0c7e48fe58b8212ac84647df8c7e2c222acc7df1fca2b0c350855916de2a3a2acc1150fbe3f9404e8ac320b228841d288bb15aa1a844c38a03138e17347ba88ad14d2105c8268ab9138a170c2ac8a9ea0b322ec56a86a1130e280c4e38f75115a22a426c87c31f92271454f90590b830dbc2e0909d1635416631990589fcb027408a88b5116e41c47f29081883640d61e590349fcb027408a88b7116a41c47f285cd07662a144b189df1346283c35088ad1ef2105c1c9904d138a2a0c53f85c30ab318644a28558a0e32afc820cd1b15153f9604e8fe5022940a60dd8b1ca04f14cc37d852f0ada405e2c485b49fcb22dc7f288ad0d4243345424fe5916a22dc20d8a8515161a847f247df822a02743ef8873202d40962d3908ca02f0bf44568bc90d362ae459c80dd202e28848318a6906ae0ce280bcbc9157218ec456869b0c0a405c56a88bb219d405e26b8e1d153e18cc01f85a70e52142a3efc1150fbe0272803c69b0d4a401a728c2fd07a643c2577c64521d51f7e20d84271ca22bbc34d86a5114e1f7c45b8a691442401e8718ab88fbf283c3ef8ea29fcb34dc8144e518836109c0888aef0d361a944538e51151e3a8c541868d1f2718ec59c86050206313a728c111117622dc26c8ad514d22ae431d8b390c0a21ac08184d70e2e313c34780d50bd2144c7b98a9e989f18ec72985e51e36035424b866d00ca21dc2c7854c95df2bbc4398a8e95df22ec45b8ad51a6e240e43b8ad089b30e3445b8a68822b04544818c4f1206045426c8aee91e31e4437d44d9822a)) (q (ReplayFast.packedGroup 6 0x461e34e8d74a30b089421c834ea307002c00480070cde19fc71f8990823306e406e8027004a183c08c814112a146063e68c96a2ff00940149174a2fb20c45b5517b80ba009c0129158a2f3189c4a1517786da2f2a8bac2f104f545ce337888aa2e31c348b7c7110fa208ca5c7c847171d45b616e89f0a2c703ec0e84b2983e2252c4a3801b1652458c5a0516b8db21b6c462516984ee09ec15e82f6863f07c418f5167874e21a286cc027004a43628b2c3e10631458e36c86db162d458616e89bca2bf02ec8aec83d0631456e30b8b20a2b305240a281a503a1455e61d870c80c300ac01280610a5e405c299515583861b528a9cd750031454633f888aa29f18442dd8b20a29b1cbc4bc514b86be45264248b22a28f06a40e851458d4a3de28a1c82b06f62ef268bc1f31a2d45063ce879b00d144fe1cf913d81a20caa89dc74d0a6544e6203840900d144de10386fca26b20cc1f0836903e244c2899c71d1eed41c641d9070a2631ba44128316a25f0e1c1c28f42a25b081c3ce879b06520cb40c68068a2571b6c17f8828a25320cc1f2878d1111449e1c38348a24b20f41eb8318a2470e5c61851218356041a88fc339056a0cea26dc5c509b617da88ec229072209da88dc0b106020c6287fc8bb21fd2ece2f385e903222eca59ecfab16794466022852ea22f1bd437b8574a22b131426c5113801e004401b51078f9a1c3a882c6370c422ada881c0dd212d44062658b50a1ef023c044850d13c51ac635888a8a1e31c8c37448c7893e231a874c0a701a9438e38c8a32a1c31e043f850cf81760472863c2a105e942d63958998a1670dac64f50798a26125c267507183e23492830cf7514c1416669b8a34a05300b40188dbd136d4046047808d0fdd10a62148fe497531eb45d450079fc607c44f94ffd806600bc2fb4ff784a6093c15782e2965312c43c18d6692a71b5c594490596de2a2a052c37106d22a3204ec09d000224144a980a5117629047fb869b0d421a945248a47175a19bc33f8a450c76394c59c86050ab2049c2e04ff791763fd27e7c37521c90296482800113a6265c4ab8a4f014a1aac3548fcf1fca3f2271cc6331c713f963e288aa9f9f1aa435589d3132e255c2148fc991c63e4e7c28d8d11ae1a0c3c388869b1b1a141ed888a814b029445648f78b4e18cc7e590490da61a1481440a5915200042138a3d082e288c4828953013a21fc4608a4f1b1a02945238f9311ee28227c9c38d209923de3198fc8814b1864214842b132e274c3e188e711ee1ef421389571f0a3f2405284d720323d1c3418f929f933e143e187bd0b4e1ca44e9899712ae00fc846850b09ae40645258f47095a3e4e34290149f0b0f647afc789111136365218d8d1159394684b81131a5d363620b8427147a0e3445489d512b21ef439d870f0e1a08bc11884e509d241c401c4953920a21fc0008a23013a294445f88bd1b1a39443528a4712a64184521495394a2254c51187211496091478ac7bd165939466c688ac92a7294451189991b0e21441a98fc306f6254c5224d8d94a2288c20b8427147a363434d86a5148e39444ea8a230e2e1cac52184eb18f2336c3068103127536365288a2320c2109c51e84171446290c6c68e5194a22664428835306f6441c5044d8d9876109c51e8a510e2e105c4ac8bf70e1e3e3c7a0822f046213942748f33221a03fc1a58c4f86a62f12482c001013a294c48288b71fea2f863508bd190e629225bcc72f0df927c61ba81c308bd24160008a5114a624145228a23013a27c47e288b9149e1c9c6c349f18002294452989051bae29124d4c4990ac6133a482c00114a2288c4828a4b0e4225ac429885106a63f0c1bd895392a628224b5cfc510a524160008a511446027448283531f8a3f0c1bd88b91412293c4a9800114461c9c42849539e82441c83180fd087610e47fb8c56920b00045288a23013a254c528890511363ab442949539b1a290a493c41b1c3d241626484d9148e1a945e4841b148222e45278d37149a1e6447fc731180d23e62de85d091e7136c25348dd89921362463c0af0bd5136631c85e4856718f42f341e78d1a179a08ac64b1369000626c800112a6000426c811505fa02740f382b3146e22ec51488ad17921a6c5178b3901ba231c5038ffd144a0d5419c48c786d6443a159c6e1146222ac3df910083cf045400084d9013a109c20d8a25145222ec1598a071ffa079a159c001022a027420d8a291176136408881e70d361a843528a31145e18ec47c41e79b6219d45188a371a6e4402000c4d9022a027400081e721820acc45686a50d3643d41ab910485670f5c17e88ad0d8a0dbc4638f0312d626ac15941e78836079c8608a808d8b0dbc64f41e7884e22ec0f3869b0d4a1b146d8867f21e91b1646386c5218226aa463c9e70cfe18a412846c59b621aa4341867f12d624120f3cf0307ae36c444486830cfe25ac4f389ab15521e245e190148003136443f8115013a000446081e70d361a8435286c511ba2de41b48357118d2376350836f16f11b1620d8f7d150a2a0c31d906311f1079e0f388ad08363df450785fb8c920e4c2e0c73510d5079e0f388ac892b13242f441e786de079c20d85cd0e6a21ac307863b0c8a2a0c24a8a7e894f17142f844958836268c4ef89631b621a0c1eb8889007e10a4215836f1e06) (q (ReplayFast.packedGroup 6 0x3f45ff4ca58c2a2ef24aec00b0012001c30784fb007e24fc322896d03863292251c62d219d00ae01589850e5e39da08cc76d161500ae014802b0dfe1cc44b4800b0012001c08c8923233a31241a9837123190ad61c1832c83b70ad425141d983b6076418b44a3855e116a08cc02b00523782030c00b000e0024251897900c2250c08c860f234a467442d44a3801600240038061128620b44ae88430232183c8d28854883f128c58b406180c225944ae84210016001c004841f12b2009c014832d073e24dc19783c9234a387a08cc95d108e001c004800b083e25644ae8119060624448d4894d1036009c014832f230632c28d4c02700520fdc1974119883e2564030896512ba009c0058009000e00a408c841912220cbc1e483f7129a39848c1896d106a222a08cc119234b107c4ac83530d7d468641a86791115389e45a8bee8233107c4ac806112ca009c0058009000e00a408c8985065a0cbc1cf83c91c3e24da08cc95d06720cdc20f895900c225940138029065e0f2422e845b0232389c42d511f8b7a19e42ea441f80c2257420f897117f625925b2c2dd0b4e1fba468c3dd03da0c5a147c3dd062e0a3c22d441f883e2544030896512ba0d540058009000e447c4b6883d16ca183c32188d112852d96030841f12a22d9407d805d004e00948a3c141228e181a8ccc6a11845454e31e85e896cb107c4a8800b0012001c5b2911f13212d96030896512ba107c1aa915300c225944ae8421108e01740e8841f12a20bec1aa8027004a2d940a05153907a211c4a8800b0012001c307864310aa250a88fc63d1cc1446e33f8da6a0bf18ac42a4fd38cf2369a72dc3e108b538fe41e83df20bd389e1688215004a00a438b823d04ea255265ec355083232f264fc1a5021d1a8e39e886a883f002c0048007083e250c4ae88431de5107e4ae82fb00c225941aa800b0012001c713894d09b6107c4c844db87c220dc64f441f92ba01844b28e3f083e107400380090016389c4a683e1106e0d54730909f0c1e19144b8896901ce212417d894b128e006c88d83170676136c0ec88c90d462c0c26e8fa89c7f01844b280070012002c713894d07c2070c4ae835508b9389e003800b001238fc0308965217e389a71fc06112ca25740058009000e1064713c8751221329605d811a923b21a443287490751018671380070012002c03088751299028605d831e80c30024003800b1c4e24744c2895d00c2264471f8009000e002c0148ee312763984324893706b218ec4b886a50c8a25a430782fb0cde32944918c6f007e1a9407388471296251c00d811d01c60cec88f8bdb0bea136c0508217160932960058009000e0e8c8d0915280c324744c280610016001c0048625127e46943148936968706e41688ca480c30024003800b0052389c48e89851fa624dc4ae8b4312f200ac01290db132a466472d893f0e8e18fc381853310ca1ffc03051999c4e002c00480070d4221ec4874e5b8012001c00580291dc624ec41b867f005600a44438d770eda396c4c050db8d4a453a7e9cb4312f20024003800b0052389c48e89851dc624ec41b895d108e112c4a381110cfe436c32189710b761a947898bc9085a3f4c2ea50db923a26141d28009000e002c0138025028a05248cc81b9039622ec08780191dda25a42d386d496870024003800b0052389c48e89851dc624ec4ae8b4312a20e948d2896921b625548d08019234f19fc71650db895e0bec4a5894700360d5c0f8872316820c7c6b386db0db202f405a90daa34b0e94325917f23471cec030517f91761d344374b4392ba0024003800b0052389c48e89851dc624ec8bf8b43124545fe41b800b0012001c1d1873d22fe00643c08cd6a3431d3c8bf4b43817620dc5a1491d9c4e009c014891d12b20fac197514d84661c5248ec95d123a45328cfc7c711c546760158029233945360058009000e248c8a68979005600a47af919d8e2e1bfa8a6c7211ebf0d6c4188be29e5f211c2178339033e22b2636c3e51ebd038e423842f01c60ce248ec95d108e002c004800718da3bcc49b48cf919e2472636c95d06b620c40058009000e0e84797801918da3bfa797c73922fd314645c8c509c4f25744b08f2f1c4e45344a8800b0012001c4a1894d0012001c005919112760d6c41884270606211c013802500020e8419c80dd16da05128a6c00b0012001c4a1894d108e002c004800723223bcc49d4e27800e00240058f2f129a25748c8893b229a389c1ac919d132a41fc4c8909f8c76398283fc83d20fd389e003800900163cbc4a6914d116e254484f83a52332192c324896912da19c4713514d800e0024005919f121d389e4338e272299467e004800700163cbc439894ca33b25848cdc427060645228ccc027004a001c1d28e49029205140e5810ea32f21cc487518b8d0e221a797c961001600240038f2f1276460c6d84f2f92ba211c013800b0012001c014918b065a250c1a9839710563cbc49b4463865a118c197519581d617d28c9c66f1c7d31b638b802b00521c6463650718e3a41c2892c0bb2249462e0138029231546460138029231f1004197518d8d7e25628c5c3990659302616082f482fb10ac798417b8f8630220bcc82f1a5d05d60bd845d02f205d4697417b82fa05ec6974bc38c82181a35ac6b51785462611382e5059d) (ReplayFast.packedGroup 6 0x73a1eec3dd070225f44398875121e24444a3c6a11ee90f76003890b1172100403c8039006e01ec1ee82f105de251c4508329065608340c780690ade2d424a3c7a3041a0ca21eec8b9080221d41ee84848953061c19543dd869a11220f4c7bd1e6502de195832f073a0832030c6a50d99017e0f781e9162d01761c484331d5100ae0f582ff063500a61c4834e804b162c2d9401b81760c7a005c105069500263a7886e800f006c0058009000e00948bc8025003601840058009000e18a43088951132a0e4c86c40258036002c00480071322183c730401b805625e4030800b0012001c8d28025003625441c9838f12a9006e0308025234a00ac4bc800b0012001c00d8959070e0e0c4aa401b804a4694015897900c2002c0048007138200ac4bc801b03e6001c0058009107646941ee8317104221544c2802912460b5c4d8401b800e002c00484a9132200ac4bc883b022246945ab805f129a0174003800b0012264401589790052248c00d80190e3a352449f86452345006e0e1802b12f2002c00480070052248c0f8909f12e220ec4a5894700361cd4713864512ba25a463780e5007e31ac8c98bdb049e094c05b84ad055e2c724c0c1ab021125063568d3680bf0094186844b00be00ac4bc883b234a002c0048007128201764a1885b177a1c7c02e8994928300ac4bc800b0012001c0148923226a31bc3228e6080bf00ac4bc806100160024003876d0f021ddc4c089410f9a017c78cc73917f9017e3e6806100be002c1d8909f0e6a3e1c387823105e6203474685151cc12d5e003800b001200ac4bc8061004a46944e044a9805625e401291a500c2002c0048007095227064c6838d071225564a1892309631c8442d44a9817600ac4bc91a512da469405d8955096200ac4bc883b0952175a18fc723063d12c6015897903e220ec413831a8953469405d802b12f225540f8883b096212a418d802b12f220ec4a5801b104e45ec2ea868111ad25560158979107625540058009000e01840128391201a250a4b6c3dd03e60c524b2c6bb0c0d258606e8350927720ec4e046bf820a0d4202ec93f0c723982012c02b12f2017441991a500160024003802500522d5a012c05d005625e441986bf00160024003802500321e0449d8985138a335c4b6493b801600240038923005625e401280190e3a2592012c00b0012001c491805d234a00ac4bc802512c23c9c8c640258d7e0094030843317fe46d406e898522fe191431f91af12d9017601291a5005625e40058009000e25348c8893b107601748d68b578afa250a02ec6bf00ba1cec4c24965a34a216a35fd1a50016002400389650e2e1afc42d89429653121c241880711791afe4b28969004a4694015897900c2002c00480070d7e24ec41d8b291322427c8d88e6112e221740148b571e322ffc4b0884500013c66030805f000e04241a3807f034a122c39a82f496af01840038349069a10ec0844b298012001c00586bf127600a4491802b12f212bc38b800b0012001c39a831f1ace006405e80b50f0a2ca218fc1f1063e20945a04965804a25944c28b57000e00240058025235a253401589790032460c78c496592ca25a28c9c02b12f207c40058009000e359c376876d0dae25043e68f870e1e135c10a850504961674168880ca2f7251c00d830105fe2312012c009000e002c0128943005625e48c9896d107240368d2857c9957085413b4965805625e48d291b680bb4694013c71710b50096004800700161afc49d919312da25946558867004a24dc013873b127d009e0e180bb18d646ca012ccab10d2464c4b68027004a436402e919712e132ae8c9896d004e00948068971195625448bd805d232f04fc06e90ba995740344b886a5232625b40058009000e46ac4a688b500321afc49d802b12f220e44b291a50176070c65586810da6046c005800700121afc49d8061234a0374072834b082e070c4a3801b182e117c1ee82d50b4540364b2800b000e002486c89370386464c4b686bf127602ec8d5894d116a006480680070012002c8d5894d232625b43389196a01b46940058009000e1b3c36a869b0b4e24fc31f900ca3570024003800b0d7e24ec8c9896d223625928c9c9652356002c0038009236224dc84f89710d4a070c8c986cea357002c00380091286002c00380090d7e46ac4ca91a5005625e4730863912d246de38f885aa36b4694015897900c2216c3908ea912a946ae01589790012001c005893b107646945de405d80c2017409681d1034e0d2a8d2c00b0012001c1a991ab132246d44a186bf127646941b68964a34b0d4c0058009000e46ac4c891b512861afc49d837112aa20fc1b98951005625e44168061234a3aa28dac3530016002400386bf127646d48d8c6491cc1436686c8060a3570d4c0058009000e46ac4c286bf127646c48dac93706de46ce0148954a36346ac4c2835300c2002c00480072362105c5e4899521b3190c86c51a580c210cc4b08009000e002c49d91a5000146c61a980610696037407e91afa17625c28d6c8b710cd42ee42290ba805301840128029223b1cf488e51ab86a6018401280292356255411482770e2e46a28d5c02b12f21c848d4c83f16654696030800b0012001c20b8bc9132a467607e8b98833706640cd88aca19f0afc17b4e7787ae222270fc38b1bc3)))) (q (q (ReplayFast.packedGroup 6 0x22fa6e4c7bf1d492c5636f805900b61ee4282c9d900e601d403b8b1489bb211c700404193b21b7c04b809500ea01cc02c807700b601044fe84dd0f7a1414500874f1022203445a87b9162b46644b4c8771f8d235604a809104f6077413c48d384f609e40ee82108a0b13743de804113fa27644238361105a214c42a871f0c36279464b89ec89bb27640bac847167d01064ec884700822c5450040418dbe48440208175139a0e9c3218c0b23f1115e43889f882eb010436f921113d22764423842100ea01cc03b8c230d361a847e389d906be18a40ba85a70e3612bc28284d70c1a037419c83031bb905d63148839046a27944b487530c7e2ddc4ea40418dbe48444f489d913da1a942dd86111b921b7c90889e913da18442dd86a5107208d44ec8421010e252408883a7237e192c4f285a70e3612bc0ba85d10da6143422b80410f0a420c46a41758b4e1844352898b010e05d43698f690a1a14140de804109ba234c8fa88e30f8a1fba908c7d9242227942d3921313da186490a89cd0c920e9c8df52158d4a32fa909cd1300b644e431d8e53099e125c3048db90d45484668989d90842112c03a807300ee19145e98753221a2194435835505f623041d389cd229227b47298db9167221cc360520f90562142906c8372411482e3b88d40a4130f8417d8318a40f328c4fe5205907e47fa901c8ad240306742fa51ff812a024403a807300ee21445e287170e3e1cac1a989f513a2322c13d89d9040e0d6c88651fd8e4e27428fdc689111512ae41a8687095617428fcc0930122015c0a48147014e03628fbc361067947d64c5808712920b6e16a82daa3e720d469d51f18e5e219a6d4c095012634e41c6809d1b52122a591c35f05f62c8a8f7c7c5085a2cb28f6c0e50d6e17d26e3c09501221c5c3938dc6a1bb161486e51eb84020cba8f4cd211779479e3948bf9807e0dd45fc51e587a222228f1c7bf1b452c8e2108b22994720fc65151e18e662be2709cbfd13a135461b08d5106f2384c4f651df99a627f222bc4571a09477638f8d84a3b720b442a51d9865a029c4c251d783761b3a8eac0c3027d474e1a88265069521663468858a3a3025c04884c90a59473e30d8beaa39b450c4e64477905611da6abc7711aad472e33c88869b0720d466b4ccb812e025402c805b1b06332a8e4c7810dcd450641c871b2281470e21088b0a3830bec17e8da913b146fe049809100e647228dbc61b236d46f604a809104520e3c13c51bb8e622d828dbd1b701ba46f438b91bb0e66274442d8d4f812602446a751bba37646f68db80dd237e279442091bd10aa2f1442d882d10622814392872b13ea27544fe89d10f4644da8dec093012246f28dbd1bf13ca21042f780950126024403991c3236e27a44178b33194a1cac1a98d2113a2273413c8149028e08a48e051c98292051c8e0c0a7021d46de8e188410d4a17d440c91bf13ca21042f780950126024403991b710aa1cac1a98d212382274413c89cd002a08a40878146a36f21040498091236e216c41883531a4227546d789cca38f2ccc4f451c3a386210435285f4a38b19bc3528d98a387210438b8819236d46ee38b8841237627d28dfc841237e27d441691c30e2e46da6a7c35306f6353a8e1d1bf13ea20b442085ef012e024402d85310a66125c269885523830254049809100ea01cc03b83531a4227340a38149014e043c068890b045e443413c837113a146fe04b80910e622d8429889e909ae16ec42086a50be146f61a981471a4227328ddc82d236d46e606885e6a36f17bc04a8093012201d4039807710a621441a986150c46187c4f489cd13ca05240a380d1018a4434087836d06e227844e8873f19152e8e219838100c646d40c08187078e120c43c82bb17460ca28dac381065546ce1e88a54a3630bc440551af8e9e46ae1c88866a34b063c63d91a3802a035a8c6c32d065206348c651978652464e1f983f500d1464619683290dfa1bfc0c68571231b0aa403451838e32306a1edc88711161e1c1ed88d6a2f70e741cf804682c30fbc0b08192a2f30b3422480810fad45063b78c9aa27318ec2f245cb8ae6064403445c98b92172a896c66d10f6068c0bf816aa227228486cc5eb0df20cba864c7392173089c3874cef90661e2c6774177a0921b34367859f02ee2c7285bc9d9001e0034008897ca13f38745b181b3020d424645c82f110254036415888b0d921172738ca8f14fa39c45344f9d8e1e1c34272822f007524de4e6800f0022003449b4f8b85f60d5419b4f698b4a19f40304b3d8a4631ea16dc2db1639129e24884a6800f001c59e4f33800e44e2744c00722252ea60038ba89cfb001c8a04e61800e44b25d9c0071765352600390b698df001c8484be5800e42e25c1c0071f3901ee003807a96af001c7b44079800e01e201bc007006d01f6003807c8073001c01c4b37800e3e2a01dc00700752c5e0038f329383001c74447b3800e1eca3cbc0070f2d26160038e7c92f3001c5f24971800e2e0a4b6c007166d01a600380688f3f001c3cf49699316021c4a480438176070c015896d0242432446a804292bb15c426749598d4222ba4aac18302d5254639387191246081c49a44a985320a0a0f4c00703d10f7600383dd00f601f443887d71e6511b6200846d0951252e0c38488922321d4224490f8316) (ReplayFast.packedGroup 6 0x36a602089f500ea01cc03b8dcf0c9244346d489fd0e8236f458589e09b7b22ec8194da98c9201044fa8df913ca169c71989e1074a309a467c1df04190fa646783e89b0302bc1984d5f8c1e189c8e791b913d1349607e834c9a4308841a442e19c662782158c45d08c20ac41704d11802607744c24cdf81ce2c5617d833a95f720cc70648d586f237ea120c5a70ede1f9a11cc719105a3492020c07700ea01cc120910d0472280441f882d1de6273402088511b0e214c307861b13d2357c4f64041848208e4500804113c21b7c02c87170e4227441d088d519bd090611c8a01107e20b402089e1012602441208a0515f627a458a91ff10a22f144f2871706a634844e680d10c8e052258ac0930122183c31a8dc495f708e45008627105a20fc02089e1012a024c57d83eb162a08e4500883f00ea01cc03b8417115a33d63508cb190f63f1a57dc241140a08e45008627107e20b465889d919ea1ef467189ed15f6214267ac239140220fc4168e1310a132c611c8a01105a19fc02089e1012a024c03a80730666112467a83531962120a67ac2391402189c4e4c83f23b5090611c8a01107e20b402089e1012a024c200824113d2189c4e48b1599ea120a4e4c04113c225a411c8a010082278420086df1a2220b44508871117211bc4fc89fd06521b5c3b787191b99115e1cb913c848301044f084010dbe34444e48b1508ae21c424f82410bd52c56020896913c1272602089e108021b7c68885e5093e115c4b4c875111e358222bc6df1a2208e4500804113c2228443888b923be27e211cc04113c208e4419883b1c6e281211ccb1513ca115c4f48d130082278436f805700b608e44e485e71b0222dc45d8969140a27f406a8e070e3636a44228ce30f7e27e403b807500e644341d2886b0e7a000443c89dc9b5301dc03a8073221a016c36f8d131392024c048805713da394c89c80d5093e358c9098d6713a125a658a89e50082278445d89fd0e36169c45b8a051c0e344c22b89e904720e646e7886b139a1cf431989d112d227b46bad1391a7b127c8464969873202540498969185a120a4b4c8b71dea281211ccb1513ca115c4f4804113c218ec4f68969073234f445d82390e3627f269ec095012636f211cc45713d218ec4f68239008227844b48b4d140a1a9458a89e500ea01cc03b88bb13fa35d443b86751f8d25a622b89e90c7627b44228649139a01044f08095012601d40398077221a25a426b91f9174e27440f8836f1b52276407382fb0676085438888631a7a12328fcc45713d218ec4f6885d238334cc386496988ae27a431d89ed0d4a2c544f2804113c201d40398077238222dc45d8a0513fa35d438d867512d208e28e0c45713d219244e6860f162a279402089e1174e2744391803f0472470449e89fca383025c04a87350f9a20426decc2d091536767d489d89b032d4c5f480d4939300544e44d6d802a035258ac45713d2191402089e1012e02446c089c50e7627b41c683a50a621a9442289d9139a135c30e8fa888af20e422b8a051c0e335a22bc04113c222dc5d389d100ee01d40398b4d221a20e404a809308ae122c24691c107920fc44ee8449013a0ccc4228d6d06de42b222bc1f110720d4c1c683a513b2273417d8d78808301048fc8d3923f2010458a89ed1b3a344c6de844b0dbe015c4e892171ca618ec90e80d5070e2fb42e089fd08ae230290ecd132272016c00a8d81099d485e4f48041066647e458a90ad13da2bec6de92170f7a26244f2803f095e423428485a709ae27f4665c7350e192c560208dbd23f2485c3de86a5243a273458a89e5199634a44f489fd0e6a1c3426b9218999747e458a89e5243a273435285ef008236f490b87bd08961b7c69489fd1a26025c04a807500e601dc39a881119961c3427a8497002a21e408485e5088a21841a54b15908a47e46de87bd0082112c90f8d390c8a1b7c4e2873b1fe20e1c58a89dd10f221d466588c0a44321d4502521f93d201046de91f9242e1ef42dd88450d4a1cec5adcb5b0e1948760208dbd23f2485c3de844b072648744fe87bf13f2487c4f49221234e2812910c0411b7a1ef48fc9217072648744fe84578f7e115a90fcffb10e2230290ec7350e1a135c90c89e9243719242e05219908a1a948095217a42e186430e861113ca27344f483931389485e19989ed215a18cc6da521585220a5423051f9940220fc4168dbd0f7a01047098d50a0df189c31a863113d2273483789e49d0f1aa47434e138e2e1c847094dbd808236f457d91bf99c627b246ac8d504212bee57d8a011a7236044e8872313c92bee38b87210e3e274457d89e49b7b112c03a807323f220fc4228a011b7a46fc2225211815e04826dec041066642b44f68d8113ca18cc69c89d1007e0dd40e183bb007e01d40398077175e0d4488682151b7947e6455841b13ba46fe43a91bf140947d635086290ce21b3a6a8c85310a2183c30d8d509c0f1e044fe87351c0d42ee30890baa37f20cc03a807300ee21e443d89f91f8e19d47104f6983ba08325b5c3770a092c5603a807300ee443441d809c8f0b1e1446b4041808227644238d1c8a0b20b45b5404193b210842258097012a281458a80410f0227f426e8f6880832c5402089d113b2211c210844b0a0a27e46e489fd1156025c04a87bd1ed320346eec80f0e6a)) (q (ReplayFast.packedGroup 6 0x19c4366495993fa2564500872520de388c4fc495980b2016c83787b7111e41bc02d8e1b09ee01044fa807500ee1f5c4ac84cd092e40624acd06f13f201044fa8e1b0de6256202bce1b09ee01044fa805900b6358481984cd00ae470483786f30f6e27e445b8959a05a33e44f640579ac201044fa8097012a015c3a088bb1025015e6b0807500e601dc4fe805713f21efc8b08a05116e33fc43989591f8d45863b882e080af386c02d84f72066133402089f51ac201d402c80770e5e1bf402b801310f2458414188770f7a152c3b54057808227d43978d1300ae242c10091bb0c76394c43583a501a9458670d805b09ee40cc2668d611a2601cc03b88770d82381c8df5033a2c2386c24b8d61008227d403a8077238241bc8195161808227d470d84c313d218946b0807500e601dc8b088bb116e27f450285a705c21dc44fc8877240a3f1a8b0c017008227d46b080590e5e219c37e8399174e082a819c7d7203135865008d61238241bc4fe89f90e4a388e3df91609ac3280441f8e2313aa3584415882f140a27a42008859114222e481989fc9ac3388c4ea91f913fa47fc45c88751ac147fe500883f0c6247fc50252058d4219d436651f9a43a2802819c8712065388e50086311062388c8fc9207140a01044fa8097012a22e43968812a3f318c48e09206a2c31db48e08cc913f9388e50088310c62481270dd1f913da386c02089f50df647044fe8e2314021c948b0804113ea386c37d91c113fa388c500807500e601dc886921f906248763188ca2a42f20c48864e23a3f227b45f5913913d201044fa8e1b0df6470483786ff03ca01d403980771c46443490b8d3913b21f5c387825710d60bec41e8643139a02ec1ac831aa42f01044fa86fb238241bc37f807500ee415c0ee87d70e1d388e02c805b008227d470d86fb238241bc3db89fd0eda37ac5a68e22a3f3386c02089f50df647048378cf913f1471644f864ea37701dc00b81dd09ea1c4270dce1b237627b430c84f7008227d403a807300ee212c42087330e5a27444fe91b70c9a194c8e291f9242703442f551f99f8244328efc85b16660d4c1bb837b13d227844e6840122793f064188fc0a0df01044fa876d0f3241ba8edc36510b5474635285f8a37701044fa91bb0e5a27f28e7c0fd070a0d328e6c01301a9470602089f50eda1e8c83751bd907a35e28ddd1bb1c3728040208e1aa3771c5c02089f500ea01cc03b863110b6458488683710e6627428b0c6311a06278442d83530bde2fac02089f51b2227a42f2863d139a0dec4e882070e020ca43b6840120df0b845024d918c6220bc6514d0390b601044fa8d9106da0ddc4f489d513a22ccc1038d02a06701d4039807713f234dc350902b90e63f1a7d0c74116b139de394906c88b320fc22c4e37808227d404a80910e66322a170c2e11b0627a2709c3d122c137363a48dcc9b5301044fa874907460e444f089d91b52308a661c04113ea1d2404a8091198532d60688cb187360cb2614c63118510b86170804113ea1ccc65889dd196a280469c89d91b523dd2661c207198536ce41b8e76996b36cc4f282e1008227d43998095012201d403980770c6238641a9827b04f2081c1148cb5221938361038d9d872a0ca2658cdb313ca0b8402089f50e660254048807500e601dc6588d9d13da18644228e0d140246dc32991bd13b2313c13d8207221a0d6c5e24e0d808227d403b8d131c1a17ac261890b09ea2cc2706c04113ea015c70686490bc237ac06a4e0d808227d43998057184e2ddc1d380d49b3b0b8402089f50e6601d403980770bde2fac43d8fc71f4219d46db8a011a723672658c07500e601dc65885ef17d621ec7e38fa10cea381c6db8a009c0f394c0538b38996300546d9804113ea01dc4f684f5108a1a946588db7205628026e6c6491b8b0e9c4354db79056221a658c07500e601dc33a8cb09b670b8402089f50e6601d403980771bf246ec26491d109d628043238deb13da273488688411de50b8602089f513a20b8438b8db714021cac4f28db323a213ac3078647239a27b26dbc9d105c21c5c02089f51bf2279439489fd1b6e276487f89e11b72309c1c98dc49b7301044fa8df913a201dc30786490c7627344f68375038621143528db909ea455a6dcc9d1008227d46fc89e5139a00fc68984c3242217aa6dbc2e10e2e274402089f51bf2279439489fd066636a404b80951a321ef440888bb1b6d36a6689869b0d4a27b46cece530c7621ac6dc8b389a33211c4544ae588423e2a170c2e11a322804415883f10a2473c02089f520de2b9268cc2e1140220ac4e889d910860d9442942e1808227d4170863b13da1cbc68c84d7238134664e882e1008227d431d89ed1bf227946d489cd0c6600fc68c89fd0d4a2114284849f1b9a36726e7c215170d373602089f513da36a44e690ff13c234cc1ba804113ea1cbc37f81e51bf2279401f8c550e1d34664e8804113ea37e44f28da91ee62732170c04113ea309c02089f51bf227944e88da91b8a27f42d382e100ee01d40398399221a20dc1c689d913a236a46e289fd108e02744ee8d190f7e21e44fc4d19808227d46fc8d189b8b01044fa8dc513c222ec5af4dc586a6274402089f51bf227944e6803f03862c2c4ea838713b201044fa8df913ca18cc6898121023e02bc0738e5313d9) (q (ReplayFast.packedGroup 6 0x27b2170c2e10eda25a44f4867f00ee01d4039805b221a369c02c484180ae279402089f5012b0e4c08a405980ee01d4039805b221a015c4f2804113ea278402c8a010e8e025442189cd06b227645b88841116e2812420c0591402025402089f500ae27941a98840908702541a9804113ea015c4f28059022a280204ac07700ea01cc02d910d008227d402b89e500b228046fc89e9107a1d1c4f08843071a0e944ec89cd05f6025450282e10eda1bf40f28d78812b01dc03a807300b6443402c8a0113c2210c1c689d9108e025402089f500ae27946fc89e9107a21d44ee805b0139210e02089f500ae279402c8a010e8e278442191ad1409210e02089f500ae2794420ceed13da1d1c67c4095808227d402b89e500b228046fc89e913c20e8c77689ed0b7601dc03a807300b6443441e8ba7116e045450289cd0cfe32a202cc07700ea01cc02d910d00ae279402089f5106201644e8874b012a27a45b08af50c8e183c4f691e91399025602089f500ae279402c89d10e96278403b807500e6016c8868627012a281442189fd10820d6c4ec8dc7235121064f0805913a201044fa805713ca1d2c04a8a05108627f4313884113b2371c42d48418c4e01dc03a807300b6310c88640958c4e01044fa805713ca1d2c03b807500e6016c8868095012221041a9835b195921065e78e3713b10166420890b140a0b843b6896913d2189c02d8235008227d402c86fd0416077403b807500e6016c886837110622ef466a89ec92d3015c4f28041180e27d2485c84100ee01d4039805b221a0dc44f0805713ca01044fa884313fa1c9c4858c2b16c1242e03b807500e6016c8868371108627f439389e910b3189c42d4843812e02548e088b91025210602b89e500821cc44fa4093899217aa02dc84310b228044ea89d100b60ddc4f0405b90b2280442189d513a20dec4e683531a2601044fa896913da2104352805b040233ac5a689e922062f1202dc09300ae279402089f5121612f402d88591402015c4f2871713aa27444b489ed1082210c1bd89cd1a2626d48db4bc580ae279438b88591402210c4ea89d112d227b4420837b139a344c6a789b58c8e471a02dc04113ea016c37d409390b2280442189d513a20dec4e6836513b20d4c049809101ea475202dcb4d10b228044ea89d112d227b44208d13008227d402c805b238241bc37c87b7136a477a5a6c84306a601044fa805900b60ca437e8401238241bc3db49d590860d4c02b89e5008227d404a8091040e1d2c13d496990b22804421805713ca0d941bd89d9139a19046b2485990860d4c02089f500ae27943a38eed13da21644f08b4d1789216666189d11086344c4ea835d13b1210e02089f500ae279442189e110b22d343a38399140a3bb467c89ec90b3344c50080271402344c02b89e5008227d44b489ed1082216468989b510b52f1667c8a0495eb17bc5f5805713ca010446e89f492d3210c4f0804113ea015c4f289690df634e457a8bc49a3b109c5ec4cd580ae2d544f24bc59a26216a57ac84313c225a404b809515ea371c4fe881308b233524b4c05900b6470483789690f6d2bd602089f500ae279403a91370dfa08041198b54936b01044fa86fb0dfe470410391fd13f921662648af513d1210e68e8d13178a2814421885913d1210e4da89d91a3a28044218d1315e92f164da89d91a3a28044218d13178933e6170876d00ae279402089f50df633e469cc4c913d134764da804113ea015c4f28d1d13da354408a8d389aa327b41cf8d39939a01044fa805713ca37e44f490db13b1347602b8db49a27015c4f2804113ea34745008df913d2184431489ed139a0e7c77649b580ae279402089f51a26183c68e8a01070e26d268ec6351abe2732689c04113ea015c4f289d51402344c2648859140a0b843b68d1c90b301044fa805713ca132450088591a3b009c37d4859808227d402b89e50992216426c89ed1082470483789fd1c2a27e24b0c9610bed344e4ea8a0113d2340e417857c93ab01044fa805713ca37e41c389e91dda04544f689cd0386275267cc04113ea0b8441a867f0eda38c267ac013040226124eac07500e601dc35286cf0cfe19c48158a0480af275402b495986aa365202bccf9140225648e08095012e01044fa8741101a1ef402b89e100ea01cc03b8da3115233d44ee4bf390ae13324eac9d5140a33e4500805713c201d40398077108a211c85686330386340c4ee887b17e63f1a681c9d5140a33e45008845108e42b44ec8d3913a2015c7e789e099f327544ac91c100ae025c04a884b19f21c5c45f881299f333e44f6805713c218c46814cf993aa212c02b89592382025c04a88bf1a66203a4eac04113ea25646f98a01107e275402089f512b237cc500883f00ae278431891c100ea01cc03b87170e56274489b91772219275602b89e10c6225648e0804113ea354442d883106ee275461a89d092b333e44ac8a0099ff1a8464c4cf993fa015c4f0863119f233fc5024cf9907e34724acc04113ea386c67c84c312b2015c27b807500e601dc689872f0dfa3584460887110e61f5c36090190e1e13d40ee8e071215358602089f519f21cbc02b89e110ca219c6d48db899ff20ac6514cf993fa169c4f4862500ea01cc03b8cff140a45844fc887719f133fe03a807300ee21cc67ccfc70d42) (ReplayFast.packedGroup 6 0x488e4198888a44307e41945207956224ec517502f8e1e40bc38851ff87023eaa8fec0831f321c54387873109e90fb61f783ed00d10fee398809087f30fec1fc80689f372ea47cd4d8b8652362c19751f988660d228f6ca2f06ee2a0a8f4c41b1215477e1ae8305042e27928eec35310a547564198837149547261a9832d1f85471e56587211475172e3388ac0808301042e5517b808245ea8c6c0412319465e0209196a32301048c840078082001a799c0411e652ea60208ba89cfb010473e4e61808239825d9c041176535260208d4897cb01045f24b8380822e0a007c041001d0036020800c8023010400849c1808227023d9c0410f653a2e0208e8a8f2f01043cb4e438082390a63cc04118f125e6020897892e301044b8496d808225b2023c041008d01260208048965701045954069808201a23cfc0410f3d470639b87cf09d21c4a8dfc04100b20034008800f00761c4a6aec38f1ab946ee020868f0d1601a28dbc1892279464e1c2913381a244ca281c6d70a0546161c7904ca21301040089108a2fb16542cc8d2aa2ef01044e087b6a2c3010410391370dfe15c48c6514588422a2a701c81b102a380a8a1c83700012f8e1b0882b17c545060209192a267010489e832d000e44c6152912b83221042892c2a9054e0cc2890c3970655447e020873b0a5a14a43258046a2170104008910aa223010479987a31d5530ae020834d0e2230ac387510386f2216a880c77123c9432e0538106a1930b2c11950ad802a004c2698067042142560098b4b070e029c6b5506f8d4a2c82477c8ef11e9417e02084c921d61bec37f8f530ae60a9c034504f87461a8a004c3a311760022819c58f0936152a815c73d0e1d2d5639f8b54a003040c1a84fc783f63e627d7c07f010613d47d4c0150211344e0d58d129da31cb43874e898e621c3a728c4e70c092fae3a88bea9c7f0d9c51e490994962bdc52748e991d2242271bc10100f138d682788109c63161c8884e23884e0c0c19f4e2181e601e270dc09d147d38566118a3c969b2d343674df98b7618442f84df3844609da6ecc10102ca02b26e3c2310e1d36e621388b29b6b184490c4dab8b2a01ca6d4c67f12d13656118838d069135e65908a3c9acb1c8c8464d61993a29326afca3f060628f26a8c6110d3a1b326a7ca7503e2289a69cc0630d31345e53c878114e9344e055816a9a030d7c67cc419221d33ae38d8daa99ab01040068e889987161c2b085b4995b03ec3034ca9844a0d22652c0bb06d63452637c1d103a6061c022814498db2c845104c5b8082003c008800d1299310e29785310ad2134a615c1b116552fd6022827a97d7011413c4bdb859601660208058979f3c8c4434bc5861a2e52050c36f01412ef63b791329773112c5b04001861a0002502c83f140927d639789f493c30d644f049d18ef627425d8c041030201a25cac23501392db638d8cc895f720cc8e4405f8e362bea010c02100bd2d864229144969b185c7284af58c564772502c82f20bd280617e912493fb20ec89849f986e245f23afc08b0ebd27d612290ca93db20fc45449e9908a47b24f2c847172927864248e3489b70dac26d49dd906e31b2468c36911a1276641d912a93ab1e9488049d19076345a4e6c623228526d641e8ca8931b18645ed498b8c323b42362c83d0d8926064248fa892d320cc71049498dae450248ec7d1219105e630a8178921721145dc4855906a447a421c8451bbd21064178ca4805720ec01547c1907a4252254c38923090c3e161900085c3077c25442d381564482123c52f0b1214ca0cec78123c9025e020800f001a00444c6409198b601da043c0ab130101de020800d0022003c58b4075845228e2039c04117e901660078c6e80af2ab485d8ab88083015c4f2804113ea1cc402c405b84161c0202cc05900ee01d4039805b221a0244043836d06d6280442089cc810f01044fa805713ca06745008df913d201dc03a807300b644340488841139a02ec04380970629067602c807700ea01cc02d910d033a27a457a84e113d9067603b807500e6016c88688310c4e06744108854833b01dc03a807300b644344188087062e025e02c807700ea01cc02d910d079627741709220810f024403b807500e6016c886804113ea079437e91c113fa021c410830f033a025c500419d80b2210468089cd208a2742043c091008227d402b89e503ca1bfc26489e90dfa41bc4fc91c113fa1db40438a01107e025a043c07700ea01cc02d910d00b238fc41e81e51316021c4a488411a0227344e88629038602ec46882dd023604844f8819d048e0b4c71987c11f5d025e03b807500e6016c886804113ea015c4f281e50dfe13244f4883d1bad024602c807700ea01cc02d910d13b2211c1aa8091140220c45b680590122280403b807500e6016c886883113b20d54423805713ca01044fa8b611bb1024604889cd008227d402b89e50c96276404b81e50dfa0b84502888f16bd024602089f513b2025c0f286ff093e024403b807500e6016c886805713ca37e44f4883d0176210c31f8bb113d9210e088804113ea276404b81e50dfa01641708a0500b6112c447891c812f0b84502807700ea01cc02d910d008227d402b89e51bf227a441e805912b20f2c43a89dc812301044fa805713ca37e44f480970122183c308853109d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e6e9ca88aca73322e44075397907220bc5645395907e4e529acc0a926b14e564228ab6a7272b6c9808ad926434c8456b5391815604249ac8148a71f0b24166937f0e294e367ad8888a71717fc3615389907e361c5565387955a379c55c538589a2135400a8f38a70714842b484d4a70301940338410a6ff144c24b84d0a2fb21ec8be533d950e0f84525517da2fa4d8400782c500e64cf437b81e2a6f34de49bec82b106e29429bdc5fd09e94de656b883114a54d860da81ad26c219b299ec87726794dde16e8a86a6df20ec376533d859a4cf42898f96a67b45f472382c9059a01fc00b8013093e1c5c267806500ce15a499e816b03ca19b4439869b1f2e13d4301936f0e6a1cf41098b4b26eb4dcc9b4cf5b26d22b2a9b9c6eb26e329d45638a6119e22b129b7c8730592105c9b7875504de0d349b6536f857e0b3420b880f117e10e49b6c8ad26d720fc4238a66a6d32b443b78ad4a6cf48b4429536595a62b2451c8bbd159d4d8e5178b6b15054d8643b8e46a0cb02748328a7aa6bf20ac41a8aaaa61b4c34565883915594cf699e935d836a06b4336533d801e01cc99dc2c503c545f643d933d2676148c28980810106112404080130bce4d648be535ba696034c0fe8068a2fb34ac8be85930cd94d660c0816aa677020443d808308924cec37b9352a6af2b8c54e8619156d15662ac9232a6ab2b5c53e8a53107e20c404e5353810602040098877045e078c8be828700c605ac336858f0b2634aa99dc08110f6020c22480170026133c032856302d64cea9a8cacd158e2b5451b87771acd4d3e53c8a8b149e42fc50e534d955216ec55a534190563a6a99ed33d10f6020c040934108914d2e10d934987020ca29a3ca710b7629ba9a2c017002619b40b58065099a4d0e29185130c094d0637b8083002e21dc398822f099a078c0338286a67f19fc552533d90f6020c040840f0026005c269806502d6112499dd17d0cd94ce6428846f905620b4565446b88de11ac40745039066140a99bcfa710b54cd67e2885aa66720ac60d5331907e3612997c2f3117e203a996c39d24414cae1ce8328a6531a9455c53278d4a2ac2992c6a515694c8e56a8ad115962ab43b792eaa6432b4c567930715554c7e5658a5314764c7641f89f8a6371a9455b4add95ba2b2298cc2230e294c5e568823915954c565638d8515a54c4e56a8ad715a2334c5655311954a2a9c5548cd315554c3e55b8ab1156a334c559530d906620d4552530ba616184430e8a12a6172a843148a14a6132a8455a8ab3260f19fc6ab530594a629445278a4d148a19fc6ed53038e12078a58ccb1915ad4c0641f8a6710922ada97fd2ff14a12c6641f8ad5151e2c6456552ff907e28f45278a4b15be2bda97ec5690999388e4238e22a5f721dc5688ad50f7e20fc43d8a7d11562c446d1841714d23b2454752f98d1e394a97bc06500ce104a97ac83701394bce0f88369049d4bc63a18c069baf20fc6eb52ef840e0e54198419f83761b3c0cf811ea5db0bc439c8278a5d720e437352e99a7617442de8aaea5cf12e4296856109394b96034821b051d4b8e0fc8df2a5c315bc10d52df8e8a458296ecee914bd4b6e1119292a5b31c3438a873304654b5e080860ca5ab1c9468352d3840e2cd2968c63d23714b3e31e92c701a2179c2b789c11e664b361018330a5971e0477452c98e661c3a963c0d122a549162759244a58b25a453052c3859208ca960c40f0a594afe40f88151a7d4af633a8da6a577207440a8e4aa5731cc482f4f7194423dc456a52b7801a08c480052b58c72417a959c7f30df94ac607e838b069d4abe40a83e11219394631c8e50a55b17a47a980d4a55717ac09485e4a55319bc2f252a785ca09c2952c77116154a8e1148b54a54303e41a7529f8ee236ca94ec4f100754a6e317862b14214a663958c48a52f13cc745843d087e01da94acbdb0e214a4e3998710a5231c543e787d1001d4a3e082843b06a149c6279843b087249c2946c4f10e294a2e1c48b98a51308a41c48739250f30ac76452858e664a0e0fd8b349e9b387431c858b1e994a0601f811ca4ff0afc407527d9382228293dd01b0dee476293bc72b24ed3a963b78ea4a4f316640da82cd001d49de31b8cfaa4eb040c3065273887601cc1c0843919aa0d32938c00f24bd49be306834724d61c52936c7d50fa63352935c7cf0fa23352934c81110120a8c17952678f662032932c3c91219498e3958dfaa4c30e0c754525f89e213cc92ec00d00752656008800d001e265292dc2311a921832078c09b01e1496629e859b0ad2127292bc5e1065949560c780d685ef09e413b829f05ed494e1c18ca8a4a33d8c42d524f9e46222a4c2c98501ae018c106524d8e1e08c4048524b975a29c2924c29f05e9491e1c19160a48b1cfc38952438b1213d2920c6530bcd48fe100832ca47b0cb41958d6b222e086a91dc209231a1c0291cc5bb108a20a291bc2bd05e9467e3e4919e91d30e2c5ff444d8e724242147c0cd065508de417867f111621042268bc884370ffc1fe806883eb394c89c818d0ae201a20edc3e103b6116c41b8317051e08dc10d88e903e948d645d8e5ca46718ec30252318ea61914917c39110d548b69168a0f06c2282a916c37906ce295a6a8c6711aa148ae14d8286a45308c41a452278e7646b2912c1fb0dfd) (ReplayFast.packedGroup 6 0x1c5c39687310e664e2c9ee93d9260a4f7e30f861515214e2e9bc938b27bb29f40008a52a77311ac4a7917d08724ee29edc563093213329ecca7b159e4f5e569929f14a14f5607e8103006e195424b8604a7a7344c33653b98e624ee29e2d34b0702158c19693590cd94ee69b9925f0c1a181407e8654a75f29f456b8a3b107e2e529c5d38b10a229ec8a18a50a71720fc9d78acf0ee22b4a8f9c21b065d2bae308867f23e5253e439894f26e61114041917d057e0b1423586f715d6130c265807b2742179c334938b01594e8606580c9081a0aac0344aeb88d61cbc575530594e2450c5234d2594a642fc5104aeb929e1a6c20b939b15d645f49b98445057e0b34041844108d61c5c29088bf101e4c14692938915ad4c162918513097a4ee43044d25a6e6111415f82c908821bdc38b93c51a4a4de402482711bba02749828a6b14f60db49d053c58e2e0d4c9d08acf151a29449528ad2a7434de477f4aeba6e6111415f82c9059a020c23586f715d64e82984c82f10562ab23f2c69b10a24c243f28a6ea74f031c0564aeb8882473c29088bf101e2bac9d353b1a2da2b529d3d1d906992bae22084170e2e0d4c1a1838315d6148c289860895d73d8c9e2494fa6e611140418e4722fa0afc16282c9059a110423586f7082e19b4439935915d6179c26184cb276201ec055815f069a01a41a982ab081a2e041c293a6803b00744a753a78c1e1c5c9d393c590b64f129e7ca770ee229e29e2ca8d14722b4c8b68a1ea6e70204723935c95d71104235917d088a020c16682c91c8e19b49ac8aeb002a02ac1a6937327434eec38a537386a61bdc38b860d0c0e144c43184cd27021cb4399832f26f2377404e8a6f10b229ea6eec83f26412bae22282c9059a01ec24b871488d721ec23549098d364e6a235c87315d62c648be8ddd08d64e84224890916324e849e7844901061b0c24f863b26d21c5c39e93c526e6353c9e693d1902a207442386e714c14f3e34d93a126db105c9b653c5a372179c86580cb253a18229d0d3a116324f1434d849f082e1c5c9e588aca79b02749e3d1d5278d353e6a78a3ea79720544228ab115722acc7ad8f76a78b10e49e293bea74310e458c841727424f2c39d89a90cda4ea49ac93b100b21c24383859b0ad216e29e5c49f272a334c9e5866d2752148c3aa822925163354055807d092e380438a53cb9c8e12644d4807d0e7e4f0477293aa99a729dc53a8a7b19a629e29e0c35307024e7c9d5d37901394ea69d5866ca74310e458c84172752387492f863b0eaa26a43068389045219b468987151f561ef4455883f14f62b5c9d08a5093c329a45298ab913c22882937c3811ad511ae6ee8aeb163245f4937844901060b3415f8521101e22ec9e085e108d54f0658c844905920b3439c85e70e2a125c01d80cb13f149be6ee8aeb163245f420b843924de1a6c9e093c50e6a4e6a9e4c36f1e4d4f1e565883b14a54f1630784390d7218ec31e800d18b649cc886893722120dcc70c53c391762d9a9e0c69b0e6a4e6c9dfc6b9277b497c66a8608a4df1cd493747a18f42179a937cb1924de4e5438b87370e724d5c4d4866d26b2179c329838b1ad64de404e8d8594ea361453d526f887249ba9d4c6070c0a335408184ed007549be92f926e9bbb2bac58c917d082e111422082cd059224246ee93a8a777144c9d953a981064ea436153b9820601ea9d4c8c10d36127c38b93a90c762fb439e93b915962b445298a3b15aa20ec5de53b9915a47547ad881d0dce29d46d98a4aa7534ea42fe8714a753127c9898f5b27514eae9ac85e6a7531a6c38a85e7092e00ec06593af1159377658c8445057e0b340418ddc97971cdc5e54ddd8a4237729b0ca7516de2a1a58cc08126c12426575917d010601fc16682c9057e391c33693590bce4ea44848b1897974ecc38a49099c8e19b49ac85e70a462424729864910ba218c766848d030605ac00a84f50e292426291860f0eaa22f438a8497099e13d431e8ecd25f63d6c9db92f7275e12341a9939f27562f2c48453b7872a0cac1e493b4a5f74bec56b53b5a71a20cc4158ac89633148c307935908824ec458c53b3892e13d29d8ce530c92218c1a680ab02112c6638b87550e2a125c01d80ab069a30dc1a993b11632294a9d8d3791eb64ebc9cf885123ca2a329d7c83f275b29ec9d5cdb314a14ea6575807f26b2179c15f82cd01064ea421c846b8a42203c235885d08d20cac39c89f9a6f24dac04e8a7514f6289c4fc8a3ea7532bac03f93590bce0afc1668083274f1484407885d117d4e965668503158d4e8e97f8adf273e2c649d0cf5b1b654e7e53a8a7b15ee29e29c8c39b0655148629085690b654e3e2688b570a462cda9c1c20f0555453639e914c9e73003400c4aeb90f63ce256fcadf14ce0d545464adf95be2baa984cde70c562a4a668c09d14ee29d453d8cd114f13ce6439938f27064dfc207849f261206b433493850a46149c79c859b0e7619a430281ad088a112438b87370e0e1cfc9cf834d015644b49c8539fa72a4c341c09323013a3d6c6c18a6e9e7300440068f3909a54c269c7840f22fa19b49cf873b271e103c33681b522fa4e7c34d8417093e1c5c26880110d721cd4991930911594c8e5658ad10dae4c8a984c84526114e7e0da869b082e4e74008800d1826250a9cec69b0d72)) (q (ReplayFast.packedGroup 6 0x344c9f2849f0e2e510ca228ac9159e324456b54458c1e306aa1bd43714e950aea158a60a8874f9438b860726ae50f674d943b94f62adc53386a5084e4e6aa1bcc9114ed50ae5318fa51eed4fcea158717286e2f2c2918751098a179c9f98b8d26b6032c01b542b8e6e1342997ca7508362a1a6c2d1dd06952f2e4d484cf0cda01942b48d1306a23a643848707046200e42cd8165001927e639b942b2876133c268806500ce15a42b793810e7226a43369357272a1c5c4fc932f0bc20cbc10681dd002605ac0408d8517954cbe9d4807f265e36167008f7d1b0950ae0ed943d285601942b1856f0cda344c8e9543d8e6e50f2a20ca7d08362a3aa1fca7708362a22a1ec1db1352133c03280670ad215bc3368d1306a21c1c118932ea877076c9a189a9099e1344032856f270219b468986070bc250dc31e873913f250e61d7832aa86f4d0c4d484cf00ca15bc3368d130c1a1c241a8543583e2294aa19c68d18e950c60408e4690b32b3c42c8aa6a85f4fd444589691cf1076e43d81daa8470e64195537fa466508c3044d5795562b3c5698d5715ad4c3e9ca895395b64c449cb930f26fe379c567895315a54f5e9eb8604a7c32b2456786d727c150b6530835b149550ae3a28751099d50a6567942795a6509667b8ab6a8471ae466a50a3a1462ac2a10c1b119a9507e531877114c95076428932083b721dc0ed541ba8322e549d78de726092cf62ee8b3ca8274de476553e799c629c26f8ca7b1b6229420edc1db0cc637c29ebc1b50d7201cc9eb8010a79f35849e78886a0cb2ab42dd8ab89be337c40ed9065002e125c25e84c328261cbc9f3541994de000452253e790e61bdc2b7869927cd502615f82709ac336c46b08a4ea7cf1c5c39994050c1a06c49f39179267601cc38a5405a7b24ebc9ca8b95280a4c140008a452812290a9f3d3e727aa183234cd3eb0d31505e1978329070a035aa0ac0d7072e0ca2a08c0bb0ba550165378a6d280a184c53854098c262cca9f5c18f03220cba832cdf103b650243979064a67702049f550658d1a178c37b87170e664cec220936b08c64de4832533b8e661a342ee85e309921bdc2b78717267650449f3533b8c0a181c27987090362040c01b933b19a950468dd868d065a464c333832f06820d0c7b180ad0536181c0f193952822250aa09c72d1be150468dd868d065a0cbc1a08343053621440f18667105602b44a6540f993a29daa06ca7101ce2832a05c21b25dd50266f881db0e6231eaa03c831105e2912a02cb3314dd482e51c8ad324162a32a01c385065937c643b8df0a80329f49ffcd17110d4fe69ca8943126a4fe44a653fd83624fee0d680ad00f14fe600c8f4b08ed4fde1eb83d114814fd653a8bad150d4f069e085230c094f062b784d50bba18126f8c1db0cc637c293fc2cd24fd37c69e0873b1be14fbe10d832aa78b23045f64df1a7824f140ed856f20f237c42ee868d2376178c26780170e6a4fbc145873d27ea45e48a653f596ce49bc239846927054fbe22284411182020443487d706821c529e0d3c503b615bc83c8df10bba181434691bb0bc6127c9f2939527de12ec9fa8cd30e7e02749fb821b278211248bc81b1035a118c056871503fa00e29e0d3c106554fde2228441010206c40d687d71a5602b458b53f58e6e4fba9f9d39527d94fbe0ed856f20f237c42ee8605272a1c5c24f868d278a46ec2f189a9099e005c9f785210b72020422284490e724fc693793eca7df105c9cd939527de4fc4352930ea7e34e5420b8e010b3601dc39c8715087608ca9f7c4170e2e111422088bf01024fbc3aa87d704521c529f7ce01101e0a7c15082ed065e4fb69f2809d14ee29d453e8a7b1a9e1ddc36b8de2a78b076c2b7907927894fae0418448a7d3186c55c53e588de2b244198ad6a7c32b2456b8afb15a537c64398df0a73b22dc724539985de4e629bfcaa516662b226f8c1db0ade135463a937f082e37c40da93c500221cec9ce53d7859a1c526f8c49f03b615bc9bf84d50a461cec302866f1be22b2c5568ab915ae16ec30a8e669be34c3439b8df0a78b0b341648714a2fb2ab455c8de715ad37c69b4888683b721dc0ed4d93a2820cba4a7c831105a292a235ca6106ce28620edc87b08d507660ec81da88d721cc235872f08d637c44a7917d082e4f849e2936b17aa364a9b9ca7b159e4f5c56b4d9388d61bdc4a78df1099645f4261937327c24f14224807b1b26020c723936b0e2e4ea4307873327154f1626584c926e61bdc00393e50e2e1ccc9e293e6a7cb1bdc26580070872132426193730e2e1ccc9f1807d27ca4f9e9ca9379172a4d5c42853e5a4be49d29f0c72d08d5364e10d8d92800f0e0400383289be311ac3978df09e4b222c33f8aa71e4a2aa29ecd3d9155a20f452953d9906e20d4522536d8c1a181432182d29d974dac8324df1a2fa11ac4a78ecb1be21a6c9b64df1a6d64dcc22480831c8e0b2416686f70cda4d6423187170e5a1ccc9ec871527164a743078df09d9711ac3978ecaa77316e42cd4ecb929e4dcc23586f722fa1c5c9dc93c527c24de49ca87170e663b2c5ca53e38fae01da5caca7b172a28e29f0d39524e60e0419485990b1611942348adb101e4c849078b3315594f1621c87170d724efc0068c5b2212183c99953b9929e4dcc23586f7278a4ee49ecd39526f2) (q (ReplayFast.packedGroup 6 0x8c48ee83488b731c5c6c242f9824e076c37b887726064eeca0e84cb0b720be4335935300fa4bec07a92408cd7391c36193e30cda08c48fe8669815600da17cce9928360be49f1828b00fa0d449d087090e0e02b433586690b3550769af93950e2e4d5ca0e541b84620d429ddc731024d4e2e9af939528354c0e093872d26054dde53e867f14dd4c0e093873326054c3e0d99376a60721dc0408e4703b6049c98184cb0dee4e2c98793bb0d7619b463e8165035601a403c860d0e1222f4a1d829b03c54eee2648e9b8e2e4d5c74d944528513a6e9ab8e9b28514c3e003930f251e1aec08287090c194c3e9bc808100fe1f5c38b939527762e5498780ff1b094e2e09381db10ee4c0c26480811c8e132c03f87d70dee1c5c17c943d26d6510c35d866d18fa05940d5806900f2183430387090c1e17845ab938aa8ab10845355443a6ae510c98d8c1b10564ca2a22c82b10b628ec1b28a68a8874dac7bc543d810250f427a87090d7d50f603f8d2b261e0a2c0b280ff274202b29bbc1ab0cd94c0e0408e470dee1cc4266807f00ce0a1c38b93770d7619b40b281ab00f24c0c3065377a6be2b6c9bb543b8cda31f40b281a300d201e4244829703c550c669b8a78a7cf31c46d193e6a7f33f1404e8a3f14aa29ac7bc83e1084240329f0cb1114cd4ede1c18328a76b2acc9d2cb2114354e8e5098a2d208a2a029cfc3e114d54dde9908ddd10a14c6698c8a6e929706344a5535fa6be4c2456b53738cfe2a8298cc3d71489049e4398126a097412c52d5315a6ee28ca989c30314cd3e5e03b8f97162d4bfe41d8318a5f7029c01b51d3905a2a92825c4191501334e1d78d6a824f21dc0934cd186b60dcc5054c4f9eea29925e5c1f703c52ca653c8db1149d27e60b2807892a71e046d9426fa6724dca093c9f903b6049c137856f0e7e133a42cc2030651148e5648f77159d144e38b933884df1cfc289849f099e09bc34d85230c1e21647549443071e194a42cc71726d65112291c69b26264da49f285e70a464d5c9ca8cd323ca3dec7648ea9189e2a32291c69b00ca22f438b86bb0d724f8c291936b1f2a50ac1a9885923724bdc4a982e50909254e56f92fe90b30d4c7cf922d05ca122a291d26123a64adc825426f899e019438b89a9117a144c9f28bcb0cda4dac68985230c1e17841378851287509be0328d1326d6019c30687090e0a13cc97d885925ee09bc4a9801302ca003414482cf05ca4e8a4a9c16b253a01fc14381e284df4dac38b81e504d609bc9da9315090a4fdc73c8a7b047229d242cd3b727020cac137832e8a4719b42f393a90c0e02a4040807f277601e43eb93188a271cfc268412793f2076c4a988590eaa144c29193e5093e1c5c66893430c121aec35c866319aa179c05394571f2e3e641098063054a035458f812702464dac5949454a71f164c723495390b21d5428985230e2e254c33185e72372032c9c7930f0e0e16641a883490fae00dc1928f98a71f427c8e4495390b21d54289852327ca127c38b9343272a4e3c2f191bb27c2254c3838b5723ba35aa5abc1fd03c60a6c1974953a7c24e544a98b571dc9254e9f0939527f24c3c0fe8952a71f1c5c2f391b901a6032c8e4930f0e0e0d446898109286219b2987cd2b162d47267a193e52879254e8e4942a90b3134c033849f12a621641098cd10e0e1d5428985230e2e4d0c30486bb0d721a6c9f18f99006e400407b936b1f2a3e9ca15485992a61c1c3de84d318ea1d542898523261e16643eb807f058e1b0c30488590026029ca304859893e1a6c98993e50e2e4e3c0f181e510b24dac454485984560d4c42c93a51dfe4e4e5648bbd14714c3e032840f0eaa4f9438b866d2686344c56d932106a23a6a4a9c95309a6019c3aa85130e2a3da4032852327ca127c38b930f00263344304810326d62e54a159457239133469f2939519a14c3e9f28b1701b208bc9b58b95013a47249cf49538eaa144c291849f0e2e4e4c4a9801328ae4c3a4a9c5130e2a134c032840f18ea149c291849f0e2e2c5c06b822f26d6517c4a981b30352051c5ab932092a74dac24f87172686254aa2fd36b26b219b434d8f7b19a54e4e3aa85130e2a134c032840f18ea127c38b9461002608bca2f93930d764d0aa30c06726d24f9424f820d065e0f244449312a8bf1c5458b816b045e3e5c00781dd0cda4dac35c832d15b64c84627932293f321dc4fc545d959220ec528545b94d6108452a5459891212141cb890ea8af18240538b3698e331c45415455813a25ac53d4e57a6b20cba6afce571abd514e559943f1791323e5648acf191e2b5a115c34b069200dc1158cd4a8a3109c52d49f990e627e2a27ca150c3e2842a26cf7514cd50ae9f2885296af4f948ee49f993f2076c39b8b56a737287c3148aaa96af1ce438b849f09a2198c34d93e516ae4daca2493ed237218f49cd942b286d512e3188a6ca8934dac7b19445a88a511e53d8de514cd51169b59338a86f29f42138a68a85750ac213943696af13445ab85e128864e5432993ed070a500c1a481dd1ad5510e35c86bb0bfe4adc1a88e9900712d5e33185e728864e549f691b901963d9c74c8b56a8871ae435d92b7166e08bc74c86032521327e0a48ee5193e05124fcc9f90ade1cdc26753f3a7da4fc40fe91f293f327e40ed873727e626a4267866d00ca) (ReplayFast.packedGroup 6 0x4d0c9e8426f893221cc336887710f6005424b849f0e2e148c3aa87e516661834302930f0c1e4e1431e810724c209ba599c7170cd5148e24c8873002e21dc43d866d002a125c38b86f70986507430693d5261e148c880499da8322ccc5ca4521a89e0be40ed8737093221cc00b887710f619b400a912d092e1c5c396873900962674040930f0a422e2c9ca935727da36145c691c9072e48f466781469b0b4f949cf8a7b15ae2b3c5648a8d0eee4792647cb8d0436115c8e4499da7ca127c0b58063041a148c9f6881d107e323a484c3830655148e4aa8e5685f321cc43d944f03b6127c38b887712120be44ce84bb0e7e148c988499d893e1a6c24b87170eaa19ac35c86bb0022089c38a87bd11521f969b493e5103a20fc3738ac88cd74f94a4642f990ee1a6c38b86f7097a130c260935f0e6637744ce87e50d721aec00882f926be19aca4047e59bba4d7c3f29320933b377434d8497133a1aec9af8d8526964ebc5ca91fd013a49049bb8dda9b0b22f4a098d8523e6018ca44894a933b4e549c5934b0f41242639b944f10f621dc39681db0e2e267445f8909092e1ae435d852128ea0042484c49f27ca24246c3d32f28823244a1f499d8e2e21dc34d849726ca1ce44ce86b90d7600443e8871504624dac7ca942b2672361c7d193f186ca296a4ced3e5272a4d5c4ce88511f2926769ca801727e202bc99c8ad71556267455b54498c622a429b2c8770d36125c00a8717097e1ce49b286b90d7600443e88715046251249b5863d23724fb29b2c69b272a4fb410d845728923d9c5c64523a7ca148c41f93648a47148c313948aa91b4e549ab948b90a2148aa44cc09246e1c52a43c76f290b1efc5b65483948a07c45164523959e2b24569876f0a45520645694711a6e5182a3fca6708422a32a3eca8718462982a3dc1f10a052ba6574947986c20d9451454778c3e2a0aa3ac7d1101e0af438a54738b1616644075471951251be6118a62a8db2ad45548a65229e2872a35ca6308422a22a34c59528cf166438a546585f629948388a24a6e71cbc9b95435a86a28eaa31c7bf15a951868a28a64a8bf049c554544f90f6001aa22c3eb08ad510e5438777151150f6197813b06514fe633f8aa6a7a32b6c990939fa72a4ce29bac83f0c4e11da7ffca5b106a29a2003c8731ffe001c0ed849f0e2e4e7c39d87350e7a26a4267806500ce15bc9ba93d10c764f1c24f871710ee4f2ca0d53d18bce21dc9b49351287a510c1d280c527f22c5c34d93d0a7f34da49e38e9f013a1e849fc8a7ca8873c6c336869b0f42211c5128a6914c228f452a93c9141550f61c6834b069208bc97d53518bce21dc9e388c12836211ca1e9351144a298451e907114c550f67fd80d51e364f2c33686bb0d724adaa0dc09d23fa49049f1ca75144e41c451f53758e7626a426780650ade019c39a873d093e1c5c9f185e110c60cb40f28f69224e21dc9ba53e38bce032c43b941b162e1aec35c8b370d364f8c116912710ee50ee9b493d1a7a21e82a0dc5e710ee4da406591b927962ef41cc93bb175e506ca18ca7d15aa29a46788ad0a837506c4199429958e2ac467b8ac4a8371e849fcc69b275244b403f82f51ded4eee9878108977b4da44608bed177a2b2c56a8a3b151e37245684bbd977a20cc55886a526c12ef63d093250d4a2ac45178bbd15653dae0418f6a967b0c0c59e5351a6a2293a9d0c42722914e7e7ff800726e71cec26853539ed24e041944fff8e5e001a7bdc63321192d5e6118a68967b0d8c8a446c587ae1b1258bd3d30c0d25ae3c0883323c916e67ff8a930c4a2a82150d3731571049e33f8ad4800f21cc0038b3d0ade19bc09386f70e5a1cc463d85e323760a8456b85b923e637c22dcca9d15a6169c56b866f12d637c4197832d053621dc9a985b892d74d5c0308ab68543049c003873118f6178c3998b3d0ade1bdc0ed883f054247cc9bc8f7a854320fc399871705424de44b542a1a3761cc4396866f0e2e4e7c19782a10536198c30386050e121c1427982cf16ae2c5c0808076a73f4d5c60d882b15722b547178a9ea6a7198c3038103068a078c4a1534597922ada7bdc09d1ef547763528b6e90a7214c1bb91dc9bcf2a046f38a82a66f222c9fb8a3f1b4e29aa981d3f7273e28fa928c0f919a939e644588871cf21dc453c8bad151547765178de71459001e4398006a20b368c5464007824e1cb40034f7b94da289c51f86311f813b2ea2791050c462a4a74dca6d083629fa003d30310ee049c38b80070e623a6c7658f7b22031ccca094f7ba3ba132c37b91010e2e494453d8f7b159d49469688f63266d477639987170b72504c968922d24a13b2e74d87310dee13348ee8733099a01949af936b0e2e3b2c6c2cd8527b619b49ac8d130c0e0cb41cb8654a3bb1bdc38b93810e664d7c9b585b923ba4fe49d751dda3ba0ca274dc7331d35440610d8d9c9d371cc474d4f7b95a633c45334d858d361e867bd943114ed16e69b58a7b159e2b4c8f18a8c85f329ec5678ad715a644045464007a60621dc09380070dee076c17c8103006e4d4c72393e31f323e5c301860127524d1217cd41b17ca0d42003c1270e6621dc9ca812703b61bdc98193bb283a132c17c800726f22e5438b85b91b0a4d4c97d87a0a48329e40008a4ea3fb29dc0008a4c9b0b4e5438b93e30cd7)))) (q (q (ReplayFast.packedGroup 6 0xcaaa90c2071961547e1008b34aa3b0e9c433551b873e0452a8cc3a70229545e8258a5b1502284c1af8a81221e284aa8ac38710cd006e1b7801a99570794655514b8832452aa89c35506b2283a8a5c303229554465528a451e4e28b2a87c4db1419543633f89b4aa174ca4454550999c62ac2a83caa11a1e2a02a5ec18106560cb49c094bcaa0b0a94034550390ee50ba0c0c0a90302035a593c827164d540617e84da964f2c9c19554f9a9f229baa7fca7f1ae6283aa7ec87714ed53ee5dc8a56a9f32ab4a7bcbad150153d62b9856b10253b3e767813ea9e729c454190bf142953c65408d43141d53be525876f149953b65438a751496433450c4dc98ede3722a75c35706de282aa74d1431495539e53e8a21151e294ca72d441217d524601d807d2921538e2dd8e909e73003c79c54e19a8229faa6fc8771665537697d8d6aa94f0034a534c4fa64a313aa6dc66f266d53667e78a14993f03441cf8649193d1b1617e86c49b0312bc5a08d810bad535ea248328a9ab077401c422ba4e608aaa69d30d2941534600a8106a8a3514453754cf853e0a9424454cd8c2a2aa2a65c35714a153263d781ff0e01531e5408a41237a283aa62c5930a99530e0e18a1aa983081c15a54bf90822a0aa5ec2a52977060c03454b98e2e3bfa56cc83f15b152de10193b6a96b2a2c1e58a4ea967165c2c9849d00f952c614e8286a60b0e549824be3950e2f8c53054af834e06c40a353f5a7ea52b6443888b1a2e1e041e88a8aa7df0e549f754ab85d6120a289c83f0a254e1e41f9386a41f20fc38b920ea9532ab430a8ab8a94f003c0088934a94b17ac6b5832d03fa46eaa51d3f915a15286a179377267e4fe43bb91e51b522a02a4fc3a1091552769fb88889a73018c69c549b95720a84925d24b1505526655c8a71221e2a0aa4bc0f7006d52565908a66a92718d450454918b6a14aa892d1252375523e31a8a20a5c34b1ca4492e108ad4a9e10d8482843f087c953548d830e0624195548b9172228424681cd12f1522632391b8a12706d484954758b76296aa27c7ab08062282a24c1e5168150ee00980d6a83b105c20d8427151a5074533542b8d4a2a4aa0ec971071231427facff5147d505e3128a9c92630f6449854158d061e2c44354138f7a368aa02c3f310b10f663c683d911114fce53f862b150136060f28d80a7db10fc21e8bbca7ab387c51f53d18c6a272a9e5c08b011a117a885c00d221524c66c690148b5324c42d453c19fba4ebe31389e6a73f0e0427384e324e63d44115538b8d521aac5818b1b0d0a0f8c44551fb87ce47ea467c299119d4e161f888a0896724a4259537fa536284c31b8a90a6cb49cc1a5523b80ce48ea9a8c37706f2281a9a1c0cb0bd54c8e5378da315014c4653c8b1114c91a26344868711ad4c161038e610e01463607a8036a2fb1bd43cd918ca2130334198510194860d6c52c4e55948a0d6c52d4d3981a634e26eec37106f628226c2c67f1521203e2d6880e9aaf10fc21e800e9a7346ec2f54c8f872e4b925dec00d22112676428885b105628ec1bd8a2090a717942f580d10ca50b8e471891305c51a662a2801085f3019c69c426f8c4e51220edc2a50829001e38b849f04de15bc17c80070e5e1cec39a873d1caa41e426785dd0bc61a34919801710ee21ec0ed8ddd0cd70e646b541db90f621dc0ed9101157251045e441dba7962ef2003c87305f209bc2b7866f03b6127c38b887710f6001c00a84970d324f049ca88530bc646ec25d866b26ae1ce46c293ed191e086c9f984570215214e9ca93e50e2e135439b9369110e45f234cc0150ade19bc38b86f70e5a1cc439984c30d324e54a028d5727d6214c10d941523e51a6639684c3092e19bc3028699107e355a34cc60f09861ccc37b856f0e2e1a649af899ca47b2a341f08a509bcf1a945504853a6be214c6f351d38b4e2a428a6ca4d1b4e2a227d1c6311531395e3bb8a869cab1cbc39d84d49bb72aa4527883d2481365656a8833158d361e72a8a451072292a3f2c48910be120a290d39723a62aaa17cc66304df076ca2780170932125c137887710e60be4336887b0e6a1484397873b093e4e14040807f261e2ccc3eb8b8b0e7a1c5c8808baf2299148639a8499002e21ec00a8497093e130c39e852082d705ac9ac895500c602da290d2330cda1c5c290808100fe056c98787d7229a0d2c5d78863071a4d42290c66d0e2e4d644aa93a910c6395a17cc87b05f21a6ca27887704de125c0ed85211b0e1cbc24f930d0e2e3654a1d82310e2a1ef43f24d959b2a50ea599d36916662b526c3c5210d36125c24f84c30e2e50ec11892290e2a449c1c687bd278e1f966c388ae8a433e542908ddb0e7a1c5c3978017002a1f9439d930d093e4c8c9b484d522020194033820d1dea505a6edc6b90d760042290c4970932005c00a849f09863e8c290873d11823e5438b914d1ff63d9c9e58baf1bb5148639e8fa31f2a1c5c8a6838d0a420d2c42e93bb237237728e4ca7d157244b6422809ca2034f1c9b49101260a47f467b9240a20320743738fe89f471aec31d937e9f2b16643eb4e57865637769e58ddba78e506a667c67f14b52cce5688a9f290a2b2a3f2c497002e4532291ce9f290114865b3838d1ff618ec7b3834a85f31cd4137d44f03b61c5c17c887710e6148413784bd0976) (ReplayFast.packedGroup 6 0x19c266566984520e44b33cc2b1d5159965368a790e52289ab31c58f093658224c2c9851ad559862578f76acbf29c4537934714aa456c506565dabf62a02b2dca7917b22992b2cd5b31511595e5478a9f2aa22882b2aca81152255445095637ac6e292ab29c39f1725594655994a31a5d593e1ce960cac9b52340e8564b94763dc454f564989de1c32b23c8bb16e1017e02f8a60ab2b56544335645990a003ab21ce9f1151589eb189626ac832a3c2108a68ac7f16542cc870cac7b2ad49a685f0a67b222c3c0933cac770b0415e870e858f0b0c163870eac732b1c50e8a3700362a6ab0ad615155158de55296192ac958d654d87bf153158ce385880cac632ab43088ab8ac5f4ca42f8562d874a2e4ab15d60900e62cac3875629859a1f5aac3d5871541589e74f93290be22ae2b12c03900761c42b09d6131599588e274911e960f13bc58356218746089c1728272ac3f22dc5d3561d95a2528c443561b95262a6c67b8a98abd7004400795eaac33292c17d8a60ac2f1c4438682cb0fad4a5639e82270e213e5e94a8f96ac2b1efc5535613953233ac5625611948e26d450a560f99ee298ab06c86b0a3609e2b05caa515624c9c80956098e222f6c386458f8b26163c38656078e1e165c3884ca9872232a2b02c5430ae9580e2638528abf72a0cafd8a569caf3e94a3584211cad58061538210abff039c50755fd802e415aafdd14f141d57e60c3848cabef57d437d856700d151d6a3a8a5ca2bf0bec8af55f58dfe0a9c37d55f3874e3c32af8cf471651568617484392b412c764bd89bb13ee2c72af7c977136e27cc58e55ed8ae61edaaf5c03b006e1832af4ca5314d20bec5298a691442579e1ac91bcab4b03f41c995a520995796a5094e6abc70b9c1128278abc31d3cae2514d8cfe4532aefc81310120b0417955dd85f60282aedcaad1442294c5658a3b00362a7aaecc7771499575e0828cd4abab4c34445888929461ddc99f55d385ce09e2ae8c2fb08420d545c7514da29a36a454388871b4e45343bb8a4aab9f22d48d755cdab9a2a443148a10ab9b18943198a12ab9714c429785690b6957261cf8bb6a8ab0ce48189454ab8f1d4cae2c3a7176d3a6e74d8a6cab6b56d454455c39502331c52255bfab7e2d2aae0ca6d16ca289aadfc073175d56f602c82f6ab770e4476d55b9831e036a762c3911d8956de1dd860cab6b530c0b986d2808718a402155b3959a2a64aa88a1aab6334dc56253bf8d721aec00793be995310f465455af86aa0d74511553f951654fc5434cc786aa331aad6ca6114c61dbc53255ab840a1c0aad4c75310c9569e1608278989703f462544d58ae21352ad2c0730699568e01b80390699568624584850312073aacfc8bb0e9e2e92acec4171801566e531959999ee2992acbcbff01ba015aacac3a50c9d564e1d28114ab2325a4566558f887e03fc5d75587ab0e2a02ac6c7a51d55562e03280630f6d5626031820912d9561e5fd8a5aab0b1a94a4055278e92549aac1d141232e0cac10480cd00d121b61cf886cab031c0400386fc883b0f8482242d5883a0b5422f557f8b4e0b6c3f7557d9b5a1beaabdc2fb13c955e60e095778d0a1b3a844c787211155d60df86ce837b06f43694dc58c961d4c6e255738c961d3443555719506369c55c556f8e9244daab6c74b22c14e969d28a62aad7037485d556994ae2c845074efb873a3beaab3cf7514b9559654390b31431558e40895619cea202a8bfc3a50c9645fa49fc00d0022003c49f555f874e3b12aaec64f10d1556e1e582fd216624ec503551d916a1d3ca8e504ba09654daaacc56d0b69555e43f94a0aaab0bac1028bf4aaa7131c0344c058b62301293dc83d017a1a042ea4043907a010a498c833126123663e488d887b73e141ed4499893249eaaa8c6331a514efe35d93bea2231d0c88853d789e24f5aaa7c83f17214b3e1cd92ce83eb01040fa4ba387ea2e8a021c36b008505de7ee8176a4f7125c93d4b2790362c9aa48c03529211ad642286b484570e0411542e3811a0b8a4cec83f13394d9e41f9366a6c720fc9b14c41907e3102aa6c83f0001552e4169182964721245914f47a3aa3d1a859c83d21650f6641983d8a3f720dc8fd4fdb90723f6a99cc83f26714a1600b92849e9b139c7a64ca58c523292aa4c835239511de41f847695eb20fc57a4bb987662ee25f2c23117c9329e41f8ca6a7331eac9cc4df7907e37da0fac2a903e9551e4178dd6a10b20fc84251778ae645da818c8472061141641f850496d720fc5b54ef3907e3bca6a4c2311a913f0641f8fc09ab720fc6ad4b47907e2d1a57bc83f15ed54962259524a89f22e4a274adf861a2b7aaa2c38118b93b2e4258ecaa6f716549bd51a58bc64692020c2a900812fd61d08bf482f302f4340817888c3022c04684609d373a6c53f8a43217e28428e1c6a5238525661e58958a9e7106ca794ec7913a3b1c79955438ace1ed2aa0ccf7154d54fe5448b6d14fd4d3e20d934eaa7b2b1c5278a1d014228daa9dcaa9156a28745329325229d2db63b78b6caa73204c64985b2a9e753cc52355379502291485f8a12aa6b28f485f8a0aaa67063c336553188f609ea78fc2071e3d54be10393b699cf4c2c673552d84024642a95c56f0df554a64da8a3eaa4f081c1ce9190a2bf0d648af5525aa260d7c50455238186)) (q (ReplayFast.packedGroup 6 0x5b362008c43043e191c1d082f10ea221cc4bc948b212215ac34a4943929a250cb668934aef702ac1d08ee7066211e45fa45cb95562adc2e58d2eae931d2cb594c4381560e8406681cd1dcd2fae1d080452d7601a41d0804505e216c45f5852d097200e210fc21f2ef602ac59781cb008a0e840a280d10e7e5d24bc280111885087e0558045074205140618b2f03965dec10f84e500755deebbd80450e7e13a429885ab00d25df610182eb17e9087e0fc821f001d5dee1d080cd295707347a4524f81e65dfc2ea40f38b7a16ec55740ab81560e84022873f2f0a03cc66a84e92ef614c4061858d17fa2fdc08740f38e7e0e8402292e3015603cc0d881cb00f23d2427280cd0a6214bc2b4821b295601a2055c3a1008a1cfc97180ab01025df4bc1821a815701141d0873f2f0a04a409686410c8e192c66a84e90156086cbc3924f06615e1e10d873f2f0a3354274940b1916043c00a8c5d09a6123429685af117902ae39f80450156103abc2c22705ca09e2bc1c0f325ce01e2bbec1290e7e0e8402292e3025a0cc4bbe8cd501e606c403c848309ca493e12a8710881f13a42d5852c815704a4a05873f07420114971812d0c8e192c25c85710ade00dcbba80f501563174195840f0e7e183c1e483eb249e09e41138449091622f49358faca49f0bc4172924f19aa58fc336540ba816131c6f5524fa49e2b2c56a8ad70e324ce2927c521249d5e061d08c5caeff3c8c3388ac2aefb020c03f82e504f201cc241577b874201147a485310a5e07342b4821b259a01a2bbccad723522ab2bbbc1b108915dd607981cb1dcd4b9e27292e6aee73aa41148c2aaee31cc437d576f90e62302bb6c4c91ea55daeb1d880caed30e647d551b781a60e7c32491b702915d96bb386fb01060b04bb28808aecf1bec64988132ecb147c8295763854e01a2bb0c3e11ad15d7e2258837061a4cdabaeca731b662922badca551b6628f2bacc7271a895d5e9938d36aeab085438957538d7217f4b0b5751872a4582ba7c69b26d621cc5688d3715a95d363188a9aae9734dc52657498e665822ba3ca830c2a2a02b7fd6ff15555d1652b8a0f06065c9264dcaad0e2e1cbc39d930d26d25b245658c9b153d5d0e1af8a1eae83082437e4f3980223ce25c0ccd500b22e02b9fc84115695cf63999136ae7728a41bd8a0ea3171e1c8c5573986a63862b9bd5e915595c7eb8f8aa8a93f072ca4f5735936a283ab99c5bb1fdd543ea878a3eaa2354445375731955a29bc52d8aa91c2628b2b97c0112cd95cb639e8d34adfb5bf4540572b845e336c42f8348ae53126c27a5727910e2ab2b92d14915055c8e3d3880cae432ab4554847715495c7e50e9085149d5c76396870cab87570c52d571b8c6a189c5094bc381f62f0aaf5c26f18353e1653c8a7508ee29f2344c00d2bd50f6e7c2868907b55c660f08232ae2f430451e571594ba0d6c523571394ca0d6c5275711953e2db4565570f975a2952763c2071d8e4edab86c29905095c2e103839b06515c2611492c8ae0f38f44d757058e4a1c9c515570383862842b6cc2232c0d438e7b08ad32db22b1a7b0cf6121c628e2b80d6a915a65aae563871f15355aa6b5596a915395bfe54e84af15914cc6555933115495bf66c18a8eadf7135c67556f98c4e29bab55c7192d555bde1b08a86a32b25b410280688d4f1a9c8ca4ae786c22b9a960ccc325815bd61e68b1aade70d84aa356f18e5e58225c0d10d1702442ab77c02f1c755bb6242848b07da086c15481890825545e537951715593ed67da8a86add71b5c58056e994c228f449d8a24ad1f1cfcb4756e7953613e4b1e56e5a3a62aa2b71c36d1c315b8614f880cadbf16bc40651198c8e4462b6ec38f008a578ab6dc9d3200e273ab6cc721146d5b5e51d8781146d5b565638a1914664c544d88a86a44b2b7c5708a509c7f1d2c9124cd199a238fc50456d38afa20b4b38d671150d5b4639895f4965f0e8459756cf84021c02b66c47700315b2e1ad8af6911b0f244464ec3903220ac55c8a211d8629a22adc1bb0b4515562ad85550d995b2656886d715955b1e272849cad8b293c38c8a4aad87011c29656c18c1e3862b5fc6311c315af63b6876aab6f414c40644ff89ae13fcadb56bb85da080c13d56b9809604fab5bc1ff0df95ad6176827b054e2032b59c39b22c15ac692f870cad5f163c72386fb2b1657dab56d22d0af95aae3928a96ad531c6c56456a795aa1c6456556a585d6120c12b82aa8de71bcc0035317a62e2b52b51cad51b322a7ab50cb0700215a7e384849cad3b30242414e0b8396382ab4dcacf15921ddc56b56998e3e1c845155697844e4b22b4ad31d146d34966928a8ead2713942945691800e21cc3d8568f844e1c4a0e0c1c108b95a369d98710ad17126c386567589ea1c329c1cad52cea2a2a145c28b27055a2611482f6ad0f0f2c22d56859e4e28a282ad05500f15a0e1b48a06ad0319bc9e7567f83a2061cb3ec18b0bcd56f641994acab4f56f45ed95a6acf703142f451258c9246e4068839f224a19241cf8af1000e21aab3cc8331561349653e8a6908323492b3bc64517a559d650e8a651a0229e2692ca7d1a4a2a3ab39c64922cd59c650c8a6114ea452c55855a98c8a56a25aec74716b959be3b88cc8a1731ec400347d58faa42e2b36c4f52c1159ae59a90570416) (q (ReplayFast.packedGroup 6 0x21f497c80770cde4b5ca2a903114d55156423842106794b5e52b8a691ffe5c3a1fac3f5078d499e056860702be1b02080c735188e549cac48b5900fe040417992d7274e091482992668bfb1cd4b128b590e1e1c443de87d124be04045a593a70f665e2c2fe53a782ae4e9a2fec7350df613ac62395c92a4e56245ac90532bbe22d42fe94550b8117f6080863b10c217f4266806503aa06dc0b194bcaf17105c220887b2f165e3e42388aaaf170a4c45752d782021c2c119979125ad4e3e3e687350df64e3c3e887cf226e562424b84bd09820044388804b00d208cc60f8387291a5e3cbc58c79020a5e460da8baeaf1f03e4bc741c781f2071cbc7c0cd027d5e362f093fcaf17375425e864eaf1303fc0b28baf015a4d74063856f00d12cfe3de8b3eaefb39bc3f99136a8ab422c6238201064a58941219609001a13ac3e8963b2b6d090e08082430c0d3ef6387880d2c7608ca743c74f16ed38560c481a303a1381e703869b16720374a2a42938d42297a0f9c63b03e6179c2f4856f099e005424b8fbd020e06cc30241f38c7607cc34d92331672029c95680d5092e019426741f383ce18ec435835307464f1c0578e071c2a07cc5478a0f14ae0bec18d831905265dd431d886b074629fc31981e7151e258c4d186cf03763a1c2168176aeeb19d4b0cc87b15093a1e42388ac83e7079c31d886b06a60e8c81680af278e385446087d9009208d40f983e1144229a40e182fb08420c6c22f81e505a209d4489c21513c907ce2308319062a0becb0c81f31336296450581c30c66305c15884250846244c74388e29c2b38545204e07af02226e4238f7883cf5df4448889b0e7a5714bbe863b10d60e440f38b77116e5dd489c8e532ef6125c267806501aa381c34d887510e25e22a2ad455108e5e02bc4d48128e2211c5328a5714aa1efc64c577b8c1218140d9977a91371cf4bbe863b2f12132c261889b1ca65e2c10281fb00d2032459b578b911e1bf244dc9c111363bc2bc4c73d2efa44e44e0889b2b5551566af9454af0f3a8ca2d88aaa8ab5154bc0ca3d14165dfe52b90cd14a9331ea308a8b149e331c532485990b201a2bbec73d20595dee86581070bce005434884ceaeeb1d3c45a902cacf7039c424861d1bbd079e84f8b631c3a029c08081e70d823ee42cc826324891e16324967a8f071e0c3c241d3834a074ab66c20900d15a9645a97652a722284433829f04d211d4179563d802e58ce0ee902eac171bec42e88a0aaeb1e8c9784bdd91762f72aa9c6772ae9548e55286711575502e7918ac30ce22ab298bca4b20fe2aea28ec51d0095239e2e488e6a4bb1cf443351bf8e7a5dca777c3c923413b9e26285ec9c771cf4b344d81a6d23ba263ec5c30d3a211445684172ca62ebc54d80dd0c3217d263ac8391b012fd632b860f0c96192454d8aa9095e20e433892e897d729c48f28a8280ef19b463e815f00ee08b4b12454d94e2295451f8efd141912d624d84798b1e1532001c817125e16ec84b85f11c76000c25a4299aaaa554a11dc04507425e1414c860f0c8e190411d42998a6252bc272925c847702ac5f5804507425e147558059086e06c40e5813f035a06d414c8eef0452087c11d8479031e139438692c10f7a19b47df8417260222c211dc0af1abe06b40da9301082e036400a8bf50e1a135c11d88711dce31d4856c8731f7d3b9e2908aab15922adcb998ace84774c042908ee715562b5c11d8ab69dcf31d4994932508ee4c9a63ad63d2a96582a5fad3010f7a1c2c960852d18ea19b45fa4eab84f209dc175821097d75554621804507425e1475591bf086e2faa755d5551886011410f83a12f0a58a4755852d093e2fac438843704be316c575899488f3016423c80389d57310c1d080450e162cac13c843705d62faa621cbfd23c210ec5954beb85323bbc0228943043e0e84bc28449039606c40da81ad027e01e40608beb00d12fd67df88b097d7131c9ca97712bee39f42b9866d1f7e1e8214cc21f008a0e84bc28473191609e402c94af086e192c32082991179250e27284bd0a5912e60348ba91d550a6643888731f7e3a7c3d0421f808a0e84bc280ab05e24bb45fa80590396087c03182a705320a9410296a5091a52bc0d88647027e036485684b90e161454b5a44b98a5a1fe47c7421f808a02ac17883a125da2fd4111821f039601a4108847929aa139425e852d0972527c24681b1031a04fa25cc7ff2ee111e61d080c12ee9087e03280670b62084426387b32c6614b2055c3a1008a02ac621873f2f0a4b8cbbe8069043e0bc49768bf508f201640e5813f01862fac27294d488f316c420787cf0ae2203210fc21f0c8e192cb66935f18865df403480ab008a0e8439f97850972030cbba800d28163b9cbbd84e9081e4b040f2857108f209e44a183c907d60c3ca91876b262d548e4a183c9008a1cfc1d097850972030cbba800d2ef60794a05821f0c965b34323935f0fa64c5e990938d262d250e1d09523097111e623c832a89735b34621977d00d20e84022873f25c6087c325860f2efe131c25c8942aeff5b341d080450e7e4b8c10f864b0c1e37ac4a18c432efa01a4022873f25cd5b36621977d00d20e84022873f25c6087cb66977f2f02030c1ee84e5097214b2bbec73f2ef95e0e5e38010aeff100428f851519860cac24e80c307b9) (ReplayFast.packedGroup 6 0x2a14352887b1ef1037e33a863b0c923d7406f8a5d14be1a945b7887b14a9037e322863b0c1e10845fd8ab1135e25bc51790fb15261c8c45686c70d5200fc0e1811f23be142c8468e3901be12447e65661944228ec5478a6915722a7c0e1835f007e3362a69c017205d39d652f8a17150a0d7c73a5171802e225e24b9170864701dc39a8b5919c2389c45a864529a6101c19188971e66577c2b485eaa9a722d445087ab12f21ea406985eb016e419e00b84ce9ceb183c7228aaf142e2a145188f4f20cd2d8633780770e6a2d645b084ff2b9221cc6708e27116a21d4438952306a618fc6238e7511420f2487e8671142e2a144938a72a1fb2a04509892714dd39d63b68e7518e649a43de90fd14b62c4453750fd907219c45188a95157a1c8cb3049a186062682731cb6109fe389c31f860f19c20d4c03b887510e61cd4ae48b5921fa2a1c5408a851cc629fa87ed72521fa534c52d50fda8b65df44d9897314be2aec4f78a7314622a54423883906061c8c25785d117b2477c071908d0b7e086487e5791a3322982bbec1c30b3f1a8436744ff8e6a2d845ac859f1aca502c03b930d0e6a57245ac84ff141e2a1c5408a850c5216f4bbe8f871b522a22bbec4eb1a7e29fa27fc7352b9213fcb92ca0b2332285a27fc7352b923d74a058077038613fc52d82930c521b3a27fc04709fe534e8cc8aa289ff070c314919918462aec51886d50d3618a40e1859d1afe2a5401f8723095e13fc2844d65951e29a45a4d1991585167e39a8b5900ee2d84ae4887b10ee4c34a698a03130e271c5108a3b151e29a45568acb14fa5b24314835f23be211c18188290202038c2df821504322d245818a9f1d22167c6b24b61ae4a2d8443d807710ea1cd45ac8fbf2efa5e44bc9cc2314b95e4639a8b5900ee2d8443a97252efa2fec52d8a6114d2282cb29974514b15e265528969154d5df65478a0f150e2a04541965314fe5d162578aeaae4b2d8443d887528161cd45ac8fbf02225974a4dc1112616354a5b0c73516b2526cb92965316c221cc67083532efa3efc985945b2e8a5e22bc5cab110722a82bc4ca7116422952ba2d7451f7e2ee4ab3577d9416283cac3cbfb14292d8639a8b5900ee2d82a4dc0f310e6561c40c85bb29355c9603b873516b25c941cf8ce116c15cbe986949aae4b01dc39a8b590c9e389c5b0d30d16c2526ab5cc6ad202546ceb928a0e9d77295c8d98a6881e73aec0798aa0a8b73df4a2d564394ea29f43718a769f4b3e94534433d97b2503419e538f95762b0c3bb8abca5d73d3c55752d790aa175c748ca9f095e2b2a2fec4af0e464baa190c7231eed071e52f8421150901de0e3971d0e6a01dca968387002e080484587f31d223a7c43287910f7a1e9423c896d073e4fac37f8b590bfa3a7c19081812c86471634d866d1f7d3a468168e5d166917f62f083219b265e1a0e3c4d7038e1cd403b82010dfe549c642801716b221942888b35205a490c27a87cf24d1071e03b820121161e8c39a952d073e0e1c1a9896d27d6321400b8b5910c21fcc768821503c2071c4fa80d31ca5071e9f581c701a6179a0e3cb3507f63a7c0e3887b02b23efc5e683f4838f4c2c74f85fd1efa2f6452b8a6921ca282a03bc73500ee0054b5c8321183e0e1cb348e9120323b447ce84f1092e13bc118864f00961becb9781c70f653a468e280770fe64e3a190c0772efa13c403b977d092e471439a86fb0eda22d426b970f2d722d6496b85c1073e3a4443d978914d20c8455c57899b06545a748c5b91d3e3a445418a5d23322ababbec7352e3a5df48b752d7a38a1cd403b970f2d72193c00a8b591bd61bec3d987f3019a3b44119807f021e4b5a75dc0f31d755c3e25e84e51bd645bab5cd1c500ee1cd4ac489d5098601a437d8f5301a62184adbc5eb00820caa8e2c0770e6a2d64a8a8d3518ee45bc24b84e509de1bec3d991c51a72414c63992690f7a563e74f94e39f7e22a297cca151aa62a0a8e2c0770e6a34d4a8a916f09ca219463b91c49d233cac52f8aa3152a285c0798e909df32a3c33c8a8086432a7c51094e3155904067be8bd880ef1cd4a93807702025454432916f1df219141904ef9a48613d463982332c0d0c8639a96252a4e0404a8a916f10ce219444f80772b122d64327958d00d2144427485150dfe0c84639800d24d21ef474f93a703623be49f34c73ac7631ca8b7d16f2e394b5e1cf96532c9a5ae2933cfcf14e117f6538921914dd040603b87352c4a549cac48b59020201fc2fe8157274e06c407f82331d3e1c3c3de87cd050a0fd49f345fd820201fc04088b500ee1cd4b1295272b121ecc03486fb098e158c27a8f870e2208ccac7978910f9040603b87352c4a549cac48b590a9617f408087b300d21bec26393b31d1a44ae04182f28bfb1c3cb0387d10019152eb8e87cf2de1040639a9625018e019445a80772a4e1c2c0808387073e08cc0868083058e02b40ae815f0a9621f43c8876a82031c2c0638065116a549c39a958916b2309c1959141030644ac05681012a36024408682c92451040627a937b0106163c33682f310fa1e4474640778e6a589462385fd02025824006962b17b613acb1d82c72b6e1e8c3d987910f4a031c23c956300ee2184300832b030602b203bc735018e2f6c6a482152b922d642e0835324ce0374169860307ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2a147b38a72804332a443b873516b2037c670802100ee4c345a685c10542572431f94f91f9a2b2c54f8e9115a2055453e8a8f0c1e4afc6d14155938e280c35486ab0c1e1f2458181550ba509fe1e796f482ab23f45108a7d2882271c4c386570c1e02cc05c81550ba2209c2df827f077d3f366708b4d10ee1cd45ac80df004201dc986942e9ecf01dc6708021261a037c5d64ca985421a940108ce105424ca439a8b5900ee037c5a6930d24952d36150802119c2037c03b887b10f24c345a68887191b1a845614b4d8d424e3a150c0210e6a170430780df16b20a845a68a811542572462acd5314252d3639a8b5900ee037c2e08ce100420a84986860f169a2ac4b97887b25d212bc549965325f12d3639a8b5900ee037c2e08ce100424c3430795c90c7e2d3462a84af150e354c50c4c5594fe354c5084b4dab9217442e9881f0b7a02bc4568417169a3de45d78ea9224e3d446468984969b105c43d832b065a071c1f98ea919da0832150c07719c2008498680df0542594c5a68aad1d2239fa5a6c8450e6a2d6403b80df0b82183c0108ce1261a0a84b298b4d285e3e1c26b8c55175a404c5404c5594ea29b48578a6e969b037c03b8ce100424c3444583c90b82183c19580af10f234bcbc442a18e6a2d6403b80df19c217043078021261a0a845078a810bff21145a642a18e6a2d6406f8021054217bc2ff949b141517fe39a8b5900ee037c67085c10c1e00842ff85ef0c9e4c3436781c3175a28346768c5524c208a45cc8ca9087e34568e08cd499db08bc648cc2b0691315642286c7976a56745d745ff9442354c54744f98d8e2a3a150c3330bde2fecb2e40218e6a170431d8ce101be01dc5ac80211f7e4ca43528ab1150620cc5d6811790f629c2010c73516b2037c2e0860f243618ec01092f91d3e045c3674129903220cc2fa8a1901ce298208bcf791792045c43d81c6822f17fc8cc8d1480430a8401040e1908a17e2010c73516b2037c2e0921b0c7604a47df860f25f2212c39a8b5900ee037c2e08ce12436271431d81291ece3efc30784f913be268c5478a0f150e28a453f8a85007e1c8c82486cf2aa633b442180dd01c2045c1a6802118a913e639a807701be1704670921b138a18ec0948fbf0c1e211436781c3143228845088a17140e1c8c2e188330d9e17c426b84f91f0e3244a614f679f7e183c73a92f91d3e3efc2e185f109ae3a7c8ab4d158386282a2ffc5c32ad104a62e0921b0e6a01dc5ac81290bfe1ef43e787d11ece005c68a80109dcb2a3c3638a689a2b3b9431d8d6b0bbe21ec68a89549ecf271431d8ee52c4a40bc1178beb90f6255674f97868bff3b9431d89c50bfe1c3c38694d526f613d41948081065a21ec4aa85df0cd917fe31d80170e1a1c3c24b84ef0bfe1b0c77294a50bbe21ec0b5866c8bff3b9431d807f046634542ef94a48253170431d89c50e6a04a4190d68b0b1e59d2094c5c10e6a33845ac87bd10f63f3206fc0770e6a2d6433780df183e0e1c6708129243618ec1908ee50bfe2fac43d8d151ece1ef47e6c63b27ce21145418a2f21f6499c55c4f678e1e1c34117849b007134569dd935d175d2fae06f838700ee04a41908ee50bfe1cd490d8ce116b22fac615843f045e00e46b580d310fa3e1c3e6879709361dac467830f05360ca25f5cc1f0c1e0e1c8938baf045e03746b580af1a2a19d45108a3b17d62a3a68aca17150a28c45f5c3751a291bc655c8675155d17fe06f838700ee04a41908ee50e6a307c31d921b021256fc1a687cf045e592401c432181be0a8639a96688253037c1c38ce10e6a01dc1909669183e17fc09482a08bff594c60f8643070e0cb4b1e8d6a8543307c32186f105410c8606f838719c2502c43d8735183e01dc5ac977317d60c842ff86bb17ca0d325f5c7350cde037c1c38ce1281621ec5ac94bd2ee601dc33688770b1e2fac1a6822f130a005423c806726a52fae1c380770e6a2ed4b22822f0362449a5dacd6b014e2612190c3871ed63a0c8938baf045e537400a8f6681bf01dc39a8b5901be0e745bb8ce1064218ec986940b10f62fac06f839d19c21cd45bb83210c762d84a05887b26ee0c0c5ac945b2b8a2884547835f108e22ac3de8bb520550c8606f839d19c21cd45bb83210c92502c43d937716c23f3484fd3291ee93f3639a80df16ee0c843248077073a3384a05887b261a2d645f5c87729412d866678a688643037c1ce8ce100ee1cd45ac832114ae298453488330cea297c43d8a5523ca21dc7d243218e6a2d6406f839d19c20c845b08bfb2eea2a3a5b0cab90cea21ec55743218e6a2d6406f945b06410c8e9948b2086431cd41ce8ce116b20c84ac3835f17f65262190ca8316f629aa06fc66f16c20c8c39a8b5901be17041a9839f0642288451d8a8f14d2070c3638e53015e032c58bd09f153e26a63198c688d8f108486143218e6a2d6433a83211d3e1b1c7df81c711591b1e06f83210b820e7c39a8b5900ee21dc43d967128b62f244198ab30eee2faa248cbfb15090c863378b6101be19d42e0839f0e6a2d64191807718ee394c89c80cb01a6127c59b909f190a25744d484cf188e019c2b4964505e620343e68491157628c454a938f1efe20cc190449190f61aec58b40df8e6a2d643378b61064601dc30786490c761914b30863b1d3e19d431d80df1506) (ReplayFast.packedGroup 6 0x29fa427ca8116762a3c4278d44967720bc52b947915c248b441f887110ea21cc5448a6b150a44cc1818b3a909f295ca3c8ae1245a1c5c42796b3150e1c7c38c8a7f1516430c5418353008a5aec52b94a710f62a14a5ec90b066a210aa53d0c315065acc543887f28b6242c542887715121ddcb7e949ba3765222899c6d7150e1cccb594d5da3724b1c2b7913298df011482380fd1aba06a46374b2bae123f1c11491e1165606c41a6549981f62d8a9dec71f16914ec61c887492ee5485ea2d8b8ea21b1db4aa4510b805e00c458a899a857322a415c88ac9f031cf40004f05872e10042434bbf87422efa66ac61b0d9d316e3a58c0697e71bf437d82570bba15bc5f94bbd946a0e445314995861a361c1e58317132a556ca414b81950a28c449d8aba966f0c3454381f1298d2656ab28aa493230e645bf44478106111a4bec4af142124fe1c3832a926b242c52f46898d46309c467451d882e22ba1eec63b09d61cec70e822b9f72572a04bc83325950166ae48643257e473c07e82670a3a182a01aca970ede2a62008cf051549003e390947a801b07a45de8035126a00ec88581e9177a00d4008800f001a016404b83dd1f82443202cc03b221607a45de83770076442c0f48bbd006a0044007800d0a0a2f5c2be94a7127e20bc7c08990807707a45de822b012e00d40078011001a00ec02c86890f7a25f41b0885b0e2e1c4a49bc29704e91a261158689126d25f666a8011001e0164006897d069a07a45de803506a60e0c90b857c926f07a45de8097107e3354008800f00b20034458841708420d444be46898d361a943448994845707a45de8937006a08ac0f48bbd126e00d42be494d8b7a26d249bc1e9177a0044007800d105620c44a683dd2219248e0f48bbd006a248a49ac92318b507a6007800d002224d44ca86a5108a07a44544935801e00340088b81003200d401d8b3713224ef431f8643127e24dc2d393b10e2e5bc439e8935221612bc8465491838631aa9dec00f27794ec60078011001a00ec02c8710a413133437d50b7873200825c2c74f170940162578cb89f2f1cd47c34f4b8c8a2f7279cc8bb20092cde31d8b369703003c008800d00761cd47cb40358022003c0068b811e9624dc01a83932b4500d685b8f4b126e00d479c800d001e00443078b81166e26548bf8619127d42de006800f0022183c59b8995216e2fec04b4f4b801a003c008860f166e4ec24a8c83706aa482201ac035127e183c008800f001a2cdc4a840358fb22e04307800f0022003401d80351e96524442f95caa923183c7f88b809e972e044e28f4aa76318744ca4f4b801e004400689911e9618444ca4f4b8022183c006800f166d2e065de8b810c6224fa5c0cbbd001e0044006803b19aa3d2c3138b4f1321254630c8994924720ac70c822b1702025a115cc1b0e2e0d4c008800f001a00d466a80590456248c976827700322544886835b173225f2115c011001e00347e08365221a08ac4be4b818022003c0068e191b860ddc1b68b8112f93e06aba8f810f5a23fa7c0c07d00f201ec264803b006a16d4a48852d0c1e191432387170e962ef449b8cfb22152d263188c1a8cc31794330849c962f0e7401044ff9aca21eca738c0b162e359443d94e714422ab43148ee5147613fc56a88c121522d7c54f8acb1d2249aa58bca6916924ec439a85c11f022c5c2f353b194762a3c510842127612d26351873d074e21945a488c0a50317a4934c56f1ca53e06772863b10d628843378a8f169249a402383a918ee17a403b856f099e38746bf869b0b3a3e025a4cb4914d149a65348735162e2d261ce959f151e539c43d8b48962f0d4c51080af14d228ec58b80cb24d12c5e51d8353144202bc9408b59151e3b940e18b16a50329a451d8353144249a61d488bb205a219455c860f0c8a039c9408a9e9ce339c453e830314d116feab185bf24d151c607d80f72c8a00da639cc732c761f44ab0542f8c0606ccb044ed9ac7e58240d986089a7f290c5088e9b10f641fc54a49678ce23f2a0ddc6711b1242a4b9681bb152e28642d1c6a11f9506ee33888390b7a362485495cd1a7e1f648548c670ce23624ae68a1112ce269c51586a10d9e1b34aa981bb038629fc1cc8ed914b2501420b8839115a22bc40e87c50fba168c0f786e8a80b0e648938b8d277708bc5da4ed9838629fc0dc86a1108e3dd44568a6d082e3b629bdc6a11aed4d4e01080df070e398a97cd2490905458e31d839f236e03445a68145029222dc8b152bf873e366c82681a72c9949ae2d3871d2119499e1ce873d10d63b04010863b152a2afca438abd10e2492e5518ac3281638b28efc4eb1afe26242c69616a2ab4064864d0c90e21430e6108c9701f649aa7e3d1e109e208a439996072e124004b128e991f8e575a654c633195142be1c88f0ca0931c846854fcd872a50127b3ce530bd2132c34b4ebb95ce3122654c5a722a92d3632491b7224a4b1c8dc88fd8ade1a5a44dd01909e2091439789f503ba095cb3545bf8b66019c17942a180c61a5a0aac73516b201dc06f8021070e055443d8879054221fc2df938f110d16fe350896928e10a865439791157505560aa80df00ee1cd45ac950282ab00841c3873516b2037c0aa86a1150a2eb4539415590fe222c44d8eba80431cd45ac8ce105422d340108c8d0d42)) (q (ReplayFast.packedGroup 6 0x21dc819876a85ef0bdc03f95a6926f132471f41f783ee24dc5e552ef943a188c55a52678c1250bc302524b9b3a183c95c8f62a4331bf437d8209099601a27cccf991f2a1f5c2cb8604a2b7005c26195429f131efc50d4e61943a18bc5544d9dae364e6a693c73113412b66153820c934358fcb0447bb8e66458226aca1710862852133d789157500e601c8877072a1cf4435860f0b9601ec133879b261a019ca05932d0e7a1db405b80af0ec61c3426b9727261a502c6938abb24ce486455742678072172c1ca83291cc20a9c3dd40398072172c03d876d07fe39f443b930d0e7a2e5c234926107d60f241ca886b04ce18fc26a85490d42499a2a4c6a1157513569868f8911122b5454f8ac312ce2ab2133c0f31f7e22245108aad1572456c53440398b9601ec3b689a11cfa4c3401c83c907d6099c39e8b972b8a11a49308e9f10ee3efc4568889286d099e01c83c900f602ac2e589a11cfa099c26a826f15551356137941684cf099c9a18ad684cf1db4986888884c32b5455f8855155100e61ca9799018600e4910807884b72aec0a9d24b157d00e601c807b0156172c4d08e7d09e213bcbba8d9d0ec63a7c43b81530e7a4d5c12d41538faa1c3c006825502a6382a12dd2ef2f3e4d0c5554039872a00e43e9825b065100e6bcc80c300f602ac2e589a11cfa13541ca87630e1a1c5438b873d044e088c133803904c20034a5785490c1e4cc4bbc8ad92f395e8611181e2af3f4d0cbce425b8e1a096c38a579d95a62b24b268e2caf330e5419554a9886e0032977cad729525a9c56c49a180ca018c1ff80cd25de1eea2e5c9a12f3221c42e5579988020e5417888b912f22e240c5948a8b97223c2e55543a53a4dfe38694b32c2d098611382611c1600328bcd29d0e2a393c03947b5956e210c56045cb872a268420085cb045230dc9309545276e048c615826b0919172e03d917522f21ccc2908717072a2684055840118ba0ca405780c3054e07e403c87b52a8615c4439849d253a16e456c85caa2f345e42008d9ca2f310041ca887522f12686200807b072a223c9bf8c5d0652031c053879f12f24a2c43a89a122f345e4bcc848505ca0954bcdc70f2c0e1f5abccc1a7267658aa8bcc48d090e09548bc870ea6ff10041ca832b111e100403d80d7030e21c49bf8b890e663a5a9bfc401072a21c4195916101ae3a5ca468b88934321cc8ba936b040e1c5c39f937f1592299c5678ac11556268453d537fa6fe2b62bcbc67114bd11ae235857d2a962994bcac367143911ae7ac846aaf23183430384eb0ca95e2638c8abe9c9f06d472756abaa9611ae235857ca6875aac56c51758e7a5cba03dc39500fa15c42b38573268645d4200832903f201e4b63849d0bca4a7403d88532e5f22dc5cb407b872a100489e807aae4b1efc569567195762af411c8abea2eb01f42b88573268637ac1ca9175044607e40f195310ed21ec2a98c73905e209ca8bad72507d601f42b88deb0ae6159c1ca80792d8e1274b3885e509de4a7406883270c1e0124bba95312e5e1ce48ba572f8f6221dcb975531872a1cf4a988b96aeeb49cc930572faeea5bd2b92c07d0ae215cc2b3839506560ca489e80cb03f201e4b63849d2e4a179494e807b8e7a194a03cc07900f55c961ca832903f20cac065913d00fa15c46f585730ace5b1c24e85e509ae4a7430797250f625cbcb3488771f7e3a7cbc48ab115722ad404b8aaeaf133ca47a780e0ae5f01f42b88deb072a44f42b396c70ae6179419580cb065207e424e929d2e4a5cbabbec0e710855dd6b559338ae5f1ec49f288792ee621dcb7a8ecb2d575aa4b555725872a0084329407d872a3eac10d885880f701f403d800cadeb2b045338a7b156e59d63568f749d973b2c60d5671872a0cac9f780410ae217aa2b0c7cd00ce1e54406856110f21dac1879106acc308a439c9106acbb0e94321886eac9b2aac33c8ac0ac931f443e7800cac4b13a47c755a39f7e3de2acecda7148d561e50c871d140d55a655d871d14615586565871d1475529e55f8a4f257a2b527bed68f001930fe552871915512b8614b82f4909f0e14826410182022a2c4278a6b10f221d443d8a89151e2a144158eeb151d213e0808a8b107e213c547887115123df4868484f95c229fc0808a8b109e2bdc70c8a870c1e4ae422c8a8095c30404545884f185104064278a57107e2b84542887310f62a3c535882b02020854bc387bd187d2b86a538a83107e5584547887528b62b8453f8e019c02325a570ca572ac22a3c43a8a6b21a65584547887514d6213c52b883f253228a439c8ae10e1d55864278a57107e20acab08a8910f229acac38a7f0f9a040410a8ed12ad1561eab08a89294e460454155618cea5582ab4ca872acb1c7c77f5561905625a44438a870eda20acab08a7f25e22a04a538a83109e15f431790c3141d5586318956081ef311c302860701ee03ecb22929caac3213c70c555b8d423c4c15c8176aa0718d42be54f98c6215f2a53d4a710562a3c43a887328b6242c54254a7909e43b2a3cc015255944ce3d18c34967707741194ae1842a0402427ca5728f22b84916884f16762a3c43a8873259e29ac7df8f7496772b84916884f14ae51e465a8207150e20b41a9913d07922cec4868a8496772b84916884f14ae51e465a8203040e2a1c416949b277a) (q (ReplayFast.packedGroup 6 0xe1ca8a889306550bd620088b72e5e1d245bf832b287a04d410482f51e0935e643a887310e23efc28f87d9102a1e8244ec2072e7a2ea444e91088a3f004441a851f15aa35e443986a1157d35e628f8011105e2b4c41c8ac70e5e004428f883515aa20bc569887514f220546bc91ad120935e6008851f105e2b4c41e8a4f073220d456a887514f2205448248978732489a436ca6516422ad228fc011107220bc28f8ac9261a361c45a88970e9a3974bc58d7910da28626bcc839105e2b2445a951514c221ccb3d8aba912f004441c8d87261a20bc564887310ea22d444b8e6f1af2190c2a48e2716b20e6420087fd11420cac194818f24aa1a54009806704191ff620089790ffa57e41954e27902a4d826bcc011107220bc5648d87112e193c1cf8020912f004441c930d105e389c564451f8a3e225a5f9d67b1441225e008883527b220bc03b8ad68a3f0044417883d0f46225c52888b50e82147c37e886510ce5474bb39765074a452228fc011105e20f45288873116a2fcc72e851f2b9e28f4008883d1412291c30b88191fae2c8228fc7a3002220bc41e8a5114121d0437d8bf3002220f44178a51116a3974523861710e61d043d18fd70dfa1d043d188b510ca147c4098e5d148e206414f95df16e235e25f9c011107a20bc52888730e8222d43d186fd0df621944338e850ade31ec5f980170416018c34a4e85a5fa22d43a088650f461bf443a88a11d0a5a9297ec8b50e82219c43287a30df62dc45d295952ece31dc23a8c7b114145bebb29149853e0bca44bc72d002220bc43a911114f6205444b88b925f9225e3d186fd04021becac48011105e21d48888a7b2266206c9d38401114215bc6478069143e063caa2832b14ce0d4c2138a6722de225c63d914909d62ada9d3c011105e4c2643a8a7b102a4bf6546841b18ca22b2888d1330f463e8445a874110ca5624bb3976505e53ef668d8a7a8a4303342904f11882e553a290c38506550046008852115524c2440a887110e63c426fbc8151b45338606380788f5f1ebcba04cc5990e577a290c01119c22a04a039309109614848998a2d06ee3314548826f17ad33160089407198a212c290872d26121e8c37e82010df6562443984bd0972444455180791bee031c1958f8f0e2259241a293a69bef135c2758df6998b00446708a8110961484a03872d26121e8c37e820122661bec52d916f112e38047de87bd198937de6fb8aa09c03143c97e4ce18022212c29094070e5a4c243d186fd040244cc51686fb2b12206c40a88b910e6100443a88a10ade1a54647818f142655141bd8a5b112e51442668e0122922a82008caab00222aa467093d900ee4c32670caab00222aa439a88b51c4e3384be3959f16b22dc46c387a30df61bf4bb3976505de11d459d820b11421c4400b856f0a221332be3c01115522aac6708e27116a1cd4be38d870f465d9cbb286fd053e09a417957c79556004455488b52f8b39bc9a957c3a0ae219c1d4909b22aa59ac27793b296cb2c8452d428f8e522d92008c01115022aac1478aa70f7e20546d18d3714de21ec8e9c6a1154500460088aa115560a3caa04f1f882e5014a28401195560a3c5538f1f261a361c00888b722ea42a45168e7715213c7e555828f154e1cbcbe193d9155a0e64ae487711dda012454891d30f7e39dc3f68f1f14595f0e555828f154e20544398f0f154555be06e8842a06f18fc81b4e13916e3cd2147c87127b24c34a93956f10e24f64147821b261a1cbc03b8e131ffe5f0646095149c2721c49ec956f051e086c556930d00ee2aa45168a812282384c5375731902a346a804d6cd06510a3e438930d27b201dc1474c0994de346c540428f90e24c34397887127b255bc9869009041201a41478201040e21e453797310656523406397c1184e219c327929d22aa406446087d3181249cc24157c190e24c349ec820100f2081c023956f2f7f250c27285b50b1a4062147c39f051d4026438930d2f7e1e4480457bf90f229bc43893d906525cc61c383992e615ef624382f5891a0afc17a573195020ecc1ce9730af771cf4ae257b98e8e12e2ab7c87127b24c343cd872f2ade1bec51684c700ee2aa43978aad10ee21e453797b915020f4416e841b2f560d4c22d57b980ee0e64613860f1c7d5ede40a88aaaf6b16540d9800caccf08a439c9666af670e0c6159260a5430e3c95057b18c8a417abd7c215162957f643588690e9a2302a6ad6070e2240bc9d995fc9823005c00994d50e0e1bf202cc393209a473c6088058ab2b1cbcaca8b5eaf5b004c66d8f9d0b2e1f5abd5c8c110cd5ea64858ab4888f020422357a78d4222ca75ac7d31d695e9606781910bcd5e8e16e871d04955e7e324839f01a20512bcec4f32c7e48cabccc649074a21aabc4c3a516fd5de604080830889593e01096530ea630dc930822923b206c41018445219e0b34b27871282a75de435081530a915de6986825b1aee5c9e54d8e5f158d5c6e5459199157d504683f8a149a7f4c5ca088d3ea62f4c5c50c5411a0ee5044527896714915046257941120ed579e6548abeab4f29244da8a16a82f28245208ca914854e6e0c280688193032403c533185f6579a7e4c6ab1f914cb630f93389c7f2a8cb729204883f48dc24540b9a91a073a059c8350b7a18b442a85d1095602e4059841e9797) (ReplayFast.packedGroup 6 0xb8a580cb0114e229ccb3d8a0c96033a7c7df8427160228545498a2f0e4600fc0f8824f16b7373c4594b019abe3a7c9d08a171436170c7f7497d916a219400e86490c76183c433887510e609a4580897d07520ccc5ad8f1714952d6e7df883b1fe92c0643a8fe9108a45ba4bec87510e63efc4be809d14e2170c539497d813a29c445487bd16b5007645a886510ce21d44398011003a0e7c1d286430726547407f8a550d4e29aa07fce9f013902860089418803b22d4be288b510ca0074307886710e221d44398269160203fc4138b6512fa2aec5188a1701422a8a4bec353104e207c2de8aa50d423d3c1c690a128a222cc413881f0f7a3aca07fc35301fe0e346af90a1108e32ec4be945114de1a844598dcf17b125f665d8fdb143225f47344fdb80223f6c83f8a4a9fb73f6caee900514853f6e8028a2a99772aec5188a49142e577455140ffa1de3d3c65d8a951462292450b80ff01413d3e5228a8125fa28b265dc011200a3a6a580c01110ca183c4338353174a46bc8778b011426285c4be8cba9603516c8ad8b0116ca3d3c2de8a85217e29ca7a7ca8114de0f2c87e4b65949216f45224b019602292459bc947147d2c0698b88471abe1a9c1e590b316c91a9e8cc8a72803b22d4be288b510ca18fc307886710e221d44398269003a219431f8ba5235e442200ecfbf01e60d4c59b838d1d3e4d7cb2f930d003a291c5509411155d0076008801d274a17d47fe8f4f160228245098a0b140e272c84e87c10d4e109c7ed88d7233e22ca580c011160228f483f8a5aa61b2a949868ab0a6bf03cc85193a50dae2a94986ca61229e286259bcb3700224d7c986912d148d4d7e51f8a6f14e229cc50686711a852cde5208a2914d60bf459b5317950241fc542530d85fa265297ec93b14dd4a9e5078a4100362a0291dca3f14de41fc506516f948e28bc538893b1505435e513872314d93c5e53a8f17219a2a1a056c0ad00f142ce86b96370dae2a2450d90b3154d456e52b953514a9435e86b8a4aa223135cbaa51099d3e568a877d317154903fe17e8a6f0036283201bc0ff006d428651e8a61144a42840508a5a96cb0044414447594c62a248cc8abc84d31d0445a88650c1e43bc3a087a30dfa0a7c37d849f116a21cc888886704d2082c86f8017071a0e9423a88a10cde17740088c7b0c7e3efc07991090ba22d9455051098022174450950ef8f461d0445a976710c90af616582bd1015437ebb3916f0df92f8631f873b09d61f7c2cc92668933041407e8103068e08c41178d49001a01e45f0870d2e3a126491d849d246e14f410d8069291a120a5f0d0df00f20034b2487070fa616648ad8be0a1bf01e400683fb097a52ca5f2d1cf01fa39ec5f250c980fe56827fcc7432b192f062b982a70f2e1ecc3dc492186962f040d280b891f7203423d8808886328d43bb8a3280e31a946718bc90572066c218892111f643bc038429786a63f0c7e28a2306e6281c14b883f1062027443d8a26852f20fc5118831219241345188a2f107e288c41890c90c3620fc7fc8dde81eb120c86f8063052e0f1c43d8e7b11d203d40b650dfa46e0d22864c43320eb0004513497d92fa284a807ca37144e478c51a4d87a1921c325f0c6550c0920f61cd91088a3f03746ef4011907a0044417935f0a3e2f843df900e97c320f4008882f26be205463288a88ab71b3c2ad86cc907b20f45f0801110724c3428f978b19ee41d25f0c83d1b0e4c3428f80111072437c45b81bb17c1437e0088839107a2054986887514ea2a1c68d8be190e62aea5c8c87121a920f6008883d17224f645f08011107a2e449ec851f102a21c4ba549f185ba106c4f84fff8d4a291a7cec3a523592e4686f951b21be2e4495380470a3e1f646bf4b919722004441a8a211722004441a8ab926522e4497e8fff21be1d1c40a8bc91152105c3de9127175e08c47ce80ff01214bf6008861710322c82953d0df1722004441a8819102a0e741038efb1b8a3c347768a210c1e2ae495393290bea03740738fff276e11a45d752a79df6147c8a4c7d91181437e5c88011106a147c8a48ab921be240e67b8902a2934a9c0088b91106a2a7c39795c9144218b40248e850a3e1f648b48a3b0e525eac1c39148a2d30e74103973d04f60a8c8b452a780222e4441a8a9f0e5e5724510851f254e502c6468fcaa54f2e440088835153e147ca938a3b0e521cbc1cc8b91002220d454f851f0fb25724510862d1d0a205411a9149232221dc1048ad10f7e22ac20b8baf1ea20d24082954300f248dc05c84c1254d452611a95c90fb245547b8c4d71ee1437e5c88011106a2a7c28f8ec7a81632346bb4b918e5e2e426bcc0cd21bd2e468a48c1f1af25cbc9b088710a3e2054b3488731722105c5d786010e1a1ef46f68ec69723147c40a8b911d8d45266bc972f26c25724024851f0fb24bf43d7916910e645228b4c20722d145264389148a6c335e428f87d91dda45ec6bf422b845618126bfc63f0e8e35fc27582450b1a572a97ec87310e20e748a4c51f0fb220547638fd78d425202763ca85152a2af451887bf051d3a1600b951e9c4f5c0c53f4d798e5e35e41c38e2719ea147c3ec9515183e193c7639191008e0824bdc80c780ca102419580c72f7e01e2713cd79070e1cbca968e27019a030c5d480790f5e1bec26080689c4f)))) (q (q (ReplayFast.packedGroup 6 0x337c5414be1a1de282c51e836b14ad2cc65348fa5147a2bce5858a568cc71084520450f97f6291a0eac6a514b905960b287bd014e1a8c1c883a303aa2cc45f5433d90f64cda0eac1650d460e8c5f0839102d71ef45f54165814e1a8c1c883a306a621cc605873d10ca2554579816b19d60034240870f0e1a0854111825d09ca3a7c432887309fe23040b2850f101a1db443d945b067a5d6a0b2c07902ca17942f48f5325f6075443d8663088206da675c4e90e26098c29885af11812bce0538b3102d62bca598c6a30722302c4aa873d03e52bce053873d0d460e441d188731816255427f870d15e6020427a93b328f12bce9e3800d2c7e163c43d94db2751255632482e5874e1a8a053c73d05ca2ff4053416b844e40aa053c87b014e05ac43997bb1d3e00447bc94a126510b960b580a710f61ef4579964905ca25544b2c64301f62592579c16b014e0e9c43988c124b912065f08bf682d7029cb16959f10e621ec0b580a705cb0e9c8df416b96664da46c193a6816f004444340a7816e567c05340dba23a322414f821081af1c3c12e8810816f02dc053c0a710e621ec00895e4816f02dc39e83a305ca035c0b580db04f65884024800d0d761f7a06dc3a30026029c39e821100c6036c76080492f0a376400640d78746029c39e887b10e65dcc06b416b816e029c39e86b909e61f7c93a816a85cb0e8c1728ba7090211cc05b80a70e7a21ec4398e3b01ae1a8c760975302d6585c006860102ca06da0b5c873166621ec00884f30b1e4db4b40866c81af4c2c06b8a212a3a29a205bc0b702d6005c39e929d27424a54388822912b105ae43980b7014e1cf443d816b09ca193c59993d901af035ca89416b8e221c3411487bd1d3e544ca8580d7a6d2360c98c40b790e64da4053873d10f601e4b6c822316621c3c3eb82c12c5201fc05b84eb02123a64a8980d70746583206bcd5f2dfa545ca7393f72a1d02de439873d2db2088c38787d705821ef4053887b00922ccc13c96690746412c8ad934f29da3a6c9fc40a78e7a2c5c605839d014e02dcb1f97532c2e193c28d84e525c601e205bc0a7016e21cc58b873d1a6a23041ce887b02d619b492a8af3002e5dcc19593ef079215bcaa19512816f2c5c39e937b016e019406b8af282d7029c0c0816b15e72bcc03c416b8302029c39e839d162e21ec43980172ee60cac0b583c90102544c94e9616816f150c9bd40a7a656004ca8f80b7014e30dc43d8873258a33ac53b8a7514fa4ddc4b452c590e629a45b092c514c533ae99580132a3e02dc0538c37015e302c3078873162e0e746758ec12a4a54eaa8ed3292a395496213884700222c4486896512c2933ae307864f10e62ccc43d8427108e4dc43d08b110d365854306867f0ba6135c2578ceb1535547e4398b170e7a34d44609369073a21ec00883c908d24984a898ec111122ccaa89ce9f26d2544c3d0551da0ca2c8455c551380222224994532b8e7a34d458b887300ce080c995821b11813a6e4a48e9aa69f2a2c9a78a78a7c702749f191fca9f7123424281a7121d531e39787aea90f2a4c5588ab3290e2ad29d3d3a714dd531653b90d114f150f65378a0d14aa436c5385419a1a2514a675d61319d643444238a58a8230c0c5c7540794fe2a5c54c8dc914554f661c886a2a74f296cb0a8b1095e70e74579537ba6f65a2c23c53a189e21c329bdc5930fae531403f966288170634152832708154d8635286d2a6bf0e9c92e405f903a211c52c8a6500be29a20a9d40b02a54c5e9bd8a72a61b108416e83571cb54bf683f8a10a5071d249414d3f8ce21a8469f523ba366283cb418a08a36746cc1b7836b145146ce5208375144545beb9a8a80a2b7004473c8ad52e222b42884c67126f543f633886d0a1df5494a898a40a1472afc50e90a1a0fe293a707c0dd194924b643a892c92b33e543eb80811c1d24b670987492b8a00744ac87112032478410a8be1009221c48b4892d1abe428a4acc01d03ce1d24ae284eb09e22cd40f28207214213cc6ff804905ee0d4c1c8904b1abe1ef400894c712b246f451f8b11147925665058a0912b22832825d04b14dd428627581e70e9213c459a82072b8a08541148257235a21c443a8d5f21464282859d23b14e5428ebc0952513c9428600e8a5714d64294588492d8f7a2a2400e8a8b14ae211c69b97870d4258620bdc7290b4e05ec496509d908a2a0a00ec7350039401617e8fee9ffb18cc5064fdb97922aba72fc5cd002219c472f4f4f8cde1b3a78bcabb0b7a2a92759ca310b7a28b273ac06700c61a54a274e6992762a125d2c6050c125dec0d98b01a19617a24bec42710ea29d249ac5bd116b12bc3128e6684d328f48cc8a40803b22d4439887510ce21941a9801d0c7619247df8269174a46bc737945b160224d4a2d8d5f23663efc5fd8b0084d321cc45a8865003a18ec7df86490c1e219c43a884b04d20e1c1cc8e7512fa2c06bc98a8292fb53ec2e18b212332283a134c873116a219400e863b1f7e1924307886704d225f41c68e691602372e5588a611432372c55d4e699492291c51e8dcb14112c061348871116a2194307801d0c7619244398fbf10ce25f41c68e6910762c02734c82321461b5c9d24b01916a219400e863b0c9221cc433897d071a3a7c43a8d5f0c8a0d4c4388b0114ba393452f4b6593a2) (ReplayFast.packedGroup 6 0x2a6c60cc4af10e632e455f4b298e5e24cc5af955f0e5e42f4324889f2f8640e4a6a49858c961cec43741538c9221a2093d2230486299432181531872302c0259163024e22dc475ca8b2332167e4398abe824f054cae4872f15aa190c6058a37048629945548127151645141ae859f0cf22afc43d941114f1167e6ca8ad5158e167c43c95908b3f52b4563412795362aa40a98625024e190c60595c90e5e2b1c2578d9500961c5c61c839f0ba2174c41180af029211f4a24833082a7293c2cf97bb146e190c1d28c2700962dfc9e380d52482054c43d8643184e2b1c0f8824314ca0d5c17d831b015e394c8a981490ade062c34b415395362aa443d81528b3f090c321859e903b035443a92408c0713c4933459f94ca293c5458355228a0bec5c745919b4e254433788ea8777005c278915481ab20fc5698845108e2ad453280d504870e4c321904715fa090c7a886028487190c57e84f3208e06d4ad240d5908e29944228ab5107e2b4c12180d50b221cbc1a183bb087e4d3a1ddd62b2c0e58fc1dd4343a4e210ec2cf40d5908e299412183430876211455a9271107e2b4c06a872f0b3f1c444d083bb868e496a06ac83f15a6211c5328e3b070e03545549255153620745638c6729ae0f24200859f15a90d0e50e92551536211c532883f15a638ec51b803f01aa2aa43168a8b06ea0d0c0e1808300fe0eecadf459f81aa2aa440a91a1271a21dc55f4343908e29944228ab5107e2b4c71d8a37143a2a2c1ba9255153600fc12180d5155218b40e18343088a04145a5822f1c9e13c490893fc8687035443d8875157e517c2cf424381aa2aa492a8a9b143a18b44238a65108a2ad441f8ad304860d0c1c38e3b175e449c7a891d9245228dc06e8105045e01e4924803f001a02e44c29019041252cc260806909a22a2c27dc37509f513461ff84828687211455a883f15a6090c06a8aa924aa2a6c50e862d108e299440f8815149e164405d8b290e5e336c69690568487211c532883f15a60d0c1218c1f0e12449a121c343143a090c41f8ad30b221cbc2684591907e2b4c92a8a4f01aa2aa44238a651c7658e2268ca4f108e299441f8ad3184e2d7c37d838d0eda223c5458b0b15a90d0e4228ab509e20354554884714ca495441f8ad30c023a645d7929d149e3d4459488632cd658e2121c845156a13c406a884714ca495441f8ad309a24dcc7e38b3503ca090c3008e99175e59aa121c0d51552211c532883f15a620846138c1f06a646f452740d5908e29944228ab5107e2b4c31d82430e5e30642c8906324661c241a19127255a41e4032856f01aa179a1a1c845156a20fc56985912466211c5328b390c760d0c93888691daa44e444888c09dab090c41f8ad3108a2ad42c892330e12211c5328c19253a13cc59c8105001a0b140f181e50e5e2b1c38b881d102a3b522c8c243183220fc569872f158e1cf451b8717108a2ad431d884714ca495454d90010102020c2cc946909e6164469582150c12363c03c80dd068e0d1450e8633093a12fc01f9179149e35ac05c80af023a0dd4545821b269649243f2517983e242561b7824ea003090c60c883f15a61cbc39e8845156a18ec4238a6524aa40043018609020a211c5328845156a090c60c883f15a6495439e872f2002180c6c7863b158e28dc38b881d102a00341189127149e07c476a92ac8c074a743018e98a00318ec0da8073001a0b34162871522f213c430195bf03c6569494a92ac983320fc569872f158e1cf451b8845156a18ec4238a6502062ce430485950e1242548008a4f24e206d4545800d087a49d2121c845156a20fc569863b108e299493c81030c122ce42ca886b072228dc92a8a9b0726287401f838d15160d4c96292b7048602bc3198c18a58b06d4b155279908a2ad441f8ad30c76211c532979d24ce4a74117870f258a2ce493c8e98a58b211c5328845156a20fc569863b10d60e4c1c88a3724aa2a6c50e803f071a2a2c1a980dd0c6613ea94ac4cf00ce084a93ac93b14f1495641f8ad3108a2ad4911c73b09012ca6911873d1651488eae38aa924462afc33886432be60044b9352238c8657cc69fc87702c92ca6911830d1552287469f91ad15aa517c83f8abf10f62ca269fcaa9143a18a41868a8b269e446c43d8ad5157e24b47608d3ea4470c341d383a3072228745458a65237e456c554934f10f641fc55f51bfa64a308a8adc1e702d544768db864921df03448ac502bacf22ae270bc63b1d0d05ae31d902d10d60e8c4604165814e21cc39e895502ca18ec322804902d62c5c69a839d25c64da43d888c12f0a3a6c815827b1c2e0f241f594311d3e488c9938a611bca29d270bce17040601e41958b07a376034c2f08069160e16dcb02502b88f65e6c12a83289d373224239926082d7029c4aa81650c8a012431d873d02d60e8c6758229014e059431d873d0c8a2554024816b074633ac10a959f0c7643bc74d863b20560d6450d90fb19ee2872877d0d52097338c5234e9b8c763a7c74d902b94c6566452e4e9b85f60cdc58a842710f65032675d4d31d5505ae053895502ca1914024863b0e7a33aca6980db02d53766b24871282d705ac3874211ac020844033953881b71cf41c880da99d705940538955042a08a431d8873166233ac2878a4099d721cc31d8be116623a7c66fd57b141e)) (q (ReplayFast.packedGroup 6 0x54ee43c8a3900ea1ccc7e3843d2f3541b63b8906ca727318ca9a8ad314f621d456b8879159e1dc495c93e52546221c33785e5093e4e4aa92c63910ea1c5c82f93e52a49318e53d936b10f22b3c5698d3710f6318aa9aca7b10f621e4567887515ae2b4c008964d1939549643a8ad315ae21e4567877110f63ba4560551f8b4e2b528b2c83722c906ee2e681ba91634dac458538d8eae4e32a8ec0112c39236641b88d8a55b21fc95655179076392aa89d2312c9d493e2e6924e932b112c4ca550f906e0c5aa85c61d0da5038635280e0aa0b005cb8743db906a0f6a7c2d6f91f093c960088f24a687212c9a14cc781aa331aa73c3692ec1398e58b8e62a83b0074a0e4bcf80222f3a941c017250500e658b8038a9c321144a054db908a5ae28c5c83523154ef641693bca6a721147a24169962e4d4a065c8312a9901e6065807882bb057403c415782ae01e20b1c16300f1040e08180788183030403c40c5818a01e2061c0c300f103660b48078815302a403c4099813201e200ac01501b105b600a816c8027004c0b641078026041a084c0130211042e009810a821f004c08754d7944252ce51d9277153d3be677c8a84a95b2b0455591a115ad529e27386410c155286008857ca06b28745078a07206a28328fbc83f23ed440e8818a20a8f30e542684aff808a2bfaa24d549155d241e561869d157107160e28907125150c634e85a7230e1b4c33a937ea5b701c450e507794224b6c83b53f78c5a21529d4c7472f61198e3318a3ca74f00442e8537f951e070c510537b999253829b9d4a715154db641b8ee8a6bf033c324814090db21b450e4f5d9eba283c514836314ad4d365498a1116422962995c20103c54c663568a5d08422a0a971c6a114614b6e3508a16a5b329a46368ab8a073123481c8486a56f5ea455f52ada6ee479466b8a80a53b36cc94e52a98ba640f4998509ba13658b4460529d9b06291217bd60705ed3ff67fe8a6c9ea33d44690807882bf057c03c5295aa5a3384195527986a6370293aca09228628328edc011203946fe25e969288d700343e9809080332b4c00c8aa90c4e46fc52784010652206c6a2857d0e2e11ac1048207146e0dec3958365143a2a6c5328521097111ae38b8ad3158e5c043908a3701565dcc2354019a37e293c200832918ba2b4c40d8457019621c450e8635183615f438b837b146e07e4103807d00325c0426284e526fd470e1bd857ca37f0bf48b1c87514f145662b98487090a062c1518068a28b17bc9925001a5b64b6267ec0cd2a8931f667e8c7d0c8e2aa4008807115a6186c6a2857d0e2e0d4c8008a65228a02ac2008a370a420ca43908ac7041212e28a2ca4f18fa01c4569861b1f8228dc32380110afa40045328353155255ac5cc4cfd98fa191ca2f8ad50bde4d34554801100e22b4c30d9325117a38641a9900114ca17544458cd5015e0c441e481b9149e33f41988487015640e615f9248a00301c4569836506b628dc0558a4e98fb01c4569861b0bde2a6c3268c7d146e1cac8ed8a9b00e22b4c51b872b0c36299460d8ed580e22b4c415883115aa293c696c0d12a8931f603885ef0c9a31f45328c9f985a3b2263ecb7b00e22b4c30d8a79288a293c4188ad3183615f4b80835b149e2fd603d973c930b033c34785e68f0b03441cf804b236e1e144898c9f099644f4a82832c9227458c6c44785af3e0e7c3248daf034a1e14963810e91d70344a0141478d422f32093c64910d501c60938ab500e2051c30c861115362aa44e2839311d629922cfc59f10fe23040a3c071024e2ad41d286190c222a6c4e28aa880e301c42cf8127156a4c940a38aa9130a2b1c5fa8ad51182244c5754bf58b3e035445b887518f926162cf8985024e01c40a38aa900224c9452796531536035455a84af17ea34ec55f945f10f622dc63ec90514f126160938071028e4d345548011149e594c54d839f0b3e2ad461386a3158e012c2578d3b0bae517c05788b722b22076204832a828f293c1cf9653024e2ad43248955224a309c0258abf18fa327a038c59f103a112c1d288b7130a19246138955138a319c0258a3710d601c46968127264a1b3c0dc81469a5b2b543378675157e179465cc8772171051e6138ac703e2049c99280d5156a051c06e85f510464dba038c649184e2b1c4aa8a3703e227140258ad5106e03540008127264a2ad408889fb137e32e40dc807102920bec1ab8b249973127c95486ce930b167c40e88b715aa049c55a8aa915d6244c56384af2c5a2a6a489c59f116e517c093932501aa564cb73481d8b3e049c40e8ac71226261455a8abf15520044563872f118219c469d849f111e1bea4c2d76f0b3d244e54580d5024e1924613839314ca0bec6138353156a244c6ff87bd2385207618680d51076261455489552482207443a8ad491d720744758ad4930b20ec4c284af15360c3406a8b931b8a0e4c9208a6510f65c6a4c2c127156a16ec41d8a8b01aa17449928671157e21ec5b78a78903b167c43f88c08b3f049c55a8cb907263fec8f8898515522b1c54d84af0b3e2bac56a459f9972049c55a881d18fa167a40eccb926be3fec008881c9973049c5328cb9237e2a2a65cc127156a0e945a991f115522b1c65c8985153612bc56a8aeb155132e609383a516fe183c9138b53269a2aa400891f1158e) (q (ReplayFast.packedGroup 6 0x2c6626184cb15de1cd4b3496470f6625b403490df053e2184746854b1632415233bc78314de0c4c53c87352c8e29ac538866f15de037cb348a6d147e289c2f3886b015e0e4c506861d292119ce53e93032c850c4e33b83130d0619cc65c46778d0a19dc65cd5c714f926c68388a7486271e0c537831314d626c453e88b71fe60c4c535878314de26c453e88b716a62834337887114ee32fc51387d914da59947fe85a7211a127c89c8cf714e126c665f831314d61f643c18a6f0cde21fc33a8a731aea26c432483a5197217926baca270fb21e0c537866f0c8a271457785e5073229d468b849f147e1c746b349b1941a1e0c5378cbf144e1f6453696651ffa35d44d84e3390ee29ca6bac5a70cde35d265ccc27197221aa4d8c675136229ca65fc31314d61e0c53783a30e7a46b453e867514e61cf43ec915b136329c467187bf29f91b2e5388ce30f7a1c3c2a6c2150a990c4e3ec878314de0c4c536873b0d96257c513923122b6573c52a495f941a070c22587d9046a011c1ee8a710c3a1a945fd8a551e7e27141c38a3f07ba29c442286450e7621944608533099229d441d887128351b2e3c18a6f138a0d4c225839314aa516c3c18a6f12aa289c16e845f0d92308a189c78314de169c65f831312aa19244af86cb0379257e27b87d92cca57042d38a271c661db43e287bd12be276c4cf82db160629d458d872f184e37fc37e828d073e0fa60ee820a86271e0c53785a709ee1f645068ffd03860c4c39e915b26c229c2189c5a709ee1f644af89db144e59947198375007e0b740e1812123ce26c490a8313110a0fa2365c4f708961e0c5378ffd0d9618644aa8a71144e012c121891305ba2954a2d95af08bd32fe27b87d90f8632fcb3295c0997f1aa42d384f712aa28347fe8cbe8f07173433895c726ed06f635581bc85b71c6c2d382db2afe1fc43e288e30f05215e59a88570dfd584e0f29330ac1b14cc29785892ab2301ab02c6491b7958066548a6cabf359ec53855e5a8f629da703c63b2bc23a1cacf8be11c0d573e5fd8a70ab97192cbc455c790e629caadfc8310db9340e3178d02ab4b1c9477f55a184520d425e9c63f17a6011c39d84eb045556663908c1aab2325b41ff883cab1b02bc056557b845e00da8ebc6ab23ad55363998c431d9152b63908d44a84f0e3c3208c6ea7c31c646a2539394c21c6453251059cfa48627d7c0cf17521bec26584c31be356340344c638dfa486410480d30bce1a4c8dd887c8fb707ecbd047678ae21eda2d1c4bd2d8d165e03d91368933080403c42cb8e2e318c56982cb2e023d8424c8ab7272a165c5338bfd2a6a1ef48824597884e242c56088772a9912665fb92a30ecd0b2e2d1871718c62b4c2cb8a390e522a746f8849910e22b3c3df93e1153a2b4c4388acf0f7e0b2c63191050f5e12e4204806507024d2caa2952d291a338481c84bd111e5dc224cc7170b2e2b4c51c8729153a168c6f8801118c62b5c24c8877158259343ed8a671f5e2adc5d68a8d070254b49a987bd0e1a371c27484e501224b4e93990548fb72b5c0088b110fb6221a684c209098e323a24cc7170b2e2b4c51c8729153a168c6f88c63159e1efc9f08c6315a62b3c3df82cb1b462a3424c8d09171912665678ad3284a0e0427584990e210b2e9ca936b09d62fdc58f871119b60b2c0238faf1f2a585c306858d1286040a7d7c4eb0e222fdc1658cdb08d61d8c0828e4f0dfa1bec306834b064a12f40d780ac9be3004463183b314a22e549ca936b09d62fdc3888cdb0596415c25e81030c1a26847ca8b8b10e252b41eb8ad68b2f1c5c63185970e1a47843b3c7bd27c1165e2d1871718c60ecc2cb887110ee2b5cb26876722c237c23b3c3b30e2e21c456b88772c9a0d4c3b38a1f2d6637c23b3c3b30ece21dc4388ad715565bd450084eb09e24b4c528476790e22b5c43b97732a6a0e0c98194ac8b2f1c5c6318ad3159e1efc2cb84eb272a2c4453395352209165e5698acf0f7e1c5c6318597284e4f822cbcad3159e1efc63193e1046a2ff403a97730b2e5e6c1c78fae8b471c5c5698767153a5c043948a390b4655ec5fe807527265dcc2cb902f071e4ecc24d8dd30ec65e6c7d7d6291f5e0d42abdd39518c62b4c53384272af65532ac6d6b7018955ee55b887712162b02aa6d0d1159d168e5698767153a5c0463185a3284e299c5698acf0f7e2c44631542795a62a743948a392e021c5c5fe93931f8e165cb1445a390e221dc56b8ac1284e18f47dd85a3143d509e38b87291472509c43b8ac110e22b5c3ea954d0c12181c278925f035e02b403c86e114a15536aa6926d2d61553604086038c0638daa13c1fb04461bf43b481e28ecf1c5ca138acf0ece2adc5b18e1d17ee511e0d9926c8ecf509c56788770e2e318c1d985ef108a511cb7a8c070ec639f43b384c910e25b1cb848e891b8e4eac117846b01a6550e01b953b82ae02b2a23d427159e21dc56086ad108a21c456b871718c60ecc5698ac91ec24f943c091e5151a511ca9ac3892ee5509e3ab94270e2e2b4c31c905f19023874b1f961698c72b4c53d887910f62b3c5608c6329c22adaa92c38f2ee54e4e38b872900ea1c42631d53514f621e4567887515ae2b4c6319525272618e4aa1552595a6549454e97010e5254ea9c9cad314f621d456b8879159e4e4caa1d06d1539) (ReplayFast.packedGroup 6 0xbdc53781d313b6267c314891f0c7e29c49a388450d4a1b3c5e482b913d242c4353491f8e76367c7f8482387222caa365c54d14f20bdc00881d30d9629f4411854d14f229b417b910914dd208e5398877281d1b2e2a68a7914da0bdc53781d310e64c5a063c0950e5e531c1c391612f7254b402380c68d4f070c48f46738ce629ac21088470a9a1b2ca6246738ce61a9c39d8a6d05ee29bc41189590c5a184c5068e4914e1208e17b8a6f0e7629b43978a75095e1c5c2a68a79104616f457d8cb892b30bdc53786730e7629b43978a75095e00440e985d08d4f0bdc537872f14ea153453c81d3116e2bc2339c6730d4e503453882f7217629ba353c6a70ce615344ac8cbf8c7e13ac115904f008d25664ac8a750d4e19cc50682f714de074c5368cbf1ae628fa65fc54d14f20bdc53781d32e5e2bc67168a7c92b332fca938af10e1a1a9c65f83a30ce615344af80492f0a283419982f714de28fcb0986fd166a1d8c4ac4af18d4e32fc339854d12be283417b8a6f09e22cd40f2820715e132fe353854d14f219cc4af8a6d0b4e0bdc5378a0d0c520ccc51383bb2cca00fc65f8e850b9e455265fc2f7166a07943398a0d14de2bc69988a3e92bf3bb46bf83a3008d1a9e53595cf0d4e19cc2a6895f0c7e13ac115804704c62d524afc673141a29ac2a68a7903a65802353c673141a29ac199854d14f20bdc0e9886b287a18fcb0046738a9a29e40e98673147e57241cf965314e221ac536860f15dd19ce3538a7d1f3a19ca365d1991c6519ce53586a70ce629f2353c54d14f20bdc53781d3197e58b41d28a6d176e189474e454d8a9a1a9c39a82f714de2d6445d8009147e21bc5af8d4f074a0e34506933114a91a9e39a82f714de074c365864b0c7e28349a386a714d62d64a9446cb85ee29b4365864314e2257c53a854d136322ecaca495f803a29f417b974514dd153600e8a7d05ee00440e9854c8d972834536860f0d95226e44d8dfe8d971a9c53582f714de1cd45ac8a3f0176074c2e98d71093e29d487f86ff2c262952353c01d14fa0bdc00881d3089615360aa933685ef074c2a68a3f0d9629ac17b801d15e10bde53c86a705ee011c4af86cb14d628340e98d752c010bde4af872f0d9629ac35389b1003a24b45388bfb14aa48c411497090722012417b495f8d9615344af8a7d147e32fe53581d32ebd2c6634d8e1c92bf257c3658a6b03ce29c45fd8a550722257c00e8a7916321a8a4afc54d1a9e289c4af89b096331b2c53586a7141a074c322960093631b2c535854d147e074c578495f8d4e28343658a6b003a29e48f3895f14d91b2e2a68a3f0d96007445b887114f22e9c53b8a2713621a9c50686cb116e21cc539872f16e240b4afc8a548d97074c58c872f197e29e436583a31e1a27145cf860f14da3a765388aef8b4e0182365ccbf14f22c6439786a703a6011c6ba8a6d0d963ff42d3838d15dd35d6397864509925832365ccbf163229b453c85a70d4e3ff45068a27007e5994397854d0d96345e31d979d0b9e499a65fcb190e5e1a9c2a68a3f117643fc7a5959f200640b452a8e9d29aa0d4ca0697ae9633153451f8a7d0d4e29d458c8a790e6a22ec7a5959f10ce591c81690d7144e0d4c52a8d5f1d3a503419d8215220e579258cca750a9a28fc53e8781106e074c44346a78d4e0e4c121921b138a29b453c8a7103a638ba353c54d0c92074c3538b53074a22ec45b8c2714fa4f1c9ff46a78a9a28fc0e98a6b0d4e2bc66d38a7c8d4f29ac52a867390e61a9a2a6c6730a9a25464aa8783aca61e122a6c54d073229ac8bd867314aa1e0c53c801d00ee29f453a883302a91e0e50681d30fb22fec53883dd2c0115364e28ffd0a9a2714434863b14e200845368a790b4e074c030454d938a29b40108a790b4e3ff40e9854d144e302c31d89508a9b27147fe8a0d0ce62714536802114f2169c0e98783116e15343978aef973e25460308a708f0729aca2d916c8a9b29d40e9854c8ce70e1c33987830bc227140108c0b2cca289c0e88a0d093e29b453c8ffd20491e0e1c389c503a20124506867300420cac19682a50f06183c4a8873d2e5a49846448e9b219d25465368a790b4e127c513966521191e0e1c3832d06560a944e28c0b184e083400b831324d2133a0e8c387138a25543248ffb01a244fc0258145236e36bc07c847d03a119ce339864915e119ce1c389c514da008453c81d3141a19cc31d8a710d4a3f2a33bc38706922d2c0d88fa886270e1c11783128ce70e1c01081d317da309c53a85e51122153653e8d171a61103660f838706922d2c0d88fa909e24f5c9198f6d0e290c4e1a48b4b021306c408441d38f0629bc1898a7901be074c2a6863b081915360e98a55062629e400e8a7d0f0629bc06f8a3f0e6a19bc43285e7117602bc4a88a6a881b29c452a8a3f003a29f439a86490c8a28345918a6b2b3e103453b854d220d1036206854d29a910365138a3f14ea1ddc36b90d72a2d074e1898a79003a29f433a8a7301be1cd43c18a6f0cde074c31d82430ab21aec9df96491b8d074e3c18a6f062629e439a964714d6037c51f866f2cd2289c0e985eb0bca02bc30786490c8a2834a488a6c83a70c4c53c87350f0629bcb23866f01be007453e867514e659a443b840d0ce62bbca6a822f0cee130c32485e11632057c0c981d30159))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3704118870f27af3d6c43f873927ae1cd4b4d540d869a0d4c2f98f5b10fe5afcb4d854da36e153426d8d72a7ff0d1c38a4ccb9eb6370443f93ff19965a6a9ffc87f1eb637049ff8153086242d42f953ff8e7208a438953d78be649e643f93d6a27f42d4b4d4dc190fe3d6c6e0969b2c9234cc7b681050be649e4a21913f1ae630dc9ebc43102a642d293cc5f310fe3704b4d863127ca3d6cb248d331eda0414945901f086144fe2f9887f1b825a6c31896e29b833d6cb248d331eda04148db8d7309b6031c21f834b06a20e3438594430c12446c31d8b408be72bec2f98f5b09ca1cdc38687bd227e338c7b645f395f64f5c2f98af110fe37046b9927927fe3bccb4d53ff9eb6136c2a652799eb61cdc89f8f6d10fe21ec386938f0f7a4d4a6e0c87f1eb646dcb4d85f315e244fc7b6927902a637022f9cf5b0e6e336c93c85f301860e146b545f38be644fc7b6887f1ae64ffc1a5838b07265a6c2709442a7ff44fc6168f6ca7af2bec9ff93d6a803058c1e353ffa27e3db443f927902a6256443f93772d354f5e26b8afb227e3db443f927902a62bc49eb8dc12d354f5e89f8f6d0c3a3d6c43f91b71ae6136c06388450d4a3ca49a3c87b271d17ce89f8f6d10fe49e40a98f5b0e6e4d1c26b84e909ca4f5c5788dc12d3646dc6b980dd1eda21fc30e84db018e21ec9c7869d0b8617ca9ebc0f92c8a46329bbc61b1c314d1e06e913f1eda21fc93c81531eb61cdc9a380f915e21c441a288450c3a210c70c938f2d3627148bd53479eb659247c753319b4e19d49c7513f9eb61cdc2758cdb2662041489f533190fe49e4275815316c618245a0863f08b25a6a93cd27925463db293ccf5b10fe1db499683912d360e3c93c8af0a65b08a48e087371d522e640d8800d2c920afcaf1968f0a322032407ce1906a6203a98bcf5b05e21db443f880d0e2e1d4457d8631267148be35d86b90019136e7ad8735061a48bc26d94431eb622ec43f83d7279a21147b6902d168219fc6d244dba45e0bf41868f5b10fe4f3442288471eda3e9426d8735262d136e5a084db04862bc298bc87f245e0c349e688471f4a21147b6863b10d60e4c8668af0a45f3d6c43f83b30e9e4c5c7b686e1271e029c31d922f1c0d4c5e3528845262e21fc33a8165271d4c5e7ad874f106e1db44548bad0f7a510c45d91b0a4d321149e651b7870e008278bcf1715e20e948db4f1796823d6c39a8b591e2e4cfc4da8d729e2f3d6c43f881f22f63c5a8dbcf5b236e00846b9933f1b4e367c5435203a3324e3a8dbd21b1eb545ee0b4887b014e4f34063513fac924e8408150d789e213cc0829645020542ce0fc9530a0ab0e3c8ce4e938c12181407d89a09c6715ac2d94d4f9eb61ce45788cb909e221fc1a9919d1f4a5714b4d942d018602b44fc816314ea15247ba4cb989e213cca384c0395e21c5c7ad8c0301f659249d087130446525a601c87f1f4a1c5c601869b0c19300e4239156901f1cac5198ac50efa1dfc4f98977136e20fc43f86a508e61a1445688a911ae105c8cf8e931d523e92239c87f08e6054c30f86a5108a3d6c3b688ad11521ef43668cd50b3a114499693bd0e2e2a1c178880c88e7187c70c44658efe1ddcaf74153a6d20d4c6a78cb902a610c46018e332d360d947d28e7b2c9211944278b8d24520d247b6800d045e4634277870d2c4a1c5c9968afa88cb4da46a78153086238ccb4d83651f4a32e46018e7b2c920d4c3b6927308e619a457d872b08ca44f45a0862b2671119610d8465101d11ce65c8153086238ccb4d83651f4a300c93993691a9e39ecb2483530eda11a4239913d2166415439b96dea0ab2d0456d9055086142ce0a98d4f18060d4c2188e332d360d947d28cb908d244f45a080fd24e21824610860f20ab2bec39591a89ffb13142f44f9d8d6e480a7b6cab30eee2ac2719cc0306a600849b44c0382a610c465c835326d235cc1b88d9f2d352d06553877715492bee54c8777152d054e65c8d4f06a64da4b648acb14762bec529943506e25a6c8bf88bb153e054c3918b4115592bee51d835326d2300c7d2836515f5300e65c8d4f06a64da4010969b238e300c7198469227a4e22719d1c7109e4fa499c4c03a6d20d4c6a78cb900425a6c8e393e51c663a746014f3f887210ec0064e9da4e6213a719ce3326d23a7404096489d3b4da43b6866898072ae49f48c029c672a7c9b48353159600849de969a99730d4c9b48e3314762a3c1bb8369197138ce1a9936908623a747198a869d3b10c41a993690eee2a24719c37706d25a6c0108d729a9f353c2188af106ea510c6a78af108620decb4d835326d2367e45d90029ae757645254d4f86a64da451d8a2106de0dec65cca5315f70084b4d4af194361ddc50c46698e6e16bc40441ab87d62e8c1c0843317fe0d240d583c705860784b868c30835719a40d580128cd319a40d5816c93d32a9caa48abc8d971e9c97846b38ade133a353c61f14e119ce39c82f11c62203217bc6b3084a22b20e9c76d1141031e2a682f70022074c06394012b8e1a9c17b867314aa1b2c4ac8657070e42ca353c6570ce629543658959141a1cec43591ad0c7e29ac7df86a692b30e4c5c946a785ee29bc0e98d7a818f1b2c3398a550a9a0bdc53781d3012a283435380c7147e25644a68a7292b321cc353c6cb0ce6295404a8a0d0a9a) (ReplayFast.packedGroup 6 0x27443428683119505de319950f07ca067c17186a902ed1fe65b184eb0a620d143fc87129b8742a48168dc2a1af415c37f86fb03ba1fcc6ff50a18f7a1f8c4ba87149f4b3e947b6c9c1080e3db27d2cfa520772ea47f4c0d3081243627d2cfa501a2283c7f485e50e021bec10383271452582c4508a8d24ee29fc3a188c29fd33e940688a0f01a6132c2648f3300d229fc45082090f5e0ca438b835310be37ec5464fa58bce17ac30784cb09923ccc53f832b11420cbc1a98861040e2a345eb8a289edb2704104832f138208243498ba90bc61c027adcb631c3a13ac4d0c1b3134130865128a59051e295a02dc0670f5a016a491cc210c8203ec693860484d309a451e8a412b5e248c51e8a0901ce29445208e031eb5248e523826914a2288c51e8a412b5e3db43de86631412498c5218c971f4909a651e88471fd209a44918a48a007211c04e4fe980220ea45048a3d1482198c5118bfb148e18ec2e08fa5a2da293a7b6c66316593d6ea4996ac9e8f2afc85092da9e6f468455e41f7844607da798c20504e935b66b691cd28ad3cae86594d1099e17a2794c7291a813c5e414946505f6298a72bc2cd2841370e9538a7e9ae7298c8388a649a9f19e45d64ccba9d628241b18a3c845b5354665808300fe08b4b3696f1092e415a665d03b29a902ce33c80b28ab3292c5278781278e0ecc66585592eb6211c9e64ccb94a220fc9e645598486292c3c080c7293a3d1c1c6866f0cea4a7452485590c761ae49df8f3f2451300e9e38b31018e47245a0895324d2291a5a0cfe929d12cfe39e8bfc966303549204af1948242740004a779b46031a4d4cf390bf7298453185fb11761cd45d38ff3172e289452c8a3d0e4651ea2fdca61106617ec57889a914ed2bee34d9232935326a4578c87f00422cc24d4c39d147a26a452b4a7782aa0ea22fdc4310bf629dc8bf8a572ae604441cf8b0b1e5929de2fd8a61022210c452c921b074a0e9c1cf8a57144a3cb4391913494032c2c51e49a988622c2a491c09d0be51abe2e186af01ca17d244fc39b21dd10962128f30828b030c8c6814491070e3c637480f870a44f23bbc1c3135107ce3a78e172bc207ca33dc63b1bf91766062814489b7190402296dd1ac6072c8238fb9001911ce33d8f368863176443f84311f4a136c3de84732d362c442f9c87b018d176643f938f0be6510c3bb8af110fe11ccb4d8f5b11761cd42188fa50bb240b4b3d8f6c8bb321fc239969b1eb61cd45ac8d7308623e941ac82fb23aa2d0478b80bb0cf216f48de86e50bb11dde43f84732d363d6c39a938f0be6510c45d84db0f7a59749a98f6c8be721fc2188fa509b6211c59f44db90fe11ccb4d84311f4a3d6c26d88bb2886480c7ad887f08e65a6c39a85f309b622eca2184311f4a1ddc5788bfb1eda18ec435835f0386395c0b283a902aa220c22e477790fe11ccb4d85f31eb6136c21888bb28863e94423873512aa049c1cf93cd018e46649a345f390fe11ccb4d8f5b09b622ec0088b4102d2453226dc87f08623e944238f5b08e65a6c39a876d1012167426d80c70be619a48bd940b1eb621fc239969b0e6a227c6b99003074a369ca2146698c922fba2f9caf10cd217ca339c3a9200519a643f84311f4a11ccb4d90a91fe63db486d8b408be721fc57d8633240a4d1a2a6c3591401136e43f8f5b08e65a6c39a84311f4a136c6b98b59113e510c6808af088e711cca21887f08623e946e18f5b0c6a186c31386311e562bc47b68b4115f65264b2444738cd211cc31a861b0c4e18c45788f6d1682526457d447390fe3d6c33480810be610c47d28e1908e6054c1b38afb043e2bc2239c87f1eb611cc334882b08623e949de8e19183650b4407835302a60d9c7b68c031a9e1c2c85944738cd217cc2188f5b0eda21fc3bb938f08e619bc33f8b4110f6153453b8f6d0d764e8470e8afb24f219cc491866c88e721fc3bb938f1e56386433480810be621fc2188fa51eb61db40a9836705e22bc440681cb043e38c42d98afb0ad611cc987935d1eda1aec9d081b7124738144fc47779e5617cc43f8f5b0eda38640a982f121ad19a62f984311eb61db443f964919964e3c33a8f290a9a44fc49193311eda1ddc2398d7315f616bc33491c1101a4c5c23f8b3b18614cc689f89231eb617cc623513f9eb659243b685f31e5621fc665938f05d2435e40690b58b3a4812795cf5b0c3618c47b68c9715f53ca643f84311f4a332c4a3938e999717cc218887b0a9a29dc7b68ccb15f649e47ad96490e1a13cc48e800c999710c43b68f5b0be621ec2a68a771eda21fc7d284272c9220fc2758713042a332c0a98bd899975924178968f101a16bc4914a7790fe2dec7d2477790fe3e941ad93768be73d6c43f873902a61c5c4cc454d94ee1ddc53a443190fe17cc665843102a6153489f4dc1908a3caa2a6cf5b0e6a37043868f5b236e332c2a68f6d10fe21142f984d70d4a4f3430c8f29268e031a665cdc11e323d6a2a6c54d199604141a8822908620d2c2f98f5b10fe42d48db838d1ae6510c26d80c710f64cc285ac10506960d4c9eb4ccb8a9a332c2f98f5b10fe35241a8834921ae0d4c39a87392d3642d421853d790fe44fa2a6d3d7199649c443f84f3281e248c21f8dc10be613dc7ad940d045216fc2a688bea81b332c279940f124610fc082940ca81f)) (q (ReplayFast.packedGroup 6 0x276412586af0439259e3df8f892c6a18ccada450990e61f8c00382f70d420b5c85287bf024e0e4ca3742f785ae21cc3f187bf2c2a0bdc3388509156611d44ac91872c69239e26b8dc08a1321cc17b82d70f7e259a17bc8730fc6585416b90a50f7e3e24a6191f485af21cc3f187bf000e46b4b9783a521aa3e2416b907f2c290b5e00388b716e2219430791ad074a21cc3f1902d1f7e2acc2e193a4800f001c16b850905ee429445b8b5311ce3e2496d48e785ae142400382f7214a22dc5a988730fc61cecb1a872f214e1cf45b287bf11ce2acc42286ad0c4233bc1c68875081a435441d91fc99df2acc45b8b532749239e00382f7214a0b5c284872f214e18ec5b4899114c64354423883b11cd2d9616b8509000e0bdc852872f214e1cf456680d50dae2d9431d8b691322435441d8f1696cb1cecb1a80070e5e21cc3f182d70a120bdc852873d146e18cc01f90a7159a1f1c3e480d5137e22dc5a98717156a33bc1c6840d21aa07c41b782530d5e2d92677c00710e633ba17bc2f70f7e035400388730fc6417643a8d1b018d0bde39d82f7108e228c4228a631566090cad94c1996de031a17bc73d08960b5c284800710e61cec39790a70096436480f90d510760bda16bc00710e61f8c39d8819103e16f42e1961505ae2acc47390d912cf090c23a48e78c761cf44c882f790ea47f216bc00710e61f8c2de96150b86209c40f873b2c6a1cbc853873d0e2e1efc3e487c7137e25fc4fd92db146e2ad401f863b12ce43540f8836f049e094c16b90a516d22994071821711cd0b5e350863305ae0bdcaa9905c92cf001c43987e30b7a58542e18ab50d4218ec40f8875018e264448247e3957e1efc55e4509ac2a142439d800710e6211c06a88a3108a1efc5598abd1532298c12189671f111426b0a90ef21aa306439e8a350e762a648558a1b007e18b439790a7095e001c56687170f7a143428487e309ae1c54850821506c60dd41268a63214a07942008d0c98335854008872f214e1cec00387bf25b62a6c3168c18a1b32af43509658a157001c43a80c710e601c43df8abd2156346c85250ab8e7601c43df800710e62af408888b721b242aa877d61500221cbc39d873d000e0c3487788750e5e1cf49f150ef80e258e286cc1731aa141de33897269b035ba452b4cefa5b62afc55a967b14c9248654d8a9914562a5c01a885d1485218e324967f018a050242ec6d72a2d103649086b103df10ec05c41bf807e18cc2e740078e5e3604853885d28c620cc36b87b1000e4da439e873b0e2e1efc3e487c7137e25fc4fd92db153628dc01f8863156a51ec2818f7719de293c0f784af155218ec2f4840d0c6602bc53283631e26048447181bf11ad218e42e87bf1b02218c43d8a789a6351ec2818a4f03ca3b8a431c85d0f7e1cec54d85ef01aa27ec4bf89bf0f8e1cbc85394630dae1c5c9928cef126222b242ecacd1b021f0c3e2872f214e2b44419873d0e762a644fb897b13761ec4003936902e634c433793f922722acc2f286a50c32218c42e86491f1256cc852888907921b4c47b81b9051a5ef26c0c72f26d236045688ac510663dfc4434d81a8c61cbc3df8abf214e20cc6c05039957641c4524501f873e4472332c6d70dd251ec0f28d0d21a9103643983870f6205944358869000e23042f294a50d164d6c03c85e5070e21ac89286652d3e1032237c46f1dfd0eee39783ba9e8f1ef427890189e47208c268c59309a23a02777c72f0df5134631d887b018e21fc00886430c7e222c44383c90eda21dc73c8d6126d2134449f872f234a1bea76ac7711ced3a0676a863b1d022a8a76ac60f0c763bbc55488551daa3d1a777c60f0c7618fc3218eef0b4e4812777ca91142241fc42a8a431dab02bc777893e9d03164c321863f20ee183c5188abf152a1ca42d3908d10fe18ec12d849f0b2618ec008872f2af9164e43f863b203e517c76a93f90f7e3a0479144d1871a1344040810526c913461c680b909a23cfc914800c89a30e3443d80830d7213cc30691d9249213449ff85930cda060468983ff127d13461c6887b280a134439796af27a53c8e791887b018e2c446674ed58c763b5280fc63b1e46037c31f89f510f6031c74080112006333a4facf2310f6031c337873d1c76333c80f887702ca4a0c623905321a621dc0b2891d0e7a311c006922f1da24e844fa89f904aa19b440687a508f1407e43f8f2310f6031c71d8ccf084e211ca2f8ed521a24fe276ac8771e453a0631d863f0c8638ec76a867f0c763c8c71d8a2d0c7e36148db8aa90e525b9443b93f92c2a3a0276ac67f145a284c791887b018e36140088a45013a3b5443b93f9203e0354b7296150e523a0280fd0ff219a2a0276ac67f145a284c522836f10fe502c43d95109adb0e2c6b68ab51b87363c83185951e7e41326b6cc9f153601c4569861f1daa407c51b4cc78e7e3222358c40120720ca217bc2f711c6467c3584cbd987a308a089c0c705fa20dc1868a8b25b60d4c06a800122ca0e445328cc7022632f2465c32d04122ecc19542e3905620b44188a8f150e3e9452042afa11a067e285849f09ae3d4c6b685e882ef0c3484e884714ae38ec51481f10486011c91d8a0f1042207c4d1896313be1f6400e8735151e370ca868a810c7617043fc8a7f0e4600fc8bc821504a6441c1578a8902ee) (q (ReplayFast.packedGroup 6 0x33bc0238d7e9a630034694ce372a7533be95b8e9f283133a643c80c6993b0854bd14c4f8ad614aa622c7b32431300639a9106977b21dc7df4b6582f6535259fc0d111952c1ea2d968695df2eb406349e98f3639f410d8ce1284527666d880c693030e64460497f984e01dc6ac83a892f706cc865928092cf18ec6ac49058c7648cc30481b31e55229e7db80c690ab29fc8cc8a58825f13ac8ef9617025e58fca5346c796ba1b1cac988c08dcf0e7478646c796ba26e446083a3008e35d2357c5e5093e3dda09bc74709922e7c09b91528ccb22dc1cc8401090a12340d3846d039d0b0659f8c8905825a222ffc5d1093e3bba2fcc0832765156e1c6911f2c46139479f922906920d2cabd800c8a9b2aec50c967b14c1142664e8abc89a32ae45508e2d15611076558883b148d0f9e5498a151a522a0a1f2c61928610bde1ba803f0e52070c31985a70242423465480af19d1098639482f6843b0e4c093417b8dfe077482b4173874a2eda089c8c116bd038e0b992db01aa024456a88730fc6038c532811302f62ad40738dde82f705cc0488ad5000e21cc3f1817b2c2a1a848b180d500e22414b9790a282f705cc0488ad510e61f8c00386a101c6035481688b72901044e0b992db00e2001c31486330c3a585454d8ab522b6011c1ee40e3800e05cc0488ad516e621cc3f180d510ea4104063409181c658540b992db0122435405d8071000e044c0bd8a65043a21ec3f186791a862ad465f93f72c69087696d854d018d05ee071961502e64b6c04890d5017621fc06a87bd02f6376c9ec97090c1e0594130417b82260e34071961502e64b6c04890d5017621ec3f1817b0c1e21520bdc00710d5044e071961502e64b6c04890d5214a54041f08a7910f646843f1409182e61ef40488a65022637fc10a817b214a087443d91990fc5087696d8a6506be518406a965a82f71ef400381131bfe05cc04880e300e20e64a969161046601fcb1d82c90172120c1e48f24822705cc96d809114ca044c55a80e701c6585430b817b10f6210c3f1417b989e031a089c173214e038cb0a801125b601c45e996350c5a12bc0898165073a1a8c3f1859311f1044e85380e32c2a05cc0388bd32c6a12bc56686d710fe4da40088c670dcd02460038c1f012238ec268409181c60244003838702e6035403887bd156a0c4c089871304521b1a089c17301c62ad4b0a84d71b690246003887f2f821ef40038dc7070e54b460f951501c605cc038811302f6508c2348b8d020600dc048864e82f7035497d8b8d082e0d0c6008ab482271ef480c817300e23d1c272864e81c721fc0b980d525b601c400387bd022642940718ab5264a18740bd8399043a2994189976907ca40648c892190412135c37c95ed0bf217ac06e807909de4d921f2c17300e205ec0718007022642941cc821d14ca0c4c4e28049172e3a6c51b886b10fe2b343d89369214e36549378c670cca01e469883fd160e21f210ec17325b62ad430e9325000e1ef4783898082f705cc00392db01aa044c85280e3156a4c9486a817b14ca08744e288370c3a1ef41f284d70bf2370406e8abf17fe4904b84816487cb05cc56680070f7a1c4c80c8229214e319ca3d8a3682f718743de835902f5087696d861d01aa1ef41a9838d14ca05ee0738b15222217e2071c007022642940b98acd25b627ec4bf89bf173e0d4c1c6839914ca435417d80e311b1044e43f8007089605ec08990d5089621fc0b980070c762ad44608bfb2a2a2992089c44b10fe05cc003830d26e6230443d811310cd05ee460886482e7001c10e817302f65854093864910ca0b5e1d288c082f71efc00383e5156605ec43587bf043a2b4416b83e5156605cc0bd83e7146a0e941c990a528d6539a1f3c007188a43521f2c7bf05ae28d42e68173043a2b4400395c90c86090c86a8a63261a42941d294a3184e38b485342d782e6001c1d38bb702e617343df821d15a22acc0bd95f326d205944f4417b8b9a05cc3df821d0c1e192cb1a94a315dd05ce3df821d15a2107486a8f890f861f140b99615294618a48eb8da502f60f9c1f28787163905eeaa48db30be62af20b9c41d21aa3e243df821d15a225ec4dd87c505ae28d4023836f02e64da4853871d03e23c9c4fe80c707ce0f940bd8a9907ba2acc352861d0ab621ec7bf417b8f7e27dc4bd89bb0f861f1447b86ab114e228c352817a82e71efc51a87bd203235d426b963502e618cc3948f6e85af107486a8f8905ae42943df821d15a227dc4bd89bb0f861f1400383a322b6271455996350d4a277447b441d9f120b5c85287bf043a2b4400387bd073221ac307850902e6107451a9205157a05946f59019040e125c2cb8b348a13001c16b90a5073221ac30787bf043a18fc3228ab300225854a5184758d4a17fa20ecf892c6a1ca401f841c85b31ca416c87891a0910763df81732c6a001c7c482d7214a0e64435860f0f7a0bde783850a85af1efc10e80070896230416b8a3505ee4354a8a946b22d90bde3df82d7146a087420e8ad085af087422588c10f7e2b4400382352e5a435488d9615205a219c5598bfb177908763df87bd10e60b5c23a8b3f000e1efc43982d7214a0bdc2848f8908ea0ccc3f186a113ee26ec3e187c5146a011c16e837512ce0f743228ab3183e211430e90d51aea429c38e81f10b86) (ReplayFast.packedGroup 6 0x2d144fd88711406274c41b82130dca27fa109cb4513f6084c170808d011e262437e87bd0eda1fb24c4cb4513f6084c4e9887114060b8411a808d011e1bf43b6887913b6450c42287f113d61ca44c489e2968b084c4e9806f00da01ac028804d009e423caf782e104920854883424983e202340448249049a0da41b8836f0e46277c4ff89cb22fe278a109c2e1046a01bc036806b00a2013402789ad168a57bc107821303ba019c1538d0513f61f345e587129a0b21c450182e1011a023c3c0871d21961c3a478c7910ac623c25a2c235135a274c1708b451a0a23c44fd4d0593a608d44d68b4510e2280c170808d011e34144ff8eef02f61db438787bd0fd92d160f286f910e2280c170856313f634144ff808f10ee27bc5a28353184e183c9025007908e450a5a2c879168a276a682c8370dcb0dc436e45638f9a21dc3b5856320663e1a289c9d306e2401a170c8710dca013c028806b00da01bc02682e12bde1c5c0468a030a2627fc39a873b13f634144f1451386ee0dec1b889df1396274c28986310c4e186c4f189e712eb4b844f546e5846a42ac4ff873b13c6012c372897521b22d3631286330c32279c4e58b4d13d5436630789910c4a18cc4f3901f139525d611a82e10e2e5b6a372c717011a02244ba90ab13fe1cec39a89fb009e0144035806d00de013417095ef0e2e3f8c4f1808d0112023c87b850b0dca135c38a90cb8f7a1faa855c04f00a201ac036806f009a0b8428295ee968f13c438a8605288e18222a0c9e701a2272a170c7310e5e27fc38b82e113a60dc45a389e30c6227fa170c72f13fe1cc44f182e10c621502170c72f13fe0dec17089ca8a832f5c4ff42e1a1561cbc4ff835306ee0d944ef89d722fa39ec8658707045e08c4170800d065a0cac10483eb04360a0e14185410ed5432e38a926d06990b86383822f0462030c00685470ed621e418782e100ce4d2a855c73113c61cbc38b84d713fe18c4044808f0a15428e5618dc1157142861ca8c3091fb0e9c068913d237244942f497a511f934163c08d04970b05a4460972c84230e8c45d82f10e9e2e14737827b03ba084284dd36b071208a4a984b059386260c58250418e8a46c27f5c4cb2a713e26b1f92c49e1b0e8c7864f7f8e7246c27b7c6451db51a7e2f185dd119516862d0869f0d993d1e70e8b630366041a627c639258e13642f48f53008e01e403484e3189d3d167b692129e6f22848898f2b81a62ea25ddc4c91eda17ac0698ba917762282792c36d1dfd3c7e914925106952f165188a49178a29ca78bc0c50bd13c1e152818d00d12fae2ad88c12152156c5f5873b2f812fae5f5940b0ab615b40088d6527ea21e477cd369285225a4a8e4beb8ab6230439d90a92f822fac751c87701c5376e6ed88a89bff21e40714d1181aa22a22adc73b0ab534361cc88b72b961994362c4010d620ca405c807f2491156e1cc8d7d0d8a15b42ad4b3d9e7e50122adc39910d6192c307972f1afa004459e87bd0e1a1c3c28885151a22156c33588771d3e02bc7df940b10f222b40638f1f084e34bc52e4b3d977a2cf2362c0e30ada5cbc1cc962d172e011c362887b018e343434d8b1103aa0c4ca02926f176a3cfc2348181169613a41948f6925820be43364d0d81c62cf645488af1d3e2c3e20b94048d8b15b49b480112816221c78b456d8a4637fc1cc8eed161e045436280e30ada563a587c7471bfe148c1cc952d1dda0454362909b01c621ec063856d22aa135c74f8b0f1b6a28b45099451167a296a587cb0f14b915b63a383992322082468697710ab615b43db4dff822a1b1484d804700223a8c43d8dff018e02748e48b31108a291c94f8ab29d470454362909b008e37fc7df812f13d23fac08a86c52136011c6ff8f1701c627a49a9925515661dc4a2449e981c6538a362c6c50a4627a408a87470022120443c91c88d8b148c36289e98e8e0e64a968c271d464554272851113d25dc2751c747073246441048c271a1a5dc42ad85152ab21f4c80c4d0d8e8e0e64a9684c7097a086c0348ce1127d1b162918747002258b42408879018e02744228fed148e28bc3628a1492bf02746744523822a148c46090368a47257c2918115002234340718f0710f63a8c78b8ef9149e291c52494e114993c5e5618ad5157253845684ef99e2e3be47a28abe9df33c9477c94f09e4b3c9455394e115453c961f092a51e6d3c5e5508a831fa62aba751c84524aa42747518ab89e0f038c06391c916622bc46d188451d47291c9528ab29a1b21dc2918115002221e406391c916622bc420d8d0d014200046a78a489a1b211452394e7145d148e4af8047022a1d1cbe08d0d01c6148c43d8dff018e3a7c75145239a1a257c02385231bff1d1c8ef4523822a1d1cbe08e9f1a1a038c2918ddb91564c640e345239a1a04543a397c10a4534363a381152f82257c0238d7f10ee33a474f8fbf1d4133be263853292bf426c08ac875022904be5548aa71fda34da08accef0e8e00440638871022a04bc45b8b71013a257c74f412f802233bc0638871022a011c04e88451afe0044a798af0822b027404a87471d3e04bc08a4cef90e61d1c43a88710f5e5ee42048ddb1a1a1bf4194839928b6223c432863f19dd376e3a387af2f720194a8d80472f7e21d43a387af10e20804bdc84092a363384a11893f28b6)))) (q (q (ReplayFast.packedGroup 6 0x273400389cf0156278c4ba835306662c5410d803b14064ccc38f89f713e6081c41e403b85e222e4628848d267607340e585b3007625e493f4b15939a0ccc00389cf0156278c4ba82f106a601944fb93331406100445c87a9090a1234a45933b039615ac93f803a93ef001c4e787170e3e27cc3d99136939b001c4e780ab13c601bc036806b00a201340278eaf277a57ba4d4d01d1025262600389cf0e3255344f947eb90e227da289c401269111860088efe849b19248318d9b035259fa124c3872321084e2618f44801f12ec2f24007809e0144035806d00de013400795ef000e27fc3908513001e001c4ff804f00a201ac036806f009a57bc390882d1dfe0ddc81989de800f013c028806b00da01bc026800f2bde001c0f282131fc61c7439189fb13c6007450182491cba3fcc4f58b4513cd092600e8a03117626244ef8b7913a5084e027806f00a201b4026806b04262c7400795ef011a023c12487170e6a27ec071876f0fd509261a9804f00a201ac036806f009a003caf7824d0e3a08fc4fd82490042274a126c00703ca0234044824d042a0d4c435860f001e08d4044808f0e22581c26b850b13c627145c989cb06de0d8c1ba89d313ae2cf44ef400f8426003c4f189a913fe11844fd80e30e524042230c9a913fe118403b89d306a60da48f888bb13bd118600e8a0304a201dc4e9801d140635644ef83e108c126a600789e30e56013c037805100da01340358213163a26a44fd87bf202126a600789e30e56001c0f28fe30e5a001c1a9837106ca0ddc1bd89d313ae277c4e58209040239ec6479649190e1e9438688fb0df60cac24b80c2801f08d4003800f139a2c543988f8f0e2259243e88b3b169a27ac4d4800f046a001c4e68b150e621c447c796490fa22cec5a689eb171627fa66cd4cf04152e2e35293c0969b022c047810517162c7c5a7979113de279c34d90fc962b1cc480c8d33090227aa4e6c1e5046a27344ff93a90ad927364fd87310e4e02340448711042a0932007c23509d2003c4fd8b150ada27344ff4b15801e27ec109808d011e23fc3b68b151afe27fa58ac00f13f613a44e6c00703ca1c9c04680891fc609341a9836506ee08544eb89df1e7e0d22007c4eb13d613943988007046a003c4ff8077275234cc387817b03ba1be470096e10415003e00784eb13d626a695c860f0501003e27589eb09ae279c0078a030c2a20fc43996b913dd003e0038ff909ca2d344e98209040201a4670845906a60ddc19583ff13bd001e027806f00a201b4026806b04262c744e689d3000e27fc4d48a03001e2c544f94b4d86e2116258ac00713fe27344e98371106226a450186dd13f61cb437f8b150e56278c264845913cd2c5600389ff139a274c1b889a91332280a4d4c9cd13a6001c4ff846513f60dc4027806f00a201b4026806b1fc257bc0f887211fc5119641886e4800f001c501801d13f6084c5a64007842627344e9804f00de0144036804d00d62c74044808b08ca2de44ef800713522c5439a88bb2cba40b485489cb13ce573472c4b15842602340478fb69353084c4f589a90e6a42aa4d4c21313a6013c037805100da01340358b1d08ca2de44ef89eb168a279c003808d011e5e644e5861d162a3edc044808b19b226a258ac9eb13a6084c5bc89df168a279cbcc89cb000e08d437f84c929aa0854855964713ae039c4248b14a157013c037805100da01340358b1d19ee27ea7dbc9fb1aff038c3f6400784262de44ef835306ae0dbc4eb89cb048627ac5a289e72f32486c0038ce2968b18445a24b7987c20da4230446580de01b40358051009a1db45bc8464939b27344ff8213169a27ec00e898914052d36027806f00a201b4026806b163a1f64071808d011e1fb4808876d0ede1c5c37e89f2939b013c028806b00da01bc0268d7f2bde2d34501882b139a56626bfcb4d14062734907973923212d366bf89cd009e01bc028806d009a01ac5a68cf32bdd35fe1a98377065210044ef4b4d90b615f45eb87270022278caba89fa939b27341bb8b4c939b27344ba89df1afe03449d74d7f909601bc036806b00a20134027924b16d657ba2a0c62b0c6e15025a6c97513bd2736425808d139a1c5c39387210e5627ec4f989e32496464437e8ff9072e0e143d18d9313be275c5018fb713b527364cc8a03065e0f24200846113bd0b862188886842721c450182e104262d344e68d7f13fe20ac819cc1b12eb189c31886350c36279c4f18975139535fe1cc886b04a3183c7ee82510d4a164c4f549cd939a40cc4ff49cd969a0b84438821314061c9c390872b13f627cc4f187911ff24604ba08c8f13d627344e54b4d90e2280c4ef8b4d13fe20ac1bb8d7f13e61b744fd87911dfe1cac4f1918125e227ac42089e69aff2d344ff8b6b13bd2d36438821314060234037806d00d60144026808f009e26244fd9033169a4384af74b4d90e2280c109898913f6277c11a8d7f13c6012c5a689e7203e272c654867510ee27ba5a6c23510e2280c1098d7f0096278c5a68b449aff26246bf503390e2280c109898913f608d438e872913e6278c6bfd6531396011c6bf89eb0c3a4ea4682c9e7168b19fc128498980de01b40358051009a013c0aa8077106657ba109c87114060234037806d00d60144026808f009e2d144fd82132bde1e0438e87f08427) (ReplayFast.packedGroup 6 0x1a1e6a389be8c6f21d44cf411d805a00bc1038471298232d44d380af131e18dc08e458d86b6266a2a0cda7132d14a687982051381136e1b8824e88bf1cc42758bf70a521634933428194b6185452e42658ce22a82128d5a7154508e611497b283df4f7c549862b1541023e3a891b0811b2afc00e8ac08117558c2c48810811336cc063406f818e01b658881d5115101ae99e888680a34194b13404f8dfe125c59a404d8b722ae44838a69155a2124809403b90661a1c7ec4007800e273c01d89ff0e7a0134501804f13a609445bb404f807627fc00389cf009e275c9ec804d04a2280a027c04d1406001c4e7803b13fe013c4ef83a304a21a8a027c04d1406022c21083551819013601d89ff003a022400389cf0e7a46b4027804d13cd013e4ef8007139e00ec4ff873d12aa456c4e289eb00922fec16089d6809b001c4e7803b13fe0224351860f0116023c11c8007139e00ec4ff86a30c1e00744fd806f00da01ac028804d009e24b476095ef13c612bc38d90f68113001c4e7803b13fe0234045835307460e444ef828113ad00ee027805100d601b4037804d011257bc416803b03de375c4f341ef809e0144035806d00de013404495ef03de1c7c4f1882d131227ac27587170c723a4c9e884da83df013c028806b00da01bc02680892bde20b413240898112117c4fd803b000e273cb9e89d3106207bcad289e283df001c4e780892e7a274c47f89e703de42144e541ef800e273c044973d13a620c43f58974811300ec04489d3106215f422f89fb0a821c944f1860f03de272c3f589eb0c2a24023f5c4eb1245150604489d31062099601d8efe83df001c4e7874b0c1e18bc82f89e68113212c00389cf0112277c1ca81ef09b609944f180ab2495099600389cf040e150419641ef800e273c04489df072a081c008882b065a3cac5014089811208540f789d7007620fc1328e7313b5099600389cf04ca279c39996b31ab6272a132c007139e09942b88dea84cb001c4e78207196a272c22f89fb0112364c8cb80d304ca2ea437f8a03099220ac4f186371945117e4418007139e1d1422f88b9140620ac4e6898913ce27ac4d492b513c5117e01d845f140620ac4c489eb113a1ecc4e689e70fd627be31c976c939b00ec22c489d800e273c178845f140620ac4e6898913d61d140448c9323620af4409953917b62274917909324ca27ba44ecc611786317c4e5821b0c6a22724e6c007139e1d1401d87a5102616c43f5d4f913c5117e00389cf0e8a1e8c8488c870112001c4e782f1192646c45ed90912a7225c43f58c5f2126262463089ea8503108422f4089800e273c045808f01121a944c48011105620c4416950b1406274c4f989cb040e03444fb40898502278c318803b000e273c044808b13d62734008882b106220b450189d313e6081c7b692d1139648444fbcf6d0bd6132c799832e939b0a044f189a98c62136a4c4c61b09b50a0600389cf16aa27ac30d828092eb27ac01d857d1082183c480d2b913cd220e4ef81ef13ae00ec21093ca8fd7001c4e78011106220b44e989f30e962bb20f7c7eb000e273c0f7860f0c6a18c430d89cb13c6220c4f541ef83de227644e89d28fd707bc4e988310fd6136a44ec83109b51fae00389cf0c3618c431389eb13c6279c9e880fd230a2d3c83185951e7d136e01d857c83df07bc01d885b0e2e001c4e7838303de00ec2be882d22c227ca238c3832ad907be9e881ef0c3627aa0f7c60f000e273c1c189750c6211c201dc007139e0d4c01d89df06f20d844e589d703de183c30d863113d611c663789e283df022c04781ef04734d844f541ef8076277c1b689d306c2275c1bc89cb000e273c11491ce80770d4c00389cf00de01b40358051009a013c01d89fb0472280c0f7847109b6275c1ad836713a6272c44e954b2bdd136e00389cf1312306c418882d13a627cc254c2070a2511c600389cf0c1e18d430d89750c62272c4f589d313c60d6c02289d71ac603f48238afd039612a42ca800c847300ec4fd8353000e273c11c89d306e60d6c4e589d713124ccc307861b0c62189c4f589e313ce03f46258afd008a138c2ec4239800e273c01d89fb12ea11dc4f9820706a64ccc38b919083df00ec4fd835303de274c200832904721faa0f7c1ef000e273c1b9835b1396275c4d48fdd0c1e186c31889eb13c603f48c2847115fd07be01d89fb06a601bc036806b00a2013402781ef13ae0d6c4e9840110e22c741948239800e273c037806d00d60144026804f03ca081c11c95ee83df0d4c26d89cb06e6274c200848503de123226dc08b011e26a426d89eb0c361b4a26dc03b13f6136c83190470022190490e89e289b70d4c8268007139e03f4254922f1e2227ba01dc03b13a60dcc4e5835b13ae240450184db13531a8443989ee920300ec4e9835b13ae0dcc4e5883106a626a4352890113d6279c6f0867f195e276a4d4c03b13a60dcc4e5835b13ae136e7ee8007139e18c426d875113c5136e00389cf0c3618c44f584db13c5240634d86a5120100ee00389cf05e20d4c01d89cb06ce275c11497750e7232248e08048807725d400389cf05e20d4c01d89d7139a280c2899545080233f445c8c51040603444bc8f3f191e00442d689a8939b001c4e780ab13c625d44e6806513ee4cca4e6c007139e25d403e8d048077)) (q (ReplayFast.packedGroup 6 0xb439584da91ab163439686fb0bc617744eb88d5134d275e08e89a30b1a128c4e183531196265c1b88373132626ee4eb898e91ab128c4e186310c6e38644e348838946270c318872d2b1208144cb899306e2235231bc11d1346163431b888311fe26ec4df89df9172275439689712a72228417789c09377128c4e186370b1a220c47f89ab934e18c43928df492eb16344d787312569220e25189c30c6e1e8c4df8799137620fc4398f0f136518de4db811d1346163425189c30c6e220c4c9837b06e20d944c789971a5a266a441c4a3138620b441f88831356263c48f89df132e0d6c4cd905512ea26ba4efc58d023a268c9679445047221cc4d7899f133659d44d949ab8946270c1b38373133608e44cb4637936e128c4e1883f0c6e265c4d5910a923f128c4e1861b123d26ae25189c3135618d430d8631131e26bc58f89a69357128c4e1882d135641244c949ab8946270c416811d1346220ca9a46378946270c016802f1356263c31a8e41023a268c25189c3107e00c4017954513360cec1818636935704744d1840108ae163208ec4a3138604744cd8031005e10848fb491f935e18c434389a6823b128c4e189ab135e04743188635134e2c7c4c7411d823a264c016802f123e13ec4c7491f8946270c4d589af023a264c1bb8b1f123d26ae25189c3107e186c4ba491f97ae269a46ac4a317ae270a08ec8d50e6604744c7838f20aa45844d78997094613844e1411d91aa128c4e18379123e188c2c684a3138630cc08e8996923f128c4e18379135e2cac1c189971062540a46ac4a3138626dc48f89a70e3e20b446a8c371e4a265a46ac4a31386247c4d3871f105a26ac46a898e9357128c4e180fd1313314c4d7491f8946270c41682290e7e4a8c48f84e91312263c1c78c2b1e3d26264d784a313860de46df491f8e7e2be22c6c4a3138600444d5858d131e18bc48f8d1f1345247e4c4899313be26dc399891e93bf277c4df89ab0946270c2c6898f0c5e278e008918293bf26ac25189c30b1a263c31789891326004439c891f136e42142be93bd132e0d9c4d3899b04524704bba49db87122caa48fc9ab0946270c2c6898f0c5e26244c98011210a15f44cb835322c116364c489931356128c4e1858d137e36444d38687123d16364c489931356004425189c30e7216344d3862b0afa306c1a9871f136e275c4d1836d22c2265a4ebc7390946270c4e5899b06b6265c4e9c2072b21272e39c82291e32310c95096488b1b26244c987391356128c4e18687008a26bc42089cb134602ac1788997191616324e5c7390946270c1b68361132e266c1148c372dba470492849899356128c4e189890e2e1cac3908727134e26dc4df89cb2a8d273e73d89cdac9249324e5c4a313860dec1b88377131e265c4d189a99ff2562464749899356128c4e197070946270c4c4836506f60dc41bb899b131e265c4d18be5109e3c444d949899356004425189c30c4e342a44ec4a3243a270a441c4a313861ce439f89bf243a269a343c73f09d6190474944a39106268c34389a70946265c1cc89c5131226aa251c4a3135e1a944228883134600cc44e8df913552626251891f935e1a9442280331bf1227625189af0d0e269c39d80311fe63d2c3229799116e247c4c78efd1335220e34389a7094626bc018802f1106266c424889d131e594c4cb82fb06aa0cea4bac02f0066474244ec02d005e070c1af861d023d220e44189ab08961a1c4d384a3135e00b40178611113a265cb298387131e13ec4c98b8510ea544a44ec88313561a1c4d3802f194a25644c748838d0e269c39d84a3135e00b40179231043a264c4c7861d09f51a1e25189af0c3200bc01980e08a831cbcb5944a3805a00cc2a089b7113a42a44d38975131e128c4c987230d0e220c4d546879312268c4ba898f0946264c1ba889d2152269c2a089b70e4600c4016863b17de1a1a251c98912ea263c44e90a9134e00b4017972d0e7a38ec4cb902d17c2128c4d54989913a2e9c44e90a9134e15044db802d0066264c39189890c1e18ec7ea89aa9313227485489a70a8226dc3918975131e2fa44cb836f205125d644e90a9134e15044db82430c8636244cd899722ce264c1ab87232051227644e897510e626ca4bac989113a22dc4d18975131e090c8cc899a92eb227435088b713460074aa889be913b15044db889d0c76271c4d5867f106638b44df88bb02aa268c88d8996913b15044db89c7106622744df88bb02aa268c4cb92bd136625d469f899292eb15044db89750e46262691189a692eb22ec4d18541136e20cc0aa8997006200b4979489d8fb222744c9904f118122763ec89c7113a268c48089a712ea26cc43b8541136e1e0473b89ba92eb150404b89b692031cecb168cbe913b1f6422588c0910718b47ea45418a82220c1c689a30486263c41189930e5e12044d3802d005e18cc27d4883933615041a98883132e211c88548838a820e644d18353006200bca2a4541806200bc2a089b310f6267c4418e231335220e441899700ee15044d98c271e4621cc4e348838e5e2e7c2a089b310f626ac43989c70cfe27622a0cc270e5e2edc4c78b9f135600443078eed134e150433885bd20fe17444cb849f00ee37ac4df8729132515063978b9f1dda26ac3388c270c1e37d44df801d1b3e00844e385411345) (q (ReplayFast.packedGroup 6 0x5ba0abc46309e613c4265815705351da671b93fa88c713cc100923f058a0cbc4fb846306a601fc0d881b508860f049c086070536183c31e93eb0bd61da43ed932b045e0eba3b4d3eb00c613ac26b82870ed25cf484586fd0e2e592c4cc8af9143d2c0e03c85e1058a06c40da8606858b003403982c526550a6e0348209065e364c4fb829b05524864ac08705179621f257cca8d14720dd427984f1082e034c2f386010386055c1008bdf065d055e056818302ae0cbc37b962a95db08048914ae197f62a1a56ecc231505280e363856c93ff59ec509498f931e2a4a0e0c3df038127ee46288d693e72b1c00e8aca93d7238c46b4007800e2c1216dc0071fbd00b6016800705b509fe003827e93cf00b4aad49d7805a001c7e440b3805a001c0594003805a001c00143db800e0f6a4e3c0072ddd0b7e00382de9263001c0168930808700b400380429387001c016938a937f00b48b549bb805a001c8cf45c9805a17224dbc0071f2523de016800711ed26ce016907c935f001c84149ab800e00b480a475f805a1d7a15bc02d000e0ada002c02d0009232601688c8919b00b446648c5805a23124d3c02d000e2c0a471c007005a238a40bc02d000e205a46fc00711bd0156003805491b7001c46d49a3800e2c6a46bc00711ad2366003802d11b1267e14f953893371a9454149978986057c90c49939eea031a4c7cbfb14fd2626ab88a4692eb292c5438da71595248e9568886923f5a648348a328dd71c8c37545038a0624465658aad2d923a443764109869a04241a4410182022a3246acac315962a7c5108aad0b7a3a443168e668fc74c4c53d44db8cde366222fc8412acd054e52d8a6f23a63dd2092c7a10d421f8a091d1a325f500be09184db0c8202ac01792e102a6049410d88d5098e117a46ac3c90022430c77f801104ce24348e3489d839603ec0a14125913a136c320860911aa136c0a989110c8203ec3608fb9024a448246ac89d11aa136a488c71709b64b84008802f1dfd054e26d86411222054c5844911a186136a46ac6410c09227627584da82a7048c26d92e102a61a6c43d84eb12463dd47c2412390e6100426d864125c20e5c44e88b91cea0cac64787a90b6222842b781231e0a49fc4888133836a32b2091c641039604cc091852b0c0e139c360489d913a100426d80ab072e3174194812311aa020c27394a71676519a46ac89d072e317409181cb09b6190436084eb0c15227605584db080219041cb88750652227446a807f195a49240da848291ab19043608b08913b020c99d92f889b700bc2fb84da9107030c19542bb85762b8231bd4cd156917de068864708ae16367fe821a8a0f212c2be850515b9136e4258adb2941128e51787271569064e008819308ff28bc36e8ab4832700444208eff145a1c9c5544153805e064c534882b1dfe02ac51287170e42054a0c9c401005e115caa38a5a805f11fc22b802f06ca296c3138011032511fe0178365079210041fe8a69105611fca4d890d14bd11fe0178365080229a441583c916c2222a0c9cd452b321c5c0a9c72714c226a4532403189060f249c6402f815600bc5168627006100ce7ba8a26806300c41cb832b015e02ac019802f145a047443b88731476054c6c1411d945a00445188eb31a4500ce0558031005e0e5c194832b040208240618c8f145a46a438b8c87128604e48df4031805e02ac2008a3b079228b40089150805f02ac1cb864701a2115c62e83c9043628ec262882b22e617b2016c4a3138604744d1802d006211fc017899b06ca0d9c4c980ab131d00be2c6847f032600c41a9802d0946270c31b89c7105604744d1802f131e0dec4c9807b2a9a4cb44db9183137d00be23f858d032600b425189c3023a268c41f802f00664b84475880f135e0a94a4d89b30b8617da23fc03106a600b408e89a30946270c4cb837106b6264c4cd873f04524a1a0c9c4a31386064c30d89ae83271634018802d023a268c25189c30c6a263c970891f163e3f0a018c0311326128c4e18637138e20ac2be8635123e263a018c193005a128c4e18637138e20ac39089b721da25d2016c4a3138618dc4e3882b023a268c2c689a7005a136c4cb807b13261cac23f84a31386269c016811d1346163426d899700f6264c3958031137e18dc4e3882b06a60dec1b2898f133623ac7d58bc125a2262226dc507006226fc08e89a309b6264c17887390946270c41f88830092322c8854883806226fc25189c3134e141c0c9871f136e04744d184db132620fc4e5910a8a0f00c44df811d1346136c4c984a313860d6c944899a89b7269c25189c30c6e271c415872b06e211fe3188d0a8327128c4e186371332271a018c4a31356270a016c4a3138618dc4e3882b134e22744df802d134e26dc25193bd138500b64d384a3138600b4019872d21161bec24f86310062592426d81930b3a141a0c9c4a3138618c42c6872d0df6130c84589d5023a268c4cf8809101a220c178847f00d24a541054031934e128c4e1863111aa163439686fb0986422c4ea811d1346267c26d8031132e064c90c403183ca04744d1858d09b600c44c9820500d2064e0e48192933f16344ea8637138e04744d184a3138620fc10d83ed132e267c9d58e19186626ea26dc1e503f608044c98031132d064e0648157032500c625189c30062) (ReplayFast.packedGroup 6 0x1bd43a58b7901a20cbc02085ec96f3288431a899c963b417c008479f80b620ac271882d15960044264884b26f21bcc32b860f0c72191c483879f1d8611c451d899d0e4e2b542f580d30f6523fe1038a3a8f3f1bcc32b805b1056004431c89071572191c271866f0bbe01043cf882b26fe33523cfc05b10964de48da8ec289c720ac02d8011105a23fc5654499947a198c5c7405b8f3e20c442585350022016c30d863109324d5c7b28a431eda4b4224cc0110c1e20c426490eb0bd227047b694c92926291c27180c480b71e7c37988310a6a004458e8499148e016c5bc889111b9138e271901a96f31bcc35088310a6a1bcc3cf8b1d0932410c41885350de61e7c58e84991716016c52388150eae2e4445c8b78972320c4521879f1096230c5c88bc317ae288a5e1c79f002227548458745188e1bec10281fb00d2247426180c91a612e464258353244a2cac7e24b8b90622c7429a86f30f3e126440a87990f461a845bc405b963a14d4379879f093221c402d87a30d4220c440a8b79ae96293a02dc6f30a6a1e7c58e8499106200444388a4d102a016c450869113821a845bc88a90e5a43525bcc8310022205460386fd053e54e469b8a4e80b720c458e85350de61e7c24c8a470022016c26589710d422de202dc01100b625c41fc8b8b13820a943804b8b802225f62f5840b0e01016e00880650d2244542ba85eb0bca18f437d91cd21d2016c3a285b71f0616243064499802212644be851780223db45c544998022195c4ae85170992132c2618b9109322f0a092c657102a1a8409288a8978700447b692d1112625744258fa5118644cc9a8884b0022216c38b92190dfa034c94a8201075e34a45e0cc472c92371c0064b91802221d440a8fbf14e22e445b78fa4972300444ae8517098622e45e08ab4963b1e7c379884b0a6a004440c88150bde1a742f884d720362c745c8895d0a2e13242658bc30933112c45c8499178201f4660835317ae28da5e1c84b1722224c438801112ba21d47d288c322662f0c1a9913d26a12f0e425801110b61c5c63186fd0ca608044078d8692bb00447b6895c978300447b6849912ba0d4c1ca851710b61324b824b9180223db45dd885309963ccc5c5c95d11411266008840118ba12641944b1d8de61a744188b1d17222cf640a88a8963b1e7c59e801117162c744b888b911424bc44e082ef0e5a54e258ec79f0de61a7459e8819102a17c426b88311482004443a8a3f08365c7458e87bd1d5a288cbc791e114792e2e4ea801096f320c440a83f91fe92d163928a42967b20c43cf87a3149e1e6452694e10de52c76425933510b64784912497d9e66132c3d6851692bb2ea47f480108f3f20b43cf86f30cae15245bc479f963a20b4008879f129e1bcc32b854913821a4479982ef117221d422b8a7529f60e04830479f929e1bcc32b8011167a2d1458e879f0f5225e406985e723e64fbc2f5863912b91e7e4168549105a253c5638011102a25f4530954501a61e7a4bec815115a20b44be4b1d90ea2c725bcc82d102a21c4843479f8f3e56c25a2c6f30cae20b47f38875105a2cf44a78b4514ea20544568f75265e55145304b45905a253c008881501a61e7c4bc908692bb2574153801704192cf641686f310e22b144a788750cae20542a48b1d0802228445c906a963b1bcc4168a75102a346c54349978c8e17b2379c6f310e6265c3798831105a14d45248abb163a145e0088f6d0bd6034c90c870104120804193806900f222842ba901b100a145c2c485b6963b1bcc4188a49132e00444168abb0992132c54a8f33163a01a490c82090e2e27dc19480d106a637ec50b4b1d905a2aec3798011106229247b684cb1e66132454a80d3163a179c19582070c1e0d4c5eb8a30932f1bcc418882d002221cc5248abb1eda40ea3b0c6f90bd51bce4158ac30a6a2cf4379882b105a2b2c43b8ad110964de4008881b165a518c3b087b30f4a034c69c86f91b260cbc53e83c907711bce008882b105a2b2c42593790de646ec10495808de72d1459e884b002220ac4168acb26f2205433688772b022b4410086f30df61cb4a3188aa8de71bcc4cb4b45967a1a6c40a88ac967b212c415882d15964de40088b3d168a21eca20943707023eac5bc868b237608249a54b798022560490c82090de61cb439880691f0615d25a2c87b082e0044a20943707023eacac08b8d0412344c8dd866c967b2cf4415882d159621dc568884b26f22d143d9946313d92d362b886f926952d165a28010967b212c415882d15964de40088b3d168b01940698d3910f61be48f99440967b1a6c425882b105a2b2c9bc87b3082e21eca20943707022e34689866d008222f48ac455390ea29ca25bc553096d2c0e0718b02963b034c4fb4b1b8f7a5c2258ac7a50e052c260fc90a08c4728643118ab0960b2b3c526835b14c50eae0a1814104c60eaa581d725159d1a665f28381171a0d2491481051a9208bc917860502061a64b50832b26b21784a9991a295f338dc0564463aa8635221e2c77f0efa235a162c187019e0eb4bde429b9f8628e4a658a6682af13cc278815700f2034c5818201058a1bfc380807f0e1239f499583c32961055e27984f108c61da4b15872f0e66055c08194970c02232c2f483af09961bdc8f9415789e2118c3b480ad078a055c2f581850cce))))) (q (q (q (ReplayFast.packedGroup 6 0x442cb871700b60c9454e8a390e522b4c271937d2b1208f44ea80690096299c37c87911a724b1c5678ac1156e14ec29c80e914f65114ac1835328fe001a074c01126fa4b1c55b80d10bd6062c53380e908322de454640e9a6fa0044068881b102a001c1a9823f027e037419f40079036205419b8339042e086407480eb000d08f654e8a3900221ca456989d526fa0344533881b102a364c1968a7b06a60e5c546841907a20cdc11e89bc8b2f016c1928a6709c64df438b8011143e165c51c8b15153a1ca456989d52b1201a406985f9065a47cc1d745f9a6fa00444ea958900d2034c1008bef09861be42fc85e70ca6311c6c385b31a521a7e92f96492ed517e6008820117de130c37c89d52b1201a4069869f030a0ebc05685f9188e38dc6c385b324be5924174880c97df00444ea958900d2034c5ef85eb030a194c63b8d870c0202b258ac05b0e2e004440c8b1d0c72183c55b931b1641165e271832526fa081c02d8a1f14ce1c5c0088deb0b2e132c5468b15156e2fbc3338d93229629ea5f7c32500b60b2a58ad37d0e2e0b2c0088deb0986132cb9e82070cce2474ac4896d0f22311c6c98287001a1f6c69446678022034c4b644fd89962c52192c3252a4e138c19286670022373441b8717103220545208a0903862f9430786450c76290c5238fff0da613f42f84be5802220dc520886b215e0d4c51e8bfb148e32f470146678022373441b871710320e8c7868b9f0c1e09d45048667147a26064c08a468ccf0e8cbb9432589c620dc38b80110cce183c322863b0c920c945d98bc317ca338c5ed8a2e97cb00441cc80e31f5644125edca930e522ad25d9c81916b2591c5238a09147a26067ff8b20864b199c271883700b60c944c080771481260600888370c1e18ec324881500ee28247ff81c316de031c43d8bf114910c96008863b0c8a20dc38b8bc3118254541928a29144a2fec51743258e2e0044322863b106e2f0c46095150bf20c94453ca7f0e522a2a2fcc0110df61bf42618201205e361c2fc8b3a864b1c5c00888c1106e19145e195150c762054453832501c621e443b95a2914f00443248717106e19145e188c12a2a3d7426585e10df2364c453872927050c9600888c110ce5454324863b0c8a183c40c86ff2bea0c942f59177237621e47df9383051e4d32453c01114562a6c52c8a7f05ba10844538d9301a64414581978e914f229c53f46678e2e21ac43284e3106e2ecc33389811785199e2718837176601dc008871710ca22ec5ed84c3099621ac52081ff0cce5c743878579109a01a43bbc0110bce1a3c0c28a49233228f411788fe83ff219445d8a411486288c00884c3099621ac1a986f321160094b24877703ba07fca6a80690886033c35f897e8eef02bc00880c50eee28225edc71710d621945ed90d717bf00447a98c4497b71c5c00886ff17860c942f44bc39446290c3948a4e97671c5c58e44e380b62b5c00884e3278e2b2c5d98645153e1c8c38d8a3b162e36525d9d3c70e2e307c435839f073213fa271c05b15ae1c5c00884e31b9a2ecc9ec8f0d09fd0a8e1518f30976700446e68a210c1e18ecb348a6906472ae440c83228aff088ca6944e389c61c5c0088819147615fc30786450c76192454f94d50e5205ec56a84c30bc22ecc9948bc3045e4b625e1c54b22aa4ff401b90ff2a860d2c3d9886121bd2ece008863b1572183c40c881509ae58ba2bfc4e314a61c5c008881516be309c2bf8d5913aa4ea454790d709861bd4333971d0e1e08542bc884d176608bc5728a6897672a3c00885e704162e0c8dd8185191a2d5c47fc345015921360319723053e25b2333c01116be435c26193a913aa309c3f987d12c921f34845884d205e077459d820b068a179c03180ad0cce1a5a426c9ad0022394c221884d041638dc0318b390d761a5a426c0112d6e01a45d991bb030a0f1c43e46f580222d7c86b84c327522a7c4ea8d59184e28ec52986f321160094b2486f529aa110c42696b700d21afc06783a8909b004497d80c506a225fa37ac0af002207740628a2126fe18cc6354025a1165c7438781dd04164bec14f97231d1a009430346f396be00443d987f3019e0324387822f12fd15fe51d801115aa1ca495c8a9e89c71c5c008807715aa09d451d8729153e191458e4275840e302c1ce92571bd5016e0088815109620ac416805b26f22b2c2718a9f0afe1c5c426872b0e4a28ec56a8207172227548458a690f6601ec0698a8f1962364c197804914fa0f2420c845b05a209d410a8e708aff016c41586f514421bcc53484e3153e18c41b3885a8aef15fc2bb850a8deb20ac02d86f314d220b4565884b26f2004406886f506a60d9447f832c8deb016c41584e318922a7a379c05b1056138c54f8631105a2b2c42593790de6004437a8a8f17b60344a608bc297b72a3c31891029787316451d48cb81a20e1431e88ca97231d1492346f590964de4415882d159600441c08fab171627544259379105620b4565801107023eac5c586f5099617ac33794c10cae52cc51092c7120e5a8a5c5d6cd26951bd6008882b105a2b2c265882b105a2b2c42593790cae1bd4757930510f91bd6415884b26f21bd40084b7980c6019400885e9191e194a3cfc0410bd51bd606894d689c7138c415882d00b62b2c00884c910964de43cf8b1d0e2e) (ReplayFast.packedGroup 6 0x170439a8ca48b03004431d8609120a25ec302424d804a004431d897e804b09342c080110e82314426184cb0c76307c8578bc1188e041422186bf24ce181c74c870b035e02b4379802498a300443a0902d0c76307c85790d68b0300441268581071a1282497ca21106e2822494ca9f106e290a2c0c581002218ec089824c8b0321d4063801d10e2038c008863b16d221cc2c088151bee2a247878a84902f01544944581803a21d4063887300b62054698424d802218ec003805b102a160443f801d10e221cc43a81e716d2038c063804b049a205c5f688912272127c6989407125e4b8c82c492f8b4e0a3c7bd8a0e902f312c68f8d05051e31422c0cde11b322a7c6ca80070b024da46cd4581802218ec9e38b4b01fa288471d951f0bde21e443b80c7191a35fc6ca8007102a2cf4214817d0b02205c4978e389b334f1c0088de10c762d2c07e88331b3228626cdc0e3199136666ca8833152e001c6cd88771b313786008863b278e1cd460f4b4b8c0e2d2c5d78609036a36aa6dfca61106629a26cdc8330a923d5c7e54d99952e41b45624d3f903220dc5048d3f148d35fe51d88331465259e4b380109ac720cc50c4d059a0a2a1a6a3c0c7265e106c6824d3f9ffe2692698ca8b1a36023209bc1e7003a35d409b80468a531d2c349852893df1d2c46e89ef0a532ea42944d2da332299a150c0670541348e3108e649a3f2a5c41d8a429a0b20ec5204cfd949a20ec5624cd583f20ad2660c39b259932f603c85e6995f07443c24cad90662a5c5438a3314320bdc008432590660c945304ca5873e0e6460f82f309fd320646095151dc931de5618837149131be041807f2cd92f965f284fe98c328ec41b8a2298b32b5441b8a4e98a3293c41d89f2989728cc41d8a22988b40b40f38b9f116e0ea25fbca4910762aea5f7ca61107628f2287c50f14812de61d48b9e963b016c5fd8ab69343004410d84cb0dfe267e19385ea843317ac265821a800f016c4d08219000e267c3d182ca933f016c003821913422c7416587170022301c37e86fb09962de44cf89c096f3268402d80070e2e086458e86fb10ea00442658873158222844b88b7915192c76003887516392de602d89a12e6229ea58ec05b134229ec003881510e60b2c56088b91a362a324d0c011000e26840f38b15803a20544f4c87110e627a2570c0e31151143e2878a3c934300440038717003a20544d08b73116e21c481680e310ea01ba4d0c011000e007410c89a1008e35d44de88a694ef031c20d90cd206926f600e887101c6205443a8a76914f229c51449a18022001c38b801d102a08744d088712b0926860038219002200744de89a100e22a0c51481370e5229fa4dec0710e2e08745128a5d0e5204dc52c49a1800e00742108815047f21c407188aa826f04dc6ba4219800e016c10c945d003a268438b801118ce191443288b71f6a08fc40a887320ba2aea4d0c0110e2e08fc0f3841d134225542bf804901b62984b0f8ae09343004432295bb2b52298445b8ae0847f004400e883b149e1c6c38e8a4314461914add81e7209e28f420e8bfb14810866003805b043208fc5468219102a21cc43a8fbd1581138e0689390847f001c10c805b047e21cc56080110432100455b86570d5a138c7b08ad310db115c3daca1f002222e42008ab710323d0c5908a672a8a0e0406985cb92f222844e082ef29f5138e008821909c62adc38b80ab143e3d0c11c87b501ce299a160c4010581138e2008ac92e022a7445c872314720b0603e807b0d22228211fc05b000e08645648717002208fc56982c1153a1c8c51c84e3261210042e582f100fa53d4450459784fe269a271c00700b61c5c45c8c65151a08e46118a6685831c5c7ad8010847f004410c871719025aa470e89a116c5086638b8011003a08640f395c917a6319a10cc7172e5e004400e8219047e19143248c6700920e74271871b15162ad45fd82c114c9138e53f8a9317f60b0452c423f84321c5cb97801d103221ac5bb8c1f073e3ed4271823f2b0e4b6a271ca2f0e3a2ad211fc23f228a1874436423f8e3a2fec512421995621c5cb978a8710ea031c40a91dc800f1c5c00884e31066001c9f293c70432298411f839d16ee2e7c093860f2056286423dc81920dd0c96570902a847f4f1c9f2823f04320bce4198a61103620cc0088399150e2b8455883530c7610845c7423f8e2e004443586450042319a10cd3e5278e1c5c0088c1f0c8a08648db8c668433004438b8c1f0c8a08740249515070e2c5c74d82c0800f138c38b832526fa001c92384e3064a4df4003871700b614d451c8219153a1ca4569801113aa562403480d3047e130c0f1908b0402550c5e0966d2c92020cb8e92431d1a2024179847b2369078e00884c313aa562403480d30df21e4447593eb1b26179c3298bc100fe550c143822f03c508fe00889d52b1201a40698bdf0dfe1bec2f58201008214843298bc12a8608f6278901a8433016c19284e326fa1c5c008821901a6301c3d982ca8433016c192801109c61c5c58e8647143e18e498d860f0992001c2f586fb042f19bc02d937d008246d46a98a8c800f138c192937d0e2e00442cb80eb000e191c58e40eb81a25482003c05b064a2a74271937d0022165c38b8a390e522b4c4ea9589000e323c45f80e9abbe54e489585b2800f)) (q (ReplayFast.packedGroup 6 0x85e64b8e1d16c61cdc3e7942e8243016c0128121151a1034a2e8011042e100422b8ad31172078c29a82c109261a444e0889505de54e4a7d8381096e13ec5d285df23e607f426f44fb8af21c149cc44df893a137ca6787692586592438a44df921e3b3457c44b780221a442ee90791749124e20088b90022513c45087a912f2034c8f985eb20ce0832206c21700b60094569812109262a3210bc05b004a04845468ad3004a4f949bc805b15ae00444ea872d00fa086cac4845700d2034c8f991b50bf1078e02d802502422a345698011042e103425b937913aa1cb403e821b2b12115c03491ff03c512de02d802502422a3410b840d15a6124e008847d8f46277a23dc4010a2d1036012805b156e2b4c9f28873011a1ab402d802528ba00449f2840110d9085e012805b156e04845468ad30022085c9f2945d10e6023420084570d5a1ed210bc05b004a2adc0908a8d15a6004440c95750e86132460386cb1ff24de482f87b3191e183c69c8a1f2636085ca4a41e380b600949f2937915ae00444ea872d0bf2199c8f9412180b60094569840d14f621d49f281210e5a112c012805b156e11ec43a93e526f2004445f81e301d62c745338385167e560c3d290de83c7009402d9589156e112c008865317f62f7c53384cb1722078c074447b804a21d49f2937910f600443a184c9180e3fe482f86ff0f66450410b8647040e034ca1c4121804a21d49f280110242009402d887b158221d456b8fbb27ca4de423d802500b621ec6968ac088f7016c01286a10022232c50f8f631aa5103620d840c842f016c0128ac10d3a4f949bc8ad700221d0c2648c0720be1ecc307864701a6287c10b85ea82431d0c95a40f183860dd427d80f10241103602d802515a6205423e805b004a103423d8a3888fb346c560447b804a016c439873915ae4de49f296b322c2287c1a9910e881b009402d80112e622b044398ad726f24f94396958923763f3c50f91b90c7a4d12012c47d081a0094438847b003a21cc07188151bda2a1223ec9bd081911ee0088645116e3fc2206c0250e7600949118011004a4ea49e3864510d60e641cf8c1f064a13fa126c741176504a652c8a111a0229fa012c025102a04a423d91b713d2093439781291c76012c23d8025187a0e1c008840d0c923fec407901f08fa36ba206c72f205618648db89051c7635fc1c380070a6a00441898be51ad601e433b87091a7a1272126c1291c7611ec8db8387004a004410e8c1f2a2a0c4c12688c11f561034234834b01ba021c249866b243201044d044938c1e14d40088819102a177c4d091c50bea40aa206c3131c7646dc1c385350022508c9a485e100f2127433b84ef04624d94939800d24920694241426b803a0e1c28988b70cca09ac206447b849a11ec0948025000e24bc49493c70e5e59a463094d502f6127c24987bd2032135c25b88371a46291a25bc0071a462ae2249c49326522cf2249c837209511ee0948011043a093439793c6849b009458a4129804a004440a8129049a0074438887301c6376c191c8b716a509360948011049a192447e8784849b0934379412982520c8c23d8dbf0de6124c03b8a6489271a94008881519ee298c3978879220a031cbb48b6f14ad11ee00e88712b350c8e09486a510320c8c4d28a10864704a435288190c3211ec1918c6c88f71a9440a801d10e221d40718db9018d04a6012881514ba04a423d824c8253009440a8129157211ee00e887110e62ad45598fbf1a6d04a60128a5d142a21fc094902b1506549c2108a2f00ee45b455a4323804a04a44c7832317f6283a191c61908f504a6012824d216e04a4a938833004a0c8c50a8a93156a28bc31985a7007e001c00885cd211a142c2bb8493096e249449584de8647338c5bd8ce901c504a6419881517ca40ac9938a970c4204a2126c24d125e24a40128581157218841914581849a24bc4948025103220dc5238621130109369e3872f004a004440d88150c9257ccbcc812729aa0d4c10a824d106e198c19b424da78e004439786492be60094a6a82152f32049c1a9881b102a590419b4025849a170437a8581004a24a4630892f007e4f1c62c80110c76001c397979d24ce135c319893c8de729a441b8a3c804b16042e0824d004a00444388875188a038c063872f16222fba2c0c0110c761604379887110ea25743978c628de7160412680110c76044c2c08011073212822c0c6f50b82093401280110c76160426b86f3132235fc5f2897b187b2a7c4198a9692f7001c482897a97cb358c510497b807e18cc28549679eea30f481849058b4e3652379c011120a2e6c012824d102a1bcc46049058732004412686f50b82009431d89051b2a32b427f4905804a09341cc887101c621d440a97868deb004431d8c0b049a00440f393c70e9205aa2e0c0110c7617040f38dcd11fa4f1a2e0c24d00e2009400887850b824f1c6258d1f10e24e74071828f1a09170600885c1074a12822e0c025049a20542e086f390e221d407197868b83004424cc63b022509360128011049a578402587850932004400e93c70e825e64af0863b01ee311c37a942f1ca605040c591468933093400e8011004a57843c293c70e822edc1a9863b2f32206c41b8498849b007401280110c76259c1268e170e9e2f949e3424d803a004431d824d278e) (q (ReplayFast.packedGroup 6 0x18fc76084eb0c1208ac30281b304c61b042cc9244837b16445428581109602342488aa30a1219f43408119157625cc0de802d8d521aac01641bd8b222a1439e8581037a571450b81c309222a8c312884b16fa02320dec491154618944258581011a169c08c8abb0b222a14284867d0d0225cc55781bd0d6a00b22c8c581109602342488aa302322aec1d191ad10e21d4c55e894915291606248940b0a1112463a485810e7a2e9c71d84908b0304442c08a49073a59dc0248591162e1cf49308e9b19120afcb44459182221604524839d0e0a1cf45cf8aaf25d61cf43198ce30f7a03843864581823204441868e3b14be1cf42c08aaf0dce2a141d189c500923b7c67545818a1219bc0f3863b1ca62b0c05793d90d46297c1a983a3241a2a12284c73d0b222a8c28495a9152a160455f9673142e219c1d186c68b03164455185090e9e567c8d78491a05a124452f45098cd62924284801d1176160456145098b222a8c2848ac303ce22dc5578fbf150a38ac3a4c955142d142608c866b17ee1422382c84b152a391476d466b8b222a8c1ce866b0c761a8a335d72d0b222a8c1ce866b0e9e22ec7438127150a3efc3078d53142d19ae3358aae8deb21145b7466b957e164455196771c5e2a522c8c591142e046455d88391b8a2a5431284af2f764ba22c8c591149219ac5618875109602341ce86a322ea2a146548a950c7e544c55786e797f6297a363cca9150919ae2c88a4902322aec41c8b17096d170605d811915762a141b583e11072175441392fe8b2302ec08c8abb0b2235c454a45918ea6164456185c1074646b22e0ca8509ee046455d823512e6010a2c8cd43155e3b041d185819b4a0f84542450982322aec25bcdbb157d0bae2168fe482330bac25b8119150a22dc2c0940b002222ec55f8ac310f21422175c4b702322a142c885c10cd600e61cc8eed117622dc3a482072b8a012413d82eb1bd644dc01c87668cd712dc08c8a850cd61aa42c08591073217047768a9511762afc2d380c7116e0044561897314621ca47d989d68cd7160455184b702322a142c883990b823bb454a88b7281622ec6bb8abe8b8312dc08c8a850b0222ec5578fbf108a17042ad87471c1a081c10d88a91d72038a2e0c4b702322a147df88b70b02502c55188bb157e35dc54a4591818e12dc08c8a85116e1604a058ac31b6229222c0c72f096e046454288b711761b1c54a8abf2f32285c319858110c218ec557859104ea54b467b8abd220a0ffc069893f25d64554070c4d701c1164625b8119150a22ec2c0863b155e3efc55f85c10cd61644063466b908a22a45bd87bd2e12297a2e0c4b702322a1445b8c771176160431d8aaf108a2afc5e2859199ee19aa2c0c4b702322a1445b88bb0d8e2a545618f0d10d628c41cc838d18ee297c4238bc510f2160209cd5f50df614cc09c8c870f6d04e637d85330a5e1e6c80b4137840e1b9c2e08049027232c208cc44b096e04dc561859102321bd455f87410e0a01dc52490d7093e1da452f821d04862a8c5758aae8ed3211c29a88ab042a1ef47684705882e071c1c9821d176e2a8c1a5956b155d1bd609b844b229212da29ac8471f1504662c881371586112c25b88c10e821bd403b8a4921ae14d426181190a971d049d48077211626b4012887d0a96016c117979d1782355c35f454b80ee422c4d6820b054a0a7c2a5843f2801152e3a0854b17823a3237ac44b096e04dc4608ac31546446c0b48a488b231644a938a488b831d248b445918b222a8c09b911b158516463a4859107222e7c5578bc9082e3aa22c8cdcd026e2b0c29a8275149114d650b8a5f164616445574137909602342258535125a28c433385c1125a007409b85228ccf00743314535803a14d4331c87101c514d6557884529c512462488aae896f199c29a8a85096e2fec55744b78a6a2a143338421108e212c331808d10e212da331c5350e5e40b45518011206e2a543318a17150a2b0ca05911b14920554af346638a6a198a365c8751789199e52f86cb1492199c5618a5f1d8a14d4542884b011a28c437a9081018d1bd6333869d90ea2b0a333ca5f1d8a199c34e8e8116bd1a7652f869d0d970e1c8f8469d94be3b143338aaf108a2afc29a8a8510fe292463b8bc5254a19ae43c8abc83db07b446b46679d8a1d04a8a8a490e82219429a8a8516161db486f466396be190c5944621a2da28c22fcd40b111517061478a948b032af455f80e30e5259ba29ac72f23e22dc41d28a5f142e14d45ae903715462abc7df914e8a6b3cd43978b9716e247c41d28a1714be292429a902d155e15de76f94d48a6b3cd43978b9716e247c41a983a51492297c17d8a17154656541dd8b3503ca46f228bcf7514bd137e0718b10896f434455e4493831e207223ec83121aa2f44264873120ae3d1c9a98a46881b55d423e405bac661bf2012c72d11e1001e02d8025000e2b3c43c8a7b081a2a3443b97311581103602d8025000e2b3c43b8ac110f229ec350944d004a016c0038acf10ee2b04350887110f24f949bc8535002220541c08fab220a39f45c5806703c62f341a441e3861e1c1c3b54121a39a17aa003c12100b60094a12802500b6078c54e8121000e10348368ad6881b0484012805b102a319469b41e38022048440a8e1d0f7e2f9a090c05b004a004456981e30242) (ReplayFast.packedGroup 6 0x35e103873d16ee45a437f8525026d02d605a80bd13f501b606b899b10fe230443d80c70a0e075474f85150e9e0bcc7ff8ae500da08543de91072592059228ac87b018e141c74f80d710fe230417992f51ffd141e71d858d133621ec063841b01ae21fc4608735236e3ffc283883706d2087400088450bb10bce179802081af3efc2f985830b02266c06b841b2a2a3ffc8d7858d06d230343648da681af266c2c180d70b2216040ea8e9f0c4216347378fff06aa1452310c58301ae164474f81d5133616041ae8515a20e085468e40d79f7e14542c1858101ae3ffc43382f380ee0bcc0aa40d78a2a035c2c18581061a141c43386690751145606b85811336545428a8ffb10ca48ec7df86a521f643942f945158b02545406b8fbf0a0f004443d80c7013a21147f690c1148d035e2c191af13363efc28380c70836160c3ab858110fe3a7c310917b16be47c4aaf864f11561ef4b8e851501ad18867df8e9f1336141c063841b0b061d5c2c095a910ce22ac3de816513aa5c742bc80d68bb3443c50a458d8d4a28ba2c1c5830eae038c4cd8507018e163420d97b723c916463528ab28b1b4c943b885838d4a2ef455945818e6a4c942c087810e5e4c9a2c0d3250d4a1c5c4cd873d0e7628bc6838a928a0f21ec7df408b85e21ce4045870c89db4dec6648a2a89672a2c1b08a64862b334418a446589da3af2150c94f28b909de0678276800b209417f830126de00142594277874252aa08bc61b022d04661c7918d0699045e4258f4315b62b8c3078119022e3d048dc802f01a217a42648ab126c60896022839b1af2227a08bca5d06b6089408b8a2f1062141a08bc27714ba0d6c1128ab1022e2bdc55a41178e7e011425d84c508ca01a408b85e703ee031208bc4c514ba0d6c2328069044a1cfc25d81170f5650cc55782a123322a0a23fc4e90b5e14c2150c21f0b5e424208bc66f15720a846d283d7022d119606785e70cde1a4c0c58ab91e9236941f083a1150509de52e82fb06b6089455885e9015e119402285e51ea609dc88c85330ad601a427281f71e2d11964188d4b145d09de38b8f5f14b90896418905f0e961d0c23f411990962b6c7a18ae30c1e046413b8f41044a11943a1905e88cb28bc98e8ab0844b2ad408c8a2f044a2a0c1bb884b15c62b6c7a182772b7e3d0213bc60f237244bc59f80d1227a500c6b585e9032207f42628068844b212c56d8f4315c6183c1128f4108ae03442c64225844a2ac408c931d145d08964258f4307162ad408c8a2f15b6183c59f84651e810466571873f0232212c56d8f4315c6183c13b81bc8233212c7a18ae315b6183c067967d023106f6022838f037a0034112822b00d21314299856b0bc909de4258f4315c601141c7860f295e03e4ad0424f81f22bfa0dec045071e06f40348247097608ac110918d0bb108ae13b829f04f106f626285ab0a6504661c78f48811b06f451881191576023406385811492093c734408d909608ac0468ac302322aec4198abf0b06093c0aa8a48849f0164551822b157e3d2c54a81bd146222ec5a98a17007e046455d872303e20dbc2c8824f042a30022e0c8332829164655f81bd1462046455d8f4b152a1c8c425808d0b222b0a2c1c84b04560234561811915762a142c08a4907c221e43718abc8b03212c115808d1586046455d883302aa2afa115c0591546046455d87d904562b0c2c18a8511822c347f985811491160e08c8abb04562b0c3c085832eba160c5248119157608ac56181bd2ad228c443c8591a8f62af22c1c05915460e644e28581952a169c0de804b023208ac561956900b22a8c51889730b022abc7df8ce31f661f0c16c8caf11ee285a2c0c11915761e040de9569146225cc4898251142d12de3e189a684a318cc01f85a70a16332416c8fb309ae160c57d88f6845701645518251116e21c455e84b717d218ec11544b7837a28c408c903884b7038c7524251837a28c4542811915763724839405984a20164438884b011a00740de8a3102322aec55e80e31b922db45428d0d152901661288119037a016452f8847157620e4365425182322aec41c85cd1586502c25b8251155e3efc2e68ac32816016452f81191576096c5248da7229e2a1450b917f1cda2baa12dc5cd28160164731425195861734a05805904a22a146d38a491cc62b0c2e6940b0232096c55d425195861734a0581191576094412dce2d157d094602c85cd2816297c0de8119117639247318cba80b3173402c8251071a367c08c825a84a3173412880591586090c50b8629281606f42e08a49070e0084131ce8127890166128826310ea16049ce80588b0321d40638387109602342c08a8504d646b22c0ca17037a27c4518455b8c5212bc935426384a2292413192231529098e0de8a3102322aec00d8243142d09464258aaf1f7e21141288a9504c6023469b90728a1326fc376426382322aec2578aeb158509462e680f302322aec0de8a311096256450b850906a60e341c38a851492094413181f128160374046855b082e32741a8455b837a1882284c9590e762abc4228fbf0b9a219c13180dd0a122dcc43a8c191509142607981bd0232502c24888c102d20942248c8bb17fe156c6014263a1762aba0dece3b037908ae67b8aae837b16040de8a951b8a285c39e801d09222a8c52f90db155e)))) (q (q (ReplayFast.packedGroup 6 0x340818f8d097e4d2c10d8069053e1f920dfd2711a92449a083c05701b6037c02383dd153e547c56a9561147618ec51083bb073206fc30286090366041a1ddca69108e015c9e393dd10f6294c17d8057278e2b2ca1a8a3b01be28841b18ad501b6037c5108a9f063632340578e530cde3f2a06dcab901be288402b861d0aee28ec39e866b174e0e8c7b780490afe036c53480e707761a66534869396f6031a06dc3a30e7a3a6c06d466b918246ac7724577a6522b5406f857711823fccb2b4577a6522ae44258e25160621dc4258ab92652389458187bd046a037c510861d108a015c04686bd0aee29a41c689c52146377c26b80dd1a562ffc601926f26ca01e4310c54724b24ee22bbcab9011a037c5f944f9a6a6023206fc95501bd118e2ca834d036a01ca06fc46301be3fec10e87351181118e06f8393043a192402b93c30e76090c54f8ab90c3232bc6018bff01ba0eee43d88430119037e3c18057278e29a4423809d14fa037c39a884b10f6323445482d790f22c0a06fca690c925e64093964106a60e7c52982fb01be2e3c55c40df824e0e7c534884700ae4f1cbcc809d14fa5904485887b1585035e071935280af015c16b80d715724ca4547884510f6306202bc2d707764dfc06b8ab900ae2a7c30c93290d9e0b5c06b872f0cde118c06f8c8088c7023423182d70776035c7728ab900ae2a7c30c872f151e211468d8a7d09f259a4a6a83e5045e05ec56a85e10986210c2a580dd0f66057405644f981ae0b5c2318ee500ae1cbc43288c121ce42bca6a854b0bce08bc06487b288c70b5c06b83bb1dca28843978ab900ae2ab43278c1f14a6350c2c0940a8777035c55c8057153e186416b872f108a0eec5348933043a23040088aad02d259a486b809d093e29f443d940b1a750eee16b80d709f10b5e16b8a690e5e0eec04680d71572015c23189b12c0a2fca231c0d71572015c54f82d714d21cbc1dd808d15aa1b1cbcc8bf285af1cbc1dd808d01ae2ae41c690ff10d6183c16b8c43045255bc1a742d795aa1cbc4358057153e0b5c32486c685af2b5402b8a9f14761ca4397886b0c1e547c06b8ab91442193c01f82d708c615dc2ffc49f0a1915de3978eef0bd639f40698b6488c71cbc2ee85df1dde010449f8b648777035c55c83bb10ee0b5e16b8ad487770eec39797991442035c55c805721fe567c5ac8a690aee294a1ddc05701ae26c456a890315710b5e67b8ad081af015c06b874105ae01dc2ff846321fe35641dd863b166a0794b9b446381ae01dc2ff8a2114a6118c2c0c621151d118e06b85ff144201dc529808d0b02035c2ff8741188e0b5c31d84ff24ce2f0427881050886152c74c83510f66032423145ff81ae015c16b8643048635645348a8f0bfe466404645ff84860eec3218d590e82311c03b804b12ca499cb228cb910c659aa24cd40b129a016216bc0d72b3e578403b88231a4a21ec6b240d78e5e0b5c41195c50bfe21ec24c80d71a49126602b849905ae208c2ff887b286e031c53488470e5e57140248aad174e00e41d18a2114d2294c1ac95e919562f622ffc057153e2b5424c86c685af1cbc2ff8643176e0b5c5af45ff95aa126451d8a210cd61cbc02b8a9f0d8e21ec34c8a69068621dc2ff96af0cde1a4a34cc87b018e212c5888877160517fe02b8a9f15aa1264363869910f628ec510866b0e5e2ab43128011068621dc56896af21a21a4c40f82f92bda17fa363cec715591a6620b8ad5093228ec510866b0e5e2ab40088057153e21eca1b88772d5e1a4c33782f92bda35dc77788a50ade4f7410d86988d271cbc1c6886b10ee5d4c3368ecd06961804689901900c6060cb4e466b80ae2a7c5478ca9281645b443d94408933015c54f863b09323c343979799144218cc56a8a3b0e5218ecbce8f7124cd015e02b80958e8e120202bc0572752419404a93292c623b948bf92d880af4ea404a8a69157215b4a8c8a2101ce015a04ad3a90cd60e1c5298391012a288455c884500222ab46a1809d281621ec53e466b8be62a3c04a8a2115721d1c4e28867155a230403b8a531a86502c310c87b29ca031a2f9c38d21fe55344e2856c8bb32f747868a0285870b0cb8c4591a8162352083c10729a253722c6d0c7090d160e51d8a53286a42522c0d40b129a2ab2292cae90325141e3d2952a811301a410d818f065500c67df887b018e2ef428393250b2233c40ea8e3b011200c45de85910a0e4c943b8858d0ada39dca1540318a0e00c228ac7c111ad141e0448011177a01b443f8fbf10f605540638fff07ae575409cc8bb21fe3cd407f408980da02241cc8d9f01122ef4036869b1f7e00c443d83990e5e21aca968275224a5da490c81390bbe1784afb866d010e4d64040807f26ca08ccbcd41398732508c19680410ec100c65de803081133efc7ff8bbd0b2201b409c959f264a1dc443d8088827304e42f9403180624c9a09cc58d1ffe20dc5de859100da027474f838d138a367ca158ed5264900c67df85f300624c947df81650b1a16443c0806d1d3e0e346d48fed1cee2714a154031a64a3efc0b2858d0e3a164436b80e30f0220cc036887f279a137c1cc813903aa434416884171e16449c5d7822f29ba00c45f596e51c5250aa018c06d07323efc8928fa9034a00c209cd32501c61fa209bc4c90c8a04e2036c06d1f7d) (ReplayFast.packedGroup 6 0x22a478494da81bf1cec81b84eb048a455438887f318210256911873b001221fc2e6867f106a00c404a93f517d621ec4ba9373012e023204ace9f10fe173433f883502d226247bc861110f60234a6d84d700af3e1c1704009812a046c06f811b020e015c0048879023f19fc2e6887f1df1002608d8e9f020e21ec04686a10ea619fc00482f11176183c61d8e3481bf371406f411b812a0c3402b883510fe036c8c0959f2299041e06390c1012b015c2e6809510f6031c9118031020e567c0b4850e820f19fc41a8f7514ca36ec530409580ae1d4c04686a1012a567c1d18d7d1d3e22a404888790d42031c7ba8a65012e298204ac08d1b8a1d4c33f887f020e34d404a88c0820f1a845048d7b148102562e6816880af546402b959f020e025403b850e820f025406fc67f0062037a02bd51910fe19fc02b88c1206e3bec018850f01bf369cafd4057aa321d4c43f85d90746183c31f80311d3e112c2e680e728da015c06f40e796ea37ac263821a81bf2824523914f1479015e33f883500ae282c23a8a5c80af19fc02b80bb017a28546718f1305721f0c3af86ce80af19fc41a80571a5e285202bc67f2551014645d909880735cb401c8164809b0e347918c26800b035468d400380ae2a3c02680df1442192c002805100064f645ab4051809a1a6c3ef9328800b0134002922320c9000e02680df00ae2a3c028800502d2294c556801101ce2ae4422800114fa21ec001808c81cf037c5108057151e090c5ab400389ee2114308935305723e7461190dd0005037e02b8051000a05a45298aad0b02126202bc051000a05a4529804d155a004402b8acb22fe22ec51090a901762ae499480df147650d41b7914f14d20e3418d82fd2b2e29f206fd59f00a3013402880db920223048544051800a01440268057016321ec0538beb18050146002804d155a01445108ab920ca185c48388450be2135c39d8ed31572241c712405180a258b40264051920e2ae4547808d108a2dbc9a98dff14f9013602680db0726037c02580e700a2190c07e904d15fa411c1a694af1b5501460588051000a2ab454f8ab9120e2114309901309ae3e5a073c005153e014407340df9c76013206dc051000a015c2c840b1953e001455680b11572184c02880da816302c451d805100ae00142c88051153e0014af080e681632a7c02b8acb046a1c8c058943500ae5b240028aad009a2a7c5658e29236e4da2058c05715962a7c3918ad1000a00442814051800a015c02680a700a221ec06395db048649a455c4051809a46dc02b94de809b29a405880df0c86013443d909f018d013605880df0c86001402b8acb153e014451d8723009a135c07381690e6a50d47c3811a81bf015c5658005155a29a40288a3b1442577452980df10ee05a459940df80ae2b2c54f8005155a0234a05893480a32a7c002805700a2012406f8d650422039e3638ad481bf001402b80a790ee029a028c0b10c86001455c860f00ae2ab47488a9f00a2547c6a88ac310f61a62028c73d000a419406f8f8709ae014206fc005155a004402b816528161742058c0b101be0b9451d40df94d2037c17d835701ce21ec0838a8f2c82308c5c7890682370044488410781620e9408388bb0e6a21ba083c0e710f62b5454f80050d8d039e06f823514d2211c00280110002031a06fc0b114a60e7c43580df158600140b488771935037e529800502d22b5454f86570d8d036e04685bd00ae2b2c54f940b1b4102c65348a2109fe413c54f8057159602c456a871b000a2ab43168e91147600fca8f850c816300145568057159600246fe8a3b2bba294a002c0df0162011c02b8acb147600143918a9f01b61cd43228f4b09fe3fcc510937f138a0d4c3fc932901ce02bc55c861d1e9e179a073c7d90e462ae430e85571572187408d80e51572211415c83df0da502c606d959f1c76041a002c0db0e6a037c5108057159608d402380e714d2591c8db8a8f26fe294c9e39435127629f4002863b205a2e7c1dd87f9153e18cc376849f0bd202bc6354005930e015c56580df1442036c11a80470e6a039c5349647151e4dfc8db8a53278e46cca1a93291572187408f86450b9a001405843df8af615da058c6d30aae234418b831b0b3a0f7c058913b11ae127c284400589ee187442288250dda1ba42ae84a7000915de47185a8823f039c53480db236e294c02b8acb0e6a591c547893b14fa047c1ddc05710f25b2208fc0df14422ae406d80e714d21cd4b23937f00ae46dc9e38235159650d45299329153e1874376849f18d602bc7a785ea81cf036c39a8333020e2d640738a52820f037c27f863b1dc9039e02b8acb03e220ec06f8a2101b61cd445d8d591e9640b43078a9f007e288455c80e705f60c341b18333023e094c18b8b4313c1036e06d810702d71cf40b5410781b618ec06f8047020e0f7427f8a8f15aa015cab08a3b0c76037c5108acb153e23045fc8bed2869041e06d8107071a2e7c1dd92710e120d221ddc05701be036c08381bf071a2e7c31d8b671442011c1ee8a9f15aa558456586050c1206cc1dd972b020615dc00686c1046219845a390b88aef28ec01f9469042a160a1ddc43927fe15dc79f41bf871a18ec5a58105017206fc30283bb08724ffc93985778fa63e521ddc63b020a06fc3029769071a2e7c5b392292e56)) (q (ReplayFast.packedGroup 6 0xe4452c90bd187259cc5a98d8114a90e4608a8b532ce60e44534801d14ca13dc43880e318410e7e9e68ce8872304543248c39147a2d4c52b88650e6a167c3978b0d14c1045652d800914d2045400e8a65172629642d3862507225e5c1c9c2930d990e4652d800910e629a208ac353073e0e9c5128a5b001229a400e83a507760a4c1c88a5914ca295c16e8393147a289452d800914d2007408a8a6110f235ca1c9ca57072628f21ddc3a514ae296c0048a69003a29941d38a2505ba0e7c51e835307750cf61cf844f14d21bcc240833d0cde0e9452b839f194228f2240c39f147a0e9452b844f14d2297c1f086f31219113e227839f147a0e9c23aca25003a29844388d72889f192443288911f5e179a19ec64910ca0e944c285e70bca21cc460833d21ce1ecc2658df0867b0cf4530439194ae00745328a2505ba28f41c89797077721ec1c9cb0714a90e4600e8d7714c90cf600e8a690012296c3248dbd024e0e7c19e8a5f0cea015a19ec01d14d2002452d86df10ee17ea19cca590f021f6452b800914b621fc460833914160bdc512972d14010ce60048a5b12aa1e145868a3c85cb2b5c53488ed14410b6e2658f44857b081c5d48f33107908b61a9916103c34d44b9d41738c6a386208fc3a11d61044e417862f2385041e2418801090d037e210853481b72ed49b240b18b1e5ca204dc09b0671029e397822c812b211484e8a47210228ba048c935152501ae2a68ab080bf1cbc17040598cfe20d41704009814e19fc004806b1e7220d4048805f0d420cf402c40918012029c33f806b1e7220d404a933680bf0024058824300d61cd402f80a70cfe024479c881f0b9a20d45e08c47090201fc08295cd1aaa1cd486b90570b7e3a643de851c816301ac053867f0012024479c88452b3a4272053c009236e01aa048c06b00123ce4004887f0b9a0244053808d01620e1c06d860f0c4a18a4afe8a11048616e206dc6a10cfe22b4367844f234102c633f8091014e023435088ad082e369c004867f014e02343508d7b06662824796904d069655ac52340a78cfe20d443d8aee812301ac00488350b9a024402c887b02d2031c04e93b1014d02462de800910fe19fc41a888b079202445208387065602bc2ea860f0c4a57f453f40918cfe20d444385cd11160a5435085bd12c601ac004907f22de3c0c1c9957314fe189425586cf03360b6a035c09101b600c4004867f106a173443f80df016201ac2b6872f29aa0d041a3886710d623043278bff00e2031c08f809c80d702c433f800901b6024406f887f106a300c43d843300d502c62e6867f0012036c04880df10fe02c4397873b180616e443d808d02260e345ff80dd020e210ca4341078162002443f80db0cfe024406f872f020d044e39780db001221fc33f809101be300c43d883500d502c62e6867f0012036c04880df10fe20d408988c110ca24cc327856d016201ae03593728227002443f85cd01b6024433f80df071a21ac3078b71022615b40588491011a03744218ab528921e0455841138012173406d80910cfe00c406f838d069208bc43588350c9e01c408f809d018e23a478f918d09de455a06fc87f072208a492e88c119060174063873d188657c2048c00901221cf411c409181b6173443f8beb0b7200241c380310cfe037c089811f115a22a420b87bd01222ebc8938f1f045e21dc8c6808d0d7a151c27790b50b35047e33f8845207d044e1c383130c9e309c5da8baf082e2f2426840df870e035403888ad0626193c20b8c27176a2eba06dc00901be21fc2e6867f1c76090c06d95cd02e6047c0468e8102262fb446086cd280a105c45688af01aa1f74aa4411f801219fc41a811e82e7002433f88350d42016408fc87705c23c8c08940df80be002433f883501be3a0408982e110f257c4063411390fe013408940df906a21ec43b93ce80bf38ec004c0df00b221dc004884714c6017c98380d480bf002442385cd01be016443d80c702d25c5a004c5cd01be016443d80c70cfe20d40048169013a567c99b400981be016443b883510f6031c33f8d610012017c06f805910ee038c43d80c72a4e4c445888a5914c6507c73b8a2481bf002402f85bd0b9a19fc41a872f1b061db4777849f0ba218942dc95cd02e6215202fc11f011a037c004867f106a017c45d8735110e0b843b6959f0f9a441c40482bd1c6208cc0f0876a80bf0b94350887f106a017c45482b920ee19fc41a888b110e0a543e18097231629845258f131e0657ba172c87f0b9a05a402f83bb012e0b921ddc83520ed0b9633f88351116221c14a8a9712ee298431289e6823f173433f887b023e0b940b4887701c638b498842e581be21ec063811f218219fc41a8a3d108e38b404e959f149d047e2e6887b018e047c8608a4a823f21ec0b4887726e1037e004867f023e037c02c411f8cfe1a84a3e893510a9037e41a85cd111621ec981816927e9025643c82e080af28f46d38a56801321fc04a8009246a036a004c0df001221fc2e68057023e2fac083c8791805015e74f80df0e7600242e6867f106a05a404e80c710f6015c26b8107023721e421841079b6a512206fc0950e76002443f85cd0ada17640b4923500623a7c45487bd0e1a1c3c288817a812b1cec004887f0b9a19fc04a856d02d2037c0188e9f13123de4308887b011a) (q (ReplayFast.packedGroup 6 0x21cc6af96f508fa2c920c5c0d31e0e223c16241218e62417c323804705ee191426496d10dfe301c0908201052644143b188bd01a617ac020818b030a0cac056870f068a4b0c91b8489075d0bde2648731180e250cb6385872ab10a4e39884c90dfe0804b688c0722ee562c2f595f72d8e01e2090c73120be191c26496d10dfe301c1f49057052645dcac5812085271cc460387630e1d09e653d8a3f1de62832130c1170af9094674a87312c5606b474482cd082e1ef438884e509d626e42648c070eda417c3b186470a361f5c3d189d50f661fcc3fb84b504f2074c12891c5116109460c894fb02023b94585826883a754b403c95b6833f1cc464884c92da21cc437f8c07045208bc1f4905f0c8e011cadb80d300f24b9c0344161868e30aa09cc73109d6041408184bd2cc6127209bc1fb0e6637ca08aca2f144621148a140f18f9a2032058c76d0f66221c774975b019e0734337816114bd01be178856100f9015e1788485171246c40d396488087015c52d813714b2010c512813914ca02c452b811505ee282a02bc13914ca010c5128115141604dc52c803f0162295c02b85ef00de06544ad80090c5a29a443a8a5501e2411465488f5079a26ba09cc0b100ae010c08a801d0e6a29a400482f316f2296a09bc0b100ae010c08a873b1afa0ea409b801d05e629a209bc1150162010c39d80571afa2f4c1d440b180ae0454058873b246a32fa058c0570086289408a8a0b14b200fc31980b1116e22ec5348a6500121ca42d38a5b0c7609440cf850c8163015c058801d0e6a29a4816833c8163015c037807f010202c4530872f23e240b45cb889b14b6002453488710fad02c602b8a6514b202c41288a5b001225243e58a68816329640218a25022a282c51e801b14b6332c53285a70c66074c79380c710f6481452f4057816229a402b829314b902c602b8a5d00de21fc0588a611b7e1e040ca895b19c63ba43e187c5011a238c43d89b714a902c60048a5b00ae1f640588a5d0e5e33dc53181372ed2441209bc04314ba015c43f8cf714c63a7c379895e80af07540218a65003a29a417986f31d3e0274063887b14be015c61d813880af299400e8a690cea010c179800914b617ec1c8805680df01bc5328115141604dc1308a5b001229a445b88732f2e18a419c90a914b2169c1c9433984c2296c0048a69026e045419c8a3d112e193c4c8433994ba098452d8009022a282c53488732f2e350a130c13700de299408a8043008e2894130873b197e27147f98399116e28f46ba8a691806298443c871d28f6298a130c06f026e296413081d30086289408a8ccb147a299419c8a611e4e031c3948a0b007e18cc2d3908d0a16127c26b839f14ba21e4acd439f8c762c04304433980de29645328043144a1ca408a8a0b007e1cbc31985a71a2e01bc5328a5904c2169c08a8a0b0c661cbc0218a250e5200fca6a85ff02f5074e51e8a650086289452c872914d222dc4388a6301c641c4530872f16be40b4a6a817b0bba132c664897103a5098609b806f14ca094452e826114d20a4e438960e84c301bc53281370b4e045450586330732010c5128729007e0984397952d0b9e361a130c87f00de299409b825105262972128c3990086289439481151416256c31d84a116fe2984534878104a104de09b806f016229a452b806f10e229940218a2514c21c7407195ad1a8104de03780b114d2295c53281150086282c439813714b65e5c654852314b104de02180b114d221c40718a65022a011c6ba8043184102c6021811514ca011c5128a0b10fe002452d80b10e5e04dc52c803f0c66169c13087bd184102c60048a5b10fe2994530833911823fca037c043022a007439a964914d2002452d81390bf6441c7c382c305e60e441d48b9f138a02c4b5e806e872300746ac863b1d3e0e7a09cc01d14d2002452d8735008601dc9d489d520323b442bc884d07d2422c3b6801d14d2002452d8043022a25fc31d80770de601bc09c80c710f64b72037c01d147a2bcc5344043822a282c02181d514ba18740378a65003a2c5cacf8a69147a295c0e186cf0cea023443d977e80df01bc534961f14ae010c52e887517722952037c7d90086297443f806f052729846df87811dd2338c751808c80df002452d873d00de5ec452c406f8fb20454505804303aa3a7c7e58675011a3a8c43d806e80870454505804314ca0074acf8a6914ae00240e18a5b0c76381c1c892b914b221ec3198a5f05262fc21c8c01d14d2002452d81f3230217ea021c73d0fb2456c52d800914d2010cb0f8a5680871cf43ec915b14b6002453481151416010c51e8bd314b232a4439979680870454505844b0e7a1f648ad8a5b001229a44968a610c5202ec0218a59095e174cbcb887b14aa516c85f404394b60024534892d14c208d408a8a0b12b613dc021433d8012296a08ac1150c920e4419e885f0d460e441dd8a3d074e295c45d8a65022a0cf442f864916fe29a43978a610f02113c43c975a889f0cf43978a61077628f41d38a57144a0e4445d8d72877704543c1811507220cf442f86490d450e9e1c8833d10be045432486a307220cf442f81150c92309c19e8a6108ea29a4586873514c90cf608a8649067a21aa1c8c1150c922d4c61c886514ae28f41c88a590e9a42f45328a61161a29a443a81150c92) (ReplayFast.packedGroup 6 0x3122090ca5f0a4604841c084f309e208bc11892d324bd0ea61c0884f171a120c08280b88243297c0908535011a2b046c783a882431c5c2918a5f011a2b0466d822907f608c45188abf0e561c8454a8abb024204e47278b8c8a47297c291854d0a364a3c55f87171e7e155e2798dd88a9b297c8e7853589fe285a291d1cf142e1f6424884ff811a2b0431a83cd1836216c7798ac3105a0dec52484ff0a25146e1c0834886732b0c12783388a2f02341a28ac0866f309419b450d811a2b043188c7f022d142e28b8a728a134504281c4cb133e1c0227fcabb040e28c2268c4751585003e0078cbc896b093c0468ac1095720ac2388efe868b0d14561449987c2076629a82fb03b1124655f808d15821c9c3928a3116aa2a52240c38b1e3d11f63928c40886b10d4a544475811a2b04415824f1dfd11c60468ac10e561c8454a80411575113e1788395090910e60ae82c488531e2c4d1441393320fee3ec808d1582099c0468ac10e4e1c945188a9501cf0e5407343cd811a2b041a2c24f1c3106ae43c81aa82e70234560824f105605cc551857d011a189c56041738896093c0468ac102e6285c1e68345133105ce0468ac1049e05ca1edc3811e7e120c05c81a526c90e7e5d58cbc867b10a447183da849f093c0468ac1073e28c41bd837706ca297c19e8abb0e420ea41e6ca31011a2b0455d8721150a285c41580d111d649bc0ee91cf0763045c60d433d811a2b041cf8a3106f6285c127835310560ec41e483cd067a2a8a1e6c82b22a10d16518808d068a2b021d8c24f011a2b041cf8a3106ca297c1bb8a8506f6285c1a9882b10fe0bdc19583290a42203c057820117162a8c44184c1249e0eb607e8e9d109e49c47c6860c873f02341278ac110560e7c55183ad15760f3452f836106ce0ec45428a17152a081c0468ac10c4e46a490e87172b222afa1e6c24f075a2aec1cf887f2816081c9db83c9011a2b04415888a875b093c1a9808d15820eb438b871f152a0ec452f83bba4c2058461b43b1811a2b041b08367150a02ac50b43ad811a2b041cf83a99a8a2a8a1cfc08d049e2b041cf8a950752297c1b38a1701d60e9a1d4c39f152a0234560882b0752487455f43a9849e0234560839f152a2e441d3d3bd15750e7e127808d06a62b041c88a1706f20d9c5428a5f073e2afc03d932c873f0234560824f0722285c1b38a5f08e218d443f87d904ce4ce21c8c0ab044b191c1129488849f02345608a4906da0dc41ad83731462285c1c88a5f150a0e7c0dec73f0c8e09dc0de81cb049d0e7e0468a5f150a2b044158a95277a487455f89cb15750e4e3928c5287232a8c0468ac106b6297c1b88a3106da2a1402e90c114e50d1638b87270e562afc4d48a94867b02345608b3f0c1e191c60d872b15290ce65608315822e386217bc08d1582189c31a82c79546115c50b4279811a2b043188a95011a2b0408b8635284e285a128d5471545067e1d9819f011a2b0453983cb06da20c4225857d1de6551c3078631142e2a8c54a82fd011a2b044188319015e12543438b80833f023456084e1155d061e54a802f142d04061d080c1027d024e37e87630e1901060c381010e62301c08580411cfa1e642648deb20be191c322860f0eda024a0c3c731180e01043c884c92d8e1d941284093926e03240c38092820301040858731180e1d8cb844041821624dc2648deb0e62417c32386450dfe0794b688c070eda01048bb8093015e3c6c080819f01924bec25c937904f2568416283c911122b5c18a8a52858b062c1e342798e62417c32284c9021637acb688c07008245dc0498937033e0324afb92b50c8e3c6c8e293951799067e39884c90216010437f84e505ee0964949410182161cc460384c92da201048bb8093126e067c08087311f12417c32384c9021637ac60396d1008245dc0498f1b2bee12e4336887c84a3042c39884c90dfe139417b82590e2504060858731180e1324b68804122ee024c49b8101033f0194ac580c910e60434b6341018e62417c32384c9021637ac60396d1008245dc0498f1b0c8a4ad437f876d2bee12e487484132b424de443e88bd0cda09e4ba78f6b1f3e4794bcd810104ae121a0c3d3790cde221c17240418e62301c08587b3008213243d189d5126e5b440c5891d0242061c0cf84e50192024c347887c833f042c39884c90dfe301cb8e92930fea3b720c3c87b021a5b1c064815d015a06c41e34121ac920fea086c58f0a9d01060c680410125042e398905f0c8e191495a84c90dfe301c09087a30f66061c980810d0402077c0ee810b075a47040cf887b04a2591435e8159078e06240db419fa75609e2086c18702421cc495a905f0c8a191c2649057180e1ecc06985eb00820cac1d781851a721e443d196d103165414056887d021a10dc1fa41878e62301c09087910f661e8c26496d1033e061c82b80d31a7217ac43e818503160fd41a0843f05275924768418b858e0a120c3c731180e04843d9905f0c8e191426486ff040208bc64283b11da247040068f3f03921fcc3fb894b0f3e1222090c73120be191c023864509925b4437f8c0705ee04843d68799175227042f580d301923c1c0c3818b033e5eb41d8888f2c7610e4244418b8e624ad482f8645180e04845d484c92da227042f580d305361e643d686470dfe07940c5826910ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ffc2508c2701ba183c4218ab5145e2acc5498bdb20d9046e046811b0356475477441ed8e6a04bc5cf843f087a0d042ab81e8835721fc0978387236e27140d588c110d23fec5cd860f00da21e407181ed01ba14745d741ed811a13544218a831526554455a41c7838e07b43948bdb29c22a620edc9ad03b60f1a0f6c1c703da2a24541909d128107b66a0877126a62aca0e3ca3529c228ba097c879025d05561318002825f21d443d812f02aa000c004940b23a6488c00482432b9a31520aac875000621ec046940b00122a9c00881c71dd62aa2097c87510f6000c0048fd10022502c09781c71b4e055452241c78012004454090ff05c102465588aa104ca02420cfc0c714f5027e29d853713f5023604f808d149104ee21184250d9e42c422988e303da092a090c0fd208e18342789297209a0d4474c813b11fe058c6a4408d811a2b040908a8506da20c4aa384e11de615f477f8aa3155e285c3188471152a1a1c518409f811a2b040908a85013e285c31a8379079a15f442d82cf1585027e0cf8a7310ea071a04dc09f0135071e0468ac102422a141278a5f038e5bcc55141c78242093c0e38ac31fb6067c53992d1258e15bc8a084e3096a28c2127c08d15820484542824f14620ddc1338ac3095602345608121150a093c518837704a1099e1c2819f14e6099cac18121150a0234560824f14620ddc16d825084cf093c5188121150a02341e88ac0849f093c1038abb011a2b04416812104f2104a127c385196a0ca4008819f14e60f241fb85f91585067e0468ac102422a140cf8a49049e2b0c17b835306c20ddc1bc8a5f1462285c23a83fb196a004415a812104f202345608c1b0e2e5acc0468ac11576099c9de8e43265a2a521fdc121150a0234560819f14920fec0328279040e2aec4168c1b277a099c54a8979265911d60908279150a0234560819f1492203c008841398361c5c11c43fb9e66148442c42f7849e2b0c0908a85011a2b040cf8a4905ee189c318863515462a5450b8391291228c47b683d196d62aea1d3c3851e6614848044339845e35ac5d080c285ef0234560857d049e2b0c0908a85011a2b040cf8a4910b60b3e0468ac1105a2aec4ae80110e2e11c489b8a30849f0484542841b011a2b0441f824f07a2403445642c78c8e125214ec1eb119905ce41894f88243023456081731586093c090829d1c31048635e8173024206cc56183a707990486046812114922b0416383fb15760b3c390871f14622a543438ef3142d0b3e0b984d0858f023419c817382e60b1c55782cf05ee104c0da84751f8e297c7ba8552874f0234560860f0c620e9c3044475811a2b040908a49106220fc365441382e60fee1638aaf011a2b040908a4910621b0427985992e3a349c55f921d15290bde0b9808d158204845248abb05ee2afc45c84130d820fec17887391c11104e45c8173059e06d40d4841305e2424c24583f10712142a209c08d1582048452483fba63a28c217bc08d15820484524883105ee1b9451842f79576023456082c7155e0b3c0908a4905ee2af40c396cb14bd0bde0468ea715810b1e0b985ef0d7905ce0468ac10242292417b8aaf02e60b1c1b88c9f1461038606e80e0868b105c7644173853a02345608121149220c40b942f7853a02345608121149220c417b857c859f1a6c7df82cf05ef0484524808d15820d6c1b8837314be28c450b822901fa4ac4938860c858f02345608121149220c416342cf811a2b040908a4910621a6c163c57d053b023456086270a1a2a8a0c3c2291d6a3cfc76441739966297a090c08d15820a74561824f0242061c70c4121853a048455f808d15822b0c127841282430a745618121157a59840b9429d824241ca0e7c011183504860e783fb157e02345608121022e0b1c45c829d059e297c23d88ed142d0b3e1fd8abf1172100438b808d15820e0411c8a310e5611c43908a951cea2aec3d18ff901122282163c08d1582048408b8344839f02345608121022e145c09081cf14be2abc200808d158238f427f82c6839f048455781cf16f629ca0e7c4750d3904860e784d102420b3c45c829d039e0ccc0c3808d18362b020e7c1210666061c0e7808d15820bdc1a2447b8e2e0234560802f152a1cac38f8a3113a62aea0c3c08d158218c431a818685ef21d4539847b084e0bda23dc7170e190bde0468f1515810b3e55f83fb157e0484268840105ee0b3a0e7c1cf1586023456083cd0c620e9e2758a94839f148c04183a70242100417b81cf057e0b34244840105ee023456088b9053a306c38b84eb2ac50a760468ac1105a11ec55d41cf88020bdc29183a702420a740e788b909132afc24882cf811a2b048d4885b2a962a8c1b38abb1eda4b4450b41cf8eae14d40e7429d85d22afc6788552839f100403f82cf28b2121424488a110ea0e5c0e7829d12960a240ef918e8a6b1ef458885528a4713ac54a83a70a9a148c518839503f214d4a9884908a6b023456087570aba2aec29a86d708020ca40f281fd15ea59c46f18aa311721db493e455d84024cac1948c31245515362788a9502420234560854d14620d940469299158115361ca87bb1576153429ac08d158218c41a243a7811a2b042758709152a14d4518839522c20e9a2a6c08d1582317403c8af5154514d654a8523811a2b04395812106ca) (ReplayFast.packedGroup 6 0x150404880ef90e6023206bc05f1816183c00e8077014e59dc85680ee80bf01dc001800901ae017c5498aa10062029c12d8a15156a18cc1f3405f81ae04940b0873d0e5e012c0b292bf02d2000c0aa88c117da164c43b805e82cb0584397873d024a035c0288003118236240b2816927ea19bc0ce88772aad0676397913910ee5a420b4c003195a36520b2c043108e0144063808d03ea19d4ade4161824a000c0048051018e2304432902d0b260044a7b4125800646dc17940d7aca61cec06b8bd304ce35f206bd6530006002403b8051018e2a845418a15138a0d4c1c38cf9008501de02880c700ee004409280d70006502c00494f682535954338816481af0074438812501ae0232092c0770bde05a4092887300e2004402880c7000623040048b2915020674552412590e601dc0b481250bde2e145f588c12ab9049642286a500a2031c1c38ea080ef096c03b88450bde21dc02880e327cd01de02880a7018e023403b812504b6058413a810b10e2000c9c183e50251058603b8871024a014404685ef000619d419293f4824b01dc0468051018e0e1c8db887100062304422867523e207d44198bad25962a2a03bc0a7108a01da053c1d112a101de03b860f0c3a18646058a0f1436281c508825b00824b6c0928a1880ef17bc03b80a71c760e1c8db8313138a35ac07180af02c2283c96d82b5140d05860718161150e28cc563828f152d058663380e30d4a0704ad981c304f2058451b8c69153509e63b784ec83832a2467b8a8a814f01dc04685c300860704b3d80a6838301dc35285ef1b96096c021808d0b861a942f78b21276a0704507812525b501de04685c30d4a17bc13a80770216038c13c80431642070450792db056b0a3c508427984f2147c5d74279882e242a12dc267004104963ec825a814f014406380430606023458b8125014d099e00e8003070e0bca131c03104a342b4001424f80622dba126c72f205e19dca6a424b9eea010a119c6e1000507d6543854916dd07a606a8c592481058696d8375146d04be5118e8f1481046e2138b8e821f109ca08410d83be5c32054c1350171014608d8051021a07a4087876d02c204bc020872f1dde1bf426584c3135a06a431d81db078e02a4b5b8bb12736179a054c161021a07a4087876d025e014439786fd135a046c0208eef098606a40ed83c710ea21ec0ae80a883b75e74221962a815318ec0548f668353016ca6a817f98de08ca097c10f10f204ba0b0c879021e0584097c431025d0586087876d03d2043402880410e5e3bbc37e84cb09863c1c152820b07da0fe402d81611ca5043e43c811b008621ec046810f01c6211c6f6410f803a043402881f50082012c39781e90236092c087863b2f3a25fc9338cb901ee3e2436081a9035e4d7c0ed896c821f01440fa872f021a07a408d824b03f6435c261808d003a000c020804b29aa31bc16182331676016c4b687f3203213d40408447021e09349af817f03120f1a126c11b008634fc774424b811a007400181f500a21cbcbcc88bb1ab240b4307936d049a3ba20fac1f503d907ee334867283eb07a40fa801d278e000c44381f5003a19d400141f398ce248466481f283eb07b408d8043108e21e40718dec83e7293c5668ac710ba28da0f4c11b021a01443c18879008607a477183eb0732367c42380e310f622a4455869b1f7e105c59c863b05a61a241e341e983d207b643d808c83d321d4001811b05e6010c42388791fad0706503967b145d043643c8051021a21d40018c0b0c7600c458b80e302363464021410d80a2043439e83a3173e046c74f88792c3e000c018959f15c1043643a810d2446014439e902d0c76046c46081f313aa311c43d891d1eaa07a426191950356088c0fd92b3259106ae0648d2882cb1b3436785a71c4d043643c810d02ca07b2086c05112aa046c021887500061cf4086886500da183c5f08add0a1e046c74f805112aa010c17d81ab042a4a4c26b887b1b820232086c87b00a2255408d804310ea000c69f8879011a04340e041ed8236010c028895510ea000c43c8d3f011a07062188ee8821b01444aa811b00861cf443c81c113aa04340f682151d3e2f8466f850e83db0104768902f0fe637520e0c875118103be1f38ab4814f28647f78a1a80a30144004812e80a307b405380ef003a000c43d940b23a6046c0b48043108e21e45538969154a014461d889a81df21e4071887b0236010c4238f20814f21ec08d804301e62a8405380ef22fe3f4467340ef8236010c12f80a701de2914550887b145a21e4553808d155241c4552959313fd03be43a816917d5029e08d80431542212443d8879154e029c0b48aa91fa234da053ca910236097c5168879154e29140538aa50dae1c8c8389517155210c400e8002817f2a0452283552b86070404d8c17017e23bc07741ed950221ec046811b2332010a0e3c671150106ae4f2833b2bfe2a0a0c8ca4114860a3c511411b90f6046a0b0c1910829046e08d812f90ea000a08dc87f011a04bc08d80410e5e59a443c81ab038e46dc0f694d5045e05ec261854b0eda1e9c3d980c902ba23fc056867502c2223416241ed825e1cbc43c89d5021a59a40f68bc1047a1afc2a5822f0f4e07d40b182c4838f21fc04688c101c6545481681c726e506ae09780410e5e21e4b34838d1b3e)) (q (ReplayFast.packedGroup 6 0x2e7c33d863b13220144063873d00da28ac0df8a1100860d8c08740bf8d52275a05dc0351526001403b867b108e010c12181be80ef00d4549800500a2031c5218077116e000c49480bb173e02fc021872f048638ec54b8a11279228aa05fc051018e211c7c040bb80a2031c00280351526112c1a98967189901de02880c7148600d4549863b000a2d9c8168b9b00860e8c42380010e5e347a01ac005006a0e344e285ef00ee0074438961a80ef00d471d884500da01dc0018005006a0e346cf85ef00a2031c8a18a431792586c20b8877175e147c0464095800a0e347d58d9f0e5e09345c58249243208c426592492b6e159c0e98327203613bc1ed406d80a2031c05380f2806b010c016c0510d2500ae0288992800b00d40218051018e3dd40928095002200ac01a8043000a014480180c6805702540089223000a014401a8043018e516c05f8003125a5eecae68be129da54dc0168963148229fc50784af017653fc2eb915f005619f44d983d30a2900b602880c7000a00d40219223012a516c05f80032f7601b49a79537125a53b40858957148628246548c230d0219f4016410b80a2031c002803524460254a2d80bf00065eec036934f2a6e24b4a76873d217e284401a8043108e01440638da32df63b4a05fc0350086211c028945b012a17bc0028d5f00124c0c5228a8106aa459479780be812b01b404a873d22b5025601a8043000a02545208a2906ae014431d8d5f242d025601a8043000a014406380950216079cbdd800317c233e4504410b800a488c521806d149e00d402195af1446042c0018871000a01b452780e3051d042e01a804300a2031c20c8005260635a204ac03500860d5402880c7083218ec0028d5f171d00d604a8035244638ec121806d000a0144063811d024e042c5218a231496156c504410b80a2031c0028035012a090c71d811d24760bf40858a0f14323844503410b80a2031c17e8095000a00d42e69223048638ec91d80110176042c18c83cb20b629fc9538a28821700d4004800301de00d404a82431c76488c0854127949e0bf4a9e411d812a090c0028e3b247600d42e692230012000c008806d00a2031c439808d023a4b6c52794b50176353208ec6710e5e0014a0b810b8ce216f4002923b0b9a0144063916f0b9a57340aa4035812a001402880c7021600d45228a810796090c71d93a2806b042c04a863b00da001402880c71c76090c91d8035000623049818b5f025e5b5453b9684806b025403682431c76011c1ee863b000a21cc43880e3006a1cbc5af8891111e179c37e80af03ca049c04686a1000a48ec02880c705fa2cf418d410b80da001402880c7151638ec06a81e91a3603ba079c92901390256085801100da03cc0388e3b000a01440638095013903ce079810b0c9e4f64008800500a2031c04e8af1108a53ca079c10b00a2031c079808d2a0e002408e40f380a2031c08580f3038e343c13240f382162564985865701e62a047e88c5481e72564085865701e6014406380051f7e04a437a96108253042c32b80f32e6a04a20aac3cb05fa00442e88995207a0c5a094c0051ffe291c52080510dea031a085ce3b00da0014028810b02521cbc10e94d502f6127c0aa8a4714ee2a0a0aac0d700da05545078a7f1452229c8128a8a82ab21143528051183104a602880050252031a085c00500a2031c08581298252291c9038a828253014406380050d4a211404e8d471159035e03b80d7142901de30c8076824f0644527406d8e6a0074001800900a2031c002806d025202749e680a1103620dc63080411482106c0aa804304d207ec1ae8649024e435c26181ff171e0104a6a81a90eee1eca0aac005003a000c02880c700da04a404e88371482002405093cd02c2093a094c01d000600240028051018e211c021812915023fb420d82432a6d04a6423804300da1cd400e8003000a0144063821d247604a452090e5141104a6002806d108e010c02880c7003a000c39a821d025205840aa8177150d05568668155140d058631d8735205a007402890d71782076c261807f020a2ce474c93bf0356152c3cb887c82ab24ec50c4129908a4274a6c8a2e80db01b44238e3b008501b600e800300120144063800502522914540841b2a6e43345b78bc90d3601b487a86432ba104a671d8051003a000c7038051018e00c4750412580da094208ec8730005035e3198a9280ef1874508405f8ce235ea002c05f0cce01dc02f801d000a24b439795c917a621cc06b8125103e035442380432a2a0924449888f03ca24fc77780af093e5734008811d0bae2a0450991e7152104966f6808c81af1cbc02888710c7640b44478c62800b017c00e8051018e035c5458873000a023206bc07700a2031c092824301ad049603b805f003a2f4c0928873011a007402880c719fe54fa092c07700be00745e981252b9a21dc04686a10251049602f887100be01dc0f3801d014e2f4c4398035811a1a8463384ed006a169c3f793150ede596206bcb11008501de03b8a8300be007455a80d7145e049450a96531526198c14741259506007455a805113e2031a06bc0771506017c00e8ab500a2031c4b7839d1816183c06b8aa1024a594ca898a150086070c61186a90d5605542d2867d0da905561af81c305aa165c493412580ee035c02f8c0b0c9e) (q (ReplayFast.packedGroup 6 0x238a048c2b9138d01de2e180a30cb501c603c8cbd0d6617a200ec01d25a101b608b933280d74ef453f4051800648b453397431519013600895ea80875a9c23740398ad23eb42d9402d8006482c567402b8006367470c4021818202b200ed2c70ade138c65a92cf228244c2004c003151a0b8c00840058c8e417a001c06b001200844388003009a023401580a70086007401684f71c7602540028ab5156240ac9654005805600240538043005a13dc06b80390f7a0c4c0028399004238ec04a8d6b00f2013435e808d003a370442184d701ba18849b240398042002401580a7008638ec01684f7012a21c4001804d00a200e43c084f9156100e600e80391a210146026808d001200ac0538043005a13dc71d801d012a319c6f68cc901a90086010801d01c6013404680431d3e37b2010c04d0056002402880a7004221f2026c877003a013406a803915c10136004802d09ee00ac0538043003a0134035887701c638ec04a950880d7014401c806c809b21dc0268043003a038c6718ab2809b21cc0018781290a00b2021c0050056002401c801d00a2031c05381bf049500e600e8009000a00ac02880c704c61a840469125037e21dc26f8042806b1004018cf6d1e6d0086002802b04d65cba00ec005216e00aa004c00500560e64010800500560024b97873d000a00ac0048401132222dc00e839900ee1ac2004c003001200d45508ce301c621dc00e8071000600c40048aa50f022f3a01ac01d00e2000c0188009154a1e0402880c70486010c58880e310ee2f3a018c01d005600c439795c88063007403880310006002401684f72dca16e45509205011a21dcaa04031800a00ac1cc82f4803b0014015839900620024001801d116e199401a8e130d8900d60188009000621cc01c95230a9200d201cc02b000a00c400480032e5e21cc04685bd005a13dc4c8864f0e2e100445b95cd073231d436b81bb003a4082018c00500560e64010802b000a0144018800310e65cbc1358152806300b427b95cd1c7e00b45548005005600c443b8039154e3b545164031800a00ac1cc802d09ee014406380311fda193c7ba88ad1816309c5878042805701ac0158011005a001402880c7009a21cc45b961f011a02449ce809d1662211c021838d16e647c438b9109148a28b45528a1329060dbc01f88212576094c18b876d05a20f2408a4091800a013445b802b005a13dcaca8873011a587c008811d01210136035802b005a13dc0018009155201342dc8fed006238fc69b90f8809b0144001802b0012291401684f7009a27d44ec404d80d600ac0018009155229140028051018e0284423804312a60134552406b800a367c1d2802b003a000c00480051176291403591f1154a014406383d705fa00b427b804914260844a418a2d06de543a035c00500a2031c1c683a3200e010a015c0f3000a01ac71d961f008600ac001406b81e602ec0028051018e01ac00e87352c8e4f1c07f406b817601440358a4f158e20ec59840e58b1a122a035c0f301760144601806b0216192430780bb005a13dc63380f300a2031c4398871011a038c0878819083a33f42d386a5024a20ec50c894502521dd43b988430d6a3ecc07295ee825333240164125805a53bc664410f90e2042c08780f30176049408e8ab0824f205c79d412590e203cc8388ab3023b014489680c6822b53ec450410b817600b427b8c671466042c43880e3048228d2035c06b0176312c51980f3145e288c0288115011a21cc601411580a2031c2e18233000a0144063887116d228d4b75804280d703cc002806b021621cc438832316d20234021810f20e22accb3d8a1a821f02ec01684f701c653bc0f9410b81e602ec0288c0280d702ec0798051018e2d0405d80f3000a000c439832316d201aa079c0050c7603cc0018b690086211c02880c7084e356411f40f38176475402880c7005a13dc002863b1ab221fc079809d108e010c121855918ce07a42d3810b12a62864319863b005a00fc157410b80a2031c43f8a332dae36ca079c0050c7635640b540bb805a13dc0028051018e1cbcbcc80bb116e22ec00180f3094218ec8ad979d071a07a4933804309ae211c8a1927514462f0c7b940f3800a1cbc01680bb116e000c01580431176014406380f3148e2ad46d886f110ee59a45598ed5022903ce002802d017622dc001802b00860e34613860f117601440638e3b108a450c0f48cf70b4e293443b9205011900ae018802a817700143978b711e6a00b427b902d29aa085402191f106a601440638e9f1a3900d6004802d1aee27ca016c051018e00b405d8a43006a2a440048003000a21cc04688b70022587c04e88451526392497e40bb800a00d40168a910012000c439808d003a2a6c45b83992e5e2fa4200872f0e7a06ec358864f00ef04d4195402d806a00440028051018e00b403b8043108e02ec2b68fa1013902ee02880c7000a0e8c7098eed000600c47ba40778be60012016c035005a00141c6873b244e01dc010823917d501de002838d244e000c00492231fda2a8402880c7193e4f32016d223008601dc0018035001200b455040779d3e00d4008800500a2031cb0f8897013901b612580c6806b001401a8f4b00da2404002406d800a3d2c02880411fe6271445b83a30732300a01ac0bb006a2a4c00280770732) (ReplayFast.packedGroup 6 0x67c0b5814f0a72196432e881f076e22ca0a7c19d11b6235c0cf816b0dbe26ac1df8151029e238c156828b03ae172404fc09f0cb10c7641d830d11721db445089c105de1a443378875033e03bc0e0877b0ef206742a78263035207c418b835305361214a7d84171e7e22cca3990630439098e944941d04c5053643a819f01de07043bd87790dbe06741e488990802042c15082fd063a1f1c3ae83bd077205344d5431d85fa043c36b8559103e170c4598129084e085c18e81688ab30bf408786d7200a08741208217063b4a2409a81a90e4607c437688c7063909fe36f824f04fe03ba2abcbc90251154e1fb880e84ff1b7c127827f0a9b21d40cf423f821608fc0528f19035109fe350819102d61de40ce841b1a3622bc41087c70f921d741dc83bf04fe15322a7c7c70f921d6c32e814f029a27aa2a6c14f134d152e17e841b115e1d741dc449b855e20a2246d33308835c1451b872b15350f0e1678c1a86bb05ac0b2876f01e50c860b5877102c90b8e07c857c84db045c42d4257881e0032119d77314450306573816906ba06a2049ce9f02d22f640cf4015802204cc0d381b101025acca928015165e011422082d3028221d40f6887907861f6c04981250afa08ca049cff90a4602d42d180c0802b5494b598133034e06b40da81b10102024c00a8437074252bc0a1826d0f461e443d982570a76063c190831284db422c37d82592d19095e17887b30fe60e84246818d0285024e099807f0102024c12b902f0e221c3c24d93b31ba61d8cbcd4093809e024cb0b40158362069c1368133035a020420b801505c6095e12b8259295d0b8e37f908f009e25b472382e32e39005620b902f0e221c3c24d801505c71ef40c791c504c509b60a1814105c609b442b4549821e004409486711cfd0a4e03982928a8b03f457e8463208d150e39b8c908593473c164884e80af1ce402b44ed8e6e13b207ac43301e9137e2de84de8a831cc44d44471ad2e11c229fc6570d2d14ee32b887c8a6f195c36045358cae1a52009c657002505b632b816c8a47195c2a7416f8cae05ba046c9f90119036606c808c82bf057c046451f8a8a023228ec68b0119145e347808c82b7056c046416782ce023228ac68d011914362a1808c8a171aec04644ff8d72023227dc53f011913e600b84f11b0d13d63fd87fc80af0e5402b44ed80ce13ea02dc01700b5138e008892289c321147ce40f5871603d211dc73f0475137e0ff92d689ab020c63944d190fe575225ac5c1126112ce1d995f0895f1cdc4e744aba9ae054a251c63d1ab9128631e80f6892f0904bc34495ae42043a248cf85033d122e98f815289132f8c079448184821e8223fc2411ef102d63a29194803f007c05a447b9056243223ac8351a9d11c6b84900085331d2c14c421f8e7e087a22ad38702a5114e9c48152888f090475044439e7e120213bc64704ed10f639b847e883b1cfca9a4419908e347220ac38126c9104e3e7962487f71d2caaa43f98e62250a1f3c73318850f96a47815287bb188c07943d3896605921e8c69122290f36251812885030a040b443afa72605a21d5ce6102c90e9661f810e87474fa40a9439dad8a042a1ccd71502510e36ba38190870f5be40cf4363ad4e054a1afd49302150d5e880813486ab50b4079434f9caa043a1a0cfa302d50ceea25819e864f471c0a943259eb203ca18dc4971c010a5e14b81a88633592478c40f99f8a0b4c1a980f906da0dcc4188a0f06322a2c115921d14fd08ae022873f04550c661698fc501f20db41148373141e20fc78c90552c92266c5e692a0862719b404640f99f8a0b4c1a98a4106f2282418d8fff062603e418c8a43008a1cfc5cc822b2bc6345218cc31b148e0c4c7ff8319129e3f141698323963627b218dcfc505a60d4c5208379233a282218cca411f8a0b4c2f78fff01f24ef490e8a4b149e5924b8443139f8a08a416940f985a60db41bc8a0901f20d4c1a7836d107e0b4c21f8ff4845708a4663822b219e3aa217bd2f10992191c7a987b285eb09bc9a142e9901a2024174815485e729a466788868043525c01042e59eea05a2001c00305c90b8e00183aa85ab000c58242d38006489214dc00305350a8600182a0859f000c87142cb80064c6a161c00319a50ad6001909a855f000c3f1427980065e4213ac0031f6109ae00182ca8033000c00c426980065c02133c003249509960018d9c84c7000c458425b80064eb2129c0032dfd094600196a8849f000cb4d424d80064fb2125c00328fd0926001923c8487000c429424180064daa11fc00315bd08ce00193208463000c9f2421d80064e52108c003275507fe001939683f7000c6c541f580064de20f9c00326a907a60018b9483cf000c9ab4075800601d2052c0030149076e001845483a7000c7a041d180063d8a0e3c0031e8507060018c64837f000c32641bb80060eba0d4c0031471067600189828323000c546417b8006230a0bbc0030ca105ae0018ace82d3000c533416580062b4a0b0c0031179055600188be82a7000c56b413580062a72097c0030ca504a60018ab6824b000c56d411d80061952087c0031555042e0018a5081ff000c50f40f380062b22071c0030ea9029e00180a715ad03560828c0e818f1a8405dc8770119029e0018aab0cfe00445d680a390f2067a04ac4250572)))) (q (q (ReplayFast.packedGroup 6 0x54a180c091021e01dc410881b00be03cc3b692f1064205ec0a9887518b62eec0f442f9855e0244087805f01e60be443a819f05fa042c17fc2db074d0be608882af0666024408781db00be03cc03b882110361db40a9815506420be408582ff06020c1217cc0eb101e23ac1c283c9167e222c86f866f0dee090a157c091021e01dc0c8805f01e61db40b482af05f6042c07580d110ea054c19092f102aa0c1c96382f8860f132c6c986f70607082407442f997f604a2048c05f01e602442e68219824a18943f5813482fb0c840be41d78ce203ba048c09100ee05f60a9887503ae067a048c09100ee064402f876d064219fc6d3887f02aa03cc085973d0e5a562462395df0fd6414a048c09100ee054c43a82cb032220840a3cb6f033d02ce17e854c813f131cbb8405580aa24e43c74095859634da048c2cb025201dc0c8816b033a55e41e2882102d6338c3e3809480ef2084413805f01e6027c08880b3021e01dc0cf82af06160c0c17e810b05f2054c190867f0122053c0a38129059608646ef414785fa042c4108147109d053e08786250a8204d2048c15305fa042c08780910c4a049409a82c901fa3a7419c94a6812319fc17e810b06060c2c088882102fa053c858809105920ce48e78e7b24b50246410882702520b2c04885f485f30abc0cf82fd02160e2c08784012a8a144c1d380af0402220c26083ad02520494077881b0ce234ba03bc87500ee05a417d810b00be03cc04f839707d61db457688832b06130437d82f902a501de0f680b3021e19c404f8e1f024a0b2c0948333022220844138077212e086615c90b109c2271a059c09f104e017c079816b033a02cc1838219288a042c17d82ff060205a470f82cb10ea054c3bf867507510c1e059805f01e6027c0f68219833e0abc17e838b021644f40688218860b04a402f80f302d606743b683211e064bc41e2813503ce23cc46240b3813e02cc28a851d03da067c157919305fa042a059c09f00be03cc3b680b3033e0abc17e838b02163eac7b6815324320be63968320816719bc04f882702d60674a22810b05f60bfc18081691c3e0b2c43a81530efe0ea204fc2f9055e07b417c8169055e21d40a9832100be03cc059816b02a619d43bf82fb02160c1c1828827033a1db4350872d243205c404f40b380be0be40b48305055e03fc413881b01e605ac0ce876d021e099443a815306421dfc33f81ed0166174409a849f1f2111ce67b812887e304a4165914e87ab16c467743098c1e099487581d085f305ac1ea81530efe209c0ce83090cde0be408582fd05fe0c040cf83f103d90be618483d502a60c8402f80f30eda0e0417c8fab0e5a486217cc2f901121cb4283430987aa054c190881b00be03cc226810b06120f241fe821b07fe11cc8a8810e88e7132c4cf8b82889b05ac0a9877f104e067417e82ff0602067c0f6867507e31a841d4c09f02a6206c239430987aa054c190805f01e605ac1c091b5065208041d490c906120fc497d844d174614ea226cb8b1ff213048d190e704860414300978287e30e045ff853a86131db40ce81ed033e0c2c184844d17160fc497d84150b5a1f3c396880887e327548d143a980be03cc1c08329040246d41ea8153064205ac0ce876d075214ec0cf830b06120fc4226c17119c20f1424788c487e30e0419491b517163fe40e883f1021e19fc59343f1840201e490c850d100a445a1d4d1b5070210cc5ff8ba325f62e2c26091a31ff21bec121880707510f56410805f01e605ac3b68875033e0bf4085840103820ef445088b9077f34dc0b243bd8a26082410382012a8a0e0420088911eda124c0448115234615bc97d86fb069a1cb491b405f8dbe093c02f854c8773183c823812486bb207c1458240866f1094172c9bb11550aae45c9384824304840ffc3390fa2371a0a8c8b907e209f422688a10f9e38ca02fc6df049e070402f414d8d4203ba02fc76d02d61b7c127835d029a05441d981ff0b9a1b5c17282ab02160cdc02b805f076f498461b873904525de40828e572c8a4a34081405f83220ecc0c780ff00be03ba19cc50b09fe00320c7c385109e0b248e780fd1d060ce202bc8b90802144caa280ef00ae22840c7853500ce08347b491cf28750ed620b841b24c2213c0c88381171a4eec28d43378252087466e42ab85ca0aac077831d8b7a19c414582b5a0fe03fa156c35306de413407f42ab8dbe07fc094821d2e650a2e45a8b1f026909fe0f281f1056a06a213ec8b91efd098e1b780fe841f368c0c8414f81ba03f40a741518dbe05440ebc191104207045b7415187660abc17e810b0b9a22e420091b50702144c450805701de063c29a80671ed208341a6943b01ba473c0a7d0bb0251053636f835d049e05ac3b6810f04fe22e443a819f029a22844e082ef029e0abc17e810b08ae0e0408a414f8dbe0d7413f810f049e22e43b6816b029a22844e082ef10ea067c0e0814f0216115c08a8353070209040b484271166109c17788b90eda1ef440584ed066d053e36f835d049e09fc45c876d02d60534450866f021e21d40cf80ef03821dec3bc819d063a153c45c88a10d2221d40cf81c104c621d40cf83d5061a22e445089c105de19bc07781c10dbe053c45c88a113820bbc348827d076a0aac10781dd116608741208217251e54e42769290829f) (ReplayFast.packedGroup 6 0x7ca05ec01100020874079824103be06a4087819d0fb22f04082850b18f2181c13c86411cf6064405283cb22ba02f41028da700a90816079876d0aa248220efc30d051a0a443bf82950eea054c0b28fe10e5a2f0410583e9020a33b474c928f06a6105c22d819083bb1a8402d810f00be03cc0ee872d0e6205946bb813483bb05ac35081dd032201fc02d80110002090410e810f01bf0d0c82882b480ff017c079816b0eda5cf4085807f0642054c06f819110ea07040cf81dd8796152a06fc05f01e6037c10e89db0481037e02f876d00fe0c840a9816502d6037c8684101839a04020bfc2292f35037e07980b30e661bec73580df02fe21d40cf842702d208a4b03417f882e03cc39986fb02fe4ecc7e3887502d2109c0cf417f81e61cccb0b40df882e1ccc20e84bd097205a420284270872067a03fc05f01e601fc014876d00b6043c00880df02fe04a416581250b7603cc3b687330df6127c1028029187609f20bfc4170e663f1c0b48427033e1bec0bf8ff9097a0fb4181417f8e66311c01482f103da414c3508c3b101905666f681ec80531ccc10e824107ce08a40148bc081bf037c0864029820a00a2086c2cb1159037e17880f30eda1ccc62388ab0f7a2034122905280ff017c079876d2e7a042c399805b032201fc78c816901be1c3a03fc0f32e7a042c08787bd2c921f3c03f8191045204340cf824d25420d4470780fe821b106c85f8bc901fe415409440df842a037a064c7330fa2089c1738713101a0c6c37d407f849601fa048c5bd03d901febc7816880b7017c079876d012205fc0a9832100b6067c02089d50e5a084c03f82f1016a39ac064810d02523a345bd91e102d104363968e6b188e2474829800d101a550c3de8b1102d101fe845872d033e01fc10081dd042208741209607251e591203fc72d042627540cf807f0252087410892192b1201e410d8fab191e46d41a980ff233605a203fc72d04261bec0868bc100fe14ec046410d80821cb46239053042609046c38211060a06ac90c407f8e5a2f04081807f015a178429d83390c0d016e0bf81530642024402f80f300ee1db402089d50e5a422c1f6821300b6311c21a905306060564183810d17810566845872d2d6e077cb22806902b20f1a183cd87060a043603f8163021a0f1a182d64905d2497a181c72d016602d4735843880b71cb410989d507da010410e805b02d20c0c05982f1016a39ac746815d01920b140568417086e03746ec8215067d0c0e02089d50e5a084c02d872d0df6422c0208303276658f46c3430381061f3c59d870e80b70fb4845872d086631bc02d810d078e058c0ae96492cda01a4b8e85891099084e26186fa82ff21d402f80f30eda05ac03b809102fe103458181650eea1dcc109849f01de09ac3508303035255342404303808204d42d38ded02fa03fc184908c842703cc07786a104261bec38085eb0e66079405781a90606042c454881502fa325407f430381e61bec39981a90bca183c206826b02ca010409a85a70b9a067422b80ff007e3cecaa98816842710042018971080a132c37d87010bd61ccc10591cd02fa22a20ddccf102d105fe048805f01e605ac0bf80ff0a2a1a84337840d008205947e5813482ff1454350840d02ca34dc0bec241043a04ce1c58dc281671ccc7784091816603fc048815300be03cc0b5887502fa042c0c8819f079604cc28a86a10a9504ce0c8819f083603bc0bf8133121604a2099c63d0566363c83180fd21ce03142798e99026614da0bfc1c1088e067a0bec04101d6034416d82131e8a3db44fb82b3074e080437b817f205d02ce048815300be03cc3b6811102fa042c43a8f6d016605ec020973d1fc2275439682011e661bec90c8c6309864a5409781bb03562f020bec09102a6064443a90cd033d02ce01885031e65024602f80f300ee1db443f832102aa02cc3378881110a05f4181809102150c0e0c8836b062e079484542f983da067a0bec0f301fe4bc443f815513aa1cb484586fb2a72130c14f80e900d2095406782b3205d02ce190805f01e61db4182887f02aa0246020973d060501de02f80f302d61db403b809101fe05f418380b305f207441848f6d02a64bc419042f98322206c0ce83370836108c0cf887505f2054c3bf81c313861b3a19bc1911042206c0ce83c5033e21d417c81530efe222c1f1833711ad0f16410881b175a054c0e088ac8167024407f8077032202cc0d4805f033a157c1e2819f08360dd40e1921522da443c22e83cf00a90f1643a8153075319d40f64303a1162754396830286171a840f6430782162084059881b013a067c43a844c860b042c180cda703210be63be82b190ea054a0bec07702fa017c079809104ca043c413881b0eda1cb437d849f0562081610281528563209c40d81d70ba1081633f85d08167024403b8191104e206c02f80f30eda02cc1908745040a043c132911b0cfe042c1038d550e05081602f80f301660c843b68c3500be03cc05983210e8a01dc11a8191012203fc0b5876d021609241b58c1d040a0ac403484cb0df50ac63be877f0ee203fc0e1819d02e2237c48b82b08167054c17c80b302150be602f80f30eda5cf2157c63909921364b678f531eda313c033853e81230abc02f80f30122043c03b819106020be4465810b05fa067c0f68875257a)) (q (ReplayFast.packedGroup 6 0x3bda154c2a902a607d40b2824100c21db41738ee905a10b9e86888ad018e05aa15ac4351b66067a154c79905aa018414cc16519e215320adc1cb1c1603ec15494bb036d00160ad806105360a640b2810b06b203fc15a81350e9600141a782e70f320b54343847285cf1db46c18152856b0a643b682b50f3207d40a982b9910e19d405d42b582b60a64030810b06b20b4c1a982d516060ad415c81530eda01847748299048222ac168c42705f10ae60b285a701fe09043b68ba90f5a073486887ed05a202c215ac1f52f6e109c2a6429982b61db4030835b2e260a641ab87250b4e0ad43cc90d50fcd0ad60fa921c85330a64030835b19a21db4169829b04ee0d3c15a87991b06294a15accd10536056cb89806106b60b543438cf7148d0a660ad971319a20a6c1698ba903ea1ccc90e8357008a0fec14c840f00d10ab66c883568477101408f415b8f661e94120829b0e8a0b4c178806102b633441ad8c4705a60734030835302f3291c5e48b7b082e28fc1f6848282b70d4c085835901fe07340588c47021902c620b842709060fb40cf4061853605e411d8a650e8a0b4c178806112b628f41568a690162056c3de880d056a03242d981950ac2236416a42b581620a6c0bc823b14ca1d1416982f102b61ef4406858908e1056e058806102d20ab414d8179047629941698cd106a60ad4472815a856b05a466882d3039602c403082ad047629940bc829b056a032600687452c92032417489d50b650ad614d8179047629943a28c4719c60e620adc74505e2120c15a81d5188e056a15ac9ed02d1056e34d81d50d421d1448e800d01f606dc303860d02ce056c31e84f125ee01a426695aa816305a415681790476299466882d30eda05a45348a3d106202c417942ad853605e411d8a650e8a0b4c178806102d233442258ce50f4601fc0cb4291a77a0d5211dc06106ae05a490f8a3c82f305e41aa419ba43a5c4a0bcc06106ae4ef40b44061857205a4668829b0d0e07541cc81170e7e01841489713147a0dcc41f82d308960fec020834f038a2d8445486cf02f21f143e1819b0ebd071620284b880c305a4668829b0d0e0b4c0b48cd100c207340e5829b008a0d4c11d83fb0e960a640e2806884770ad40b44061855a0a440b48cd10536011416983530e7e1a1c1cc82b907f60a6409b804100d2103c25c806102c208ec24342b982d2334414d8687056b045c14882b12e250ab60b482912e26334414d82d304ee0d3c31382ad0563552c1aa42ad82d2334414d804506a604dc0b48cd105a60a6c13b834f0c4e0a44022883f0d0e0e640ea947500c20fe48628100852305a4668829b05220bdc51e883105a60aac3d1876d05e50aae14a875105e20a3c406429185a60a6c0b48cd1052a0d4c3a8804505e20a4446942958f9e087a148c0450ea25ad4147c5af043d095e0e59648838b5e1412b419791720bc484887a912f225c408f406180225c4c030839306ad01860e2858b069e167466181970536334430d8045069e0d4c6a886a500c21b4c33781b91d9e0c4a0e2d7130c3607144f18354838b0a6c2db85b50e96321a0cbc61b0bde20fc06e819706b6075484b41978bde03747ff909680470114088844b093e1b7c27b84a7212e404c26b852d0b3a155436686d300461a040cb81c4851b0b3c1d7835b06ce0e741c88a192a962872126c63909b24b1c2758e1d008e14ac2b5858b0b6909261868371052d02560b5809502c908663a58004840b48a4aeb834a82c702340b1853a83ff0e14ac141f38e5a2f020efc42d11c507761ac80fe8277043c3388d7b0321037e7fc958925c901fe649905280ef3934094405fa5e21d141788feb0df5008696384c30c7a4b1c8dc856f0a7e4fac0c282010041016e426880d04aa0fa202ac05f01e605ac3b6807f035201540858077033e016c100908b0dfa0c840b28b030e62054c09a81bb0a260a3c0c840918e5a45c437d405b80be016c0878055021607743b680f30122082484586fd064205943988153026a07046bb409180be05ac02d810f00ee067c0ee80f3017a0674048832102ca2c0c0a987750ee607040778d770b4222bc09a89ab0e6205c425c409180be016c0878055021601dc0ee876d01e602f403f80110e5a1bec24f80df01221cb437d8c471c8e14ec090813b033213ac18d8c7b060a142c04683128333361cb048105082904ee3968c470df60554aef90df0636499a06fc0f30eda1cb437d849f03ba23e407740919a7604a203bc05b021e024403b867f056101de02f80f30eda01dc39686fb093e016c05e93a7021d02f6087821904c9015605e819f00aa01de19082b080ab1db402f80f3017a067c186807f0352016c087816b00ee1cb40ef8c4700aa090412682ad211621d40f2815303da037c124950e80ab017c0b5807700b601fc05e819f021e024402a412189f207fc63c40558616077c00880f30e5a0c340d4810f033a22a445682b90f7a1d6c3e3824527421c3c09a8205042a189493d80550ba226d436786cd0cb203fc0cc850102421d7c14d813a83bf043c0088129059608742dd88a90eb220a202ac7d9033a1db4337867f02a6015415588d1032102f602d810f017a077633f867101de054a05ec05f01e601fc1d9830d03ba02f439681de817b01fc02d81dd07660c3402f807702d602f40efc32101de) (q (ReplayFast.packedGroup 6 0x10d427980bf0e720316b24870c817f008c1ab801503ea066a058c02306ae18c414d801503ea00f41e4800502620b4c1a980b1090a382c0b096490e72306c0628c47019102c60118357053600540fa82d305e2066a011c2d3053604c400282ab2e2601841ad8687148e186c011834f00820ac2011c06106b604c414d8687148e186c7ff82d3000a0aacb89873f002a294c0fa883f0cfe11dc1aa80231a75017e14d806106b604c402f83570d0e2dec523405f81625c4c02f8d91069d02c614d800502620b4c155835705220b4c030813106b60a6c00a8a5300be0d3c01e83c906a60bc400282ab0e72189c33f80b120a6434c40640b187661f3c99d880d0906167479e405f80c2109c02f813105361ce4030835b18261a6c2508ffe80bf5c4c030835b002a294c0fa895723de02fc7ba401580c20d6c00a403d807a0d5414d813101b20a840588687076100f614d8733007a017c030835b018e5c4c86a887100820b9a063c0050536036402f87bd05a60bc440588b9018d036602f87bd007a0a6c030835b000a04c416983530e2e031402080b306ae1bec39284cb149e01a4178880d039a414c6238178818b1c5c030835b000a04c414d82d306aa0e7438f82f1101a0a3c1ab405f80be00f4030835b0e2e0a6c41f800502622c444548a3f0d363ffc350863d0202084c735949701b2031405641018e2e01841ad813101ee0e7202fc03d053604c402f81f51836045c318868706ad031e0fa8c1b0262045c31890c306ad017e14d800502620b4c06388b900be0a845a48357011f0a5404740c780c20d6cb89887105aa21d4080403d869e0044030835b002a4544529401590ea2cdc0774005807a0a6c1698131002a00141aa835305e20774058d3bd06ad00f6169829b0262005410f81530eda00f46c1834e807b0b4c14d8131002a09041a982f100c200f43ca8797039a02c406388ac807b0b4c14d8131002a0904086817106a6001417881dd02160d54150876d00c20b5413a803d1eee1bbc38b81e504e63a4c111822709e2497c08fc0c5113900f609a82fb033a0d4c09482cb03ce1ce441486ef11e6171c01e410d82e20b4c14d8131002a087c0a98353000a0bc40ee813500c2042c17d819d06aa0a843b6811f0ff609046c1810f0c7a04a4165810d04ea20a42e285c70dde00f60f281eb04f622b4464803d085a10bc4c589a6821b0d4c3ca8797039a02c4086411f85a60a6c0988015043e054c08582f1031a1e5c08f83ef04ef067c37080ba831b0b4c14d8131002a087c1a9800505e206345df96ed027a019c39c88d2831b001416a82d3053604c400a821f02a60d5420b8da9021e18f474f810c82e30d4c169829b0262001400a82f103ba094c0c6863d02e108ee48e833901ed0636165812904820d4c169829b0262001400a806102160bec17881dd031a04d41aa84a5095a087c0a9819d05421db411d81b9039a55dc36987970a020b5413a89d11052236c2e3829d0dd108ee1698131002a0d4c12082cb04762f34083423b85a60a6c0988005002a087c0a982a105ed087e1788979117208ea0c6c131002a00141a9829b05a60bc40c681dd808a1d4446982a704f50636307800504a6079c0b8c131002a0a6c169835304821ce47498c47123a13c465c800d0c0e227434d80c51152088c5c3413180c233440ee810a802b00143b6801502ca04c409a826902e22c0c6644171848200140988269002a04d40b283550eda018414d823505a60bac0b2810b033a112c2d387f110e2054c89485c11e060b7a09bc2cb03ce1b4a098c241002a0594085800506aa0a84030829b026204dc0b882d504ea35bc787876d031a043c32385150d5d06362dd8687025105c614d8061000a0054438813082b72dec0944137802a09aa098c68702521ec45bd80a2802b00141aa829b2e26005434381172a9504066788a3e802b5c4c00282a105a1001614d82d30552334400a87911cfa1e64b89827705360aa400a87912e260b4c6688e7d000a0d4c1a782ad0e660114bc281372ab200341fc8e2102010056098829b00c20aa41ad8cd1107e0014169835321aa0bc43a287b3039a0ad40ad801509060ba40c68a3f0286109c4568fff19723a4a00ac745002a0a4a0adc35305a60a6c0308005055233441ad813121aa1e8c52982b50f6605c410f87a505aa1f243e3836708960bcc00681950ebe0c0c1ab834f0c560a6c16982f119a206fc33f8ccd02b50c0e10f92850f661d143de81b1037e1c349d092c9009e096408042f78eda3bd2179c29b02621ef4b4b42b58f6607343d282f1056a18f40bc42b58f66033c0e681432f4a3d4c08386f9036201cca984131856a0d3c098804106ad04c615a834f00c20aa41ad8cd105360b4c1a982f30f46294c3d980cf03ea1d14178876d1dd2145c2f585e70df2130ca98827b044604c40af80ac85e70aa43b697130e4a332213bc27705cf07d4168d21d06ad0ad603082a906b633441698353056a1e443cd8e7d0f3207345968417084e28fc1f68161090d0ad615a82e705a20d5a173c2a900c20d6c1a982d319a2105c2138a3f05ce0ba63d981cd07de041a173cd912e250b46154829b19a20014169821f05a21a1c1cc42d185520b5467b9712856b2cb4154c00500c20a6c169835302160d6415487a30f6607d40a980ff0eda0ad40e682f10eda) (ReplayFast.packedGroup 6 0x203c0768099025e179c069827712f2203c06b812f0522009c631429181ae553c4e4932e84ef20fc13b428f90b61c5c1349247088109de13b8a8915065384545427784ee2acc55a827ba3c629c213bc6ad12162dbca1f94e114f109ce134885a84e3247c42d41c381da054643a80ef28b6553a076c87101d903c606880f081db06440a880ed1382101c0e181651eda52dc0d480f31b9205aa0e1c151032203b44e08407101e03fc0e185150cde1a8413881c70d9d09c607681510cde14544e08407101e064407f81c30d42085c0e886ce84433ccc1fb87ad099625f210ccf2902690546076815101a2154c1598129033e06448f480ee82a305440cdc191160621d40e08c99033d065610e82cb02df2dbc2a6415182a2064443a819f0836085c2ab4151832203fc04c815107920fdc493819e82a3054407980ed03a204d40c880ff038602640b780af032a31a40d44195815e08d41c1807520160d320b7c13500aa24242f5832f0352127c0f286ea82a3074409a819101fe070c0768099172206a401f92110bce04bc3d189f70bd647ac37b84c3243206ac0f94119826a09a466440ed82d206448cc80ee8133026408c81e101da1a440cd835310ea0544077816f1e2206520f5c1f903d506561a59253020a0034690839f00f217843008bc682df019466a85eb097e040c7a880ad27fa05ba0a8c3530336026408c8151082e0d2c06e819501dd05460a883791336304a0a8c151142906560e3819506f228348f48a14832b20fc4cd81479bd22a0a08cc0ed0d22066c1a988eb01a2203c0a381f90bd612fc8c680ad1c2a04fc12c8118828f03b434880d101e20264968819b05b6154c0358377145e289c352841b182503c6262899681db02640cd83531e66203c195832901a601a410181e08133066c0c8814706a603c406e821911d6203c15280991ed20d3204cc21901a2066c40788eb054a27042048f330aa6044407880dd06660c3411a81f906fa17ac48c84bf11c2026405680ed032a05bc07742198336064407f8375035203c406e8c36828f0bfc07f837503525304103952f01a63e6c79940f18322066c078814703520dd407f88eb01a2203c32382a51e662704773414786a6066c0788219138252240a380d300d20f4409481c7108603ba0a3c32b0bd6131479940f1828e04a407880ee83ab143403c40f1833606440ea80d1009221d40784219880e52da078c1910336075406880ff06ea06a41a9821901e230dc03a83492ef2395c94642198322066c0ea80d101fe0dd40d48353081630dc0d48105043201d41a44219868e502422241eb844234841a6827103620afc22241d586a60cb419582a507ee3ccc20489c10566179c2f580ff097e0dd40d48cd51ea2040cbc6816f0159051e0c8819b0bde211407786ad1086035c2a98146836f101c660419b80a203049678353033606b41a9805103360304967819102522ee40cf41ada8b6304c0d0c2cb13360d840ea419b87ee44f2035c19100d62a1a060c0c115d206420c6c1a124010426117810882f305a4120803c82e3100422b416790ea07a20a8c6a5182504f6aa780ee80270fac1e3801303d904c6069973d0e6637ac26584c300d201e411182a2821b1cc42758d8682033b6430240f1a44201e2030d48d0f65017e25f82f10e7220349d085b10ad6090a00ac061002a017c74f80050596379417c40c983960bc44099539177e15ac0da81ad062500f66dc819e800b017c14d82d3007a018400a800502620aac09481e72979017e00a805f10e2054c085887904ed031e178873901633e1c2b0857901e1017e120805f007a0014098829b05a60d4c06380c902021ef4b2487d11bda03ec21b8339016104061a982d3053604c4002803d00be031c0648151002a054c0fa873900aa0bc406c84351ded0366279870c8193054439c82f10396592440680c90b1614dc0f640c98e725924406870d01ee13cc2bc813d0192019c46940c785a60a6c0988005007a005402a819f01b23dfc12b80c681b3042c45c8db302a5031e0308015033e109c169829b0262001401e87390482017c1788f7f102654e45df87bd2c9238c42b581b5035a5e9c18940859172119c99d8449114238cc93f405f85360b4c01e8005055604c201ec015007a04c414d805f16061a1c671812880bf00f4098829b0d0e005402f815302ca07d4098829b007a021410c83550f020ae2042c0150252017c0a981f502160d3c09285bb0cfe1754188888a80bf090400a816510e2070469b82d4807b00f40778015007a21d40cf894700c100f6120801502ca0184085813105a600f402f86ab0d52021417589a6810b0054085815302ca067406386850d060212063c0150216054c0fa8165033a221c3c38789017f3c0c4d140b182ce06da02fc165026a169c0a9819d1e061b44341805f010b27744d1405f82ca0bac78984b7115100f60a98f0302ca0444225803d0d561aa4175875e807b0594088844b00470bac78988a90f861d7a00ac01503ea008c1ab819b004601841ad805f147e005401e83c90536001409882d306a60bc405884351c16592400680c9044e4624042953081630a6c39c82d305e201841ad80b11ffe008c1ab8631007a0f2400283530f9e20342ce80bf1e02120a05fc06106b602c46168a46816301841ad805f147e0a6c16980b1086e))))) (q (q (q (ReplayFast.packedGroup 6 0x38c9cf84171e2a4ffa0fdc28d052a001402285132a8a1004106829f07b613cc14e860f04ca0744a2b84bb03f50a7614a882d07850a56002828d008a07e6aa2851303f2498461b97750452105c97d84ef1e2a1c52148ccfb146503c679f8f1e808b0a3441f800505420a444388295158a0a7453a809d07160a84114829b0e2e09a402280f11d550a7641f8e1f2ead0a5614882a1051a20fc38c82950536027214ac71905220a841468005053a0a5451f824915ed0a7638c828d05220a8414dc83f20aa045c42842959c3e0ec2149ca1306e62912148c291064a28646198a4a85230a440b98af685231c6415083b1051a0a84951828f83a2306a146c87104f721d40a6848084ef1a1c13042738022073cb55857d2f2a0eba138c635143908ae1468c1a83371a84240418f8e7e3d6a0bdcaa90c562a6a0b9cddd052d05be31b8aa9075618ac3438a9a817b33b456c406b802a00c201ac035000901961c187ba80131f347684005800a01ac03280bd00ca001408780ef0ce216f4004806b0f4600446aa8b5080cb01ac002806502a3099413787eb0249019643a815101de01ac002801102de073c2be80f902e60d4c03287bb14fe1cac5144173907e1a840bd416f907e30220a3c6710d42553c36784510af904ee0f0857c80d701ac002810f01de19c42de80f302de051c10e813b021626d41ae80fe82771a84002813b01fe415443a818e828f1a840a3416f8d42090412588ac828f05bc0c8406b800a00440a680ef02e62a04543806b0c4e33cc2be8a2901f2553c2be883f082e498452b96ad066a1a1c0a3417381de053441f800502e6066c5524173800a00240a680ef02e620fc0cdc6272a8e05ee33888ad08a21b3a0b9cb6b002228b465393bd1846284c5488a5b071e08a42a1413d9cbe04d2060c117039d00264388008804f0b7413587e88013066c41f8009214a0534454400982e60014013817b0182551c6a296f30c4e03e41bb8717045a04f43f5800881830044653921d14262a443438b1f145a030436e413d97521eb42048521057a2892013c875004e04f20bdc87504e105ce0028875045605ec139883f0c4e05ca115c17b045609ce54593e1150d05ce8d493431ab60b3c38c90a702e508ae0bd822b0c4e00442be93431ab60f4c58f8a1c845720fc1158271907e514c1388cf704f509c6992827714f109367878a4c845742946384221909e0e142a241fd86c2296438f8a6080cb0d4c39897731f8a07843d783a700ca12e20f2c14b032505feb9f8aa882f720fcb0a932282e7125c6d1814b1419016e840810a8013004465181cf0afa1c5c220836d226e290a003c7332e123f1c166817e800b05ec0208871001221d40cf8007021606440bd817301de016c1a9800506d22cac0d4405b8d42106c08581fd032a27547f0872d03ca311c2d98d972f6e1ef402d8ed083fb1a8420d87a3032b2c0c4574173832a002600380f9107e05ec0fe8009148221d4535800102e629fc4f7822082e707f40038a4101f205ca110c117173907f6003817b008207f47f081e5044221d458980f906762e72110c00710ea088451f41fd800e03e443a81fd0443106c09e41fd947e29e423e8a6c83870d0450d8687146905ee43a817b038606440cf841b03fa03bc350847f03ee22ba0fec1c3032b06540c841c382f621d40e180ef0d4220fc454847f03ef1ef40e3cb631c3a13ac58f81051a5632dc29b8103008e3d320e1c00701f20a84130417b90ea05ec07781c301e6001c0e3810b0322067c49d81a920aa433407f41c78d4211fa0e1c06b10ea03bc41f81c31a3629b20e1c007054203e4a7c417b90ea08740bd81e7000e0a84171417b8322067c1658b6e82970e3c11540f18e2e0b3c1c78cec81db5ab49b383dd0e324bba04cc0150af900c65ce885b168a293a007d77d0251001e0038f330d2203b400792d101e2088404c81e70386216c38b9525123d003e0038f3300620f440e3869104420fdc0768099001e071c2be882d029500c60e180071e661a4411080ed01320a42013c41b14f1003e004857c800f21c40768007101e003c28a954f10ea516a007c0072912009a003c027001e00c40bd85151382001c31c85e909760cbc0fb81fd02062d3c30380ad09ce06bc29b400782f614543378027006203b404c81c70afa2064003882d264e19620bdc027001e05ec07680ef0bce17ac288883f1f1e06de3de8dec82f700c40bd88a11d2e17ac19784c52ec5003e00785e3004e06dc10b802703f718e4275824d0e7e0402007c02701a606dc1e880690c72003c0fe81fb042e3e642758d2a83f7009c0db86391e8e003a0dbc027036e00c6018957502f506de43a81c701da02642be882d0012052e5588d0f14e9009e0138f6d138203b404c814b01a2203c0db891f00d63bfc75d882d152d052e01389c11eda03b404c81d1029652dc138414b804e3db44e0814b03ef0cbc0fe828e8297026407680271eda0744139814b1382177c0248ba509e201e40fe81fb0e7207da147c32f04060b0a0a5c09901da009c7b6887503a25b4a013c8710386203c0e8802701de21d40768099051e0a4c3d1885b0afa1c5c40c80070df6318c37e82130bc2080408180ad02961a8432f4293901e0a460e8885b0e2e08e448f428f901e07440768099051d09de5b790a51151009e07788750386) (ReplayFast.packedGroup 6 0x6445c84010f46228443a80ef002200f452d8a550d42306c38b872b2b121bf42838a5904020224086835308bd01fe002806b00ee024c43a80ef007a01fc04cca25128e289a03fc07f06ca12c414a409384ca00bc137407f94c252b452d407790e2024c03b807f00d605a40b58299081a0012049c87100ee042c01e81a901e60a8403f806b002a05ac04c827500aa03cc0b4803d035203bc3508875033e109c72587170e4604d410b8b5b012501fe03b801100fd0266838816480ef001400c8099081a02640a8801100ed0266035803d054221d470d8099019629d204cc875002a00f40658a270e42310203bc09900d7001403588b900ee03bc2009545070202bc0648011017a043c33885bd022a1e8c45083bd029e175208ac00510e2015401e81a904ea04540798f3f0bfa104c09a40bd80d601dc00283810192144c20088b9017a045c08c87a30412228404491db0a0d0466035807701de3c4408ac0050702144c20088b9007a146c24282ef1ed102f60358077000a0e040648401117202f43d188a1077a39ec0f940c9800a100445c84571f56172a05ec06b00ee015e00283810a2600f402b84f5017901de035800500ee1034035807701de045406487a316a2127c2a4411580d601dc0028875007a04540358077000a103401e80c910ea09240658a71108229ba08aca3f013a103400840c980d6001403b840d0167001445c803d03e63f8421d81051d32082c66c8e7b00c63e7c13c407790ea0a8401e8e1b00ee00f412480cb14ea1414513408f8c1e09941dc8afd01fa0e2c231905080ef0a84438810b01e609d403580ef011e01da054d07f021d023e047831d021d023e01e81a903e221c402a821721e204d203bc54d01de0bf403b408b9cee04d2042d07102d501fe0b3803d807a08740598005011602a43d18745212239ac45c887105e2324c82080ef00fe0214602808f12e2148c45085290a6a56e4b2485a3030a317c056408f800a22e410f808e815302cc054808b007a045c04282a10131021600288b908020e545c4844f08da21d40d38979010a001417888b90ea230140478971022902a605480b302d200f4094810f0116001445c82cb01921ef47bf821f229e03fa064c03d059621d40bc40b381164a2400240a98116001401e8129117221d4077819f0d5a02a40b484270e720b0400a81791b9e024a054c005011621d40cf887104ea0e24059810b05420bf405440b3800a0bc445c840108ae01f43d48114815300f403b80ee8117006401e82cb10e20efc0b5403d823200f400282f104821ce495182a2807b001408c88b905e2022c01e87a30e8a424403f808f015101fe00288b90f4601fa054c119011600f43a287a3000a424445c82f11926410420696490166414c0e281968117001445c8401072a113c5c4887508da069c4bc832b017202a40558221010900f6002811905e222e439c80c9042e2474623808b001a1ef401e84a1036a527a01ec739000a54d443a80ef007a074400a82a1052a0a7413e8a42853b07445ce403d90ea05a40e0803c8193046439c800505e222e4064868709d630144b881972c922044b4785af0019065e62f909304f1032608c8739000a0bc41518015019209bc0cb8b9d1489065e064819702310a56530894714e909f638f8c1a832f0014178873905460054aa340c9800a0464178873905460a7415088b90216043c13a816905f60a5410f819704fa38c4b2488290b7a0322153c21508310a8e1c490550092322214ec00511721f343c98f7e851b332409a4119823221c4003828c852b043c07f8171a0fe03ba08cc01910e22c0c02a816500d60904951811880d70064438816b01de00647878164808b0e5c0e680cd029100660028019008a01ac0b882952a8a144c1d382010f5a030c26086fb075a1c5c0604295808a01ac0b88005005e0a54220804c82e305c400242778882073a029d0b10d9a1b3c1ef80530ebd01ae077827700d62aa43138a4f002200640028fc10afa28dcaa6801484ef01ac008883f04ee027443a8387053909de00c827705232c6c6f7427780d6011400a81fb002209da0fdc01104de15f2035c005008a07ec00c8041153635b4318806a849b110477f41fb90e220fc0fd8831049907ee350801910e201044f6921d2c6901160228a1d003200141468291095228dc1bd8513040255141c0954715523db47d581fa808b03bc1468005008a0a4400c84a9107e21c435088a90f7e5854bac8a34852301141328011052a0a4214ed023144d0a5614680192a9a0012148c1730af901161468019000a0114aa2851307023db47d5820103f72e2c03c839f037b0104097823d0a7a035679f8204808b03bc00c8041008a05cc01840458d420a341918018806307440184019800a0a340228ac7105a035400c8401101e2aa43138af5153602ac1e14019808a2b1c5279695000a011414680d507160064563887120aa2ad456686d7105a06f491c8aa8837b06f46b641f984d2306a06ac045158e20b413883c3051a00140fc8045143a3bcc5274045851a0014022840101aa203c0fd8aa505220b3c6a24291800a100440780110156487454b41fb800a0114200828d01aa203c38c82f5163e030206ac295059e035419282911431035614a882d059e0ec41468045000a0a541c081fb045e33b406a851b069a)) (q (ReplayFast.packedGroup 6 0x2a40a9823103e33ba40f6414f8152096c0a9409990f202a407991810216054c0cf83d7013227f413f82110e724a2488382a702d1026605481530216067c09a8231000203cc3ec844b0f1a058c0d4821103e205f407f814f0131058e17887390161001600281628043001401042a9800a14ea053c005014d0a8600283e480070014001429d800a44c214cc00509550a56002964085270014251428b800a137a13ec005092909ee0028362849f00141274275800a562a138c00508a9094e002899c84a30014994423b800a114a118c00504610846002821084430014a1b421f800a4ce2105c005288107d6002938083bb00140fa41d7800a0c9a0b0c00502c10556002815483a700145344153800a054a0e3c005151d07160028a208383001455641b5800a2b520d3c005153d066e0028ab8832f00142084195800a1ee20c2c005159505e600287b082e3001451d4167800a29f20a7c00502a6042c0cf83d7033a0534444878d085105361eb86851b49026601f8098823f00142828a3a815300140548001046201ac38b82511eb6098208cd47714fd0436210849881ef247c4cc40a9800a03dc05482310232098477f810d0af90466002800104621ce406482170afa183c11d81d081ef000407b8ac700d6247c10b80c8822b02ec21840f7800a08c400c80c9012201ac390891f218618d450340ef923e3bfa054c005015203bc5638739000208c40648f5b29f22a5a077c005015200ec000823101de3bfc2be871f01ee045c08c8687022a09c208cd2bd14fd045610b811681ef00141188eff0e2e15f4054883f0002045c07b810d84d21a1c13840f78c1e3d6c0e88ded074203dc74987bd0b2a13c4702811f0a6d02c63b680b1086103be002823115aa3bfc2be871f153e0e8c86183e48193001411882608153001411880a91dd2001424540a9800a08c477f800504620c9c167891f08624604130403b94962bdc06480a91496000401d806b0e3e290c5208a3d18462c64287403b800a293c525806b0e3e290c01d823101970d7c2be40c99496141451140a994962bdc0028a4b046202a4520806b0e3e290c653857d14122c7c0e940a9949e292c9448a230e4201ae002846e8003001403580f302a600040b28781021e08c466b407f800a054c4a982f880d70014000806b148a0e9403f80150526092482a8125267101fe0358aa500022bdc554406b800a00040358acb267e292c6d38a872a8e0054124805d09661242035c00100fe02a407c806b05e902a622c800500020d8c229407f800a294c9ba8a4e80870014021406b8192005200cc2cf1dfd000605480050032005403f810f01e608c40358253000101ae0028019002a01fc0a9810f0cfe042c118841d03520dbc07f8b1f024a01aa00cc00500fe054c087867f0216006418040a9800a01fc0c881530216006e88d810e8033001403f810f0152054c33f810b0462006400d801f9b5a031a00dc00502a608c41704019800a043c0a981350c4a094c07981a9003e032c2de80ba8003001409a862502a619fc0858aeb02520064000881f1ccd00060d480010036067c70f80fe815301fc08780a9024a00140a9867f0462460402a8886807700ec15540cb800a01640a940bda3020b82054c00502a619fc118806b85c24604035812880ff02a403f80f9002a02f40658a4a817b01fc07c8015015202f4065c249003300640248229063210ec95040bda77a290a03fc005015209bc03f40a9815203e400a80bd0192291205ec0a9002a03e405e80c9149502f605480f9002a02f4064c41d049102f605e8015163e4a8c0b940bd8c4e03e400a8a4719e642ec51180dd251502a605480908167430c13240af8c4e0242054c26521860492048c00500fd00ee17883a103b9007e391809103e20c7c83d86db0db200ec00f40918f1a359a03fc2310af901ae3e680bb11ce3e3a02bc71f152100f620c819e80330bc439c8c8a800b00f400c883f0352015c0b2807f00d6001400c8057048220fc10e8165007a0b3c054887101de070402a8b030122332420b81350a363d6c38381c68153006441f806b048221d40cf821d076a0534438809180ae006441f819481172c0c3f3406b803220fc01e81a900d6015c0b2807f90e201540b5808b003208741208057048a13ac398961719b6166409c8ee080d7006441f810b01e600f40d48057059e21c402a92ba80af006400288b9048201ac20085130702015c3d1872d0412228403bc5070111015e00c8005048201ac1c0821d0192015a035c019043a0014120883f00d605f4059810f01e60064120806b107e207c10e81d7051501ae00c883f000a03fc03580f3081a006441f80ff01de02a4085406b803220fc085887100aa00f40d4806b021e087401992ba80d7006441f8171021500d60488c7b16a10066438807700fe01ac0028019006a22e413d401981de0064035816910ea251c0cf40338e46085c09a401980fe01dc035803d003221d406483530065026648a8ff68067026435080330d423dd42828a74813328942828a6080ff21c4077887500d6066c03f806b0132001403b8401007a22e43d18fe111422d440488201093e31ec0868548813321c403f827500fe043c035801101de21d42de849a80ff21d4077806b007a026403f800500d601dc0498011015e0d942be40af800a) (q (ReplayFast.packedGroup 6 0x29fc0208a81297e000407c80a900362a2c018872514fe0104540872714521a1c8428a0e8117006c003c0bb000d021658680f280eb3f4c5544031800203e4011c1dd1dfd00060008023002a00c400d835302ca07740b08085043a04a410881a903d201d421991f917fe110c914822f231a039427781b9025a04ac04581350b4e04da045c7311d6d0216018800100460054085815313b606a403a8e1f02360a340cf40018062008c00a8001043a0b2c045807503520174042819e811700c4000821d003603cc01180150216112c0ee8111012a022c04cc87903d1022e199819d02a608d404c837e800300c40a9801b02ca03cc3c080010046005405f813504d2169c08d80750352061c045411b8046005401881dd02fa415470f81e8817f008c00a803125462c7c03a81a880ff5524087403d80fe1ad419e4023803600c40b2810b0066008c01e81db033d00f60a9828d02a6087412089db03521b7c0ce85cd02fa010407f81d1026a05342d38729007e0b647d9803d2112049a01ec8a30f8623da011c1dd0062008c0f4821502b1008e01881530236043c33f803300360594085844b007a04a41658125042205a41f891fb00461b3a01ec0330062276c0b4803d02d22c4405f403d803600f208dc0310066046c0d481dd03d2085400d8165008204d4394815310f20c8466441db8036054c0ee83a903b50856018801b05ad046e018801b0066042c08d812919c600c4085801b0066046c1658129042205a46f282d7033d08466999708823701040b281350b4e054c4ed81690236074401e8b11033e48140f6403d8f7a2c0c9648879042a00f208dc63d0236067c43c8b0302b1076e44388790641070ead281a682e729643158a5a82c70774150800282a31b740b840cb882e304a018c01b02a2293c065801506a600c408b81dd18361c5c393823282a3032c00a82490062045c0ee8c1b0e2e54d2065c2ad006320fc06582110062005412493d502e500c6054801b03ba00c405480cb0036077477f81418fd61102065c01b03ba032c1a9801520aa4a8c59581d103f1032e0ee81410196006c52781dd0d0e487452141418152006c0ee8141006315f4018804102a1050605489db046a006c41f81dd02221a1c2be8eff0c1e5d343928a5902360cec0a088790d4234dc0e1411b85f6046a0a0c68703da0cea03fc6b7085622b203acddd04c6042a00dc01b002a01fc07c8191047e042c1b4836b2c9206a403a80ff2542415420b855680ff0aac00d801525120a5c085836f01fe0d4c03f872d0282067c22188e919da1f3c8c684ef2e390506155810b00fe050402a81628283006c00a9289028101fe155801b002a4a2414b810b06de03fc0a9833303ba00040ed817d00fd0aae00d8015251209240b9883f06a6084451f844323f223a43e7822f231a13bc257971d14864ef452540998132246a146d0c1021d09fe52b8ccf1b4d09865fe91e1071e3a2c754425b83de15f211ec6a714d9002e21f800a836f28140e04121a616077a05ac2272ba5026e0e080299082066a00dc09b107e054c085801b0cea0c0404d8033107e00a400d815303ba06da00dc09b0482087401981f3107e042c0a9850b016a064400d815320c603fc0f690e5033d02d6120821d03e60414285860d09d6181c0148e7b0242047204dc09b047a02d20dbc141036d08f6085815303ba1b840cf8879036f015477440cf821e02ec13f40b5813602ec02a815303da096a04dc03301360a3401980410136033c0aa872d055a311c26a80b5036e16fa05ac6a10e5a098439689d5016a311c43c891d0a46003411e81ab036e3812130c47f11521ef45fe409b83ba026c059409d8f7a16fa04dc03300820774130809d03da026a130c1dd016607741558260855b077413042ab8066275405a85170e5a247419c84a10612077a153d54703810a360ef812504de06dc12240cf819e0774059c57d024a02cc13740cf83ba0a3404e8033019e15f2090c72d03e60d0c09081050a163a643039057011a17840564141804a26b484740cf8082012c4ea872d0c1e045c0e8833b188e0fb40808435197207b43038537035e072c1e38141135a033c4b6428d8066077414681510af90a36019872d03ba275402080b50afa183c08b81d102020e840e680cf1972050a13fc0551b05077e0ee857c817f05640cf409b83ba0cec2be4033806602a4085809b043a0b2c0c8815316de02fa04dc0330152042c04d819102a64abc08a8b0a813702a401985ef0322042c0a98001013602fe05f819e813710940a982fd1b46106c5b78585217e45940ed809b056d02fe43c80551615026689485c1017d02166f288ad068a05a203fc099010a067a019c0a9021603cc118803302a605943c08ee900fd00ce0548033043a0b2c04c819f02a6053e118808481333794108928902d102160f8887900a900ce0008033010a1c5c7ad8268810b02a4079803302ca042c000814f0352021404c80a2829f03cc04c819f02a605943c0805d048221e40b58b031a6e1a6c70e828c8133054c4a98164806702a407980010132053c01981a8829f02a400080f30132053c13f819f10f205ac0859289048205a40a9819d2252170478188d71e26236445488ab0d52077a13fc0a90216058e6d98152829f03cc0a98055230200cc0b181a8813302a404c8055029e) (ReplayFast.packedGroup 6 0x12c0908e18800b000403b872d0df64f6c7428127188e066427c803520a61a7c002850b062501de000872d02160e0403b80010e5a1bec9ed8e85006204ac09691b503020c4cb1f86c303661052096c0010e5a1bec10d8c87098223ec3e780372c9104ae0008381188e0d0c102403180020e04093804b0e5a00c40788c47037d049e000872d2ea10486000860f008a099a08dc00113aa086c396810b00d2034c8f58bf50a2e17ac19585e709860e5c0af812f015a311c300819881af1cb40858025061e002205cc00107020d345c6860d0876352201dc0d7007610c4015882b133202e48f2811994fe1c7c54340d781ae03da077c26f1c3103b699f871f1b09035e000803b086220ac44483c908ae02660158098817329b438f8a74807700ac41580ed005603bc01d80ef01720004015882b0afa183c08c80d7047a37448dc40ef81de03de01581fa81df02e4015882b01de00043e68739188e441c70293a102aa558c03c825d04aa0cb205cc02b105602e4076c2691dfd02e601580b901da00ea037c0010e7201ba05cc02b017203dc088c0010f2e1f3439c891d188e38149d0800d19c234a2076c001005602e403d80f6817300ac06380f680e7000442791cf045e01cc06193fc805702e4015804101da00ac3f580c881db064c000802b2e920322015c0b9005603b4080c82b1c323bfc31b83a515ee185455840ed805620ac2758e191dfe183c13287171d2500ae00080b9105604040158391003100ae0158111017220ac0764101905613ac31c94b90201044605c882b0032039e000873f047103261338e188057000406480b9022200ac090800102f2039c3988275169a2e2c643819309d62c7cb61402b80020444064811b0f3a1e6c647802a82370004088811b024300bc015411b817220ac20e80188223000406480b91056010403d8018821b0004bba807d09f613142d5851d0ae90326086802b017220ac02080190082063c064410d821a000439897711a121bf2086c001017202ac1678998821756240004105886236da05cc0b9062a430c01540f98e6e13ac6239609107e190407d8bd50c1503960008041072203441c28ced1ad5036e00084af01ba05dc39b838119da0394023843d01b5039611c800081bf000439b838119da3e1c20989cd09ca00de01b841481bb000439b838119da13ac95180bf8002311c0cc40b9842e0c52054c001095e1cdc1c08ced008208e49a48413041a0a7c1ed40a58002034416340a3800254b44158ee908f61db41e482131105028694c81a68133074470c40958bd6130c8c6408ba5be0002042c001072e0a4a02dc7bd092d00ee0f78e18806715d40ea85ea806300041c0952d008a1ecc5c586fb09820512011c743006205dc02383d5000200c402387430702086c5c59295097a14cc12380230df500c600083810e86037a016c001070200a45c580670a3641445c6810523b202e4103841e805300041c0806307fe5234a9797bc8047200c1ed401b800223742b982ae802b00041cb863d167d001e28e91148003006c000800702a6042c0c8816500460054052836b035203fc82a80310109008e003801b004609ac014402380461b7c00380010322042c0a981dd02d2092c24c402983ba001c0168023006200a410e80988063001c094821d0e662ff43de8031033e0984019810f261616ec04a4033800e08743998bfd0f7a00c40cf822923c23a2c1a880dd04c204a402081ed01ae210a018c001000e083a016c007003609ac00380010322042c0a981dd005a05a401986df021900b60038023005a06a401480a30036001c0b2800100b60642016c001000e06440a990551f8e039407f8417221e067a014c00702a6000400d8b030059008e00d800702ca054c0008191010a042a003c00101f2001c00d8a4f0076008c3928a430082551c5224007800203e4003808b038200c40144095ae1208a48f08e8b09ae2582018c0950036001c0da80310e4e1c940b881a70d0e058a04ac007003606d400080f903ba3bfc393872502e24a8c0d3408b8036001c0da800101f202a40ee80410385001e05f80a1000e025400080f903ba022c018857d0502108459687e11cb502fe0888007012a000407c80a90dbe077408d80bf0061046e0508007012a000407c80a9048a1ef40ba827e8223028400080f90152006c0ee971f0afa1fac0bd40a1800203e40548041000e025436f81dd0062028405fc725021a2962050c007012a0f8400080f901521b7c00d81dd28c20764532407588822662003c00700ea000407c801b03be04840f281ee800f000407c80a90082001c00d80310522110203ac075017e000407c80a9003600c43938725014203942208a2d163e340c50340e5ae1247847458fc680eb02fc0038095003601d205fc00101f202a4020801b00621104b848fc70f7a2392003c1ed000d022e00080f9003605fa003c0310116001c00080f9107e006c0ee80bf0e4e0444072814b04b5039600080f90241022e003800101f202a402081e71c31001e04a800101f202a4003803101ca1c9c045911b1459028600080f9107e0284088905525464a6c0ef411183ba41d2050c0a125462a42072c007012a006c88d8aa8817f000407c801b03ba2cc40b7857c800f000407c80a90036010401880070881025600d800101f202a454580310e4a)))) (q (q (ReplayFast.packedGroup 6 0x52412b88fa803f045c0158353003e1cb4051811a803f20ac06e400d824e08c401583530062001400b883f001a0164019812f00be043433f801f05c1017e000812700e2017c3de8ded00fa14741cf407d80fa000202fc0010e7201ec178880d00be15e43864033801a00ac1a98017000a00cc0df80ad024e016408b823105c203b40e740ad80020bc439c80c70f2e03340e6947902861f54bbb4033802e0014093805900de00ca02cc221015d00ce218823100023bd422b400d8002049c002801700560d4c41f802f004605dc01987cd001900ce0158017011a0164086400d8e72003401984e51f0d00ce00082f10e72158410d80311f1e441c28c8259101a0cc46708796801b000417887390ac2086c09392ed016a5aec21e830f001a01a40e48b89006613945e584d30ffe14ca019c52f0a621ffc2b14023800200c4178873900f601f400085b1098a20343de8ded0a3a00ca002c001002e00ac0118fa7005e02b4396810b002a035c64787a505520012056c0010056005c0118fa7005e247c0568093039d02b6000802b06a60a4c7d3407782e20d940e940238056005c011808d024e0d4c018823105e21ce403b804901624bb405a8039023a0434062800d0c0602b2062c4f30c0a472c19c40ad823a074413c8609067213c492f828b035e563201cc0ad000201bc03d82f1024e1ce403e8089007200343858e37097e0aa408140ad800201bc03d82f1024e1ce403e80390e16183415483388073000404493a1101a01e4038856b007217aa044c7cf0b5a203203bc0170046085c000802b021a4604275808d024e01dc20980890362069461783c909a101de03b8278811b074c1b381c480ef4604275843100ee0224aa4850a811359247be4077a30210c4aa484fe80471ce401180fb19720312011c001015600ac1a98031024e008c030c185277a069a018c001044642ca011c001024e0bc405587390162008c01583530062592400693a12ac61f5411380c32a620cac101846905124622018c83f006213c49d0860d0f7a2f9a018c0010462030c0568ee90119008e39c8c46802f0004015802306a600c4b3381e1002e1cb4085919100ee012c07487b300c21be406681492b6e06fa03bc3530e5a04dc0f091ed107e039420981131e3e0ddc20b899b1159005e0008031022e00ac01183532cce04dc8f681e100ee034440788eb1ad607d414e8017045e150c267824280ef044c1bb8cf3150d01ce39c83ba80630004011802b06a600c40f08035a09a0b24bbc8e8301fa2e840394031876e0002011c035251200ac1a9817501b6008c06b82a9000200c4396810b00ee1ecc3d2806107fe022494a91b5020e060421d8f892cc60c4a06dc175002200d4944812b01b6247c765412b82ea004401a9289022e04aa0bac00100560d4c7d5817513aa2e2a0bac0352512045c0ba8253006e247a0bac231251204ae25780dd923e306a01ac02b06a6035404081f3025600ac01a835302e6099406e891f04a505ce000904d1cf6473c07e8133882e304c34d925a82571ce495182f1054500d610b8035251204ac099871704a505be0b8837b0389059e14083610719058e0d0847e82bf06b40154159a7e60d840b94151838e0d840e9414d8056014400e8ae8827f47b430a838d06ee28b209bc1c706ee05c2089ca29046e28b204ac095027d007600e8000821b296c1b38a128207143424e40f789fe3afa047c0010c7a46e4963856f00f9010e000808f25c2001c7d5821b269601a414f83db09fe394201ac00103a209bc07e8e9d20c6165462b402b805600d40da80431852069a054c26d000201947888001109e0a6204dc001070608a461b9055251a01240f58102808700ac02180410152074c110809b09ba0912054c00100860104008802b006a06d40328150808700ac0218035806a035c154802b006a02a40d381b7000200ac06b81a70e5a042c4ea806901a6145c2f5814d098604b4642828717ae1f6c0b840b38002035c396810b13aa01a406985170bd6130c096822f23d63214915932a815300d40158167107e01040e080a9038e21040cd9413048902a6000802b006a01040e081270a8205c408981c4806b00ac1188185015200d411880b2806b00ac01a820b042e02be1288c12806b00ac01a80af038100d60158185046200d4054d565034d00ee46b89ab05c900d6000802b030a00d403d811e806f000439b8381095e085c0548109008e086c4e6841325ce00da01ac02b02ce00d4350803b1eea074a01dc0df055100d601a81d31eea1a6c70e8250806b000439b8381095e085c08680a90212011c937821b25ce01e2015c03b005620ac09b80f7026e056401a84e282b3000401d802b0e5a042c01a876d2e7a03a60aa8cc501d104de09b803b005620ac126800101d6032209bc03b026e035c154414582aa03a209bc137028a00d401d882b1cf219bc70c814d8002183c8dc8266826f000401d814d026e39f20a6c00100760514015882b2e7a09320a2c00100761cb408589d500d204de06985172d82179a096c15f015a11e4189963f285e06ccb3640f780023bfc2be87170882183cae681ef1d26081c027407580021cccba8403581ee0004015803500762fd403a40ef800205841c08029171614741cf85eb01a206f403c4035805603bc015803b13aa1cb40858069024e) (ReplayFast.packedGroup 6 0x39407880ad20aa08bc1064065814a1232000c065000104c6b678000825730d4000411f8262000208cc1ff000100860108000822714240004111845a0002086c51b000104262ae8000820f1eec000410596120002075c0eb0001040e0ab800081f72e2c00040f9a36a000207ad1eb000103c6465800081db4d2400040e9901e0002073d105000101e603c800081cb23ac00040e3a432000203dc07b00010376b9e800081b73f3400040d987ea0002069c24300010346a228000819b49bc00040c79b260002062d34b0001030e10d80008163498400040af99ea0002056d1cf000102ae8a0800081472e8c00040a1a32e000204dcfab000102567578000812737ac000408b985e0002043c381000101de069800080e70344000407186560002036c3f30001018e1f5800080c30ff4000405b8412000202cc2010001015e1038000809f0e54000404d87060002022c3850001010e1cd8000805f0e5c000402b8002004c112802a801b010c0068045002604dc0b880a1008600340028013002e071c017919903a5010e0068005008a010c0268717021620ac00980e90eda07c2026c017008600340368001004209bc9994047800207fc407851d0a110116000839b0115010e000800500260034ba4802f15d20c540068013000a00bc05280431502296c21080f8808700040028013001a5d240178ae908b100d65748998805f00047fc81fe801b004c006802d030a04dc08f402d802e19d400288790209007e0898a2e801b00040068013002e0e6caa784171d520a52006c02d003e005c1188013006a010c0068dd7005d010e00f8017009a00d6000839b0462499489e401f802e00b40008013044a007c3438117046252840a38a83297a295a017c057154900b6000839b00e500ae999800d1c31007e0008013044a2a0452d86871bce308a00bc1ed0009004e000801f000a0fac00b970b288a0584009802f012609da00fc001002e00141f583972b060cac57680c309821e945a840178002005c00f8005288a0584009802f05e9004e000839707d610cc5d180f5090a072c15d83c7002607b4195816d0185007e0008005288a02ac17a80178002001400b9445003e247c026401f800212bc0174017800202ac0308001000a5114055825f00220134076801705c244340634017800200140559445009a03b40088007822a221a002c02b06a60014003801703c22ba400f802d0882010c01a8000805b01140158007002e2ba40f0801f000a00b441f8b1f027e47b40e787271452106c807890b0175011600b8007005629ac1bb8a26808704fc0e7402d95160ddc51b401f800200ac003801715d207841a980d111d6203c152829d032e062400f80a5247e012c04a401f800200ac003801703c22ba4068800506a635ac00f80e319d9007e000802b000e005c57481e1101e23ac152819703120a7406883530c8e36bc2f6852719d9005e00080070056005c0288065000200ac003801700a200141189261186e039cbbc8e5704d2026c76540178002001c00b801f005a081cba48733009e016c238402d803e00ac003801702a200140168167266600ce1e983af0e325bda016c01f0056001c00b8151000a0f4c343826909120564aa5401f800e005c0af8007029a005e0008007000a00ac1a990550f76052c1149261186e09a4bbc8e570e2a4ecc00f800111d6203c14e92aa800f00040158005002e010c7d380470066001c1a9816104ca00a45c5802d02ee094c38b8441098e409a016c0d5005a13cc20b83430e62304c08e8ed6808700040038017000a00ac021802f008a01646c88a2b06ca296202cd3f1145901165328365146d010e015835301e2020c73d8033000e005c002883f02e6010c022871708820f34393846b0d4a4162022c117000e073a021c1170086004455a8c7d18361c5c2208c8709d2580a021c0011716018c6474033800a005c16780070066099410f4033800a005c1678059000e001417a800100560d4c017904d01fa3a7420b8c15294d006e00081091f562e2c26585eb00f2143480d84ef1e7e105491480872f6a0c4a003c0430056005c019816f10560014003801b08823b2a00dc0410085001e00083531f4e3eac5c580070882074412940078036001a021c017005600cc00282cf04a6045c0e882cf1f4e0d4c41f8253008607dc6f640338002005c002802b06a60344022832d247e08240198077191e01c407884cb055256dc047c0830fa60a0a019c017000a00cc0228015022e1232038c00101de132c6474045800a005c0198441008a016608b821e808b00040158353052500ce2fb8000803f07bc10f401780ea0014118801f022e07e4000801f022e005c002802f04e600ac00b801f022e0014118822a803f08c4002801f04d20a3c002801f011e0bd200fc001002e0014017818f012609ca00bc001000a0194118801704d20a3c000800500ca005c13482310535005e0009261082e5dd4114873f09d23c54389400d83fa0462002c02b002e0014a2d815502c60004006802b15d201441a987bb1e2a000439c93a11c0a030c00f81f52721007e39c801f1022202417681110329007e06c85b2801b00ac57480510d0e058a002c001001a005c0158fa7005e012c03b8353000a045c00f81bf008a4d0438b891f021654b43d9806916a2321c26080c31106)) (q (ReplayFast.packedGroup 6 0x5aa00ac013000a001c0018320802721e4001801302d2067c4a380ba8027001c001819f02c200540098191000a02ec33a8d1b102a2eb2009c0070006002409a8013005202ec00b9109021d005e00980fb00ce39f404380e7099604c400b80d51e7e034c086856503c5005e033808e802b001c002800302c2004c02080bb021e005423a8190802b001c009802901f639f404f400d80060032009c0030176003600680f28023000c004800501e6469c087400f92d60642006c009012e0012004c00700060592003c003000a003c087800d2a92000c003872d02160154012800910f20c3a006c003000a003c0674007800a000c0088003000a005400781250596004c74f8129089605a408780070cf216f43ec890b001a0634216914f00a50056001800701e6003c08780150279004e0098007000a000c007807e8027000c0098191001e029c1274013800a000c009800f021e001c33c80b68027000c007824f01be04d4079810f1cbe001a008c191001e043c0088012802b0014001800f021e19fc00880bc800f00140018007001f000c0078191002a05a48cc8003000a003c00a824b02aa064400c89d50e5a042c03480170082145c2f584c3003a01540f6812d033e03d40c184d508f20a1c18987db23ca58fc04e97b6803b006443c80d6802b0014001800f03220064396810b13aa010400081450f22005433a86a10552046407f82671aa5005600c804103da02ca007c00300320104396801713aa030c07c8169021601a4093804b0242046c00a80ff001e0064020872d002e275406180f501f2046c093810b00d2311c27c80bf20a606ac34f879100660aa200ac00302d2034400a819f2cea04a200cc003000a053c0018005033e006407f801d0352007c7e78190803f000c0cf801f02d209044a38003000a05a40cf80f3046202ec0b585c1000a0f646c6800b084e176c789803a803f000c00e81a9033e006407f801f025200dc09a8003000a002c0798723007e263425a8bc8803f021c04d80d501021f3c2798d2b019a4d6403c801f05521e5c2328547097e1dac46780c4803f13fc07b851f0bbe0c4a00ec0050006067c00c80ff003a064400f805121c9007e0269666803b1ce40279289006209040118049016a4bb401c812f00bd006600280030462006400e8675110e21e4127401d83da00660018005033e00640c88231175a479433a81148033000c00c816901a2067c0ad80d101090066001802f00e603a40729289095e033473d80611ed203c4948834d0252079c0704013814e19fc170400d8006397c0794007821e19fc11880068017000c0ce400582a6000e002800b001a1c5c00c8003036a09ec393826702e2025400e81112941000e0058019038a000c0e38379003e004c153401f8032002c1508003038a071c1bc8090802700640068005008200840d3872b02e1000e00c800d001600140018267012a05c40b7872b034e0104a50400380320014005800d0462075c02e801304ca000a00cc00b0032007c7d38098803f00b400f800b04ce006441580350275007e0058005005a003400c8041088227540558717002e01c41a980c8803b001402b80dd012615c4063800b0082012408f40199056001401680950016000413396ac802701bc009401780ee1ecc071400d801600340e28017038218bc008801d001a002c0e280170382006401a801e802f00340058017011a0064133885a802f00340058019000205bc00281ed008202a2006c019001626641a9800d020e3e9c01a81e0801b26641a98019001600140218017020e3e9c0f0800d0055010e4cc882b0032002c00280211f4e078405187b325e20a3a01ac00500c6002c04380a301f202bc0918bfe805701d403180870866028c07c80ed00562ffc914805924924bec1428483078e068c0b6403380c61cb408589d500d201dc07a80a300ea02fc27c818b0206057406c402b80ce016c050402180ae1d1409584fd0f6601dc063401f9ab6071a00ec08d1a150066016800b0542087a009c00500c6002c39c810500fa036c178807b011210d41628ecd0115003643c80048017003400581b5002609ec393802b02e1004e00f800b03360074009801902a209c442d80a50c3e069a00fc00b002e004c00e801902a20084230401d80160064009815100d500660058013003e00740198011003100ce006800b036a004c0e380eb014a05c496a81a6803f002c3b6801d0476003400581b5000a03a402380a50226069c35084da803b002c00982310033005c00e800b20aa066c3568018803b04dc77f4019819602c2005c82b002e3ba400e80330032002c00f4033802e20ac774800d00321db406e81410026002c00c876d01ba00d200cc00d003a00640058013008600cc0804043801a007400c81171a8a09f200cc00b0026003441580430d0e2ba400c4043803a003417a402b8086041a00fc00d00261db406e8524803b002c4158013001a0074574801f014a093200fc00b00260074574882b001a006200ec00b0026010c083801d022e00aa005c013001a0194036800b003e011439383cd151608dc554404580ca0304005c045000a02b482680fd001604ca036c065008a004c006810702960bd2032c00d000a03a403680f1022e04fc0328005027e0034074806d01e2045c1679332827f03a41e080b081e3) (q (ReplayFast.packedGroup 3 0x3c03f80130006001c00a800900160644006800103522c0c02082188017004c003800f001a00ac005400d801a003e0f6800b80260aa40098009002a000c0038b03001e00040d4800b004e0642005c003033e003c008810f0016021c06a84ff09e602e430280fd015e04e408e4011800e004c0018009002a00040d48b03008204d439480111a820642008c0070026021c04d80fb0a3a132c2f58073003603540778083045e0422007c00f0021002e0018009000a002c094821d0079003e0028009000603cc0cf800f0006002400b84730026000c0038009000a021c0798b0301aa13fc70e813504d23c7200bc0130006) (ReplayFast.packedGroup 1 0x26001c001800104822c0c6f6800305f2002400180170376000600280150006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473645 : (runProg 6 (evenMask 217) (s2473645,get4 s2473645 0) p2473645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h63 h64 h112 h115 h122 h123 h125 h127 h181
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2473645 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2900,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z880,Z4010,Z880,Z880⟩,Z1520,Z2205⟩,⟨⟨(R u71 Z312 71),Z3175,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z4091,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1633,(R u48 Z2342 48)⟩,⟨⟨Z513,Z3469,Z513,Z513⟩,(R u57 Z1226 57),Z1811,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3932,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,(R u7 Z1974 7),Z2764⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2922 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z4030,Z926,Z926⟩,(R u63 Z1541 63),Z2232⟩,⟨⟨(R u1 Z377 1),(R Z3210 u122 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),Z4113,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1694,(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨(R Z553 u140 140),Z3611,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1306,Z1837,Z2662⟩,⟨⟨(R u7 Z706 7),Z3952,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,(R u48 Z2019 48),Z2788⟩⟩,⟨⟨⟨Z162,(R u57 Z3002 57),Z162,Z162⟩,⟨Z963,Z4050,Z963,Z963⟩,(R Z1582 u127 127),Z2258⟩,⟨⟨Z448,(R (R Z3314 u112 112) u127 127),Z448,Z448⟩,⟨(R u71 Z1146 71),Z4137,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1725,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z575,Z3866,Z575,Z575⟩,Z1353,Z1881,Z2684⟩,⟨⟨(R u48 Z755 48),Z3972,(R u48 Z755 48),(R u48 Z755 48)⟩,(R u125 Z1458 125),(R u57 Z2074 57),Z2810⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3097,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z984,Z4070,Z984,Z984⟩,(R (R Z1613 u64 64) u160 160),Z2304⟩,⟨⟨Z478,Z3380,Z478,Z478⟩,Z1186,(R Z1772 u51 51),Z2553⟩,⟨⟨Z616,Z3912,Z616,Z616⟩,Z1382,(R u70 Z1935 70),Z2716⟩,⟨⟨(R u65 Z830 65),Z3990,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1494,Z2158,Z2866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2906,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z889,Z4016,Z889,Z889⟩,Z1526,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3180 u61 61) u64 64) u190 190),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1055 u69 69),Z4097,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1637,Z2348⟩,⟨⟨Z522,Z3488,Z522,Z522⟩,(R u57 Z1234 57),(R Z1823 u164 164),(R u115 Z2630 115)⟩,⟨⟨(R u70 Z673 70),Z3936,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1406,(R u71 Z1991 71),Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R u57 Z2929 57) u61 61) u185 185),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u115 Z933 115),Z4035,(R u115 Z933 115),(R u115 Z933 115)⟩,(R u63 Z1549 63),(R u48 Z2236 48)⟩,⟨⟨(R u65 Z399 65),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z4119,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1701,(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z557,Z3641,Z557,Z557⟩,(R (R Z1317 u89 89) u122 122),Z1846,Z2666⟩,⟨⟨(R u71 Z721 71),Z3956,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1422,Z2034,Z2793⟩⟩,⟨⟨⟨Z189,(R u57 Z3015 57),Z189,Z189⟩,⟨(R Z972 u148 148),Z4054,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1586 u127 127),Z2265⟩,⟨⟨Z454,Z3319,Z454,Z454⟩,⟨(R u71 Z1153 71),Z4150,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1733,(R u48 Z2439 48)⟩,⟨⟨Z579,Z3900,Z579,Z579⟩,(R (R Z1370 u89 89) u123 123),Z1895,Z2688⟩,⟨⟨Z768,Z3976,Z768,Z768⟩,Z1481,(R u57 Z2081 57),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3101 u122 122) u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z988,Z4075,Z988,Z988⟩,Z1617,(R u125 Z2318 125)⟩,⟨⟨Z490,Z3386,Z490,Z490⟩,Z1198,(R u115 Z1778 115),(R Z2563 u178 178)⟩,⟨⟨Z625,Z3916,Z625,Z625⟩,Z1386,(R u70 Z1944 70),(R u125 Z2735 125)⟩,⟨⟨Z849,Z3994,Z849,Z849⟩,Z1506,(R (R Z2167 u105 105) u122 122),(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2910,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z4020,Z896,Z896⟩,Z1531,(R u48 Z2224 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u125 Z3187 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z4102,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1644 1),Z2372⟩,⟨⟨Z527,Z3519,Z527,Z527⟩,Z1281,Z1827,(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3944,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1410,(R u71 Z1999 71),Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2950 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u115 Z942 115),Z4039,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1555,(R u48 Z2240 48)⟩,⟨⟨Z424,(R (R (R u63 Z3236 63) u64 64) u191 191),Z424,Z424⟩,⟨(R u7 Z1118 7),Z4125,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1710,(R u63 Z2396 63)⟩,⟨⟨Z562,Z3689,Z562,Z562⟩,(R Z1321 u122 122),Z1850,(R u115 Z2676 115)⟩,⟨⟨(R u71 Z729 71),Z3960,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1427,Z2049,Z2800⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3073 u64 64) u188 188),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z976 u148 148),Z4060,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1593,(R Z2272 u112 112)⟩,⟨⟨Z463,Z3328,Z463,Z463⟩,⟨Z1163,Z4160,Z1163,Z1163⟩,Z1743,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z599,Z3904,Z599,Z599⟩,(R (R Z1374 u89 89) u123 123),Z1905,Z2692⟩,⟨⟨(R Z789 u112 112),Z3982,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1485,(R Z2138 u170 170),(R u115 Z2839 115)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u125 (R u121 Z3136 121) 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z4080,Z998,Z998⟩,Z1621,(R u48 Z2330 48)⟩,⟨⟨Z500,Z3417,Z500,Z500⟩,Z1207,(R u115 Z1786 115),(R Z2567 u178 178)⟩,⟨⟨Z633,Z3920,Z633,Z633⟩,Z1390,(R u70 Z1950 70),Z2755⟩,⟨⟨Z860,Z3998,Z860,Z860⟩,Z1511,(R Z2191 u171 171),(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2917 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z903,Z4025,Z903,Z903⟩,Z1535,(R u48 Z2228 48)⟩,⟨⟨Z368,(R u125 Z3194 125),Z368,Z368⟩,⟨(R u70 Z1089 70),Z4108,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1673 65),(R Z2381 u112 112)⟩,⟨⟨Z534,Z3581,Z534,Z534⟩,(R Z1292 u154 154),Z1832,Z2658⟩,⟨⟨(R u7 Z694 7),Z3948,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1414,(R u71 Z2004 71),Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2954 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,Z4045,Z954,Z954⟩,Z1565,Z2251⟩,⟨⟨Z434,Z3305,Z434,Z434⟩,⟨(R u7 Z1130 7),Z4130,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1720,Z2419⟩,⟨⟨Z568,Z3817,Z568,Z568⟩,(R Z1345 u155 155),Z1866,(R u115 Z2680 115)⟩,⟨⟨Z739,Z3966,Z739,Z739⟩,(R (R Z1450 u61 61) u157 157),(R Z2063 u112 112),Z2804⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3077 u64 64) u188 188),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z980,Z4065,Z980,Z980⟩,(R Z1608 u160 160),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z472,Z3373,Z472,Z472⟩,Z1176,Z1747,(R u57 Z2496 57)⟩,⟨⟨Z609,Z3908,Z609,Z609⟩,Z1378,(R u6 Z1921 6),Z2701⟩,⟨⟨(R u1 Z795 1),Z3986,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R Z2142 u170 170),Z2859⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u125 (R u121 Z3149 121) 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,Z4086,Z1002,Z1002⟩,Z1627,Z2335⟩,⟨⟨Z506,Z3427,Z506,Z506⟩,Z1214,Z1800,Z2586⟩,⟨⟨(R u6 Z648 6),Z3926,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1394,(R u7 Z1965 7),Z2759⟩,⟨⟨Z873,Z4006,Z873,Z873⟩,Z1516,(R Z2195 u171 171),Z2893⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2901,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z4011,Z882,Z882⟩,Z1522,Z2214⟩,⟨⟨(R u71 Z313 71),Z3176,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4092,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1634,(R u48 Z2343 48)⟩,⟨⟨Z516,Z3470,Z516,Z516⟩,(R u57 Z1229 57),Z1815,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3933,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,(R u7 Z1977 7),Z2765⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u115 Z928 115),Z4032,(R u115 Z928 115),(R u115 Z928 115)⟩,(R u63 Z1543 63),Z2233⟩,⟨⟨(R u1 Z379 1),(R u63 Z3228 63),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),Z4114,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1695,(R u48 Z2387 48)⟩,⟨⟨Z554,Z3613,Z554,Z554⟩,Z1307,Z1839,Z2663⟩,⟨⟨(R u71 Z714 71),Z3953,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1419,(R u48 Z2022 48),Z2790⟩⟩,⟨⟨⟨Z164,(R u57 Z3003 57),Z164,Z164⟩,⟨Z965,Z4051,Z965,Z965⟩,(R Z1583 u127 127),Z2259⟩,⟨⟨Z450,(R (R Z3315 u112 112) u127 127),Z450,Z450⟩,⟨(R u71 Z1148 71),Z4138,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1727,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z576,Z3868,Z576,Z576⟩,Z1354,Z1883,Z2685⟩,⟨⟨(R u48 Z758 48),Z3973,(R u48 Z758 48),(R u48 Z758 48)⟩,(R u125 Z1469 125),(R u57 Z2076 57),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3098,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z985,Z4072,Z985,Z985⟩,Z1614,(R u125 Z2305 125)⟩,⟨⟨Z480,Z3382,Z480,Z480⟩,Z1187,Z1774,Z2557⟩,⟨⟨Z618,Z3913,Z618,Z618⟩,Z1383,(R u70 Z1938 70),(R u125 Z2728 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3991,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1497,Z2161,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2907,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z4017,Z892,Z892⟩,Z1528,(R Z2221 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3181 u61 61) u64 64) u190 190),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),Z4098,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1638,Z2360⟩,⟨⟨Z524,Z3498,Z524,Z524⟩,(R u57 Z1235 57),(R Z1824 u164 164),(R u115 Z2639 115)⟩,⟨⟨(R u70 Z674 70),Z3940,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1407,(R u71 Z1993 71),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2947 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z4036,Z935,Z935⟩,(R u63 Z1550 63),Z2237⟩,⟨⟨(R u65 Z405 65),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z4120,Z1105,Z1105⟩,Z1704,(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z558,Z3642,Z558,Z558⟩,(R (R Z1318 u89 89) u122 122),Z1847,Z2667⟩,⟨⟨(R u71 Z723 71),Z3957,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1423,Z2038,Z2794⟩⟩,⟨⟨⟨Z190,Z3052,Z190,Z190⟩,⟨(R Z973 u148 148),Z4056,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1587,Z2269⟩,⟨⟨Z457,Z3320,Z457,Z457⟩,⟨(R u71 Z1155 71),Z4151,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1736,(R u48 Z2448 48)⟩,⟨⟨Z580,Z3901,Z580,Z580⟩,(R (R Z1371 u89 89) u123 123),(R Z1900 u69 69),Z2689⟩,⟨⟨Z771,Z3979,Z771,Z771⟩,Z1482,(R u57 Z2083 57),(R Z2829 u51 51)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3102 u122 122) u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,Z4077,Z990,Z990⟩,Z1618,(R u125 Z2322 125)⟩,⟨⟨Z493,Z3388,Z493,Z493⟩,Z1200,(R u115 Z1780 115),(R Z2564 u178 178)⟩,⟨⟨(R Z627 u69 69),Z3917,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1387,(R u70 Z1946 70),(R Z2749 u113 113)⟩,⟨⟨Z854,Z3995,Z854,Z854⟩,Z1508,(R (R Z2168 u105 105) u122 122),(R Z2882 u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2911,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z4021,Z897,Z897⟩,Z1532,Z2225⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u125 Z3188 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z4103,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1647 1),Z2374⟩,⟨⟨Z528,Z3545,Z528,Z528⟩,Z1286,Z1828,(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z682,Z3945,Z682,Z682⟩,Z1411,(R u71 Z2000 71),Z2781⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2951 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z4041,Z945,Z945⟩,Z1561,(R u48 Z2241 48)⟩,⟨⟨Z425,(R (R u63 (R Z3237 u61 61) 63) u191 191),Z425,Z425⟩,⟨(R u7 Z1126 7),Z4127,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1715,(R u63 Z2398 63)⟩,⟨⟨Z564,Z3696,Z564,Z564⟩,Z1322,Z1851,(R u115 Z2677 115)⟩,⟨⟨(R u71 Z730 71),Z3961,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,(R Z2059 u112 112),Z2801⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3074 u64 64) u188 188),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z977 u148 148),Z4061,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1595,(R Z2274 u112 112)⟩,⟨⟨Z466,Z3351,Z466,Z466⟩,⟨Z1170,Z4162,Z1170,Z1170⟩,Z1744,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨(R Z601 u5 5),Z3905,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R u6 Z1912 6),Z2693⟩,⟨⟨(R Z790 u112 112),Z3983,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1486,(R Z2139 u170 170),(R u115 Z2844 115)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u125 (R u121 Z3137 121) 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,Z4081,Z999,Z999⟩,Z1622,(R u48 Z2331 48)⟩,⟨⟨Z501,Z3422,Z501,Z501⟩,Z1210,(R u115 Z1789 115),Z2579⟩,⟨⟨(R u6 Z635 6),Z3921,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1391,(R u70 Z1951 70),Z2756⟩,⟨⟨Z863,Z4001,Z863,Z863⟩,Z1512,(R Z2192 u171 171),Z2887⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z2918 57),Z35,Z35⟩,⟨(R Z921 u51 51),Z4027,(R Z921 u51 51),(R Z921 u51 51)⟩,(R u63 Z1538 63),(R u48 Z2229 48)⟩,⟨⟨(R u1 Z370 1),Z3198,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z4109,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨(R Z550 u140 140),Z3582,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1293 u154 154),Z1834,Z2659⟩,⟨⟨(R u7 Z695 7),Z3949,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,Z2005,Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2955 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z955,Z4046,Z955,Z955⟩,Z1566,Z2252⟩,⟨⟨Z437,Z3308,Z437,Z437⟩,⟨(R u71 Z1139 71),Z4133,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1721,Z2421⟩,⟨⟨Z569,Z3823,Z569,Z569⟩,(R Z1346 u155 155),Z1869,(R u115 Z2681 115)⟩,⟨⟨(R u48 Z746 48),Z3969,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2067 57),Z2805⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3078 u64 64) u188 188),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,Z4066,Z981,Z981⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z473,Z3375,Z473,Z473⟩,Z1178,Z1748,(R u57 Z2497 57)⟩,⟨⟨Z610,Z3909,Z610,Z610⟩,Z1379,(R u6 Z1923 6),Z2703⟩,⟨⟨(R u1 Z806 1),Z3987,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,(R Z2143 u170 170),Z2860⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u125 (R u121 Z3150 121) 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,Z4087,Z1003,Z1003⟩,Z1628,Z2339⟩,⟨⟨Z507,Z3428,Z507,Z507⟩,(R u57 Z1220 57),Z1801,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3929,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1395,(R u7 Z1967 7),Z2760⟩,⟨⟨Z875,Z4007,Z875,Z875⟩,Z1517,(R Z2196 u171 171),Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z884,Z4012,Z884,Z884⟩,Z1523,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3178,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z4093,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1635,(R u48 Z2345 48)⟩,⟨⟨Z519,Z3472,Z519,Z519⟩,(R u57 Z1231 57),(R Z1820 u164 164),(R u115 Z2626 115)⟩,⟨⟨(R u70 Z668 70),Z3934,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1404,(R u7 Z1978 7),Z2766⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,Z4033,Z929,Z929⟩,(R u63 Z1544 63),(R u48 Z2234 48)⟩,⟨⟨(R u1 Z383 1),(R u63 Z3230 63),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),Z4116,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1696,(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨Z555,Z3632,Z555,Z555⟩,Z1309,Z1840,Z2664⟩,⟨⟨(R u71 Z717 71),Z3954,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1420,(R u48 Z2025 48),Z2791⟩⟩,⟨⟨⟨Z187,(R u63 (R u57 Z3011 57) 63),Z187,Z187⟩,⟨Z966,Z4052,Z966,Z966⟩,(R Z1584 u127 127),Z2263⟩,⟨⟨Z451,Z3317,Z451,Z451⟩,⟨(R u71 Z1150 71),Z4148,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1730,(R u48 Z2436 48)⟩,⟨⟨Z577,Z3896,Z577,Z577⟩,Z1356,Z1889,Z2686⟩,⟨⟨Z760,Z3974,Z760,Z760⟩,(R u125 Z1470 125),(R u57 Z2078 57),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3099 u122 122) u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z4073,Z986,Z986⟩,Z1615,(R u125 Z2310 125)⟩,⟨⟨Z481,Z3384,Z481,Z481⟩,Z1194,(R u115 Z1775 115),Z2560⟩,⟨⟨Z619,Z3914,Z619,Z619⟩,Z1384,(R u70 Z1940 70),Z2729⟩,⟨⟨Z845,Z3992,Z845,Z845⟩,Z1499,(R (R Z2164 u105 105) u122 122),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2908,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z4018,Z894,Z894⟩,Z1529,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4099,Z1057,Z1057⟩,Z1639,Z2361⟩,⟨⟨Z525,Z3501,Z525,Z525⟩,Z1269,(R Z1825 u164 164),(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3942,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1408,(R u71 Z1994 71),Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2948 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u115 Z937 115),Z4037,(R u115 Z937 115),(R u115 Z937 115)⟩,(R u63 Z1552 63),Z2238⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1110,Z4121,Z1110,Z1110⟩,Z1705,(R u63 Z2394 63)⟩,⟨⟨Z560,Z3645,Z560,Z560⟩,(R (R Z1319 u89 89) u122 122),Z1848,(R u115 Z2674 115)⟩,⟨⟨(R u71 Z726 71),Z3958,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1425,Z2040,Z2796⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3067,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z974 u148 148),Z4058,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1588,(R Z2270 u112 112)⟩,⟨⟨Z459,Z3321,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4158,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1741,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z590,Z3902,Z590,Z590⟩,(R (R Z1372 u89 89) u123 123),(R Z1901 u69 69),Z2690⟩,⟨⟨Z777,Z3980,Z777,Z777⟩,Z1483,Z2117,(R u115 Z2833 115)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3103 u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z991,Z4078,Z991,Z991⟩,Z1619,(R Z2324 u105 105)⟩,⟨⟨Z495,Z3390,Z495,Z495⟩,Z1202,Z1783,(R Z2565 u178 178)⟩,⟨⟨(R Z628 u69 69),Z3918,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1388,(R u70 Z1947 70),Z2753⟩,⟨⟨Z856,Z3996,Z856,Z856⟩,Z1509,(R Z2169 u122 122),(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2914 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4022,Z898,Z898⟩,Z1533,Z2226⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u125 Z3192 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z4104,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1649 1),(R Z2377 u112 112)⟩,⟨⟨Z532,Z3546,Z532,Z532⟩,(R Z1290 u154 154),Z1830,(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨Z686,Z3946,Z686,Z686⟩,Z1412,(R u71 Z2002 71),Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2952 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z4043,Z951,Z951⟩,Z1562,(R u48 Z2242 48)⟩,⟨⟨Z431,Z3301,Z431,Z431⟩,⟨(R u7 Z1127 7),Z4128,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1716,(R u63 Z2399 63)⟩,⟨⟨Z566,Z3756,Z566,Z566⟩,Z1328,Z1852,(R u115 Z2678 115)⟩,⟨⟨(R u71 Z732 71),Z3962,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1430,(R Z2061 u112 112),Z2802⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3075 u64 64) u188 188),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z4063,Z978,Z978⟩,Z1601,(R Z2275 u112 112)⟩,⟨⟨Z468,Z3352,Z468,Z468⟩,⟨Z1172,Z4163,Z1172,Z1172⟩,Z1745,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨(R Z602 u5 5),Z3906,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1376,(R u6 Z1918 6),Z2699⟩,⟨⟨(R Z791 u112 112),Z3984,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1487,(R Z2140 u170 170),(R u115 Z2845 115)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u125 (R u121 Z3138 121) 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,Z4083,Z1000,Z1000⟩,Z1624,(R u48 Z2332 48)⟩,⟨⟨Z503,Z3424,Z503,Z503⟩,Z1212,Z1794,Z2580⟩,⟨⟨(R u6 Z644 6),Z3922,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1392,Z1952,Z2757⟩,⟨⟨Z868,Z4002,Z868,Z868⟩,Z1513,(R Z2193 u171 171),Z2888⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2920 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z924 u51 51),Z4028,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1539,(R u48 Z2230 48)⟩,⟨⟨(R u1 Z373 1),Z3199,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z4110,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1687 u105 105) u113 113),(R u48 Z2383 48)⟩,⟨⟨(R Z551 u140 140),Z3602,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1294 u154 154),Z1835,Z2660⟩,⟨⟨(R u7 Z703 7),Z3950,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1416,Z2011,Z2786⟩⟩,⟨⟨⟨Z141,(R u57 Z2956 57),Z141,Z141⟩,⟨Z958,Z4048,Z958,Z958⟩,Z1571,Z2253⟩,⟨⟨Z440,(R (R Z3311 u112 112) u127 127),Z440,Z440⟩,⟨(R u71 Z1142 71),Z4135,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1722,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z571,Z3824,Z571,Z571⟩,(R Z1347 u155 155),Z1879,(R u115 Z2682 115)⟩,⟨⟨(R u48 Z749 48),Z3970,(R u48 Z749 48),(R u48 Z749 48)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2070 57),Z2806⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3095,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z982,Z4067,Z982,Z982⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z474,Z3376,Z474,Z474⟩,Z1181,Z1751,(R Z2511 u51 51)⟩,⟨⟨Z612,Z3910,Z612,Z612⟩,Z1380,(R u6 Z1924 6),Z2704⟩,⟨⟨(R u65 Z821 65),Z3988,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1492,Z2154,Z2862⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R u125 Z3155 125) u127 127),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z4088,Z1004,Z1004⟩,Z1629,(R u48 Z2340 48)⟩,⟨⟨Z510,Z3443,Z510,Z510⟩,(R u57 Z1223 57),Z1805,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3930,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1399,(R u7 Z1968 7),Z2761⟩,⟨⟨Z876,Z4008,Z876,Z876⟩,Z1518,Z2201,Z2898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2903,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z886,Z4015,Z886,Z886⟩,Z1525,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z315,(R (R (R Z3179 u61 61) u64 64) u190 190),Z315,Z315⟩,⟨(R Z1054 u69 69),Z4095,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1636,Z2346⟩,⟨⟨Z521,Z3475,Z521,Z521⟩,(R u57 Z1232 57),(R Z1821 u164 164),(R u115 Z2627 115)⟩,⟨⟨(R u70 Z670 70),Z3935,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1405,(R u71 Z1988 71),Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u115 Z931 115),Z4034,(R u115 Z931 115),(R u115 Z931 115)⟩,(R u63 Z1547 63),(R u48 Z2235 48)⟩,⟨⟨(R u65 Z396 65),(R u63 Z3231 63),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z4118,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1698,(R u48 Z2389 48)⟩,⟨⟨Z556,Z3635,Z556,Z556⟩,Z1312,Z1841,Z2665⟩,⟨⟨(R u71 Z720 71),Z3955,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,(R u48 Z2028 48),Z2792⟩⟩,⟨⟨⟨Z188,(R u63 (R u57 Z3012 57) 63),Z188,Z188⟩,⟨Z967,Z4053,Z967,Z967⟩,(R Z1585 u127 127),Z2264⟩,⟨⟨Z453,Z3318,Z453,Z453⟩,⟨(R u71 Z1152 71),Z4149,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1731,(R u48 Z2437 48)⟩,⟨⟨Z578,Z3897,Z578,Z578⟩,Z1365,Z1890,Z2687⟩,⟨⟨Z766,Z3975,Z766,Z766⟩,(R Z1475 u89 89),(R u57 Z2080 57),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3100 u122 122) u123 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z987,Z4074,Z987,Z987⟩,Z1616,(R u125 Z2312 125)⟩,⟨⟨Z484,Z3385,Z484,Z484⟩,Z1196,Z1777,(R Z2562 u178 178)⟩,⟨⟨Z622,Z3915,Z622,Z622⟩,Z1385,(R u70 Z1941 70),(R u125 Z2734 125)⟩,⟨⟨Z847,Z3993,Z847,Z847⟩,Z1500,(R (R Z2166 u105 105) u122 122),(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2909,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z4019,Z895,Z895⟩,Z1530,Z2223⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u125 Z3186 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z4100,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1640,Z2362⟩,⟨⟨Z526,Z3517,Z526,Z526⟩,Z1274,Z1826,(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3943,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1409,(R u71 Z1997 71),Z2779⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2949 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u115 Z939 115),Z4038,(R u115 Z939 115),(R u115 Z939 115)⟩,(R u63 Z1553 63),Z2239⟩,⟨⟨Z421,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z421,Z421⟩,⟨(R u7 Z1116 7),Z4123,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1707,Z2395⟩,⟨⟨Z561,Z3651,Z561,Z561⟩,(R (R Z1320 u89 89) u122 122),Z1849,(R u115 Z2675 115)⟩,⟨⟨(R u71 Z727 71),Z3959,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1426,Z2043,Z2797⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3072,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z975 u148 148),Z4059,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1590,(R Z2271 u112 112)⟩,⟨⟨Z460,Z3327,Z460,Z460⟩,⟨Z1158,Z4159,Z1158,Z1158⟩,Z1742,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z596,Z3903,Z596,Z596⟩,(R Z1373 u123 123),(R Z1902 u69 69),Z2691⟩,⟨⟨(R Z787 u112 112),Z3981,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1484,Z2126,(R u115 Z2838 115)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3104 u122 122),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z992,Z4079,Z992,Z992⟩,Z1620,Z2329⟩,⟨⟨Z496,Z3413,Z496,Z496⟩,Z1204,(R u115 Z1784 115),(R Z2566 u178 178)⟩,⟨⟨(R Z630 u69 69),Z3919,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1389,(R u70 Z1949 70),Z2754⟩,⟨⟨Z858,Z3997,Z858,Z858⟩,Z1510,Z2170,(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2916 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z4023,Z900,Z900⟩,Z1534,Z2227⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u125 Z3193 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z4106,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1670 65),(R Z2379 u112 112)⟩,⟨⟨Z533,Z3550,Z533,Z533⟩,(R Z1291 u154 154),Z1831,Z2647⟩,⟨⟨(R u7 Z691 7),Z3947,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1413,(R u71 Z2003 71),Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2953 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z4044,Z952,Z952⟩,Z1563,Z2243⟩,⟨⟨Z433,Z3303,Z433,Z433⟩,⟨(R u7 Z1129 7),Z4129,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1718,(R u63 Z2401 63)⟩,⟨⟨Z567,Z3773,Z567,Z567⟩,(R Z1344 u155 155),Z1860,(R u115 Z2679 115)⟩,⟨⟨Z735,Z3965,Z735,Z735⟩,Z1431,(R Z2062 u112 112),Z2803⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3076 u188 188),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z979,Z4064,Z979,Z979⟩,Z1604,Z2276⟩,⟨⟨Z469,Z3372,Z469,Z469⟩,⟨Z1174,Z4165,Z1174,Z1174⟩,Z1746,(R u57 Z2493 57)⟩,⟨⟨Z607,Z3907,Z607,Z607⟩,Z1377,(R u6 Z1920 6),Z2700⟩,⟨⟨Z792,Z3985,Z792,Z792⟩,Z1488,(R Z2141 u170 170),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u125 (R u121 Z3148 121) 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1001,Z4085,Z1001,Z1001⟩,Z1626,(R u48 Z2333 48)⟩,⟨⟨Z504,Z3425,Z504,Z504⟩,Z1213,Z1799,Z2583⟩,⟨⟨(R u6 Z647 6),Z3925,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1393,(R u7 Z1962 7),Z2758⟩,⟨⟨Z872,Z4005,Z872,Z872⟩,Z1514,(R Z2194 u171 171),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2921 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z4029,Z925,Z925⟩,Z1540,Z2231⟩,⟨⟨(R u1 Z376 1),Z3200,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z4111,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1693,(R u48 Z2384 48)⟩,⟨⟨(R Z552 u140 140),Z3610,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1295 u154 154),Z1836,Z2661⟩,⟨⟨(R u7 Z704 7),Z3951,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1417,(R u48 Z2016 48),Z2787⟩⟩,⟨⟨⟨Z161,(R u63 (R u57 Z3000 57) 63),Z161,Z161⟩,⟨Z960,Z4049,Z960,Z960⟩,Z1572,Z2257⟩,⟨⟨Z443,(R (R Z3313 u112 112) u127 127),Z443,Z443⟩,⟨(R u71 Z1144 71),Z4136,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1724,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z574,Z3854,Z574,Z574⟩,(R Z1348 u155 155),Z1880,(R u115 Z2683 115)⟩,⟨⟨(R u48 Z752 48),Z3971,(R u48 Z752 48),(R u48 Z752 48)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2072 57),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3096,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z983,Z4068,Z983,Z983⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z477,Z3378,Z477,Z477⟩,Z1184,(R Z1769 u51 51),Z2541⟩,⟨⟨Z613,Z3911,Z613,Z613⟩,Z1381,(R u6 Z1925 6),Z2707⟩,⟨⟨(R u65 Z824 65),Z3989,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1493,Z2156,Z2865⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3158,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4090,Z1022,Z1022⟩,Z1631,(R u48 Z2341 48)⟩,⟨⟨Z512,Z3446,Z512,Z512⟩,(R u57 Z1225 57),Z1806,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3931,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1400,(R u7 Z1971 7),Z2762⟩,⟨⟨Z878,Z4009,Z878,Z878⟩,Z1519,Z2203,Z2899⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473645 ok2473645)
