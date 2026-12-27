import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2441550 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1135039063399416012) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 14362386518) (lf 2885984291) (lf 2885984291)) (lf 4094124085) (lf 52232641372183)) (node (node (lf 385055) (lf 16175177905) (lf 385055) (lf 385055)) (node (lf 3837174995301750308872) (lf 14362001425) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 32989107322912) (lf 68725987057693)) (node (node (lf 84022336846697872777953286) (lf 139654621692128) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (lf 119311039013063) (lf 53332689952801)) (node (node (lf 837756402579759250) (lf 3277117) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 279253966913847318) (lf 131957099724906) (lf 279253966913847318) (lf 279253966913847318)) (lf 7449747535) (lf 66527500754985))) (node (node (node (lf 873787397950718084) (lf 61030076833871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3557138469) (lf 17046741118) (lf 3557138469) (lf 3557138469)) (lf 95509714816837451367415836) (lf 119311441764505)) (node (node (lf 401425) (lf 138555109834932) (lf 401425) (lf 401425)) (node (lf 8560118009301034123428) (lf 17046683665) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5167980613) (lf 123709890928797)) (node (node (lf 7896026205551489900678) (lf 3178765) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226791) (lf 136351925076026) (lf 12819226791) (lf 12819226791)) (lf 1663051) (lf 15101272225)) (node (node (lf 14832345243) (lf 3342667) (lf 14832345243) (lf 14832345243)) (lf 3825655849) (lf 16040845519) (lf 136904835915945))) (node (node (node (lf 1237127) (lf 132507192058063) (lf 1237127) (lf 1237127)) (node (lf 30239724199971) (lf 1736711) (lf 30239724199971) (lf 30239724199971)) (lf 4228309023) (lf 9150593986187843240088)) (node (node (lf 10134659219) (lf 2072813) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 139648178307096) (lf 102816082649251) (lf 102816082649251)) (lf 56630151012419) (lf 69825498701855)) (node (node (lf 88520954929289) (lf 3162391) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833321) (lf 15436775526) (lf 132503030833321) (lf 132503030833321)) (lf 120410416439491) (lf 7315431461)) (node (node (lf 6375596055) (lf 3162479) (lf 6375596055) (lf 6375596055)) (lf 136901614297269) (lf 123709085573321) (lf 495455339819909162))) (node (node (node (lf 630813) (lf 1974385) (lf 630813) (lf 630813)) (node (lf 127005875298467) (lf 16912449543) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866527) (lf 122610379350219)) (node (node (lf 117108525703317) (lf 140203773386943) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094009381) (lf 102266661453876) (lf 4094009381) (lf 4094009381)) (lf 7896134315035445444742) (lf 140202833862863)) (node (node (lf 32437539397651) (lf 3211559) (lf 32437539397651) (lf 32437539397651)) (node (lf 29140480991253) (lf 128657491050586) (lf 29140480991253) (lf 29140480991253)) (lf 7315628109) (lf 131407143297191)) (node (node (lf 6509830175) (lf 1187973) (lf 6509830175) (lf 6509830175)) (lf 2287666513556575436826) (lf 6107586579) (lf 7315742765)))) (node (node (node (node (lf 548883) (lf 1135039063399170220) (lf 548883) (lf 548883)) (node (lf 3615787041520735256611) (lf 15033475168) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 33539064504365) (lf 47834259308566)) (node (node (lf 1433745) (lf 16174948529) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 15033171985) (lf 101716705222823) (lf 101716705222823)) (lf 5570601027) (lf 12839492374438441746460)) (node (node (lf 100615582834835) (lf 3195139) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243499) (lf 131953610063926) (lf 4228243499) (lf 4228243499)) (lf 119310502125705) (lf 436900847076114464)) (node (node (lf 1946378261) (lf 3178821) (lf 1946378261) (lf 1946378261)) (node (lf 105015642742935) (lf 136355548954736) (lf 105015642742935) (lf 105015642742935)) (lf 7449731143) (lf 7584161833))) (node (node (node (lf 303109) (lf 69826438291535) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 10200743943) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 136903762043081)) (node (node (lf 1450129) (lf 2039993) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034107016) (lf 100065759117336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117111747289283) (lf 9298167940976811278492)) (node (node (lf 13745439023113) (lf 3293453) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450033) (lf 117661166649416) (lf 1450033) (lf 1450033)) (lf 50033081278531) (lf 876643)) (node (node (lf 14832345237) (lf 3227987) (lf 14832345237) (lf 14832345237)) (lf 66524279136281) (lf 62127843434573) (lf 136904835670185))) (node (node (node (lf 40134926082057) (lf 140203773485287) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 14630469639) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148527) (lf 52233044189267)) (node (node (lf 1220629) (lf 16980484285) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 109962437656616) (lf 837765199746654370) (lf 837765199746654370)) (lf 98531217785703672605851654) (lf 69825364451407)) (node (node (lf 119309428007063) (lf 3162395) (lf 119309428007063) (lf 119309428007063)) (node (lf 3691421747) (lf 16913170556) (lf 3691421747) (lf 3691421747)) (lf 981897982156300482) (lf 59380205125668)) (node (node (lf 12819112095) (lf 3309935) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 132505178579145) (lf 130307900137643))) (node (node (node (lf 1417361) (lf 62129722499121) (lf 1417361) (lf 1417361)) (node (lf 8486322021408760414342) (lf 10201735192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1144019321196298414) (lf 999920078253801626)) (node (node (lf 7822230220957683957892) (lf 17114833121) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11611234469) (lf 119858847760436) (lf 11611234469) (lf 11611234469)) (lf 1646665) (lf 122610245099679)) (node (node (lf 10404224882845128286226) (lf 3162411) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 252230719546621972) (lf 139652607492186) (lf 252230719546621972) (lf 252230719546621972)) (lf 14832738507) (lf 127558852591782)) (node (node (lf 6509830169) (lf 11275378728) (lf 6509830169) (lf 6509830169)) (lf 270248416591036442) (lf 121510599237781) (lf 7584194637)))) (node (node (node (node (lf 1335429) (lf 62129856929871) (lf 1335429) (lf 1335429)) (node (lf 93469629776035) (lf 15704563818) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860061) (lf 122609976533143)) (node (node (lf 1695879) (lf 679987) (lf 1695879) (lf 1695879)) (node (lf 128104447402121) (lf 15704342545) (lf 128104447402121) (lf 128104447402121)) (lf 3615931174303144902723) (lf 123709890977949)) (node (node (lf 118209782161559) (lf 3293443) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449600047) (lf 109963645616186) (lf 7449600047) (lf 7449600047)) (lf 128106595131529) (lf 15101321433)) (node (node (lf 4093911069) (lf 3162439) (lf 4093911069) (lf 4093911069)) (node (lf 101167352037526) (lf 139654620758136) (lf 101167352037526) (lf 101167352037526)) (lf 14027448519) (lf 66528037642313))) (node (node (node (lf 1351813) (lf 110621361578709332567638062) (lf 1351813) (lf 1351813)) (node (lf 810742502000967812) (lf 12080021511) (lf 810742502000967812) (lf 810742502000967812)) (lf 1135011022429847708) (lf 123709622493337)) (node (node (lf 1812111379) (lf 16711884985) (lf 1812111379) (lf 1812111379)) (node (lf 10994520702001000833058) (lf 117657945423896) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 954875284410613892) (lf 53332690034775)) (node (node (lf 252219172996694036) (lf 3244303) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 3288703017) (lf 128656283091016) (lf 3288703017) (lf 3288703017)) (lf 12175328513094859710530) (lf 6913024067)) (node (node (lf 2214846491) (lf 3277149) (lf 2214846491) (lf 2214846491)) (lf 66524279119913) (lf 53331750395977) (lf 1117024664621220008))) (node (node (node (lf 110512261243017) (lf 140203773485231) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 15435874311) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705567) (lf 51133398278171)) (node (node (lf 10182836931262867980292) (lf 69826438225983) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1417261) (lf 123156577386536) (lf 1417261) (lf 1417261)) (lf 127007083520195) (lf 105784551419033653416149022)) (node (node (lf 119309428007061) (lf 3211553) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959873587) (lf 126458199326806) (lf 3959873587) (lf 3959873587)) (lf 5167996997) (lf 495453140528414790)) (node (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (lf 1116994424628641944) (lf 8855378520966094717072) (lf 1071986469458493610))) (node (node (node (lf 1679493) (lf 508967238012370992) (lf 1679493) (lf 1679493)) (node (lf 26940786663461) (lf 12080783412) (lf 26940786663461) (lf 26940786663461)) (lf 4228358193) (lf 122060489179290)) (node (node (lf 47830433718291) (lf 16980582641) (lf 47830433718291) (lf 47830433718291)) (node (lf 12685025453) (lf 131953475846196) (lf 12685025453) (lf 12685025453)) (lf 44535120437257) (lf 140202699579551)) (node (node (lf 120407194837147) (lf 3309867) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 136354475212896) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738501) (lf 7584161895)) (node (node (lf 123705863954585) (lf 12214902838) (lf 123705863954585) (lf 123705863954585)) (lf 103916399583387) (lf 121510330671253) (lf 8389501005)))) (node (node (node (node (lf 1597575) (lf 62129856897071) (lf 1597575) (lf 1597575)) (node (lf 3557072931) (lf 16644087928) (lf 3557072931) (lf 3557072931)) (lf 8389107757) (lf 999917878962077846)) (node (node (lf 927837191354318982) (lf 2039989) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101716705222793) (lf 16643981329) (lf 101716705222793) (lf 101716705222793)) (lf 111063963566275) (lf 139103053766861)) (node (node (lf 118209782210711) (lf 3211529) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040468655) (lf 123157785346106) (lf 16040468655) (lf 16040468655)) (lf 8560226109437932765320) (lf 15101305049)) (node (node (lf 6241624093) (lf 3162443) (lf 6241624093) (lf 6241624093)) (lf 3825655861) (lf 14966972619) (lf 136905372803303))) (node (node (node (lf 188423) (lf 140203907735787) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 12482723847) (lf 56627600613411) (lf 56627600613411)) (lf 4228341807) (lf 123709622395033)) (node (node (lf 3422740499) (lf 8389492796) (lf 3422740499) (lf 3422740499)) (node (lf 129204361732267) (lf 128653061865496) (lf 129204361732267) (lf 129204361732267)) (lf 56629748359235) (lf 53332690001999)) (node (node (lf 88520954929301) (lf 3178773) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494582086001678942224) (lf 139651399532616) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129206509478091) (lf 7315726435)) (node (node (lf 2080595991) (lf 3318163) (lf 2080595991) (lf 2080595991)) (lf 8120639513) (lf 101553310987325458780586000) (lf 61030076801099))) (node (node (node (lf 237585) (lf 9372026984762366017710) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 16107044871) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309487) (lf 423388948615282714)) (node (node (lf 99516339626131) (lf 69826371108926) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234859) (lf 136350717116456) (lf 7315234859) (lf 7315234859)) (lf 118211393151171) (lf 123710025195679)) (node (node (lf 7969822186296669536392) (lf 3227941) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840787) (lf 138552827412566) (lf 3959840787) (lf 3959840787)) (lf 6241787981) (lf 495452590436827174)) (node (node (lf 8191210140627843104918) (lf 1106053) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399019) (lf 6107619411) (lf 7584194667))) (node (node (node (lf 918828892453732484) (lf 16175194321) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 2066251531580122365960) (lf 13422362641) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 4094042145) (lf 53332555816989)) (node (node (lf 30238650327059) (lf 1144052860462170336) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906349229) (lf 102266795671606) (lf 15906349229) (lf 15906349229)) (lf 468418346611146760) (lf 9371950412022486253726)) (node (node (lf 102815008776339) (lf 3244337) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307581975) (lf 131956831289446) (lf 34638307581975) (lf 34638307581975)) (lf 1695823) (lf 66528037642343)) (node (node (lf 1008894837821472912) (lf 13422862408) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 855787295844155546) (lf 1761367) (lf 132507057873101))))) (node (node (node (node (node (lf 548869) (lf 1135039063399415980) (lf 548869) (lf 548869)) (node (lf 3422855203) (lf 14630469637) (lf 3422855203) (lf 3422855203)) (lf 4094124077) (lf 51682885648454)) (node (node (lf 647199) (lf 16175145169) (lf 647199) (lf 647199)) (node (lf 101716168335525) (lf 14362484822) (lf 101716168335525) (lf 101716168335525)) (lf 1597507) (lf 12839366271999406604316)) (node (node (lf 84023517438318590189256710) (lf 138555110064352) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228259887) (lf 123157516910646) (lf 4228259887) (lf 4228259887)) (lf 128107132035271) (lf 53332555735073)) (node (node (lf 981871590655615122) (lf 3244351) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091751) (lf 136355146301546) (lf 105015777091751) (lf 105015777091751)) (lf 6375989323) (lf 57731273269289))) (node (node (node (lf 1089541) (lf 61030076833839) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 1187847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 123709622509769)) (node (node (lf 663569) (lf 2039929) (lf 663569) (lf 663569)) (node (lf 8560081976655523119240) (lf 17046839422) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11953832472922519257092) (lf 9298167940976811344076)) (node (node (lf 7896026205551422750854) (lf 3195149) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040452263) (lf 138550948364346) (lf 16040452263) (lf 16040452263)) (lf 50032947060803) (lf 15101206689)) (node (node (lf 10805813397) (lf 3178833) (lf 10805813397) (lf 10805813397)) (lf 3825655833) (lf 8781650092566125297862) (lf 128108608430249))) (node (node (node (lf 1368199) (lf 132507192058031) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 1736839) (lf 56628003266595) (lf 56628003266595)) (lf 8523341879) (lf 9150593986187843141784)) (node (node (lf 10403094675) (lf 2072797) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 98967321215016) (lf 129204361715875) (lf 129204361715875)) (lf 56630687883331) (lf 52232909938767)) (node (node (lf 101715631349911) (lf 3211543) (lf 101715631349911) (lf 101715631349911)) (node (lf 797232803100295312) (lf 15705210986) (lf 797232803100295312) (lf 797232803100295312)) (lf 129206509461699) (lf 59380608024644)) (node (node (lf 6375858207) (lf 3211631) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 132505178595529) (lf 486447590205374506))) (node (node (node (lf 630829) (lf 62129856946257) (lf 630829) (lf 630829)) (node (lf 127005875364007) (lf 16912539772) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833775) (lf 122610379350171)) (node (node (lf 117110136316053) (lf 140203706269886) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315234853) (lf 109963242962996) (lf 7315234853) (lf 7315234853)) (lf 8486430125394151096454) (lf 140202833862815)) (node (node (lf 50031738724379) (lf 3227943) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661720085) (lf 131956025983066) (lf 33538661720085) (lf 33538661720085)) (lf 3984911095072614334532) (lf 130857454854342)) (node (node (lf 2214830105) (lf 10200743941) (lf 2214830105) (lf 2214830105)) (lf 279256166205636650) (lf 12470404365078690807826) (lf 68726792478797)))) (node (node (node (node (lf 548899) (lf 1957999) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 15435874309) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 51682885550102)) (node (node (lf 1695889) (lf 8892402629997261095088) (lf 1695889) (lf 1695889)) (node (lf 97318121824393) (lf 15033573472) (lf 97318121824393) (lf 97318121824393)) (lf 6644342851) (lf 123709890978005)) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468971) (lf 136351656640566) (lf 7449468971) (lf 7449468971)) (lf 128107132035269) (lf 53332622835744)) (node (node (lf 4093878299) (lf 3195205) (lf 4093878299) (lf 4093878299)) (node (lf 855785096552431766) (lf 138554572243056) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449862223) (lf 8121032777))) (node (node (node (lf 565253) (lf 69826438291503) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 10201653272) (lf 99517413531813) (lf 99517413531813)) (lf 851282596235411612) (lf 119311441666201)) (node (node (lf 1712273) (lf 16712016089) (lf 1712273) (lf 1712273)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (lf 117111747322053) (lf 9298154428528259072156)) (node (node (lf 18143619768329) (lf 3326221) (lf 18143619768329) (lf 18143619768329)) (node (lf 3288719401) (lf 119860189937736) (lf 3288719401) (lf 3288719401)) (lf 58829979639883) (lf 811075)) (node (node (lf 14832607389) (lf 3277139) (lf 14832607389) (lf 14832607389)) (lf 3825639465) (lf 53331750412361) (lf 1117024664621465800))) (node (node (node (lf 79790579942186610048679940) (lf 131407411994831) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 14630838362) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 34638576148511) (lf 52233044189259)) (node (node (lf 29138736029715) (lf 16980353213) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053937981860438178) (lf 14228455464) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98531217821735768159698950) (lf 69825364451359)) (node (node (lf 88520954912905) (lf 3195163) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857203) (lf 17047388286) (lf 3959857203) (lf 3959857203)) (lf 1053955576194228418) (lf 59380607778852)) (node (node (lf 14966595743) (lf 3342703) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 132506252353741) (lf 131407411765419))) (node (node (node (lf 1679505) (lf 508967238281003088) (lf 1679505) (lf 1679505)) (node (lf 8486322024707362447494) (lf 11274616849) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1144019321196298398) (lf 122060556427418)) (node (node (lf 7822230220957885309060) (lf 17114800369) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12684992683) (lf 123157382692916) (lf 12684992683) (lf 12684992683)) (lf 44535120453701) (lf 140202699612367)) (node (node (lf 10404368998033204142098) (lf 3195179) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 270245118056103956) (lf 126458870415456) (lf 270245118056103956) (lf 270245118056103956)) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 87046200935750735069642768) (lf 12080021509) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 279255615845777434) (lf 14564368581) (lf 7584194605)))) (node (node (node (node (lf 1597573) (lf 62129856929839) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 16107044869) (lf 1351717) (lf 1351717)) (lf 4094074925) (lf 122060287959238)) (node (node (lf 1433759) (lf 6577340466) (lf 1433759) (lf 1433759)) (node (lf 97318121808009) (lf 15704662122) (lf 97318121808009) (lf 97318121808009)) (lf 13356277955) (lf 121510733455565)) (node (node (lf 100615985488019) (lf 3326211) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702699) (lf 14228602938) (lf 11879702699) (lf 11879702699)) (lf 119311039013001) (lf 123710025179297)) (node (node (lf 6241394717) (lf 3211591) (lf 6241394717) (lf 6241394717)) (node (lf 855785096552431766) (lf 139654889193596) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966989007) (lf 66528037642281))) (node (node (node (lf 1613957) (lf 110621361578709332299202606) (lf 1613957) (lf 1613957)) (node (lf 810742502202318980) (lf 12080701492) (lf 810742502202318980) (lf 810742502202318980)) (lf 1135011022027194524) (lf 119311307448473)) (node (node (lf 3422724115) (lf 2072701) (lf 3422724115) (lf 3422724115)) (node (lf 10994736874783114616866) (lf 119856968712216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 954875284611965060) (lf 53332690034767)) (node (node (lf 252215324504653832) (lf 3260687) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 62125695672361) (lf 131954818023496) (lf 62125695672361) (lf 62125695672361)) (lf 12175328519692063703115) (lf 6913024035)) (node (node (lf 2214846487) (lf 3342685) (lf 2214846487) (lf 2214846487)) (lf 66524279119897) (lf 62127843418185) (lf 1925227))) (node (node (node (lf 6198790635083801870468) (lf 140203773452495) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 15436144742) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672815) (lf 52232909905995)) (node (node (lf 86321931657363) (lf 8523726942) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703019) (lf 126455112319016) (lf 3288703019) (lf 3288703019)) (lf 118211393167559) (lf 123710025195735)) (node (node (lf 6789122479188201341064) (lf 3277089) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405347) (lf 128657222615126) (lf 3691405347) (lf 3691405347)) (lf 6241755211) (lf 495453140528414758)) (node (node (lf 12819095703) (lf 57349) (lf 12819095703) (lf 12819095703)) (lf 1116994424494424216) (lf 8855446076609906966672) (lf 129758144315562))) (node (node (node (lf 1417373) (lf 508966138500743216) (lf 1417373) (lf 1417373)) (node (lf 31338833174565) (lf 12215001142) (lf 31338833174565) (lf 31338833174565)) (lf 4228358177) (lf 1810525)) (node (node (lf 30238650343447) (lf 16980582625) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906250925) (lf 136351522422836) (lf 15906250925) (lf 15906250925)) (lf 468418346611163204) (lf 8265145767599913156766)) (node (node (lf 102814874558611) (lf 3326251) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (lf 15906480325) (lf 8121032807)) (node (node (lf 123705863938201) (lf 12482723845) (lf 123705863938201) (lf 123705863938201)) (lf 105015911211163) (lf 14832803989) (lf 8389500973)))) (node (node (node (node (lf 1335443) (lf 69826572574799) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 16912449541) (lf 29140078370853) (lf 29140078370853)) (lf 8389107741) (lf 122060220711062)) (node (node (lf 1187857) (lf 2072789) (lf 1187857) (lf 1187857)) (node (lf 128105521225897) (lf 16644186232) (lf 128105521225897) (lf 128105521225897)) (lf 1613893) (lf 139103053766813)) (node (node (lf 6715326495144419672198) (lf 3227913) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11745452199) (lf 126456320278586) (lf 11745452199) (lf 11745452199)) (lf 8560262138234951729288) (lf 123709890961569)) (node (node (lf 10805813403) (lf 3195211) (lf 10805813403) (lf 10805813403)) (lf 31339772813353) (lf 16040714443) (lf 132506789404873))) (node (node (node (lf 319495) (lf 132507192090831) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 12483354682) (lf 30239724216359) (lf 30239724216359)) (lf 4228341791) (lf 136904298930329)) (node (node (lf 5570224147) (lf 8389361724) (lf 5570224147) (lf 5570224147)) (node (lf 102815948431523) (lf 131951596797976) (lf 102815948431523) (lf 102815948431523)) (lf 47834058006599) (lf 69825498701911)) (node (node (lf 84122774184073) (lf 3195157) (lf 84122774184073) (lf 84122774184073)) (node (lf 97318524526761) (lf 14363033686) (lf 97318524526761) (lf 97318524526761)) (lf 120410282221763) (lf 7315677221)) (node (node (lf 4228112411) (lf 3342687) (lf 4228112411) (lf 4228112411)) (lf 66524279021593) (lf 101553901283135817486237712) (lf 61030076801067))) (node (node (node (lf 237573) (lf 8855513644349823500462) (lf 237573) (lf 237573)) (node (lf 127005875314855) (lf 16107233392) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309471) (lf 423388948615217178)) (node (node (lf 117108525670547) (lf 17114718431) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288703013) (lf 138549740404776) (lf 3288703013) (lf 3288703013)) (lf 127007486173379) (lf 123710025162959)) (node (node (lf 7969822190145161576584) (lf 3309861) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 92484965266054652776169490) (lf 139652339056726) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7315529805) (lf 131407277777095)) (node (node (lf 1318945) (lf 139269) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 5839151171) (lf 68727060930667))) (node (node (node (lf 253969) (lf 16175194289) (lf 253969) (lf 253969)) (node (lf 3837174995301750325284) (lf 13422960712) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 34088887451696) (lf 68725718605901)) (node (node (lf 47830836371475) (lf 139654890193136) (lf 47830836371475) (lf 47830836371475)) (node (lf 8707709976289488486564) (lf 109963377180726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455614661) (lf 1843297)) (node (node (lf 120407194820755) (lf 3309873) (lf 120407194820755) (lf 120407194820755)) (node (lf 279253966913945638) (lf 136354877866086) (lf 279253966913945638) (lf 279253966913945638)) (lf 5436465227) (lf 62129454243913)) (node (node (lf 1008894837687255184) (lf 1736709) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 103366643761306) (lf 52232641470535) (lf 132507057873069))))) (node (node (node (node (node (lf 286727) (lf 1080994218401956012) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 14630821978) (lf 2886000675) (lf 2886000675)) (lf 4094124061) (lf 423386199232135190)) (node (node (lf 9961593105864873607174) (lf 16175145137) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 14630469649) (lf 92919941079177) (lf 92919941079177)) (lf 4765294659) (lf 12839492374438441861148)) (node (node (lf 84023517546408279781031942) (lf 3162371) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (lf 114912455614601) (lf 53332622934096)) (node (node (lf 1286173) (lf 3309887) (lf 1286173) (lf 1286173)) (node (lf 105015777091735) (lf 138554169589866) (lf 105015777091735) (lf 105015777091735)) (lf 7449731147) (lf 8121098345))) (node (node (node (lf 73733) (lf 69826438324303) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 1105937) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 136904298930391)) (node (node (lf 1187977) (lf 2040041) (lf 1187977) (lf 1187977)) (node (lf 8560118005452542083208) (lf 92369177608216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 112713432342723) (lf 8265136760400524181660)) (node (node (lf 1253401) (lf 3244301) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 139650460008506) (lf 16040583343) (lf 16040583343)) (lf 58829040083011) (lf 8302034753247350751392)) (node (node (lf 12684894365) (lf 3211601) (lf 12684894365) (lf 12684894365)) (lf 8120639543) (lf 1712209) (lf 136905372803273))) (node (node (node (lf 1630343) (lf 140203907735759) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 14362001415) (lf 56628540137507) (lf 56628540137507)) (lf 8523341871) (lf 9150593986187708924056)) (node (node (lf 10403111059) (lf 2072765) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 100066832859176) (lf 129205167055019) (lf 129205167055019)) (lf 56630687948871) (lf 69825364451415)) (node (node (lf 119307817394327) (lf 3227927) (lf 119307817394327) (lf 119307817394327)) (node (lf 1080961229026328720) (lf 16107864176) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 129207314800843) (lf 59380608024612)) (node (node (lf 10805829787) (lf 3244399) (lf 10805829787) (lf 10805829787)) (lf 136901614297257) (lf 132506252353743) (lf 495454789460115498))) (node (node (node (lf 9887797121271134814212) (lf 62129856946225) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6715398561535624495238) (lf 17046683655) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833759) (lf 122610245001371)) (node (node (lf 117110136348821) (lf 17114833145) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315365933) (lf 14228553780) (lf 7315365933) (lf 7315365933)) (lf 8486466157489772093574) (lf 122610245099727)) (node (node (lf 50031738740763) (lf 3309863) (lf 50031738740763) (lf 50031738740763)) (node (lf 270246767524986916) (lf 136354072559706) (lf 270246767524986916) (lf 270246767524986916)) (lf 14027432139) (lf 130857454854310)) (node (node (lf 53328528777241) (lf 10201636888) (lf 53328528777241) (lf 53328528777241)) (lf 279256166205636634) (lf 121510599237829) (lf 68726792478765)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129856929895) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 15436128358) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 122610110881943)) (node (node (lf 1302663) (lf 811091) (lf 1302663) (lf 1302663)) (node (lf 128104984289447) (lf 15435874321) (lf 128104984289447) (lf 128104984289447)) (lf 5033746499) (lf 123709890977997)) (node (node (lf 100615985504407) (lf 3227907) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243495) (lf 138550679928886) (lf 4228243495) (lf 4228243495)) (lf 114912455598217) (lf 53332488618016)) (node (node (lf 6241361947) (lf 3227973) (lf 6241361947) (lf 6241361947)) (node (lf 104465954168998) (lf 139654083887216) (lf 104465954168998) (lf 104465954168998)) (lf 4058707078566841499718) (lf 8121032745))) (node (node (node (lf 1122437) (lf 110621361578709332567834670) (lf 1122437) (lf 1122437)) (node (lf 774711505958748292) (lf 11274616839) (lf 774711505958748292) (lf 774711505958748292)) (lf 1135011022429913260) (lf 136903762043033)) (node (node (lf 1204243) (lf 16711884985) (lf 1204243) (lf 1204243)) (node (lf 25841543503907) (lf 109961363914776) (lf 25841543503907) (lf 25841543503907)) (lf 918844288368394372) (lf 9298167940976408625308)) (node (node (lf 31337759301641) (lf 3162383) (lf 31337759301641) (lf 31337759301641)) (node (lf 62125695688745) (lf 123158724870216) (lf 62125695688745) (lf 62125695688745)) (lf 58829979607107) (lf 811043)) (node (node (lf 8117414157133615939732) (lf 3178845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825639449) (lf 62127843434569) (lf 1117024664621465768))) (node (node (node (lf 79791760533807327459983364) (lf 131407411994799) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952419553286) (lf 15033171975) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 69823216705591) (lf 52233044189211)) (node (node (lf 29139004497941) (lf 16980484285) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944578930204834) (lf 117659019165736) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 113812943986883) (lf 69825364418639)) (node (node (lf 119307817394325) (lf 3244315) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187619) (lf 119861129461846) (lf 3557187619) (lf 3557187619)) (lf 1053962173398221003) (lf 1892455)) (node (node (lf 10671579287) (lf 3252619) (lf 10671579287) (lf 10671579287)) (lf 1116994424628740264) (lf 132506252353737) (lf 130857723322570))) (node (node (node (lf 1286277) (lf 508967238281003056) (lf 1286277) (lf 1286277)) (node (lf 8486322024707295297670) (lf 11275477032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1144019321196232862) (lf 999920078253801626)) (node (node (lf 1237015) (lf 17114800353) (lf 1237015) (lf 1237015)) (node (lf 15906218155) (lf 126455917625396) (lf 15906218155) (lf 15906218155)) (lf 40136939708425) (lf 140202699612319)) (node (node (lf 87421711769747) (lf 3244331) (lf 87421711769747) (lf 87421711769747)) (node (lf 270246767524872212) (lf 128657893703776) (lf 270246767524872212) (lf 270246767524872212)) (lf 14027432133) (lf 130857387475110)) (node (node (lf 88521357631641) (lf 12080685108) (lf 88521357631641) (lf 88521357631641)) (lf 105016045559979) (lf 14564368533) (lf 68727060930637)))) (node (node (node (node (lf 1204359) (lf 69826572574823) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 16107217008) (lf 29139809902627) (lf 29139809902627)) (lf 4094074909) (lf 122060287959190)) (node (node (lf 1695903) (lf 2072825) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 16107044881) (lf 128104984289445) (lf 128104984289445)) (lf 13624713411) (lf 139103053766869)) (node (node (lf 118208171532435) (lf 3350935) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702695) (lf 117660227125306) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443769540) (lf 15101321425)) (node (node (lf 4093878293) (lf 3227975) (lf 4093878293) (lf 4093878293)) (lf 104465886920854) (lf 16040730831) (lf 62129453998121))) (node (node (node (lf 1105927) (lf 110621361574202983892762670) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 12214255623) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 136903762026649)) (node (node (lf 5570207763) (lf 68726792364093) (lf 5570207763) (lf 5570207763)) (node (lf 96218878664867) (lf 123155503644696) (lf 96218878664867) (lf 96218878664867)) (lf 1630279) (lf 69825498701915)) (node (node (lf 252219172996694024) (lf 3293455) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 7583703085) (lf 136352864600136) (lf 7583703085) (lf 7583703085)) (lf 12175328519692063694914) (lf 7181459523)) (node (node (lf 4228128799) (lf 3162463) (lf 4228128799) (lf 4228128799)) (lf 3825541145) (lf 62128917192781) (lf 61030211084363))) (node (node (node (lf 7379382255801213173892) (lf 140203773452463) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 15704342535) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 52232909905947)) (node (node (lf 99516071190675) (lf 8523726910) (lf 99516071190675) (lf 99516071190675)) (node (lf 3020251173) (lf 128654135607336) (lf 3020251173) (lf 3020251173)) (lf 127007486189767) (lf 123710025195727)) (node (node (lf 7969714099905612644488) (lf 3178789) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691405331) (lf 131955757547606) (lf 3691405331) (lf 3691405331)) (lf 7315497035) (lf 468430992672604198)) (node (node (lf 14966579351) (lf 1105925) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 8855446076609906933904) (lf 130857655943338))) (node (node (node (lf 1679517) (lf 16175194349) (lf 1679517) (lf 1679517)) (node (lf 26940786663433) (lf 12482723857) (lf 26940786663433) (lf 26940786663433)) (lf 4228325409) (lf 53332555817037)) (node (node (lf 47830836387863) (lf 16980517089) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992677) (lf 138550545711156) (lf 12684992677) (lf 12684992677)) (lf 468414498119122952) (lf 9371954918371161129118)) (node (node (lf 120407060603027) (lf 3178801) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307680279) (lf 139653010145376) (lf 34638307680279) (lf 34638307680279)) (lf 15906611405) (lf 7047274569)) (node (node (lf 725166411895472272) (lf 12483338298) (lf 725166411895472272) (lf 725166411895472272)) (lf 104466222637226) (lf 14295802005) (lf 110016824881924623630434348)))) (node (node (node (node (lf 1597587) (lf 69826572574767) (lf 1597587) (lf 1597587)) (node (lf 3020234789) (lf 16912523388) (lf 3020234789) (lf 3020234789)) (lf 68723570810925) (lf 123709622509781)) (node (node (lf 139273) (lf 2072757) (lf 139273) (lf 139273)) (node (lf 128104984289417) (lf 16912449553) (lf 128104984289417) (lf 128104984289417)) (lf 4899512387) (lf 123709890928845)) (node (node (lf 7895918115861830975622) (lf 3260681) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226795) (lf 128655343566906) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769480) (lf 15101305041)) (node (node (lf 10537361557) (lf 3260747) (lf 10537361557) (lf 10537361557)) (lf 31339772813337) (lf 14966972615) (lf 132506789404841))) (node (node (node (lf 581639) (lf 132507192090799) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 13422362631) (lf 56628003282983) (lf 56628003282983)) (lf 8523341883) (lf 136903761928345)) (node (node (lf 5570256915) (lf 68726725247036) (lf 5570256915) (lf 5570256915)) (node (lf 129204227498147) (lf 136349643374616) (lf 129204227498147) (lf 129204227498147)) (lf 56630151028807) (lf 53332690001951)) (node (node (lf 101715094462613) (lf 3227925) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849709) (lf 14631469146) (lf 132503030849709) (lf 132503030849709)) (lf 129206375243971) (lf 6644342821)) (node (node (lf 6375596059) (lf 3195245) (lf 6375596059) (lf 6375596059)) (lf 101717107974313) (lf 101553901350691461298487312) (lf 495455339820105802))) (node (node (node (lf 368645) (lf 9372026984762365821102) (lf 368645) (lf 368645)) (node (lf 100617059360931) (lf 16643981319) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866551) (lf 414381199000682522)) (node (node (lf 117110136283283) (lf 17114718399) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094042157) (lf 139649252048936) (lf 4094042157) (lf 4094042157)) (lf 127008023044291) (lf 140202833862871)) (node (node (lf 7969822190145161560200) (lf 3326245) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482805) (lf 123159932829786) (lf 1482805) (lf 1482805)) (lf 6241755205) (lf 131407277777063)) (node (node (lf 2214846489) (lf 1187845) (lf 2214846489) (lf 2214846489)) (lf 34638576115755) (lf 5839151123) (lf 8389501035))) (node (node (node (lf 385041) (lf 16175177961) (lf 385041) (lf 385041)) (node (lf 3837174991453258285064) (lf 1736721) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 34088887451680) (lf 68725718605853)) (node (node (lf 47832446984211) (lf 139654890193120) (lf 47832446984211) (lf 47832446984211)) (node (lf 1433647) (lf 14228570166) (lf 1433647) (lf 1433647)) (lf 128106595147973) (lf 53332690051153)) (node (node (lf 120409073901723) (lf 3195187) (lf 120409073901723) (lf 120409073901723)) (node (lf 279253966913945622) (lf 138553901154406) (lf 279253966913945622) (lf 279253966913945622)) (lf 5436465223) (lf 62129454243881)) (node (node (lf 1335331) (lf 1736837) (lf 1335331) (lf 1335331)) (lf 104466155389082) (lf 52232641470487) (lf 139104127639757))))) (node (node (node (node (node (lf 286739) (lf 1135037413930401964) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 15033171973) (lf 3422871587) (lf 3422871587)) (lf 8389107771) (lf 51682885648406)) (node (node (lf 1302673) (lf 132506789224625) (lf 1302673) (lf 1302673)) (node (lf 128104447402149) (lf 14630920282) (lf 128104447402149) (lf 128104447402149)) (lf 5033730115) (lf 12839492372788972978204)) (node (node (lf 87421443301523) (lf 3187075) (lf 87421443301523) (lf 87421443301523)) (node (lf 3154468903) (lf 128655075131446) (lf 3154468903) (lf 3154468903)) (lf 128107668906183) (lf 53332622934048)) (node (node (lf 2214830107) (lf 3350935) (lf 2214830107) (lf 2214830107)) (node (lf 101717107859607) (lf 139653681234026) (lf 101717107859607) (lf 101717107859607)) (lf 6375989319) (lf 7584161865))) (node (node (node (lf 172037) (lf 69826438324271) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 1187975) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 123709622509721)) (node (node (lf 1319057) (lf 2040025) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123400) (lf 98966247473176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111478853827) (lf 9298167940976811344028)) (node (node (lf 18143619768341) (lf 3260685) (lf 18143619768341) (lf 18143619768341)) (node (lf 8781505959783715651750) (lf 14228717640) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979623499) (lf 843875)) (node (node (lf 12684861589) (lf 3342673) (lf 12684861589) (lf 12684861589)) (lf 66524279136297) (lf 53331750412365) (lf 132506789159081))) (node (node (node (lf 1122313) (lf 140203907735727) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 14362402902) (lf 56628540203047) (lf 56628540203047)) (lf 8523341855) (lf 1794139)) (node (node (lf 84672462880915) (lf 16980484317) (lf 84672462880915) (lf 84672462880915)) (node (lf 129205167022243) (lf 102265856147496) (lf 129205167022243) (lf 129205167022243)) (lf 98530627489893313900199942) (lf 52232909938719)) (node (node (lf 101715094462601) (lf 3277079) (lf 101715094462601) (lf 101715094462601)) (node (lf 1080961229026295952) (lf 16644735096) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 129207314768067) (lf 57181181870116)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (lf 136901614297241) (lf 123709085556937) (lf 131407546245323))) (node (node (node (lf 1286289) (lf 62129856716849) (lf 1286289) (lf 1286289)) (node (lf 8486285992611741450374) (lf 17046757502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 860289795624386718) (lf 122060556427466)) (node (node (lf 6641530511650192507012) (lf 17114833137) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686315) (lf 117659824472116) (lf 11879686315) (lf 11879686315)) (lf 8486466157489704943750) (lf 140202699612375)) (node (node (lf 50031738707987) (lf 3326247) (lf 50031738707987) (lf 50031738707987)) (node (lf 270246767524986900) (lf 138553095848026) (lf 270246767524986900) (lf 270246767524986900)) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 6509830173) (lf 11274616837) (lf 6509830173) (lf 6509830173)) (lf 279256166205571098) (lf 14832836821) (lf 8389533805)))) (node (node (node (node (lf 1204357) (lf 69826572574827) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 15704342533) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 119311441649815)) (node (node (lf 1433735) (lf 811059) (lf 1433735) (lf 1433735)) (node (lf 128105521160359) (lf 15436226662) (lf 128105521160359) (lf 128105521160359)) (lf 5570617411) (lf 139103322218715)) (node (node (lf 118208171548823) (lf 3260675) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468967) (lf 139650191573046) (lf 7449468967) (lf 7449468967)) (lf 128107668906181) (lf 15101321437)) (node (node (lf 2214830101) (lf 3342661) (lf 2214830101) (lf 2214830101)) (node (lf 104465954168982) (lf 138555109113976) (lf 104465954168982) (lf 104465954168982)) (lf 14027448523) (lf 7047028777))) (node (node (node (lf 1220741) (lf 110620845065368920025317422) (lf 1220741) (lf 1220741)) (node (lf 810740302977712260) (lf 11275395112) (lf 810740302977712260) (lf 810740302977712260)) (lf 1135011022429913244) (lf 123709622493385)) (node (node (lf 1543675923) (lf 16712016089) (lf 1543675923) (lf 1543675923)) (node (lf 58827831861283) (lf 14228324376) (lf 58827831861283) (lf 58827831861283)) (lf 954873085387358340) (lf 1826911)) (node (node (lf 18143619751945) (lf 3211535) (lf 18143619751945) (lf 18143619751945)) (node (lf 7583703087) (lf 126457259802696) (lf 7583703087) (lf 7583703087)) (lf 12175256455500821782594) (lf 7181492323)) (node (node (lf 1302559) (lf 3195229) (lf 1302559) (lf 1302559)) (lf 8120639541) (lf 62128917192783) (lf 1117020816129196200))) (node (node (node (lf 79791760605864921497911300) (lf 140203773485263) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 15033491552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705583) (lf 51133398278219)) (node (node (lf 10182728842672787832836) (lf 2089087) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1053944579064422562) (lf 119858042454056) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118210990497987) (lf 69825364418591)) (node (node (lf 101715094446217) (lf 3277083) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557187603) (lf 123159664394326) (lf 3557187603) (lf 3557187603)) (lf 1679437) (lf 56631493189671)) (node (node (lf 12819095707) (lf 3187075) (lf 12819095707) (lf 12819095707)) (lf 1116994424628740248) (lf 8265082710607389065360) (lf 130857723322538))) (node (node (node (lf 1417349) (lf 508967238280806448) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 12080021521) (lf 1384489) (lf 1384489)) (lf 1144019320927797406) (lf 120960977551514)) (node (node (lf 30238247673875) (lf 17114734817) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686309) (lf 128654940913716) (lf 11879686309) (lf 11879686309)) (lf 44535120453641) (lf 140202699579599)) (node (node (lf 102815008792731) (lf 3260715) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685090997) (lf 131956428636256) (lf 12685090997) (lf 12685090997)) (lf 14832771277) (lf 1908841)) (node (node (lf 123705863954589) (lf 12214255621) (lf 123705863954589) (lf 123705863954589)) (lf 105016045559963) (lf 14832804037) (lf 68727060930605)))) (node (node (node (node (lf 1335431) (lf 62129856897103) (lf 1335431) (lf 1335431)) (node (lf 2751766563) (lf 16643981317) (lf 2751766563) (lf 2751766563)) (lf 8389107765) (lf 118761685827734)) (node (node (lf 1695919) (lf 2040021) (lf 1695919) (lf 1695919)) (node (lf 128105521160357) (lf 16107315312) (lf 128105521160357) (lf 128105521160357)) (lf 13624729795) (lf 121510733455517)) (node (node (lf 118209782145171) (lf 3178761) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819243183) (lf 119859250413626) (lf 12819243183) (lf 12819243183)) (lf 7969930299079227113608) (lf 15101321377)) (node (node (lf 6241361941) (lf 3342663) (lf 6241361941) (lf 6241361941)) (lf 1515577) (lf 13893198023) (lf 66527500509225))) (node (node (node (lf 73735) (lf 132507192090855) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 12214919222) (lf 30239321546787) (lf 30239321546787)) (lf 4228341815) (lf 136904298930377)) (node (node (lf 1812127763) (lf 8389492828) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 126454038577176) (lf 102816082665643) (lf 102816082665643)) (lf 47833655337027) (lf 53332690034719)) (node (node (lf 252219172996677640) (lf 3326223) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 7583703081) (lf 138551887888456) (lf 7583703081) (lf 7583703081)) (lf 120410416455883) (lf 7181459491)) (node (node (lf 6375612447) (lf 3277151) (lf 6375612447) (lf 6375612447)) (lf 8120639529) (lf 62128917192777) (lf 61030211084331))) (node (node (node (lf 7379454313395251101828) (lf 9372026984762366017742) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 15704580202) (lf 100617059377319) (lf 100617059377319)) (lf 96114251522628260181950494) (lf 423388948615282762)) (node (node (lf 117108257235091) (lf 8523595838) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094009387) (lf 131952670539816) (lf 4094009387) (lf 4094009387)) (lf 127008023060679) (lf 140202833862875)) (node (node (lf 7969822190145161576596) (lf 3195173) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840803) (lf 136353804124246) (lf 3959840803) (lf 3959840803)) (lf 5436448837) (lf 495453140528185382)) (node (node (lf 14966841503) (lf 1089543) (lf 14966841503) (lf 14966841503)) (lf 34638710399027) (lf 8855446076609772716176) (lf 1941613))) (node (node (node (lf 1679533) (lf 16175194345) (lf 1679533) (lf 1679533)) (node (lf 57727649128487) (lf 12483436602) (lf 57727649128487) (lf 57727649128487)) (lf 4228259873) (lf 68725987057755)) (node (node (lf 47832447000599) (lf 16712081633) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906218149) (lf 139650057355316) (lf 15906218149) (lf 15906218149)) (lf 468418346611163144) (lf 9371954918370892693662)) (node (node (lf 120409073885339) (lf 3211569) (lf 120409073885339) (lf 120409073885339)) (node (lf 30239992635415) (lf 128658296356966) (lf 30239992635415) (lf 30239992635415)) (lf 8707854109071898132676) (lf 7047274537)) (node (node (lf 1008894837821505680) (lf 13422362629) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 104466222637210) (lf 990910679573102740) (lf 139104396091627)))) (node (node (node (node (lf 1597603) (lf 69826438324327) (lf 1597603) (lf 1597603)) (node (lf 3557105701) (lf 17046683653) (lf 3557105701) (lf 3557105701)) (lf 68723570810909) (lf 119311441764553)) (node (node (lf 270353) (lf 1745077) (lf 270353) (lf 270353)) (node (lf 6789194545579406164104) (lf 16912621692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5167947843) (lf 139103322218709)) (node (node (lf 7896026202252887867526) (lf 3326217) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040452267) (lf 131953878499386) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443753096) (lf 15101304993)) (node (node (lf 12684861595) (lf 3293515) (lf 12684861595) (lf 12684861595)) (lf 66524279136309) (lf 16040714439) (lf 136904835915977))) (node (node (node (lf 1122439) (lf 140203907735783) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 13422878792) (lf 56628540153895) (lf 56628540153895)) (lf 4228309039) (lf 9150593986187843240136)) (node (node (lf 3025491222364862709779) (lf 68726725247036) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167038635) (lf 138548666662936) (lf 129205167038635) (lf 129205167038635)) (lf 56630687899719) (lf 69825498701903)) (node (node (lf 119307280507029) (lf 3277077) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849705) (lf 15034122336) (lf 132503030849705) (lf 132503030849705)) (lf 129207314784459) (lf 7315726373)) (node (node (lf 4228112407) (lf 3342701) (lf 4228112407) (lf 4228112407)) (lf 101717107974297) (lf 114912858317001) (lf 495455339820105770))) (node (node (node (lf 368669) (lf 9372026984762097385646) (lf 368669) (lf 368669)) (node (lf 127005338427555) (lf 16644104312) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 423388398255423514)) (node (node (lf 99516339658901) (lf 17114587327) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315267629) (lf 100067638165556) (lf 7315267629) (lf 7315267629)) (lf 127008023109831) (lf 123710025162911)) (node (node (lf 1269787) (lf 3162407) (lf 1269787) (lf 1269787)) (node (lf 33538661834789) (lf 126458467762266) (lf 33538661834789) (lf 33538661834789)) (lf 7315497029) (lf 128108608413863)) (node (node (lf 53328528793625) (lf 1089553) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115739) (lf 6107586627) (lf 7315742797))) (node (node (node (lf 385031) (lf 16175177937) (lf 385031) (lf 385031)) (node (lf 3837174995301750325256) (lf 1736849) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 34088618950688) (lf 68725987057741)) (node (node (lf 47832447049751) (lf 139654890127584) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719403) (lf 117659958689846) (lf 3288719403) (lf 3288719403)) (lf 110514274869385) (lf 53332690051105)) (node (node (lf 120409073868947) (lf 3309875) (lf 120409073868947) (lf 120409073868947)) (node (lf 252231819058266134) (lf 139653412798566) (lf 252231819058266134) (lf 252231819058266134)) (lf 6376005711) (lf 66527500755017)) (node (node (lf 2617548835) (lf 14362001413) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 47834326425623) (lf 139104127639725))))))
set_option maxRecDepth 524288 in
private def p2441550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x145a68dc0a7014a021c513811d02460efc0ae4d1981ee181a68bc33710d9345640587509a2702a405283c5194134464758a969a1f239454f4d0d901e234a685c43511ad34260ef870a995702a40528397075232aa683c2610ed9341613087689a071e2c53d4d018a9619c267fc43d184d33f62a5866e99f7207c3a84cf98d76234a67bc35106f933d62db886a99e716dc4394cf1903e1d4a677c4a10e8533b624e84b709e933ae2ed890499d31abc3334ce781ee339621b837c99c71f7445c4ce1847e1d5266fc7290fb21e143a14cdd83c603340984cdb886a0e52484c9d1121133660f389239246021266bc2e119ab0b6c23d4973896a182248ac9730a5e24544d04cd3815602a40358069107e239c403888a99a30b8416d8480999f03dc1bf4ccd86920df2665c7c50f7e15542974cc9903e322a663c1e1088211fa662c0cd06cd330e0f4870a9983100423e4cbf83d204d265ec3af19770d2c2008364995f32bc65cc89b14fd32de4738a96996b1e8c3b14cb384b60e52658c92100c932be5498a9f14fe227c5ed8a70995b32945384cab854e096c5394ca98f460eec536490791de2a5a482c9071209329e25f8602994b105c45d4ca3810a20bc49a89b9139126664e78998885f12542b384b0885b10bc039842c9943096c1534c9f9086327612f876497f7137c5fd4c9b89ba326c3b1861b1086210408c80989937007c26e87630ed2210c1324c998ae212c2646c049026d32266448b2f0f1e2b4a644c7750eee2b2263ac6150a02186a5e3c69b178d307e26a87629813188430b4c078f361d92601c6af18fd274e129839084f327ec63a8279075e321213cc9fb190a32344f58c5513de09e44e989e719321dbc3c087970f26282c4fb8a13180613545fdc8410ec5274e13c8c85191a27ac62a89ef01da00a40138c0913fe0da41b68c07111e27cc1c8838f04b610d422e8a0b143e105c62e89d317f6286a604cc8d13d631544f78c2913c603b431086170c2a1674601c0ed181109e66428c8d13d631544f78c2913c600a401380250786279c60189ff1912284c1b4836d1122105c50d88f511ce281c50f86bb18ba234c60f8603037e111423887810b1209e2601cc851852278c0768621180618543578c1f81da00a4013802506d2301c13e834913e608d44f78395086a117460f4c9981da00a4013802506d209f41a48235072227ba64bc2350ed932563588706992708d41bd4c91889a3172647c7dd141d323644f89fa9917110c46a4c89805200943c98c7c990f08d41c84c85942e225c4fd4c838d7631fa604cc0713e630241c74c81882e303263fc44311ad31f619b828098ef30445054c299852285c1dc8c7693a720543bc88d30c021d4213cc9d304f131ee397877918f312fc3a84c778052009c4fd8c7706da105c44d8a1a98ef27ec63ac89f13d53156014802718dd300e3c08797180531462bf8c50936b273c4da4c039806282a4ddc9bb126f021448a893690cf11fc433870a985331546144c6d881a0f9261cc5b70e1530a66368a0711e6286c61c8c2898e705fc3384c719052234a637c34906d131b6013802503d204da635c17f07f931a640a8c678e4e1d42632c7270ea9318e39388150ee21d4a630c25b0ec9317e22e83f698bb1aec46b4c5b89ae1d8a62cc25b1829315e190809898ab0eb46144c538d7e1c2c628c58111a5313e3698614989b205446a4c4b89ae18623acc81f0eb131264ba8949939e2522623c1d708dd311646b858b11a9310e373866a929727444a54c418fce1dc45f64c3f8c0616244694c3d9036234a61dc6c511ad30e60148027082e0db261bc407117530d63728c338a8a19c2618c6af11a530be26e861a985b096c1c84c2b8d5e235a614c89913d5309e35a88d6984b1abc30a4c238c3a1b7430a4c218dd2186a60fc8d7143d307630e861498370f141c84c198a8e19c21c5c3bd0715305e345866a982b0ef41c84c13896a186a608c727005600a43a34c0f8dce186a606c6771175276e25e875093a7276c00089d3010a093c4988963939a258a605c40107c530264ee89d508b6116404c4c0786963016014802706d1300e4fb8c0189ae2fca5ffc4c50c06162c3a84bfd89ae1da24cac9cd13292fee50388f514252fe62ec86c3098a180a5fbc4b50ed12fd625a875097e7187c30b4bf18056009427a857d09f125be4a789c712dd2fbe1a5840d06c90e6e1a4839b06d12fb6393874497d70bfc1584be99332273c4c44bd98b3e2f625f3c8550b3e02625f2c2c70fa92f8e39487d90f7d2f8612a87a10ed12f7e41b87d497bb1ca43ee87bc97b71f745d84bd9864a02625ebc7290f892f562b5866e97a70adc1fc4bd181fe03f45d34bcf88c21bc44714bcd82fe19aa5e5c0f706f92f2611f837a978f1a6403c4bc588521ff25e1c7cf0faa0be42b58078925f0c841084923925e242e032890b12452f064068752920b24140064bbf8a8e1f4a5dec00d00ca24144e7892097771e143a247fd8ffe1ff403c4bb98a8a2ede3758666976b113446a4bb38fce2ec620b88b8975f135c3094bad899a2eae2a084989753230c3334ba7848a091c5d2c00d010a24244e8892e974724bc0424ba1892a1f325cfc3c302b52e76576877915e12e6e1db8ac497332d043bc8b44972f0e941d78ade972b2e545bd877117112e563b9878516f1) (q (ReplayFast.packedGroup 6 0x7ea02ac03f00a92fae1698bea97b301145ec411b8082046a08ec041023904860208120823f010408f426b808609aa132c04304c9048e020812281d700bc075434581520d12119c031046507de05381f684d3010c134426d808609b2133c04304cd12c601984b0895b00cc25644b3806612ca118c031046108b6018822c845f00c41174e0b805e382a6cac5671b2910be019842e92e703dc1c0837d046a22444b9876a9cbf223c1a982230e89397617383449cb707a41d6847c9cb306ac3568e5780ee10ca72ac5450ccd394e26f876c9ca315143e64e4f8a8a212c3e64e1b8a8a386a726c0510a39392e2a285a29c93114c46a4e4780a205725fbc23517ed391615b83269c8707441fb4e418bb22cea71fc7f90ff601e271ec2bf07e938ee0cb88ba925b24b40424e398a721f3271bc2ed0595354625f8d509c6b1a04719c41f117538c6188830f06f538be22a8e2d8d82235a715c0cd083e0d9a714c19706cd24a603289b91251389e3628e258bb2180a711c7db1171388633b8b3c9c3f08d4076837e9c3b340c1bf49099212003270dc6730ccd386625a88d30d5e186a70bc065094624944c6c9cd13193856181830106f5384e16283f49c230ffc1fa4e0f912234624c5c9d1131538363ec8b429c17030c0ce80e89c1308341184e0780a2054a702c20f07e9380e16583f49c03014431e815a9bff19dc45b4dfd81ee2aba6fdc39f06fd37e640588e29bef091439987529beb171c3924df38d6a37c640f88d29bdf1ad44694ded858e0fd26f5c6e711c5377e6ef87509bd30ffc45c4de78fce22e26f2c7f71141378e2a184989bc3176459e4ddf911a1822401c3fd07ea067c5e14801900201dc4014ddd810a24b44ba4991939e26426edc7450e961cac2514dd984b60e326ebc7891a2d37561a8844d07c92016130839488d701d4039880488d311ac04984689ba712fc3054d638d02358c45d4dd188aa373e36788d69b9b13842c8859f1115372e22d8bd89b931ad46924dc78d721c2c6e2c57d0c05370e0eb846c9b831dcc3aa4dbf880e2c726dec3511b7710dc1bd4c578086315a6dcc34b06922be26dbca5f013136d60e9861a9b671c9c3948b76925b273c4964d95892a152a6bfc6b10c0532b641f8a96824f230c54f8673024e2a5c3f388b7153d049e5478d7f1546230c54f8cad1536355c05380a500ce01ac339883f11c610d447786ad186e29dc22e8a73113e17cc2f383a514e2105c1a4836708fa0df40938d949aff0f7c6bf88c3195a1bec6d9492180ca20bc49089c1939e27026d9c8cf11f936c604281011266271c4a34daf886a238a6d6c34b06c936ae22e83949b530d245e54da78fba22da6d2c33710e5368e3398c369aef02ac05284b5097e35da6d0c7710e8532b61ef8cad1aff35fc5454cad995a01ac03386fb1b4132b61ef869514fd241e4838a9b112a2a7c4838a9b0ce622646564da1912e1ab26cfc7270eee351a483ca831186241a6cec61f175d241e48388a311fa366e1ef8d7f8d1629fa6b1c1910e0d3536397881f1a6d325e4058c96920f35fc54b88e7120d340e076861a920f340c6bf89069a0735fc54b8d5700ce01ac3568d031a9a202c41f8d63151e1d4425a85e70c25366600e80c51a0135366ab8a9f00ce01ac356867311c610d461b8d4d14ee11742f3889f14e6185453880ed1999340e6bf8a970ede1dcc547883f0ec6135c6814d8d9146240a6bfc6731186357c54f4d69902a322a3dcc43511a91aae2218a728d4b16dc6be43df9aae019c0358673150e35fc6b486a50d5623d447488cb118e2a5c55183df15061ee446a808b00d620546988a8f1b1a15226cbc21f06d135a644d8d689a63202c6984d1b91ee2a6c1d78d4d1a353656076815514d1364e05580a90fae1f744458837152535a66b48a9e9b2309543b24d8f901623526a2c435087a35121efc6c50bb20f7a3dcc4350f71363626e86128f73021c033843d14ee0fdc0c180c50c290f7e3dc865911ae057c21a83df1a89362e27882809a37346c5384d7f8e3235fa6c4c43d11a9361e3ec8d858e521d121bcc3790ead360e1be8bd106f524c649880849b0312fc3044d7f80ce01ac2f386a49afb07a43864cab877632ac5364d7b8fb622da6bcc01d02fe34026bbc51714f535d633988b69ae7225c54d4d7181da182a6b7c5d91a3135b633988ba9ad7103445d4d2981da181a68dc3a5077234a45398a690212038c68d4d579aae2a7c53f8d698ce632946b3c89f14e135961ff88ba9ac720fc41c8a8f0e5e2a4a6b0c79b0e4e2a3a6abcd5714fe022c04386950d3e1bca6afc7e7116d357642f87cc9ab3038c0ae4d579aae35646ad870f11f9356e44b8a7e9ab329fc04580870d2a1a7c37a4d5794fe1b74033806b0dce355644d86a89aa720346a8c72f0ea1353e1a483649a2b12d468a4d4d814e02941cb83a5077229cc53481110c42056a6a5c11118110f461e680e307a1352610f8bec9a8f087c3a34d4587ee29da6a1c80b11a5350640a88d29a7f09c44364d3d8fae1d0a69dc89d14e134e605580a509ae1e7c314851c9a6f08fc3a94d358b6e1c12699c21f06c91ee632b889311a614843dc880b1a5d34c64078d2f8f9a2a4a696c11102b534ae20083e49a53029c05283970772349e0ad8a689a4b07a43834d23882e348610f836c9a3f0cdc13f4d1d896a) (ReplayFast.packedGroup 6 0x11f2798c019002a010a795cadb1e562e3a797c04904fd3cb602484f89e570ec454e8a61087a235446b858b0d823c7a794c7e90b6a21aa793c7291e4b1f7c3df4f13843e1c9c6a4882b1e253b8639488271dc13c7e1a5843d08023c7a791c21f1b593c8610f874a9e3f0d9c1f2847b1cb611f405881870656033c49e89309e3b16646ca4f1b904e235278cc8370ec53c5e1d884098696102278ac5e112193c4e3a38ba30abe242a788c7f500ca26fa787c48509953c365468a5112453c2e0248cbe9e131884783c1110c291cd639a8f058bbe224a781c23d04722e92780c92d13113bfe33a8efd8b621c1277dcd9d1802316c2d081d50de93be619b847a9def04441c7440988123bd610d83649de70a0413f81ff049d3bc64c889889ddf17842ef816517493bb62d589229dd70cdc1d5847a9dd311341be4ee78e5e224a772c939019d3b8e19b8cf2865b0cb44384ee18e8a2e8c3ef890a9dbf114422789229dbb10f462e4edb819e243c49f4ed981da0e3a76bc16717793b5649e89249da716dc27b4ed1816e197a767c0a3013e1c2a543ca870032005400b89a89d9b1c9c3948b4110922d0a765c34b11253b0e76181689d9325144984ec78e4e224a762cae90d622b9a761c94b17453b062ec86069d7f0edc1d78ac29d7b3af41d383b115bd3af6561839f1589292e2008a4a9d773aec75e8b5d0d8a2d3a75ec6b50d762d3275dcb7516b61ac45b44eb986a20dea75bc2b90fa13ad65b8867716c93ace37786f100313ac62c9859d0a393abe21b840708f53ab616388029d5716d42d789229d532c7421b83e49d4f338c4e74ea581ee182a751c7dd160d3a865ba867716d13a7e3c68adc9d3b0c7c19182109d37097c3b64e99858e38fc3e74e979c7e1f3274ac79b0ec53a4e02280410c2d3a460ea81208bab164c2ea4e8f8b3a139a678c72f19e139e673c8e8d887a235a741ce831d171f745c34e89961234345834e87901a1ef2742c1d103013a0e73a8b869d03022c04386f69cff36cc73ec7dd0e8539ee2038ce29cf331fc57c4e77939e39d639487429ce71f9c3ee8b809ce3113446b4e6f8b6e012427b4e6d81261bda735c091011a1bda734c87710fa1f32733c1d50239399625585169cc7129c28b4e6183aa048a02bc0a500ad397e72f8ac507462a9272fc3b507422aa272ec01b06360b2403480149c13294c56f4d57956603dc5804a4f9aae1a4c5274c69935219dc4f04a6780ea0602531c04500861db252fc727047e296e44987550bfe0dfa52bc7cd147e2022529c21f17dd293e3308697147e01e2525c34b075634ca523c437074211ea521c547093128fe3e682ed0fa928ee0f483b5090128ce1a8843707422f22517c21d17d928ae1a48e5e944f1dc46344021942a0082512ca01146528764fe8a2e943327c45154a05943a289a4f0ca091449275650c89d493a328844e849cf9422273a4e6c9f91399271e4f689c6937b27944de49b9941a26e24d7c9e9135d26ae4fa89aa935328144d4409993c202624cfc9e1133d26764ef899c807f00b401f403593ae00d24c3c023130d28de0188e0893b30c4c72e4057805a015a029c02d00a501560168054809b0274026404b813a012a027c09d009d013601b804c809700dc025404f806e013a04cc9d90131006600c8098802f005c04c4015802a0262010ca5b004128ce5238020945f290c0104a2b946e0082513ca6300412896527802093ab297c01049d194ce00824e7ca570041273651f8020938f28cc01049bd945600824dcca53004126be5178020935728ec01049a9949600824cfca27004126765128020811f023c010408d811a0082022c0450041010e0218020807f00fc0104035806a00824c3c9d5004102460488020808301040104065930e0192006c987001925764c3895c92cf261c4b3491f930e247a042c9b9010924464dc8910933726e44cf4927938e249a489c9c71225243e4e3890e92ff271c4ce491d938e2472499c9cd126524364e6890c92b327344ac4945939a251249ec9cd1279246e4e6891a86b727441ad497d93a226f24b9c9d1135d25ae4e8899a92d327444b5495793a2255a49dc9d11275257e4e789689283273c4af4935939e25022f1c9ab0bc524ce4d485e286b725f41ad492b92fe0d6a042c9350109249e499808480cb24ac0324925924a0192489c92700c90036489800c92232444006490f921e0032486c90d00190ea61d489729937006464d4bd180722f425d3c03b174d37360228dcc9b831c9c6e04cdd875a337263dc80d18f51d6639787589b9701146e54e01879638026a4c7771a9131561cf8c5497cf01145f341038072040a19cc0a1067107ae04f81ea819f009c06740d1804e0342111c0290445041601c8104820300e4080424b8076092a124c03b0491093601d824c849f00ec12744c7807a131a265c03d0995132601e84c8894700ac25145b9814616e2026c0250099012e012804a8b7b028c2de45bb814616ea027c025009d38261748e089cbb02a472e4d138f42344a64cc0331931175605585d489cf011427344e1808a1382272c04509c9138e02284e2895f00cc2574057807e015a2ebc0ab0bad173e05585ce8ba702ac2e945d181561742073c02f01cd03a601780e8868702a41a1434781520d1a0fac0a703e907e605381f880a700fc02941fb814e))) (q (q (ReplayFast.packedGroup 6 0x291a84dc4bf1aa542660ae8159038e07da84bc75501ea3c0a84ac7e7004122c60a988b102a9424e2cc866ea123073c233508f839607da6c2c2211b09423611f873106fe03f4486508b80ea01cc4035089898613145d2508782ee19ba842c5cd0a39420e24984e6a10303dc560507f87fa0bac219507d87ee0bac1fe4307860e0814158507b866e1e4c4384ff58b723fd44d250798836078c240507786fa413c83ac441125941ce45c88b7083610642ac9016a0e31d14837c88f06c941b622e83f4a0d7154425150699516005c00a89e0a0cf19ac33881ab0ad201e2832c41d20c71fcc45c50618e5a0d34449505b8e4e1dc440a905b0ea1417601e9060a0b72054469858720ba00f446a905b03861dc439387e7203e21ac49689371346265c3a18587090a155c26386bb0b7141864859052a0bf1874309505d902a1dc439387e710d613ac3a1505b861a318a82cc40d06cd415e377885311c541560e6811aa0a7161c828c1c31745413e1be830d06fd41362ed84b70c11412e065834f06cd4126028851a97831cbc5e05047802e006402050458d9231c2791c3b11e45410e41b8764a083176c484503f8146027427c8a78a06f1b24469502f91ea2d9a7ddcfd71f7640dc56b843d205d40f681c83e2a0770eb4067503984020b54159502f93ce29ac37d902f11ad40de81a8fbaa05f10341a58d6b1172401c81783e50fda06347c550358756294a819c30b174540c644b8b44a05f10341a58d6b0c9a0f92816c7e710d53f760b38163019d3eee7eb8fbb1fba23cc56d502b865e11ea814c4fd092612b2813c789203926ee4dd86d0a04b3d5c4494fdd9f763f5c4798fdd1715408e24b859709c1407610f8d86a01f12fc5934fbba01e29ac5168ad915ae10f446b901d11aa31144078401069632f41f183e5043208840de8fbaa0431b7c36d8f30a03f028c0508870a03b113c40e88d49e83087c7a0501b807a00e43045019922e013280bc5b900ca269a80ac7d90e85403e1d5900f087a100477c500f9e9e2e227f5c623175d3f5e7f5900f1fad404e25f90118ea22234301500f912e2b92806c681082222ea805c98d124940266b18efd1961401e2078fff8fde22e27ebcfd71ffd4016182830f04fd400e1da900183d211fa7ffcfeb1ffb2bd47fdc89b15c93fe639982390ea53fde24a856709593fd64c5890b043a376a7f5c7bb15ba3fac1d58a5315b93fce25f84f29fe3246c4924fef83d2033a7f5c7bb1fd62d2a7f6c5b50abe21aa7f5c7bb11362e4a7f4c4b71fc93f9e0f381970e0d3f6e181827e9f8f157479047bb8f76292c5684f6f9f8e07aa3ddc7bb1fb62b2a3ddc7bb1fb610f41d58e351edd3f962ed86029fc70ccc3f7886c9d57028c7554fe182b2056c0d181f68f771eec525889515b53f7e3e688c70ccd3f7621e84011dd53f6e44b87ba9fb3165c2a54fc99f92199a3ddc7bb1faf22cc47e4fd5927a033a7e9c5b50e093f464af82b29f9f12d46a54fcd8cf23f327d8c5b71a6a064c38547bb9f621eec44d8b729f9b058c32c47bb8f763a327e5c5310cbd3f064128fc09f9307443374fc7924e254a7dcc70b0ab21c1a7d4c79700923ea2795c2630ed93c7e12e838c950b067406180e68f773ec43dd889b171d1eee79586b50d5e3ec41a587bb159e1a547dc47bb8f760ecc35f86c10d6a3ec421e8fc714922a1478f4f0f809213dc78784f89f8f1abc1a586950cd6057c6954fc5847e3ae23ddc6bb0d7e1b043578fb10696226c5308a9d15b623e455f8b59076221847848b0d089a2ed47188ec906fa0dec04280bb016e08fc4e4889307d61eec4174fc38012132a7dfc34b1f7d3f0610f878d1dc13ec67d88b3e9f7f102c7144fbd8ac2242a7ddcba312d20aca7dcc66b02be10f46954fb7842a0da2662c34b081633127d8cfb115953ed602584f69f633ec47464fb385561f3a7d8c6c10d7e29f45208b4707623c7a7d7c0a3013e1c3216cc40f11720b641f1432d903a0cb27d6c451089e2e8a7d5c5ab097613da7d4cc510b1213da7d3c7f3145d3ba61a88ee89f4b036c0d64fa38ab6248a7d0c3e307ce0d640b54f9f8aca173a7cec40703d211f27cdca71002a006400b89c69f3319dc6b54f97968220545a24f95837202dc0b54f93837e06d409a4f9183861ae45d14f8f8e4e1ddc3a34f8d929605aa7c5c6831f13244c4d84f87802e26ba7c2c0b1019d3e0e00b89d498ab31544f74f6f91ae290453e89fb0d7e1b046b5867f0812242c5d18f6f11a93b5676a80ce9dfb19fc77e4f818c16180c05d81009eff02bc2ee86069efb001c0674f7b903e2dea7bcc5ab0e151c2662887089eef36b42048f75842a2ef27b9c5dd016e181a7b8c1b50e0d3dbe1a5840d06160f8a7b6c94919613dae3dd82b29ed318b47834c3f8d9a30fa7b3c5890c053d963668c709ec71fc45de4f398d7e3ce27b0c72915dd3d7e578881515d93d76577880f15e13d6e3cd8c5a9eb3135c3b64f578e5a1cac4844f55816e04127a9c70309f13d4610782c8984b03b46124f4f843e32f27a6c4011cb53d2e21b8b0e9e9304447a24f479e86098430d86e51e613d1631584d70c2d3d0e13084df1e613d0604e80a105013cfe0af866a9e7b0c14187827a8917122c4494f3b82be0f92764c37d1c623b240814f3998a21c124b7c16b12de0aca79bc2bd0f9d3cd62008f3383c2) (ReplayFast.packedGroup 6 0xa7c4d78a4b1356317422e8a20a26b17643588606a1fb09dc036814503ee07241c7509d8022003c009889f21fa271a38fc011001e004c44f89c721fa1c9c3b98011001e004c44f89c70c6a277c4eb802f005a008c31886330c4228244fc8a01097e37043a88235061e1c7c0a980ed209a374c30486bd0d721774498889b121a281420b90f08e3f09dc036814503ee07241c94635802600440078a1d0c6a275444f91348c6b0e5c0098011001e22644e3909d00da00bc016863502ba056487781c70e3e07da8a2c54510761f328a1c545117622e433987d72283199c89fc5a10f9944f642786eb11c544ee0da81b711ad0d1618b8344a27321dc4715135875e271a898c1110c4e313a892c45d11c5448e3eb8bb0a22f0c841335105901a345a881c235072944061a78892a1ef2ec450250a1861a4282878c20703fe0d92850c30108f53e8e2be85bc93e303b411a838090d321a424049ed913e287213bc277123b27b444f89fc84ef43dc5009101141209dc5108c8313e122c619b85b710e109de1ae9101001e004c008891d135609dc8508fa313ca00bc01688b104ee43dc500835d00de01b48919104a14301bc03681f7039207148924277801e004c008891d135644047d189e506ba01bc036802f005a09dc8508435143a43c489c8154a1e309dc00780130022287487790f714020d74037806d220a232c21950a193e244047d189e506920e64036802f005a0df4076910302a909de13b89fc9deb104c77a4ddd88be0fd266ac41319aa0d923b5c2590ed509de4f890f71402440450480130022003c4ea839922163e8c4f2834913be275c31989f904ee10fc8508ddd000e177407e837f0c0e182435c84bf222e24c26eec9df13ae377448c8ba300961e2c7d54ddd93be275c49d913521e23774898513583ce11cc0678366a26324ec0098011001e42bc067913106cd42be02f841506ce12040cb90af067142864f88277087e43dc50091011412442c7d189e506ba277c4eb802f005a09bc1e691351f222e8c25d90f12142182a89ac35d04de0f340078013002224744d58277086a44047d189e500de01b4017802d226a03b40a9913983ee07141fb9137913610ca89ac277086a27c487b8a0122020e641a489d700460dfc826823f046e283448485dd0c0e1abc471883f1136240a13bc9f1220228241cc8fa313ca0d241ae806d005e00b41be80ed226609dc13783cd02a6440e0ed81f7039207148815133882a079c23e42778026004400782772263105c887c89b140909de87b8a0113e20d241cc910114120df407e837b22163e8c4ef89d706ce09dc23d491d93e243dc500910114123e8c4f283490732277c4eb80130022003c21b8401143a443c31989f908fa079c0f08dad06ce3ae41be847b015e09c413bc2771c2a033c49c893f125a24740258faaa21f0d74037806d07aa10ac20089f1086e43dc5008fa3221e2792897c8391205440e4f8839900260044007847d19820ffc881512d82aa423c30a50f79f462794019802f002600440078a1d0c42226c2fb90f7140944ae3ce8764a253285447390f4a24f239c502512587ee448e4728432a2430d241cc8ce4a23f0b141fe4ff19fe2012a88ec5870ea1446e1a4839906f9446618d87cea22f258c1255115858a1f52889c32508dd4446162845f07f9443e1cc802f005a44140aa81db08f9443620b847aa20344044fe510b86920e6422080ff06f93dd610d8f7493d323bc50a4277865208d401680310ede09dc15189e8a2131b3425d860299830e6421b8cc0a20f203c46a510593e217e41a483990026004400780ed024607341be81d3086e440e1fb89aaa2033e8c4f280130022003c87fc63121fb434c50290ef21ef19cc65250ef806600bc2fb4fa393e23e8c50490f70ce6003c009801107320d2487789d521a6281450e90fb140203dc20b904b06ca38ac1be904f06fe11040ff867321f628044ef89d7006600bc01185f70c5e27e4110878b209a24244868ba3124a12ec86b50fb806600bc30e85f6a1f3235c62289baa1ef27f40098011001e226c87acca514093e8e007801100263e8c879d0d11409432e3588d189f47004c008800f13e207a437d834907320d744ef89d700de01b401188b3082e38ac21983651cb6334421a8437087e11044d583f507ee3e8c33f8c69121605f45d190cb1d4d3e8e0f489df13ae008c69288bf0e1a15fc7d150f18d723de2877c89713f943b64078be2a1d709943b64e778fba39da874c3ff1ad9439e412892ca1cb165c3b6445588aa0df4871c1c111ad43863f88f2121bf157445b50dd816205a2865c5792195436e1fa831b0595436622a80f306f9435e250855909e543560af83f69303244c4c050d3801e004c00890d191362872867c585219b121c29750cb858a02627b8c6bd1ee1432607f8606a18f1bb433350c58026004400786730cce31a2861c62102353cd621d8f349c5b114471650c188fe064423d50bf8c56185285ec87108ee1c3285dc0130022003c3948727139e212450650b9903642de35f88d2a16b0cbc718886c987b1b3461e50b3880e22e2858c40d117142be2db870ca15b0884209836488a7114c71888d4a1570b143e750a988860dea853c8371eb542960f2870ca1471e3410f8744a14303b40ed8152a13f1cac3968904a13b0eb44de4a47866e)) (q (ReplayFast.packedGroup 6 0x3c8335021801e4082823c00f208d3d0e0078f429e63003c7984f47801e3d1a74cc00f1d313ab60078eac811f003c0474e6b801e39aa74bc00f1d2d293e0078a4e811b003c0464041801e0102048c00f0121010e00780429d27003c7494045801e0112531c00f14c5200e00788029c7f003c71f4bc7801e2f1a03cc00f00f12f0e0078bc28ffb003c3fe4bc5801e2f12894c349112543fe40587bca1f706ac0d083f8a1ef224c45b8e35091219fc70b50f38ae612b2877c6c511a5434e2b5854aa18b1ca444950518c6605527d1c5670a913cb60cf81809aff0b3c17d4d5585d20b22508c00f142128861cf8d4e942b15fc8284a119016205453189b8941b1b3c22388d893cb1aec382469f882e22fa31ac00f008601143b78773137220dc3b3407197fe130c299849080df1c9c036802f00de01c213bc5cd0f36146204cc6090b0e181a017cbed145e00ba038cf03174609ec16f890a80df08f479e875280db0874017c2171779008e007804300820d241a58a191b5626aa009c219069a0da2008c0f70261003e13b80130022003c017869f13ca0f1c1df83c313aa271c4d7802314221ca485187dd21e5008e0078013002209dc017869f13ca0efc4e383c3135e087c1e389d5197a26ac0118a0d00da0e0c862884b0eda1d9426a859714421ec2036c00f0026004413b802f0d3e27941df89c7078626bc10f83c713aa32f44d58023141a01bc03680710c6a1f5c7278a09013205f41fb91371439282642690aa8c6b004c008800f1762434c5024071801e004c0088277005e1a7c4f283bf138e0f0c4d7821f078e275431a878d197a26ac0118a0d00da01c450483f7030602540868549072a08d413d8337142a20dc510c7cd0fae1fdc87b4a0984ee00bc34f89e5077e01bc03690d3086524760248f2d1f4613d234fc69f123928063f989fd883222e24fcc1cd02391a7e007801300222874092910f06ba008c506802f176209dc0098011001e1f9c3ee8a15139e20dc34f871f8f3a318234fc89707a5008e01189fc8067104c110836c806312fc016c5d91afd008e01989f9001e004c008802d135200bc13b90ff078626f40118a0903d20ef44e380311a4a1c3435a85b722522882018c0130022003c0184033805a008c0098011001e00cc512861f1aa900ce0078013002200b44d4802f04ee43fc1e189bd004628243588d25006319dc887402d804628240098011001e09dc01790ff077a271c1e189bd1136281420b8e5b086a1a7c38f8a010062004c0078011005e09dc87f83c3137a07a41e289d50ee61c9c019802d072a08d41478dc10ea612d440585190b4a1c2c35786bb11c6288238fc011001e004c4e38a091136281420b8e5b086a09dc38f861f0232277e37486148d3f0044007801304ee00bc87f83bd138e008c50483c3137a226c50284171cb610d43a6869f0e3e025408c86e913af138c30d469f93f20044007801304ee00bc87f83bd138e008c50483c3137a0f144ea8a05082e396c21a8a01006212fc8818dc08047004c008800f04ee00bc87f83c513aa1dcc1de89c7078626f413787270c6a0dcc4ef89d700461a7c87d90ef140218bc4fc84bf1b821d44187889b140a105c82590f1049225844b289090bb641345ff8ca70382021234fc0130022003c34f515b846a03b41ca50ff802600440078a1d112e003c0098011143a43fc50489af005e18d413b89df0046226c502915b024a0efc4e3821f1a92105c3f887f306da0d9471a915d869e3b528add157005d355603680711aaa43ba87fc02f002600440078a1d112e227c4e390ff07a54566198821d04f5455e44f83d2a2ab106c8a9c67d1175454636588d6a29f04641ca514d883e03341b6514ba0b6008288cc2670646446285dc5d92175452640f88d4a28f16948a1c329111543f624e872b0e8d43d61a68904a18b09dc22d84590131321e0768c86a1771b14303509d98a216f276cc80b0f9d27d648b804a93d318e428b402f93fa225c008800f0026227c4e389f5005e43ec34fc6730d3e43d2017c9f50df6004c007801113aa00bc4de889f138e18d44ef80231402226c50284171db210d423e81e313d228846528bb1187641943f88f8a93d32ecc4f44ed980260044007889f138e280420b8ce3139e26f413b8ed914420e3c1c68e67046a238c477880b217621245ca875313713b6637d8011001e004c44f89c704ee277c0118ca51762419433987f121de18bc4fc909d1f163b6466e509d93be275c01185d9187619f488484451887111c49149f58026003c00889d5005e26f444f89c7141207a44fa910f0c6a09dc20b847d086a0e3a4faca090026003c008802f137a227c4e389f5086a226c50284171cb527d613b800f0026004444f802f141200c45128119137a443c38fc011001e004c4e3806f00da22cc219871f18d2329238fc4171412004c008800f19c6396c4e7871f13560fd416280990a8a1b948628ca48e3f01b400783d5087a30dc0c08a210ce6310a018c0ed0022003c00989c700de01b42fc811d1cce074c0e691351352226c50284330cd60fdc3398d6b13e900be008800f0026227c4e38277005e00b438f8a0d213a18c43108a09140243f40a980ed021a44d44d4889b140a105c67189cf00620e341319143013100c631a8277005a004c008800f006210d41c4847b0652) (ReplayFast.packedGroup 6 0x241e53f8a830c3a241a8ecccb9153e29fc04480870116227c5d98f9aa3af065c7c54ddf897e377a8eac8d723a706fc30351d1874a0e02833c32f20cd241e05580a71506241c36e8724a39f10d46c751cd841e0ff2724c81d1c913ffe20c8ffea39703d436786069ecf162c7b351c99446026c22291c7888e2e8a8e2c4071bcd470e222882b11a947063ca8c7d80920ed463e51a98a8e46a28dfc7d7197222e454f51bd883211ea8ddc57f0b1621aa8dcc443179546de2a38666a36b1db43b1828f0f6146ce54988d51b1210d453b83f505561f048d8c5210ccd46ae05580a723561c928d7c7931a2d46b66308a6ca3571b4c0718a82a3530b1c4cf51a791ae234c6588445088e439a434c8690e15469616f847aa3470e54147838ea34305fc1fd519f8fba1d128cec7f1116d466e33d88b69c77107c71d836c8f6b195c3da88d2a33326942dd51958fce1d0a812c17f0cdd3ede41c8a929c3f18c45344d3b914617e41b98d3b1c3e35141e64e81913a2a7a70fc08b0112021c2fc83731a760f247cd83971c3e105c65c8a9e9927324c3b24e1f869202a405380a514420d9c10980c90546387c0aa4dfb882e0d9a69dc0a7014a021c35544b78152029412d83c3054d0f7e1a68fb687170d4c11b90a881c70e2c093919518fe0f7c25b85ff0bb61774448888d07162a3c69d876f024e46540718a7b14fe235c4698311037e0224043808b1a8a3e6c6fd8581103613cc54b849b0f3a17dc53680c91a4d37ee511809b13ba2e8c4988909128a08647c087470766126c0098d97819217da25bc38b151e049c8ca80e314f60f7c46b88d30622202c0df8a230136022404389dd011644243018ba3126212d425b8d9714e635143b68f9b04b64184536890d0762087c057834f06d1365e51189dd01fa0dd48124d45913e29fa69dc0e307162a3c46785f90112021c0458127232a29fc469880b0ec612d427084970c061764543889f1136199c7cd8a9f1a8a3a021efc3df14fd1aae0ae815b0182048a1efc6ab01c629ec05580a91b2e19cc1ef868b0d2a34ec5458a9f152e1aec469880b116e1f5c4454d978d560e2c54791950c1612d4469880b0ec534ee33983df0d162a2c35d8d348d571dbc1c58a8f024e4654469880b0c16181c25a888d112229fc3558a6d0112021c045889f0eda3e6c11a825b1bf629ca355c38b024e0224043808b0d5617dc44f80c91f36349e1d88d968d57126c3a3821f1acd038e1c58a8f144602ac05289dd09d2049c8ca86ab0ede1e8c3cd8a6d152e038c305860711a612d444685dd0bb6206c28b84c90936264c3a382171211038e1c58a8f0d561e8c53680a7014a03b407183970776349a071c0ed151e1e6c54b87a314da1dbc09391951446029c052809b0112021c4ee808b1a7629a40aa80c9233229cc07f80fd23363f944698a7f103a206c0718ba31f36004c484519b81920224043808b14fe038c8cd8f9aa333029405381550192056c3d18a6d0ede02ac0448087011646641df85171f36126c8cdc21f1aed34ee0768a8f024e465405580a501ee03d40788a73233234ec28b51998ebe342c1ca4d3b8f362a5c3d18a6d0ede126c4698a230136277440e881b17463d5c3a187470fce087c69d8a9e8d570e2c0939195151e288c05580a9014a026c4ee806b0a3a147c25a8493093612c4301860b111a17742ed80ed11a6235c4058435062206fc3558a691d4a29cc1ca825b14da1e343a187470fae085c4458909152e206c5d146ab814e02940aa80d722c61aaa8cac0ab014e1abc35d872515150e2e1c588a3232329fc467889b11f935de3a3888f06d10e2e05580a71b361c946018a7311461dcc6bb8f65119e23ec8c88a710e4e288c05580a70136277439286af11ae234c21a8447088a202c40f89271526251c8ca8a7b097e374c3aa8f81212e03b411a838b14d946563a685f9015602940459195232f1474841851ea32b1d342fc80ab014a022c035887d2326145c5d0889f0961464e273918f892e1f326bbc7270156029c05288c311ea1c9454b86af102a318c51388d9096a12fc6bb844314f6126c28e874703fe463a8c8c7270bf202ac05380a51a8a2a7c46188f50e4a2a5c3578815144e236425a84bf1aee110c53d849b0a3a1d1c10c918e9a8b0d7446780ab014e021c0348067011622cc20b8bb1194a338c21987d70ce62a4c39286af0df2234c46b880b1a8a19943e6518f8e9a288c05580a70136230c47a8725152e1eb4357881518c6289c13788d9141a1314222808512ca09228c6c7d90f79462e1c89117071d462616387d2a30f108c2128078a30b24dc4e551838d76234c3018589099124be3e382f7125e200a8c0c45f10a2238a84bd0110c06182c414888d0bb6177484b517f8e76224a8bec575035601e278ac5df1e2945ee1ab88929d87197c32b81bb031a3b0a8bcc94f02d145de3ce917584b21d928b9c7f119dd45c677e87050e0e16ac0c88922a2df29cc00b8015003228628b6c8bb22d71bfc23e516991aa311489d8305174536ee5918dbb1619459e01580290e95458e3b291630ec545962688044a2c713441308044a2c31cec8374c97889a2ed464b837aa127424c335497f8a6225fc4a749bd94d2005c00c801513793b1e1a48ec6a2bf0d241cc837a81cf069c0735137901a2bba833c33512453f962428fe4801f)))) (q (q (ReplayFast.packedGroup 6 0xdfc65880ef120929c64589191154623ac54d83b9049a012413e821f130735145384957927e0342458d19115461e2c3c38d11153509368c88aa3046a32bc53d824d0ede1e1c6568764849b093453983a3014e2a2c6578a7b046a22c43b68765096a255c3ce8a6d046e08ec02484f709ea16ac24e8cbf1446026c4ee80f301de2e924abc23511621db425a8765049a29cc1d180a7151632bc53d874d0136277454b85b713062a6c3d8826f09e6128465b8a930fb2361c43588731a260b6c187824b12c225044ab890b12ea28ac11181e5215d32de657823523222a8c458876d0e9a049c045806b196e1f5c3e687cf092e13842a486e7195619aa689c72d03fe1d1265bd191014e2a2c6578a7b049a29cc54b85b7046a22c43b684b5074621ac18784f3094232da687d185106932de4398aa30f661d340538a8b013627740f483350e161c3435791bb11c620d421a89c3235211f24c1ca97195e22c44c19191154635846874983846a1d943d08a6d014e2a2c7718a7a916346445518caf14f6029c545880b107e212454b8a930b6e1e3e3ec886a849b029c5458caf14f64644551824d1536344c536878f1306202c41f88b1152d260e6578a7b049a2a6c6898a6d00921e3c0538a8b046a1db43b284b50f323b4c54b424d995e29ec126804923222a8c1dc80a7151608d40f4813501da0e5421a845d08fa11fc53b8407066e32dc54f424d811602240438a6d1a723e6c8c88aa3077232bc53d878b06e6029c54582350e9a288c04d89dd03d234fc1ca80ed026204d466e80cb14fe3a04186824d12c225944a089631eae25d44c18ea50386115c0428401197a162c2c3857f0902334427983391fda242a752c78b014e2a2c04d89dd0e163ee4278892504421d1a740c0a7151607a423e841711362a7a69fc0a7151610d422e8f4d14ed34e68c88aa30772029c5458235077a0e3421a845d14ee3e747404caf846a34e453980e39a7e2a6c07180a71516464455191e5152e32bc75280ed072a10d422e8a771e9a07a423f8a71066e30545364cafa32232bc5514ea58e9a049c8c88aa3014e2a2c044808700d2022c03584b509ae1344541860b226a1abc5438a7f0cd6199c44d854b1012212465587ce9a7f464455191e5152e344c3cf8a6d0eca0cdc3c4880b1092479c5494d399d4a4644551823523ca2a5c07b8a8309ae34e43b4876d15361dbc3d1880b109229b454987d91a7e361a752d19115460e8c11a8ea5112247a4657c76d109232ba8f4c4b509ae18245414ea5846a3a928f3c7d910d93a968c88aa306fa10d4657884911c61db435784b509ae3a945414d878f0a361a8f2c83f180d478e07680f718022a0a8f0c82b11aa0c346b95063881e418a8efc1e91871477608e918aa323356c8c851db85be0b9424051c98ac2156c38651b385ba0ce28c8c0a723213de635f8f78a35b1b048d5c44711ad46a60cc890aa1af18cc53f4d9b8ede1e348d64d738e4e1d4a6b0c7e7152e1e646c94d598cee369a698c7eb196134be39387771a6d346e4078dd69957021c0338cab00360b1c0c04cab811201a44cf817f059132a635a8c7e9243125c27149078c421852053ca7f014e35ca071cca91955029e53f80e314f618bc6cd80a701561c94483808b010e2a8c8d586f90d5e248425a861109ae2a3c6e0823518fe235c66d8a729243248454b8a7f01c629ec3178d9b0156241c0458aa3235632e454f80a500d6145c731851d093615243b78d6110fa21dc3a187dd1a5d248653f80e314f618bc6cd80a701561c94483808b010e2a8c8d586f919722a7c35780a500d201ac430905b10122a3c26b8e6311a615246984907814e366c0558a7f01c629ec31787250d5e0224043808b120e1b5c54385d9124212d4301492191de2a5c0538d9b015629fc0718a7b0c5e1c9436b88db19720294045806b0a2e398c24d854914ae337c54940e39a36356c54d8d5919722a7c4908a77080e29fc37d809b13ba10f486b80e31505435e53f892114ee366c05580a70c3a1c943578e8c9c3f064c23e40e381c618c423e88b914d2078c61b8c3b08f6158416f8f8a9243248468d4d5994fe029c052839707720ebc5348a710c623562490ca7f1ae624846cd8a7f0156029c70f8a830c3a30c43924e1f919e32e445188fb10c22a7c4908d9b14fe1bec511809b0112021c04580e30c621c4453483b911a6235450686cd0d8a10d422291c9125a2a1c4b989750cce2f3470f90d711761584341805f20f2065c0c98c8d0671435e04d89dd07fe106c20c83f512161f8c8d48a929c3f366c3888bcd0cce32e454f88d5086a22e41ff91b323520fd2490c921195d346e55188ef23b5248653f91db11ee2a6c49083b91c3e346a490ccb9153e29fc49087d71762359a490ccb9153e476c47b8a9b10161e2c4778aa310c229fc3d980ab0152026c044808713ba022c44587cd23ba18c430e8a691506435c547889f0f3a3e6c53690651f52087c8708f3d1c7624828eeccb91b3629fc05580a7010e01a4033808b00d61c948d586af0a92227c46b801d086610d40c183f6a1af23dc54d88ef1546038c3888d9b0112021c04591bf150e199c5e6854721ae267a8dfc5d90d8a329a86bc4bf11ee2a6c3bf8cb9153e1bec04d89dd011601ac1638be50f9e15243eb91bf0c8e22dc20d841921ae3e2a8edd1d9152d) (q (ReplayFast.packedGroup 6 0xa92312c6250c25480e1318764a40322943b151ff80ce05fc0bb817d0a8a14fc2a38f9b00f2271c16191f90f9e0c9474e91fd85ea0fd28fdccb112be0ac28fcc0670a8e14fc0bb817f00f224bc04751f78f9e2bba8fac6d51f3547ce40f8d2ea3e3235c46986570622161465151ef9d1a2b828f6c25f042147ae44b889915c947a66bd8aeea3cf1ca473e51e3897e1dd463351d995c20d4456f518d8ad2152a8aec21f158d38267048ac4a03b074c2334ff58ce2199c0d081809f77145424b84e6915b225c44a88990c2618544528fbb1ea63d8c7fa85971242125c28f918d11c6074c54188ad215e0c7418b901d021601447498211046601dc17b915d0a9540760338613092e165c30a88a9114a225c44a8899203a014c551801b054219ac1188569235301cc356518d912a184c30a8fbb1fea125c2cb8fb7113223748c68093039a216c33587cb0ce60ff445b91a923731f9c57851a99ad646463f38b1ea31b42bc428831f0a9601d403b8569086619ac1fa9185818a06027ddc8971f6e414c7dd517795be2a9c5709163874610dc7ce515d91c61f3c0e9831d215d44de45b87e7194a2bc286bc7750ee22cca857c067002a411a844c8e3063a1f5282ac72720a936863938da0a0d72bc489b8aeca0ab1d443bb877115ad414e7108b3ea03b019c8238e93023622b478f4ff58cce19cc7db8fbb912e22645a287e70d3e2b927dbc897112a2d227d3c2c107e93d8e7aa86710cce06842b786ac9eab163c2b285d29ea710bc3388667034215c43564f5184ae0e32798c1f703f2068c02881589e1b019c16288029e070afc77ac1a708653b8e26986129da7019c00b8019002a2812752c51b0a3a15b42584e819e9a2afa73fc7d70f9a39ca6cdc317054d364e0e98bd8915b019c23284631506005c00c80151d26411c45683909b1b01441534d85864629fa6b8c1190c2929fe0338a7e9acf019c3788eb3002e00548b7804300820e5252fc77714bd325e1a88c969ac31f9c6a44d3b919e34ea6adc3a3237121663d98e7e873b0e746d448578fc23612353c857012e2162351c6a300ea1a9a6aac0a31fe9353e3c38cf480db00a40364d458f0234da69fc03d211134ee1ae8fba8f77233c3dd4d3980763c0a688ca0b1e1933ee394918c99ef0eac77a4a2f8eee28ba66cc72f19f5334e3bb8fa69973210c8bb4a158146285265bc03d20a532be424876c995b121c8354cab83723d5262bc31b1ea124862cb892097eb08346aa4aa3818a415254fc51b0b22147a54dc067002e005400c89b8952f307c54949f9818a27e2549c067002a006400b8a62951f2b6412d8b7a9517035c0634a8380ce315a53fc0171e6129ee557889b157d29de3dc838c94e71ad43834a6d882e29a61cc8d4e94a7078466c49dd81960da24c0c049076a0a0225bc77b2135108622e838c849b04441df839081531afc63840a78886457a04dc2e105ba09ea033cd5b00cd022e4c0842080cf019c53f408997ea145a033c89b014e019c4308902810f0e7c1bf8367015e033a033cd45153e0224043808b1f362a5c05484b715360ebc20b8a53043e29b43d38a7b0e8209343f887f300ce029c545809b13ba22ec71a8929121625ec48c88b100963d4a529c7f10fe6019c04d89dd1c760d948ae836c944724fc06749fd97623e6a055c2c70f9d02a625b9191154602ac05487d70fba3edc44544b7896e22e24c1c0fd06fd12de20b8982849b2a6c0338a6923222a8c3b787730f161e143c68a8f14f62a5c53684b719a63c6453984d71506435c69d406b81da303a034c43719ed019e0358a8f0e4e464455191d9152e29fc65c8a9f049a23ac54d87730e8a1f5c3ee8a9310721f346b383b9014e2a2c54f8089010e01a4033808b06ba10cc20b8a2114e632945f78d3f0cee29dc4718a87133f19941fb424d99722a7c53f91d9014e2a2c04d8089010e27740458897113e2a6c7cd83b3043e088471a824d0fe2242c4bb81e9082e22c623e848106060ce2126c3b3014e2a2c04d89dd03d21a7c20b867f024f11f4240890b060625dc19c40e3912e240a052c0f714e101ae53f88b114f60224043808b112e2a6c0358a93014a038c12d8a6d0f1a227c7cd821f0e52464455180ab015240743a28a970fae20fc3cd888a814b22c453d824d14e60e8c6558d6680d7225c54d88b114f609348c88aa30112021c04588491136227c54f8f9b076627f4035849b014a32ac53940a5876622c453d8a230136277407182611b36096c4cf8a6d015a087c71d87470e964194396872b1ec501ae44b8a9b01160224043889f1f360ecc053889b153e46445518849116229ec12680ab014a01ac25a84d7150632ac53980e30ebe096c28f8a6d0bda294c0938a770de64492655d1e314e30d241bf41278eca1d34093825b22c629b45298a77179a05fc3578d71018d01ae4fe889b153e46445518849011201a4045806b0ec63a543b687a3152e295c40487e70a921f3c6558f51041e099445c83ff18bd27f644d8a9f014e2a2c05580a50112021c04584a709a2398c24c85470c3e14845438a830d62176433b8656916322c46ad8a9a916332e40538d8d116209348c88aa3024a02a4052883f11d62a6c4738a9f077229c4536879d18c2364c53989fd195a084c1548d45079d32b6511809b13ba1d2c3a290fd11721284447872d0836) (ReplayFast.packedGroup 6 0x2bd446a880f15e2452457688d70d5e202c73f857914de27ac5188da70ce6199c2cb91f99d2a1d8c571876f18e947de3ed8aee9cff2b94603cc0715c647ac5798b9d15ee10d453789eb1462226c57a878b11aa311446b880b0d5e31d45778e7f1f360c743e787d50fae15ac45c88b723ee2bac8fc864718761524573849720bd47e65ce8af723d62bcc21a8c4511ae28c44f58a6f0f16235463a8aef063a202c3e787d50fae22e445b91f70ce6066417e86af15d219ac2a391f902be2b842078f8b22e61284447872b0e4e1cb43a583eb15da084c15991ed12e2271c0568910a3ef19cc0cc82fd0d5e29bc4f58a310d6a1b0433f8ae9174619ac8fc890b081e2b8273fcb9d15ee10d446b86af03a6073c73f8aeb0d761ad45738ae90c2a44de2f3866a9cff073c0e98b9d15ee10d446b86af182e2ba461d8c1d15cd31d63948ce30fba369c413874522e606641708913121626c45d186c10d961a0a603cb9d15ee10d463a8ae718762ba491c8aeb226e47dc345923f11aa073c7cd8a83063a39fc3e78aef2292203c5768c0715e139fe5ce8af7086a31d45738c3b15d248e457591f70d1648fc44d8af511ae1abc3338e7f0fae22e490e91ff080e2b8290ec56b100236542a585cd092e21f428a51f798ea2b9c89b923915d62e7457b843518762ba48f59241247e073c7cd831d114223045ce8af7086a48748fb523fa47e19aa920d1eb173a2bdc21a8c3b15d21a3c450523f973a2bdc91ec435185539fe63a8ae7226e48e4575862f1cfd44de5ce91cf15ed39fe8f588a118ea2b9c91c8aeb173a2bdc21a8c3b15d21a3c460921d15de1f3c18e8f9b1cfe44da90ec8d5101e487291dc17707f548e65ce8af7246b10d462e5001857e1f3a63ad2350c46187c57590010c5631d4553500180ce47ac5798b9d15ee10d44f58a3105fa0c94190831d1eb22bb48a48aef0f9e1f5c450877317da1fdc3fe8af1030a205446c886d10d61b0416d8eaa98eb48d430f8623173a2bdc21a8f9b03ae074c30d8c75096a135c2838aed1b1e47ac57983b915d62e7457b843522922bbc8f588a1144e2bc43fb888b0652400291ad2391f36075c91a5239a3d62bcc5ce8af7086a29bc4f58a3105fa0c94190831d1eb22bb48a4923915de2bac3e787d724761dcc5f6889b15ea22e445b8c4511ae0664170867f0d82248a91cc31d064a2e7457b843523d62bcc8a48aef0f9e48ec3b99238a4772e7457b843522922bbc8f588a10fee2bc440a8a2711b212d43578612a473019c3eb8b9d15ee10d48a48aef11362bd4393874320b622dc24d88d715e219cc2fb86af0b9a38fc0d18724a46f0c5c445523583a61852919c81f15dd36363d38d8ca45f035c0858156a4530ee4553521d91ea2bc28fac1d7226f073c3354e7f83ae47d2670caf3074a2b7a5cec8df1ff60ea657a8ce115e20ea422e91c515c10ea66708af115ea10d48f58af314de27ac5188adf07522bb45ce8e7f24621c9c3f38c410e8622fc89b855d124a2564803837b0eaa0d4c1aa84851219401e11f8245044539fe56f91eb074a2bca1d4cadf11ba47ac5798ce115e22bd421a8a6f13d6240c1d286fb1fa22b84230845f1f3615e4803921d09d248a425a84df0b2e2b9c918922d1cfe48bc1378337079a015c23f81db11421ec41d48aa70c621aaa73fce7f117d48be53789eb14621f9c917523188320cd423d48bf8836387c45f522fa456249407f895914560df2916c5b3094213ca915ccb1124a24b44ac8a2b216948a657887630eda08d41bd888f06a60d547ff84e915e227ac51891eb0f621f9c3a1874504de1274111891112b54876803857914de27ac57184d50ec61e8c56187e720e63692803d1eb15e61dbc3c8876309aa2b8a7e8c40706a230dc85990071d720f941f18561031a1f6c65890a1040a3f42670c8dd15ea10d44778aeb19c21184232921c99c32bd4477922919c23e6a914caeb086a118c22f921d95be2b841a88407186e0f94339867702be4872670d1eb15e63384914922b0f162b8a915d1eb15e613548bc5229a3d62bcc3b7876322f31dcc57650dd8cba195c0de90dc99c323bc5758af523d622846708adf08ba2b842038c3719c62bbc339867717722ba2670c579012e23bc5758861119e10d48f58af306e60e942338ce10e9a48a4577917906f608d465787650b2e39a28bcc89122f148a653789eb0e521f746d38ce31bfe19cc33f868108322ba4333890b0a42270c5ee87c3061620ca670d1eb15e60e944778aeb086a29bc4f58a3115da3384448837b06fa091407680bb24522bbc42c8da719c61574244868108322ef2914c0671c361f5c3e787cd07e60afc16385390a8601e44e3922781b6031a670caed0e4e23bc5758a6f13d628c46708aef112645e603383d514de27ac1aa8e1b0fae1fc43f987cf0f9a0afc29085450a7201e457481850cee19744898657037a45e270dcdff116e386c5744ce18e4e1f7442c8ee71b4e338c2ae835306aa1a0420c89291962256c4828a2b090a3382912c3511125488e08a808ca443074c063429980ce0a64029521fa1662bd290ec66b15d1486e2c78f9e915b23b445388ac820f041c046521982f6201404652179fae2b8290acc7f15ed484e82d8af0a42307540eb838ea41f0b9c1a1520d98fe2b7a905c43d15c1482615587bea40f18a4490520584aa))) (q (q (ReplayFast.packedGroup 6 0x4d361d7934b86922f229a3d34707de424a9a4ce7317614d1e375845d012a007c00d89030cce14dc2cb858f085e12b4849862f0c26227c2fa851107e605dc392812300f207d40ac83cd05360a5c17d5345913612c29a1c42900f14d061cb839f072245ba99fc5591f154cf60bb81a707f54cee5d3837aa67301e429f8e96a66f1f3c3fc8e3f266b461c91d533383a607341fe5331839a0314091532f843e0eac13e532d8ee635ca995c80d0e5e1de43a8532990461d4a973c01725cd4c9e3f38744a64b424c6ca866ea64720ec41e90aea40b089c90253219092238a7f8c6130c2a137c08790ae930b079c0f48ff088af261422b4ed782c63b5a77cc3b71df14aee26b92baa63f10bc28c531d8de21bbc53f531b82120f4a98cc4650dc6238a98bc7db1a2d0bae0e883fd1c860bac1654e6f957e2e2c7378b72a5a74b4c37788df11b6359c97ac263072a4bd43088e9aa5a74b4c00d92e1262e118c23292d4a62f4b84471876123fd4b4e96988e325f2201497d861aa5a7118c23288dd25a64b5454980911d660e261c4876ca62b25240b45313881a388a988c61f1dc54c3e4bd88b0a61b07a420b8bb311614c2e12b8394a613118c2328018a60f0f0c98052838f464a0a97bd2e10de24bda759c01909b23aca982c46502260e52941c85325054c0e12d8bfca603119497fc10d072544ae41f912aa5fb151c3e652fb89ba011297cc11925694bde97086ef00294bd697a839523fe4ad49748040a5eb11948a752f3882e11f2978c3c300ae05526e5c4df1b96116422d8a92a5df07a45ba52ed9b0a1da2975c76d1082210c00b52e989ba1db2731cd9d0c3e164c73152e7802a00644e852e58b42075c1928016a5c7335c1988280a5c3045c30d52df909a212c85752dd9082210c85752db92b2249296cc5472495482690483f4a5af0ef46ec52d589ba137c00a8044a5a7098400b92d190a6394a967c019002a005c51252cd8fb621b2965c0af02093cfe61b83e50ce63cfa964c847108a411a963c21307fe0dc2962c3bd1ea14b0e59b8ce316614b061dd804902654afe1dd804904f94af63b28263152d4aee3d18766a573164427052b784c6118c1c652b590a621548574eb39d66186a959c4d30c311c860ac815303361c840fb52398db248e2958c83d255f0cfc44550e7904e439a956c097012a01e40c1854525560d1c40082faa557221443e82faa21b19ac33381770a7e01e27dec417221a11f45d88ca505be45a40c98fbc9c7b109c71e4aa987720e9455452a987722ae2953c46321e54a9619b9002a547101c21e8c37216611f423d867b0cfa46944859168a543206c81b529f8cfa248a7e8c4371fa14a761618016a53710f41f152998852109c03c52978a4e248a94ac26108dd4a4e22e842111c60e541e18e66a52323546228ca2a34b0b948d2438b87420e2a947c83b107a0052946c7730f1a2b4a497c78d15b5019e033892ea2fb019c8be400f80ce003a810c0672041411e03390469e87019c7a14f4780ce3d1a74cc0671d313ab60338eac9d2f019c74b401780ce005a00ac0670029006603380189d67019c7594dcb80ce372a401c067100538fe0338e3e9937019c64d4bc780ce2f1a5f3c06717cd014e033805280ab019c02a4bd980ce2f6203cc06700f12f0e0338bc28ffb019c3fe4bc580ce2f12945c06707ea0fdc15f817700f14a261b283690e8e06542af8924a50f1dcc1108bed05ca0d92942c79b10824a0e26a8766a503019c53f80150032005c0228766a4ff20fc8f2876309aa2a0a93ec7270ee61d0a696c3c31a5949ee03386970d2601e293cc38d02860e528cfc729233d49de17a8230a4eb308c36e861d022e046447186130b3e42bc92b831f07fa067c0c1527387863bda938c3ad20953e0e03380191f0536de03386eb0dda36da937c443171949b63c1888f06fd49ae581823f16d549a6221837c9fa30e947e8518780ce461a218c1ab0861499e49d89508c7b019c3cf85190a2a18f40295265886e3f42931c0670ffa1f3a930c6130c3618ac08d4f8780ce00647c34d9380ce0e443b48d930ec9497e36e8902a4bb166c92dc671181e199c92cc1a11cfd495e22f83f5063e238a721c1d71c85495625e85ab09ed494e13d847106c949461918264a49f019c34e86a100f14936349866ea4971f4c3e6831f059149260338017002a00644d55247886e0e946c15245863a0b223c1c23f0f061d52921c597092e1522920c6910cd548fe00f8543059548e6033853f00f21a440b8866aa43b1e843b24bfd8f462ff28ffc117072947e6049809709c2461600e811ca1e721544714e7f839a461270dcffb1cfe2e7457b843515ea235c35791ff0fae22dc3398e1b15de452457690f309be165c573866718762ba2879cb9d15ee10d457a88d51c362bbc4078af122922bb440588d71cfe15e453789eb146247e270dcaf5173a2bdc8ff87d7116e19cc21a88d70d5e39fc70d8aeb21e6395457450f395ea2e7457b91ff0fae22dc339843511ae1abc73f809518762b9c572861d0c2a184c77184d90b2243cc39285f70272068c0fa51ffa3d62e7457b843511ae1abc46a880b1cfe47fc57787cd0a8a165c5748c3b0d6a2b9c90e8aeaa3ff47ac5ce8af7086a235c3578e7f22922bb48ff8ae918761ad45738aeb09be4876309861d114147fe5ce8af7086a) (ReplayFast.packedGroup 6 0x23f2725c26b239e0e0c9ee84a70be2142c2b8902909364fcc93d86950d16392c46e927b1e6e4fe49fdc1d3039e031c04653f9a706119a9fbc69527eb1a2c4814e4b8ede119423189030f3e392c427909327e9392e7258f3727eb3b4c00a8a9b004246563939194a7e709ac8e7857110722e849f8c5ef09613f165918b0d16fa3f1456d43838ae212cc7fb84ad0d2e19c400e8382a7df4e2445b935aa7db096c3b653eb9fae2c74591915d233d4fa67698e778032005c00a8e76a7c71db46d951cfa39e17bc135538d812a073c6ca8670a39f09ac461826b193210bc21a849b0ede473c9c693e2a7cf36cc80ad36d20294f8e13593dd993210bc00e88e191c219c29b6d389116d473e00e88e111be19c2470c1a10707073c0c0426ba6da23848fa93e7239e4f8c9ed838304d610d49f484a727b94fa67fb866f07e61f4a9b6c8df239f4f9c1c1826b236e2f3488682bf26da1f3c8e789d0a6db0e0c9f3910d057e23743e748e1a7ce0e0c1358435085e4db4812866727d21f3447085a100324f729f4c3251742023a9f3d1f507064e0c23691f5070609ac46f93830cd639540c08073248a1f3c46e846ca7cb075c9f24e559caa00529f2c8df08d94f8e9c18382a7c30d2c1b353df864a1f329eecc2b13a14f265e693c90ccd4f6e00a859920494f665c28b0d16fa353456d53d78c36184c3168aa2a7ab217454953cfa79e2c8a7aecf5d15ed4f4e58d8815163d4f465908af306960f929e7cd3b15e930a661489e29a570d2c69553cd82aa0e140ae53a59fae2c929d1c09708cd0e0e9d1838304d64c940bf93c90cce226c8fa843509364e543b7845f176e00649d253cb913e3e6a9e4cd95092a02421c1d3a311360e0a8aed15d15c14f1e30e93baa46748cc57653c596b62ce45bf93c3897e319a9e0c6e50032005474953bda77a2b829dfcb1d277b45749ae53bb8c2a184c85781172773136402253b789fa4eda1c1d1f5070611b49dc86af09361dbc21a938aa773025c6ca8666a76f124c27053b5818a04729d9cb852763207c5be438391be4e8c99281cf04d6199c6ca85670b3612542c780970b2e12b404882cf0a1e1444062817500f2227c44b93b108ce073c06189030e4a07d4390838307861db43d653b1910a1e9c117842d05f54e8e217866711be1abc9d153af845e0bea9d1c43527454d4e5c3872926a54eb67498e6aa7571e8487553a9802a00829d3c9cf19be00829d2ced31cef39dc4e753a391ae2d2a9d0c3af07322c2a9cac6af27294e7e7eb8b12a73b2e1439490148753067c73f40c381860ea29cdce7311714e665918af514962b6a533c4af0966007453353978a1615b4259535989fa124c257426b84d647d400b938326b14e563b7938aa7032bdc56e8b7f1d1635229acd3592702226c1358d950cce47d400b845f086a227c35793930d5e235c57b8e8b17614e4e46b8b92a6b309ac8fa9359002d4df659b8b8516fa2d6463d8b8aa6b34e0c190831d0422084c9ac849b26f94e4636988fca6b30c949ac84fd1d354d661358d95003e4d6425653899ce64e229c7c2c104214e1622f8461002d4e069c0826b086a126c21791890cce075c00b8a8308be4e129c6c6af2717235c7415389970a1f645c5538797222e1c66f8b8ca70b0b04357876f0422084c46b935d170d4e0e192831d0f9d4e0600f84b1085e4d6603a9358a6fb36cc3b78746a6b34d649b6c1d7039e19a29acc01b030219ba849c46508c6005a3ddc095012e11b2336c7bb16462b1c9b68b1c875306740c0426b812a09ac04b846d0cda09ac04a801b09361bac5dc8667212614dc2c781810336226c9be850f0e4a227c44b83a926b24e044815357a6ae2e2a9c0cdb30ede1e9c9568d4715b54dfe1a58c6ca6b31dbc3cd87a326fe4d6473990b11e422b1a9bfcb8117162b5c3ee8f20a6fb007c256537b95da2b9c57784b715c54de619b880d25994dde0ac815b034603a29bac72f0ea54dce5b58b1b15da3d3455b4abb963e2bc45b78f4d15754dc65a1872f168149ae9358ad0a6df2d0c6788b408cdb09ac04b8095003e006c258842f00ea060423686eb0cd94ab66d987a891b312fc66c47a98e8e2164577821f15a909ae46c889b255a16648c4876f09361ea4135923d1d054ab63d488d921260fbc44d817707e6007c00d849b0ede199c29b8545095a1e6c3d392ad26d3084c9b4536d8fba428a741ce8317254da66d987469ef73dec5c1426ba126025c00f876f08ba2edc5dc8537095a1e6c3d38db304d60fcc24d936891b31ea400f88d90f4a12ba46cc7a9003e126c3b7842f095e1e6c3d388d8a6d7227447e5353a6a62bda46cd1890cce1abc36a86eb11b14da610882130e8d23666d9843511fa227470d935326ce236440f8d4715a94d9e6a38ad2a6a7351c56e47a9a6a6225c3d4536596fa2b6c6cf8af4a6932e4c5ac86bb16e54d1e5b586bb16a11ea69a99347003e1dbc258842f095e01dc3cf87a9269140565c5901517094d268c4866f07e64d2444c8232a693084411a889523d64d245c98b8519e22df29b1cb570d762dc29b0cb8115ae2e24578872921454d4e9a3935f268e007c9a988faa6bf1b54480535d8e521d1a9adcb8b26b32e3c9abccdf17094d565a18b4519be2d1a9a3c01f0dd64d4c9a388970dd610bc33353538cce14dc9a25351913612ba9a7c34906f5)) (q (ReplayFast.packedGroup 6 0x505a9dac257071a0e541e193b4a8c3215412c876ca6af1c5c3d884fd0f5a03a43b788fb0936517444f84ab264a517c9c4941b10aa1db474d831b062a023c117817500f20bec1ff935715b23c845795357a71222e49ab545f91c65164333545da712126c73a8b42a8b71b4c30954598b3636529a8c6d71205392e3d393508e2f1c5ca0f8e4b113612c421780750cce19bc7e487cd251e3a12a2ac44315f1330694e87ce8e2f330438b90c711f91c5e725871728221e9c03a80770ace50a4925c66f1d0a006c92547179982392c074944f0f361c5c43b94399f9214fc99194590cd54c8e0b8817b28aa01e238bc717101620f4947883b1b0a4c8c7c38a9b072a34bc8b747178f9a1f3c2a2853f085e4a7444f85f5223210b498d8fc52872023c15c807911fa05d4335871703594c6e1ca838d26360102a2cc6d911f9515e19e8326a8a350e476954478cce511c337544f9fee1ebc41b87cc9983473c6605439802a3e1c9248f831f3649e62038f22998349e40748e4b2872513c28784fd281223bc3d385111072126c7e287cd227210bc3768665113e17d421683cd19821aac0d68e912672031c79b9451138d33061e681db03f20564076945716422c2c6608af2a8af36e475e9457158e45747c78b1aa8af339470454559e6e023293cc0e91c9650e4a2788ef0f4e2ee441c91390dda39a43e7842f0cca227c2fa842d24f24ce479b82b92232514e00a9047072949e603981ad18ae49e40fc5451935e26ac2038f2313a9513e72588391fee1f32a26cb5916fa329c59b544b886e2c32a24c24523b324148044db99b724762a1cc79b1fee39a29e2cb5316da509462e4e4ba78a23d472553bd889a2bf2725d3c52872392c3d3849b0ede22747eb93bca88f07440615445913a3f5aa1cd351278950c644d842ea78b392c3b79431278a1e6ca1c543d970621645c7543989363a0c357943ca84721649d8d3b111a54f1672594312846431c074849b095a01d403b93c50d5e1dbc7419435a71650d4a1c53c58da61b546ca86d90d5e1dbca2287af0cde3a149df801b067e095c16683271016234c9e254458cde39fc9df944384c60e52a20c015208e29fc1ca543da87a4e2aa1fc8d7287b234ca12881f10b22df2a1dc3a527422b7aa1ccb23089a2c32a1ad433089a50d2a1bc5fd112550d68f38b1ca8672c1c7518e74a863508c86386670cd650a46ca85670b1e10bc28787a7012a025c392889f033610b403c8181003608bc16792aaa85f2c8456c8a4b15e54ef69de8b1ca85b1874627542b887a2c6aa14cff7095a15c43335427887a2c8aa12c43d1639508e72588fca843087c57a541f8d2a3262a0dc6eb0dda4fa29dfc0150301431e3458c989f8b2c8c5c78adb161a0e9c21b8fc49c97239c0748e4b218e1e9c6d9849b0ede4efca0d941d95b6351c57a541b81d2392c3b790c70f4e4efc24d92aca8030d2c20383e8a77f126c44f924d969221645a150c781d2392c6d9849b0ede3fdc25684af0f5e01d403b8571249a2edc863866702be030c0c08e7f0dae1b9c00d8015059a211c19f8327046a0a3c148825711ce227c8478e7d82a64fc473e8383277e2c845888b1527ce2c6a9f8cb3716fa2e3c5ac93e7897e370273ec38326fe39f458e4e4b89361dbc3cd879d107e3fdc25684af00ae37ac471807500ee4934473888511de1bb484786eb02be060400d8015059a0c9c131889f079a17ac3558e4b27ce2e1456d8af527df087c9ae53e7870636e49f38b071b7e3aa29f3d3bd277f42c421b8ea2a2ef22ec6d38dbe9c97392c740cb2316e63a0457a4e4b87064dfc9df4383a2ee2baa135c26b102a203c5bb426b96f2207c5c040e984d617bc1c194011c9603a413585710ce6126c3b784b30f4a1e7c44a93e6a72b1b542d151cf8ae24fc2074c3832802392c1358673093603a48e7869527dd392e24a87d327062e841f9867103ae392a8e7c26b272e03a4a008493092a0e0c9c693950d1e240422f80190dd6473a9cac38328024e349cb80e90926125424d939511f61dbc22f80190b46214ca0bcdb3282b4e243a15395a72a503e22f86eb003103a613580e90d2a0e0ca00849509261a2c47e8883282903a6a008495070609aca0b8bc701d2477615f87d281d3505c1c1826b178e1a6c347857109661e9c3cd85110a1e4e5ca008493092a126c9c68427282a1dbca0d940f08de007c00e845b03ee227407493cd07a64772a0dc31d062e4da417d541784d615c4259879b0706500424a849b0ede505c7a986710d220fcc1f78079177e4da495554198b460062a0bc383280212542499397282a126c0eb939527062e8441d8018a72b10d49ca541588be118400c86eb108a168aa09ca8b007d50463d384aca71b075c9c6534b96ee2b549a58b06a81f503c23781d303ae1862a07c45b0c261b949e0c017278150365ac8af5161a502e1ce8abea80309ac2f79400a8131b9c3095407a7060afc3e787d30a8a217aa02c3f30ce1500e0e990aea803326413553ff964235ac57953fd874e2f22470c01d0a8e23829fcc69100f147a68f48af0a6f74dec57853f3970a2cdc5ac8b7d096e2e2a7f9cb2d1fe62daa9f2c68f12014f7e108808ea7bb2c4c5a58d3b15c9473e46e85a29c97168400c4383a39e09ac1c1866127be4f921c1c26b07064f7434586951c9623fc34a868b0f4a) (ReplayFast.packedGroup 6 0x1dbc24d938ea7934d7c38b850f26ae1a9c074849b0ede50a4a7787a705760fd4213938f9b661ea4a0e536b95e62e0c5ed8b8ea6bf4e9c28793570d4e03a49e48f1d1f924dac1fa8e05146e4d7c9c7536b8a1e03a438b9357274e4f2478e866f02ee1eac3b7936b084e01e425591cea6d7126c9ad939b07fe0fd415d807909564daaa0dc26b11a54f26a7294eea74f4d5c28780e9292a05f49d393c90f4e3fdc5db8017108e0b04128833f064d4f269d3850f26ae1c5c35380e90ede4f24473949502ee126ca0d884705820fd41ff8433067a0c9c12e936510b253829e4c0e928bd4e9e287949502ee05f49ab871701d2126c3b787ad0f56517c375801705820fd49d3842700f212ac9aa53a7a92a05f4a2f86eb002e09440bb945d095601e411294dea6af1c5c28793c90d5e3c7481289b9139e4d5c28793c91e3a40949d3808f09361dbc473941aa74f4f2478e9025274d53d635794ab169553ce0bb8432a9e3329c4468754a9df199c3358567289f05dc03c543188862c1a9abcdf113a11c5e28780e90e2e393c504935926ae0b1c00b93b782fa0ff29acc79b0f3a513a9abc71726ae143c9ac93450d5e4edca189024a68b199c2b39344a6b31c5c9ab850f26b21e8c7fb9429204a1f3435794db9a8627429acc71726ae143c50486a709361dbc9ac86af276e05fc81293db085e07542fa80c6a76f00844e88a1111a54d665e694daa6af393c0749357109213f46f584e08e2f4d643cd84af1136143c9ac879b28523fdc7e4876f0d4e1e748128717276e12b403b823329c653b636a88fca9d32e8c820c5dd2081539e9ae8e750fba5082a70cb8315de2b54583821f14414ede24d93ee8e2f1e6c7fb902509361dbc5db883f0dce239c9db871728354d6628780e909364d64992817d02fe53849d394e70f4650a4a748900a9d716742d0876ca9d31b5400b82c107ea0ffc44d939b26b5539e99281770f6212ac03c94e585760fd421388faa74f126c9d354e18936517c37386eb276e4e9c00b885524954d6628786a7093612c4257842f26b201dc3d190251f92199c11994e1274e4d7ca71d38f04be005aa70c6eb274e4e3c3ae924aa74f4e9c4ea54df857608429f7c9c7135e4fbc4e754dd850e0c9aa10d42115b5536e4e38a05004226bc3f38f20a9b3023c048808d27a9535e5c5880f172549be9378b08a9ab110c58254d3882e388aa47c2c707f91a9e44f86a6a82b110ca1946a799321a9a46ccb9316fa2d645c288d9166d1a9e44c86a6a6d750548a5c72916851a9e25786a70f3622743b7945d0a1e10bc812914a8d4f1a9ca47936aa9a3207c67c54cb802e09749c7548f81d2143c217889d204a532c50e9189176e523c00b82c1299f0fd41ff94cd9686338c5a454cb8d4e4dbe44e8902a6d327540478091011a51c2353c50f085e409424d876f22964da424d850f085e227481286a7229623bca6690250ede3a0c33386d526de273c42c8a04a6df4e3c11a936ea98f478449151f396822b2c5a191f315f94e5e2218b0aa297462450e46a78a1e10bca66889d26b24e5c81287ad2996531c8c482270d4e4e548a554cd82fa1b64334514ba71e09448a554cb8dae199a9c7d38f002d532641c9338a9171f34863885ea32b522c585450f8a1e22548ca54a1a9420472736c0971cd9531e0478091011a452a8cad1950a1d5316131838ca9872b0c69b8adea983511c9928d95012a030a6aed0c7228235728cad1950f3e225c25751958a1e225c8ca54bf886e2c128cac50f09361dbc25787a516922d048ca8b44a97b2b2c5198afc9ee33dc48b84edd96462e4c5ac8edd16e552ee61b8b12a97322ec2038ca515c152de203841715c14fcea5993f2a96b043485754b3917622dc6df87db186e2c7aa58c6d30ccd52be1c6813d072952b60c98480a957234c5a1881f1681529e46b94a7284952a653f90af0725529e40f942aa93330a4a4c4d3b963e34ec57854a5818a01028fbd1f715e13d2e7a58b24a9430754a5054a3a6c62e42a50c1cd0cd1527e36c866b10ee4c8a8a0c5452281527694e8210a27f151489f549b875e2bdaa4ccfbf1f150ea6369866b07521862a35d4970db251ac33554978a8a1b5433353df8f9e36149ef885ea92b19ac33786eb1b29524e1f483e3037605aaa48c055079e0a7a16fc87105be21aa159c3e907ca0c24159548f8dda03a489c548d802a05d4a3c548b95f62c245828b0718f62bfaa44cc0513d5521e1e68152a90b12fc3c1548384ba0e52a3dc7cf28f652060398175011e0b22a3fcecf151151f65908ad9283f2dec5198b0aa5b74b6c1115417886e2bf2925ca930e2f3a6c531450f8e2e143c44d924a81830304020524ba83e10bc92586668e2f143c38b889b239f126c9aa50c78f9a0c7c3e9450f8e2e473ca0b88fb218e1b5c5dc94290cce19ac287850b0a7e1c940e2819b28f74efca3cd46900f1452e00a8ed31536005c8a592e6a4973264258842f00ea01dc925547790a23adaa3acb0915e20e7c1b35471802a51c2a39ccc1011d51c67698a9b002e00843f3927ca8df0894108546d83ee4142a35c09310be4c8aa34c85128cf0ae43e7546582f60232a31c7e72161505e38b8902a6af4c8472786ed11b632bc3e7831b1525473e38b80e9239e4d5ca0b88faa8834ed4a205417a39e126c3b7945f0dd61b9ca0d93b728c2))))) (q (q (q (ReplayFast.packedGroup 6 0x533e21e8f4aa90f015ca4354bb91762d22a53d4bb1691528659f85b7164d525638c9408a8bb06546585419959608fc57e5395994a2bba443c67102fa221c9ca8e4500314e562e29394910f221c19e9418a8970bc4193543fa8962c8a5d0c839174150e69a9899ea86b1e7c25951cf95962d0c8138ae4851f2294147513f96e630dc58c428fa82a0a3c89f91ce9c970c6c7254bd3884e2f4a147d439010e0a3c5e39415227e198c2b880e9286950e6473828ea86b1abc259879b20fa12945a5428fa82a44fc0438673051e2d245a28d7b1685508e0da9170851f021c2b89415227e126c3b7828f096550562f78086a27f50540438661227e431c92680190dda39a44805415810e03a4287857109624fc6331907d24f54f1615d83fca70f0f1ca5051e7a712479c5c553578dca1ba400c524d8daa1b6400c51e7970a2cdc9ab8b72a1b7436c73a8aeea1b739d47908ad48d4f01d4742866e810f22943538495010e199a76ecb21171e39ec5c14d9f9dba479c9e24a6791061c92143c3d3071d021e35384950936021c143866f1f921c5c44d889d14ce4d54357876f11ce1e6c6cf4e7d874e2bf2667c56111710a1e86d86d7050e240a148cafd199e2aba143d0db0dae1bac35384951f920064373801f0e2e021c00e866f1d0a01cc166819b00ea3cb4a23849301d2126c3b78287094e0a3e3cd924c850f211c0af849b0ede12cc9c3879d067e36cc1938235050e0a3c148825706e24cc473e53878f5e1db411a82632662015c2f5876f0936055444f8e5f29ce36e46dd8dbf29c1436e47d849b0d4e021c24a8fc90e2e124c3b790db1d0623f435786d50032210c7959434a1b71abc24d876f287e5252252d4a711a5021e3538495010e226c38b849b094a239c9aa44a5a1b612944805357901e353a252c6a70926125438b9357094a436c3d5849b0d5e1ec47e486d5003209649c38d439a861db29a2c2cb06360c7c3b650db8d4e4d5c03b8495010e1c5c249801f01d24d1446290daa6b72b9410f8acaa1b721dc86d876ca6af1a9c24a866f02ee021c44d8fc901d201e4259842707ea0adc00c86d512021e6c9a2c6a7268a12a424a871729e94d4e46988d7103e53529a2c6a7092a021c44e87170d5e126c3b7889b0966367e3d39352810f1a9c24a87171f92124c3b78d9f0dd60064043945d094e1eac81fd4610f61021e35384950cde05dc38b8d9f0dce3f243758019092603a43238847010e1db418d8263299e1e7424d876f09520fd41ff918729ce5382043c49b0ede49346d988470906126c3b784a709521ebc03c833b05a20adc74e832707fe461c11a8257287a4d143a3943b00524fc4a19903f06920d9c53880af069222e445d88930ac2065c492893d126603dc0434e4b862a0bea6cfc6a7092a1c5c3378fc91b3e392c9ab876f28b94d5e24d935b271237a40bb84a900f2129c3d8849b01d24e1c9ab801926bf0adc1fa53578d5e4d5c12d94eaa6af235c4cf8d0d24dd392e6cf86a7092a1c5c357849b28364e1a6cfc6a7092a1c5c7e4866f01d2367c9ab888510ee125433783f11f921abc24d876f11fa1b5400c832704c6392a9abcd9f0f3a1e6c442887702ee124c00f80e926ae0fd49af80770596504618d876ca6bf227c2595357a6ae12a44505357803e08bc03c935705f5367e0bb935f07e2367c8c384a929e9367e3b7849b110a21dc07486af11fa4e3c6cf86d500324e2e12b8326a6bf03a424d876f1d060fd4357849b0ede4d7c254942316854d7e03c9357856e53b400c534595ea21645774e9d856e537417d4e4b9c963a0a5cdc3a51735392e9c5941518fe2c326cfd4952716234ca6a881f133f31fc58347179f92450486380188d4f229472587170a1e03a474e86a7133e126c9ab8567253250e49a2918126d1267e38b86a71c963a748a0899f2916236c3e6499f81d2143c4cf8e9c8d4f143c725935f0d4e50442b3866f07e221dc3e846a7a6be03a42878e4b1d3a50e438b86a71b3d50e68c48665291d367e24d93570ace4a64a6d93570cca0ff416287cb1b3e50e49ed535f9d3a1abc725850f01d237b49af941100ea01dc2b390251f92023c04894c92672350c973535f8e2e3a74725850f0d4e03a424d935f29b746046cf535f8d5e267c9af5345a6ae1994a4786af07fa0afc1628079034e536c9a293daa9b726e40108d4113a14d7e81294db0f994d5e33783f10fa54d160ea80c6a3031bb40bf911127b53a7672587170a1e03a424d86670cd644349a285670a8a0afc74e941107ea0afc0be8bcd05ea4f7c0be918128e23e0a74ec6a71c96143c88682bf0cd605f433385450e2e03a424d83f5179a0bd46cf8ead1d3a005a6cfc9c71372367c4d74f719072238a725d35f1ee2392c9ab541d94a22dac1d78447125a34444ba93c983ce22c29d3c251064d4d5e9e486af0e2e4e9c353849b0ede4d4e9ab9352a6cf2e0c6f88b7aa6af36cc46992330e8e4d9c10f881f15a93dc628793c91e3a3f24357935f0e2e4e9c9ab81fd01d2126c3b7941d0f4e53941fa82c1002e1b9436a8e8327162364a6f8db3207e234c3a1874710b20c443f988b5005229545a98b311ee22db2a72d35f283a504403b86a70a1e4f2478e94f30cdd537e45c903f0fba1fcc52a8b77141e2d4c5988b6d1ba63fa4653900901762412a4acb8710b22e4aa0ec6a70e2e) (q (ReplayFast.packedGroup 6 0x8f44158d72aa97461c94555498ac21d0a139c76f04e53c9e050809f1e4e11faa5dc2bf00f1411e3fc853f0d1a15da793c0a1013e10d421e848114ea0ffc1fa8ded07ee0afc0bf93f9236e2672139d0df23c2334c60886fb0e4e13a43238273076e311453e95471e4e2cec3678ba31216387e20d8e1f11753c9e6228a7d2a8e1bec35786470bf2188c4dd8f27035e44ec57e847d0c260ffc2038c4f09a6133c58981170082411c22c8dec84e729f4393954711a2070c6b987510b0e32dc4dd898b0986128c7c782732975437e3f890df24f952ee53e8cd318224174251841b1f1e52ec13894acaa8f00f401d8754aa8b2f1c8865543888a2352a9ec53f0aed46f619891bca33b19fc8ce4d3d80ca242c4d38ba30b7644ec385435b8ede126c69e82e8828f0d6ca9e8146aa834694517553d913e2d0a793c23f0eaa0e0425a80ed0c310d6e0a3876f06b62b4c793953d14162944546919f10b2369c671821d0aba54fe0cc91a69e4f36cc3b786471e4e54f644e8b7c9e4f1f745058a8d233e21646d38ce305c2085c2ae8199125201944b889a10f8a2f743e18827080e0ac23e2c58321990d6e0a38db30f5e13a43b7881f06b6234c5358a2d091f207c9968cd9229233242c38445038602144988965132a0924247820711250f5e8cf88591b4e338c66c91e122920b842ae819920b90d6e6d984e9113a452466c881f265a08e411f823d11a60d74357864706b627a454e435b8386161c01d8cb7126225a44ca848f11260f5c1ad806305623c9a247c5870bf6123c26343d787aa0f5c671942686b725ac4b4835a828f051c3e2889b16851f160a387c52863226c5a053eb91ea4d1a9d8c1c526a7066c0fa47c5828e1dbc44d8cf12292207c4698cd91d7e36cc323935315c90d6e1ad80090a5e1ef43e287e1060d4d4e5658857061a161c7a0843d2146087c9a951dd931e128a87bc7dd10ae1ea48cf8da719c615740cc835f21ee3e2a789c8291e25051e6d9876f0c8e47740a38a9d16fa2e14a138adb27624ecc57a8cf119b250841ea844510ae428c2c39353996e1d1c3ef896912d61214183852f17ad051e3b791dd1d7e36cc3d7814726a62a4452a8a0f16ee2bbc56a93950f524784223906521c2105c10f867309360db406481970bee242c30f8ba31eca2d4a9a9d3d9103e234c904c6af13d3369c8d88bdc922b305c2e6862f0d16299c43e81c50336021c0fa8517029617da0a3c76f16864f6440f91dd086a36cc0a393eb19c61f7490441478ede2d0c9ec8647122a477421a87af0b9a4d4c6788cd9046a12d41c6839507a6051c4f453d997b62bb29a9c87d05d124568ee8db326a610f4a1894d527b21ea48f0919f11a21f746788cd91b4e338c242855d05c207fc5ee87bf0b0e2454158553b81da04d2a9cc117099e0112552c3b707722a92a9bcd89162554d66c48ae0aa67199c29087bcaa6303b41c8552f82120102a96c7d7216554ae3988750aa53186c28386149bbf06843384379897e0de46ef5527a9a62b82a92c1750cd5547649b89a72a393b661f188d505563b62a8fc1c12a3d548e206834b07c55486498908d8e6642327edc23d1fb5547e0db8134aa3b13d427b85570b7932360cb81931919546e0af93d0aa3319cca5c551791ae234c937881529a9545613588d4aa270bb41fa5397a72e2e42a88d27b0cd53e0e230845d08be00547c1550f8cca4f6e24c808ea69b4f6c5e64f83886a117c2308f828a8315045db4f83a2de2a6c7c18f87269a3e6aa86cb37097e2d629fac45b08b2005a9a9cebf26a64fd2a85c3fd064e05f400b5509a6962bbaa45c54709321f342cf948aa7cb05fc9f28bccaa0f133c24c55058cd6199c0bb853b00f1540e5c28d53171546c633991b0aa0305fc5e6907d07ee19c493d93f9035653fe2b486aca9fb05dc287520987fe4822a7dd07d001e0fda5d6cbad012130c64058c30a9f300547c154f78f9e53d615f94efa7f24432a76c3951431539e9c18e12a7f31a349fc54e5a706508aa6fce5907f150d6490861aa84720f478649d7803242bc4eb54158ce649ec45d870705a2508a20ec41d11754fd65838aef08864d2a2a0c54101214fa62a08018a35301dc8d451dd9d7e47729f2c6710ad2461c1fb83fb063a0b2a9acd1a511714d5661f8d10a3bb2354919902922922a345288a0b1f7a2df2814ca9114aa283c7de8b849d0738147254d9f96fa2b6c5c78b0d269a2bd2287c2f508650a3e4e38a19137227549a689ae81d31c643094087810e15c417480e90bde50d2074c2e9051e021c074849b0a1e4c8489c8d9f0d2a4d526cfc0e905d20a3c287932111c65164429913921e6021c3398d9f27ea529a6cfc49b0ede19c40be93e8910f00640be86708a1f0ba4043850f0d2a15c4259879b27c9143e174828f010e221c2878d9f26b223ea6cfc5712052125433881a11cfe00740c08c2109361dbc8ee868b1b3e3a0a8eec49b09661e6c9aa4887810e17bc4435015a72a2e12443c0870ae20ba41478673085e12cc3cd8f5316921a4403c91dd26d90ba604388c3010e505433994a7010e15c4a0a828f1ea61a4403c842f0ce6126c3b791dd1b664054a0a80870ae212cc3d3842f09620a3c7a9869100f2477400f902901d2126c3b794df230e0fd41748e4b110d537e9568b48a9b7105c579488790ee221a725ce4b04cd) (ReplayFast.packedGroup 6 0x2bd454e8a6114361a2c37d886111a6235c638880b105610d463a861d0c622d6455f84bf1ba60ecc22386032a3a02ec4988fe90252004c486412d8f4e1a2c55690470df609bc430864711a6235c4058435062231d430e8631025a2a345288a0b15da2d4455b9065076632945d885611f163c0c7158891187d04b646988d70622202c82386fb10c21dbc63890df1822027409690651a790276051809d150212fc27b4d3d886a411c37d864725160ffc45c88bb0fae3e2c0c2900100f104b63939547086a09bc5378ae7154e12fc6e981bf010a54744bd812d02564a2c50083ff11612ab61748ff7210e38fa51ec3d70276555409d87a7166e2cbc62183d710c2227c5718aad165a437c8328e3513ee29e45968a3d18e2234c4158d3c955b1e9c5718b37165e1c9c82390df06b6419434586fb15c62cdc53c8a3d13ee09bc430864718e2234c46b880b105610d463a8631155a564e1d98f03882e564a63ac5f725163c0c4014c43968e0f5c09d8c7518862d027d6c34b081a437c6b5906311ae3eb476f8969032e06341b582190565310e5a487270ede566486f8c1123c2551c63888d728fe2cfc5728d6320ca310aaccc72704de21843b786470df6437c8f08c7111ae3044aa38a7d15ca565e8329595882e0ebcac9cca5088e3e2c987c08503264c3a63acc7507ae56467468b12aaab1e9c7468b10a08f172caaa4c75827648241eb88d311ae202c21a954b00ea4ce21ebc13b0f4e1dbc1eb8b8f208e31d45c1558d8fae42c2483c907292148263fd9208aa0f541c33843d7a08e36cc09d87a704de1dbc32383d714c22a745be8b85166e4ecc544ccf119b245241868587196e12e40e1893112d225ac4b18ccb040a092422683070fc20b543a243d79512411c1eb813aaae72bbc2068b1caac7220c2bb43d78ede1e9c3238c75152229545078b771662437c8f0889f15de41941eb8a0f14aa2a44ab94c758d5e1f744f49167103e20945468a5118ea2cba1ebc3d70d7e1b04ab155738df655ca544d0470ede56345a443d796d62db45038a8907ad563ea8289ceab1b2d045a18a7d13f60f5aa7bcbcd00ee108c11582fb05760adca7b558b8fba2d0aa7bc66b0cce05f49f494c78122152a823c87d298e53dc357813b0f4e1dbc8239589a5b249eca8886670a7e151403c817102ea560c4dc89cd011e520439389d70f9e28944058c78ab0f41946585583a28a55f6abe8016a5b3007c96c5047a98e23f404386af208e4fe403c95250d5e4fe48db8087208e01e450e8877228a46dc043904719824c8c920557d907a3302a63d4f70d5e55f472a88fc9a2b151c24c8d151d2d4a3e4f9928ea93f2c646b58aeaa51f2b8451c8a75298e2c6a72ac07300ee1a2c60b91b7293e060494794671ca955f647e957d2b05561611282bd05f5560e35791b72b06287443b8f36ab0719aca4b817b002a4a3ca33557d8ce655f2ac0c04b09f155fe2a38a3eaafb53dca53557b986e2c42abcc17b228a4efaabacc37135553de43e94f6a31314fc8c454c79c6a531aab9c72717620ebc65287f11f16387c46881c3088a1d4463c858713754886a809221002955be2a3914529ca221aa7bd4f711f955a60bb8670a66b4cd403c50478b96411a904c42306824822a7bc6af10ee53da904c2bf04560bea09dc87d0276226cab4413b827655bc9b38b7b1706207c9048b8eaadf1ebc09d956f15b22bccab98a4b164255d447e5405a80a540497e883b107a53e4abbc17d20fa544297ecead25fa2752a02c45b08b253e42a2883b280a1f42abac68b122a525c36c94e529f155ceab788a0aae305fca808c3507fa1ba41628014aadf227cab44d0980ca242c4d38d08aadb20a426287509a132e8c2dd8d08aad73f94251556982762d1aab3ce8d1641559622d845929f1541e8c4817f13a909ce93d910c828f151ca83413b84e6226c43e814704e604ec47e55639c6a248aab0ca3b019d504e10f9193832e0db2708c67324f622ec15f8e108277021c3d785cd0c5e1a2c48a94970bee1b4c36c8c31232633043e685170a8e1994029813b28254d0e3fc853f0b9212ac34985769e27027c050847e922b18bc3458c1714ce525c8db887d10ee066c0e28087122a07d466085f701ae0112139cb4104e6051c3d793431e25556600a8f86a6871fdc0439342aa8315f43a85343a6863a3458988d7086a3c9a9a1c7f70a7e172434c85769e4f4a2c71e93429e272b2c47e83b7028e1ebc2e6955504e61dbc78986d314fa3a34aa687272a8e30445a48b3b1626437c6698f6511a6235c4058435088e2e8c48581851c7e01e415f907d0cca1f42789c1470f5e09cc793876f1d1a5534393954718221734aaa8b491626437c66988d318e2235c4058435088e2e8c48581851c7e01e479b907d057e05fc5df8a1c84e7051c3d7827316822b2c1db876f11ea2cfc53e88b30d5e1ecc27488612abe55047899558aabf10d421e8b131c7a5512789c061167e1b0453e87272a8e304446a8f132abb2274572555b83d24724386855724f95566360954d0e4e551c35f8ba312fa262c60887f5121649f45f681e7094612143a8875511a209c423f55579c7a2f1a139c27316813cf679e88d506060c3413d55558ff2021c8234273959609cc47e55538b761c32aa8c6bf0d822e8c485954f8d02106c45d42738f5e051c1398b48aa9b))) (q (q (ReplayFast.packedGroup 6 0x1e415f941505f50a56578876f042628dc14a8cbd17da2c7c3eb91a1177e008491d9585231201e2a0ec3af15d950563ff89d90676498c3e9859b10bd4a6e200834b25353b6621e840106963b62a02cf010d1e4d5a9f5c89d1e014d9e29b853b09cd391e31c83c901be07cc7234a958b8e54f2247c26b152a29645bc8b81091e234a9abc12d12014bf62478df0a51f28fc1394ccd873e3332874c2c704213c0609688fa9cab2aac61b8abe9a472d1482d8b48825b39540964aa19e02128a48ac0b5019d04b647e812d21d22c945c98b7f172224543578d230f4e2ce43698b5b16961bec50f8aa10c8e101c45d88b90fe21fcc7c58ca7113e065c4488af729360d9a913c82117a143a609689150daa1b649738b931696227c57b8bb10fae53947454e179c76385a691c7af09d204b456e8b93122a1abc5bf87271722287c55088610ede0edc1ad8cd31a462dd45a590e91582227c3198af7082e087c1b680c923f7329433985f6a1d334940f4867f0d021c2c48589a50b763c9e2c095409a472e4456e83b717263c9c5a5862f0bee227c0648d2315ed3c9e36a86d925ce19cc330869127f20f5c7935047896a31927d6c82323f53df6658890b125a26940f09552922b245472ac12d13a3226c5a54229857608a49554915825a24544e89227113e10b2639c23526592746639887d17260ffc6718b87236e2f344e882c71f5931ce8748b92922b04b45c98b91143e2a846399047164a101c8598ce30fae3a2c3f887f3244e19ac0af891516ea403465889251216257c49e8977113e2bdca4d8f2306960d9c9868f7d056524563b789151caa5622913c12d1695469e00383570402524a1f4c3e9087605aa823c12d18e6411c0968b931d162ec457b889f1695421e10091faa08f2f348db89d1058e37b41fd81cf02ee38fcac14c73972619cc7938c3718e62c92793cb931d1622da639c673172631cc2ba87fb1c7e06846528af7266a1f243384c739e4e55bc8439583208e27442a28c72a10f05f48439511222b0afc1fd508782fa0fdc1fd81d3058e27440638671035253fa823d58325ce274416291a09e4f1a449fc8e3f1e4e0afc41d883d25ce05f41fd4f27857e55bc79b91a113a13ade91d817715130c741fb49d5803241a21ebce3f107a3ada09dc95f060d04b60969431025a0f5c09d889b13a904ee096813b07ae36cc44d87a704de1dbc3238a889a7b22745774a89aa8e2c9c5a18a7d103e2a221ebc3d7025a34f444d9591208e1fdc04388d7086a558c7935047978e1984469880b147d34f61eb8d3d02593eb643b87ce9a7b226caaf88d698eb226c5a343d7825a0f5c09d45e388020ebc23d43d791361dbc3d387f7010e31d49f585e30d5e0f5a2f1c8f50fee021c3d3876f0bc61aec59f4c7591362d0435785f911ea178c1ebcc750d5e22741eb88d10cd6057c5898d2b15c9178e59386af0e4e0f5c34d8d150bc631d6aaf88d48bc72f1c33987f70f66202c2c5882b1e6e2cfc3608faf178e0b443939547116621843238927126e26fc5898a1d015a2274572834b1126178c24e84b90e8613cc2d887f4947b19ac46cc15f1a550f5e3fb956f2a8a109c1a082bf2b0a468450e412d87ae04b49b3876f10c204ec3d383d7025a28f446c8db318ea2a345288a0b165e2ddc8b98c431b4e54fc6714c759b6609bc63a8c711a7a12fc6e980ed0072437c8088c11188602748f08cd918ca235c7f48bd1046a10d40df8b07072602145d18397077a25ec4859233272a105c708c193116134f66f88b5298eb37c45984a3d825a0f5c09d87a729561dbc7818a3d1b6631d45468a5114162cbc5bb8b6b1ac645cc62191a698eb1dbc7818a3d1b66234c46b8c71103e20ac5488a55141e2cc45b6959318871fcc3a28aad85c222e251ed3b311a52756469881f168504b609688fc926b3ab497e89d50ff638fc2a3927b210d04b609683d72ace04ec3d3812d18861a2c82383d7155a227c579868b11a6235c405843518ea4e5c5c78bb10fae1c44a02412d947a04b41eb8c4302762184a3f88d70f6609bc3b786472856509c3938c112a8e31c486f889f126a47bc7d69065088e4a3a51ec12d07ae235c51e8c4302761e9c781942b284e1bec13788610ede191c3938c112a8e027444f8935a1be31c446988d70622565c8f7412d825a34f462183d70ede24d45be872706b6384446988d7101610d47568a0502fe5404ab8907d07ee39b493d934d03aa489c2194e118a8e34540bb86970cdd24d60968d3d147a310c1eb813b0f4e09bc430876f11a6235c21a831128fe3844556911526ae282c5768b5116d653548328efd1ac640241b98417075e111c4858935283a25dc2c4930d1f014d5e469880b11ae10d4708947f1d5a0c4443086470e4e3044aa38c7121be4d5c83295932b294d5e21a941515ce05fc8128dd320fa14fc076922700f14456469880b11ae10d47088ead2ae255544dc8547236e44549ab555591ae10d4ab888d310163844a3f8ead062221843b787271822551c63890df282a4194aaa9598aac714fcab15599aae23ab463a80751a2a3a4aaaac26f0c8e1884aaa9593a012111c4965555ab262ad2a0ad54728fe2bac4e394150a8e421c68a4d3d913e310a096ca3d18860f5c09d889f0f4e1a2c55690470ede04b469e8b7c9e071a2c369861d296238ae49086129a7b) (ReplayFast.packedGroup 6 0x1e9c42f86eb0dda560c1178a4f0e2e51449a1808f13c201e40ba80db0bee06b431981f893c30ae4955485f93224d0c1d4805b1072217c8db8bb90cd626be991958328f52336a40818090bf016c89c899124f6016c4738147075210b43d388391e6e08bc95582b90ce6238414b9145002a119446643a980b623bc4738991028e20e43b783a90f4e217c35786ed0dce560ca3f89af23021c5c4e689c713c226e401a8987144a281425f8ca7075e105c01190650e4e3fa43aa85dd06ca07fc8ec49afa00249ea42fc839200209ca1d4c991028e016c75f83a924f644348c087170dda560c4e389af140a105c42f47178a8e1c5a4e8c8e71141264602d88e7028e2282466d4b91f89217e0118d328753016c41c9000828f227c0a34297aaea28120a3c87d052e016c41c885f119a01d403992d90f9e051c3d389d1143a0364a408a1d0cd6031c35786e701da2cec305900f1681051e02d88390f9e217c466807325b201d414b8087028e26444e880530f5e01cc92283a893232334039805b10721f3c42f92d900ea0a5c4c889d1ab061bb4991866a9323037c03982c92902023c0638109168252f458943a980b644e46f58e8f11060ea2466c85f052e016ca6488391e6e45143e694690a8e2874abc80150dda19aa42fc29700b620e442f807500e605dcaa59335222211843e682c7269a151c50e485f852e016c41c885f057e4cda42fc0872ac601e214bc05b11ce19cc0a3805b052e2d22161c461270a217a14bcc3716260b0c03a81a103564a2c8889145052e118442fc019002a2872281d57b166d123e08580408753190428b42c3a35253220a3c8ef00b504b640c8d73060221b2044c941125a442c124405b80b62744780405b9e0231d478094310ede04b43d687ab09d23c049f58089028e0b0c3eb826f119a09ac42f848f152a016c1d48061157249f451383b303ca033424281370946013c48f898e891f1dbc247405b8e4e140c02c805b00c22fb493e886d10d6551c5138c6304320c042be85b9090a268c4a08991120a24b412484c7069e0e942208d82891f1c9c2474a95902a140c6088bed24fa407c7f68a270442019424291dc919b4d5c09687ab1e024fac0a387d70ffa06147fd84e90ede1bec4648503902a30445f6927d203e21ac51382210aae140a464c89b1689140e2be901685871a545e387ff1b660b0c1378502828f3c0409687ad04de1eac3b781471b665014464448f89d2123a464c89b09d2123c13583a91685217e57883a915dd140e135848f203e551c97e8b42828f3c040a3943085871a545a04147825a1eac78093eb010e50140a382c3152a2402161c90111360b0c94c8503102a54da281c85f15e10b0e44d948b2282139c28182c3102a54d476c8b1285870b0c5784503a91651ac8a0928b29ce501c00b934d2a8a00fc38887150a2d051e09687ab280a02244808087028e2a54369862328d619ac9a987250a06184a391cae107662aaa215c2bf23410ea667d8d0d0a4233a214bc2c724750a560bf8090811304b43d5829501120a5c1d4862b26c6506a1d4c29701120a545c18b7b1be2452435794a31e0e4e5a14bc12d01122e2414a8b8316f609ac3d587ad00a23c0434786391b1245245908435272e44c40ae83f52532171c46480870aee4d9c28b415d85562f8a044c12d12023c04347812d052a09ac6d987ab09d21eb4137876f1136123c0448b770fb2234c357953281131dbc09687ad04de1eac27493eb052a36cc24786391e021a3c0288a27011212d439187150cd6184c705815d02aa0f0c99842959e0204b43d5829516f62e2414b890111921a3c40a8087152a4a642154297825a0a54480812d17122dec40a8f010d1e0a5c3fe87ff075210ae6c48b20875305dc88686d50db253e416283fa852f3c0434793eb15e604b43d58087152a522ca4b946b29f2539c76c8b20852b04b448082951e02233409687ab0c722e7c14a94050f5a01449f58f010ede021c54a929911362d0440a83a9085607cc0d3815d02aa0f0c0768d8915c20a5c57c43a9902a1c9c17882f51822407c6318a27046a12d414f83a9078636245708b1515f255b4261844317a233325cfc295280a4fac780812d0f562de4578872706b62404464885f952a4a64161ced9163d0a56096829512010a5e2218ccc852b50149f58f01025a1eac3d68295052e217c0f982c30fae2e7c78f8aed28562c6c1d7840106960d9c0648f3b03593c7e09687ab0c721eb402888150ede21ac2d28088973f07cc03980750c72014488686af0da61b5436c8b9f0786545a044c76f0e4e20541ad8088973f056c35590af08b24a2a161c85f03e601d431c8051010e522ca4b946b173e0b0c1e18f1f15da3b6458d4f1f902a35766c48c8b15f10b0e0ad815d215e034c06082c327bd2e7e03a8eb7251642bc5cf846e90bf1ff4043948b292e357429f807928d6505417d82ab057e0ae47cd929b24910a5e09687ad1e024faca0287ab0c7201443b78213146e0a5c8c4807303e608c40ae80c9267a217c3eb8bed15da2c6c1d7840127c1217e0f9815d033a01cc3e787d32482166c42f92390da64b9478f86aaa3131ff444d914124c6202c42f94e72a6d0a565bc8af1052a4624a7f8b1f087a10041a58e8d07ca1abc0af8c17168953fe0f98177035a03845a251898ffa357476c853f163e)) (q (ReplayFast.packedGroup 6 0x2d0c43b8b4893231f8451748779b4e216467187dd233e00ac2ae83ff03320b841fa8cb1055626643df90cf0f8504ee02d88e7028e04ec5a18b490fba2ec4572413b80b6149446f86e70dda1bac35788e710fa021c4428877110623bc1f081471b661dbc323813b09d21e9c4c88a9513223b6475f8a5f1b664f643d48ce3182215740cc8ce3233e0b843d4947f21ee2494573898d2ad52a562748ebf0dce1abc54a8a1b153a2dcc57a8b5915b6508442b90a30e8e1f7c7f284a3131e019420a8fe706d92a5637686eb19c6467c6d383ff042619cc1fb906d0cca05dc2bb80791d060adca2949919d7e36cc5bb8b8515de2a445078ad516a61ea46698bb1043e3f943f88e16827736cc02d876f0f5e2a5470a876f28fe3c04a1d808707aa34cc09d86730a4215dc3378991289d3c0650d8b7d166e2bd45ac8b0d289a404c25f910b1fd217744108e9d974e1d524c8c7af19c61f741ff8e9d13213856a3f8db316ee2e145778a55141e2db45988b0716a612fc8328fe9194e1d542ee9448952b51048d1907d07ee0ff4857927b08660c6c3378075252600742a5452587c2051c6d98525113e2d0c02d88e71692016c43b91250ede21646d3802b0aba2bf41d28da70ce6338c3b7919f05c206641ff87dd07aa27a433385210f860aac100830b05620fd44b884351e2624a2292c5250f4e016c1f0887711ce051c3b788a1224a38541ea8a951db23afc52f86730cce14846d987a927b2338c3ee919f13d22f6c015855d03321f0c170882314de421a76ccebf1b4e297e5be8af516b22c3456d834914bd38565c28aef1a03105ca704a959bd64c447c1452580b60f8443b912511ce21f444281471b661dbc3d78d010a4a0d7444f94f7152a2d0c70a8b2716762d2442c8ce3233e2bf48b9802b03320b845a08a7d124a12fc4ac90070ea90dde3aa837711252a565e78deb0cd6199c22f83f313ae14dc99a452580b6239c450805b11ce1dbc1f08877224a50ec6808bcd11de0f540a38db30cd6199c0be852112422a54292813b9a663b645768ae315ea29bc4f58aeb15ce45cc67187dd0d0212fc20c87c3196204ec3aa4ed997b6286c5308a9d16fa2cdc5ac8b0d278612fc1a4910b1c6220843aa88931746091482045258f5e09bc47788e71b662184467876f16ee2e145778a91141e2db45988417075e45cc832852516a61a049e184bf1962242c3aa89c112ee0c3c4588831130a495254aca950c2644948614d0180b6239c0a386731a0238545a14eb3848a0dea70acda716913406339888510ee016c47788e707c2051c93d82d11a02227c2924d8396e62c345ac8bbd157d2f465e88b529a67369c50d8a9d16fa2cdc5868af516b24f0c25f8349221620843aa8d159126176c2ee8ba68a4b23bc43b88e71b66449489c943b086a117c23090151b4e286c5308a9d16fa2dcc59b8ed3161a2bd45ac84bf226615e41a4910b22be091c6c1892d093a176c24885251961340693d867300b62f3c6f59125086a117c44f89d70af20b443d7876f287634046d3805b161a2bd41a4837d22be03b411a8a950c2a186c75986710c4205fca488225008934066d98b77170a2bbc5488a55141e2db45988b0725e645cc8af824714a533a640588471536005c00a8019259e4f0c4e64cbb96822cec9e18b2693fb4efc00c8d00935f0d2c1d784011e6a224c87894e887c3051c02d88e718ea016c4fe86e70d5e051c47388ef1b6626bc5c2889f16e62d645918a9d14c2286c3b78af506960ebc2008a4b197a215c449836715b608642ed85dd1fce1e9c48683e10fbe24924d7c05b13fa1b9c357814711ce23bc323889f1b661dbc4d784e90f4e3afc3d48cbb2166101c3ee87411b5a2bba65dc7a900562b8453a90f7163926be8bb83a9116a51fc96187dd0fe62ddc5778a55141e2c745b68b53194e32f48048fe9135d27f60a3805b11ce27f463acb4918932c4c73d8b4297a32db455c8b07177b07a400849fd913e27f25ced51f00920ce24fec05b11ce21f4442814713fa19ac0af8b9d16462bd44f08d2a973b19ac0af9139086a2e749bf8bdb16392a56a94943493fb10b4339917716462bd42008cbd0696084c5a4927b05f60aac1f189e1886a44e20a3c87d028d26464fe8ed290bf117c756808e87c351fc1d48a1b14c22df45918b3715ea51345ac87270e8a49f41d7834b250e176c2ee821909422ef21d4d0b317622b8214bc01524923e6c93c8f86828f2644043814700b620e447388ef11060ea4216885f0f5e0a5c35786eb0dda1b9c46f958328fe0f8438b953d028a2a547694145811e278403c817501b617dc0d68643028a031a4f0c88513c20ae4a6e4a95a0d200549248f9b15364b3c4e68035130e0ebc5f78fe9194e419480489af8432177448243e18dda1bac339927b0cc251dc5cf42978752220c043805b10720a5c8db8bb90cd654f44d742978ede0ea442f814700b623bc3d7826f11ce10b44c880871072218432386730d2e49ec1688f37152a2f4463a8b7d16462bd45b9872708020ebc1a58cbd1a2a084c14b92ab015a0aac89c81af086a119423d847d07c22c3470a81e702d6312419c4c75828e0ea4a8c4bd1a28a2e7e00a8019052d2a564c8927b0ce60ea40a3805b11ce10b44f082131ee2118ca1d94b9164632ec57a485f80b6239c0a383a9085a23bc4c880871072) (ReplayFast.packedGroup 6 0x546e3c88cf285d7024c1754d678dde359a936c23f24d9019e1638066aa2f1dcc8f054e98e6653a2179c01905e5377e3758ddeaa0f1ddcaa654c18be25302731c4d31cc54bc69788156a64f1e14993522d8f0e48b292dc6e724b549d622e9274a4ff1e6c93f54cf875e44ca7a3c2631e8d0f5e03983d690bf214442f5181a3022f32a2dc61d28b5238647091b6a81f075ca07522f8c4248ba1efc3b107bd3d0e1318f42a47f0f54a6747c58aa21f12866c097247d301e44f8c069f4715448664495892a3e8a8bec2f922f93cce21d8f32a9ff027c0508480851b0ebc2008a4114fa27ec5a08b4326e2354c5e084c5051953de35e81e10e0d53a640c82430ea5539e40c90a10ea552f626194bca9bb205c5d154bd8922180c35c8532a92f208c1239374a793177465e840106960ebc7919287043233ac49c89752792033aa45c0b1056528f644a8a3ca40f1854903861aa9032cec557944915f951ee31486152a72184a6a7c7d91a9d37f66fe8b3aa8d736141534ceb8bba33aa841c51d0a3e420c2cf9453a4ba238aa28d41715fa2abc1d1944f967e3e74557544986a20e8c6734a3d9f6e226451e8ae528772ecc5a24a3d91d628f2972c01500323fd497280750ad206043354c6d87323ef251ec899287631b45918b93284e28f457a4c6d96962264a1d8b1315ca0d2c21e866b02be31b2a1dc673294d4a6e58f929b16f150d63ec8aeea82b375c5615409803a4b943384d1b8fb2346a69dcd3b1719501e5c58815172550165918b9316e62afc57a94271e994fae2ba8808a7c30234048808f13f94ea600b93a8a7bf2c949e1d05b163d4ef61058042a6c74d8c30a4147914a051a9d1c213233d4d9e9de8b12a6c7184c49088cca6af48cc57b53539686207c5a5533d8d1a14dc333533796ee2f745be52598d16199a466c66724b219c20a3c147027623345c48b830fb22dec99e9356919b4cdc44e8147119a016c428884f29f204ec3d68b2115e64cf433591f502be07348d18b0b086e34aa466c13b028e2e244668b830fb22dec9a993578cce148480a495d92ba088a9a9c14702762e2459088cd11862e0c3ec90b3171d23364669336a67b230c99bc14702762e245c793358fce4bf68598b20a5cb166c2a5529b961228cc56b528f96a62f2c55c428da14226ba0a3c1471186199c290889b02760a349475293874a2c1a947cb43251e2d125decb1915f22c545de8aaaa51f49145a0525d812a4e8a92ac46311c5491e2628d52a48b203467d428d82760a343d64f6d9f3632f492447cb9eda3e52146c05b248a2144427814711362274923866b236e199c0af853f0f8e1f2c92a8b1324ba2314146525d9f364764695428d82e205ec03c828d0119495692a8d85215e23741ca5255a3ea07348d152479186051a4b7c47b08fa0bfc0d8896ea48b051c466c05b11c6230c4608fdf0cd646dc5dc91f50f9e14fca468cc1119949062ae9548a4771c9c57651d9886e45ba8c4c3bf023943de04a809310b5433e313811aa1872c6c58f8b11162a31ec58e5001a0024fe43334e51909e394284ad3f92472199a843c1f30e4941a62cf925c9b3303146cc86710ad219aa820c4d32811405e660948d011d40563978e86a003151451f429f8a8a295a0a3c147053e2d227d9c351248d051e09d814716f2471458d41479f660a7c09d876f028d3dc60e481d302b5051e37d864718223c040a3835a9e0347145a24147963e29d48c88c411172051c93e450ba4920bcc859435b916e22ec203919085e7005400b9094853f3c0409d87ab00b60a7c40080871f66305c7b88093039e216c471429f9e0204ec3d587ad00b63ecc3458c170cce14fc179829f16fa0ba4393835b1ee10bce3458667236e305c3e387cb010e3dc491c817b113e0234216828d844a08441469584853f305c14f82e9839e238a14fc62f0d163dc444f82e90a1614444718e1b10121c9421a8a8305e60bdc0ed829f072e4bca7c3d191116d3c067c38b4902763c049c48db32002199c290900f202722e42038b1aa01f22e46df87bd101a401e8598b1ea00319cc8bb4d1d80a234727d9c13b12053e1e09d8f011002021c04a87ab12063dc63458c170c5e3cee06185f69e03016c2a2884f02763c0452b8f1f8aea199a780c54500b6213c3e64ed988c644e2741c4612a02023270bc1c503364efa70ac5690ce1297e58994191d722bf20a2cf9b081a492209dc05b11ce04ec02d814514be36dc70a8b8308be2e3c5bd872715321dbc32388769c2b21f4a7249359b6e211c22f893527e2460252fc05b14be44e26efc54514b6377c5dc4a958a8a4a3a52fc05b027605145c78a5f16f508a6211822894bf117c23094f910fa297c5c187dd152a2f3433586670a8205dc1f783f30a6e01e49558229044a2bcc699cd4915b12a563398da694bf1514ab79506828b016c473814494b738fc8a2414580b623bc09d8b47028a04ec5c78e7b1641278620390b307c61f5c7d9414580b604ec5c1887d10722c845c78407186e19cc38b8a5b13c21bb446f8db72b06051456c8a4b113e2bca0a2c88310fa021ca9e87a7113e10b40a249e18cd6227c0af89e127a1296e3738deb0cd6227c21a951a8a4b0e9c11f835114b50f86546809d14f1051e2ae82e103323e2a09dc3e1028e36cc02d876f0c8e239c47785250d5e237c09d889f28fe)))) (q (q (q (ReplayFast.packedGroup 6 0x2134a9f55c9901e2d0a9dbc76504be083c9db9280ab8f1da46c28762ab8b166c2cb8762ab871d942cf87688c53570c4768628ab8718a447b88951a4557065d98b92ab7f165c28a510d80ee1a3488655b180a20f2c9bb550ba7122ec2a79d50b07ea0ff417894f2ab5f462c1fa55a785da4682ad2c72f0f7d565e5c98b8b15b6346c5c2557b8a7615da9a9cb9326a62c32ab5c019002e005401094d3139d1df63be8d16a6a7110c9a955638db239b2a82d5970a1d53f61558326a953110c751547b86860b9c17883f4a8170bdc1185405a6be01e29fad3f92a094ee60498097063e36141fe83f529fa0a8a9c0c2ed23160fea9a9cb5928162bd293bcbcd05820adca82808ea46b2c6c5928b1f20b62c8a909d13b08f90e661a4839906cd39b6456817d2a02523c04648ad81260254abd46299cda18a447586e7115947f65768af724262bd27b4c3230fa934be9a98b40947b283c52a8a911245267e02280410c351e9693b83f48c5318a451e86af0f4a2264314939f112a22648f58e6d0c5228f437486e5078a34bc12b838d133e0e440888e93989250124cfcd2f133e501489193829a5f11b4a544a5b867e095c153499f8222569477b47a59cf22d2a314d5491cda267c44a91eb11321e9431486af0dca1ba452d93b92871296eab18b928c531e9444a88991cda296c314899f2a9255ac69791f327011e9644a889923d6552452d87a51cda18a44cf8f6900a6569c8fe86af27821164ad78e93099e14742d2923516e6330c55f4e939d4a3a4c3089482a3fb226444a862928f63b8caaf93f5299628dc8fe8232ab4f36349e0956a95132a241fd5563aac64b9a6c6c4592845306e21a8fbc933f2d2c736954914b656c460d8d8d0d5e267a6c6c8950c522264ad38ee30c2618541e5955f099e042c8578e93067e09446c6499f933e2d02adec8b72b771f7457755b19cda552452d8629113222548f593b92ad755ac77186152abe42ba60dc629078a56c460d8f511dc656e608c90ae94b7226452d55b5ab1622e252dd54911e2296c8f58b4317b62d2252dc8f11cda47ac52d93b98dca1ba45a4953f2246539252dd56b14b5481e118826c983756c41e28c1b0c36481c1c782530ce2116c541817f277156c61e28f512b624f0252dca5b2abe275aad8c3c51ea256c29cac8b70fba4e52ad6c6130c2a56b426995b4ab57184c30a89212b55267e6f8899e8ba7329456f456d8a3a146c2b685d2ab6f446c57255b595464636338918d0cd5569e30a8ee31b32569aad9cb8515ea2e2c8138adaaa7754ec30d55b18dca1ba43068a7f1835473e8e78b44a7831b9437493c09ea311647a843a187320e845615435a86a2bc2ad7c17f1ed2045c22c80c707ee069c07555ad8c26185424b95ab954619c2ad4c6131242199aad3c6151dc6557c08d518b85f210ca5eac2f917a9274e08889d29ed33da408883c71dee1b949fa918a9197232c94c853f204956965418390ab47010402183909cdb22647364d2f97264ecc69751058efa4412ac7cbcd2b1d56161aa890c9a5f2df456d8d2f16194fae42f8017270a5612691cd2316812f5640493eb17a956863768e829b5729fc8578dab22dd567e8928b08ab3b41f4165559b887e0cbc23f552b898654aaaccc43f1a7d565e0bb83fc83cb0794383559583d2011c09a5593865e21b2736ce6d15c95646769958988c2561242fc85f02fe4442ac2c17d291e024c3768e832af7151c443485f90a20b1442f85470fa955e6375913d0a8a213c5db867123524facab8c3f30fa102263b887270ea21d4c7db84c501122622161c45f05853ede3b8872718f21d4479484c3094539b67368fb6a8772ddcab48a9a9cdb39b4a1d556fa3524faaab4c45f10a23c32aaace4320fa3bd4063555391ae234c21a880b1d5939b659d889523d623ac7368b4b2ade45143eb8bb1169148d65ed8b4294b71514ab48a5a9cdb23ac44a88a32a7a48d437b8e6d1c8607440ea81d71cb20ff483e866f086601d40d380c72aa948d644a88eb114654f4aaf9553169648d4ab58b3b2adf2d0459f935319f148d653f90af13aa4b3c91a8394aaa723acaa9556ba9ca1fec71f910d1cb23adaab3c1f7034a3adaab1cb7f15ba4e046a487d729c9557e049817d0cd619c42b48e5923521ab41fd81a924425556aaa854b003e0b2aaaac547058e0232aa9cb3b167e2bf46418b4a9a47348c5a5553daa7a2d1a136c2a9054a0c5413654778cc22f1c4639476aa7b47aca9e8b46aa9b1c9c5a05549912a23faa9fc01500325522a9ed53d2a7e3edaaa5c0150032005c4e65549802e287276dc39914d20d9c10c8edaaa7f50ec58988eb0d5e3a345a5474f94e21d3c3044f95929a25b47ca82b29c9b18e42e68e4caa7b28f45a35539887634aaa46c8ef171151b63f5822117d900be3bb802e86f31dfc1bc534180a251b299dc17b29194c368579340930b027c4c252f588c64bd295fc797257d0bae0eb82eaa4570df407f80fd26753b3e8b3922a80df1ddc03749af807626ba684cecf1a1145c676791709dc320947705073875a4c32017d167005d35568b38d548e43030c39040a3814641ca636c44318d951c600c94708a4b1e04292522182fe48828b4c0a122d1376e8b38ddaa91b3944a46534194fe4d02515d167145554ce3b8812ca76b024c9da4985804a261297ac85525e9) (ReplayFast.packedGroup 6 0x1e6418c801d11ee23ca18cc59d0b421d8a106c895095e03ac3148899063208343d0875b02fa075ca478bc28eb718a407584af11320c6410687a123d6005c5ea88fe841b0834049817d03ae523c42e93b6841b2f6400b94e305822f54a82820c863318a444c84af01d60c643b787a11b9a2f845ea8d1b02fa22ac04685471f9255bc3e680870eb6290a68dc0150032346a6e6c62906321e843b784af01d62f846e68bd59412213416287d50cca2f545444dcd8db2493400a8d1b95263b4caac802110160bcc68b4be18c520c643d08899178723fc5788af715de346c56148ffaa16565a18cc31911fd23ce37b92fb2b8d22ae0ea81d72aa91896ace83fc863318a425780eb0db2571c5ec862506321e9642682c50faa31ac2a380448c4b1b64926801522c90c6631484af01d61b645ec95c711324f5431b8c6b008a124c24b83150c4a08bc400938901d6565c45b939b0ce60ffc33782fb02ee01e438a8576862b0c6418a87648c6f0c6c18f87648c4b03ac31486d9095e4f545ec95c71132096490e831f18d60114268831f0f4a2f0a257c8950c5203ac2d0859d0ec61e84a758097012a12bc8f6826108de1892257c629113203ac2ce85a10ec6166436a8097012a22ac2578e4f14ae55bc2b9934d19324eb2257c6e50daa025c04a8801010e3264735934d2352396416591a081d712bc47b80ea8c4b38141ff93891172565a2cad5c9168903ae4528629095e03ac2ca8be111e6570cae282550cce19cc31245958c5203ac44c84af17c223cc2ca8801010e3264a6c86290f4212bc4798bcd0ce63732312d389116e565a2cac4af11e618a4075889917c20254ae195c50cce19c4339868d02fe024431284db09321d8c2ca86371b9b4db4ad946378ce6096c091863685230a4459d463784b647ac25986370a3a56c46e6841726a5373612d805111764d4a5f0c54510964002075c4af11ee03aa17ac2bf0ff61f3a106c20b041a1d946e683f481d70bd425780eb0c52229400f918d02fa005c160889911e62f641fa801f1cae152c33386710d2205f45f04625a5f6189217ac8a501d612bc47986292b9e35e402290fb092e134433993f9110e024c5ec82f5095e23cc9fc82b70d220fd431487651132143c8e78bc386324ee415083cb00a90bd615b8899062a0964400822f05f60ffc45d959681d7229407582c7095e23cc31494ef00e647ac700843517b205f41fd83ff17860bd4405821104aa3baa700ce6d25da0bdca7140eb914a03aa215ca630a8e295a075c4af11e618a488694ef113201cc7008093115a558c046922103a603ac215862d189d38065ec950122ca151c00c884d14ad10ae31484af11e6443444c94ef00e63e9c15f8093115a558c0469221086a074c0e4842b01d60ffc5e191eb10164a543b484e11c023bae46a8b8d1dd62b7294ad1eb046a23548af8b0e9f4f3e9c5ec92ed23164a2a7d3c45b2ac535e60bf8d79179912be31495490f3212bc95c8c9f1f4e025494a95c29caf01d472b53459606457c57552b98c5255243cc8fa7108257143b1867109b60a527d3d54911e212bc31487991f4e2f620d5d1a90d5a0b2c0d591a0a3db15144258be49c2b166c2cb8d069af338546bc4fa79132557a5ecd5c715062f643b24dcd864a21722b7c80f19f512be31484af0f3237345fd856e9b9b12bc47895010c521e647d38095012e2104ae18a970ec6136c0488255041e38141fe81770f3251ec6e688992315479e9a4860316b13e9e31487990adf15bc64f8017183305f4a7d411f823e07ec0ec456f91e2540431487991832459487d8fa7092e221c338884302ee1d9435683150aea15bc4455165808601143b450fb8cce19ac0be95c7092e011260cd50125da20dc71f8a6302ee30627d3c8f1235218a43cc87690ec6210c6c282cb02fa2264a6f4c9989b62eaa257c629095e326444a95012ade3d4c7d3809509be393c309861b21f618b408d88ab1a093e9e31484af112a54047a98c992ade459487d88992abe39647d393d4a1f746a4a6c92fb093215a4356934521f54596a808e6d14123a2600c8017133d32665e686670cd6326426f95cb0b364f5c683899e99332f343358899112a05dc0be8c9927aa49dc1fa850f29c64bec30988ab2b9d3266335817702fa199c5e691b70a7e267c9458be18a1e538a257d165012e025431484af0f3e135454b85951d122254a8091e7003e2f8464c863ca3cf3d4c5d64e89a2ca18a4257879f0cd3571433344afa2ca18a444a84af0ce619a4ae944af9132225425746699c9e555cab744af8c5245948f68b4b23ce2004ae584af179a024474492b90b2e15dc334817700f20aec1fa83ff2b693a265a591e7271218a49c38e8917623d72744cc8b1d11572e04b809527d2199a744caff16061aec744538784c2341c402838d0b364e1a8f6cbcd109646dc7568090a2cb18a444a88992a02557cae5879f23da55bc72c92ed07ea4f54ae782c122c947b631495cb0f3e53ec0bb88951132557ca8095cd27aa573c93b84d1008a0fd428791ecab972254ae886732ade572cae9d389169622dc8f355d1912a47acae6938916962ec48f352edaa0239b45048019002e011497655cbaa0218a47368a090032572aae7c7690ec60c8c42e55cdaa0218a473691b72b961e7c97680451d5a213400b52eda5da492aae5c4e12496)) (q (ReplayFast.packedGroup 6 0x3af2ad8c8e3275a2f62ad0cdbb110a569c15b959d2b41569e04a93aeab3b238cace846304b64a042cb8766ab4336ec4718885056e19c40e78c612b3b537c2335597910a36ec89c88e3107e541289cc6672b8a44e2abbc785171544e633581cf17b143965c58d1715b53b665ac9449161922166dd82b7112e439441f88e722721e74442887d2aee19cc34b927b0d260b4476c90eb13fa119c9a6889f285f006c21682cea1d702540e78465231a19c400f849721d53b664779139086a1e7476c942f2a9245dc5ac8b8516462b6c5868729076e0d44a1b837caaef10d4473866b113e057c70d8ebd277a4aaca08c8b526fe4fde6718b1ca1cb225c9fb88970f6236ec15b86670a425414474938928224394ab1c80b2aab55549cd8bdd1b7d55565c58cfb17094396335866711c6073c233825b21ca2a4aa08c8e90cd6057c04b90f3086a4ef46034dbba6a2239c41f86d70dda1bac35782b71b764a04a08867324f60b44a175411a6a21bb4375883f1b764a0444b86d729be0adc72cceeb00ae007472c87630eca511c337849304c617dc0c09331113e0f34321819b02a536ee9a888e70dae1bac376875b0d5e0adc6dd867324f60b44a1792ed282150be17e8eed8a0645dca3f8a1b14c22dcc5ac87070e0a53dc0f385b11dd93af68bb93989b774d443ce88e70dd61bb415b88971b7636dc769889f052d36ee375955509c2225c9a888e70f3a0adc44f942f0f3a20fc795876d1b723af46dd5555912e4d443ce82b7113e5554a17555f810e4c948458180aaab4d4437586ed0eb60adc44f879d112e239c41f86ed110a237c75f950b1e561db46dc8dbb846a36ec8bb83a9116a338ca70550b803a125c3af866f064e060403982cca9bf21548ba53bd97624aae6958b22856f0adc424885f1c8a2a5499084611525391637586ed152529ee53d8d019a0256f253dca1b153a29845b98b0d16b22cdc57a8adb22be50843a394cf221608ec2508922873b22ec17ccb0d15ea508451042b7a9be20fc15b8bd505f244e423088ef112e239c722869703ee19cc21a95270f3a015c44f85e71c360f343558d01161a2d641ce8a7a9933326400c4e458cce19ac5e6817707de0fcc9f48a9314c6165c29b92eb00f24ef495542b785f2537c37586ed0eb63914339927b0d2a198415b93f1282300547698da7139d4fc622f93f0856f20fca0792ed056e0cf443e8327010e1d7c24c4e458dda1bac3ad94df107e391454988e7011e05fc8128a890a96227c72b4e45a9be0be441f940f25da221443e88831c8a199424b941107f9391604384990cde15dc3af81771c8a01e2a6fc2f9112e1ec49a88bd52a0a1a2c60b8667179a05f444d93e90a42537c3ad825510a64392a6fc541139e298c405950aa57333ac8044be19ac64ae2334caeb15e233cc57142f9912e537c5ea952717c220fc47388e308c24a0447f8669250210d4339927b05f21d9444f8e1b046a0954680915f161934066d38d00aa932e0c6d38b8e85f302440bf86710b1e165c3b382650682222c17c95a697c3537c5f09504aa4f2f541b9912508ba214cabb8daa97c32f543458c170cce2f340be852127d257145f09281139e202c474950b97ba3b4aa82c89b01c5537e37586ed0dae4d4441f928111ce237c44f8637062a0ff41fa81772316395ca6cc5cf1115514e5c187dd171d2b263c5878d15914f5e5858b8f15e60e84a6d8366915749ec3498663056e0cf42e788ab07f14f5676993b99f363a9e20b8ea6a6a3225c44d93509c13382457c53b7919a152c8c680751cfd3bae37586ed1dd54ebe47181cf231a19c424b8762a757024c47181cf231a19c400f849727554eb642994529d0742cca9345e98aae13c42514121803a05fc7418121179a17a4063411f88c205f408f538788c6510a167c2cf275d4d367fa93e91c2a531a97dc9f907294bb637586ed00310e6620b8398a57333ac6585295974e29c2926c6eb109e2a52619c015003200fa4e3c85f2b42271c7cd817f1865488665891ed843233aa8e7d1d9249144366dc8b1515f22f2c5554d9ba4ba119c5418d9aa1f73d3457a4c338dd630ca800c3192b8a19c27e4c84d22e93e9e425829e9dd71384ae34e9b84b60f14735cd931bb13966ae284972b8d38062a38ff49b9b21343ea41ab81d606ac68dc6ed08c2306267ec17d08c212ca0d5c0eb11d606aa5e1c83f250106ae45281aa8eb7007c00b84e110aa3a6a0d5c0eb03561bac3148be11786005422f875a97c3005c9c28855276d2f0e07588e501d606ac37586291786217c9c48b49176247aa5e1c01922c923ce42a808f09a21d8a0d5c8f301d618a45ea81ab114a2f0a0d5c62901d62f5400d817f179a005433885450a6e23940d54bd588be43ca5e1cbc3002e18a407588e523da57149c486670ce622dc5a44bc381d618a48b288ff17b243cc00c48ff90a6136c3b148f391da03aa455d17d11151e9613187668ae32f1c72c44b381261892257cc9f002d08362b884b281d703ac314820d0f3223c418c84af003e327c00b86d902fa075c721948f1132396472b8cfc895f18a4075820d0f320c644788899095e20dc78c82f5267205dc3d286d9115645942a38fc91cb2390a42ec44316191e965ec87a5250112be31480eb041a12bc049817d03ae1892257c79906322f642579165002a1d6e31b8c6a895f) (ReplayFast.packedGroup 6 0x354253dc1a7056e225c333866b12423a9ca8288e7027629ecad4861b0c4203140e690af15464b2429b858f1bd6449473f8073086a19ac0af889f1c36201c4458329255645dc9bf87231e7529ee0d386671fee29ea79dd3bd116a11ea776d2ab15e933a65868af5164610dc9554a7baa0a239c53d81a70cd6057c44f8ce9086a386c95593bd282245da674c2b7112e541453d8db311ce3a9c0d386670a4219ac471880b108a4b9499b81cd0ee633a41ca82350ea533a63338521266e1dcc6d9889f1b72224c64491370ea217ec4f48b5299132d648f18b36982336e47e28ebd075222d479d4a7b912e5414473889f034e199c753866b02fa4fa40bb8bcd07aa0adc2908ce9224a3bb421a83ef07e644e42bc85370a8201e40fe82d114f60d0411282fb0fae386c108823517622df45ac93e7166d29ee5cb8db31912367c53d83e124822a54608950919c61f745ee87c303323eb289cc01727a933a64228ce89ddb069c4714ea7aa0a211c15b88970276239c0d38667012e3e7c335815f113e22ac4718435062e386c73dc88b117b1f5c9de48ab908e117c4714643867a53620d3c6d70dd6069c34985cf24f619cc9a888e7112e0adc376813b115653e45c78847067a190c4458b21080e1f5c45e48aba6a20adc44b813b0dae069c93d82d10ce6239c37386af11560bf43218eec91571b5c37686eb0dce1abc9768a9b259e0054aa5801713aa3b4c3bf84bf139e261c01a899d20224024410882329ee24b2321c6d70dd6211c22f88aa834f4d444738897139a069c9a888e710c2225c37386d70dda1bac35782b70c860bf49768015002e49247698e7b139d190e321849b113e36cc7539227004e44e45bb8a9116a62cc458e8b6d15de1dcc25f8dc1202226bc2c084f28c8736cc44f8ea7244e009c06485f70c86049489c8b7714aa2d4c58e8b6d15de4f247655227a2722c74577834b075e37ea89cc7dd075144de44f8db31b722e5c1d4889329725224a3f8561116a3cec0648197016a17dc3218125019e24fc3f989129e772e5c1b395ba9d4f36cc5be8a1b153a2dcc5ac8b37170a2c8c57a877f097e37048088bdb904226ba0d3d35111ce225c0d389cd913e4daa0d3c1a71e3a4c94812889f02ee4d4415b88970276239c37386d70dda1bac4e6837308ba51046d588db19122f6c2e78ea700f12f6e24d84a91cae1a9c9f749cd89364d4415b88970276239c37386d70dda1bac3578ce928fe2f6c4e685cf00f212b4976833d11161f5c93e8a95a7b22dda4e6c49b0952395c35389cf139a1e2c42c41a78dae1b9c44b889f26a20adc09d88e70dd6139437681a706e636ac46d8a950b9e3e0c0398ea7867a3cea54ac0771cae2a520d3c6d70dce225c44f9351056e04ec47386eb09ca1bb4357947f17b633a40d385f70c863a9c2e78f8300e63cec847833d068242bca434f838dd601e44038177111619bc46f854b07fa0c4c9764ea78dda1bac03b8e570d4e2a54976801527712a5637586ed0d4e117c544817f1f05069e15b86e70dd61bb444b93510dae227c674813b11ce191c75385cf034e01e454a8f3b06820f32674c84719d21dcc54d41a78dd605dc0d3866f15124bb42a54a958b9e1abca3f8bdb00f22a5402b83411e76211c00b8c329e77222c46f918b2a253a9e15b86af0dce225c36b935111ce51fc5ed813b0dd61394376864700ea01dc72b86a71e762a541e780d71f06503c7538e1a9f070fdc1fa866527b60b2a79dc0551866035ca878a8897b736cc5be8a1b16b22cdc5c28b0d097e1dfc6e98c791fd2489c6324a95952a2c1c5ed8ade952b3cec2e78079152a4a341a0946b21f52a5679d85cf28fe36cc67490fb1f062a5287dc34105520bdc4454f3ba8fe36cc03b8e570d4e481c7c18c89152b21dc5bb8b531662521456a46a7802e0b049c283f488572bb42068b7c856f0adc2158a951bbe23bc37388e726421a9c47084351092225c79d86730d2e49ec3498e3f0b9e1f3c79b938305ce267c549888b113e11940e4879d079a48bc875ce55297240fe5b990fb16453cee6ef932111c22124333866b227214fc0e7887d202e2a4a54ac42b056e1b9c99086a711c250a4a82868b285a305c30e81d31e751a9e42486e717aa2a545e78a9288570adc37386a7107e37ac21580932b4e1e74875442b856e40fc353883f08561a4c89b92e18dce025c26f93ad25c24d3289bcdeb15061b9c3b684dd276e179c30a442b8d4e239c81f82b7107e37ac21a842b0dce199c3358ff702be073c06191390bee1e7444f8e1b0c423af49de92ab116a4dfc58c8e5b155540fe35382b7107e1b9c5ea9527179e2a4c26f861b0c261884734caa3226d396688d8b0c9b772bd48518ada910b05ec8c646a7856e5414215c6e7285a305ca2d80c5039a137c26e8be7008a4edc9c28dea856f221415b868b0dae305c5dc91b72642073c2708a83195d0ade4428849056e10ac99088e12a0a377c2708caf0ec62a0c190879d10fa073c23287cf2a220af4132442b910a212415b88970dd61bb47228a4f085632e472c88491cd2151c2708caf063621f43e7442b8dd61bb43ad88851092293c72282b7112e36ec270889b003a151c353842a9b7740fcae34885910a36ec15b95970d1623a433385212272238c4779562ab2f565c34a95a1107e038aad0d5970d2a19cc15b95a1113e))) (q (q (ReplayFast.packedGroup 6 0x173e41c8bb90a8a1a5c93d925b1c7e164474e42e981c6049c41c8deb11c20adc9b1862109c6275c60784631cd1015607195051072049c02a88e2851f46dc333866b0a7e05c471f932280ab038ca828839056e225c09d850300aa025409388e7086a23840e481cf08ca074c33595110b9e19cc3fd8f3700ae0a3c1e690eb01ae054a02ac05501c6541428182e92a322ee2174c0e3024e541402a85031072238c21a88e11c360ba400a80172492008c4f042e9a7061f5c1d44055aa0a239c15b8b7d166e2d6425f805501c6049ca8288e7056e2df459b877f112e04ec41c8c6505d208d404a80e3024e239c15b8b7d107219c4a8885cf0a8e1fec79b8adb011a08fc9828b0c8b9f19c4a888f9f0ff60d044454055912e038ca8288e7056e2df42818b2316e604ec4738b37097e1dfc5308a9d10c21ecc46791e318ca08d418780551da615e45dc88310ce62724a7b808480ab2cdc3bf8a61153a286c57a8cbd0426508419f82a30542011c02a83c319da3eac7d98b0c8a07038c09384f59072139617a82728857038c42f924d1136564209ed1b70cd6138c0e68c0e824f225c07186eb0dae4d4441c82b7024e36dc49a88e7171e1b9c44f813b16f62c8409e8af2828b0c4c3e7413d86962cd45ab8a9914ba285c393877511263e548b987d71c7e06143a282212441049e44f81268253404c5be412789ca126c07186eb0dae4d4441c82b7112e04ec2e788e710c21b9c37686af144a34542158129027a275492480152a96005c9678f9b028a26744c380350efe12fc6e983af069622e41b380af1ac62e7c65e84f31fd23bf417187031eee049a09ec7b30c8e0bf409e89f714f22ca45968ae316220ebc200834b07523ccc6b18503197a0d9c33f82e31efe24a44898971129e40e40b59400827b20e4323877f07c20ea417e813d1dfa13d44ff8a45162a2b9c8068cbd075e0b8c79a890b174616ac25e84f289eb1f5c3bf84bf09e61694a5c888b256222d438183291d7e120209ec3e1140e2d3c58c8aeb293e3fcc65e83af0ab23efc1718f8a8253286c54e8a6116e62cdc5ac8ed316462bd409e877f097e374c17e83af08020d2c1b38f33015e13cc27a85ab025236c2215c647141629445468b2f16a22dac5768b7d163610ac54d8a430fae358cac1808f197a3fa477e80ad05c632c44a491a71209345638b87d724fa290e1d48b7c944b1b5c37686eb0dce1abc42f92ed1449139607186eb0dae4d4441c82b7112e239c37384e50dda1abc521889f144a34522e7c69724f61a4c3308e3f0b9e3a763e882e71115345609d8d15166e552c1d487d71f29345609d8d150ee60f842728a430f66191c74e83a90fae560c7ca89d5249200549678f9b1eda403477e8987006a329c83292209f2b431c3e78f9f0626222a74eca1b14c22dcc5ac944d16462bd46e98fe91122177465e83af0802088410c8367121a3f9c7ca4d1595da2df458d842b153642c479187d715a61f347cf92b0944b217c9f589d5002a552c54d92cf1f363b4c011899d130e00d43bf84bf075e105c1b28ca7111a22e43aa82e303fe4ae20d3c3bf071d04f63bf84bf1ba63fa465384f3202202ec07f888d0b023a72071c1a7056e038c34586671242516c09e44b78ef21dfc599413d81c60adc44b813d166a2e0c5bd8b57096e523209ec89f01c623bc0d380e311d204f434586670a421bec15b864726fa430c68a8631201e2894599931315c5403e861937d15222e0457792a91ffe42c49f987ed29312896861937d144a1cbc3bf93f3201e47dc3f187e507c244de1d794989a2b069c3458667182e0adc68a80c317b743dc17449b988822e9a09ec0e311de227c44b81a701c61a2c60b866702fa04f45cb8bdb056e46544dc8b77141e2a445a98b3117022bbc20b834906ce03248858d150c624a3c55c837901ee49c440b904d252934563458ff70bed26e65ed89b91666534c57149b9912e069c071868b182e199c0be813d17b623a40bb817f0df60adc32389b905a2345209ed12508ba166ca2c8d85071a51041ca83d3027a354631885f69a2b2e5c8ca937b1762329420b94d306921f8ca7f94751426475a512cb7929a62bb24dcd3f5086601e429b86a72b1e26e40108c7b14492f6e07188e9056e23bc9be4a7b8ce64ffa4e6cb8f28a642c2483cb8f1047329457940e381c6225c44d89cc8d2b12d4277953a81c7227c53d8823034e0adc07185e726c5038e53d8673272a069c53d927b0d2a208c0718933120e2e12499c45d226d241e57a83af166e0adc5be877f0e5e2a7450d85f905a2191c5868349120e084c1b490fd0e8a4a2444980b51265241e58682b716fa2cdc3bf8af5112e04ec5ed84351b3e457c6668341046a03b44834bdb961a0adc5be872f112e37ac405887b0ea24dd469b84b5046a2b6c30d8613292205241504823913e208a115c34104560aa2411ca7b0d2a345415b867329722df450d8a9d16e62d6459b8b8515ea2c8c397877f097e35443aa882317b53eb60bf8d79281219c42c7888b05ce0bc48d04d1594f61a543398fad08ba227c15b8d149f5b0adc0d3889f1f5944de1b9912520fa211c422817d1b553eb6471880b1f5934567d693951b662df450d8a9d16b22cdc5c28b0d15ea208488584bf069234546e04fad9f5a2a546d38b5323c62cc27d6cb7d16b22cdc5c28ea78ee6) (ReplayFast.packedGroup 6 0x162494382fb832e3e2c4898d0914450be61508a37064d09b619f80732116222c289920704a20a9a134c6330bee0324a2387030a360144608425fa3ca1e6c12f88f281cf225c0a588e726d6052c44b80550dd61bb407385f705f604ec37386331cce117c42388e704d22a2483e83fd07fe395c1608a3706363e0c1ca8513079e09b4a708ce305f109a6373805501ce17dc3198e6708be1bb4375889704d25104143426980aa052c37586ed01ce17dc17d889708be211c473864704d2023c35382c107fe53cc12888bc84d301543198897079e19946d9814b0276117c42388e70dda1bac2748647003e120c24c84b50a0214241e8928d04d2171c93587a902ee0adc03c83f128ad0f4687d920685f7211c17d8e95092e145a073c3d1150a039c54443d188be052c47380e107a241fc54443d181c217b422f86ed0dd61b9c0a588e700aa225c32386650a2e04ec9b583d1011e3a3c353851b07fe143c02894cb117b4a346d98b9729c229ac43b82f887a3225c0a588e726d6199400f8483093212d46d986e708be052c47386ed0dd6191c1e89441295e4a3411a85c687a312d46d988970dce199407085ed0dda559c22f814b108e239c375805509d2191c45e928d04d20f442e386ab24d614143d482b700f20fc4a2547a9972e4a345358db30a9e15dc3eb8dbb1b661ea48b387451a02128c340898d144929ae5378f4114d5289643b892515de086c56a48bd9b66052c44b813b0dce03842f6845f11ce1bb437580550c8e0cfc02891970b920adc1ff850f054608d42e388bd0ee62ddc3ee8b7c917b370445c8b7c8b8f1d545468a248a2f0ba48f2825f011d0bce19f938a8297052ca8286d70d16199c29f88e9182e057c5dc82f302ea46040bd93bf113e21446ee88e3086a22f470d42f3913e052ca8286d7182e0154474868b177246dc28b88970c5e171c24d8e452b12425404691f5038a073415e93210e4a2e542d2850d0bea238c828880b05e60f4c70442f3a8de08d46b982f29c8b29fc00b8045195e4da22e3c14b2a0a1b5c60b805511d21a2c5dc91b70a2e225c31785f701922a142e3958903e2073c0e687252642238c61185a5172a051c40584e70a3601440a78e09871e3f14816929a8b8f3e6ca7c8ed3002e4c340118dfa8a2f024c42885170b8d377699d94692a21360e02891969ad71e3456b4d619b720dfc7048b0c99c3021c31b87ce956f3e3c56d4a63a4fa2d4455b8aed160a2c6c07b9120949f1bb4375801710a2293a27ec6ed0dd621249258e4514c613f464e4bbd9db22c8a594cc6716f929ee9269589002902965ac8abf15ea2c341d980a494f3202c85e4a57812a15147fa4809879e0a822e3c09310be06022e0d3a119c1145e03a807314ae20242a394728a0f118c98540119b722e5c0088bbd20b2360a1f0c5ed05f6031c7488f2b04c60f8217dd24b14c6141c64e401195d62a9c56f801115cd07d644f8a848297015444b95050d161b5c3178c1711d2199c400814b093612ac6ca8087012a025c2e085970e4a14740cd81f500f2227c02883472b8a517c17d942f03010bee5ca8db327124d8440083f307de0bec1098bbb2879052ea8286d70d16199c290805511d2305c31785f70296030c0e7956311c5052e02a95050d161b5c31786670bee305c44f8a850296148444b88e9271205f428b8db3172a171c5c18b891d0e2dea2e3d389165229e46f49256829717042cb814a8a2f1b5c60b817d00aa18bc34585f7113e2a143338bd51932171c2a585c109aa052e392814b0a2d171e36b8bd50a6e171c53d8a929a3b165c24b918c975b2eb468a8079298e05c400c4d1580ea14ec04681809913117c9af4be9a4ee3772090c0550c3e18cc00d812096532e2c5be8b85101a4e2459485a510d52ca66d993891b762df468e950294f72f545f380171866145a008c1e90746004253cced32ad63e6a521ccad17d23e8a512d43b10ee2df250bcb730f57349455f47758e5247b47654703892e3a3a321c55d0aae1c122e7c7a322e9142e3948b848a071c145b942f385e62df21f0c5070ec90ba62688498856f3adca02412795de2bc47118af481c7035c31985f680ab015447783e080ab225c02a80e3024e0f844738b8f10720ba415b828f113e29ea15bc89700aa038c09383e110720ba415b81470a061a5c93d86931c7e377c32194f88a07225c02a80e3024e0f844738b8f10720ba459082b7028e2ee4a7c889f1f2a563457943e1912e0154a8288e9171e2e2499a82e980aa038c44b885f249a226c139d58929f1015602a88ef113e049c02a80e30d162ee4333853f0ba2305c13981c50e4a0adc7818897172a23a41f086312b12425416881cf0df6191c471880b05d20bcc2158503237242ca281cd6b2162158489b442b9622478c58a42f396f22bb4a318b1a85d332245be4273913e0154474868b01c62ee413982e910a23b4c7cd924905e642c2174c12700aa23a43458667182e09cc07191b70a7e057c5dc88e3086a386c45e90170a163b4a139c897056e1eac02a8f0301c6049c34591b7177223a4139885f085646049f589c71b560afc53f8a9b2a9630cc96782f3133a261c01080230e4e0e7c6b08bbb2ab2084c151947123c60bc424e881707ea10d49154055913e541428182b7112e04ec0718839024e01546f588e10b9e138c17481d3181d)) (q (ReplayFast.packedGroup 6 0x47c07380e3112e052c28088e702f63af41368269039e0a0e68e867084d3038c471417b88ce238a090c11f0296239c21680e701c6225c02a85010cce19ac0908a850bee187c4fc826905322114972817b039e0e541c7887510f60f4c12982831afe2eb214cc26901c619ac02a814b112e140408f866702422a142fb861f13f2057c47380e711c610d42328e1b27d20a649df85c30a6e165c03c85190577014c1a08e7a8543536c9e8429980ea01cc845854b0b86165c445851905320d0c145839084d3038c335814b023e057c07388e72122238c4058db919d227a458395731d51048631985f704d203840618e7f039e18544718879107e3eea08fc0e701c6225c02a814b0a02239c1cd85030d2e49ec499850902420a84422811f0a210a8644b805502961404071850324f624cc090839b0a12039c4738513054104860a588e700aa048428b42a1879e49ec34b86730a0214442e182bb0682222c3eb918b05ee0bb41fa82a11c3608d42f342bb80a6146426a84cd008a0aec117839d07fe34041fa84351b3d140e07380e30296239c333866b179a05f4281859b0a21140e02a814b112e140407180e70a06187c335817702fa2f34333839b11ce13a48928a9711c6144421a8e1b07e6170c29b85410b2e4e8403c851905a2014c1a0946f111608d43eb85e70bde2d5c55e8da9161517be9a280a518521a0433f8a951b8249f424284a3131e3c4c03245e78bce32945c745e78d3e02921cdc0e3112e01540a585010c66145c1cd817d0a2619c468e88790a29145e6bc817f04d219c21cdc0e30296015444b850101ce18cc281927b12661a5c33988e70735144e23088e2873718cc0fb85110b86147c028839b26220f34064812302ad0e6e6808af528422b6c1cd8b0c8a23006489c45038cce19ac5e6817d27d209a400b854b008a30cc2e48e6484d3170cadf40e7912e052c47380e300aa025c049884701ce19cc34b826924aa140c00e8d99231a030c1f883e187c2142602a861f2b590fc60fb863307e1140e44b80550296140442380e70126038c1348ff50d2e060468e92550ce6239c75e826d0236303c1f0ce5522ee2ef2136c633209109a60a580e31155039e071814b108e024c04b889700aa140447386670cd6238c21a83171c36118c22f927f018617dc3198e81079e039c1368d9b0302144c00e90d31115039e9d080e7045f514c13440e79b6608bc3ee934a81c7227c07385ef01c50cf612c825180a20a8a073c14b0dd61bb4073801500aa038c255932502ea01e419e88e704a203140af8f1d288e225c24d88470a02423c2f583e1050e145c4238e9509f6222c3eb83a919d114063cd813a87c312ac03c833d20a2055c9a0851109fe14341e68f2b111636cc3eb822f04d32bcc6998b7a845f0ea46dd40e3913e052c37586ed01ce0054071801d27e2198c339889711ce1b9c35780550bce17cc06382691d220f8409d8e8f0a2a169411743e184c64792134c0e701c6179c37586ed002a00749f8814b11ce19cc44b86e700aa09a409d8e8f0a360c560288ebc84d332e475e40e38dd6039c376801504a20154071814b108e007400d86e7112e09a4231828713f2030433785f70a960f8403b85c902763a3c166851905e6014a143c463050d09a637580e70dda0054128805501c61b9c44b8db904d20ad65798b2116ae2c2c55e93a119cd09a637386eb01ce1bb400a825100aa038c0a588e7108e09a48f2879b1d2a0c5411a8011014a03241d485f70fae14044454251803a052c473817f204a117c1fb8e570a95039e44f80e6845f45dc28140e78dda1bac0a588e7112e039c24d822f1b6e3b4c73b876f0ee62f0c54d422f80aa039c25388970296239c3738847011e08bc339869724f6198c2f8833d056a143c353908f0a120f3c75e833d0f4e094411282a08d4f117c9e2450f88c60974193422f81ce4c940af8055094e023c0a588470936225c47386ed0dce08bc733850f2abe32742f685178a2e3b722f6c4632905145e6dc8ce9152a45dc3b9927d10b250cc45a8ea88a1f4c9444b814b108e126c37686eb11ce191c22f86a702ee0b041ff850f29e6538c12e825126ca22f46718b82845f039c9928055094e023c0a588470936225c47386ed0dce08bca60955f1d0a32740cd85090a76145c56c8b7b0eee50f228bd28d271d14263198e6107a3055c8288051079908be02a86330296211c37686eb0dce239c44b845f0d4e05dc160918b0866423ca798087067a0974128888b079a143435540e78dda1bac0a588e701ce4bb489c40e780aa052c07386610a2e225c09d86e724f61a5c33988e70dda191c11795490a2e0cf4339884710c23af41e8853b1cce141a1e8c6731d7a0bf435784e90a120f3c1e8823505f2171e8bb84351d0114ee1e1805114b51426319908f1cc217cc1f8d341079a055a117d3f101cf052c44b805504be04ec47380e7045e09a457989cd164108be0a588e7085a1b9c02a889708c608bc73382878a0e0a1a117c6330bee511c07094af0e06097402182570a2a08bc29d887f1c9601e2134c14b112e04ec37382fd11ce1abc430805509d2191c6dc8b9704d20f3c1e8823507e23f149468ebd255a0ea41c18741116a0d921f8c847067e237c17c43d19b6636e44498011016a51fc5cb9489014a45dc54a83830ee6551c6e087532482) (ReplayFast.packedGroup 6 0x1aaca408b1281cf12dc597879116f1015622f8903021201540734109978e198c5e940e78dce00445ca80c5818a2d0a02ac05508be240c31b88c507e9038e72f829080ab240c22f85d51182021c02a85770cca231454440c596762d14593909b1681015694c82b68023052c477889f021249ec0a580e310721a5c71f8f372afe19cc0628011112e015447380e7023e023447184350392119480e90eb0c66035c1e8411f81c6225c02a814b0a020044062810901ce239c41c927b0d2e38fc08f8f370ce62e7a08fc5c30a8a3a72084c89f01c62ee40628011029620e41478f9b11ce3b4c335815f021249246d7937e8213038c00880e789ea052a062c0550296038c9a180c50d2e097a062c89f01c6217c04980110cd646dc0a58839112e01542808109012e239c073849b0242047c30f86131bd6185427d8321062e0314445808f0fae527409482130e4e1dcc3a34121802219ac07191b7029620e442f8093012e01549a188e7112e2bcc5908b8f21621f5c80b411f80aa039c24d88970296004433580e3236e20e492a85010212217c0498097268617ac12f901711c601cc0ba87d710fe0c840479083293a08cc0288a628213024c04b8bd92641039e071885f0126004433580c3236e052c41c9255012e01549a188e7112e04842fb861f202e238c3eb84351c363a0485893a12219004644f80e302960044073927b0cc20f5a008c0550022129c24d88970296239c37686eb0dce1abc28080e3107236dc7cd9281002a27547698017259e2a6c0118635130e00d44ce872724fa1d1c3f887f304322f8444940e78296239c073842d00aa004425386ed0dd6038c9a188390bea097c08481f9028a06b40478665253a1f52084c14b01c601549a1801111ce039c25388970dda1bac41c811f15e62c845c7834b2a5a560c80b808f151603b408493a119ca2c2a08fc14b01c601549a1825f00e620e408f80110bea239c073842d094e225c37686eb0d5e14040a095831116405c3e78ce1011e08c42d2850d035a2a2c72e81db01da04241518b971ac21c2c93541418296038c02a934304be01cc41c811f002217d446f88e701ce10b444b85010fae05ec00d8175028a031c118866f01da05040a181090f920aa45cb8327046a35820bdc055094e225c0a588e70dda1bac41c84fd011e4a749d3850f02f5039e02a8011094e126c37686eb0dce1abc44b814b0a02038c41c87b311ce191c49a885f27d629ec4e38dab2502275476992cf1536261c01a899d0e4e008c1d2841724fa0d9c51087f10fe63f9c7bf8219196226644828ceb2979004637686eb112e01540a5850101c620e447380e700221a5c93d8a4f0cc238fc1eb87d11b6e29fc7698c3317ea0b9c15182968023039c0a588e70dda1bac071883911be00449768f9b14fe00548578ed3002e492401189e1072a473a008c14b00aa038c9a1801104bf38fca3c40118dda038c09081f9029620e402a811f11be239c073842d0dce225c2808145023a097c1438db9056a0f3c2168011019206b433287d5218e0c6c3eb82f902f70ea47e2414582ea3e92090c14b00aa18cc2fb80e11c7e51a4a64411f91020512073c6ed0dd61abc44b80550296140407188e710be4fac53d92ed13aa30cc02285190a3616943198cc31379038e44f805501ce12ac25380e30296239c09094c102f6516442388450cce19c44668e170ce61a5c9df8ebd023e4e349f082690532094c1ca426980a241420bdc1210296239c071817b0ce609a42e388e284d3039c0bd85e50d2e19cc09094c100aa129c07188970296239c471938d03ee09a418a93cc84d349749db83f082f7039c090814b11ce0154253849b112e038c28086670cd636542cb815f012e170c988817b13f209a4a2f84351dda0a8460f839b152a0aec039908b02ea222c04883290686094c1c883971e762bbc3b98858857710d40af84ab00f217ac70d82bb0a3909a607180e70cce3654090925d28bd05ee02a80e301ce199c6ca814b0b86025c04a866b02be165c09088e70936225c28086330a3a014454b945f045e4a3421a92ad1dd9048602a80e7094e038c0a588e70242516442388450ce235e40be91388243015407384ab0936225c0a588e701c6140489281210ce61a5c93d85f10a2609a41f8850911c610d422f839d02f6241a1ceca9700a909a6892814b11ce0154134845f215e4c44998812327023eb2134d1252a0237ac091412181c6449402a80e70936225c0a588e70a02199c3358d950b2e57140be81770b864c44998812128be10d40bd8af316ae2af458593a11b5105ee6d98b97281a2a543b9943310b21d1c5778bd106c24a3a090c63307e21474064805126ca04845798b0b06924f5a090d28d2559047e44289fc81cf05ec090927b05a21a4c34b8673023e039c071814b11ce218402a84e9112e0a641ce88e3107e21144fe82690c3e35c2134c269073639548bb8a1b153a29845b98b2316b22bd45be8d25076610e4aad86b9198a3df21cec11f024219cc0bd814b11ce171a1cdce5522ee40fa14cc14b11ce038c1f04269a9722e3a0bdc0550c66048434986970ce6047c07380e3112e052c28088e702f63c2413489fd08ca238c41f88791b063af2134c5c3062a147a0bdc0550c660484339811f112e052c28088e702f63af402888790a3d05ee02a81210ce6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd441d28d5306fa12d40354047862a0514049809700aa00448798855086a118c19082b5276e46346078615096a135c3228b4502be2c4c5a18afd164e52841a887911a560fac27b8ae5008e1c841e48acb20f61edc6d24315801a0bee0088b3a828b015422f82fb120601544628144801b00440068b4685531c9c912400d80aa0c9c2fc8011001a191c59f8b4916260c54423925518922bf4a0b840705520cee1d2916c864f015422f82fb062b003448142fb908e238a17cc6bd21910bb65a48b1315fa101c1a889e129990b660088b44859b0e348c48394851b0154471400d91ce00320bdc395071a0efc6cc811c823f54ac7d9400d80222d1c0068b9902f62c4c02a8147167e047c35c8a7d05fa290435e893112362d044fd85f9012e0224428925515fa5204a0b83a5146651247d98a5f0096120c67684e7164e01448448f55263d05ee17e8011001a217c4738088828b2fa46448bc681132d045a18b45101a2d1c5cc8b3f148229f40a28d870fb2409c10c808924f9047e08f800d00222d1c02a88e716821dcc5898b3f0bf20bf45a2817b24aa21441468144823f003400888e710be0bf45a38b410ee617e45a2811f02890aee78990671216100c23d42b78806242a15ac01d053a1db2157d263118e549214ec4971fe9003602a90f308c60c74190843511ce21545ea88b300220bf43238b4713f629f45208b3f16262d1457e8351074a0a74056800d0d7a1ae45d1837d1eae50da006c3a506a2290453e89fb0f0a0df4157800d096a17fc65793e311250abe3eb87d90f9e2d0a14ec5f910aa43cc190876d17aa024c04b80111fea125c27085cf113a09a202ac6ed0dd60154008953e85333e6c60a955884bf1e8c28c4143807236c202ac05502860044314829911ca217c5898b4915960a7412f903515c90a7600881430c5201544758b4505322b2c42f8b1311ca2d242038a4715f90a663d08fc88287050c14c89030c8e004435786e700aa217ca9e82a908c6218417e86ed13f629f45208b3f16762d045a48b13080e1dcc14e84c5098612fc6b18c37216619cc33f87d70e2e560c50e80ad055e2b949628acb076e3ccc03742af880e0d2c1d7836717de0b8c17d429d80221b9c59d84630d5e180c446829c85531ecc150cb3b16922c4c57e8407282e0e941a88e1f05b20f8c1f28eb9040a3dcc4b7417b96762d145cc817b16250a66473805510be00440a1953d167e2d145a08b9905310a76305915b0ea90a6600886af05fa1b9c59d885f1626227414c8a7d13f62b941d78401069632f41b38f351efe086469f4299967629f44fd86af2022180c40b888d0eaa26bcaae417b948229f44fd8afd282e0e941a88eb906fa091407e80ff1a7e404430188170bb63eca0a1c01102862d1c02a88e710a2217c37586e700222d24589840711721f5ca3487cf02f64b6418d91e509c1050e0a18902852342cc5894143828200445a2801100aa0a4442f8b1302f612d40a142918ede1e4c7e48aca82f721446578f2b046a2bf4a0b83a51d71050e008805510be2c4c3738b3b167e290453e89fb116621443578647028618dc3b287cf04c61f5c0068afc82871abc00886e71676182c076805528ee2cfc42f938700222c4c3738b3b148229f44fd88b30dd61abc3238afd282e0e9475c8235195e00343eb8717113a13843d18268801b180c2ed888d0c161d0c0068643131e050c251405580aa23ac3738011167605ec008829d0d5e191c14889fb14fa290459f8b4326e22d045898b49080e358c85987e50fc632c415088930c060d641ab82988543252444885dd19d60abca49429d80222d1c008805511ce05ec323845f053729f45a1937116822d243b988768533130c48242978ee61e2c597429191ce0152143cb1328a22d220bdc01100aa0a1c473817b0a02327c4798c75108e117c0bf8c6b07ee0c4c8c385c9111645f42b5902482f70154473801118ea1b9c02a817b04c610841439387077e211c8fc8f2a82f7004435786e700aa05ec22f88e7168e27ec53e8a41167e2cec5a18b2715962d2457e872915921f7445c87451ac60ffc170821722e63fa41fb900900da057c6758f7f01fa0d5405f42878022274402a4269968e2c4c5728f4f159505ee3ce94de80ab004402a81ab0c522c4c44c817a84bf0f0495b417b82f62b92118c259243905ee5258acb0f42537a0a5c5dd11220e944dc922a828b2cfc5a18b4516821f646c38cdf101a2f047db8d1710da344c4c7833512b901569b78054801b0e941a8843701fa0dec689800c828734d47d88cf30d0e0cd47c4405580aa05060088b4682472cfc59d8ae517320a34589405580221b9c02a86af024504a619494fc82470bf45a28ae5023f2d0ca3f810994822cfc59d8b410fb235246c38cdf101a086404440e781da1812043c785168901560088b450022021c02a40c58f461daa043c85516862b9481385cf1595015600886e700aa021ca9e80e70189021e00886af010e19cc59f870501c752845a2408781c6237c04340e38dce537c02b86ed10aa0154008863f0eca3bac11a8263003a36e409183cd26ee038a043c6eb0dce1bb43ad885500aa00442ea87b104b2047c043876d09c2542c24b957b067619bc03c819b021104865a187d91689047e3d8825910aa11ac8478109064e0bb416641098f6218fc14d829d256e) (q (ReplayFast.packedGroup 6 0xbb6473811f00220bb219dc59b17510bb65ca8b4316822d1440682ec823f0424044905709be214c60783890112015408484df181e025400693ad023e046c106c8c3179904f6adb8afc823f137c3098c0f10a6239c04a810b0c5608343d887628213022400680550586047c084813d08ca12da0a2c0110c8a4d8a09ec1090112015400682c3023e12dcac48435028904260448055001a0b0c27380891bd6202c02a833b11ce00341618011172a042408c8c0f096a13ea084c11f00aa0044044800d02120b0c09e8c21021e2274589941707a104f619d811f00aa239c5ca80891bd6202c0068109058612d409e8503113a13f2281c10f217d13f627e8c67297e4dca27ecc67163504f619d811f0112015400682c3118604f227dcc6716810cee02a800d0112047c16184e72641047e0448055001a0b0c0e780110676047c63a43c186e64b4a0e7c1d3039e0a0c607433b801a02246f5805511ce216c405811f058600445a2833b276e303c26b8b270f220bb219dc4dd18420734461866a858700547444109aa8a1ffc15f842723422efc0848ded133d047e044800d00aa35e41e08e88821311849c28019133d022616180112a7a0b0c0448055023e042448182a18a8a213c52b867102ea3a5a084c055001a02241508011023e042425b42a18c8e004404487b30586047c59f8b4905422c4c57e9417080e0cea27ac20f04c9047e044811f109e01542a28fde87a32cfc5728f4d155d047e0088b3b0022022402a88e7001a047c1468b9505860f444058147167e54fc5a084651ae63b3465d82350ea212d427a8395071a03b408683970c822abcaca8ea489eb230c8db43d180aa003400883d0851b4c8442484651525047e04488e7051a21245ca82c30022212440589fb14fa29045898afd16823b343a884c5023d0a36146800d0586119c273c8c323e90f5e1b9845d227a39b46d542c387ae02241618ddf12050b0e27380110585139e1eb8055011212de89788e287e3213c1f843d787ae0222235c89d1f350fc62a28bb72a8a231c15f87d087af003402a801107ae213c161953f115a05f4a47808d2aae2f321ebc055001a004428988e32a7e15145db8671118e55c21e7cb8517161de49ba439d924a32c448683cf01fa413a044c08902810a6e2329309002a568a091c8e308ca56745db40898112048c0088c748247048c1b98089001a0154892845d120621141ce4123802202240918c74808f2c4ca0b80468247004459d812301120a6a1e0ccfd02fa007c8c6429b8022015459f8afd00222d245a18b410c8e0a6ca668da70ee60b0c0cc83c0824700440448c7500222cec091808900aa20fc471843500222cfc5a48b4315fa0b0c1d28e1f0782369c3c6878b0ce62b2c5938bcd0a82095494143c18af200445a18b49148229f44fd8647299a1f746d387291cea1064339867f179a15044858065196207f44d08ceb1f460be45ee90330f85097e051886a8247240c044c1410782004412f808910c2227409143d191c60426232953e811300445a1825f01120154892889d07a2202c3bc901f00222b9408487d92a650f460088b40811302241e0c01105f7239c5a2408980222d0c17d801104be21845ca8b4115fa022440682471ae5097e4738011168a050412f83af0022557212fc0110782097c02a800d07ae54fc0d7846511c6202c1e88b12834f04340d343e18fb2345a1e8ca7d14822cfc5a183d10f0a337c21c8cfb0f1e3ca424385af0b6e2a821ebc01104be015442988e3086a2c4c1e8c9fb14822cfc59d8b431b0e55741a594cf08023d343ba8d2b06ce24e47c243cf925a241407e80988783239c0088b4500222d1c12f889d00222e5c6dc948914822cfc59d8b131686505c57e8ae52892533c1be8d8708021dd407e8ee506cd097e02a800d04be0dcc892845d10a60e7660c8daa84bf004400688e704be10d423083c107390f3615887c287832d1ca9f8b43168a2bf46c3889d15ca4d6c8af823525050ad600a82b4873b2274473801104be118421a800d07390836106809104aa1db42cb8ba8841b0044ae5820d19310e765a389fb14fa290459f8b3b2a7e2d0c5a28afd164e2b942bc87d919be533ca8d84a12216419a1abc3151ad62e2218ac7890f0a2b6212fc31500aa238c4298d7911ce003460c8853101653e45f38019002e30cc4e780210fb2337c6eb878510d6126caac85a504bd0c5602a88e31016239c0088315064f0c9c5c4878b16650c9e3c2878716690c565a282ed968652843c742b593aa006400b954b139e353c010400d8022003431480550356024c42a90f308c62294ad8400d801a05020a2c01116922c4c0a28afc853b27fc5408b59162a2bfc7e88b54828b0d442038f3e808f27ec53e8b4916262d0c57e840706a20e9470f88b90fc61f941f287cb06f900360088055001a05140238b3b053a211c6f582af886a4954176429d9206011e02a814511ce011c428829d0126025c4608cc0853b0a7442888e3063a0abc9c1429d81263804047404785b2011c035c0111685011e04b809300aa051418a804708c649546c291ff1fea14844058cfa808f00445a28145062a01540238093012e01ac5b68b1d25262c1c1a8843706fa03b46078615053a138c3158ab91e9a34f2035c145062a011c035429d803a0a72035c01116822c4ca0b8b9915fa) (ReplayFast.packedGroup 6 0x504035815d023e011c084800d11de030c11487db216603a458d40c38186003447788b30dae04fc16181cf039a37ac627880b0e3204eca58410982ba003436b8047018605f4161817f024604242cb94b10ce6047c47781a88247003436b812282bb0034477811f02ba08446df939a84bf006400a8017139d084608f815d042200344778229963e101c9cd4211823e057400887db0521082e8dd8dc510d505ee3ed9067125a204c966886f0f22028a0aec06b023e05ec00688ef02ba2d440748b5482bb047c008800d0df623bc0ae857902f627ec5a08b4517321f6c4068c7b04bd05ee0088b4302ba05ec08f41a991664db20c0c0a31b4905ee429800d0dae238c21a912511de1bec008864713f629f45a28afd0fb60e9445f8fff1af63e2c2ae8cde82bb00344778011008e1b5c0ae885b0a2654fa0aec047023e346c00688ef002a006400b89cf00421f6c45c83ff1526202c46e815d07e9048e892859b0b3e5254a58411f801a23a40bd40e98fb6003436b8d7b23624052023c00d11de23a40238b83171e2e243ed92fd001a23a40238b8f11de2e2408f8b828187003436b866b050603a2023c0c3001a23a447780930dae011c231925510160c8c8ff812302763fd2091c00d11de23a402386d724aa0c7c83683ff273605ea023c00d11d2048c0088647008d05ee0088b488247030c00688e911de024c36b845f17aa54046f5880b021212d40918b8116ee1de46d987508247003447788e90dae2f5404980c308be540408484b51bd6202c0918b790e5e2e543a84123801a23bc47486d717aa024c061845f2a02042425a811f170a2df49958b8a8213003436b8c0f219e184a061c00d11d223bc08480c3024600445a482d916861f6c7414123801a1b5c92a832308c6024c04b817a8187003436b810924aa0c7c4058463018623a447783fd276a048c5c18b7b171e2e2456c87db0ef9048e0088b4900222d0c5a08b99168a4de45654109801a23a4477810917062e3c5c487db25fa04245c1800d11de2e24474811f171d04260618011001a23a447786fb0246042414e4123801a23a4477812316aa2d4c08f8b588247003447480c3002223bc37d8108823f003436b8d7b1c4619cc1ff8be8821327ec5a48b4316822e645a287db18f6203443592470145030e008800d11d21b5c5ea8855055e43ca02ac9fb14fa2c4c57e8fd11689003e5d98ae0801b003c02a80110c520424424932111d6030c0d5800d0246424480e811f0cd618540c088af0ec9047e008800f0356003402a862902124c8442480c311d6048c848811f0f3e1d943358181a35255bc62b87ce82470a342a28e4f1e3e3e9a08fc011001e01543148109109206ac99088e1023e1384900411f802206ac9d686288213047c46e81230186003c4758109002206ac31480551ea63d8c0d48180838b382c0ab41a9812a06a49db9219231906a63cf84d11d3618f20c0c00f11d6015400880c31ec63d4c0918109012a06ac3148181276e46340e288991152229c7058157050d06063cf84d1114e14520a3c49709c105163d08e9a8247004400788eb01864e2408f880b024504ee290955482472d14071813b164d047e007810900aa238c2328095002218a49d593ae8213004400781ab001a042423388dd11d6030c31480551ea6326408f86730cce048c70a9092823f030c00788eb002206ac08f413b8f0e21aa091c801002206ac33586670276024429b817500f2048c44c842d0289048e00881ab0c521e840914145868e0b3a09dc0151a2a152a08fd4b31691042600780110c52003402a88e311d6202c42982b5002a006400b879f22c9030e472800f801e0502044c17d2319003e0078055011204248348deb0276047c48182a1027e051c21a8011012a00347a9820b181e496c97b8111070a14dc2c781450a32014c061866b0ce646a421886ad100e06a4445829306e20e6a061c05302be030c79681812116222c1498371041b3124776420ba0d237ac48182a1027e025400884d30b2e05147fa86670ce2233400d91a90862030c0ba88a103ee09341df837102a60a1488b413f812a137c970853724b504ee02a80890212003c106411b9692357c5a2400f823e042402a800f224a2114481400f823e04240448011001e213c2a28c35227a55e45f2817702fe0fcc0488e3f177d003e04480550276184c607800f0022047c7a98109012a22845d582690036046c0a4813f1b662d245a18b410ee61f74a6692c70e8904ee0078011023e0424044800d00aa12d42cf859709b216446f589030cce19c409d91a902ee0fcc13486ad0aea222c1a188a1044e084411a8dc11681003e0088089023e01547a98109012a003482b84df10a632646078613120609a400d92eb0416046c3b188a1029204fc114837107de003a134c00d00aa00440488bcd23520b2c9f2857123410836834925d1bd5047e084808900aa239c008811f0a8a2ee41f8925b0ce62f1c44e84b509a6137c1688b95167e0bec0718b2704d21c3427b922d04de261208fc0110212022402a88e7023e083417690691bd610d45d485210b2e303c088889d15762d0c922937285db0154106810906764492106c1090112015404a800d041a41a42338dea841b047c08480950112015417684e709a6083493044e780221914ad542ed82120224176862b2081))) (q (q (ReplayFast.packedGroup 6 0x6400a80172ae90b0e0068019002e005463495748277006400a80171356171ca7c800d150e1d3401f9559008a26744c38035215e0e9c11f8eb90896112409d92cf18462fcc4eb89d518d2552c3578c0d081e45c209dc3a7047e3ae4224844b06a22fe4a908524818708fc1d387810ea6223c1bf837b037e1cc43ab8ff906f203dc07e8d3f120a40647ed403f8276030c973800d150e09bc2e394f90032005c00a82c31da611ac2a0803f074a15c22a0c0c30bea4b9a01fc0c325ce003454390af002e006400a8a1d05863b4c2e394f90a8237fc4ea8c23259e17644c388b9083204ec70f899d116e19ec4928959216626ac6d5846b04de011401f889306a628ac11185e70ee61e2c3a480e91536552c24d82768a8304ec2e394f905863b4c06192e7001a2a1c70f8015002e0064235826f008a26744c3803514fe1fc48d287dd0fce2494658890b04be25dc657854115361c9c2a58407116a26ac6d585eb06a63aca2f5c727138225641118f150e8e224c1aa8905090a121c3aa87510cae091c2c588308a9711ec19c90a1060a1d4a235c99d130e00d41d7802319aa329420b8bb11c3e19ec1b29161124a109610c8f1511250b0e00b8019002a434209dc019002e005450e84251da6030c973813b259e003400b8019002a01148578c231812275463482c3137a1abc692442581864b9c09d92cf002e006400a8045215e23a44ea8a1d18122fcc16189bd2a961abc0f48c390a9504ee00c8017002a04ec502846b01864b9c00b8019002a10944d58dab087e110406192e70032005c00a8023001a2a1c2ec8605153617ac449460581864b9c6d58019002e005401185c729f20ebc0068a870bb226744c3803511261cc43998bf91746242407e874e884b10d48578a7f072a476209dc0c325ce003454385d904de006400b8015084a473c09d8023112617d62f587271535109606192e7001a10d400c8017002a36ac21f84410bea1094652956b11de31a2212c017002a3e6c312818300e6109470145f58b8e53e406192e71b560e940068a87002e006400a8045133a00d453f8caf15362fe44968015002e006406192e7001a2a1c2f989ed1f3517ce4ce8987194a008c20b8bb10cfa19ec1b282e31961030e00c8017002a42bc53f85ff018517964d685610d05030e00b8019002a23540618a110041030e00c8017002a00d44c3899d0b8e53e42f28ed30be2233c13780c3027611ba2f8c3af1f79030e2e394f90bca3b4c46a85f5153620ac62288d70be6006400b8015133a261c01a863522de0e942f889ab06a2101c951845508fa0f944dd863d018517c62e394f90032005c00a899d130e00d42f28ed30c6a45bc1d28fbd1f36235c357860504be17cc4ea92090be230eca7789a88c7b2f2c07b889106aa0d4c69f86088be3235c35785f08c6b17947698019002e00544ce8987006a42bc53f8393072e0ef47de8f9a8c0b1814883914901d217d454d46058032005c00a90af14fe17fe21a844329d917968578019002e29fc00a85ff1432336c00b801500321814010804514fe363c3b685e48c0b17cc47a89d48bff17cc4ea85ff153635a447a80e88bff2a4c2218d8e8beb005c00c8015008a29fc3ce8d8f0ecd17ce2f98019002e00548578a7f18fe235c66d8a188be71abc35d85f185864b3a2f7c5cd0f4e14722f5c017003200540228a7f195e1ca412f45e78b8e53e400b8019002a011453f876f0ef21da454d45e5989a2a6a2eac1652a71173e1bf838106aa0d4cacc45c7912e54fa2cfc6c518fd15d607081f302a915c609d8a188a97239c07445418032005c00a87850c6a03a229bc073057e498a28dc6231895145e34e8df48217043c08584af0081144e30881d52b8d144618c95c703aa185a287d2510ed114367a28f5b021e4b72284c52b10421ef227ec78d233d13ee16c800d059d0ade20282b689cf3c6441b92430f9910c694290ae885b2c0c55a944916310fc67508b9287df2d3c5ac867716990f5e7078d5a873731fc57f4385969600341a3cde116750cee7a5923f28a90bb69fb8b2285b73a8c58642d99d162e4a167cb670fba2d8215acafd1bfa0e02157c44316010a868598b24853f48fc75c41ed821a07b406f8152853b41f477a83f685332c7c5138b1a852b1fa46984293897212f45d241e58cf20792146c485098d09c65f6886d1a260b6c13892da850f414c5a442859e0e0e441c786df0db62a0a139c6db256509a64828415196108a639b8892842357142a541cf98ae3da20d4c1d5030f1bcc00686f680b7003402d415d844e094c152413f87660d3c4ee411fa33e086442b87291b4e338c920835f083e224c4928f151f15015630a810f0585011e2ec90ca802306d40d9837c801b00344768047002204fc02a8b21001a23a408f8b8e827f004400688e9027e2c845c788ef080e379c5c4414187462af209fc011008e217c139411f827e42ca008c047023e004209fc7d71ca1047e00688e90dae4cf442788ef053d01562a2884f001a1b5c5f294ef0ce255fc14a4011802200344778055168903a600c93a880ab0034023805511d203a40088b13238a047a09dd0af14fe0a62091c85124a904269908463051903a600686d710be0f5a02ac011001a011c47488ef01d22d24008805481d3004442f95892a7d030e0d881871edd01ae21a837a808f) (ReplayFast.packedGroup 6 0x2a5a139c62304e518b61d380c324da1e0c07f888d111e42347b38e3112610f2e0c881990e0d0a16088828485070204041882e83ef0e3c0ad81591ee203840fb423199022dba106c1d717b107164c4898f12be24b4482806517d61adc2f08fcc82bf079c385414588862bda075c8970c521e840a2823118c2003407586290f42071414d8899112a0034800815f0419071639883cb0c521e8400680950c5a18ec47b81f10db22264ae78283039a0712316c00d0e6218b40758895001a2d2c73c8c492691083619d820c828b202c0a2462d8c5a043c4ef41458c52051400680eb0e411cc644a88990e62003407588f71d251cc600680eb0b2b2d2c58985951b111c865a5833b11a91c7626e87628e33213c428829a8e2b09545fe452b8a564a5a18ec31d1e56051c6e64703a6ce2d2a37bc43d162d1bce61d8ae6818f031c0354113964a0d2c57b4041822601022d0c5a1053d19a619b886115c61e5433446f194ea28e404246ed8b060ac44b8899b010a1b2c3e246eb8fba2b52373c84522491b8e3998893040e1d52134c013006609a41b6450f8a1e1d8a370cae71d8a1aec36bc00d15ed006600c86128d7b0d0c44540d981b201aa355c6e10d551ab62d081868d571b8c14d46a78b3a075414d46a584b61e74735469f87864bfa34ec92d0d2725d445840d1826a04dc05780d08cdb20ec41e829a8ccb07240e383948cc71dc440b954110d51986393872d0495008e04a8022893f242424f890a8c7f212c729463d8c0618243588d568c6b116488f4605866e1e2413d42718ee251b43f582708c0310d46ec45ff902a43ba2bdd4f70e0a05a42bd897e88bf118422f829a8bfb1bc414d45f595e22a9c57586a515c5036e06d806a8be7382c14e45efa1be22e445d95170fe64a7a2f5c2c707f5113e415844f11a9171692187d08ad71cc478244e789a2129c28a44e189ba0a8630986db053f185c289861283df0a6c13294ea83370c64ae340458ad6490c02241159096213414d40918c36185426b8644811f1e145b1408d83ae36d2035c08d0122023c14d40458f8e1d8a021c5e7161e1e7441b8b9100861fdc3e787cd1972410c3b195c5046a095424b80450536045403b8c5702f2231444e8af706920e9403583f6822b1e7402187f7106e1f3c3e690430ec6095465c95c50536045411a85e7161e2e441d280790a6e36f45924115892e011403a807302da490c62b869b1196390c3354043808623f2072c8370ff2222c2b287cc80871e7441b804301ca1fe42e5888a81cb2e4447a804317261e7465c819b0fae35d42f38b0f11ea0e943ce9043046a010c65c825503361f5c14f8b250ff638fc41b876303de0a6c23784db008a05cc08a80e483df17ac0f782550faa0b240b780e4833720dc445871d0e2a171414d828f09cd03965c988b917620ffc57b81ad01ca2d2a08acb93034a066c1fb82a080872224440833f068220dc2f78079008638e414d4043906e1e743b28341106e17bc99c8b6900f20cfc2f38b0f0f3a095414587cd0ace14f43b18043012a138481081150c2a18745a544e1896a2d6c27085d90a3e18e484086088bdf0d043ce883700ea17bc3e685eb1e3117be19f829b1c9e01d43ce84e68bd748e492145e784b61e7482145c79086210414d4587a042186a2b8cadf158608fc6e0456d89aa3a522a5c78d174624dc48589cb0fe2437c41788b70a8315646d245258cda4e92235c79d04c9112e0f486770e0d112637786f109ae031414d425184a22022207c3bf1ded102673885fd1dd10de631c80510bdd0b3610c800700260d940ca8ed48587014478381111a5a072c798425f807200ec5388a34807f234c18888d6806b119414d4023812e11ba010d0d70ea50066758856c802f1f9c6ff401580462a6c00c803525ce005400b80452496202c16180210bce29fc657825f007e4c5caac417b99c6369c0cc87d91bae20440bd429b807e556400b8019002a01140118a9b14fe00d49738caf04be0b0c01087d90536375a161c03525ce008c54d883f152500d600a8a7f002e00648578023153600d414dc80b152500d62ff88d48047006400b8015215e29fc14d8a1919b6008c97385c729f200fcaac83b70032005c00a8035133a261c50e889f1f363ef4887429b8b8e53e401f9559076e1e0401192e7002e006400a8045133a261c01a90af047e110c1c583812152223c1aa8c7f042a23543aa86af0c02070441592cf1746186448484b92a96187c50e421598e220a42c387568277223c1a6834f121a34e4498882b0ea503a63179084804742bc0068a870032005c00a80230bb24b3c50e8c2313aa01145f9874d13ae1abc60489bd2a96477c69280e918d2449a011c019002e00540118ed302762872011c019002e0054393889d1f36008c449413b8276105c9e5413b807e55642e394f9027636ac0068a870032005c00a899d130e00d485788bb117219ec634867d184623bc967802117f2030c3f78ef9103241d4658413b8b8e53e40068a87007e556400c8017002a26744c38035215e29fc4d5813b14320b0c61192cf0bb22fe41bc867b0cfa0edc2038215059a10d414d847b08fa46f41df832b196226f40ee892c842b006400a80171356101c2e394f9007e55641db800d150e26744c380351f363db401185f308120854773889312be1cc476b82b286f3)) (q (ReplayFast.packedGroup 6 0x17bc1d8839f158e179c57c45ef862620dc53a889b164619f44f9867b113e2b848328cb1124a19dc58c852516420974588878b147216843ce85e720862be46dc823504aa0dfc2f782191e2a224c84f80ad01fa1c7458a45ef94420da445a80af213e1d122d0c6730a4a2c8412e8b110f16227c570889b164627cc51c8ac722ba43f42d088b506da0d9405990f48b43149459089f31472428c790888f213e126c1b4813f01923544555431391362c8c44f882115c10976274825d06262c6c3d1879b1626226c44f88bf16450c4e18985a1158e17bc0078b248bdf09743d393c3101116861ae852504ba1d3402d8b1716420ec42d0837303be1bec2f788ef164a411444086f18d9646aa2f7c25d0a4a09bc3a687ac8b4309742928b2107621dbc57c835d1b722f2411f826f22ba494a12ec25d062721dc570425d901214941ae85a116362c8412e83130df6213c9ef8861164a2c544f98a7514723d94a8b94b7075e217445d85ef0de224dc440897b1366437c34190651c21213e12e8b15001a2c5c2ec83130b422c6c393887715c244a445e8b2311de2c7c8c888018e4e224c620835f11710c4e12e8b150b422c6c0ef837306262c940068b170bb21c9c400889286272c6464181de84bb22ac2928b210b422c6c0078b2504ba077c58c8cc9163a32a458b837306762214645880b1052205458f88c1113a1fdc5708db90f9e45148af8ccd27fa28dc11a80ed158e094430a8313109d23062928b2113e629d451c8b231402387c717886e84bb003c592862304ba0dcc4428e790d5e18540769269100321dc6dc425d95f2188c2d0800f10022c7c2d08b1b001e2c942928b2113e629d451c825d0d5e1b4c63888d7162e111c589889b113e2c8ca5b85ee84bb188c2d08b1b001e2c942928b211dc6184c30a84b5099e046408b924904ba1dcc66c8b1d293a19b41098cc10fae2fb2400cb251636218440a88d30d5e0a6614c8612801f20044778b1f11d22c8c589889f001d20060068b171632200459186771626227ca5c48858a4a0e9459045a1910a22ac62d84d70b422eba455c61f162522164558884917f2b84832852516422c7c3c28ac722ba438445f48ab96260dcc44d889f16462b84a5b8bb3163e338c5d88b1d0fae410c78c88370f9a1f3c11a8c57115601dc0069242910b2c5457c81df1626226c44f8b2315c2208444f8ae10a4a2c841d7889b164652dc4778b25110a179c9fb48bf93e629d48c88f871172376c0cc900a917b23a40ef48af8d5e3672456c44103ba11fa3cac7951b490d8e1da8049066e07a409b91c11476476c1b188b5011522ae57c833b22bd229e50086bb2012217449648a58b160c144964889849a1f1c12b9020910b2b84563915d110a52dc404488590ba1e344f98a7514720d941b6906f1122428c3a3855f1626226c59185f1194a41942228197196230fc49648818f0209bc5708a751472457439395071a921d1c496855f135a27cc53a8a391626226c5918417194a17bc1b681970d0521ee987886e8d27064c3494877913e2c4a43ad2d704b61e746c9486fa1be545c491485f8fd6104c110906f177521762238dce90b72074aa1482197662c7a307c017163d077e0ef85e99642149644b8b1283bf202458c8af913e629d451c8b13113e2b8441d86730cee19fc3408b17001a2c9441083b320ca242c65889251232264c4c6860f0a4a2c5435d8c5d007e216c04181df01ea3e4c8e5870b0c16176c67584ef0bd208640278f8f0991216e5d1883d83d2314a307c00d164a27cc53a8a391835149644f8125001a2c94292883d2886098c42c8d9d0cce19ac7fb8a850bee183c3b6880b109a27a458e48598d5e18446a1483d907a1b94427c6e9249120f6333866b107a4fa492484df1c2a045c30d483d8232186c40284dd28c9149653a89f315c2003458c9065121625dc5928a391636545c41e86670a4a213c92481af01522e8a427c00d164a29d451c85790a8a2e8c58e86c11be1149658d872711662b840068b1920ca025c049884f072a149413790728a4b19ac73f8073001a149411991b7293a045a427cb1b0e4e2b8412e8257158e149485187d7223120f653a89f3121600345928a390d5e235c63891c690432be458c8b13101220ec33b8b17001a2c9455588210d0219fc44f8ae113e629d451c841711721fcc2f8890b007e234c21a844712862e8c638858916363e0458a81111e121884a2193c090772c4c44f8ae1194a2022410c6af0d763c2458a48099646200644d8b1285870f0c31582c2853312d414c47cb92ca092a0b6cf570e8a1d0c10c849e808301040b680c68ba317442c886db0c251f1e3138f0684e32dcc2db8b8a80c7018c138414b8bb6052a331c7270cc5008639380208f5307445ed478f8f0a1e3a284c72f0a111e864248a96896705e42594183801a49d206ec8490f9901ae06e806a82e705cc035416d82da01aa0bcc17900d5045e08b806a81a7034c03540d781ae01aa06ac0d500d505fe0bf806a815b02b4035401d803a060a00dc01b0305047600d811c8f3f2b6c95f8b368f132e2c56d8c7d166d1e1ea03925f1bf11df604b8093030e048a3bacb6716e61ac45ac477191a63a349e9476b90ba2e4a3adc14515bd1d3e5b981e9157d1cde6538b2a8e632d24a278b128e433f2431d417582ea01aa31dc29b1096) (ReplayFast.packedGroup 6 0xbc607681111e161c8a13cc03f117d071e0e38e730b8e09e443d82f111561b7c08c861a838f22cc739883f05b2171c13c887b0232202c0e342f1916639cc41f82d90b8e09e443d8119101637bc1678c21038f1d840e34279916639cc41f82d90b8e202c3ee8cf911aa43bc46988ab086a0b3c35788f3284903a6739884f01d209de420856c81d3213c07488b31ce613443cd8763107e0b6440583c510f609dc3918cf91156173431c84e72b1509de4598e7309a21e6c3b1883f05b20f1443d88431016571c18b812521de014c1678cf911a622ac35782771b2a221c13c40e99ce6213c3cd80e905e2171c3d2829a85e309e4739879b1a0a116c2594279835e0f1443d88b3062e20ec3758e7304f20b6441f8e9484f345dc2b088b511660bb4746843d0d9a387c106c47b065622fa074c84f01d222cc18b86eb1ce61e6c3eb84b5119a09e42e688f728a608341df95bb078e20141ca82630ec20054445834305ce0bc41ef817907f10f7e20b87dd1e462c721e3ce730c7217343cd87d707be116c1e343df8b8e48dc14d43c783e2075ca8c8724841b39cc25a82790c721734074879b071e0e441308a83041a07c422d872502ae19cc06a94b884f303a41e2887b062e1bac739879b115609e444c83c72b760e3c0758bd908b6149213cc8ab024a0dcc4599453005a0b3c00682d9117a31746b1860b0c0610d401c80bb04f206fc08085db071e250c1df893b121256ec06783de919b12d442783c510f622cc18b86eb119a22ac4839453005a30a4167800d05b222f46b1860b0c0651fc01c80bb111a176c3f987f10f1a01b403291dd0e8d241e44b958a919b23343578e73096a03a41e2887b116623bc16c88d70c0610d42ec8395059e098c36c8014919b39cc2e6831701d20f1443d88b310761e6c3eb88f7119a222c477832905b2562c3178907086a455c1c74907987611fc16781db0d161c92466c0e9116639cc405883f0ec20b640e3c7b9072903a61e2887b01d212d426a84d101da22cc30485d9059e182c00686af05b222f473985cd0f3622cc2ec958b059e18bc3458725038e12bca528c1681d30f1418b8e730f36233408680530ec6202c41f887b1ce61e6c48380e92b15241e45982d9117a234a466ce730b8e3a521e2ce730f36135c68283c5023223321e2cc012b150c5e18b930310f50c5e7398505107e22cc16c880b0fae0f140d78317077a56ec1e18723194a158446a88d3086a11143668cb3117e03b466e45058e3e39ca1e2c317078a096c942879b0536171c19f888b2576173447e8187254d0c5e12d92850f36376461681d30536171c18b8a5b018a141444548f382fa41f49fc866a91cb1f7452a8a9116ee2c7422789ba91bb1ba4372829a81d7237407548e18fba2dda075c0eb06ba1bec7eb40eb91663e6407582ce91bb23ac73948cd8b8e1c7408b48cb89ba137c08c84af022d08a61a9822891870f0c46148c78c2e184c087819a8217137426f810a9187044461648c1917a22ac6b18efd11863ce446048c3917a22d4ada856128fe234c34088c1010631444128c3f18a612ec50785dd0c161fcc3c589251f5613cc4a2812b0e82040444f8a6d2b75230601f885d117f1f743f98a3c917b1aec455c7dd16d922163ee87f3152221bc5bb48818d9e475243dc7dd16a5213e3ee8b309077213c41d8ada909f1bac41dc3b7075647aca2947238fba2ae238bc717039a006a38bd4a5039a0072215c61d09be184a189c7050e0e156c52942b9816a3fba147cc711052447212ed51710f5077e6c9838c801f09745888525164227cc53a8a391626226c44f8b2315c21e2c1898b1b03be1bec00793df023e2c743918185083e38fc45d86730cfa2c5c38b914109c6516c215880b0f9e4ce415c92490db20a3a391c525164209745888b130f160c4c58d8727001e2c9444d8b231042227c570906521be077c4f98a7514722494437913b10762be442784b5097212fc58a861d1a96185c555872301da04c409a80cb09da243443bc2190e8d213e2928b211626226c44f8ae1001e2c945918a3914ea27cc1898b1b20ca0974588878b0e4e2084437883b21be24944b1951718ca21dc427834d069e0924486821f093a3e3a43bc52516422c4c44d889f15c2003c5928b2314ea27cc1898b1b20ca0974588878b21be416c0ef86fb00ca269c84e892512360ec41d98fb4909f2c4c1898b1b0e4e1494590889b1646003c592889304ba2c443c58c65113e2b8451c8a7513e64194410886f1076077c37d90df20b601944d3909d124a258ca8b884f016a13cc24e890d296e43c2427c3690026087c124483b873e0d2422a48219052276a404c349073e168620f8e291175077e589831316361c9c2928b2104ba2c443c5889f15c2226c59189f314ea28e458c81df073e0d248b992871c6a32c42d08b25001a2c5c33b94b88b43545c22a80a912590c4e41d852516422c4c44f8ae111362c8c4f98a7514720c4c58b800d164a168437d81df0bdf110c2f845a196261494590889b16460c4c58b800d164a0974588878b113e2b844f98a7514722c6408f8b1d075e2ecc2f885a1163e179c19d45a191362c8c44f8ae120ca1494590825d16221e2c4f98a75158e45742d090e11962107c8c9431396260c4c44d8b230cee1494590825d16221e2c44f8ae113e629d451c811f163a)))) (q (q (ReplayFast.packedGroup 6 0x1e2c0e08db30fe2071c07583c505b20034167958b0c3a188445587230cee35f469286b3077207a445d86af0d6e106c34a88bf07f31d541878750878b01f46d981c11166241ca29878b038e551c64787f1104213ec8e184a511760b9420d88bf00f6111c1e288d707f21abcaa887230f8e22aa252c1c701d622d425286812b6a1f743f9862107f21c8a252c8b3120e514c0e0807d0f1636cc0e388210a0a0b3c45a91c309f6551c2fc88ab22621c8c1dc84b329fe26ec12ec4472425071e03e88b3120e514c3c581c11b66323c739886110f612fc2ec85db0bba0b3c006809d2a8e31e43aa82d9061e208442e87f3114e34e443789312a3a106c48d88bb00960ee412e40eb916639cc07581c7094a13ee459890728a601f43c582db074a22440e08db30fe252a44108cc908aa114c70f91a51479071eac580eb116a17e44598e7307be13ec0e384a585b2003416786770111071e0e388b3120e514c03e878b29fe36cc0e09547191e208495184a5087a45b490988e489f713a403e88b3120e514c3c580eb0ce607046d984fb05b2208428282cf272256a2282c7f10cfa192401f88d7088e22fa27dc8b3001a060c1678677115512ce459890728a622d403e878b29fe36cc0e09547191e39cc430882111a6207c46b87f3088e0fe4646825c87bf22cc4839453075e0f7a1fcc1c100fa22cc48394530f1636cc1dc88212a8e323c3f88e7310c22a44485886f2a2e25dc22381dd11ae2e7423f43df913e56ea1edc0d702b10f1e358867711760b941e343cb8dde17f21e3c5d90c0e0f2c3838faf112619640d980b919620f6c98a43c58fca37c48a4905d19b109e603e8db30382551c647888484eb19f471941c180fa2382074c5d9112501f6459807d012b241ca29407d802a22cc03e82d91ce6022647788aa80fb22cc07482db074a52a470f807c80ff0ce423f407d81d252a43f88c4500fe01ec03e88be80ff03a4a5488b305b60e948d287f11ce6218400a8c8f1216269484e8951196226d44a488b301d20b6c63f86af2952311446a88ab074a0224040807f08a60c3c182889106a20d541a991d108f611fc482816901da22d40f5812b01ee21ec368851b0cba213c243878b09f1022645980e905b631fc35794a9188a005445583a50e9a323c3f88e7310c222fc42e913b0382115443d847f23a20d541a980891fd6213a044c03b1962242c4a08905134a092c84e879704ea13dc24284f8802b22cc07482db074a1fc404a8089041a0b64a548c831c5e31fc70f88d5188a21ec35788bf05fa0c3c00a91d109be340a106c8b3001a0b3c087c67701d7329418b4095916603a416d86fb074a45dc075867709f5022645980e905b609e443d83c50e46043c04a8e7305e20b641068c7f059e1abc61084dd01110f1645980e905b609e443d81af074a1fc4739916303d2071c17882d92952314c70f847f11aa0c1445f42f1907e2f3a13cc8b319060b6400682cf0cee1ac42ec91771176196423083ff21a9083635a86771ac63ce410640eb916603a416d81c706a21134455874d08a603aa106c7f11c5e09e2075cc4511ae1fc473988610d8222fc02c87dd01d5071e3ee8b1c81d7295494840e981d621ec459820d05b203a417686eb1076071ca2982f1062f56ec44f958a85e3217446086fb0f2e32947a0856105e2111418b83c522122fc44488dfb19ee475a1e2cca50ac222fc10f8e3a862f15842ec867d187e22fa178cca50ac222cc70f9029188a235441388be838f39cc3cc81c70ec639cc44c82ed01d621ec459820d05b212d447b88bd1fae389429282cf0357225c0d542ed838e1412106c0eb10f6071c73988b3001a0b3c176843508ca118c22e829b0af208341a184b511de00b4455420d8bb222cc375883b041a1b1c3039177036622d423e42ed85da1abc459800d059e03ac43d8e7311de22ac33b8d25194a1c8cadd83bf071e03b489a42ed838e238a075c1c7116603ac17682d911c60dcc97a8d6685db0bc426e80eb078a04641ca825b0dd61d7c402838f062e12d40e380e9115204641ca8235071e0e5c73987d71166514c1e38723081e56ec20b843d09660bb21e3c797009209fc8a384f6878b0c5c07582f109be12d40748e7311663d0c14d8395071a0bf407688cb02220e5c3b787990f3a1c8ca2986eb00924b0427b81351f26156c62883c4862f03ac17884df096a03a473988b3062e3d0c14d8395071a0bf407688cb02220e5c3b787990f3a1c8ca2986eb00924b0427b8c4511ae04d42ad951f078b063c45f431785e2137426f88b311ae1abc18b8089059e1ad41e288aa862f03ac08c839504b61bac1c78397188a06bc106d1771c3e22d42b0820c81d70bc445984df062e0054232845b03ae0f1445580eb11f90f1608c86150c3a562a18bc435038e22cc17e826308c6116416c87651ce61e74459883b1c3e45dc62288b50ac2484c45f40eb9132149407595ba85e3071c1788389062e22ac30d808d086a22cc3b68f2b1e8e4c741678c2705b10c5e30d87110c2d0bc60e382f111560c5c30d8f2b0db61b7c00a4317838e0bc44558d0702321db47959021278e562a178c8b31ce6071c1a1883b0dd603a41b9831705b20bc430d8f2b1acd0d0e3ce825b0ecd0c5e07481c711661bac41d82f10c363cac35788dd1ac600fc77e88d7059e111c33b8f39117d) (q (ReplayFast.packedGroup 6 0x264574808b15ea2b0c8f58af3002a2bb40298aa715be2b944748aeb1466011c57388e706c6187c3d68019096a15c2077c20d19520b6c7af4099802a2bb48f58af315be0e84561800d15ee1d6c3c08adf047e2a9c9fe888f18fe1d541c086af096a03b407b861b15cd022e56191eb15e60054576878115be08fc55383a114de27ac518808b15d2003457b875b041a353410a91c31c3e46f41c080f30a95022e11f8a6f13d6022c57380f70bb2182407a85ce8117022c35783172429022e579808b01e603bc07688b30f0208fc04c837b111e304c3aa409994de27ac5188435028a10fc471880b0eae37dc9ba84b505262bbc30c8ae30c4612da045c781047e0e041bf8435028a223c18b8df91a6d00568f58af3154e2b7c1d08ac314de27ac518827901162bd404c8ae7002a2bdc3ad838b254631fc65486f1188a387c8de86af15d60bc4076837d070222441aa823b124e2e8c4a7890b121205a433d85230cb90bc660e8ae4802b2b7c56183a1154e47ac579827901162bd404c8ae7002a2b841c1806901da308c5724015954e47ac579827901162bd456f8ac307420264573831705e203b400a42f185e22bbc70d932085e32f5456182f1179e0a6c26f861a85e3202c41f83c4802b2bcc57a809915ce0c5c5ea8a6f13d628c41ef8aef002a0df41c08e1f237a223c11a823b25a20a6c0d782f1179e14ac8fb90fe87bf2f544249321179e10d414d8381046a18fa18bc6af0dba112c575409b91de2baa00acaef086a2bd4579809b002a202c41f831715e100565798af511c61b7457580151bfd026e238807b1171026607b85d90c1235bc02380f5013242ec25a86af15d62bdc04d84352642238c4778aef10160f165788337062f1e4c966409ba89203dc53789eb14622f2c1c08e1f237a223c11a823b195e02145d18aef12e2242c29583070fc61f0a045c279154e2b7c0458ae701362bdc3ad8c3a8137026c0f2c8e915d5026e0238ae6811722cc13c91eb15e62a9c56f83a1158629bc4f58a31062e2bc419b8793078a23a457581e9254a110421f843714760d8c04d808b03ca1abc6ce8ae48117022c75591c91b49026e26b879301360b8411a8caf1b0e2bba1b1caa715d607a45788a6f13d62b8c33485f5239219e41b143c5a3d62bcc18b8af115861e4c13c8aa715be0e8457b875b041a32a44058aeb11ae1abc1e28ae30092347c11a87b10ec90f1626b851b13e21db218bc27915be239c57b8ca905b723d45754279a3d62b7c1d08ac315d209e456f8aa701ee003457b820d10161d6c53789eb1462356c1c58381111e22441aa8235061e30fc6e88609174624b425a89090ece1214826876f15c6140457883370e86430414a427995862b7c1d08ae9001a2bdc106880b0eb62a9c5378a3115ce386c13c831715d64a945788f5b05b62b8a18bc6d3189e03b4551837d29f636e216dc04903d2400c09a813708fa3de419580ef01e60654493895684f32b0c8f58af315d2003457b8e1b15ce2b7c1d0820d10161d6c3a68aa714de28c413c87b305b62b8c024879725c60c5c57883c503d2400c09a8f79065603cc65143c595d22b9c405800d15ee2b7c5378a3115d618743698de50f9e53d46dc91ef1c6243642c589ba862f2ba40068af714de27ac5188337254a206c40e8ef9218222b44dd892d07fe32c48f7854f25150b6e7ad862315e24a94575427995ce202c5798ae9001a2bdc3a68adf07422b0c53789eb14622bbc7ae8827104a3d6c57180490f2e235c971951f21ce24dc4dd899703d23c3c09b847d0b625172106c8cf0eb623520e3cb8b21da2e120e0c67d1249057640c94dc821f0c94a014095916601ec04a40f58bb21b1c07a860680ff0f2c9888503053501ee459805905b20034167807b021e22aa03dce731166016447782d880b3228c0e0807d1b6622cc02c876f00b60a3c16786f122aa09e202cc07b109e39cc03f88ab0b9a070403e8db30fae22cc02c883b251a05741478279088e44ec46a847f1016450a0aec07d00b24a34459883b00f6213c739807f115617340e08db30fae106c45d958b0ce619f40c9862f059e1204194888b1016234c3a886af096a199ca2c851480b301fc455805907720574391407f8382470c3f880a9235a553c45f405983821dcc13781c1238601f46d987f11ce62184aa3828f00fe111c0e388bf0e46017c02c841b03c61a7203fc1c12386323c3f88e7310c23c4c70f91a5121622fc4bb913b00fd071e0e3826f041a56ec03e8db303820a3c8e1807b109e1fc473994a9088e03ac45f954f1155083603e8db303820a3caa391c3191e1fc47398861082e3294a7f85f1088e22fc496805f0d25071e0e088b307860f2416d94a92b763324814415d80f6213c73988b3072e0e941d782db2b7603ae028815d0b9a18e4726851f09260354a978158813b1b6c98840898dbe35c203dc08911660b6403e890728a61e2c0e08db3191e551c04e807b088e17c418b409d838222cc483945301120b648e1807d0f1636cc4109547013a17e43f888bf00b2106c45d958b0cfa1a0416788ab13761b4c30e94391e0e0f7c2598722813b022445982d901d601f448394530f1607046d98c8f0fe221ec25f901b11263d9404e86e307f2336442e8d811c4e2e8c05c896b121214cc24e8490811339cc106808881d701f4459890728a6) (ReplayFast.packedGroup 6 0x8547884929842a00dc6364927806e08548334925806e3422491c215006e26ea489c215006e5542488c215006e5472487c215006e4a42486c037042a3b5a485c215006e3ef2484c037213d241e01b821521cd241610a926491ef085401b8ece91e700dc10a91f091db00dc10a8ec291d700dc78a48e5842a00dc84b48e1806e45c246ec03722d101b601b821500d901be10a803700dd233601b8a14805f085401b802e9197085401b90769183085465b48bf842a34fa45ec215006e3b82455c0371ead22a610a80371dbd229e10a8f8a914700dc7554899806e08547644887842a00dc7e04885806e08547c8487b806e2442427c037121d20ee01b89088f5b00dc10a8eee8f4b00dc4864799806e24123c8c037042a2e8a3c7c037042a24c23abc215006e24b2391c037042a24da390c037042a249a042c037042a0212375c215122519a610a892880cb0854032462d842a249229ec2151215149610a8cb0889b085469c43eb842a2e9a03ec07d116d09f610a8037097e18b212fc7a30e41042610a803706a22ed4738844d1dd2114c22a858b1d92021405d80b712e2224c6ea83eb05ae3daa03dc6db0dbe0a6a01ec07b1bfd00ee3c88cf4806f290401b86688073176430440378a7a297412f8039148a00dc532800d0a4900e601b8a650a7a297401d8a4d007a28a41dc8038807b00f45288a410c423c2497a8618807700dc532803d14a2290436e8183085628e408488e914aa298447784071c46296201bc53d14ba1bac51683b7148200ec01b878d04fa087c33446eb948219a429e88cf148200f4528889b14c223ec361cbb105db179c176469d8e4a04e42fb425f946a0e7c12f4039806e00e465f46958db61f1a349c3c313a500f629e8a5d007600f46e04669913e28c229ec8971481149652485d9203511b61a99584863b1eec2368325063906ae3708aea82df0b1c15f817902de14f403c40a191ee225444b8b49112e47ac0508ca50a4a06ac82946298d5e10d4990461987963fc218bc215004a00dc4914215862e085454c448b886a4d3a212c6dd17aa3fc2206c17300f10fa61c6861907290c5e18b8a6f081a0fa454e889b14f9103618b83af14dd0fa620b94fe86d7025445b4317913e29f210ac89714f906ee08c92de831b389c5aa40bd97264ecc594409f813e19f433d8928813f22ec45b841b0fe224a2002c36b000a0dac18b818d042a00a404f840d06962dd460690b111760b8c2b089130e76253c44981bb017a001c10083e8883b126c2fb436b862e06340508b91081a0d7445d949b1f7d06ee20688bb042a548c9bf820103750636858840d117608541a5843d2a464dfc100818d0e76224c0ddc651017b085485882e3081a22ec2b0809f005224a44b88913129e0d2c67182b3017a05ac04081bb084907060148913124a1cec4a7890d1126177c0b540058696027c10a8029081a22ec85885610e76224c171892912e21bec7c581c10ca2001424582b28383085485882e3081a22ec2b08029013e10740e0415382a6055c31c8056842b0d2c206836b1176065c0138dad042a02d481d840d117642c42b0809f127e41944894215869610341b588bb032e42c42b080271b5a028404f8893042a0ecc0658a5d213e561a10ac34b216202543d9840d06d6103445d819721621584013809f069641944898929127e25c410a441d881a22ec858834b083a45fa212d0392a450c5e1a583f1084a18a41d78c05081a22ec7df809f216215845f782e3124a1bec7c5866914b20c5a334c40d117618a41d78fbf013e0d2c60290b10ac22fbc171892912e2388c334840d06960f94a008309207119a685883f10c520ebc5f782e3081a22ec7df834b180a158404f86fb1f1619448bf4629884a028485887e7171114063f38b44891742c43d98094884b23bc1f8441d8ca23c54100940087e30034050809f081a0d2c1f88b6514062d7493c8e35216222ec8328ce30ac2242c494892512ee25c449e83af06ce41cc10a43f1801a028404f840d216222ec8328c0d0ac23ad433e8a4d140e249418bc40d06960ebc65e91610849028605088ed083a42c447587e7062d028620e80a1081a22cc85883f10fce140220ec0a10cd10c5e5b78f9916c502861a58bb1087a32943eb952326fe0aac20e8095062e225c5a086290e4e122c59e409f94fa027c44b8a98813f028404f840d075e1202245c65111251226244848a845b08b41b84669801a141230cc3c313f117f6504829a8beb0e9458745af8b5e1acc38245cf88160aca264c4c91de2128a2d8c72d22f5169e2d7859b90221e3a2b8c729125224944b8890d090e33ec3e1881305610fc61f888bb1725148e088839504c6148c14d4533a98a52d41c745238c4e022228ac0ef0f9d141644b8b4a8a0707a41da81348a0323dc5c644fb8f9e1f4c2cd854889670fd422d84590535129604b80930df1112604b8093030e2f5220ecbb320610f7e2248d9c878b111c0ee92f287432d8c4078b608707227c5a44363a80e2df2070c0e10bed0c5e41b87ce85e3036406342db8f46328213cc6f1125a439c81b423b950a0a7210ac0cf000e522a0a2c6c30d8e24c207bc7a318c103be31b920f111502663b6839510a600d2045d2c1190e4afa023c6770839006635986750b4e1c1200acadf002a022c57a809915d200640778af68033))) (q (q (ReplayFast.packedGroup 6 0x12143a28b4d0bb618bc3198b5d0c7a3f943578ebb0b5a2d8416787d911ce2d8a2d6c5ad16c61f9c2dcc89b16cd16b64f08b651072449465e8b168b4b2cf483289e116ca280c837836d06ca338c45d88b9264e03244488349069a2d84339856116c62c0445385250df61e642d687470b4a12145a686030d5e3aec41c91248b5b27845b2878d0ee62b3c2f38b5e8b4b1d1c87e849b1656187c2fb420b9ece082a19ec83711150a8e02882a3067a095414d80d7020d115e04284568aff15fc581800d16021694584801711362c322d2cb03001a2c044738b0d0cee227c2e9457f91de2c244748b0d1766227c56f457d8e4e31941fc88408703228c38541c5a02a142429681c4848f0bac8e6839483b727ec47541b7848e10fc1bd40118882004423e41b58c46294a095c23f23a100961db8e2111660a1c3c98337004a15042ac812b08f648c423f81b707fe22d420b84070a7a2bf468b8da512a2269440585810b72296489d81dd16962abc5728b13077e4494836845d071a0c6c355412b876e0cdc2ac87930a82009471083811fc641ec68b853d116a254424081b503d604ac4d288cd0afe0c341dd85b882570edc19b87930ab20e0468b88b5090206d42a080251fc614f44a88e2103d6076c9668b430a4a41ec45988d3169616941a38b3b0c06181c2be812b0eae0c3468f45a58b4a10d414386730dba1c94990862316822c9c2d680491fb61d5a2acc41b29590e0618884350f260edc2a08337004a38841c08083037e06d422381c3088212045a58afd116a106420b8da5030214944a08559009213bc557860b15ca103c59d455990160edc19b879311660a1c7798dd313be2cea2a0c7ed0a810096012802905010e061888435167a1e4c459828714ae36943f787db0a4a14f45a1875702ba4a842c5858916822d2c99086dd068e180c59d41b7876e0cdc3c98e2108f648c4860847f116a345c6d285590b0227ec59e81810a4a14f431689c112a22964040913b036606dc0d880110702224401b823f0cbe14b441a4a59866e1e4c0f58a57061e0eea52bc8630b0222e43ab84190a490eee1dd8f2e94a7135c3cd8d0509c2045c30b4a3b874a0d241b38cd5199a396c31680af1fa923c61d2844322d631fa195c32b112f225c5bd432b84de4a344788a570ac20eac10f86731416105c3f9836520de0db4448834d069e1d1c06481970936127c3168b410bee24f43d280cf093a12145978a530c3e2dac5a88e5b1476180c195888491e3296452e821f075641bc8518bb116f623c45be4a5d882e295a52ccb791766295ea188b7c94ab01944d98688912f225c5a04a538c5e087c1d982ee94a31dcc8d28cd717d9293e1a78168949b1bc4822875693ab110c57e48e58d8a1c9c47295072ada472c32b84c313a9051eae28146949302bc1be415b83e204340ad4a45812a22e2081c9430d661adc3c88103209d290697a83ca8713137c1c4861a83f702c40c481688347068c0fd4a3d82f20fda51cc6f1007e1e4251ac25321d128c60f5872112a528b62518746945316e403289a6944b03a45ac44f5863613d2511c45d1d59140e0248502943b225c5a44a19971e2e0c7118b88942b25a43c84a11833e1c5a43dc87b0f95283e5598b1707663312502c3ff04320d9226cc4d91bc5066e6ce84d70dd2066a2e4c7a70b92147a2e1c66912f516fe4a2878e8a3b13541edc5c30a390bbe20b836d20de03243a3849b23f5071640690152b4a3ca443681c519590a9e02883c30b7e01e454f84a7054a094ca9783da854b0a9417782a68b7f12ac2df851e93fb3ac40d481870396056a4fcc8a508fd03ae3d380ea93e3067c31a49ed90361e424f4c2871949278644b8b3c93bf1b7447149dd812e024c0c348418f1e258c124415591220dda083c1f1020e0552289cf5b1b3a30043cd88410a2504de0f483b50a064b2c09b49d7932a1e3a3c4c789157d2756231853093a71bbc98849d1812e211435e49cf88ba4bec62f446392d61e421c3c387018d00d62318034939b2fec2e392030535271e8f78af68c97078449340fb81f61e6216bcb590c3a2dca001c779000620548dd88d2800734343bc89c7189a070c39189a10f22205480a95a5117222dc0cc82d70aa6192c29e80030a5d271e40a886d060233c24dec0bb020526ee8c38a88937315744d749b585c226be0cc88a693571dac9c947e38fca1f8c29249a996e22d5ca5186b1001a2d924cfc65f0cb623ac33c862c933b123c30a437786ee18224cdc7a50f1d1cde39b8b5e930f2b9c2ec8ae892ff1c9c5a8446d8f32149210ac7570a4900de01b846c813f085404f41c1806e08540e04571842a00dc2b845ef806e08542f74145806e08540a24977842a4cfa4aec037042a43e2189c037042a0c4a13cc037042a09e20aec037042a05720e2c037042a0712295c215006e14aa0b6c215006e05b2452c215006e2292437c215006e21ba376c037042a1bb2031c21500c50ade10a82b6852b085414a449f842a00dc24f42cd842a0b32134c215006e09a24abc215006e3dd2149c037042a0a4a2a5c037042a152a061c037042a030a09dc215006e04ea49bc215006e343a2f8c215006e17c208fc215006e047a0bdc037042a05ea49ac21525b5052e10a814a873b00dc10a839c857700dc15d4143842a050a499c03719d524c601b8eda925b) (ReplayFast.packedGroup 6 0x6c404788f516ce0e842f382cf05d9016637d8a0100b10e860478b3d11ea2d9c3cd85cd0df62b3c47787ef16d2280402c883705da1f5c28a42ed9762184202cc9e116ca280c5b0805906d6338c4dc8e74811f06c459e89e116ca2d8c04782ed11360e82252c89f043e2ba2238c0b50c210e8646789e111f50bb603586fb14062da44748b67238a1f9c58b912508ba202c4248d1716c22b3c08f85c483632cf42dc85d316c61ae458089e116ca280c2f7861080d71abc46d81b10b3222145b482ed07422d7c3cd85cd13c212944db8c7f16022cf431784e71d2a1674353829b100a0e541c78cb303a20e1c06b806b07a50e864f08b650d5e25bc4428b69036231c45a6885d074200fc238878105da1b4459e862f113e2ba4341c21f05dd11c639189b3010a25ec2388ae905da1664567896f0da227845b2888516d2218450183bd01d62acc500833920f221ba238c59912de1b444f08b6510c21bec20b83479176437c500868306721562176c96f0da227845b2888516d206c45a686af14062cac63f885d007e3fa41a38ae9082e0bb45af87370efe12fc638888d0bba1d5422690f110810bb64428b6912de2cac1a38ae917621abc2cc8c7f1602283c23882ed159d283e4428b690d5e27845b2859912de06c45a68c7f16020d1c5748b3d17623a3458b88d3007e217445984a5136e2acc3188a0f0af20a6c0e581d103aa0a749784a0f8e9a218439189cb105e1ecc02c4347910a2da435781b1169a2cac63f8b0110ba26dc50792d7159e11c455983bf071e03b4303889f068d11c64f08b650f2e22145b486af0b3225bc36881b1169a31fc3a688d3007e217446b886100923ea43c7872312c6272c779882f08e2338a507cb2b13c22d947f48a0316be1cdc6e9877f097e31c444685dd01da1d5411a844d07260ef4567496fa05e1662442c8ef0b3104a621b81288b332d8c2cc86f98ba62d9a2ccc5990def23a45b44611913e2ba22ccc5990bcb10345b345c5a5ae2ba22ccc8cf16c606c45a686af1d1a343442d88d710ba234c61e8b1716c20abc40a875716be26dc46d8803057e27845b181b10df6280c2e286f90b3253ac18c87cd04b61dbc3eb8acf0f6213a40c045c591661bec721921107fe0dbc21988b9117606142f241b1936e236c357807b0dba2da40d88b631d1a343458b8f0d16c106c636e8b690d5e06c41d0cc7f160104a61a884071b7a3abc1f18235025106c60d8807b136e0e844f08b6526160e54567826311090e860d888db0c2225ba0d8c1b116ce1b745b486db00f626dc35788d7055e1bdc1d08ae9176217144ef82c50129277e259881f94220ff22e2c6dd16d206c44f08b6715d22ec43eb89b700f61abc46b82af0dee1b6c46d930b072a0e3c1e9823504c60c6c3138b5f0966185c6788e570b8a2d821d0c9b700f61b745b486af11ae0abc37b86db07420e541c7831b06de12ca1d0c9b700f61b745b486af11a6235c15786f711b61844a118b61103e3cac5af41b191ea1b745b486af13be2d8c36e8b6900f626dc3578a0f1602294c1ca81b1058a0e844694a5384c635045af4a0f8dba300c5b449b791be26da4efce8d162d26de91e8b6892df27845b2878d0ee62b3c1a18b5e92cf227457448db91b630c45b448cd8bba224a27dd4bb09f5228e1a48452881b226c59e416f858a0afc0b7829b0a72433420647ef93c21e345b2473b8fe214f2368c5a90da11c06393828f10dd1b464f08b65075e2ba235cc8ef16d1110622087908c171aac48145d38fce2ec457485a9913e2cf22cdcd1306a60dea1c0c7e7216a20d449b89c31396110429e896706f6150419acd13049506c61fa83fd08521c5a0b5ca1107e902d61ea800516ce05ac37b8b6911d20d2c20085d307aa05ac37b8b69086e2c0435c8439087610d44f08b65075e0d9c0028a0316ba02d423b8337066a06c456786af0c16238c5a6880b070216dc4518b2b0586283a1c0c86b14061c348e4819703831bac4d88686816b2d7420085d307aa05ac37b8b690d7210d44f08b65075e120405a86af0dfe1c0453c88e2836311dc19a81b0816b2d740b58439087627845b283af069610041b38cbd0ba6280c10c82210362063c23b88a310e60a543f4873b12be224c3ec82b3016a07020d8cb5d14063f9c1c0416b880227845b283af08fa0d2c1b3818f0ba611ec66a8cbd14060f8c6958201036202c417f896f02d6253c37587210b52166a2e9c40106960f544f08b65075e2d8c3f78b690dee36247468c4508fa11ec89d88a5060a24e439089b70ba61b441b38d2b03ce07a47c248858f022d7a3f7cb63000a239c5b346b990c227840478b648c1717e43578b17080227845b283af16ba3aec79986b90ba62d8c305843508722214471880b0fde120437f8701011e42f23f7cb17086e2c0421c89e116ca0ebc1a5840116ba0d9c06485d316c63ccc19b833508ee2b3c3f78185032e283c59e870d078616dc59580510c6642623f7cb6313c22d9450188a30a7a1c342b0808f10d5182e4f08b65075e0d2c2008367226611ec7a6832f0c1602c4695460b8eae3b922e9cb17000a2d9c2e988e70c1518f64ba83388c1727845b283af162e0d2c200836716d21bdc367847b08fa34ac0c788dd01623e322e9cb17000a2d9c74688e716d1091e22e88450d5a06a40e882468b5b43f4595872b0e8e)) (q (ReplayFast.packedGroup 6 0x36cc946875316fa00f45b545938b26222a012cb45004a2b2a38bcb831712536c71140738c4a0b2c03987168f074ccc00d47819d6a208a1e7c0a110162e3c22e8395046a36144228853079e2df200dc3f500360ff23aac0a110162e3c639839482df1f3c0b787cc8c17028430588e2845b02843059320833b02845c78dbb230e317c83683a7033a0b141168267077e273a399c72313950bce93e8b7c855b0b1422c82f281e302845c7826f10c22afc1dc8b591436003400885d911de2dcc3a787751a4a19e433a80f50c0e371c016870b01e212d43aa8b7d194e130c02c85bb19a2268c4d289a70eae1e6449d891f0e66090c1568209009e0d340684755907e0d0a39bc3af24511bfe47d80a1814247ac818889517662872371c6e30af91be600680108c97079c32546f7933e19d432d46d181da30b235cd0c108fe31143788a308cff2854158463b913e2bb2183c971060d18461628a09008a37322bdc4870aa215ea2f2c0fd1155174e107881f1c09172e4a485248b8b37fc45c841715d516e671c80788b5b411451c45058a0a2e42293c52d0a4e11b22d4c65f0dfe19722d2c729138a18b400c87df0a4e20cc3de4599875e42b22c6c95f13320ac47d187c08977204cac944b79f721c1c2928197082a0d9a254c21f2146349c1b2819505291036382815f2482149202cc53d233100462068011119e01644f088fc894b22fc1a788cc88c3157c4964433817622621c3c7730e4e0ebc9438a5104420d3c4688747107612146334205849208140058cca868f16ec382815f0d0d041620a8cdd24e204120a8c1111e0e186c26e8dcb1dee0e544028151070e05e47a142e381662922167c43d11ba11e44a5853d05a63e82084cc4506a204240038898855f10f48b58e8c816b132c279407f8f260a02008cb3d00221842038c643094500462f2805916ba2da420b82cf00e2329445c86810cfe00445d9805916ba01c420b88b90fae329433f868116c202d458b8b6310720abc855807e855f2d845b1883913c22d9402c8b5d194a19fc3408417116602d458b8a03224a2c0451d8435096d01fe4f08b650efe1d3427483af14061abc1e58b4d0e6e3fa425f888d112217743aa836521e20b8c236401193c22d9402c8b5d075e1f5c5b08417116602d458b8b6914062d7c15780dd14122c04290834914da28ec00882e3086a10fc334853d096e1e444e486af0796240c2d58b4d10c212ec416858c80e32d8445980b5162e0d745958bb10fae2ecc5b1883900e22d7c3cd856d01ba282431d876308c213449218e57086501c602c8b5d13c22d942528b61165638d45018ca50cfe419403289a10cd225ec316898d0a4a0ebc5d880b5162e0d1c39384a920e62acc31982ef04321d040388b4d2ad201fa038c93300e2224c2bbc34f0f4912a659589e116ca0ebc10f8f8f05de128c30f85ac859f1ecc20b88b3059e22e2252c8b300b227a2244c6c10506234a238c18f06cd10ce6f683f707ea05e41628a8687c31f9455643a7a0da449416283ca874308fc3c183a709721e641aa80f906fd0d1e4f0877316c9006e0cf801a855f10345b385a915d2329415786af14822d344f08059081a16a45748b67082e1b445ae8a030d0219fc1a380ed0c0e22442ee85db17620d944ab8903059e179c5674347855e1abc5208b4d081a16a45748b67082e0d1c58b845d0da20e5412d8acf043e34847bf85a4868f0164206834716cd0abe1578b17074202d44b343a180b22d9c1578b17068f0fc4574805916ce30dc176c89f050d0abe02c89e117aa11748928853107e0a6c1578395039a317c4628902855f27845b29125107e2d8c22e932116c2202c12d8acf0f260f820d8c815111e0d341a7885b05261d4202cc05916d206c44778b6283631be402c86f6811f12fc035c75713ea244202cc2af160227845b2806b16562cf437d8a030f16179436880591402023c44f8ae91766105c6528bb116c615842f388a728262b3a047c5e513c22d94368806b16561e2c50082ed162e1bec5018b5f0e4e437c410951720b6023c1ff88bb0362229c22381970f221d5c4b98975068e34845748423167a27845b286fb0bca2d7c501808f07fe22ec50090df114e0614459889f0865023e2f28b5f20b62d8c4f08b650da201ac595878b2a2e1c9c41090df14020bb458b8059167a1bec501808f117622e433981b1114e1f5c21a8447030a15646f683f707ea1e443ab8329057e05bc4b9897500f20d1c2e5826f0aee1ebc254888b02f219b2181c3371e42087c6c5879485db11c459e42af967a0abc2e985b8855f2d8c817844313c22d9459e8a03060506c69ac8e1f199e229a047c2ed167901ae59e89e116ca280c0478b5f00d606c45b188f516ce23bc5b482af060717c430841b183622da447486f883630abc626406b811e2d7c59e86fb13c22d941818b630ef21c9c035889b03622d9a035c9e116ca2d7c5b1877906e601ac44d8b670fce416ca998b690cc6471458b912510161c646eb932d035e344c4204303967a23d45b386d113c22d944308373011e2d7c31784e90df6280c3b98727074222e445d87f30fe2229c70f81930ab223bc1818b69051e111c21e878f010a26344bd88b1094a0bbc3a384a30012002c495848887432cf447a8b6705db105c30841b194062d841b5919f19c649044da408f967a) (ReplayFast.packedGroup 6 0xd6489a8fe5289a190c57a80ed00da0efc06f8adb1c0e06941b8423b82e62c8c5ac85d90475073e01c8e3f0ff61fe43eb88e711de20e40e782a885d705cc5c741cf824a06140068011039e05cc50d8b23161a2d2411d85e10bbe0d4444f8af5080224c20e7c2eb0142044400688a11e1230241e588df2486073c1ca42eb82220034207824d11be315c3ea92430c350aa601c87d711ce23bc006801105f20bac18c8b2307060aa218cc00d002223bc3eb803902e50be60b98b7285d720e421a88e30d5e00e4473800d00220bac591844b15550bae0508839086a238c1e582fd0d5e23bc47387d71c7e0614006801108760bac50d8b8f16fa1d3c55f87730e4e0ee46928bed0cea1c2c66885251e4e1d5a175c00d1bfe0042154d0b31d0106760508b71171e2c847ce8abc82e742cc6ff8b1880731f5c47388ef001a0044133803910fa20e471f82a9179e0bac0c287d711ce23bc006886116e62c340b982cb16f905ce50d85f907aa003400880db07062bd206dc3a50ee649f439387450692428c10c8221112615ac0db85e111d620ec4a689790c5a0ce433a955b0aa2331c08181690cb500e617588ef1c7e06143eb88e7001a004401c80db04ce286c5b98b590eea2c345be927d0bb20e94393877306ee2fb444984c304060d543cc91350c860dd4528852481b700e447787d711ce20e40068011224a1abc06d826711ce23bc3eb82eb10724494511877d02e621fc43e87fb0ff238fc5be927d0e4e543424d819d0a3201440784267916e0bb42e2417388ba1a9c2ce8395071e0a6c13383c31c8637a4078403991de1f5c4738839001a004443e8763096a00e422f88e30d5e036e7128b591bfe2d3a01cc839001a23bc43e804517ca1d8c25a8e3f0fae239c00888ff02e60bcc45b828707de036c06380ed00710bce5b9802d16b10bae05087d711ce23bc006801116e237fc5c742cb8c222fec14d42c18796237c70942a9a24a0e9c4f883ca808f31541548b7d160a2d441cf8349112641846ff8d63008e1cac3f882f907390aa662a872711260d245868aff04a737fc123c7f1078d08ee5be82a9161908be1fc8830841f1cac396839c839b1e9c6c1419f8f4e014431c9196828302845548141161505e60d684fa8263003400883ef0bb2513433b8b6b194e2cb208ec00d01270a1ca534025979e02ac162829b07960092039c0a1001a00445ab85d913522e3c75a8656804b150c2cb848f0c350076050800d11de3ad445d401b80361174006801d2712024c0398783055600945c2850b0c16202c3df4025814204c401288a1001a117400d809300e61e0c15585d3084200749c4860b02f20f0c0cf90f7023a060c481419f88420f0c97c8de9139d05e6050880b07a605ac08692b482630284012801d0e2d0096050800d08ba006c04980730ba6108400e9389113e0ef45a48b47004a22da049c01b08ba003404b89df063610840988093077e0dbc4e740938142003400d845d012e277c18f912502622774388870f06361084160801d271222840c385f70936024ca9783c309260d5c79593e30b2605e46dd409381422284006801b08ba025c4ef831f224a04c44ee87110e1e0c6c0c385f709361084049801d271246144e783d307fe395c256819f02f20bcc50c419f8f4618da0c3d4af047505e605088a1001a006c22e809713be0c7c892813113ba1c44387831b003a4e246d98b9511720ffc4e78743295e1072098c0a1001a006c22e809713be0c7c892925f003b006c00688ef003a227c1438131108e449435789dd02221d52098c45d001a01cc2e98421077e0dbc62f89cf039a0f2c373829a803b003400e88ef0fca004200ec0a11142006c00e88ef01da1174006801114362e3c5c2850b15ea2dcc5be877302f2025c42389df224a0b0435789dd075e045c088860d090608ec55f874f142e19cc33c86750bee215c098849b0a4a032c3a382190f3105e6050801b01da117400680730ba6108403e9125108a0a6c086811901e20f4a03ec00d00221abc1e58ec116b10076477845d001a20fc89281d5148227740c380730ba653aa00dc45d001a00441ca82350036201412d8263003a23bc41f912505d60f2c14d83190ada1dbc03e889f0fca142c57a8b5916e62b6ca108b37265e00b4276874680fb0034143807d16910076050801b08ba0e5413188050c4a096c006938906ae0074892880b0ec2214c14d817921ca4e6c1ff906d059601dc2a684990936436c44f8b451bae2b2a00ec01b08ba0e541318805003900f60508902803b0bac35583cb0d5a182a00dc0a108ba0e3c1ca8235001a004400e820f1c0a094c1fe801b06de07443d4912511de202c01e822e803b028400e8db308ba0e3c1ca82350c4a099c12383bd27121ea4305880b079e4e6c1ff94db20da4cb415587bf16ed00760508db308ba0e3c1ca800d012e024c2f6850706460c6c89283f507fa0dbc0cf83d31cae228400e80d709c62774477870f0e224e245ca85f709361d0a271c00d1a96188436e84e3225a1aa427f85f68eab0dac50b4593814250f20b5cdb30f7e2b548518aee80e71894039816a848f11741c783bd072a094c3f78289234623bc3aa82eb0796091c2c981868fdf422c71b95ae8eab23bc22e838f077a0e5412d800d002244943aa87e5812a17123aac75516f91e56a3d888a807b))))) (q (q (q (ReplayFast.packedGroup 6 0x162081c07d16b103c60508b71171e26a455e8eb51a4900c6050889f001a23bc4738031008f1e045c74031913e003400888ef11ce011400e8025007220e4430803107de17645fc80e500ee2dcc3ba80d9226a011c028863301da0f0c0fb4077801a00442ec88cf0f6619dc33e867b01be419450387730e4e4184055862d0a4a02b43d289c100ed039657a867715d500c644f800d002223bc4738045003a009401c88390062014431987cd0f4e03942b385c881cb152492183da806303646528ae715d600c457140d9aa1a0bca049ca07001a00442ec8373224a238c58c8435080e16c41ac83e708f615f417f88be80fb003400885d90eea03c455f8d191619016602c8b730eea1eaa02cc7b300b2281c5a78ab50ee61c9c2ec88bb186e22dc20d841916321fc42928bff01ea02ac4a48999138202b40b480770a62197202cc07d13fe25fc5588773077207a469288bb2ab61adc359841b083218b4292870d127a1d5c02c80d109de0fe203ec6b11a4a278c393825280ef130c117952a80df1e940378ff9010220c2017cbf90bb22dcc56d86790cea00b489a8727076e130c44980b900de00bc0df91a5125900965b58b7d0cee329431d401d803a227c41c80390126239c4778077004a2e8426c4077801a0a1c22f88e300fa2d22012c83911de00e4049801d00ee482400688e70d461bbc4718bcf01561f3c3e6816f07da14e4012807903f203640d6401d9072024c07283d5003a01dc13785f9008a239c477800d00221ecc4308103014217040068011028e04a45b58c8115d9051e56f8c81160504a600680110b8a233c3d98147117619dc33e867b140e2bac3f991610692027c31689c90251051e0068011119e1ecc1ff8417083610644f5923b0fe21dcc04f862d139204a41a98037058224d447190fd08be2b8c4e98ae482531dcc44981b711d609146fb8dc10b1220c2081c0a10b82286c5b98b7d161a2bd43b987270692224c2b592870bc206dc05b841501b624b433a955b0aaa157c3a3821911d620ec4a6897902060ce437b8cc702d102de2f083491442086447589791162079c0f489308127218447788e7008a01dc00e800d0f6602dc44f8092816f09bc006801101be286c5918b7316fa2bd41a584010e4e0ebc1b388930ad64a1c65e85e1043223ac3cc896d12f224e415988b103d23f7200ec0a111ce2e3c05b94db0039039603b8839224a0ab41e540b7913e02360508b4680fb35941604077907201dc03e8f0d11ce23bc05b913f00fa0034008883911de239c022807711c61abc04680b701ca103c6928e5481cb039457a8c3715c10396a5c80c181422e3c5918f4f15b502de050800d002223bc47380b7018219dc5c78b2315b63d3c57a40c196e62c640028aea816f23bc473800d05d9023605082fd1f8a023475a867717362c640948b02811b023461b88b713e62c6458d8ac715f21fcc11f8dc1265a1624189408d814251f203ec07700724e0a03bc0a1008a20e41e588e300fa023414d81d300ee54a43d74077907201f401c800d016e490c03b85650d7902de41c80390f9902360508045007220e426985970b221ebc3e8888b05ce274203ec8390796238c03e808d08be00e441c87cd05ea0302046c8390796238c046883911c6011447388ef001a218401a85790c3602dc143889f02e503062c789d0816f10d4076811101ca02dc06088bb164502de72a800f251a31dc61b8403080a2dcc5be8adb0e9e556c28180590e1901f605088390796238c21a80450072239c47788830f5e01f405580b7006a4c44a94811101ca2a9439840e581422b6455e83b5033903065528c370e9e11f205bc3cb11c60236046846680fb02843d783cb11c610d400695290c260234076862b0c3e07e414d82870d46168c2a18117294a030423380b700fa2df456d812b161901f62a1853900f902de05085430a722e3c03ec8bb07fe05e2022c0391072003402280ab141201f45e783cb25aa0b2c892846b195d01f601c80dd0a42239c47780731072011401c80dd01ca408c6578a09015604743ce8265224a08d43b783d50a42239c477800d002202dc50d8b7316b21dd459b8adb0bb20edc32b865f22b201f477f867903723dcc2e5816881cb028401c8045141220e405580dd11ce23bc006856d23ca1e6c74a87a109a2117c24a9243147a238c0728e570aca1e5435381cb05160a2444f85c90c82035470340b791de00e441c8045015605bc50480dd0a42239c0068011023a1e748118caf04ca449462f82670d5e0ffc45d828707de19f433d8677113e17647608a07165a2bac3f9865f016e3fa4830846c823b051c3b140458072037441c87cf11ce23bc006804518ae01dc9218f190f3a05cc44f811c82e74e6406fc00d002252dc6068b1907e22baa022c0a111ce23bc006912b034a0034008804501be52dc6068b1915a249e457540df801a227c1438c37001d01165918adb1692292c44f8af4807300343fd803901be21f4022904318ae2f7a06fc0391c7e06143eb88e711de003400881cf0476037c17c82a902e62c8c5ac877516fa2afc07885d90ee61c9c93e8d2515b62fb4449867506b23f9403642a9814206965c78b211d6a30da06fc0a1001a004447788e70fae00e40e78e3f05d608ec0b9818516462dcc5ac877516fa49f42ec87730e4e2fb444982130696) (q (ReplayFast.packedGroup 6 0x13cc7f6898518721c3435b86b30cf20c5a23ac5b70e163bfc325446d8bb22b946118ae688d752dc9cd41df8f36077a233c26103bd0bde436855b10e108961bc84d500a21734273834105460bdc112888b01ae041c2e34465849a0c84207444b83e60e8c3924063911a018a0d8c77b0361017602f805c80030d34000443185864e720b7c0ab02dd07b61df81ec88571b6c215442d8c8e1bd2202c6470a91004633780108807199c00843f18cd600421f7d465002105fe0bf801082eb05d400843e78d2e00421edc69b002105c60b8801082ef05dc008417d82fa00421e9c69900210f3e3748010878b1b6400843bb8daa00421dac6d300210e8e3488010873f1a3c008439d8d1a00421c9c68b00210dde2a2801086eb1b9400843718a8e0042166c53f0021083e00f84dd0a1d018e447820e80bb0174031400180020b321b7c39f114505b68b3816c8337066c77d42a78c660a9a1acc3ad07890d5e2e885d6868b1e7c0394327875e217a052c0a500e50c8e6dd807286371e5c1dd4319890a1322075c3bf01d50c561d188ac862700ac24f42ff805224d217cc07b278d0bce3cd851c85db1a4c44442eb8c5e145a173c6310ae90a163138284859731546424043803a010a043c08701190b0eabb807284af24bc03941ab9d3e14120acc5c70e3d016e1d7800d9d7e09b41cb83b9154e0b9c57381ab02b20b0c1658ae300a20034a4d8257283a016c6a08af084af1e8c616825714b610c2006c2e7001a261c1368ae702b206ac1cb95310c0d0b2e1738ae702b20b2a173cebf04da0ee45538e1b24e50b2e575826d072e17e40d582cb15da0b6e2fc8ebf04da0e5c16d86d10c0d0b6e75f826d072e261c006949b0c02235a165c5f91ba603b41c98ca7086a261c62e86d682b317e40d58ebf04da08d412d941d02b22b8c3bf84bf29e1056675f826d04b650741dc8aa70bf206ac02d8af102b23504a4d4159801a00441368ebf07722a9c0288aeb072e44d4076838f08ca05647f042c384da0ebc1dc8aa7021a0e5c9808393075e09b422d89c6858319c4008428b8efe12fc8088f81105220ac2df405b9ff6016a0adc45b071d016e02d81598c662b9202dc003003a526c136805b15c20a2c4e3843d00221abc61d8cff15ce1f1c575405b80060074a4d8ebf00a21e9c136839700b62bac1618ae713fa1b8467c8c5d15ca202c23a870701ca1394008405b80060074a4d826d1d7e1e9c29d8051072e037c0ad85cd1c9a016c5738f9b21f613342ce8159086a30ec152d4ef00210a2e006826d1d7e1e9c29d8051072e271c3578f070356056c2e68e4d1f36147c2668597267a4964258425784b60b6c15283451bb1056613683971d5a54bc0ac80d70be5016e02d800307722a9c13683970e321194086838e80b7202c1368ebf07722a9c00180df15ce526c46a88d31b1243bc21a86af15c20044736866d23f9000e1dc8aa71d7e09b4001805b01bf1f1c03d82570515000e001801115d62bbc154941d04da037c6f9949a81bf006c06f405b80060b049ab88ef20d5000e57782a9283a003402d800329350b0657382a904da00448778af7003652dc8778af711de049a001caf123ee000a02dcaef05520ee4553941d1d7e09b4006949b26ae0b0457382cb00b63a9c571405b80b601442e686390a3e126c04a927c85972b9ca688aea8583044489882c315c61dfc70c8cd885532bd41d78072851704441e1839085131de43a94287822e0e52050c0a11ef509b605085c084cf02841ab4265814226a2048c0a10121094e050878684a3028412840438142010a123c0a1064d08ee0508314845f0284a2941f9814255920fbc0a1283d016e050805a839f02849cb41cb8142536a0d2c0a127410676050949082f3028498d415581422a3a0a3c0a1236904c605083d28253028456c410381422dc207ac0a1120103c60508b0a81b302845c44093814223e203ec0a111f901de05088a080e702845c7406f81422cd202cc0a116ad011e0508644808b0284579403981422af2018c0a10f6100be0508b94804b46b401f8756803b23bc4738045003a0094006801113f62d2459f8b3b2a9a094a012c045003a00e447388ef1072003400888cf0f662184012848317421f3429084970062011c1f785d9005e19dc33e867b140e2dac3b9872711262fe402c8ad1076e334c04f862d139201bc1a7889f01c9016641c88ef11ce00e4022801d004a00c42418ba10f9a1484023800d0f66125c01780110cee2dac3b983ef0bb21c9c4498a070cf619f42a1826f00e6016455a83b900ee197c7b9889f04ce2bac3f9834d08d901de00683ef002219dc55a80f504de2fe4357864d012610b422f88e280e700340088b6b07de2fe439385d902622cb436384bf02aa1b8a017c00d07de00444308a1b16fa0364017807d00b31e9c1364047801a00440238b590eea176432b4047994a18ec00680110ee631dc44f807680631f342908072804b028400e80450072239c4778839001a00444308025113e00c4023800d00221ecc946817318ee0f5405580ad00b201dc5b98b590eea508438387270bb2195c32c874703ce15ea03bc5c5194a2b9c575923b048d016600680110f660fbc0728bf900ee00ba018c89f001a004447788e7008a007401280391072233c430803101e2040c02c83ef01ca2fe403b4059994a) (ReplayFast.packedGroup 6 0x5fc1f843a3800a17a21d0c29b0b8e3caa1cec03f04f10e361ce83a300f1090e0be83f68423125c7ec420f85820fc42b48210834b083c0d28c9a840b1cbc6788df72ada090c1024389861219fa1c1c54f1e4a0aac94c83f487031484201437591aa209c1a2d1ad188a1e42117c825216d08a644e826c842b1e444b5872917ae332c005848d19b21d643bb884083ff054408894430339079665c845904c604c41c641a5833a210c901410fa5ae31643ce825b0f76046408784af25d2045a0cec3cf06ea0a6a0afc22f028b226c046412791d618b207fc1e703c2085207dcd21116102e602281a507561c7c0944035806a214c520838880bb00dc44e803700ba02541c1406d868a2afa02ec03700ba007444e803c80bb0074474889f0a022d2201bc00302be2bac02e8145017200dc98c806d0fae037424b85431e560a6a036c03703ca02e404d8af5000642cc45c80fb15c20ffc11682c520d900de036809b15e201145618793066e03fc01b886c81ff079457a809b237100de0368adf01721ecc0f2809b15e20114561879315ea3afc02e848300061d344f586f9119e22dc45c8da50cf619f420c85810c5a00dc1c040b980da026c578804515861e4c0f28af5028a3afc02e848302be2bac00189eb0df22bbc05c91f7116e2044409867b0cfa2b940938da5296e106452b801b037218b42928adf15ce00dc07f88ca828b01b404d8af102be2bac001880b10922bbc47480b995860cdc0228793259a2bd2036c003008a051442a8853053602e43b0806d04da0ee49838aa680db017400180b909ba2b9c04d8af104de01b205cc003033a1da412d826d028a08d456f800310aa214c14d81af0df22124577880b01360174241815f15d627ac6de88e915ea049c8fb91e90836106433d86690c5a25c401b837b06fe10fc076852b01721f0411482b0833b000c0a2885510a60a6c137809b15e201143ae819d006a4c1c55383b903fe01b4573419d8006026c0a28849286a3d841378af1008a09b45dd821300da06720a2c09b15e2000c02e848302be2bac4f586f907421db4a30823504b609b456f88e9028a2bd445b867b0cfa22e43058419086a18b401b837a8743026c578800300ba057c57589eb09b623a457a83a118c21d941368adf04b22414570845f0c150e8602e800309ba2b9c137809b15e21d7c03691c5072e09b42108ae08137057c04d405d82be2bac02e88ef15e10ca604a90b284173f2411641e582be07920ffc0450f0a057c57580030bf21b74474932115ea2bbc9d1819c81f7057c575845d01f501760a2804502be2bac001805d072e09b475f825b084203ee57088e9243d0176022814503fe2bbc6c3821300ba2b9c0ce9415101603ec572419d82be2bac57386dd028a01143c280031fd62b94611861d0c2603ec405885525f21d8443686190652067207dc15f15d6218400188e9037211ac57a405d828a01b407d805c83ff057c5758003109223a457a91c515c22b940ff81b915ce017403641b98dba10ac0dc41ff8006057c57588e915ea47145708849028a08d407d8caf15ce1b7426f81b9979e2f5414d414582be2bac3f3848e81f701b407d826f0df21764022878502be2bac6eb820b1b4a344c187814515de436c8628557091e1be4577886113d622cc6af846b238a19f400d857106aa2b7a0a2c15f15d6000c3a689eb0df2233c3d988e9106a2bd404f89c881f7057c5758fff091d01b637c85d9008a1e14430815f15d627ac0368aef286a337c6c390c5041612ec10180fb04460f8424740fb8bb225544ac8757028a181c7f280fa80db1be42ec80450f0a057c57580030e9a27ac46787b3109223a457a8d5f1ffe47143f3809f0cf619f4570820b1392019429e89a100da20d43c8902d0d8e028c3038fe903723f2a036c0450f0a057c57582fd01021aac47b912515bd017637c85d9008a1e140af8aeb00061d344f588cf066e4564302827f074207fc3d9884911d22bd402e8d5f0fce15041d4888f0cfa21b4105806d070202b45118ade83ff1be40af8aeb1ec207fa1d0c15f15d61be439581ff91d201762ec80450f0a27ac57a8d5f0fce150433e820b1b4a1d0c278805c8077546c01d832f126d057e37d815f1ff600f20afc6fb003a1be447387e515e902fe86080be81d316dc61c847502be078407441659032205c3b9815d0eae262c038927d0fd6218c20640f9898e264c4cb883b29d21c8a001cffb000503a63ab80bf852a33ca05cc46d0df1000e001801d15e22bd43f3804515da1dcc91d89eb0df2357c5dd86770cf619f4072953315ca1d0c45c8663296e106429e85250c5a1e4402e849d017e23ac17f879911260e8405c8adf1b02060c57340bf808a2bb43b98003003a2bc457a87e724762eec37c8d5f15ca039468982031b8203a425a8ae70dba417a02ec62d131a0604251800b05fd000e37c800300ba02fc57a8095092902fe37c800311ce0176577804515da1dcc91d89eb15e241aca1a932d177607fca99805d19f62f8c2848d17044614b44aa894112be1d5c3cc82490562059421d85e106aa0b8c07c80be8007011400188e90019126639790a12651125645b88ef01c9123e4748af485bf16dc83d886b10e20cbc16f84bd08ea1adc3c7891b091e192c0f48fed2b01123e38691c90cf2249a16fc5b710e20cbc16f907b09ee))) (q (q (ReplayFast.packedGroup 6 0x10f44648577071e003c21a8447087a1114221814711362bf444e8ae5075e00841eb81f280430c9c59389fb048e2d04aa68821004206c42b487910eae12a429e8841082a43c21ebc84d109611b414d85230262046465941f395fa38f444e8ae5064e2c9c4fd85f9048e03f495088d30e421e3c3c887570d5e251c4ca87c703e62abc39381050ad214921c7c89b0aee232405a8435088e10f422181471016205440d84ef088a1d5c39089470f1e26540f9c5f9048e27ec5938b1315fa200c162889d00f62b943e38327155e041414a852502da3f0c9164147888610f421a889b03e6051a0b0c84d10960adc0b042bb8c6a0a6a0a3c89b164e2ceca9b91e321de051c5a081bd109a212c15bc3c5053507ce21a880b102a051e59d8b1315fa2d040f98e27217612d40768147071d02d605a88d483c728a443841bd873e058429b847482c321344258133853605f41f840b5919215dc44d80b481a71bec4ae40b5848e2c9c0698afd02c204cc58981bd016a0edc0c5c3b9031506f674681bd1a56557205ac5f9103a206c40a84ef0f1e26540f185b30ad2128439580b483c727ec15b8ef903c6062e56580df155d04ce405881516822bf40f983d50bf22c9c4fd881d10361ecc37d88b30b26235c27787210f1e1d5c357896b128e258c4ca8151155e0ee415d888d0e5a1cac12784cb245a078c29881330332062c32e4133877225cc4a58689052a14f449390dd0cba0c9c8ac887319561364278813285770ee44fd856903c60aec20a955c85770a5429e8cd71775058640a8b41164e27ec40d880b0f661bec4598b3b187607cc589885d09de0f5c272818502c20ebcaae416182c215a415d44e58ffa13920b0c97312d6223c39588ab0a6a058403085b30fd21284342856282c30adc15d816107c90f5e51f889d20464fb49ee41f38a6e11d41e283bb03230a6c16284591005034e40a8b41164e27ec40d83a501a617e40c88b1306a2325c22a84b509de0424916858e832320545a085f9164e27ec40e881b1016091c29b85930f1e1d5c4b180fd07ae07cc44685e111d615a444c859b03c6219414a819108fd0f5e1a4955c83e70dec4498c930cc209bc01840fd876a11d2069c3a5102a2d044fd880b167630ec0698b1306a23ba4204885d112603f445584ee81a70e7c29b84750d5e0f141dd83d705362abc1628a0924c62f140f980d288eb0e7c23a82cd06e24a6403c83a902ee17aa2cbc3050bc622745784593835e1bc41da839f0af60fc403a82cd02ee0a6c3fe946700f11646399882e8aef226c2bb8b428b1f0adc0f145778aee226c4648b4b101e54da2bbc577028915ee1da84748aef226c5a1889b1696091c44e88c907aa226c1c4ce0d15ca1ca45dd822104323434883880f2376070c1c444718696102c2384575869a15da2b8c439205515ae0b6879082c710041a5856b112632f41b38d2b07c6178432a81630ca20804692884f127e2452296c34b11d624344b685cf0c590b7e39382df103216dc2b4852d0ae10ae60f382b8897719d47e943eb8b6e07a4acd853f07d501c63c285df0bc2361c2d38cdf0fb2086425d88eb0f321e3c4c486b701d201c204cc6f9005a44d425a80ed0bda098404c457181fe1c3438586790ae10fae1f5870b0ae314f422043eb8cf2429207cc6b70d6603e21afc7850e8e1d0c1af8868836f1e141938349036e224c2b583eb0cea19e432786510c5a1bdc4c6821900e21d1a1f5c7070e0a16bc2da80fe82cb180c26181650a56078443340f98f0a0d242b588930bc203e41f5456d882a0a522b4c7e919dd159e0f38679192915966008d9d09ae3d2408c8d07196a10b408b80531cc50ba61b882e88203389c85d84b501da04041a1838f024a04c22abd06109490026004848d11d90e7601f88d3073a215c412852501fe19e438343018e520d24449885708fe44cc180915e8a9b08644754097812e10b20e0c7071f7207022a4c2cd0022145e28b817d0cd9151e3ce82550ecd08367ae820c8a8b1d6c379438987122f8a2a1cb75087a2c6229fc5ab0d661c2a167cc2908f611f416792ef15810b3e46b88d5188a44ec182892303d2079c1678aaa8a772e3421e8b1e83c711ec23e81dd03c514e6448865c87d70fac6e0430186021694475859b046e1f7c2e183388a5f0edc56e40a18142478c44b41f583ea17da16cc2d917622e4a089c35d06ce0db469081130692084c56e8a35161d14b6393881713b514ae0e191d283c7078c49344418d6e1e4221fc43f088114861f483f6894f1a540fc852285d3129c174407586ee100a00fc01f1d322f9403a84048a231444309451d8f861efc412852e8a330b343e9451782ee143c74c817e8a1f0dc43e64507858a21443e740558c4e282402a44ff8c4e015227dc25521d112b6313807b095a2672277c81d13d9132642584c889cb13943e644ed8f9a0bd4272c2cd00f1015603d805489c7035c06344d98e861d2c39682e105fd042e463810b0c29034e0bb85eb035a034c1b88010899b05c41f844c986ee1f32263c11d147e0e3420144bd871a12c61bb83bb080512b631384e0893f0b3420141c59b0e49f410c82212a66071224bc177002112562ec90ef007e22048c18f6713ad123e1d6803889072c3400d8b2288eb0e7c201446da98a56e41c7446b853a031a21dcd890bd10f861f983e88753) (ReplayFast.packedGroup 6 0x104c14c83312ac1042621a87b310c21d342f38a090b222b2c9ad8579187e314c3c6829b167611dc08c910304f502ee0158021113605145a540a98886224c39381608057011c07a80a9005602ec08485e91d1a141205dc0a90042040c28280f5008e00ac08485e9087a22740228f4d00721abc13281111e0e186c31581090bd2141421e80bb1242236416040bb821207942f4402b815214140e788d7015203c444e8045069209b40e785050042040c02380f510c21abc13286c10056070405d85e903ee10041f1847b1b120c2c16988a50c7902ee3fb85172532445405d41c181ea011c3fb8021106e070485387cf0f9a17a490d8fd70f3a32e46c8888b06820b22015c6af005502a644d8b4b01ea011c05481ff021210f400741ff81ea011c05481090042226c59f8b1303ca2d043d988d70d7e1b048e1808512e20c94aae41e58bce5112084c7f70a2e04241e98548821318d494c83f707f6116c15f829b00f20ddc1ed8496817700ac1f883db00f102a644d8b4b01ea2184010889b03ca042402380f50fee145c0f2889b0042227402d8b3f235a0b2c57e8b412a9a2b942218c8318fe470c52880a90692446c899889311aa1abc1a280bb07e214f444c86732ab50796010889d01ea011c3fb87b310c21d3441b87cf0556070419d8db900b635740f291ad121e38c41828af90bc62b7a0f2cb1918162baa0e0c04701ea1fdc41b87cd059a143c28b8a09015613b494c83f7188e0f6c1d4413d88aa2572084cb3f15fa2d0422183a5162654dc7388a331922113c716858b02121d5c09e4145967e32a457e413d83d225d417b410195d61b849064047828a226c0238b4a81f704f4232819c81231ca43f080fa808f011c048889b16860084378803f11a6209439089471be21ca463f88d7086a202c07a8861113627ec59f8b4115fa22745728101037607a455788c31e922c9c5648eff073906ee01f82791346234c412870b1f7216ec3c5839c82032b9457e8b3b0bb2440408040478122011c44d94aa81f708743a24047870e024444d8b4318fe2bf407d889b01ea008474688d7162610d444e81bb008d03ee44d8b3b004231fc57e80f510c222cc74688d3007e217462e8b13104a241c3908435134626b44a3889d0382016c07d41c191661e2c3c683471596153c12d92990a4103ee572890712ea20944058afd0e5227ec3a6886110ae103407d8f81096a0d0c565935b110e4d7403084eb063103ee0f48d25038206640cb80fa837707fc0f2819c8123008444d80910d6a2cfa048c89b070e024444e86bf0d822d0c5a08d2f051a2b94996877307aa322c46a844510ae02141838214827b09340888235208e186a048c39f070e1b0435f86bb0d5e04f444e81ba808f054404881e50232171c14d8f5b09be011c30941bb81ea226c4fd8b4315ca1ca446a9537086a111422187210eae2bf44a38151155e0e0c0dd81050a4a2b2c3c68856827b0e7c1c386c10d7e1aec35780f50042226c468889d10162d0c39488270e42251c09e83d716264e7c46183d087af04f40a88aaf01223d6c38f80ed164e140c565413d95ca04f457e80ed06920244449812513790e7e1c386bb11362cea1c3c02111362cfa07ac02101e900ae1e9849e805300ac01380291aee27aa165c2cb13d50cbe66f8fa30add008647a8020864b0d2c200903d19790a663c7879120c21dcc2cc83870afa00242ba428d9a5e54da114c049200907ce1cb87371d7e30b4086815883771e7412d914f139905863788453121d037e0be83c507e102d61d683ab0072037c0944021828a008405a8161113a06c639b80df1d7d05861148021913600845a54147876a184a07ec3b50c29008607e802102c202d444d81470c4606c46c488d30d5e0a640f981bb0a3506c644d880b03e63e5a0a3ce791aba1abc7f58f9681fb226c5a58161016a03f40108147113623240d8832f06e6216c95086f10bf213a47cb889d18ee1e3c4ca89632a9a2d045728289144e0e3c1468d4706490cbe44d8f97073d06c60b080b5004222740d881f310161ee41eb41f389ae3cac0f941b1804202d40d8889d09ae232444d832f10160e7e4ea88d4865f1db4150c235063d051e311876f005e135c15040fd81fa1ffc0a342f788fe46cc23e41e3865e428420a81e2816b226c5a58145016a0bdc44d953685ef0bdc44d8f9685ef02d444d8b3b113627ec42e81611016008417b84ef08120d741d78b1327ba0e7c07b8afc8813226caae439f86a2102403485e511250bde42e874d0f662c7c29d8597121d078e17b81e2816b02d40a243898756087c830824f0c090c961038248816b0c944648161113627ec0438b3b113a2b948778a0d016a55345a083890ea10e3e3ab84a91082344c2b690f08713234c42d85fb0aad0c9646481610042202c40a881b103a227444d8b3b15ca2d041d780b50d8a176483086f118fe021457e8965049e03dc18fcacb26b618120b0c89b02c21652062c4d7018a07ce03d8fea837b0d3442041b189ae188c7f587150f461b7c03d84e10c2e0314a528117063e444c1fe4161913a226c1ea808d16962d143c283891685008644d80210119051e1cf857b01fa0ed41f8807506e2109c15f817d053605fc1fa8325198102d61cf80b48043226c0108b4a816b058429b81bd09ca0f141dd842902ee2a2414d4021816a)) (q (ReplayFast.packedGroup 6 0x2bac90b80e5008222e41ff81e11c36058c1fb41e180322b0c57a8aef03b6085c27e41db80322bd4500919d13d622dc34085250a7a46b457790db045e0dd448384450b19010600c807715ea1f5c04a8a090992145c41b8c070536523c14e84ed0a1e0102072c01915d646b457a80e50d6a37bc6138d59117600fc2c884730e11007e00c8af115ee27ac57a80770df6076c45b88b907fe52dc00f81c51ec220dc70d8f0d05ea090c25e829a803f00640cc8af5296e280457889eb0e9a19ec378853d0a4a078457181e515ce187421580890b8e0a6c17e826308b209e49748179003e2bba0f2c1c1120e43ba0f0c1b515ce17643628c3f1471076e00c86fb15ea2bdc5008af113d601dc3eb80950fba1fc441b81db0992301c0f088a7117652e41ff851707ed078600c8af5030a387c276920a81df17343cd80ee83b72bc457b874d0de2073c57181c115ce1874215808905360bf4504920b121d073e41b85cd0f3614520e2c1990e8a490417088a68383176461d90ef110244241888590837f1e442778c51205906de3b9889320c20d3c0db4075830a09d420f8e3f076a22ec28b8074836f019429289a70f3216f424e84b909e5012e3b99517051e419425f81430bb617746328891034a21bc3ab8911089a168448b83b30095069636788d7037e374a0cdc5db0bba0194292898f0f32128c43b41438ee6545c1479065112641844408349069e22fc43786090afa050c10f83b1229905961f8816382ee38fc28b41458e4a4ec41f8413595be09b431185cd0bf22bdc37d83b508961d6c71f88d512ba202c22a84ed1b7104ce41b879d1f923644256412d8bde2bfa090c78b164d01de00c807682130ed47f540f98c5a43f43d240f5812a2ec2071c5df0bc220ec3d6852701ea1bda057c2770f36135cae381a51a0a0f3c1f7820e813318bc28f4083833a01c203ac67307e101c603a813280c71e8c62d404f8f46066a023cb0915e23b1c5bc403b901e361c66f856f220e34345f190c504020c2416a83dd0dd900d64848524805734342b786af070100860b4865e8033226c046889b008e227402d803500560dcc01080370df2233c4fd8b3f2a9a2d043b9803b11220e142f085df0b32239c5a2807105be2d0c027801903ce19e489984150e0e16bca7383650caa03d422b821912d20aca027c9fb0df206bc35b81e10baa1c6425b8b13074e28143cc40199136008437c89fb113a00dc467838511ce2d140388b43112216642ef8773009e2c4c65e8163087208640ed852d00321e3a027c89b0042239c5a289fb113a018c29e804e80770084473889b006a2d043b9954d008e2cfc44e805b00560dcc01080370df2233c5a2803b03ce19e489984150e0e16bca7386b71d96115a01dc89b0042227401b804700b600ac01a803b167d018e2a78f292532202c1d3404f88ba24640ae8d73046a10841ca80ed02222abc09881e9026a09bc027403b968a1be44fd8b410ee60c9c16f8063167600ecaa69061028a224c765834f013206bc04080830d6e078438c835f1f720e9c29283ff0f3211f424388ec8133418404c87e9003204b42b540998a4a14f44a4879902ba05a46b98c670982123449387570b520c3423f4063864e2d043b9954d13f61be4358802d0ace05942618f290c5a15d4084403b968a1dcc4fd8b430242071201ac89b004200ac01d8047006900ee46783c1070900d644d889d00b6008417d8b3f0df200ec0318caf096a00b459d803514824c82031c23504b60c7a01dcb3f006e2d0c3948ecb1b0e2c4c9ad83c108ba096c59d844907d20264312402b913a011c010889b1166070400e805b006e1be4165802b005e2cfc57e954d16822d141a4816705be224c0db85d901f100ae02d801d059600dc37c88cf0e9a21240158b3f15fa021c5a2803b03ce19e489986290e0d00ee2ef85e1112222343d980af0b5e018c2da8f290e0a1adc01d406382ce149429e80650f32232c21f89bf0002086407980630b3502be0b385df111a1924328864f24821bdc3168001043226341f58a2c80c71ecc3eb87f50f9e16bc15587570482082201dce31126d00ae02d801d05962bf40438037069200745a2874d0df2224c830872b007600ac589403b8df200dc59f801d168a0d242cc8063167621244678bcf039e038c01d81e70cf21c3201dcb2701c62cfc5a283490b32018c59d803b015e1adc77f41cf84be0a847ac403b967e2d141a4859900c62cec3a687b301c62c9c05787e9003200ea057c3490b32149431683eb1212246c0e782e3015e10d45388ead046a4ba405641cf8692349c637804b0e7a13e2031c6b12216159c25d8062838322740238021006e1be444d89fb16862cfc0e088e700e22d120e0cb4315fa1ca489441678442104c5344145aa9a3b2c589402b880210dc0158dbc8213553444940f58d66110205dd0c51685011e474802080570d442b88a4707ca059c43d40219136023444d8b4b008e226c01080f50fee00ac05d889d00b62cfc35a88d3007e309c3d988610de233fc57281091e7234943838a390b22079c239894b12761c9c0a28891122a0d9a0a2c659149e224a084cae513f61ad433c867502122244328864f0b321bdc29e8001107a28e2084c6750cf233fc5898ae513f61bc435a88d3007e309c1b981091682553482285ad112624ec29e834f0066) (ReplayFast.packedGroup 6 0x2543f885e70cd21bac4e4894f00421b14096402191a600fc73c839b2aa60a0c41785d9015a161401040e78bb21b148778c3f110200fc2c840c58152007c03b810100322e2c50d80e716b203bc3c58b370a1a03148538d9d0e9e2dcc5c286af037503be00c879d01de2dcc6548c271bde2c3421a880b04b61c746c8828681df0064378879d0c3a10ac270818f0d5e1b240858615157e03b466e80ef02ce1e440b6834f0bc204fc82580ad1126084c20082550a1643a4591416780320bf41b7829b02322c32077c41301dd039e00c85d90d8a43bc61d880b086a1dac12d8343072a12d4073400980121252080c0190152007c03b807d00322e2c080878b166e03145ac85d90d8a31fc58685e7170a1f840bf87b48203006437d8b8b0f3a1d34378816702fe06245ac82d7018a2cdc0c786af0c26042c30a84b5157e03b466e81010abe156c279418f8032234c63f880b0e3e2c320bfc56102fd03163ce862f0b9a139c38a81db018906262ec86c50f6a23ca0b3c0190fc2059c5c285e7161905fe00c8b8b04de040420a819308fa22c43b5844512ea179c13c8b8482a3017c10d833119ee0db4240834f03d6499c06740b18bb207942958c3a8153006400f807701522e4c0d58bb100322e4c56e9065143e438413a862d043e105c1778ca522c20d9433b87470aea2dd424e862f167102a600f80b1176202a2077c2d1044200cc927906f019210743a440998de20262054c0190162007c3a6807714362e2c12b8adb28420c8c3a5888d111e142c394872d0e56126c693883720e203241ff819502fe0304054859905ea2c34292862d0f3226340658ddb157e13a40e0805716b203bc0a88d4b09be390c216417f803215742a884a10cae2cdc36290a716b103be00c8b8b0e9a1bec927802b0bee2cdc0e082d68163007c05880950fe205fc133878d15921ce44f390a7159a20dc3eb83c7000a242c5688ac7086a03bc401417f8fe21fcc0028275005219a429e852512f625444a484171216329437885ef086a111433b87910af21b24469858502fe2b1445881eb024a412c098816908da197c2ec8acc82ff087c690836503f6224432f40b18032007c50d8b8b04ae2b6ca1080c107aa02c4059810100ce079c0128a72816700648d280b30ed502c6030855f0ac215543a38d77111a1cb439590dd0cba253405887a48167006456d82570fae0b443f091a522b208cc5c28435046a43a441b876d231e05e2033c0190de2286c0338101082a458469083650e8e02cc0c4818f11220d3429c847d0cb2121c22286c91335040600c86f1143624b42928099920e550c13c40678032286c0128a5480571e6c2e68098804b065c0cc836c803f006457a89eb15ee007c56f802504de00ac43087e71abe19cc45c80e5088631fc10694b711aa1abc405840307e201c4166837102ee05fc0b7806700f103966af87e7117206647248785254219ec0da8d5f0cf639243f3878505c20b748cf8bbb10da2234447872b08aa06fc3c7896b1156258c298866106f60dfc4688ed080570094137801f15be2bdc03b8af101ca1d6c015878b15c607840f48adf18fe22bc08041e980321e7457a86fb0726173431784e703d222da0fbc62f0b9a1e74028822506f2147c255807908960b9c65c86a683d300644f58af51c3e28048598c7f11aa229c57086af1016153c1d4840307e2151c0bb8e990421078600c8af500ee1f5c04a90a7020220dc3e682cd09921e741c985cd067a4ac41a0829b00f20f14266402b80322bc456f89eb15ea387c5008c7f11aa3114357880b005622dc2cd90b30ce62b841f8817703c2490417f874481cb0094137801f00ee00643ad8adf15ee27ac57a874d01ca28042a28c7f11aa027c30e86af12ca185407691d106fa0c3c103824a83b7300491185c6804b006400f8adf15ee27ac57a8ac30f1a00943f38d5f002e22e40cc8a011b4a31fc37e8976804b0064561878d003e2b7c57b89eb15ea2bc4012875b140231fc1c588d5188a387c357880b005622dc45c90b30ce652dc1f8817703c249040e2853d068a1b840ed82fd010507867b08e3f02dd00ae40580770e9a1f5c04a87dd0fe214944e0882f05fa114c6dc84ed07ce01c2012c01915e22b0c3c6801f15ee27ac57a874d00ee15143ad801514020394378842b188a387c28684ff15c60bf448787570e5245cc292401f80322bdc57a801f0fce357c33988b907fe0664012825b03c252dc0158aef1c360fdc1fa83e9058a020a0f0c0190f0a27ac57a867b1402216c0dac6f10a7a06fa012c01915ea007c6af87e7117206643c28af713d62b0c00b9415140236942a0881b0a4a25dc37e8024802f357c3f388b903324a8400b867b00fe149442d86f10ead01fe3c282e106661d2c439807f09e2355200fc01915ee27ac57a8af1003e1e343c58ac315c6179c12d928515de3d8404a81b503c22bac500832906d6338c8ce8ae103320ffc29281e9055612ca0f4c7bf235a241a0f0c01915ea179c04a8f6115de096c94289eb0df622e41ff8419296e0dac25989af0556154c3e141b580322bd42f387e5036a2b9c2ec86c5187610d46948cb2803f00645788af713d62bd4500801f04de179c5778f61012a0dac8cf8ce32482066429282ff1332002c101820111261474020c64f0f85007e00c8af115ee2bd43a6801f1fae)))) (q (q (q (ReplayFast.packedGroup 6 0x2405480208013006403b80090042218400f874d14360b0c02987b3004e2dcc85c802d04de00ac59b8271009e2d6442d91ad010a1d5c4b28971006a018c586876b069242a405f88d510ca0cd2031c25b015a18fc08a8190809f006485c8a1b0d7631747d88c39007e44ec3ab829508ee21ca015c01916e6013c5ac934918ba00ac469402d803200840138b732172002443082c3143601dc00f8adb284200b459b803104e20cb40318b5900da188428884b5245a13dc19b8327235a03fc2408415062d01b600c8b3715b601b45fb8e6e80c7006485c8a1b0d763ec44f28c3922761c843ab89b1052a3f1c343402d8032008443093cf0012014c03b802d16b23674600819d10b221341908f0c805b0064010800900a601dc1748861279e508456d802716e61aec62e9553135610d40bc82350c09009e010800900a6218400f8077004e00b4274807f187a018a03fc01907261bec5ac82d7076a03f420183f1059a3fdc0fa83570d39018e00c84e904de0e4c02987b310c20b0c3a685f910b62174042896512e200d406f811501161f5c19a80a7161a096c3b690230faa0f840084053803221845c28431038e15bc68691070612160c3e281c308c500b600c802700ee00241c98021003e2cdc0848b59187a00b43d9885b10ba02144b88053006b00645919427064900b600c8861170a10c4521856e804f006403b800907261bec01088610586286c00f8adb28424f3c81380df170a022c3eb83231e4241c4013888d111e0b5c318862f1a4e30fc55f8b37032a032c250807f0069009e00c8adb00ee0c8c790888f0936365c69340098042007c5d98019004e0084430807714360b0c5b98def25421ad440594d7103a2e14016809700321d3427480f700c62c345ac8c91001100b600c8b730d6a286c4308fd7279e554c016809781d22cda016c01916e61d34274800916b23674600856503aa025c0f74009984e1ad42ec80090059009e010802701532ecc00f403b8fda466a013c0190042009c95086fb003e01dc59b80a900760c9c42d86f10f1e1e444a280c516b20b5c064844318fe309466640c980322d6450d8b0d04b6230c0448abf022a1db408284b5245a14f2062c0190bb21b148778c3b0c06202c3b584b527d900ee00c8b850ade3434329803a815300640138b370042218412392a10df6007c3a68adb28421e240928337064e216c37883030c0a1ae43c787e90886258c000824e804f008400f8bb30032009c3d180770c5e02a45ac842b09ae0a7a054c01921de30ec015c80b01ee1daa013c021003e2ecc00c802104764a84274801f0e9a286c56d942110b60cdc378878f05021d5c3c8891b12c6013409f88ab095222441a483888043006403e80190042009c5c68b930152007a013c0190056008400f80271716284c20b80c516de22ec33982af11e222e44858b1f16121f5c04a843504b613245048395010606a403840c580322e2c00f841700ee00841c9800511724e6c58f87d701be022e26485fc80a7037c12f4027803200ac010805300fa1e7403b801f0726032406f85c7018a03d404580271c7e047424b40c580ee0e4c06f85c70f3a07dc31785cd019a0eec14d8259067e222c0628251193a502a064c79d00ee52dc0648a450bce20dc19d80271856131a013c61d004d03260fb862f0b9a032419d8c2b019b0e4c0a240c98c5e17341c9825b02b20f14332872480a70064029807c815b05f408c83cf08b619940ec4053803e0084015826f01821e7403b839301be171c0648053076a10ac30e80fd09c202b2029c0190e9a2d6438f805310ba2c343b5872906de243a064c1f70a26031400c9352818b0e4c06f8158818300645919427069610046c48e8d0bc6097418288a512ea335419c405380322d6438f805280570064010801f0056099c5c58a131a762b5c10f8417176222ec3eb80950fe61fc43398025141241bc1b28f3d114e18b404187470aea244c7f28b5480570064010807d00ee007c0158109076a10ac30e86130c2a137405680a90167006406040ad87260ea41f8840302fa3fdc25785f703ea04e4533402b803e00ac054cbb100ee0e4c3eb809501160014007402b803201dc1c9801f04ae2b6ca108b59018200ac19190710e96223c28583ff0936349c04580c91c7e17dc0bb81ad0e260fc2015c01910ba007c060807707261f5c059808b0a1600ac029cb0d0ed60d2463f9437199900ae00c87d7284201dc0158052811720dc264850f141202ac15b83a880a70064a108257166e43f450d80770a162e143a387df0936014c31885f701920da41a7826880a7006459b942115b6286c0988abf00da022c0668235117a29da015c01904ae00ac24d8747039e142a015c79b0c5e1734273802b0bee014c0a7846701ad01ee01288a680430064054801f00422e3402182d88043006406280a9003e001403d802100f901ee832827514262c7c20b8bb112161bc49cd87d70fe210d4222926f141214f43c8825b0af21b241ca829b11a604642c4818c804301dc010861d01ea009e3ce84e1106e3c647e48d9125aa01ec911861480430064002807701de1e2c01089f7015a105c2f392c280432ec404a87dd0bce0084013839913dd03be37d80050e9a01dc014811f00421b0c05681c1025902b62f78afa80431e7483282750b9a18bc2738bb10e9a) (ReplayFast.packedGroup 6 0x2ddc3eb87f10ce6014c45380df030a19b4276405380122bb420b8ce316ee001458d8bb110c201dc0348b510c3a019c14b873f00a629b45824067a0ca282c5d887f104ea1bac4a7809f139218b429e841722c2338c00282ef043217c4475825d088a224c688834f0aea1b240334069882e338c073406791a60a0c0b48a390a52197a01ac035009f10448a94035a0c61dcc393828f21be21bc4549150803f00640048b7d0e4e1dcc5c98af51436005413786fb00ee4784147801f006a2e2c1b18c4d18c6234c0e18443037a0e3a01ac0190f662bd450d8861004e013c5ac803507260ed40b280c0806b00643d987270ee60a3c8f08af514361bc43c7808511d625c4449803506920d3c586857d0526014c59b404f8e4e1dcc14791e110ba0082013c0190e4e1dcc50d834d0432004c2cc836517da1d1c0ca846080431dcc39384a51b8215f41a4814b1125007e00c8b7d1726286c9d98b85017a234c46a84b50d5e070c460896b003e2d6416b8612803f0a3c3c7896321de08142524015802a007c004928d0df601dc63b906500422dfc56e8727043e43846208417194a0bbc1b280250c3a18bc44888a716b62ce45fc81b68043007c00a800920ca4a3463b80210df6009c025905b23c2437c56b821f194a018c03d404b97662de2013c00920ca4a3463b800500ee009c025804f158e01d420b825d0e01013e30e86828097437c393828f23c2218483286fb009e087c34186311c761c0402583591561012e393804b0336050a027d065159a2174652886f0eae18f42ac402795a60cac65240158032008400f8009251a01dc8fe89eb15ee48ec5768ac321be334ca8b802715c2013c573861d002a018c1c983b51c56100a031ca4d22aa149200acaf7051e545c5618cd313d61ecc0298adf0eb60054a618c7f1c3e04d4365854a80a71874044809d1b1a0a6a027cae115ee0a3c5618cd313d6217443781850836387c71f88bb086a19cc33e85170a9241f403c4027803e2bdc004923b251a2bb414795171586334c4f580210f660f54a5b9535087a097470f854a8043007c00486fb004e0082018c8eb12f1009e04a8db3251a428c4f3811f15a9008604a800915ee2bb45778ac324664cb4469816b047a08e493e8a2f11722f7446a83d90dd9007e00c800916fa1c9c5c9942115b62bd450d928d0df601dc1918f8f23c20a3c00f802117160d8c82a8c4d18c635144698485038604ec1c7402180321ecc5be8adb28423e3c2af8727051e47843eb8af50df621840108b23004e21743788b5907260ed428b83f0804f1c8c4df87f508260cc48ed803302a204bc14040218032286c0138f171259007e00c8b7d1f1e157c3938b93051e478450d93b3017a2e1446988d51ff226443ec81c3094a019c4914009801200dc00f8bb3004100b612d84210786273a010c019003e2184010803c805332bca30823507963872010c019003e1e140148861001200dc03b8021005a013c424803100a6018c61181b9078203b4a1f8e5880c7006425a8849006e1be45ac90230bb21f54712860905561abc0769321086a018c591912508be2f941f9940d09b6138a031c34b1815014e00c88490f4603dc1058b0d086a0d24649404f803209bc37c874d0a162e143a28857043200ac44885d90bc2177c4758b590856308c03680ed166e15a4316804f1646006c5868a71209e21ea027c0190dba1be4486840b198a0f9455f843521e613fa015c019005500b600c803700ee1f5c9c480dd10921f3c51b89d9005a00c481181b918460f0459180ed00d22c32018c019195e518411a825b045a122c586402d803218bc3d1806d01ee32d426884d505461d9411a80a480430064430803715b650848138b85109202cc3028235195e1d9401884d508be3c34116401f805a008400f8009006e01dc027876f00a6091c0318bb080db1b746ce406380321be43eb809501ba21247e4825f2b8a082c3b186ab03921344175840480a723bc004404f8df600dc37c80050052047c4778b81163e21240dc841717622d548b087d70bb2282444986ab0692567a016c01f001200dc37c82310df200743f24021803e002401b8077000a2ec400c87d7012a00744248ad7163e141c3e7821f02de29b411683ed18be15fa00fc019001200dc37c8077171620fc00e850b003e23bc010878b166e0f7c5ac85d90057224c76583490905008600c802116e609bc5c5801d170a20fc50d86f90e861d1442b821900562c8c00d8b0d06921cd444985d911d602dc5ac841507be18b42508b36805700641378b8b107e286c37c8ecb0bb223ac5ac897907be2cdc25084010c5a11c4458402180322dcc5c5801d107e1be4010878b0e7e2cdc65e8b2300362c341a483df1449008600c8b8b003a2e143f087df04de286c37c88cf0e9a0084591801b161a0d2439a8893016e1054375862d0a7a24fc4c688eb0432004c3a382b909460c0429f843e804300645c5801d170a1f841378a1b0df20d2c76584010e6a176405b8b5907822c3200fc01900122e2c00e803715b6508400f8021004e2c8c00d8b0d082a2882013c40b1e45008600c8257006e2e2c00e850b28422b6c3a38b8506461f843ef8a1b0df21bac316893f131a008400d8b0d069231bc39a8893122a128c4758237257d008600c8172803f00644778b8a8013006400f80212b82)) (q (ReplayFast.packedGroup 6 0xeb4405883f0b8e04a40aa80390a0a1a7c22d843a8033004c13681f3000b0014477801304da001400e801b0136016c1d18018800b004c0358045091e01ac0228013075604a405280590a0a00ac136807700da01bc050806b014a004c136802b008a0eac094807700da18c401281cb000a17a403f804680d7004c39b8013076e3afc09280a915ee02945738aed00561bec136837310c201dc8bc806d15c612fc0d280a70d9a545c035406d8c6201b43d382a70d4201f2054c3af0025029e0d2828a814b004c136802b014a02d402240a58056004c0d8826c813b40347168700812f19dc59f40938b8e4af2041c09900bd01ee08c815a80eb0974491406d8b9a067a030c3b50962100c49083710c360464abe811680bf1f8c8cd85248027017c477801280bf00c400080250a0a0114642805f00c21d340008025008a141443080050bd2004c03b806d00b22ec40af87dd01ce01d2036c61d0856129c04481f908da0a6c65c813080c300042828045004a321402f80010a0a3214012804503960014036806100b2225c2f4801300ee01d43628bb1117619f403d407f9ada009203dc0070b59011e891807700f6116c08681f125e2011c0e8816f10f21c9203dc66d00f60a6c3e6807f1fee038203fc2f50b7101f62e687a700a207341538eb1210d01d61c9807280db000401281cb00d901ce06f816309620aea030c001004a011400285e9002601dc30e806101122ec43eb815f0cda02aca7282f880db057c45c40618a0a0094642805f925203c2009c0210002040c012802b0df219dc009401980320aa2029c0192469006e00c801a80970064305404780320a7201ec019023500ce00c8d228063006437f402b803201f2013c0191619009600c80728043006401e401f80322d2200ac019100d002600c8ada800f1fcc39d40018032002400a80010df2001c5be8b6b0cee357c5bc8013803a0daa003c019002a00f400c8001003a21843938773006e1be400a800918ee001c5b98b850056215c4488013082a079c24c83650902087c10c80310671004e00c86f90ee61c9c00e802b0bb222445c2885710c2004c591801b161a036c3ef862d11d608641228df70f6e0822009c773080232f424c821901c623ac28487df0c59001e04a8dff023e2db2000c019002a024c00c8015001221840038b7d16d62bb45bf800100322df420b8005194a2ec458d86730cee23c404a80211609001e00c8015001201dc3b98c77000e2e4c57b8b75000a38d48ce8ca505b22c94339867702c600441f8837106ee004c0ce829b0352075ca47846a802700645c98005164a105c31a82c5161e0ff421a8a3a800f00643b98727000e2bd45758c43235a553c380400780321dcc8f08727051e21840128b73235a1e44009800716b2007ca6885db0bba009c41d40138ee64784393828f235a1d5c4ba879112fa1e3c02f8061082a079c458821f1a923e3c1b287f50aea121466c40078ee64784393828f235a1e4449d800708260884943803320e20d3c7f791da800f1dcc8f08727051e46b43c8893b0a7a4904aad8047000e033c009404780322afc2fc877323c21c9c147879112761e3c0238891122a349c025844311aa10cc666404b80322c347e7857c808f006429e889306920d3c2ba8b0d02da0c4c6a58555096a1242012c861008e107c45d8069043e0092023c7730e4e310c38084470be100fe1bb82c08043020c0b186348003282c5b5934716a2358c8ce9065007e18b4292898d0042223444885db126608640008365008e1e2c49284a31e7222d43a440479122358c832919d0a4a24cc10c8365111a19a44e4803f03362ec48cf8489116a2382010c88126a9007e393889320c20d3c00c8b9314362d648f38881117d005600480770df6005437c8037003e1dcc0258c77004209d4036805320ca027c5d889650fe218b403f807516aa18740c182ef0a9a011a03fc4170ee6087c7c782ef06ca18bc2ba849d1665008600c80770012005401b801f0ee6012c63b87270df22e2c03f80210dba1874611861301da12d4a818c6707f2094c40b843503a63334586818302464eec59192ab03fa1eb47654021803209bc3b98b8b064e31dc39386f90df62d642ec8ecb112600ac8308b2306922c3422e808b0d56182c6fc871923c60a2459481af098a078c010408b88ba4ed4888407f80322e2c393803700ee2b6ca1083230166181455b9389046a08fc24d8b0d08ba10840c383950262052408685f70e321c3c47140538ee6001463b8b1f0ee601b2023c0470fce2002025c8ef0029007e00c8b7d11de012a00ac0190df6002400a826f003e014c01791fd18ee012c0368069171901b639390650fce357c4008c411172490410c8199024e26ba029c019003e005437d800900ee014c3b9872718ee310c0368af7000a0b645d88ca5164a1fc4339807f02c6229c06f83f1101219b41dd8b0f055a0a6a03fc77317621fc40028b25082e1c9c621826f04ea027c316896500ea2d6c30e82ef043223ac449834906c22c3c089808905f201ee33682ac80eb1dcc39385d920c2224c1a48575098637041fc824880db218413780698ee6478486f87271886019c89d84471c3e170c17b40678ee61c9c14791e10e02021420d897b1c2222ea029c01f00122dfc0048aed082e282c37d800519c641945d88ca51636) (ReplayFast.packedGroup 6 0xfa039d28d0df60014033c67300e60254032c077117101763c68aca8023058c008404f809e000202cc05907f5014620d8700809f1e6c02740478e5222dc0cc800507aa459c73a92411886019433489a112e2110c63f8c8b0f8a166c41383cc808b4a34023401f800a011400f404f8126116c0d3404798ee2b2c59f8b41235a541c669919d00ba1c0200ac0370002011c015889f002a2d2c000889f0242000444f826f10c2013c02880010f3a227c57e844318fe30ec35780751675013e000889f05da013c03c4015800200ac44f8047002a019c5a540158002005444f802680cf000444f801501d609bc430805198ee2bf45a086f114020e940334047806e00ac0288001113e04840008005008e025444f86fb11720dac03bd1672296071203ac6270215011e000920902c60e34008c011008e0b344dd4051800200ac44f83c900a21e9c00a86390b9a0de4115851f09260e3421780751d1e100a03ac3b50805013e00083c910e9011600081630089007e0028163003e0fec54483f7086a311c23788d50582074c405804e80bb244c6b1404f86e21f2402e84ec808b0b1c2f591870ff2146201fc00502c60fdc21a845b11ae0a6c357803e803f000400283ff230e22ecada87f90ce61522004c9fb15962d2c0048016802701dc50940058002227c00f8001000a004c477889f0089004e00286f9009e004c01b404f806e0004002801d113e3122013c773168100160028030801339f45654005800a0024040833b0bea00ac03a8b9b0282009c0068015009e235c357807d189101d60028b9b0282009c0998088802b00043ce8e4700ea38fc00a405d85e2000202bc5c70ec500260008005072e020404e86a500562a9400680090a5e028402b804f189220dc02e8533063a07c408681ed0722054c71f82610a1e035202ec3bb06ee0172050c001072e1e6c31c82770126119c29981f1021a10d40ab80d509a2363c3b1409d800202040028397013a2a9477b84650f76370c0888c2f014102760878000809f02043a68861162627ec0278b3b164e00d4058906300bd0206040800d0139009e1d28026813b00141d28afc810302040068005011f0edc5654081801a020404e800481030004040800d04de00ac430812501d60a5c5a08b4b23861c9c1478b2716761bec42e808e810300ac0068080813b0ee45574081800a09bc0c54009876e002203ccb41167646fc593406b91ae1b1459d405d8582100c0d08e96801f0204187831b03d5001601b8089000a003c02e800d238a2c4a02ec00300ba401a007c031000b00740068b4b001e003458990b310c21ecc002874d186e01ac45a9537087a3a3423d858b060a164203bc7e722cd00d65938b4b03822cea007c09b013a02a40028077006a20dc3e687cf2046003c27a876c801f001441b80a9006a1f3481182cd0f9e132405283a1001e01e41e280a68153003ca968005014a003c1da883709921f343e782cd00f2029e6d183f080f3143c053807928ce0af41f7829a814f143c0b88cc102e9029637c802a81430004207824d04c22a0c06a93fa80ef001441b86f9006a179c3ce804308d201dc0158e790d5e131a03ec8370f3a131a03bc79d106e1d8c38e8cb91b224b540ce922307de18540ec80c707e2053438d81a2806b000c01a805d00f900d6018809d000a01dc01a81cf011101de03b809d8fae01f200ac0010b9a18e41e480510456147c2b9801480ef01dc044c09500fb00341484075800217343cd8639079201441bc920505e6134403a80d5020d01de01a85cd000a1e6c19e8341106e1f3c62b904280eb171c957829a80e3000412d83bd03bd018604a805a806b00ac00e803480a7429c0574005806e003400280459e022c4a009c35b002619dc8e28b6e800b00040028039913e007a002c005003a23bc00280358df2025445b867706522c62012c2731505001601b8005001a2d2a002c00514162c6ca15840708fa22e4022800711ba11ea002c0050e4e1dcc63b8c432a2e00345898035013a009401c8701008b10f470f4025969e101c21e825d01a500160068b4b001a2d040128037000a00342fc877318ee418ca8b8035013a0112002c33b163627cc57c8773000a334c0958e1f21c61c02022cafd0e060d4409e4025804a00de006801e804b00345a5800d1682009437d85f90e4e1dcc86f8c772a2e0a3c0078035006e02540228771080e01d2022c0350df6437c01b87d7008a368c03040458c4602240a380fd0cda134c2678cc1022d00de3b98727188622dc4d788b8804b003400f800d004a4a3463b8b411696000414887f10fe617e4589809d006a150c07d8407059d0096006826f16821dcc14887e7168231dc0348b4a801b227c000400580a62c6c4f98b2510c201a2001c35d0003000400280d9004a0112000c003000a01f47fe803715e22bdc000839704da003475f873711862b9c61e82db10b6217435786c50e4601dc4d08393238a0cbc5708aef1ea201c204dc6f9006100965d9802480ff20343ed95a5292e37dc158406f9e1a012a001c06f00fe001406c80251766000a03fc06f000601f61d7800080df0014018406d876a0a92035c45122a1016e6ff8b3e80b30afc1c6404781be12c414d40398d9e114446b4019848a37dc1bf80f302b9004e3078b18800b004c13680050e9a006402280b90756))) (q (q (ReplayFast.packedGroup 6 0x2abc5a2803d1172106c20c83b9007619dc29e89c3000e2b2c6d28dd70b0220d41148180800f000445c841b13f62abc1dc86f90076106431689590a7a258429283ff00b6001413780071c822cec016801715f9001e002800704de212436e8bcf074e2f5457e92d5145600a2005c00d00061be400e8020800f00d427d40038062000c04a800d1172459c1b58199000e19ec20c8b4b1686026429240078006025400688b906d600bc000800b154a000c04a8009001a22e41b5819922ce2d0c5a58007233e1ca473a8aaf008e024410b92410a7a14944a18999001e2cec42e8933120e30fc7d187bc801f2bf42fc8053164e2cfc02491ad026d002e0018095001a22e41b5826f000f066404a916716862d2c8cf872905c2490429280651332002c100851c80072184004874d00021ecc0068011154a30a400f8015155e1bec5a58acb01ce28043788b3b214e2c9c0249155000e22dc45c867b0a7a18b44a8893d000611cc23c88d5001e243a003c7f10092001c31689a5127a24740018741130211dc46e401f8012001441b82f5004600aa008c001001200343d988610e9a09bc2f38043028230a40088afd13aa013c5008e1f02c2429c447835306aa2c9c8b9806501f1004600480430bce007a004c02500221be40048001001a2a9463b8501116e22e46ff867b0cfa2d145578b41159610643318da11b4a54cc29e862d030213c43c8893d03ba000a012c01100331be400e8095116e003447780968023002400880951b6600949cd88b7033231dc6218743248214f42928999006609aca0d951500321f14223844517ba06fc5c0403395ba2dfc5c69105170d0096008809500120094006804b116d006600c809916ed00960068b4b00120034012807300f100be37d8076802300c43d980090002003402280111c822d2c4fd8aaf16822b2c59d90df00962392008c00502c600bc008803307190116006800918ee011402588b711760b940288b4a8097018c5a54045800a058c017806d006700e488a402f801a2d2c00680258012011200cc6f10e01002600283d5001a002437c8019012a006c012939b116e066433d89fb168a2d045a18afd083219a44b8807e804b003400480190df20086477806080330034004801d0df209bc000800513f62abc5a285012a9a2d041dc803b1abe2eec33e95331172310c33183ff0a4a14f40328757040606bc44980190e3239041d38afc801300340198861001a09bc0008c77155e2d2c0048b40802b00045578097167e37245a54009877201a2000c037001a000400a80868003019c026800d005e000457e83a5116e19f44fd806b007622e420c86eb12a618b44b189590a7a14940048e4100421bec0928017235e0cdc6d28581087e11fc0f581b30d8e181a00bc8b908320e945158893216a24243308982800300540028001001a2d2c033800d00d6012c36289fb004a023c00b8aca804b0094685805480970034017c0091675009600480210df60054002802f009a0094006806700d627ec59d8acb168201ec0008afd018609f440b81808003006c22e80010e3201ba012c04d04de003402580750049012e0048015000a01f400d845d0116000438c804a80fb003400a8032805f0054017407b80d6002459d8b410bfe2d2a035c0151689009600a86f9001a00ca004c0210c4e0054002800d00ce0094035807b168a1094004407b80ce003400a806b168a09bc01280210c4e00144fd8afd074a03942128b4a80d70094033800d00421bec00a802f009a01ec5cd88b700d627ec5a2954d16820cdc6d287432832198c13f84f1014501ee026802500ce00341378075916e01ae00a802f0cf619f44fd8b4515fa55345a083a51776310c331853d00ca10fc2cd404d801a0054280402580420014012804d1dee01ec34a8a8280cf005404d4021802a0082001c00301a1019600182fe8003069c0004055a5ae0002026c24d000100fe00182228073108c0004035844e0002012c3bf0001005600a88ef000200e40008015003a1be444f806080470e340084015806e00345a5800d002a00945648035173600ac37d8005007e013445d88b706d60ffc3eb82e500ca20dc0b783f7086a008c61d80551675019663b805196821bc4028404d824a19f433d89fb15fa280437886eb0a4a110c63f895311aa07ac4fc403f800a01f456480050ce6004404a86fb00c900d6012802b002a218401f800d1696000400683bf009a019c3a68da7050a00d2033c001001a0efc142806a809b000400683bf000a19f433d806313f61d345008525013200d4126811108ca01ec1308f430b0d00fe00a8025159200ac0068b4b0df60014033803f0009009600a8075004a00345a584e910c20134286804f95fa167c59d404da51a018c45b809518ee1ecc5cd88bb05ca0494378841b000e1c0448c94d515a6243c026900511a9009603a802b002a0014027800d004a2d2c035d28d00c627ec45d806b168210642238050804b00041df824d1dee044403d802480c719ec4fd8acb1682334ca83806280eb00ac00a800d00ea2d2c0068079010222dc1b587d7039d020637d80050ce6004404a88b900ba025403b4079800a01e403ec8bb06d60ffc02cc16300b2004203cc0050ce647cc008c011000101d6002800d005600540278b4b00e70014039803f91760dac1ff81630c6a) (ReplayFast.packedGroup 3 0x1c04a800b001a09bc038836b117219cc1ff800500020504005874d155e2d2c5a18b3b13aa2bf4004885d1ab60ad4622808506a61f2a002c00b00e2000c3b7800509ae003c0be8056801f2a241fb8c4707e1001e00380048017000c0068026800f001c0154009888a3c6a001c003006d001e011803900b1000e000800500061be4006800b000e025400d805b0df622e445b81990cf6004c5578b4516862bf420c805f00120cdc18a817a8013001c04a800d0016000c00286f91172006c45b84190026027c4ad8b43168a361c57e914b145600fc05d82010081001e00580010012003400186f9119e1d343d9850113f6)) (q (ReplayFast.packedGroup 1 0x4001800d010d000600c800d0002001404a836b117219f420c89fb1696020c5a140058002002c00680030086179c02790a70241000600680030242) (ReplayFast.packedGroup 0 0x3404680370002000c006805c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441550 : (runProg 6 (evenMask 217) (s2441550,get4 s2441550 0) p2441550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h42 h44 h50 h58 h59 h61 h122 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u64 := (R u128 Z3264 128)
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
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2441550 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2800 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),Z3920,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1482 32),Z2188⟩,⟨⟨(R u7 Z295 7),(R u128 Z2900 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z977 u148 148),Z3995,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2345⟩,⟨⟨Z495,(R u128 (R Z3315 u96 96) 128),Z495,Z495⟩,⟨(R u7 Z1116 7),Z4068,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1830,Z2444⟩,⟨⟨(R Z627 u69 69),Z3602,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4158,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u7 Z1968 7),Z2656⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2818,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u50 Z863 50),Z3938,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1506,Z2253⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u122 (R Z2998 u114 114) 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z999,Z4013,Z999,Z999⟩,(R u50 Z1705 50),Z2368⟩,⟨⟨Z525,Z3372,Z525,Z525⟩,⟨(R u71 Z1153 71),Z4087,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1852,(R u128 Z2480 128)⟩,⟨⟨(R u70 Z668 70),Z3670,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1380 32),(R u71 Z2004 71),Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2838,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,(R Z3957 u42 42),Z909,Z909⟩,(R u32 Z1540 32),Z2272⟩,⟨⟨(R u65 Z396 65),(R u128 (R u122 Z3195 122) 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z4031,Z1041,Z1041⟩,Z1758,Z2392⟩,⟨⟨Z558,Z3422,Z558,Z558⟩,⟨Z1202,(R Z4117 u42 42),Z1202,Z1202⟩,Z1889,(R u50 Z2560 50)⟩,⟨⟨(R u7 Z704 7),Z3818,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1405,Z2042,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2859,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z939,Z3975,Z939,Z939⟩,Z1576,Z2304⟩,⟨⟨Z460,Z3257,Z460,Z460⟩,⟨(R u6 Z1074 6),Z4049,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1794,Z2416⟩,⟨⟨Z586,Z3500,Z586,Z586⟩,⟨Z1277,Z4135,Z1277,Z1277⟩,(R u6 Z1925 6),Z2639⟩,⟨⟨(R u32 Z749 32),Z3902,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1449 u157 157),(R u57 Z2083 57),(R u50 Z2760 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2805 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z814 u145 145),Z3924,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1486,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z302 71),(R u128 Z2905 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,Z3999,Z982,Z982⟩,(R u1 Z1649 1),(R Z2355 u42 42)⟩,⟨⟨Z503,Z3319,Z503,Z503⟩,⟨(R u7 Z1124 7),Z4073,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1834,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z638 6),Z3632,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1365,Z4162,Z1365,Z1365⟩,(R u7 Z1977 7),(R u50 Z2660 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2823,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3943,Z876,Z876⟩,Z1517,Z2257⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 (R u122 Z3091 122) 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1003,Z4017,Z1003,Z1003⟩,Z1724,Z2379⟩,⟨⟨Z529,Z3378,Z529,Z529⟩,⟨Z1163,Z4103,Z1163,Z1163⟩,Z1863,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u70 Z677 70),Z3701,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1385,Z2014,Z2693⟩⟩,⟨⟨⟨Z161,Z2843,Z161,Z161⟩,⟨Z919,Z3961,Z919,Z919⟩,Z1545,Z2277⟩,⟨⟨Z421,(R u128 Z3199 128),Z421,Z421⟩,⟨(R Z1051 u69 69),Z4036,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1769,Z2396⟩,⟨⟨Z563,Z3441,Z563,Z563⟩,⟨(R u57 Z1220 57),(R Z4121 u42 42),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1900 u69 69),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨(R u71 Z720 71),Z3824,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,Z2049,Z2736⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2875,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z948,Z3980,Z948,Z948⟩,(R Z1582 u96 96),(R Z2324 u105 105)⟩,⟨⟨Z472,(R u128 Z3293 128),Z472,Z472⟩,⟨(R u70 Z1089 70),Z4054,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1799,Z2421⟩,⟨⟨(R Z601 u5 5),Z3517,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1293 u58 58) u154 154),Z4139,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u70 Z1940 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u32 Z758 32),Z3906,(R u32 Z758 32),(R u32 Z758 32)⟩,(R (R Z1453 u61 61) u157 157),Z2156,(R u50 Z2765 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2809,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3930,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1491,Z2214⟩,⟨⟨(R u71 Z310 71),(R u57 Z2928 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z987,Z4005,Z987,Z987⟩,(R Z1661 u161 161),Z2359⟩,⟨⟨Z510,Z3325,Z510,Z510⟩,⟨(R u7 Z1130 7),Z4078,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1841,(R u128 Z2467 128)⟩,⟨⟨(R u6 Z647 6),Z3642,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4166,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2664⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2830,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z896 u114 114),Z3947,(R Z896 u114 114),(R Z896 u114 114)⟩,(R Z1531 u96 96),Z2262⟩,⟨⟨(R u1 Z373 1),(R u128 Z3097 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1025 u5 5),Z4022,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1744 u114 114),Z2383⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3385,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u32 Z1174 32),Z4108,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R Z1875 u5 5),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z688 7),Z3746,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1390,Z2022,(R Z2699 u114 114)⟩⟩,⟨⟨⟨Z187,Z2847,Z187,Z187⟩,⟨Z925,Z3967,Z925,Z925⟩,Z1550,Z2283⟩,⟨⟨(R Z446 u42 42),Z3231,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨Z1057,Z4040,Z1057,Z1057⟩,Z1775,Z2404⟩,⟨⟨Z569,Z3470,Z569,Z569⟩,⟨(R u57 Z1229 57),Z4126,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1912 6),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z3868,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1426 u96 96),Z2060,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z2884 u64 64) u184 184),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z952,Z3984,Z952,Z952⟩,(R u32 Z1589 32),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z478,(R u128 Z3301 128),Z478,Z478⟩,⟨(R u70 Z1097 70),Z4059,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1812,Z2427⟩,⟨⟨Z610,Z3524,Z610,Z610⟩,⟨(R Z1316 u89 89),Z4144,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1949 70),(R u50 Z2648 50)⟩,⟨⟨Z772,Z3910,Z772,Z772⟩,Z1462,Z2161,(R u50 Z2770 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2813,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z854 50),Z3934,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u32 Z1496 32),(R Z2221 u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u122 (R u121 Z2976 121) 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z994,Z4009,Z994,Z994⟩,(R (R Z1687 u105 105) u113 113),Z2363⟩,⟨⟨Z519,Z3352,Z519,Z519⟩,⟨(R u71 Z1146 71),Z4082,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1848,(R u128 Z2473 128)⟩,⟨⟨(R u6 Z653 6),Z3661,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1376 32),(R u71 Z1999 71),Z2678⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2834,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3951,Z902,Z902⟩,(R u32 Z1536 32),Z2267⟩,⟨⟨(R u1 Z382 1),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1034,Z4027,Z1034,Z1034⟩,Z1749,Z2387⟩,⟨⟨Z554,Z3412,Z554,Z554⟩,⟨Z1186,Z4112,Z1186,Z1186⟩,Z1881,(R u50 Z2542 50)⟩,⟨⟨(R u7 Z697 7),Z3756,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1394 32),Z2033,Z2712⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2854,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3971,Z931,Z931⟩,Z1571,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z453,(R (R (R Z3236 u59 59) u64 64) u191 191),Z453,Z453⟩,⟨(R u6 Z1067 6),Z4045,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1783,Z2412⟩,⟨⟨Z577,Z3491,Z577,Z577⟩,⟨(R u57 Z1235 57),Z4130,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1920 6),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z735,Z3898,Z735,Z735⟩,Z1430,(R u57 Z2076 57),(R u50 Z2754 50)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 Z2893 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z972 u148 148),Z3991,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u32 Z1601 32),Z2333⟩,⟨⟨Z486,(R u128 Z3311 128),Z486,Z486⟩,⟨(R u70 Z1103 70),Z4063,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1825 u44 44) u164 164),Z2434⟩,⟨⟨Z618,Z3547,Z618,Z618⟩,⟨Z1339,Z4154,Z1339,Z1339⟩,Z1958,Z2652⟩,⟨⟨(R Z790 u96 96),Z3916,(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1478 u125 125),Z2170,Z2782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2801 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z800 1),Z3921,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1483 32),(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z296 7),(R u128 Z2902 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z979,Z3996,Z979,Z979⟩,Z1640,(R Z2351 u42 42)⟩,⟨⟨Z496,(R u128 (R Z3316 u96 96) 128),Z496,Z496⟩,⟨(R u7 Z1118 7),Z4069,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1831,Z2450⟩,⟨⟨(R Z628 u69 69),Z3609,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1353,Z4159,Z1353,Z1353⟩,(R u7 Z1973 7),Z2657⟩⟩,⟨⟨⟨Z35,Z2819,Z35,Z35⟩,⟨Z866,Z3940,Z866,Z866⟩,Z1512,Z2254⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3052,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1000,Z4014,Z1000,Z1000⟩,(R Z1715 u42 42),Z2376⟩,⟨⟨Z526,Z3373,Z526,Z526⟩,⟨(R u71 Z1155 71),Z4088,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1857,(R u128 Z2481 128)⟩,⟨⟨(R u70 Z670 70),Z3689,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1381 32),Z2005,Z2683⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2839,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,(R Z3958 u42 42),Z911,Z911⟩,(R u32 Z1541 32),Z2274⟩,⟨⟨(R u65 Z399 65),(R u128 (R u122 Z3196 122) 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,Z4032,Z1043,Z1043⟩,Z1760,Z2393⟩,⟨⟨Z559,Z3424,Z559,Z559⟩,⟨(R Z1210 u96 96),(R Z4118 u42 42),(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1890,(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨(R u7 Z706 7),Z3820,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,Z2043,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2862,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z942,Z3976,Z942,Z942⟩,Z1578,Z2306⟩,⟨⟨Z463,(R (R Z3263 u123 123) u125 125),Z463,Z463⟩,⟨(R u6 Z1076 6),Z4051,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1795,Z2418⟩,⟨⟨Z590,Z3501,Z590,Z590⟩,⟨Z1286,Z4136,Z1286,Z1286⟩,(R Z1926 u166 166),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u32 Z751 32),Z3903,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1450 u61 61) u157 157),(R Z2086 u42 42),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2806,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3927,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z303 71),Z2908,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z983,Z4000,Z983,Z983⟩,(R u1 Z1650 1),Z2356⟩,⟨⟨Z504,Z3320,Z504,Z504⟩,⟨(R u7 Z1126 7),Z4074,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1837,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z641 6),Z3633,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1369 u89 89),Z4163,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u7 Z1978 7),(R u50 Z2661 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2824,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3944,Z882,Z882⟩,(R Z1528 u96 96),Z2258⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u122 Z3092 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1004,Z4018,Z1004,Z1004⟩,Z1730,Z2380⟩,⟨⟨Z532,Z3380,Z532,Z532⟩,⟨(R u32 Z1168 32),Z4104,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1866,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u70 Z679 70),Z3703,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1386 32),Z2016,(R Z2694 u114 114)⟩⟩,⟨⟨⟨Z162,Z2844,Z162,Z162⟩,⟨Z921,Z3962,Z921,Z921⟩,Z1546,Z2278⟩,⟨⟨Z424,(R u128 Z3200 128),Z424,Z424⟩,⟨(R Z1053 u69 69),(R Z4037 u42 42),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1772,Z2398⟩,⟨⟨Z564,Z3443,Z564,Z564⟩,⟨(R u57 Z1223 57),(R Z4122 u42 42),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1901 u69 69),(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨(R u71 Z721 71),Z3825,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,Z2051,Z2742⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z2880 u64 64) u184 184),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z949,Z3981,Z949,Z949⟩,(R Z1583 u96 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z473,(R u128 Z3295 128),Z473,Z473⟩,⟨(R u70 Z1091 70),Z4055,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1800,Z2422⟩,⟨⟨(R Z602 u5 5),Z3519,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1294 u58 58) u154 154),Z4141,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R u70 Z1941 70),(R Z2645 u123 123)⟩,⟨⟨Z761,Z3907,Z761,Z761⟩,(R (R Z1454 u61 61) u157 157),(R u122 Z2157 122),(R u50 Z2766 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3931,Z845,Z845⟩,(R u32 Z1492 32),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u71 Z311 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z989,Z4006,Z989,Z989⟩,(R u65 Z1670 65),Z2360⟩,⟨⟨Z512,Z3327,Z512,Z512⟩,⟨(R u71 Z1139 71),(R Z4079 u42 42),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1843,Z2468⟩,⟨⟨(R u6 Z648 6),Z3644,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1373 u123 123),Z4167,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1993 71),Z2665⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2831,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z897 u114 114),Z3948,(R Z897 u114 114),(R Z897 u114 114)⟩,(R Z1533 u96 96),Z2264⟩,⟨⟨(R u1 Z376 1),Z3158,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1027 u5 5),Z4023,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1745 u114 114),Z2384⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3386,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1176,Z4109,Z1176,Z1176⟩,(R Z1876 u5 5),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z691 7),Z3749,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1391,Z2023,Z2700⟩⟩,⟨⟨⟨Z188,Z2849,Z188,Z188⟩,⟨Z926,Z3968,Z926,Z926⟩,Z1552,Z2287⟩,⟨⟨Z448,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z448,Z448⟩,⟨(R u6 Z1060 6),Z4042,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1777,Z2409⟩,⟨⟨Z574,Z3472,Z574,Z574⟩,⟨(R u57 Z1231 57),Z4127,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1914 6),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),Z3895,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1427 u96 96),Z2061,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z2885 u64 64) u184 184),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z953,Z3986,Z953,Z953⟩,(R u32 Z1590 32),Z2329⟩,⟨⟨Z480,(R u128 Z3302 128),Z480,Z480⟩,⟨(R u70 Z1099 70),Z4060,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1820 u44 44) u164 164),Z2430⟩,⟨⟨Z612,Z3525,Z612,Z612⟩,⟨Z1322,Z4145,Z1322,Z1322⟩,(R u70 Z1950 70),(R u50 Z2649 50)⟩,⟨⟨Z778,Z3911,Z778,Z778⟩,Z1468,(R u122 Z2162 122),(R u50 Z2771 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2814,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3935,Z856,Z856⟩,(R u32 Z1497 32),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z315,(R u122 (R u121 Z2978 121) 122),Z315,Z315⟩,⟨Z995,Z4010,Z995,Z995⟩,Z1693,Z2365⟩,⟨⟨Z521,Z3353,Z521,Z521⟩,⟨(R u71 Z1148 71),Z4084,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1849,Z2474⟩,⟨⟨(R u70 Z661 70),Z3663,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1377,(R u71 Z2000 71),Z2679⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z3952,Z903,Z903⟩,(R u32 Z1537 32),Z2268⟩,⟨⟨(R u1 Z383 1),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1035,Z4028,Z1035,Z1035⟩,Z1751,Z2388⟩,⟨⟨Z555,Z3413,Z555,Z555⟩,⟨Z1190,(R Z4113 u42 42),Z1190,Z1190⟩,Z1883,(R u50 Z2548 50)⟩,⟨⟨(R u7 Z700 7),Z3757,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1395,Z2034,Z2713⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2855,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z933,Z3972,Z933,Z933⟩,Z1572,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z454,(R u128 Z3245 128),Z454,Z454⟩,⟨(R u6 Z1069 6),Z4046,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1784,Z2413⟩,⟨⟨Z578,Z3495,Z578,Z578⟩,⟨Z1237,Z4131,Z1237,Z1237⟩,(R u6 Z1921 6),Z2626⟩,⟨⟨Z739,Z3899,Z739,Z739⟩,Z1434,(R u57 Z2078 57),Z2755⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 Z2894 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z973 u148 148),Z3992,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2337⟩,⟨⟨Z487,(R u128 (R Z3312 u96 96) 128),Z487,Z487⟩,⟨Z1105,Z4065,Z1105,Z1105⟩,Z1826,Z2435⟩,⟨⟨Z619,Z3550,Z619,Z619⟩,⟨(R (R Z1344 u59 59) u155 155),Z4155,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u7 Z1962 7),Z2653⟩,⟨⟨(R Z791 u96 96),(R Z3917 u42 42),(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R Z1479 u89 89) u125 125),Z2181,Z2783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2802 u114 114),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3922,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1484 32),(R (R Z2192 u44 44) u171 171)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 Z2903 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z980,Z3997,Z980,Z980⟩,(R u1 Z1644 1),(R Z2352 u42 42)⟩,⟨⟨Z500,Z3317,Z500,Z500⟩,⟨(R u7 Z1120 7),Z4071,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1832,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z633,Z3611,Z633,Z633⟩,⟨Z1354,Z4160,Z1354,Z1354⟩,(R u7 Z1974 7),(R u50 Z2658 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2820,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3941,Z872,Z872⟩,Z1513,Z2255⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 (R u122 Z3089 122) 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1001,Z4015,Z1001,Z1001⟩,Z1720,Z2377⟩,⟨⟨Z527,Z3375,Z527,Z527⟩,⟨(R u71 Z1156 71),Z4089,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1858,Z2483⟩,⟨⟨(R u70 Z673 70),Z3690,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1382 32),Z2011,Z2690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2840,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z3959,Z913,Z913⟩,(R u32 Z1543 32),Z2275⟩,⟨⟨(R u65 Z405 65),(R u128 (R u122 Z3197 122) 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1045,Z4033,Z1045,Z1045⟩,Z1763,Z2394⟩,⟨⟨Z560,Z3425,Z560,Z560⟩,⟨(R Z1213 u96 96),(R Z4119 u42 42),(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1892,(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨(R u71 Z714 71),Z3821,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1410,Z2045,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2863,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z945,Z3977,Z945,Z945⟩,Z1579,Z2317⟩,⟨⟨Z466,(R u128 Z3291 128),Z466,Z466⟩,⟨(R u6 Z1077 6),(R Z4052 u42 42),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1797,Z2419⟩,⟨⟨Z596,Z3505,Z596,Z596⟩,⟨(R (R Z1291 u58 58) u154 154),Z4137,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R u70 Z1935 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z752,Z3904,Z752,Z752⟩,(R (R Z1451 u61 61) u157 157),Z2154,Z2762⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2807,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3928,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,Z2203⟩,⟨⟨(R u71 Z308 71),(R u57 Z2926 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z984,Z4003,Z984,Z984⟩,(R u1 Z1653 1),Z2357⟩,⟨⟨Z506,Z3321,Z506,Z506⟩,⟨(R u7 Z1127 7),Z4075,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1838,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z642 6),Z3635,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4164,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z1979 u167 167),(R u50 Z2662 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2828,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z894 u114 114),Z3945,(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1529 u96 96),Z2259⟩,⟨⟨Z368,(R u122 Z3094 122),Z368,Z368⟩,⟨Z1005,Z4020,Z1005,Z1005⟩,(R Z1742 u114 114),Z2381⟩,⟨⟨Z535,Z3382,Z535,Z535⟩,⟨Z1170,Z4105,Z1170,Z1170⟩,Z1869,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z682,Z3742,Z682,Z682⟩,(R u32 Z1387 32),Z2017,(R Z2695 u114 114)⟩⟩,⟨⟨⟨Z163,Z2845,Z163,Z163⟩,⟨Z923,Z3963,Z923,Z923⟩,Z1547,Z2280⟩,⟨⟨Z433,(R u122 Z3202 122),Z433,Z433⟩,⟨(R Z1055 u69 69),Z4038,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1773,Z2399⟩,⟨⟨Z566,Z3445,Z566,Z566⟩,⟨(R u57 Z1225 57),Z4123,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1902 u69 69),Z2594⟩,⟨⟨(R u71 Z723 71),Z3854,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1423 u96 96),Z2054,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z2881 u64 64) u184 184),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z950,Z3982,Z950,Z950⟩,(R Z1584 u96 96),(R Z2326 u125 125)⟩,⟨⟨Z474,(R u128 Z3296 128),Z474,Z474⟩,⟨(R u70 Z1093 70),Z4057,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1803,Z2424⟩,⟨⟨Z607,Z3521,Z607,Z607⟩,⟨(R (R Z1295 u58 58) u154 154),Z4142,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u70 Z1944 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z766,Z3908,Z766,Z766⟩,Z1456,(R u122 Z2159 122),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3932,Z847,Z847⟩,(R u32 Z1493 32),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u71 Z312 71),(R u122 (R u121 Z2973 121) 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z4007,Z990,Z990⟩,(R u65 Z1673 65),Z2361⟩,⟨⟨Z513,Z3328,Z513,Z513⟩,⟨(R u71 Z1142 71),Z4080,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1846,(R u128 Z2469 128)⟩,⟨⟨(R u6 Z650 6),Z3645,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1994 71),Z2666⟩⟩,⟨⟨⟨Z88,Z2832,Z88,Z88⟩,⟨Z898,Z3949,Z898,Z898⟩,Z1534,Z2265⟩,⟨⟨(R u1 Z377 1),Z3178,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1031,Z4024,Z1031,Z1031⟩,Z1746,Z2385⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3388,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u32 Z1178 32),Z4110,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R Z1878 u5 5),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z694 7),Z3750,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1392 32),Z2025,Z2703⟩⟩,⟨⟨⟨Z189,Z2850,Z189,Z189⟩,⟨Z928,Z3969,Z928,Z928⟩,Z1553,Z2289⟩,⟨⟨Z450,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z450,Z450⟩,⟨(R u6 Z1063 6),Z4043,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1778,Z2410⟩,⟨⟨Z575,Z3488,Z575,Z575⟩,⟨(R u57 Z1232 57),Z4128,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1915 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z730 71),Z3896,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,Z2062,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z2887 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z957,Z3987,Z957,Z957⟩,(R u32 Z1593 32),Z2331⟩,⟨⟨Z481,(R u128 Z3304 128),Z481,Z481⟩,⟨(R u70 Z1100 70),Z4061,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1823 u44 44) u164 164),Z2432⟩,⟨⟨Z613,Z3545,Z613,Z613⟩,⟨Z1334,Z4146,Z1334,Z1334⟩,(R u70 Z1951 70),(R u50 Z2650 50)⟩,⟨⟨(R Z786 u96 96),Z3912,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R Z1476 u89 89) u125 125),(R u122 Z2163 122),Z2777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2815,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z858 50),Z3936,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1499,Z2250⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u122 (R u121 Z2979 121) 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z996,Z4011,Z996,Z996⟩,(R u50 Z1696 50),Z2366⟩,⟨⟨Z522,Z3355,Z522,Z522⟩,⟨(R u71 Z1150 71),Z4085,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1850,(R u128 Z2475 128)⟩,⟨⟨(R u70 Z664 70),Z3666,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1378,(R u71 Z2002 71),Z2680⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2836,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3955,Z905,Z905⟩,(R u32 Z1538 32),Z2269⟩,⟨⟨(R u1 Z386 1),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1037,Z4029,Z1037,Z1037⟩,Z1752,Z2389⟩,⟨⟨Z556,Z3415,Z556,Z556⟩,⟨Z1193,(R Z4114 u42 42),Z1193,Z1193⟩,Z1884,(R u50 Z2551 50)⟩,⟨⟨(R u7 Z701 7),Z3811,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1403,Z2035,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2856,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z935,Z3973,Z935,Z935⟩,Z1573,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z457,(R u128 Z3246 128),Z457,Z457⟩,⟨(R u6 Z1071 6),Z4047,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1786,Z2414⟩,⟨⟨Z579,Z3496,Z579,Z579⟩,⟨Z1269,Z4132,Z1269,Z1269⟩,(R u6 Z1923 6),Z2627⟩,⟨⟨(R u32 Z745 32),Z3900,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1439,(R u57 Z2080 57),(R u50 Z2758 50)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 Z2896 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z975 u148 148),(R Z3993 u42 42),(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2339⟩,⟨⟨Z490,(R u128 (R Z3313 u96 96) 128),Z490,Z490⟩,⟨Z1110,(R Z4066 u42 42),Z1110,Z1110⟩,Z1828,Z2437⟩,⟨⟨Z622,Z3555,Z622,Z622⟩,⟨(R (R Z1345 u59 59) u155 155),Z4156,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u7 Z1965 7),Z2654⟩,⟨⟨Z792,(R Z3918 u42 42),Z792,Z792⟩,(R (R Z1480 u89 89) u125 125),Z2183,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2804 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z806 1),Z3923,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1485 32),(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z301 71),Z2904,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z981,Z3998,Z981,Z981⟩,(R u1 Z1647 1),(R Z2354 u42 42)⟩,⟨⟨Z501,Z3318,Z501,Z501⟩,⟨(R u7 Z1122 7),Z4072,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1833,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z635 6),Z3613,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1356,Z4161,Z1356,Z1356⟩,(R u7 Z1976 7),(R u50 Z2659 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2821,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3942,Z873,Z873⟩,Z1516,Z2256⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 (R u122 Z3090 122) 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1002,Z4016,Z1002,Z1002⟩,Z1721,Z2378⟩,⟨⟨Z528,Z3376,Z528,Z528⟩,⟨Z1158,(R Z4102 u42 42),Z1158,Z1158⟩,Z1860,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u70 Z676 70),Z3696,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1384,Z2013,Z2692⟩⟩,⟨⟨⟨Z141,Z2841,Z141,Z141⟩,⟨Z916,Z3960,Z916,Z916⟩,(R u32 Z1544 32),Z2276⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u128 Z3198 128),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1048,Z4034,Z1048,Z1048⟩,Z1768,Z2395⟩,⟨⟨Z561,Z3427,Z561,Z561⟩,⟨(R Z1214 u96 96),(R Z4120 u42 42),(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1895,(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨(R u71 Z717 71),Z3823,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1411,Z2048,Z2729⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2869,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z947,Z3978,Z947,Z947⟩,(R Z1581 u96 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z468,(R u128 Z3292 128),Z468,Z468⟩,⟨(R u70 Z1086 70),Z4053,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1798,Z2420⟩,⟨⟨Z599,Z3506,Z599,Z599⟩,⟨(R (R Z1292 u58 58) u154 154),Z4138,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R u70 Z1938 70),(R Z2643 u113 113)⟩,⟨⟨(R u32 Z755 32),Z3905,(R u32 Z755 32),(R u32 Z755 32)⟩,(R (R Z1452 u61 61) u157 157),(R u122 Z2155 122),(R u50 Z2764 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2808,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3929,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,Z2205⟩,⟨⟨(R u71 Z309 71),(R u57 Z2927 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z986,Z4004,Z986,Z986⟩,(R u1 Z1655 1),Z2358⟩,⟨⟨Z507,Z3323,Z507,Z507⟩,⟨(R u7 Z1129 7),Z4076,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1839,(R u128 Z2464 128)⟩,⟨⟨(R u6 Z644 6),Z3641,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4165,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1988 71),(R u50 Z2663 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2829,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z895 u114 114),Z3946,(R Z895 u114 114),(R Z895 u114 114)⟩,(R Z1530 u96 96),Z2260⟩,⟨⟨(R u1 Z370 1),(R u128 Z3095 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1022,(R Z4021 u42 42),Z1022,Z1022⟩,(R Z1743 u114 114),Z2382⟩,⟨⟨Z538,Z3384,Z538,Z538⟩,⟨(R u32 Z1172 32),Z4107,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R Z1874 u5 5),(R u57 Z2499 57)⟩,⟨⟨Z686,Z3743,Z686,Z686⟩,(R u32 Z1388 32),Z2019,(R Z2697 u114 114)⟩⟩,⟨⟨⟨Z164,Z2846,Z164,Z164⟩,⟨Z924,Z3964,Z924,Z924⟩,Z1549,Z2281⟩,⟨⟨(R Z443 u42 42),Z3211,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R Z1056 u69 69),Z4039,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1774,Z2401⟩,⟨⟨Z567,Z3446,Z567,Z567⟩,⟨(R u57 Z1226 57),Z4124,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1905,Z2610⟩,⟨⟨(R u71 Z726 71),Z3866,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1424 u96 96),Z2059,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z2883 u64 64) u184 184),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z3983,Z951,Z951⟩,(R Z1585 u96 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z477,(R u128 Z3298 128),Z477,Z477⟩,⟨(R u70 Z1095 70),Z4058,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1806,Z2425⟩,⟨⟨Z609,Z3522,Z609,Z609⟩,⟨(R u122 Z1308 122),Z4143,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R u70 Z1946 70),Z2647⟩,⟨⟨Z769,Z3909,Z769,Z769⟩,Z1457,(R u122 Z2160 122),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2812,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u50 Z849 50),Z3933,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u32 Z1494 32),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 Z313 71),(R u122 (R u121 Z2975 121) 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z992,Z4008,Z992,Z992⟩,(R u65 Z1679 65),Z2362⟩,⟨⟨Z516,Z3351,Z516,Z516⟩,⟨(R u71 Z1144 71),Z4081,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1847,(R u128 Z2471 128)⟩,⟨⟨(R u6 Z651 6),Z3651,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1375,(R u71 Z1997 71),Z2667⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3950,Z900,Z900⟩,(R u32 Z1535 32),Z2266⟩,⟨⟨(R u1 Z379 1),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1032,Z4026,Z1032,Z1032⟩,Z1748,Z2386⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3390,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u32 Z1181 32),Z4111,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1880,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z695 7),Z3754,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1393 32),Z2028,Z2704⟩⟩,⟨⟨⟨Z190,Z2853,Z190,Z190⟩,⟨Z929,Z3970,Z929,Z929⟩,Z1560,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z451,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z451,Z451⟩,⟨(R u6 Z1065 6),Z4044,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1780,Z2411⟩,⟨⟨Z576,Z3489,Z576,Z576⟩,⟨(R u57 Z1234 57),Z4129,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1918 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z732 71),Z3897,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1429,Z2063,Z2753⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z2890 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z958,Z3988,Z958,Z958⟩,(R u32 Z1595 32),Z2332⟩,⟨⟨Z484,(R u128 Z3307 128),Z484,Z484⟩,⟨(R u70 Z1102 70),Z4062,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1824 u44 44) u164 164),Z2433⟩,⟨⟨Z616,Z3546,Z616,Z616⟩,⟨Z1336,Z4153,Z1336,Z1336⟩,Z1952,(R u50 Z2651 50)⟩,⟨⟨(R Z789 u96 96),Z3915,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R Z1477 u89 89) u125 125),(R Z2165 u105 105),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2817,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 Z860 50),Z3937,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1500,Z2251⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 (R u121 Z2982 121) 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z998,Z4012,Z998,Z998⟩,(R u50 Z1699 50),Z2367⟩,⟨⟨Z524,Z3359,Z524,Z524⟩,⟨(R u71 Z1152 71),Z4086,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1851,(R u128 Z2477 128)⟩,⟨⟨(R u70 Z667 70),Z3668,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1379,(R u71 Z2003 71),Z2681⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z3956,Z907,Z907⟩,(R u32 Z1539 32),Z2270⟩,⟨⟨(R Z391 u137 137),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1039,Z4030,Z1039,Z1039⟩,Z1754,Z2390⟩,⟨⟨Z557,Z3417,Z557,Z557⟩,⟨Z1196,(R Z4115 u42 42),Z1196,Z1196⟩,Z1886,(R u50 Z2554 50)⟩,⟨⟨(R u7 Z703 7),Z3817,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1404,Z2038,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2857,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z937,Z3974,Z937,Z937⟩,Z1575,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z459,(R u128 Z3247 128),Z459,Z459⟩,⟨(R u6 Z1073 6),Z4048,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1789,Z2415⟩,⟨⟨Z580,Z3498,Z580,Z580⟩,⟨Z1274,Z4134,Z1274,Z1274⟩,(R u6 Z1924 6),Z2630⟩,⟨⟨Z746,Z3901,Z746,Z746⟩,Z1440,(R u57 Z2081 57),(R u50 Z2759 50)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u128 Z2899 128),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z976 u148 148),(R Z3994 u42 42),(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2343⟩,⟨⟨Z493,(R u128 (R Z3314 u96 96) 128),Z493,Z493⟩,⟨(R u7 Z1113 7),Z4067,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1829,Z2439⟩,⟨⟨Z625,Z3560,Z625,Z625⟩,⟨(R (R Z1346 u59 59) u155 155),Z4157,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u7 Z1967 7),Z2655⟩,⟨⟨(R u1 Z795 1),Z3919,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,Z2185,Z2788⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441550 ok2441550)
