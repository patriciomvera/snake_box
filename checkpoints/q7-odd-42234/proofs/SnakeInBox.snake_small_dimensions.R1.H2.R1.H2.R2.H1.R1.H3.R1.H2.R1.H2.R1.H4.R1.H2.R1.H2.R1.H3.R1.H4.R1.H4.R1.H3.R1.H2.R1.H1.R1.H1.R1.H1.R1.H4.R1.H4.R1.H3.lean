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
private def s2474881 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 68726725247036) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 117659958689846) (lf 29140078370853) (lf 29140078370853)) (lf 95509714816837451367415836) (lf 8389369947)) (node (node (lf 385055) (lf 3211543) (lf 385055) (lf 385055)) (lf 8560081976655523119240) (lf 5167947843) (lf 7181459491)) (node (node (lf 84023517546408279848181766) (lf 1089553) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 12819226795) (lf 58829979639883) (lf 1117024664621465800)) (node (node (lf 4093878293) (lf 11274616849) (lf 4093878293) (lf 4093878293)) (lf 3825655861) (lf 132505178595529) (lf 69826438291535))) (node (node (node (lf 73733) (lf 69826371108926) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 139650460008506) (lf 30239724216359) (lf 30239724216359)) (lf 4228309039) (lf 138553297944780)) (node (node (lf 401425) (lf 3162411) (lf 401425) (lf 401425)) (lf 129205167038635) (lf 56630687899719) (lf 61029808136231)) (node (node (lf 13745439023113) (lf 14630469637) (lf 13745439023113) (lf 13745439023113)) (lf 132503030849705) (lf 1679437) (lf 130307900137643)) (node (node (lf 2214846491) (lf 15704342545) (lf 2214846491) (lf 2214846491)) (lf 8120639529) (lf 5570600981) (lf 131407411994799))) (node (node (node (lf 1630343) (lf 3162371) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 126458467762266) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866527) (lf 69825364451407)) (node (node (lf 10134659219) (lf 3227975) (lf 10134659219) (lf 10134659219)) (lf 7315267629) (lf 127008023044291) (lf 130857387475110)) (node (node (lf 7969822190145161576596) (lf 1105937) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1482805) (lf 15906611405) (lf 8389533805)) (node (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (lf 34638710399027) (lf 122060287959238) (lf 16175194345))) (node (node (node (lf 630829) (lf 3244301) (lf 630829) (lf 630829)) (node (lf 3837174995301750325284) (lf 138554572243056) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 34088618950688) (lf 6376103969)) (node (node (lf 99516339626131) (lf 3195245) (lf 99516339626131) (lf 99516339626131)) (lf 1433647) (lf 119311039013063) (lf 7047028777)) (node (node (lf 120407194837147) (lf 14630469639) (lf 120407194837147) (lf 120407194837147)) (lf 34638307581975) (lf 16040730831) (lf 1135039063399170220)) (node (node (lf 2885984291) (lf 136350717116456) (lf 2885984291) (lf 2885984291)) (lf 103366643761306) (lf 423388948615217178) (lf 2072757)))) (node (node (node (node (lf 9518817198302440767492) (lf 2072765) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 131953610063926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021037) (lf 6241869853)) (node (node (lf 1433745) (lf 3162395) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 598085) (lf 7315726405)) (node (node (lf 100615985504407) (lf 11274616837) (lf 100615985504407) (lf 100615985504407)) (lf 16040583343) (lf 12175328519692063703115) (lf 1925227)) (node (node (lf 10805813403) (lf 12214255633) (lf 10805813403) (lf 10805813403)) (lf 3825655849) (lf 1080978823360086160) (lf 110621361574202983892762670))) (node (node (node (lf 1122437) (lf 17114587327) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 128656283091016) (lf 56628003266595) (lf 56628003266595)) (lf 8523341855) (lf 6376087639)) (node (node (lf 1450129) (lf 3178801) (lf 1450129) (lf 1450129)) (lf 129205167022243) (lf 56630687948871) (lf 468430992672604198)) (node (node (lf 252215324504653832) (lf 15704342533) (lf 252215324504653832) (lf 252215324504653832)) (lf 1080961229026295952) (lf 6241787981) (lf 1071986469458493610)) (node (node (lf 2080595991) (lf 16643981329) (lf 2080595991) (lf 2080595991)) (lf 101717107974297) (lf 5503483924) (lf 140203773452463))) (node (node (node (lf 79791760533807327459983364) (lf 3227907) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 138553095848026) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1144019321196298414) (lf 105785658223678075989245982)) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (lf 3984766962290204688420) (lf 8486466157489704943750) (lf 7047274569)) (node (node (lf 1269787) (lf 11274616839) (lf 1269787) (lf 1269787)) (lf 29140480991253) (lf 5436465223) (lf 8389500973)) (node (node (lf 1318945) (lf 136349643374616) (lf 1318945) (lf 1318945)) (lf 2287666513556575436826) (lf 122060220711062) (lf 16175177937))) (node (node (node (lf 1679505) (lf 3162383) (lf 1679505) (lf 1679505)) (node (lf 92919941079177) (lf 139654889193596) (lf 92919941079177) (lf 92919941079177)) (lf 5033730115) (lf 6308986912)) (node (node (lf 1237015) (lf 3244399) (lf 1237015) (lf 1237015)) (lf 7449485359) (lf 119310502125705) (lf 66527500509225)) (node (node (lf 102815008776339) (lf 15704342535) (lf 102815008776339) (lf 102815008776339)) (lf 279253966913847318) (lf 14966972615) (lf 62129856929871)) (node (node (lf 6644097059) (lf 102266661453876) (lf 6644097059) (lf 6644097059)) (lf 4094124077) (lf 122610379350171) (lf 2040025)))) (node (node (node (node (lf 1204359) (lf 16980484285) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 109963645616186) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429913244) (lf 1024093)) (node (node (lf 1695879) (lf 3178789) (lf 1695879) (lf 1695879)) (lf 58827831861283) (lf 109964384813188) (lf 57181181870116)) (node (node (lf 118208171532435) (lf 12214255621) (lf 118208171532435) (lf 118208171532435)) (lf 62125695688745) (lf 129206375243971) (lf 61030076801067)) (node (node (lf 10805813397) (lf 13422362641) (lf 10805813397) (lf 10805813397)) (lf 66524279136281) (lf 679955) (lf 132507192090799))) (node (node (node (lf 1105927) (lf 17114833137) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 139651399532616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705583) (lf 6376054863)) (node (node (lf 1812111379) (lf 3195187) (lf 1812111379) (lf 1812111379)) (lf 1053944578930204834) (lf 113812943986883) (lf 131407277777063)) (node (node (lf 88520954929289) (lf 16643981317) (lf 88520954929289) (lf 88520954929289)) (lf 3557187619) (lf 7315628109) (lf 7584194667)) (node (node (lf 6375596055) (lf 17046683665) (lf 6375596055) (lf 6375596055)) (lf 136901614297241) (lf 52232641372183) (lf 1974385))) (node (node (node (lf 7379382255801213173892) (lf 3326211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 136354877866086) (lf 26940786663461) (lf 26940786663461)) (lf 4228358193) (lf 140202699612367)) (node (node (lf 3556941843) (lf 3178833) (lf 3556941843) (lf 3556941843)) (lf 15906218155) (lf 44535120437257) (lf 62129454243881)) (node (node (lf 50031738724379) (lf 12214255623) (lf 50031738724379) (lf 50031738724379)) (lf 252230719546621972) (lf 6375989323) (lf 132507057873069)) (node (node (lf 2214830105) (lf 100066832859176) (lf 2214830105) (lf 2214830105)) (lf 279255615845777434) (lf 136903761928345) (lf 16174948529))) (node (node (node (lf 1417373) (lf 3293455) (lf 1417373) (lf 1417373)) (lf 128104984289447) (lf 3615931174303144902723) (lf 843875)) (node (node (lf 47830836387863) (lf 3252619) (lf 47830836387863) (lf 47830836387863)) (lf 4228243495) (lf 8560262142083443769540) (lf 132506789404841)) (node (node (lf 837756402579759250) (lf 16643981319) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107859607) (lf 1712209) (lf 62129856897071)) (node (node (lf 11476967587) (lf 126455917625396) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 999920078253801626) (lf 16712016057)))) (node (node (node (node (lf 1597587) (lf 8523726942) (lf 1597587) (lf 1597587)) (node (lf 810742502202318980) (lf 128655343566906) (lf 810742502202318980) (lf 810742502202318980)) (lf 4228341815) (lf 8389369933)) (node (node (lf 927837191354318982) (lf 3162407) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082665643) (lf 47833655337027) (lf 57731273252903)) (node (node (lf 7895918115861830975622) (lf 13422362629) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7583703081) (lf 129207314800843) (lf 495455339819909162)) (node (node (lf 14832345237) (lf 14630469649) (lf 14832345237) (lf 14832345237)) (lf 31339638497305) (lf 6107586627) (lf 140203907735759))) (node (node (node (lf 581639) (lf 17047716088) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 131955757547606) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 8523603999)) (node (node (lf 3422740499) (lf 3309885) (lf 3422740499) (lf 3422740499)) (lf 3020251173) (lf 127007486189767) (lf 130857454854310)) (node (node (lf 119309428007063) (lf 17046683653) (lf 119309428007063) (lf 119309428007063)) (lf 3691405331) (lf 15906480331) (lf 8389501035)) (node (node (lf 14966595743) (lf 100065759117336) (lf 14966595743) (lf 14966595743)) (lf 1116994424628740248) (lf 51682885550102) (lf 508967238281003088))) (node (node (node (lf 630801) (lf 3227913) (lf 630801) (lf 630801)) (node (lf 26940786647049) (lf 136355146301546) (lf 26940786647049) (lf 26940786647049)) (lf 4094042145) (lf 1004422578034032798)) (node (node (lf 3557007381) (lf 3318163) (lf 3557007381) (lf 3557007381)) (lf 12684992677) (lf 468418346611163144) (lf 7584161865)) (node (node (lf 10404368998033204142098) (lf 13422362631) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 7449862223) (lf 1135039063399416012)) (node (node (lf 88521290514576) (lf 119858042454056) (lf 88521290514576) (lf 88521290514576)) (lf 105015911211163) (lf 136354006106264) (lf 679987))) (node (node (node (lf 253969) (lf 3227925) (lf 253969) (lf 253969)) (lf 128105521225897) (lf 111063963566275) (lf 7181492323)) (node (node (lf 47832446984211) (lf 1089543) (lf 47832446984211) (lf 47832446984211)) (lf 11879702695) (lf 8560262142083443769480) (lf 136905372803273)) (node (node (lf 1946378261) (lf 17046683655) (lf 1946378261) (lf 1946378261)) (lf 101167352037526) (lf 5436448841) (lf 61030076833871)) (node (node (lf 29139809902627) (lf 138550545711156) (lf 29139809902627) (lf 29139809902627)) (lf 4094074909) (lf 122060489179290) (lf 8389492828))))) (node (node (node (node (node (lf 286739) (lf 68726725247036) (lf 286739) (lf 286739)) (node (lf 3020234789) (lf 119858981978166) (lf 3020234789) (lf 3020234789)) (lf 103916399665325) (lf 6241869853)) (node (node (lf 647199) (lf 3227927) (lf 647199) (lf 647199)) (lf 8560118005452542083208) (lf 565315) (lf 7315677253)) (node (node (lf 84023517546408279781031942) (lf 1187973) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040452267) (lf 58829979607107) (lf 1117024664621465768)) (node (node (lf 6241361941) (lf 11275477032) (lf 6241361941) (lf 6241361941)) (lf 31339772813353) (lf 132505178579145) (lf 69826438291503))) (node (node (node (lf 172037) (lf 69826371108926) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 117661166649416) (lf 56628003282983) (lf 56628003282983)) (lf 4228309023) (lf 138553297944732)) (node (node (lf 663569) (lf 3195179) (lf 663569) (lf 663569)) (lf 102816082649251) (lf 47834057990211) (lf 495453140528414790)) (node (node (lf 31337759301653) (lf 14630821978) (lf 31337759301653) (lf 31337759301653)) (lf 132503030833321) (lf 5167996997) (lf 131407411765419)) (node (node (lf 2214846487) (lf 15704662122) (lf 2214846487) (lf 2214846487)) (lf 8120639513) (lf 6241689621) (lf 140203773485263))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 128657491050586) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833775) (lf 69825364451359)) (node (node (lf 10403094675) (lf 3260743) (lf 10403094675) (lf 10403094675)) (lf 4094009381) (lf 127008023109831) (lf 1908841)) (node (node (lf 7969822186296669536392) (lf 1187975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638579221) (lf 8707854109071898132676) (lf 7584194637)) (node (node (lf 14966579351) (lf 126454038577176) (lf 14966579351) (lf 14966579351)) (lf 33539064487979) (lf 122060287959190) (lf 16175194321))) (node (node (node (lf 9887797121271134814212) (lf 3260685) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3837174991453258285064) (lf 139654083887216) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 32989107322912) (lf 6376005665)) (node (node (lf 99516339658901) (lf 3309933) (lf 99516339658901) (lf 99516339658901)) (lf 3288719403) (lf 128107132035271) (lf 66528037642313)) (node (node (lf 102814874558611) (lf 14630838362) (lf 102814874558611) (lf 102814874558611)) (lf 279253966913945638) (lf 13893198023) (lf 1957999)) (node (node (lf 3422855203) (lf 138549740404776) (lf 3422855203) (lf 3422855203)) (lf 104466155389082) (lf 414381199000682522) (lf 16913465524)))) (node (node (node (node (lf 1204357) (lf 16980484317) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 136351656640566) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 68725718605901)) (node (node (lf 1695889) (lf 3195163) (lf 1695889) (lf 1695889)) (lf 58827026571307) (lf 630853) (lf 7315431461)) (node (node (lf 118208171548823) (lf 11275378728) (lf 118208171548823) (lf 118208171548823)) (lf 8781505959783715651750) (lf 120410416455883) (lf 61030211084363)) (node (node (lf 10537361557) (lf 12215001142) (lf 10537361557) (lf 10537361557)) (lf 3825655833) (lf 712787) (lf 132507192090855))) (node (node (node (lf 1220741) (lf 140203773386943) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 131954818023496) (lf 56628540137507) (lf 56628540137507)) (lf 34638576148527) (lf 6376087631)) (node (node (lf 1712273) (lf 3211569) (lf 1712273) (lf 1712273)) (lf 837765199746654370) (lf 98530627489893313900199942) (lf 495453140528185382)) (node (node (lf 252219172996694024) (lf 15704563818) (lf 252219172996694024) (lf 252219172996694024)) (lf 1080961228892078224) (lf 7315529805) (lf 129758144315562)) (node (node (lf 4228112411) (lf 16644186232) (lf 4228112411) (lf 4228112411)) (lf 136901614297269) (lf 6174572564) (lf 8855513644349823500462))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 139652607492186) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1144019321196298398) (lf 122610245099727)) (node (node (lf 29138736029715) (lf 3244363) (lf 29138736029715) (lf 29138736029715)) (lf 11879686315) (lf 1646665) (lf 7047274537)) (node (node (lf 17044376608787) (lf 11275395112) (lf 17044376608787) (lf 17044376608787)) (lf 33538661720085) (lf 6376005711) (lf 110016824881924623630434348)) (node (node (lf 2214846489) (lf 138548666662936) (lf 2214846489) (lf 2214846489)) (lf 279256166205636650) (lf 136903762043081) (lf 16175145169))) (node (node (node (lf 1286277) (lf 3211535) (lf 1286277) (lf 1286277)) (lf 128104447402149) (lf 6644342851) (lf 51683221176352)) (node (node (lf 30238247673875) (lf 3285391) (lf 30238247673875) (lf 30238247673875)) (lf 3154468903) (lf 128107132035269) (lf 108807751488355205487591464)) (node (node (lf 120407194820755) (lf 15704580202) (lf 120407194820755) (lf 120407194820755)) (lf 279253416822489110) (lf 16040714439) (lf 62129856929839)) (node (node (lf 6644129827) (lf 109963242962996) (lf 6644129827) (lf 6644129827)) (lf 4094124061) (lf 121510733373595) (lf 2039993)))) (node (node (node (node (lf 1335431) (lf 16980353213) (lf 1335431) (lf 1335431)) (node (lf 774711505958748292) (lf 117660227125306) (lf 774711505958748292) (lf 774711505958748292)) (lf 1135011022429847708) (lf 761885)) (node (node (lf 1433759) (lf 3195173) (lf 1433759) (lf 1433759)) (lf 10994520702001000833058) (lf 112163408068740) (lf 59380205125668)) (node (node (lf 118209782145171) (lf 12214902838) (lf 118209782145171) (lf 118209782145171)) (lf 7583703087) (lf 129207314784459) (lf 495455339820105802)) (node (node (lf 12684894365) (lf 13422960712) (lf 12684894365) (lf 12684894365)) (lf 3825639465) (lf 6107619411) (lf 140203907735783))) (node (node (node (lf 73735) (lf 17114800369) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 119861129461846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705567) (lf 8523604055)) (node (node (lf 3422724115) (lf 3178813) (lf 3422724115) (lf 3422724115)) (lf 1053944579064422562) (lf 118210990497987) (lf 128108608413863)) (node (node (lf 119307817394327) (lf 16644087928) (lf 119307817394327) (lf 119307817394327)) (lf 3557187603) (lf 14027432139) (lf 68727060930667)) (node (node (lf 6375858207) (lf 17046839422) (lf 6375858207) (lf 6375858207)) (lf 101716973658265) (lf 51682885648454) (lf 62129856946225))) (node (node (node (lf 7379454313395251101828) (lf 3350935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 138553901154406) (lf 22542605918217) (lf 22542605918217)) (lf 4228358177) (lf 140202699612319)) (node (node (lf 29139004497941) (lf 3211601) (lf 29139004497941) (lf 29139004497941)) (lf 11879686309) (lf 468418346611163204) (lf 66527500755017)) (node (node (lf 50031738740763) (lf 12214919222) (lf 50031738740763) (lf 50031738740763)) (lf 270246767524872212) (lf 7449731147) (lf 139104127639757)) (node (node (lf 2214830105) (lf 102265856147496) (lf 2214830105) (lf 2214830105)) (lf 105016045559979) (lf 136354006221000) (lf 8892402629997261095088))) (node (node (node (lf 1679517) (lf 3326223) (lf 1679517) (lf 1679517)) (lf 128105521160359) (lf 13356277955) (lf 876643)) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (lf 7449468967) (lf 7969930299079227113608) (lf 136904835915977)) (node (node (lf 981871590655615122) (lf 16644104312) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 62127843434573) (lf 69826572574799)) (node (node (lf 11476983971) (lf 128654940913716) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 122060556427418) (lf 16711884985)))) (node (node (node (node (lf 1597603) (lf 8523726910) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 131953878499386) (lf 1368103) (lf 1368103)) (lf 4228341807) (lf 8389369885)) (node (node (lf 1187857) (lf 3211559) (lf 1187857) (lf 1187857)) (lf 129204361732267) (lf 56629748359235) (lf 61029808365639)) (node (node (lf 7896026205551422750854) (lf 13422862408) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 91882494582086001678942224) (lf 129207314768067) (lf 486447590205374506)) (node (node (lf 14832607389) (lf 14630920282) (lf 14832607389) (lf 14832607389)) (lf 66524279119913) (lf 6107586579) (lf 140203907735727))) (node (node (node (lf 1122439) (lf 17047716080) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 136353804124246) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 52232909938767)) (node (node (lf 5570224147) (lf 3350935) (lf 5570224147) (lf 5570224147)) (lf 4094009387) (lf 127008023060679) (lf 1071984270166769830)) (node (node (lf 119309428007061) (lf 17046741118) (lf 119309428007061) (lf 119309428007061)) (lf 3959840803) (lf 14027432133) (lf 7315742797)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 1116994424628641944) (lf 122610110881943) (lf 508967238281003056))) (node (node (node (lf 368645) (lf 3260681) (lf 368645) (lf 368645)) (node (lf 57727649128485) (lf 138554169589866) (lf 57727649128485) (lf 57727649128485)) (lf 34088887451696) (lf 1144036915530023070)) (node (node (lf 83417800140907063963435012) (lf 3342687) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 15906218149) (lf 468418346611146760) (lf 7584161833)) (node (node (lf 10404369013426501156891) (lf 13422878792) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1499191) (lf 14027448523) (lf 1135039063399415980)) (node (node (lf 88521290481808) (lf 126455112319016) (lf 88521290481808) (lf 88521290481808)) (lf 104466222637226) (lf 1794139) (lf 6577340466))) (node (node (node (lf 385041) (lf 3277077) (lf 385041) (lf 385041)) (lf 128104984289417) (lf 1613893) (lf 6913024067)) (node (node (lf 47832447049751) (lf 1106053) (lf 47832447049751) (lf 47832447049751)) (lf 12819243183) (lf 8560262142083443753096) (lf 136905372803241)) (node (node (lf 2214830101) (lf 17046757502) (lf 2214830101) (lf 2214830101)) (lf 855785096552431766) (lf 7583965261) (lf 61030076833839)) (node (node (lf 2751766563) (lf 139650057355316) (lf 2751766563) (lf 2751766563)) (lf 8389107765) (lf 1810525) (lf 8389492796))))) (node (node (node (node (node (lf 548883) (lf 2072813) (lf 548883) (lf 548883)) (node (lf 3557105701) (lf 126456051843126) (lf 3557105701) (lf 3557105701)) (lf 103916399665309) (lf 6241869901)) (node (node (lf 9961593105864873607174) (lf 3277079) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034123400) (lf 5167980613) (lf 7315677221)) (node (node (lf 100615582834835) (lf 10200743941) (lf 100615582834835) (lf 100615582834835)) (lf 12819226791) (lf 12175256455500821782594) (lf 1117020816129196200)) (node (node (lf 6241624093) (lf 12080021521) (lf 6241624093) (lf 6241624093)) (lf 31339772813337) (lf 941365585509941392) (lf 110620845065368920025317422))) (node (node (node (lf 303109) (lf 17114718431) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 119860189937736) (lf 56628540153895) (lf 56628540153895)) (lf 8523341879) (lf 138553297830044)) (node (node (lf 1187977) (lf 3260715) (lf 1187977) (lf 1187977)) (lf 129204361715875) (lf 56630151012419) (lf 495453140528414758)) (node (node (lf 18143619751945) (lf 15435874309) (lf 18143619751945) (lf 18143619751945)) (lf 797232803100295312) (lf 7315497035) (lf 130857723322570)) (node (node (lf 4228128799) (lf 16107044881) (lf 4228128799) (lf 4228128799)) (lf 66524279021593) (lf 6174687300) (lf 140203773485231))) (node (node (node (lf 40134926082057) (lf 3195139) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 131956025983066) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833759) (lf 69825364418639)) (node (node (lf 10403111059) (lf 3342663) (lf 10403111059) (lf 10403111059)) (lf 7315234853) (lf 7896134315035445444742) (lf 7584161895)) (node (node (lf 7969822190145161576584) (lf 10200743943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834789) (lf 1695823) (lf 7584194605)) (node (node (lf 14966841503) (lf 128653061865496) (lf 14966841503) (lf 14966841503)) (lf 33539064487963) (lf 118761685827734) (lf 132507191877809))) (node (node (node (lf 1286289) (lf 3293453) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750325256) (lf 138555109113976) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1597507) (lf 6241787937)) (node (node (lf 810733704834072708) (lf 3342701) (lf 810733704834072708) (lf 810733704834072708)) (lf 3288719399) (lf 114912455614601) (lf 66528037642281)) (node (node (lf 120407060603027) (lf 15435874311) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913945622) (lf 14966972619) (lf 62129856929895)) (node (node (lf 2886000675) (lf 139649252048936) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 423388398255423514) (lf 2039929)))) (node (node (node (node (lf 1335429) (lf 16980353213) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 138550679928886) (lf 99517145063587) (lf 99517145063587)) (lf 851282596235411612) (lf 68725718605853)) (node (node (lf 1302663) (lf 3244315) (lf 1302663) (lf 1302663)) (lf 58827831877675) (lf 112713432342723) (lf 59380608024644)) (node (node (lf 118209782161559) (lf 12080021509) (lf 118209782161559) (lf 118209782161559)) (lf 1450033) (lf 129206509478091) (lf 61030211084331)) (node (node (lf 12684861595) (lf 12482723857) (lf 12684861595) (lf 12684861595)) (lf 8120639543) (lf 745555) (lf 140203907735787))) (node (node (node (lf 1351813) (lf 140203706269886) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 136352864600136) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148511) (lf 8523604059)) (node (node (lf 1204243) (lf 3244337) (lf 1204243) (lf 1204243)) (lf 1053937981860438178) (lf 98531217785703672605851654) (lf 495452590436827174)) (node (node (lf 252219172996677640) (lf 16107044869) (lf 252219172996677640) (lf 252219172996677640)) (lf 3691421747) (lf 6241755205) (lf 130857655943338)) (node (node (lf 6375596059) (lf 16912449553) (lf 6375596059) (lf 6375596059)) (lf 101717107875993) (lf 1761367) (lf 9372026984762365821102))) (node (node (node (lf 110512261243017) (lf 3260675) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707295297670) (lf 128658296356966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1144019321196232862) (lf 140202699612375)) (node (node (lf 1677893651) (lf 3293515) (lf 1677893651) (lf 1677893651)) (lf 11611234469) (lf 44535120453701) (lf 66528037642343)) (node (node (lf 32437673631771) (lf 12080021511) (lf 32437673631771) (lf 32437673631771)) (lf 270246767524986916) (lf 7449747535) (lf 139104396091627)) (node (node (lf 2214846489) (lf 139648178307096) (lf 2214846489) (lf 2214846489)) (lf 279256166205636634) (lf 119311441666201) (lf 16175145137))) (node (node (node (lf 1417349) (lf 3244303) (lf 1417349) (lf 1417349)) (lf 101716705222823) (lf 5033746499) (lf 6308888608)) (node (node (lf 47830433718291) (lf 3309935) (lf 47830433718291) (lf 47830433718291)) (lf 4228243499) (lf 128107668906181) (lf 136905372803303)) (node (node (lf 120409073901723) (lf 16107044871) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091751) (lf 16040845519) (lf 69826572574823)) (node (node (lf 3615787041520735256611) (lf 117659824472116) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 8389107771) (lf 122610245001371) (lf 16712016089)))) (node (node (node (node (lf 1597575) (lf 2089087) (lf 1597575) (lf 1597575)) (node (lf 810740302977712260) (lf 119859250413626) (lf 810740302977712260) (lf 810740302977712260)) (lf 1135011022027194524) (lf 8389369933)) (node (node (lf 1695903) (lf 3227941) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 112163609419908) (lf 59380607778852)) (node (node (lf 118209782210711) (lf 12482723845) (lf 118209782210711) (lf 118209782210711)) (lf 3288703017) (lf 120410416439491) (lf 495455339820105770)) (node (node (lf 14832378013) (lf 14362001425) (lf 14832378013) (lf 14832378013)) (lf 3825639449) (lf 5839151171) (lf 132507192058063))) (node (node (node (lf 188423) (lf 16980582641) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 126458199326806) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672815) (lf 6376054815)) (node (node (lf 5570207763) (lf 3195197) (lf 5570207763) (lf 5570207763)) (lf 1417261) (lf 127007083520195) (lf 131407143297191)) (node (node (lf 101715094462601) (lf 16912449541) (lf 101715094462601) (lf 101715094462601)) (lf 3959873587) (lf 13758980293) (lf 62129722712141)) (node (node (lf 10805829787) (lf 92369177608216) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 51682885648406) (lf 62129856716849))) (node (node (node (lf 237585) (lf 3178761) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 139653412798566) (lf 26940786663433) (lf 26940786663433)) (lf 4228259873) (lf 140202699579599)) (node (node (lf 1946361877) (lf 3342673) (lf 1946361877) (lf 1946361877)) (lf 12685025453) (lf 360328107062231048) (lf 66527500754985)) (node (node (lf 50031738707987) (lf 12482723847) (lf 50031738707987) (lf 50031738707987)) (lf 12685090997) (lf 6375989319) (lf 139104127639725)) (node (node (lf 270365) (lf 109962437656616) (lf 270365) (lf 270365)) (lf 105016045559963) (lf 136354006220952) (lf 811091))) (node (node (node (lf 1679533) (lf 3178773) (lf 1679533) (lf 1679533)) (lf 97318121808009) (lf 13624713411) (lf 811075)) (node (node (lf 30238650327059) (lf 3219847) (lf 30238650327059) (lf 30238650327059)) (lf 7449600047) (lf 8560226109437932765320) (lf 136904835915945)) (node (node (lf 1286173) (lf 16912449543) (lf 1286173) (lf 1286173)) (lf 104465954168998) (lf 5436465225) (lf 69826572574767)) (node (node (lf 93469629776035) (lf 131953475846196) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860061) (lf 999920078253801626) (lf 2072701)))) (node (node (node (node (lf 873787397950718084) (lf 8523595838) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 136351925076026) (lf 30239321546787) (lf 30239321546787)) (lf 4228341791) (lf 139103053766861)) (node (node (lf 139273) (lf 3227943) (lf 139273) (lf 139273)) (lf 102815948431523) (lf 47834058006599) (lf 61029808365607)) (node (node (lf 1253401) (lf 14362001413) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 981897982156300482) (lf 495454789460115498)) (node (node (lf 8117414157133615939732) (lf 15435874321) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119897) (lf 6241804357) (lf 140203773485287))) (node (node (node (lf 1237127) (lf 17047683312) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 138552827412566) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866551) (lf 69825364451415)) (node (node (lf 3422773267) (lf 3162439) (lf 3422773267) (lf 3422773267)) (lf 3288703013) (lf 118211393151171) (lf 127558852591782)) (node (node (lf 6789122479188201341064) (lf 139271) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840787) (lf 14832771277) (lf 7315742765)) (node (node (lf 12819095707) (lf 109961363914776) (lf 12819095707) (lf 12819095707)) (lf 1116994424494424216) (lf 119311441649815) (lf 508967238012370992))) (node (node (node (lf 368669) (lf 3178765) (lf 368669) (lf 368669)) (node (lf 57727649128457) (lf 139653681234026) (lf 57727649128457) (lf 57727649128457)) (lf 34088887451680) (lf 1144036915261587614)) (node (node (lf 86321931657363) (lf 3342697) (lf 86321931657363) (lf 86321931657363)) (lf 15906349229) (lf 128106595147973) (lf 8121032777)) (node (node (lf 87421711769747) (lf 14362001415) (lf 87421711769747) (lf 87421711769747)) (lf 34638307680279) (lf 14027448519) (lf 1080994218401956012)) (node (node (lf 1335331) (lf 128654135607336) (lf 1335331) (lf 1335331)) (lf 104466222637210) (lf 423388948615282762) (lf 2072825))) (node (node (node (lf 647185) (lf 3326229) (lf 647185) (lf 647185)) (lf 6789194545579406164104) (lf 4899512387) (lf 6913024035)) (node (node (lf 84022336846697872777953286) (lf 139269) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16040468655) (lf 1663051) (lf 132506789159081)) (node (node (lf 4093911069) (lf 10200743953) (lf 4093911069) (lf 4093911069)) (lf 104465886920854) (lf 7583965257) (lf 69826438324303)) (node (node (lf 3020202019) (lf 102266795671606) (lf 3020202019) (lf 3020202019)) (lf 8389107757) (lf 761947) (lf 8389361724))))) (node (node (node (node (node (lf 548899) (lf 2072797) (lf 548899) (lf 548899)) (node (lf 3557138469) (lf 128655075131446) (lf 3557138469) (lf 3557138469)) (lf 139100906021045) (lf 8389369947)) (node (node (lf 1302673) (lf 3326231) (lf 1302673) (lf 1302673)) (lf 8560118009301034107016) (lf 5167980613) (lf 6644342821)) (node (node (lf 118207768879251) (lf 10201636888) (lf 118207768879251) (lf 118207768879251)) (lf 16040452263) (lf 12175328513094859710530) (lf 1117024664621220008)) (node (node (lf 3394471143134332141588) (lf 12080783412) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 66524279136309) (lf 1080978823360118928) (lf 110621361578709332567638062))) (node (node (node (lf 565253) (lf 17114718399) (lf 565253) (lf 565253)) (node (lf 30239724199971) (lf 126457259802696) (lf 30239724199971) (lf 30239724199971)) (lf 8523341871) (lf 1826911)) (node (node (lf 1319057) (lf 3309867) (lf 1319057) (lf 1319057)) (lf 129205167055019) (lf 56630687883331) (lf 4058752127208773959718)) (node (node (lf 252219172996694036) (lf 15436128358) (lf 252219172996694036) (lf 252219172996694036)) (lf 1080961229026328720) (lf 5436448837) (lf 130857723322538)) (node (node (lf 6375612447) (lf 16107315312) (lf 6375612447) (lf 6375612447)) (lf 101717107974313) (lf 6174687252) (lf 140203773452495))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 136354072559706) (lf 127005875364007) (lf 127005875364007)) (lf 860289795624386718) (lf 69825364418591)) (node (node (lf 84672462880915) (lf 3162443) (lf 84672462880915) (lf 84672462880915)) (lf 7315365933) (lf 8486430125394151096454) (lf 8121032807)) (node (node (lf 7969822190145161560200) (lf 10201653272) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834773) (lf 5436465227) (lf 8389501005)) (node (node (lf 8191210140627843104918) (lf 131951596797976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576115755) (lf 999917878962077846) (lf 16175177961))) (node (node (node (lf 1417361) (lf 3326221) (lf 1417361) (lf 1417361)) (node (lf 3837174995301750308872) (lf 139654620758136) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 4765294659) (lf 6308986960)) (node (node (lf 810733705035423876) (lf 3211631) (lf 810733705035423876) (lf 810733705035423876)) (lf 4228259887) (lf 128107668906183) (lf 62129453998121)) (node (node (lf 120409073885339) (lf 15436144742) (lf 120409073885339) (lf 120409073885339)) (lf 252231819058266134) (lf 16040714443) (lf 69826572574827)) (node (node (lf 3422871587) (lf 100067638165556) (lf 3422871587) (lf 3422871587)) (lf 4094124085) (lf 122610379350219) (lf 2040041)))) (node (node (node (node (lf 1597573) (lf 16980484317) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 139650191573046) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022429913260) (lf 761933)) (node (node (lf 1433735) (lf 3277083) (lf 1433735) (lf 1433735)) (lf 58827831894059) (lf 918844288368394372) (lf 59380608024612)) (node (node (lf 100615985488019) (lf 12080685108) (lf 100615985488019) (lf 100615985488019)) (lf 3288719401) (lf 120410282221763) (lf 59930565173323)) (node (node (lf 14832345243) (lf 12483436602) (lf 14832345243) (lf 14832345243)) (lf 66524279136297) (lf 680003) (lf 132507192090831))) (node (node (node (lf 1613957) (lf 17114833145) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 138551887888456) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705591) (lf 6376087583)) (node (node (lf 1543675923) (lf 3309873) (lf 1543675923) (lf 1543675923)) (lf 1053944579064430763) (lf 98531217821735768159698950) (lf 131407277777095)) (node (node (lf 119307280507029) (lf 16107217008) (lf 119307280507029) (lf 119307280507029)) (lf 3959857203) (lf 7315497029) (lf 1941613)) (node (node (lf 4228112407) (lf 16912621692) (lf 4228112407) (lf 4228112407)) (lf 136901614297257) (lf 52232641470535) (lf 9372026984762097385646))) (node (node (node (lf 6198790635083801870468) (lf 3293443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 131956831289446) (lf 1384489) (lf 1384489)) (lf 1144019320927797406) (lf 122610245099679)) (node (node (lf 1946329107) (lf 3342667) (lf 1946329107) (lf 1946329107)) (lf 12684992683) (lf 44535120453641) (lf 62129454243913)) (node (node (lf 32437539397651) (lf 12080701492) (lf 32437539397651) (lf 32437539397651)) (lf 270246767524986900) (lf 5302214727) (lf 132507057873101)) (node (node (lf 270367) (lf 98967321215016) (lf 270367) (lf 270367)) (lf 270248416591036442) (lf 136903762043033) (lf 132506789224625))) (node (node (node (lf 1679493) (lf 3260687) (lf 1679493) (lf 1679493)) (lf 97318121824393) (lf 5570617411) (lf 6174670880)) (node (node (lf 30238650343447) (lf 3342703) (lf 30238650343447) (lf 30238650343447)) (lf 7449468971) (lf 128106595131529) (lf 132506789404873)) (node (node (lf 120409073868947) (lf 16107233392) (lf 120409073868947) (lf 120409073868947)) (lf 105015777091735) (lf 8781650092566125297862) (lf 62129856897103)) (node (node (lf 11208532131) (lf 119858847760436) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 122060556427466) (lf 16712016089)))) (node (node (node (node (lf 1335443) (lf 69826438225983) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 126456320278586) (lf 810742502000967812) (lf 810742502000967812)) (lf 1564735) (lf 8389369885)) (node (node (lf 1695919) (lf 3309861) (lf 1695919) (lf 1695919)) (lf 10994736881380318609451) (lf 1630279) (lf 1892455)) (node (node (lf 6715326495144419672198) (lf 12483338298) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7583703085) (lf 129206509461699) (lf 4058770143806306730026)) (node (node (lf 12684861589) (lf 14362484822) (lf 12684861589) (lf 12684861589)) (lf 8120639541) (lf 5839151123) (lf 132507192058031))) (node (node (node (lf 319495) (lf 139654890193136) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 128657222615126) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672799) (lf 8523604047)) (node (node (lf 1812127763) (lf 3277117) (lf 1812127763) (lf 1812127763)) (lf 3288703019) (lf 118211393167559) (lf 130857454854342)) (node (node (lf 119307280507017) (lf 16912523388) (lf 119307280507017) (lf 119307280507017)) (lf 3691405347) (lf 14832738507) (lf 62129722712109)) (node (node (lf 12819112095) (lf 98966247473176) (lf 12819112095) (lf 12819112095)) (lf 1116994424628740264) (lf 47834259308566) (lf 62129722499121))) (node (node (node (lf 368657) (lf 3211529) (lf 368657) (lf 368657)) (node (lf 57727649128487) (lf 131957099724906) (lf 57727649128487) (lf 57727649128487)) (lf 4094107681) (lf 140202699579551)) (node (node (lf 3556974613) (lf 3277151) (lf 3556974613) (lf 3556974613)) (lf 15906250925) (lf 468414498119122952) (lf 8121098345)) (node (node (lf 10404224882845128286226) (lf 12483354682) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685058197) (lf 7449731143) (lf 139104396091597)) (node (node (lf 270361) (lf 117659019165736) (lf 270361) (lf 270361)) (lf 103916399583387) (lf 1117012018962432152) (lf 811059))) (node (node (node (lf 918828892453732484) (lf 3195157) (lf 918828892453732484) (lf 918828892453732484)) (lf 128104447385737) (lf 13624729795) (lf 811043)) (node (node (lf 47830836371475) (lf 1105925) (lf 47830836371475) (lf 47830836371475)) (lf 11879702699) (lf 8560262138234951729288) (lf 128108608430249)) (node (node (lf 2214830107) (lf 16912539772) (lf 2214830107) (lf 2214830107)) (lf 104465954168982) (lf 7583965263) (lf 69826438324327)) (node (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (lf 4094074925) (lf 120960977551514) (lf 68726792364093)))) (node (node (node (node (lf 1089541) (lf 69826371108926) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 138550948364346) (lf 56627600613411) (lf 56627600613411)) (lf 8523341883) (lf 139103053766813)) (node (node (lf 270353) (lf 3309863) (lf 270353) (lf 270353)) (lf 129204227498147) (lf 56630151028807) (lf 56631493189671)) (node (node (lf 18143619768341) (lf 14362386518) (lf 18143619768341) (lf 18143619768341)) (lf 132503030849709) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 1302559) (lf 15436226662) (lf 1302559) (lf 1302559)) (lf 3825541145) (lf 6241804309) (lf 131407411994831))) (node (node (node (lf 1368199) (lf 16913465584) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 139652339056726) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866543) (lf 52232909938719)) (node (node (lf 3025491222364862709779) (lf 3211591) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4094042157) (lf 127007486173379) (lf 1071984270166769830)) (node (node (lf 7969714099905612644488) (lf 1187847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 92484965266054652776169490) (lf 14832738501) (lf 68726792478797)) (node (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 122609976533143) (lf 508966138500743216))) (node (node (node (lf 630813) (lf 3195149) (lf 630813) (lf 630813)) (node (lf 2066251531580122365960) (lf 136355548954736) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 34088887386144) (lf 6376104017)) (node (node (lf 99516071190675) (lf 3178861) (lf 99516071190675) (lf 99516071190675)) (lf 8707709976289488486564) (lf 110514274869385) (lf 8121032745)) (node (node (lf 102815008792731) (lf 14362402902) (lf 102815008792731) (lf 102815008792731)) (lf 30239992635415) (lf 14966989007) (lf 1135037413930401964)) (node (node (lf 2617548835) (lf 131952670539816) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 423388948615282714) (lf 2039989))) (node (node (node (lf 385031) (lf 3162391) (lf 385031) (lf 385031)) (lf 8560118009301034123428) (lf 5167947843) (lf 7181459523)) (node (node (lf 84023517438318590189256710) (lf 1187845) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11745452199) (lf 58829979623499) (lf 136904835670185)) (node (node (lf 6241394717) (lf 10201735192) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 101553901283135817486237712) (lf 69826438324271)) (node (node (lf 3557072931) (lf 109963377180726) (lf 3557072931) (lf 3557072931)) (lf 8389107741) (lf 6241869901) (lf 68726725247036))))))
set_option maxRecDepth 524288 in
private def p2474881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b4c3488ad50e6211ec4c989a70dfa13d2420c84b13662e744188b9d17522e9c4cf87e1130e1f744d583970d8e268c42589b3176e24fc47f809b134e2b2c14483db131e0cbc1f38840976b212c4d98b9d17522e9c4cf89a3176a2ede3b28bac976b105c5ce87e1130e1f744d58ba9174e267c36389a30ce624fc47f809b0d4a1a8c10d8bb513160cb420c84230fb6263c2c8858f07b629f4144854f0e392ed620b8b9d0fc2261c3ee89ab072e0df41ba80e9027225fc5d9c0d7113b075c093484b973a1f843ee89ab17522e9c4cf86c7134619cc49f809b0112019c3bb86a50d46206440d821b05e215540d98417084a107c042898b131e21b41be837507b6212c09c82ad113a0ef40ee824f045d2e9e3ee89ab174e1b0c36e86df0dae264c4c189a7106226cc05580a9100a1f4c3b18819103618cc212899714e6262a5d3c7e1130e1f745d389aa97631cc45d6c831134d2e9e1cb89a30ce602a40528bad03ee08145d3898317620a0437886f7134e264c3988b9497630224033821b047208fc156898b06c6105c20c8baf87b6263a5d6c6730156029456a868f0d22264c398847b134e2e9427a8831092e12ec4d989971757162c31985b2975320245ce4ba7865a262c3ec80a9014a07dc1028349130616a411f828109121bdc4c94843847e0df2420c6730fb60d3c1a685910b1e168406c81ff040e002434688410e76210c42ec85d00c52e9636186ef0de2264c4c1820515a92e8e142823f13152e862c58b9f81ae169a5cec9af13462e6e39c8b998c221fe25cbc6f7074a260a5cac6dd17112e4e1998aa190862a825c8c4a10b652e3e36b89a6971b0fec3fe4b8b81ae0d3a5c4c4890d192e1e042878510e2236447648c791e6231a208c4750a6a124a207c41100e2103a5c2c23f05092e0e3cb82430d712dce2618b72970314fc2494b7b96f61b6436d89d496ff0e645bec04502592dee51586e113bd2de62fc85ef0b92031430f817096ef170c27085c8955b187c5564b6389721ada582c6ef0d712bf63138b5c90e72c144398afd160a21cc5b18b7696eb08dc1bc4b6396ca2c144398b29120a03a45b185cd12321b741c6891115ee08fc5ac4b63960a03a45b185c51232125c5bc86dd12312d8e439837f1652241407488ff009a05140a1819101be2dd45b185c696eb21cc58280e911ee007c259801d16ea08dc57b4b79804e008426b4b77872e24325bac38d12212bf61d0890890e721cc57e890c96e71e5435b4b7184361b025b7c6290cd12db624b86c096d7086c1b14b698e7224a25b3c2e908c121ce3f0887312692cc6212881a9633086c1bc4b05963224c4582837f070224445988b65962e2472598cb29120a03a447f88f70b9e2cc2582cb0512612d8e0dc81d8963324c43ef8b1912192d863198b5c96331f7458c893496bf0fec5774b5d884a20725adc31904cd2d665798924916b23d445a4b4d8cf21b345a4c4a10d452bf6012802306a21f6457e4b2d804a008c5a64b29965a24c41d18b48961b152c5944873804e008c5864853810a214c4394b2d965a2d225abc3f307992d562be866c96a705bc2fc4b518fb216a25a7c78110312d361968350969715f426d4b49804600845a3c1d702592d160b783e296871db45a0c6710d452cfe33886a8967b19c43b686c50d492cee11f86b8967310f41ee4b378c66207259ac4bb0d6d2cce11f8af69663170c2e2837906ee07142b48b2f860a0262596c39516092cae31b866d1653153440c4b278eee1ab2444c8f311112c960e2844e964720742ac881a964319342f9486b810a0564435888b91ea222a58fc7410d8a2b4a58ec5b30aae206258dc40707b92c66012802307f60d4a58bc02700462c562c585a896270eac1bb4b1187da1ff2587c64b0a3217e2586c6110b552c2e3138818961308fc1bc4adb804e008c56d4b078c4e2072582c7df12192c0e316881c9603189c2e14aff8c9e172257ec027004616a257dc3af06f12be628d85f895ef0e9c1bc4af5892e1722579c671004e00943484af18c9a1722577c6010ff9127e24f86a295db23c444e4aeb8dde1e4c35f4ae9865e2b9e012802306a12b9625485b315c715643514ae189761af2460c8f1118118ee2c9863b15bf12a42d94add892e1a8a56dc58d0b512b6644788a591d6229256bc32f07e60d3256ac4890d212b4e338868e95a316343ed4ac18ad62b02567c7a90ad60262566c2a90e592b2e33987310e292b2611c86f50d792b1e3c5872c958b19cc39c871295871ce45444ac18612026255fc6730e392af614c83de957703ec07c8a7c9573110432b882c956f05bc2f94ab581e60d92559c4890b492ac61128362955f21140044a998012081c54c4aad8c3a01da555c7270e5a0b7429c807695530c140fa4aa790d6217e031884710bd2a963b286a49547210c0688aa19082002254fc51b0e552a7606c8a9b80122a660318841152f23cc42e4a958dae1a3a549c86911e623423a9c7550ea601da548c519151f19442f74a8d885e206a545c74115130fec3fd4a878ad216fc32e4a8589761702258c4b11507145423c4a81900e17ba53fc82d100e0f642f94a7d845608b453dc009010a211447a886a94f321ac0424a7788ea1c9253ac10d0b8929ce25d823f0d7929c61d089d094df0e341cb89e694db29ac52886c514bd29ae36386d7149d) (q (ReplayFast.packedGroup 6 0x351a62cc5cf18b1305637a8c14970300bc5c0458981561622264c0410991131602084c4898f01042634491805e1242029c03b00a5161605585848b0f02ac2c340e580560392192c0a906490ca60548328865702a419541db814e076a027c03b009d014601d8050958301045604a8783862a1a08bc03d022d046601e8118849300fc124411b807a046a073c02b01cd0c9e0548326843300b410c41d9814e0762126c03f0499092e01f824a892700bc249448f805e123a24ac02f0929085e0168216842700b41094215805a0852689c02b1a25332629a8cc8882300bc2084d4d81e60da41b2821b0fb22f0c35f4d4b841a08441564d498fae0cdc104868e9a8f0b2c1934d4583ae0e5422e4d43833618946a0c075082934fe28c85ee9a7b130c3604d3b8a321e7c3924d39809a051a69bc1bf07b934d63a7875100ed34ce15083da90d321a40424d3185a20ab262ac4a118a934be33987849a5b0bd417983629a5710dc694c6391039219603188d910c9349e2c985b29a4b1f543464d23865a03cc1c283669a4318543fc4d1f90ae211642280089a3b17ec2f74d1b892e206431385c89a330b9c17283629a2f0a9c1ed4d1587ca0f6a689c0c303160392688c1f1042d343e026813c9a1b1d046784d0b83e60f6a684c4970d6d341e02685d10289341630087f89a071d8c4164d01845619f43524cff8c5a33f63bb881899f715fc549ca93010933e6316881899ef0aa41ed4cf58c9a20b2679c4970ae213ca678c3e50ff52aae28b84788eb70f8c1ed818d15551d663ac80750eb522f647988bc99df08fc1ba4ced8db6306a675c335085e0f323aec24506f9112e03980710eb911262258093089133a625085b8994f185c65387fc99cf10dc323881c99cb13142ae856b0fa5338e21d8ac099c317f43168c2499bf18c433685490b65337636386a899b70fb450c4cd98ce22e2266bc33519ab10641b14b2f807e2cba669c58d15653346197832d13f9333e4b98098999b07042e44ccb8ce219cc526486991e621a2664c4750a3d331e31485b2998b1e4c4d34cc3810a03f443788eb1109330620b882c997f0cbc1a64cbd887a0df265dc82f136532e61968ab4996f1ce43fc4cb58e5e1fe2659c3190f7d32c62fd8b1098d702ac0528497094231aa657c58b156532b63ef898699571f642d34ca98ce21b2c6244ca782fa19a2652c6790eee30e2651c78b1081328607485c8993f00640628bfe993b25fc086898a99371f9441f4c998ce2325e3a08b88992b12242d54c93882e206a648c0c507b9323e1968c3e991b105c2304c8b8afa31c2644c20506a1321e05580a90e5e1ce43e9878b1345321611c86b899071d8c40d4c8188f6169263fc57d09a531f620f881a98f71cc463cc6730d1d31de1b28abb06c521b6436808498eb12842db4c73819203a409e4c7183ae19ba5d1c3a51746260a637c7330ff131b600c816f17fd31ae279899298d31c8c28f4c678bf61ff2632c3f30ff9318e1f287fc98c31bbc338899e98bf1d043fc4bdf8ce22f7a62ec7d70d49316e3d7872498b3029c052810d0762051262bc76518ab19e43514c53865a0d32628c497182d313e2298668989b08145694c4b88f613ca624c2050d21311e3b18818988b1db440c4c4384a21eea620c72f0d1930fe3f08986987b02ac05284bb0de6172c27c4c3b81ae0d4261cc2250d4930de2be8666986b08141a64c33821a0512618c06900ca201c3124c2f87ce0f32616c58b172130ae05580a50116250c03489030992124c27a4c29814e02941bf83a3184f05144bf4c2583ae19a2611c31904c930860748c1f8b1616d260ec0f30b69306e18c87ba9833162c2d24c178ec61a8a60ac0a9014a0ebc5c24c139066269a608c82f135d303e3b38818981b105c40e4c0b8dba2b52604c58b0b4d301e0e6866c974702a4052837f07222e8a602c82f1355300e12286c09803091435e4bff8a3e17e25fec41f16052fee28f85f697f31ddc3514bf78c6620625a5c48916952fd619a836497e715f43dc4bf18afa1efa5f7c0a9014a0ebc1434bed8eee1a925f5c25108b52fa6243868c97cf11f424c84d697cb03cc5f1c41906c92f8639c87fa97bf08943544bdd8b522f6e3098bd98b1e164454d4bd78ce61cec245868c97ab09640964bd3906a269a5e8c93f11fe026c06680d515352f3e2128368979b19cc39886d70d19034e0e880d3024d2f2e20b837c955f002444d884591ea2112423c84709062aba5e4c1d5154f2a9c0424bc785862f1615e845a9787125c2db4a9780c62a5c44c4bc1815602a403480670f2620c43af87d2977f0b0c15e8462977b0cb41b24bbb8e3a1c54292850497731ddc5984bb7839e108c2304bb181a60d3a58ac0d716292ea60eb866c974f0f9c22e4b9d83ae04aa425c93f11fe026c07580ef14f921064d18b9d0fba1f844d5898717522e9c4cf884b13662ec4420898297631b1c1028bb115a52ed61cb832f07ce0d32420c84b13662e745d48ba7133e268c5db8841109626cc5ce87e10fba26ac5d48ba7133e1b1c4d186730152029435286a30436125c5dc81f704fa2eec41480a9043602944d18b9d17522e9c4cf87dd13561b1c3f08987072e125c5dc81f704fa2ed4339893f11fe026c2e489970b162b9425385d5075a262c1968abb06c92eee09c836f07712ee633980ab014a) (ReplayFast.packedGroup 6 0x3862720c6e109122b5471e86950ce619c470087450f0938fe04e80a104cd38f624486e11c7716943ea8ad49c730ba417982609c6f2134424888f10da056417783d09c6b169c2d58df909162172719c86914f22174700848b0b5538c6434886d14f22174700847f1c5e21221f7c32f040a1b7c6ff83ee9c5f164406885a688ff163c23f85a49c5b0cbc1a780d112e226a46d6c3651a5a36b407f4e2b92fa25141e6886b079538a6586866698b3262c4bf8c59132d389e244869495b3056456c82949c4b19cc51b4e23853e1c9a710c3e71c3f073c22e4e1d865e0fc470dc0d9069d386600a8011007d2a1e1be8a870d81385e02284da9c2b1d0c2bd87b89c2719cc708c73b0e2937ce1028671165a1e0c6f94dc38ce61dfc6e14e0f840a32fa706c2050d2921ae177886a9c1715946644e098efe206a703c6051b4d38163c586b69c07149c3374e018c26183c42f4dff86a237f63ea85a10d2137ee0fc820117b137e62c78591154137de3078ddc9beb166c4244df38d2229e4297885e9be321b444181029bdf1d2c03188e49bdb119c2564deb933a25945534de9808a2e726f3c4cd0ccd379608685c29bc716643ed4de18446087c53d4ddf8bfe37762bc86669bb70c6422d4dd9821a0dda6ebc20106993756133826503be08ca6e9c31912c5374652b857d1451373e19a838906c537361878aa69b970c641c9845a9b9310bc1b24dc78cf21f6a6e2c31917e1370e3478a790e76217a6e0c43308622a9a164c20307d20c5414682c89b7f055454d4dbd90f221826ddc53110b936e62be84d89b6f028c04f866c9b5f177c6d785dc9b6b19c43398a170f3a28624cdc99b002a004400988cc9b670cbc3ed4d9b9b36055a6d7c5b30b6a36bc0d487db02ae0cc46d8c849111905de0d180b702ee055a164c73d059136be33886771b5536b6441886c9b5700e42a78049001223121f7c32f0fb60d4465f86750cee036406883ef154221746d4c60f1b4f122c2d24da59092232a6d1c6710fb536863148a129b3f27bc6cec62913d9366e4458a789b33164c2da4d978cd22cac3078aa69b2b0e841cb89ce9b27364c1c7839b13cd364e4e7838713a125be1f3896e9b23364431686331465364651f86291495363e19a83629b1b18045234d8b8caa195c00a4d898abe15a427c4d8785521d6a6c2c57b0aee2a9a6c1cbe111ed360607985b89aff35fc4e883a5137135fe1c8838f136935f639c8a069af706fc0b94d798dbe27926bbc303060e07d26bac2430d8135ce1548d350e4d35c669a87249adf1bbc35b4d6d808200f42e24d6b8abe16225f6c67917d935666ac8d69883e20726afcd5f1acf1ce452e4d659412303c5034d638eca1c4a6b0c1bf02e1357e6aa8a5c9abb332c39c868c9ab70fb45f04d5996ba27f26abc8f71aab19cc3464d538e821ce452b4d51885e20725efc9e514aa2f7c5074d4f812619726a4c091011a19726a3c7c10f8e1c92688c1c30231014e0528052986b30d44e8838b136930d61cf838913712d0e089837695af01cc0b8497b808200fc36049778e4a259c3b04973840a2b5a4b7c32f072630d24b5c51b08f1259e39282d10e59258e0eb839f08c5257e19a841907122ac24adc389044a099460e802092af080c569494f865a35224a5c6c51685251e3638af2803b24bc00e4943923e253a4a0c913129524de49b8946924724cc4a149039276250247bc92b11ed23d648d88f491e7243c47948f1920e23c2475c92711d5238648588e091b3245c46c48cd9246233204cc9030131232648188c891872404461403b805200ea018c8f9006122ee00f88ba92a700b468848fb85ee351a029c02900a5013e014804e80a300a40284021813a0082023c09d008d012e04e804a804300cc01040478066011a025c0330095026647d8098802b005404c401380260262008c011013100764b7801c929f257c00e494b92a600724a3c9770039250e4b9801c928325ec00e48f792d6007247ac95b003923ce4a7801c91e3251c00e48eb92ce0072470c94b003923664ab801c919b258c00e48c992860072461c9410039023e047801c811b023400e40418082007201fc03f003900ee01d801c806300c400e48bb91ee0072048c091003900f601e801c80c722ec031400991760022443c8bb110d21f645d887c810b2364042484f91b2213a458c8d91199218e475886290a323ac428484d91d62132451c8eb1185216e475885a909323c4424489591e22252441c8f1110521e6478887890b323c442c433f91ea0cfa450c8f511c1226647a88c8912723d4451487f91ea224a43bc8f510ed21c647988a090df23cc44c486791e621fa19fc8b1067d0216438808490c721bc042406390ce018a430c86100c52146431806280132144004484f909e0022426c84d0011212642480089a9b0e446a64cd98d92336255dc035157529f601b8a7c99cb01046724c998d9e3262683c67119b9034e1ca80d2969b1d945a64b278cf22c9a671c04119c531361da8d06965b1b2c6264acf870e2cb2257c041159d03fe01a80fe8637028418d4209804a0822081c035020503f601a80fc820300d40804231806e08c2117c037045d08ce01b8232895700e425544ad807212ba024c039095900860108048808f0084023457f814615fa025c0210095036e01180da9a230b346884d478152))) (q (ReplayFast.packedGroup 6 0x7627a7c74907fa200a63cc20718f13d3603980710ebd3d2e37c84fa9e93129c2548a7a9e8f189c2d94f4581ae16a27a1c47309913d061ee82cf07c53cfe17581e505253cf618c86e50f793cee1ff81d108c53ce61b28f1f084621a279bc7d706993cd621e83da9e6717cc2fc819b0a6e01da54cc1ff15313cc633b83310fb53cae33886c50eda3cac3514f2f80723cc2795c76d10321554797803910363cac0d986c50ce21d0477c8853118a1a342aa84670c6612aa798c85f1e453cbe3b686c50ce21d043dc84cd0d193cb60c282bf10bd3cae1788b3c9e530fcc1a74f278caa1e9c4164f258376045a791c5551e4306cc53c4f1f86ca0bc41b34f1d8b2a12642db4f1b847e0ebc1414f1981960ccc1a74aa58cf22a9278bc013002a00f2707c39b1c1d3c563c586b89e27028c04e84db1321190632088189e2316342ef4f0f8796078415c82949e1b03444244f0b872625ca784c7410f7d3c1e1ca8b8a9e0b1b6c77f4f039cc21f6a780c4770ac6131277fc20518f53bf60688e609df700cc01b820504c53be605180a10f793bde1028e3e9deb00e401a85b69de7018c46a4aa395462172778c48b0e863832777c7310d193bb61f38dda87df38dc1f74eeb8d461f542d94e378c222c4230bc7f510750fd630b83f50ff90fbe1f789f90fba0972715c39f108f075c230425d87de27ec4c2894d121a273c4fb825d0dd2365420f8d691646206c59b863913da38dc4db8e2b108e279a73ac25309ad38ae19a83651b5a164405780b71c56169a423c627021a172424b8489108e39d426b866304b2118271bc41f03ae3a9c23083eb07d20c3c53c8e0110be15e4337425d87de27dc6ca83ef13d627ec12e89b7083e38da735c5cd1bc938de40e8b370c4e39ac4f6425d87de27ec4c2894d121a273c41e87b1083e33840eb8ea7103a2c8c40d8b3708c20fac1f48639061e39a453c885310da000c003833b11162314477888302b238dc25583d102060a440f581e502561e1412e86a89dd307ec7344ee78cfa087c3524ee588ea14d42474ea7883e3a9a1f7c00113ca0fbc1c9897313c90fbe0008a690fba0fba771c7430e8a3b8642c88609dbf106c20e8a7a87df00044f289b112f224e4533839b07dd3b762c685a49db719fc4244ed989323b5276bc1d5030619a2000cc6500013b562ca85b29da7028c6c24ed18e8e1d2442f4001800225bc3ee89e29d9f162c2d94ecd8de62cd2765c725101617ba764c5cb15093b1e1f38dca9d773aec2f7400180021fd441c4c658c223192762c61301b2302275fc6031d7d3b0e3398a589d8315f461b817f0cd93afe0a885de9d7b011426b4ebb837e17da75cc66d0a5219a275bc2470d813ad627e87249d67155c2694ded808a13646f684da9c5b00e40198db912b121ae1128d8e87070cbc1a783cd079603440d6886a800300046b4862d13b23954523400180020e0c6b44e2b87a20f3415d82ef1c0229e21ccc53110bd0e0e31385fb065e17cc0a4841f185d00060008d69065e18e431b863307062604484894913c227446c9842f151a38bc6d68d8f1a5a035c5cf8a7906a2077c72d4383873218cc31b86391caa282c2178383151a0f9c71640019c5600020fcc1f906a12ec619783f1176138ae20f8e4e8733035c1cc832f1911000600089e11ad225244848981065e18e431b841f103636541f38e2f176a38741e581e105720bbc7334001800235a2452c2890e4d000620f881b0002096e051809f0cdd00063b186330c4e0cbc00083f11d660f2c1e68a65139228ec1448149021a17cc2fc85c91016187423b85630e4e147a000c6370c72176c19780011c5e0f9c71540018c6618dc31c832f07ce0e4c22d845d07960f3418783150cc6176c7178159111e22944318cbf00720004019803712ba096c14a84d917da256472489649d670e6c70e4eb1886610c453c4eaf8e92255a6e4c3351b913ab61b280e90b853aae29985849d530fb4753c1d708b93a964c38011002a004c4794ea39c7a12243a381fb1d432f642d2411f823e19a274fc60118c93a760d480b702b13a6e0d781a502553a660d9863114f13a5e33886cb0d213a5644581589d27004c4704e918026248a567cacf1221377630a8ddc9d1f16e42d980bb01f93a3605785970b693a2e3bb8a509d1315d43364e878b2e02dc2da4e85834a19a2741c88910b91c4638882949d03173c6f24b1d8c8a2c7273fc5570b6539f63228b4e9c5318dc7144e6790d2399c53c4e7b8ce627ca73cc9f30ece27d273bc0d5025939d6735810d13d617242448e73892e134a720c86914f2380472d85a70b4a122c241885d019e2112423c985129a243471c8a79010a23b47208e73136e075c22e83eb07d238cc0668dfd108d39ce73589ea9ce31bbc59a4e6f891239b672d85a49cd717342e180e9021a2fd44f34e6990d229e47008e691cb6169a734c0d5019a399e42e847f1089399644c8a789cc712ec36048479cc21f6c348833b108d398633b86751089397e3198c1e9cbb38045cf8e5b8b1e16444224e5990d229e4436884910ba380423f4e5783e60aaa71bc363103a206c695821d0c6e38da72ac2051769394e06c80d110ba21845508e5190b2087c01082629c9f0f9c6a24e4d8b1628fa725c419141d39260868e449c8f390c12285c90c963862722c5cd09761712721c2450986) (q (ReplayFast.packedGroup 6 0x3fdc1968e1b0b16240447c8029001e003400f800b005a174c22d830d057a34641288e31121618c414085b30dee12a447542579226095c48b841907ce2e9c0e4900c84af003c006800b11ae241c80982570b9a246c26a816d119a39be2fe8cd28b0b1e3441f44d584ae161422084d48b0b095c0498341122601b4035800d07c60f7415683e5082a39bc2128585127539be46b825712260e04196834f01a20d340cf85ad1202007c7f6836508b6072407f82bd1cde3804440458591ae241c12b810b12260e04196800f001a002c8098e1b012a01bc2e685851236067c32b882d1062071c3b1879d003a072447584c71f1a15f47f684631a023ee4808501391ae241c12b810b00d600ac01490129fdb244c1c0800f001a002c22e8ba707ca3fb2809c13f1ea2170a12bc25709ab24ec48984250b5a235c1c08d2b10362c8c80984d4a02b1bc435c501392260e041968d2d084a235c48088f9003e36b453c80d11c020fdc1a74b0187ee380226ac5ad065a240447c8e2f1a56206c5918dac84af002c007800d04ae1934466862700d6076446b89070bfa199c2b884d5123630dc49788311601402e4188936a0130f747f8c82f08293d86196838117c53b8615383e289ab00bc01580290b9a04fc2df84f284af402403581d91ec20f947f8900b07f20fdc46b890712260cb41c08341120200ac014801f0fca13541b2836301d2095c09f813d0b9a0edc48d824f0b92125c24484d309ae15e4770804689ab1f942d688d7120e244c1968381068200ac014836506c6118407481cf027e04f42e683b71236093c26a859101a2216e24485a889ab240447c801f01fe22044428e0110be216c45185791bee121423f8047108a1354115855509593d86489900900d60764196838111f2003c006801f0016403420b842108463d84416892310621d8c7ce801d11d61b5c1a68d011c3640443dd87bd058a3b4a808c90111f2007c22a83171b0a38c4338866d201f1554351500d8b5a235c489832d0702240400f8365069a0d3c22e845b1cde0af405781cf1c02220407f500b905e24ca737c913070211740e785ad11ae241c19688f9005600a400f80e9027e173448d8e2f01fe22041a6836303be39ba804c00f001a002c49b90078c222e32802c32d07020d927cec7a71f393fc6489806d001e00340058417083223641ed8ff11059400e153843f07c540061c0802b00523fbc09f8fff839211727fec4211ff708841b14ff987f6116a7fbc32d0702108c07d83649c370fe470d4feb91f2007c1b081df1fd5095e186821b005200b436182570502242a7fac645093a16ca7f9c1c9027d2e9e1c08419174d3fc618180990f460ab27f7c9130b5a0cb41c0800f001a002c074811b03760d940e084191fdb0f7446c4feb9e3a2112580cb8d126d235e007800d00162c044898341023a0ee41968381005200b40eb88d706c6118410d830d04fa238412a8fe781ae04b2634c8311275235e4898421120223e42118c69184a075c337854b10c6235c2128fe7173e16343244c6980160034007891308322364212893b0846108420b832d0702240447c801f00de17ec7f38b8b0bfa183c309894307ca0fdc466885f0c9a0f6c53c85ef105a15146344fe98c523072580c913065a0e04007800d00162c0449b8b7f87f62e2a580c00b001e00347f389431602172c48d80d703ae003c006800b106a1fbc3f98f6b16fe2382580c9130016003c0068fe712863d846a283f907ee20d400e81d71fd203a40778feb160219a27f5c90111f2003c006801f001617f446685c50b8615a4313864f01320b846c2866c9ec33d844894fe981ae075c4898381024d3d862128f609fcf244c07981d707023f9606b81269fc70fdc7974fe18e82200a7efc76715953f7612486c09aaf1ce46ab4c6787ca319a7edc77d10d13f6642a80d7004110de21b8365036220727ebc52d0ff13f5605881569fa70f6c17f82ac9fa3121c29484d289a304b4268857e9f9f05241ee4fcd90a222da7e5c7471a413f262a98fc788d214127e2c2a701313a1631a8e849f8703ec2da4fc18c22317a7dec16d1f7a17e27dfc6530bdd3ef639183e29f47003c006800b0b1a162c7d14f8d805e00a4007800d00161b0c3678f8c9eef189c4164e21883a3882694c0e9021a3dda219c4331a513eee230817d08b53ee61898d2d0f793ede293852918313ed67d9845d02fe05ec6044fb3830a06046044fb18b9a170a7d7c21b00da00a401682e1044208b4193890b124e1bdc1404fad8f7a11543374fab8ee63ea631b88189f4f07fc72d4fa5827a241a7d1c9430c9a23327d0c3131a5a1eea7cfc3ed0ff53e763d480989f370fcc3fd4f998afa19ba7cbc20707ee0d327cac4351a5a206a7c9c2a70e4d3e4609f89069f1f10941b14f8d89ea23d27c5c6830ff13e266fc8f878fb63e1634385a89f07168c1a84f818f1639c2341c7db0d0616927bfc4bb124d3df636f82050d1d3dee0748f79839204f27bbcc1f123d3dd63cd879901313dce6fc8f71912208227b7c6b905f20c927b6c6750cee2a827b5c06d005200b4141828705f20c9a7b4c31904c13d9e3ea85a89ecb19dc54d4f638942315a7b0c82f12753d7e35480f11bc13d763a0801c9eb738bc10381ff01b23d66245848315353d5e2c58c1c9eab04f43f9813e9ea706f42234f518372) (ReplayFast.packedGroup 6 0x4341de4beb887a245c1f38beb17692c0644d822e84b30bc412c4a9783ce077c1a64913952e08ba12cc2e508b5095e007800d00163fc44978feb122632fc12b890f005200b4805845b08ba0c3412c88f51602247c6dd86fd20260a1c10d83b31f2136ee65f8feb001e0034005900b08ba096447a8b01123e116c7fe82c1120223e400f88e1061e07540e78dbb10da2184318852b0a62199a6ddc00f001a002c7aa8923122632fc7f5900b08ba3ff422d82c104b223d48108b01123e238418781d51b76162c36f825711f2007c42c88790042036c2d4868b0906098c10e88489b77162c7f58913197e240447c801f01e6072c60e83690b6e155410e88691b76399a580cb01001e003400585cd03ae23c2810cfeb1226003c006800b160232fc19c836501d603e448385cd1285407619c85910fb5404e014802d0dfa0a0212cd00b04b2003c006800b04ae243c808c7fb1fdd0966007800d00163d5449186dd197e3fac489900b08ba116c12b890111f2007c160901102fe14c4430885d112a404c1b4836303461f5c19c8337109211f4348820904b20c3c26d84d70a9221a2809c901202214c400f8cbf1fd6003c006800b1eaa248c805845b058211740bf885f11561b747f882e506360954244866509b54046805800f001a002c12b890f0ffa3fba805c913001e00340058f55124632fc7f58257121e240447c801f0fc224dc1ff83fd1ffa1fdc3a3885d20161b7424485ab0b4a1f646fe8df9201b077c1b1500b9202002c006800f04ae243c3f0893707fe007c1fe8ffd0e8e217c469886110f21fdc4898b011fe223d480489070b9a247c2c58c090d060ce406d500983ae3094800c66f0a9615fa7fec00b001a003c12b890f0fc224dc3fc800b001a003c12b890f0fc2184449b4ff38fc2243a7b3c4891ece2e527f8c00f001a002c12b890f1f823fbe3f089369fd7003c006800b1eaa248c12b890f1226240447c801f0842108c3f089371fd60ffc1fe84511fde007436b87411b0a1efa7f7c257121e3fac1f2800b001e0034489841911b2109449d841707b6114c3f0893700da18443348627105a1e6c3c682ac9fdb12842bf4feb801e00340058257121e1f847f1c9371f5f18443fe4fa38f6e118a580c00b001a003c12b890f0fc224dc3088b009f2323c407983689603244c580833706721f6448088f9003e1ff43fc83ff07fa1d1c43088491b07120c2d24b018016003c00689131602106446c84251276105c12b890f00da1f843ef8937107e3e44416879b0f1a360c1568d149f23003c006800b04ae243c3f089370c22244c580842512763e8c7c54b01960232fe12b890f12260e3465f4f5584ae1f7c4874cbf8fbe24ca580c91306ca03a412b890f00d600ac014800f001a002c3f089370c223d3c58089430b86189c7a88c251f212c0612b89131202007c07980f91f6a306460488d7891636f406d43618b1a181c2d3425784ae247c1b0893b16c2244a206c3190afa1ef21b0c3410016003c006840d11b20d8458088d7120e00ac0148cbf1ea93dee3f9813c997f0d8412b891f068201b40358ff11fdd2c06036806b03b206dc0da900886c310344898257123e0e047bd8cbf1f5e0cb448088f9003e162c70d836106ce307c2db900d1d322c0480080d118323fac2428fe306990d8612b891f0b16002c007800d081a236448983811ef632fc20b8faf1fee235c483832d120223e4035802b0052007c07480f906c204fc80881c903b206d466f866907ba29e41f28fed1c0132fe48988d7120e0cb41c0806b005600a41b280e9197e04fa7d7c91311ae241c1968381005600a42108d191e3e11840748ff29ef7244c12b891f0702235c483832d06823ebc12783b71ef63ff44898381065a095c48f8dd71c363fdc005800f001a103446c890111f2007c53c8e311c02217c001821d1f6e0d8c1b390110ccd3dee2c5802b005218c466f8f7b183d375e1fb8dd69f5f095c2e98913001e00340058381065a404c2108d1906c6116c7d783fb2015404e485891307020cb412b891f001e00340058e1b0ba63fdc20688d900da00a4016901306ca0d8c07c821b178a40740ef822b069a249c1f283fb0dee24dc140883111f60c9c80fc43f07b540762c5890111f2007c71886310b663d2480dc4a320332abc1184bc587ee2f141a6501384ae174c265891307020cb448f800f001a002c2c58ff7081a236448088f9003e105c80680f906c240442d98497202623ac7a4858b0cfa1f6a809c02f0052003c006806f00161bdc27a85710cce18442fe8937119a404c32986511f3a026480bc23d0d7d404e41688310f4e161a808c417120223e4036800f001a002c31386290b623a64466900118324044493882d1f3a1ea43ce816d055a0f8a808c8f9003e404433e846b1089404668186aca01b244c1c0832d04ae247c70d858b1fee240447c801f06ce307c2db86291d3218c4445886d02b623047dc90011832119c53e8048a003240400f86611c020fdc7f6cbbf06992c06480801f069e2c046044fb981a202fa7ccc05d07f20d3c23181831f320c6a7c6c3e507b932fe0e481d9036e06d47f644d587f2075422e440d89aa0d04036806b077e10341f389130832095c48f88d72002241a26ac00f001a002c26a882f18ca24da26ac91307020f9c65f8257123e10646c781df0436)))) (q (q (ReplayFast.packedGroup 6 0x3400583ed1fdd4046007800d0016404281ac90111f2007c2c6848b09061f6c19e884910c218240a881d101aa061a7b5c00b001e003446682571ed6105c21e8b0312753e3630687fc9eff1b2c3388901003e1fec4ab868d0ff20ffc296885e9ed7002c03586971a1a05cc007800d1ed63dfc4794f6b8016003c00688cd0fc224dc7b583dc9eff003c006800b11c200ac64c8257068208147bf83b111e2035c7c68352a017240400f852f1f23120c48d885c9eff1a5c0068dbb04960bfc1f14f6b87ca2bba686c257001a024c08a8f90998304541be4c89840a32243eb8ad497671ddc40d4b3d8ae20c343e94b1988fa19d4348491b91f2007c199845f86622a82015c02b001e0034005802d1766007458c891b08be243c1ac87e11a192c66007800d001641044918b3d17663dac47082571efe24ec660891f0b1640d424b85b7163203a449383770972402a81ac00f001a002c00e83190dae00bc014806f09ea15c43df8f3d0e5e1cc43b188f70b0e095c036800d012e157c2ad882d0e5210f41554cc1801e0034005801d063200bc014806f206a13d427b85710b9a3cf42c388f10ec638ac2af8cc0a06b095c007800d0016125c25b84bb201623ac1ba821b1a0d3dfe007800d001641044918b3d176600747b588e1206e125c81a894b1efe250a81bc02f005213d42b88f3d0ec61db435b8926a06b162c007800d00162ecc00e8257092e252c2db892701d212e41bb8ff120893e962b884f497672ecc48b800d0016003c81b88f307ce0cbc64c825708be23d47d2904506ee0dd44b7834f1216035c11d9035120d411648b800d0016003c81b88f307ce2cf48208923193200a401684171c1e242c143830d08b5402e8058256a06f01b4035802b005a0d643f084129f4b2cf4007800d00164104491802f0052160427a8497096e12e448f88eb0b162c625d9cb3d005e00ac014800f001a002c0168fa506b223cc81b894308be23d45d98ff10b0212dc27a4bb39932095c5d983769fe3095c21d84390131117e59e800f001a002c82089231932095c014802d0dba1224688890b050608fc14388eb061a19c45ca8ad503fe081c82780d70696241c22f8ff0a06f3e94006800b001e00b4015835911e62cf482089231932095c014858b206e246c36e8d1112160a0c11f88eb09422c6281bc00f001a002c82089230b162cf412b9037092e16dc58c80e9124e0ddc1bc8247097210ec04c50378b5a095c017802b005213d427b85810baa411409e80e9021234a472f80990c4e24ec3cd843910592c6612b85b71a0e03a458c4fa587ca40dc634800d0016003c3f088f319323e940748bb31cbe247a7d2c25700d600ac0148377082e10ec6a281d91f492ece12b800f001a002c074810d176623c281cc7fb0e7224aa81bc00f0016003481b50358212026259ec00f001a002c016802b20723264007800d00161b0c47c801f167a24bc81a890b0dfa1bc448d88eb091219c43468ad5058a07fc82780d101ae0364829852b0a6211fc26d8aa110aa011a829c90111f2007c42f885d10ae414655080470936135a827c90111f2007c2d485ab0fb237e4298903d9c36217281ac6c3120223e4007800d003e002c1028d1111ea1bbc4758b2d1d2e122c241903106660cc455088491ca60d4c1fb83f910c1394e241848b040a240447c801f01ae3f6472982c104cd40c6102890111f2007c1a88dd701ae394a688c205120223e400f848915aa38f470687d50fae19dc33a85310b52386c6eb8aa2967b3264007800d0016410436182570f622cf44708703040a0c6477f896f04c223dc46c821b06ea10ec21c80990f3e40d259ec7b11932003c006800b20821b0c12b903111d61c04827903d06ea19c412b800b043608ec3528b3d0ec624ec4168627038634a404c86551a21413e007800b001a1ec481888eb04ae01b40158029005a105c812827d04360dcc59e893b087a245c19783e71716117448381c91a1d40c612b806d005200b4818504d86263b4a820c00b001a003c820800d0016003c3ef900711e541260749048a09710a45535049882e0dda823c5930c5216d2822c25700d604cc0ec81b706ed3fc612b837701d2043448f8c758b1631d27cec00d1f3a3fc281fc61118313266006800b001e0dfc81f89330fbe23cc12b806b005600a4016904507260e54485890719320a0c1b9813d036e0762822c00d0016003c81f89330fbe23cc822839311c1411612b903f12660dfc1ba8377193208ec7b5800d0016003c3ef88f304ae0e5448387dd021224dc04c8a89171a1cbc39c860711ee2334821c5191e371e3c3924c99801e002c0068f1b11d61bec37f801d12363264820c7dd126d3c6e12b8029005a1bd478d503f86fe00ac007800d001600b41cb9039921e1f8481c4fc5a0563f1281ec37704ad40ee2c587daa0730d6481bc93707ca3eba22fc257005600a420b83731ef2117a81ac25706f21b0407484970986247c819c58b0b6d40c611f8cef204a09f2686cd0d126d40be2f7902d8ada1c92815c7a30ca220b2814c1a5034e2072813c3730b91409617d8326a0471f044165021887a20b2809c72f1511402e221844501313ff6182824a9fe30c1c1254feb86661f6a7c8c24b06f93d56544893697d70d04007800d001623843f28257043636ec20b8bea9b77095c1ba837d197f) (q (ReplayFast.packedGroup 6 0x2c0068c9900560ec449183ad11c21b7c1d488f31a2223d4724891f00da24ec1028bb511b2240447c801f033e04240b6837d07ba071c10d83e5039224cc1308353061e03643198d9680df1b7c102890111f2007c34786950fae19dc33a8dd7069a0d441fc848b154501ae005800f001a095c0158029120e0ea447983ad11c208141d8892319321b7c5da88d904aa249c035806f121e0f740b98095021214741be821b04c20c64497878b150f1c94397874d1ea9243e005800f001a233412b802b0052241c1d8892300da24ec64c83ad11c21b7c1d488f3040a0f941a9834d0fae3df43488a870c7a250c6dd80d9121e402a543c00f001a002c12b802b0052241c1d88923075223cc036893b075a238464c8205069a1f5c7be872f0fb20d4c05988cd176a240447c806f103a206421484270ec61c9427e851d0bba17942a281831b35242e005800f001a095c0158029120e0ea447983ad11c208141d8892319322ed446c806d127601ac0378627121635ec1ee881907ca1d8c1a687d71efa1cbc39285650a39242e313800f001a002c12b802b0052241c1d8892300da0ea447983ad11c2081464c86df176a236412a892712160f941a9834d0fae3df43488d2901b2402c1be890f843624ca485c20504ae003c006800b07b60f7415381bf0bda02643cf8a870e4a086c397826115120c6449b874d125d01b6005800f001a095c0158029120e0ea447983ad11c208141d88923176a236412a892700da01ac21e890b125e1e4c4168831126e10541fd8f35167235ec0df903904ae10f47e2490b8016003c0068257005600a448383a911e60eb447082050762248c64c86df176a236421e8255124e0c6477f826111ee086c5f5879d0d820df448f882d092e03a431385b8805300a448787e1001e003400589370c22242c005800d001e1fe449b490b8052243c644800b001a003c49b802b04ae0ffc48583a711c2240447c801f0e721fdc47b8ea311ea09544938257005600a448783a700da1cbc3a0892f0f161bbc7b78b469913003c006800b1fc52d1e12a89270dde1f4c2b881d70c2219ba485c00f001a002c485893712371d241fe87fa921700a47f947c58376046235fc6f1167500a606b8c991ca600a2017c6e1191100a606b8c9900520814016c901003e0d441a987d907f216a42458f9080530954493802b1932095c007800d0016242c1d789231216035c480801f12360d4470d81ff168e095c11f802f0052003c006800b005a16a482787d50b161a345ca89430d861b5c47a84bb050213d449787c50d7d09560158c9904ae003c006800b04aa093c1d683a711e223cc06b8e5312360d44005800f001a095c0158255074e23cc1d78923075a23c464c824f01ae394c48d8e1b0d8e19c40ff8ea7209e1a32753c901003e2d1e245848910be215c0258b469237035c480801f0fb216a424584890906246c42a885d009607440964e5387ee081c1a94d0d8b26331a679c64f0b852c2e26385c88a4b03a41be425584aa247c007800d0016238401780290b16343458588f10baa075c48b88f50a4a16cc679866c8a4b003c005800d11c2095448f8d0d12462c2c478891711ea175434b802f005218a4292849709e613dc3e587029a1b003c006800b11c200ac64c825707560ec475388f298d303c431f8c1e9617003c006800b11c21b2c338802b1932095c1d883a9124623cc7be820518d23a5c56a8d0c92670c5410182608a4b095448f858b001e003400588e10d9619c4572890111f2007c2db8d070d4603c407682231bc229e4241847111321a34292870b0a11245e36584a109123af212ac9171276095c007800d001623840158c9904aa1e0c3c08b0b11e6394c49983b11d4d394e007800d0016238448b893b04aa1e0c3c08b0b11e60814365867119323df474b8d1118d2343629784831ca6246c8184b0b8056095c48088f9001e003400f800b07521f84478893703ae1844612866f0ff23d3c3fe86390a560ffc5534255922e24ec5858257001e003400588e10d9619c4015825506de2b742e44255922e24ec12b800f001a002c47086cb0ce21a5c64c890111f2007c686809704960df4074810d11e23dac0eb87e1126e1a94351881b103204ac1118f2304aa3dfc79d8ed09a1b1a5c68689171276095c007800d0016238436586711932240447c801f01320b847ba88f11ed6075c3f089370d4a1a8c40d881904363c8c1be8f7f01d21d243a3812b10be095479d4f7584ae003c0868de50b9217342634f6b801a002c00788f311c23a9e47880d718d308145968e9706a60d4416383f92015245e634891704ae003c006800b0d2e3264036843d0c9a34344168f9d06fa04344788f7507ca3cd4181809920560ab248bc257001e003400588e10056326448b8f6b121e0ea44788ea7202224ea753cfef1d4d404664c89171fde003c006800b0056095c4708c691ed6243c1d488f10d2e19347bac00f001a002c47081d712c6117418c8417125e34347ba882c9ed725bc48b4c699ed6245c6348fef87ce3fbc4874c69801e003400588e11ed6245c8088c99206a1d143a482c1125e24dc22d841f18d140d6007800d001623844668f6b206a16342fe85a4a06b245c338896f121e40d419d8ad0a06b245c12b86710056003c006800b075240d44785011965a243c8088fef801e) (ReplayFast.packedGroup 6 0xf8a73fc5591cfd422649f809b084e10a453c5087884e42163c1881a96b71b9c022839f16b52f4624486dd172a3d9c3fd87f90d2a19d433b861905862f42839c51b20e5420e1fe845a8a97152c2ac87b8a103109455a507f8a3617ba83ec04b025941ee18c8462a0f32cc44c5507789fa17ba83acb3b130541ce0ee88c8993b08147524c29871a30a41d18c9ca0e3207440c885d084e10a47ed506f89122f327d1cfa30cd92d461ce8b8b01ae2d42836c5fd133541ae160845aa0d306141a7427386fa09cc1bb506784360a02832c16f07c1418e39c868ea0c324fc04d88ff10c2217442488710662417e14b81ec9de73bcc2bf505d91a615fa82dc6110b493a1631386291d09416630889aea0af18446374fef8db23fba82ac16f0bed413e3c689a29feb1f841db4e7d8fc226ba5b5cb6b0d7131ae05380a5010e16e2606c497206507e605380a507520512091c33103f1048619b821d1f1d03b6635899f181a1b0c31980ed1326397c07480a7014a162c2448ff50b4a16a40648183027e25fc09180f301e204844c584db0a5224fc04d88ff103a206420b82f506fa29e410d823f10be24cc4c14c0d81da264c635899f1cbe03a460686dd0c6603a449f80a7014a026c47f858b091216cc2d285a9092e126406481831d1a04fc4bf80f30242262c26d85290d7a086c11f8983005a098a684ca7907fa217a613cd090b65303605380a51cf916e60a381450182046a076cc6b133e24fc05580a511fe132c31990450d861bdc3778983134e03b42dc85b51032125c3ea85970b2a1dcc279804908f622fc34881fb108903b6635899f208a1bdc4c180a7014a03a4076837f074a309a076c0e9133e1bbc4d386f713061b0c31980ab014e0294076897f027e30344c580fb01f2413c23d84f320a7125c767504f8192413c2d44c0d814a029c09f80c9028a1bdc4c186c301560224043808b181a0ea42798ea508f6081481a40ed81d2267c31980ab014a03cc07880ed1316303482984f2981b1acc606837ca0a71bbc4d386f713061b0c23d8819127e026c47f87750ee629e4730868d0d221d041028c3f135d413e49f809b11fe1f542ca88190d221dd43b981fb14f5411605580a500d2410627c84fb207311cc2494e7d86fe05145d1897e98d731ac2fd88071cfa26ba635c6330b5a205404580870cba31aa81bc57f0cd931ae04480870116162c2d98c6b08f610442d285fd1d0b17bc4cd4e7d8c6624fc04d88ff194e1fe45fb8e7d166e1d243a387831d0a2a9a81ac6910fae0d42818c40707b540463988712a0170de47fe83769fe70aa43954ff18806101403b4aa990a623ba16dc71f05b62aa43ad4f5f9dd616cc2dc87810faa16542cb8f5e9fdf1cc45c44fe38a82066c03b4df58b3237d27e2c5dd1e2220742a981ab016205e417a886310da29e444788491cc2055c7cec33b0fb533ee3168cf90b4a122c2448f11103a38a433381ab05ea33ea7c9c6f11f2308f435c4be98e8e2fa27bfcddd0cce19a42ba817d154d3dd64c58013002200544a04f6f8ffa198422e4f6b90362c8c81482e914f13d6e50f8cd514193d5601380250d293d1e25a80409e77407419b88489e671a1479b48f192fe004c00a801111e13c861968da29e2f0cb41c08362920f15ec30789069dab075430986689da31d944f94ebd946a21ac5094ea79c9e30fa5c7c831171d391e18b8aa69c87119c76a4d2986fe093c2658beb12fe17341d689971a52262a688c341015202946888e43133e19c43638d0704360a0435181f712a61d8c569872f0e4e2102721c37f10821e7459a86b91676265c10d898b065a0d8c20b882d0b163d1a688c4971a22267c420879d0d6d002e0058f329c33002c78b4dbb8016390a6cdc00b1c31361e0058e469ae7002c6b94d7b8016361a047c00b011d35260058d489ae3002c6b8408d8016023201ec00b007902460058090807f002c01f4d6d801635b2020c00b008125ee005897a8eb7002c3ad4d35801634d2556c00b155901de00580768ea7002c3a94d29865a162c37b8da3133d34461bf8671049e132c5f5897f0b9a0eb44cb898b1933162c644c32d0fb52fae49f809b11fe2d1e06b81d7001e394c0968e5d10ae012a551c19b031e0f7a54ccf5b18112a1e31e8818927719cc3ed492f8a6a1472495c30d0501249e0c681709217002c485491f870e314a487c54b1e41242e3b1876d12f623aa483c6330ccd24061fd880291f3122c2418a9884af002c01f80410d861b1c475878b0d75095657284a70a1211c2037c671005a00ac035806e813316dc2aa85b480572b4c4ab802a80df378453c82610582217a035c2231c721a92016c203005707ec54d40298b1616a4102800f09060d441a987d706663ecc3478849058e218200fc00b007e00f4196832f128232f446c400f83fe0cc41a8400d81ae00ba005c257001e00340058c99005600a448383b107520eb449188f311c2081436f801f125619cc7be873d0d2200b46fe80d920161f6a00fc00b001e003412b802b0052241c1d488f3075a238410283b112462ed446c8255124e007c1b68ff10f3e1b0435c84b90ac62a1c383401f8016003c0068257005600a448383a911e60eb447082050762248c64c8bb511b20954493890b00d601bc3978d3b00da007c04c406d8f423e4a00fc255124e095c0148907001e))) (q (ReplayFast.packedGroup 6 0x26c47f85cd1326302c5ca9075058a205c8448ed51bee217a0fcc671014e029404d8089010e23fc045813f028a07e406483ad1d4a394c4c182051efa3a5c1a9852f07f20fec6f7477393562f4c3b1825d102a0224043808b1946241c4cb8d9718521dcc21387750efe0ba44d389a308c236140eb86f112fe260c0868e3903f232723b9c907132e26ac6cb8c2904ba2f4c3b18ca3127e026c3b9881d1646189c31c8085115e37942e185c112fe03a425d81d70256264c230845d008a3cb4697c2bf06351dce48389971356365c614841f131e10a45e9881704ba1d8c6518697127e026c47f8ed51be21dcc4c984891bee3acc429886911de217416282bd172a2fc46974eb38aea3aca3b9c25d17a61d8c651893f013623fc25d8b351ce21b0437b89a70436260c3b9893303f639026f8cdf1132612ec59a8e710d821bdc4d3821b1ed2260a6f8c089010e022c2448ad51c4e1f543eb86730e5e1a0c2d489a30bfa03244cd87270e4a0aa428d88c9215a044c0634d97920e265c4d5825d17a61d8c651893f0136022404388ff01163ba44c98df112fe043482c9075082e205c2148ed506ee0df41bf83a9075a086c7528983126608146cb845504c141d6244893f013623fc83a8f670b5616a430987d5103a2c8c56a8639058a38ca83ac48904ba24fc05380a50136022404388ff0116032409e83a9075a3a944c1820501a21a4458c8677103a2c8c424863910d941666f8897f135609745e987631946205449f809b11fe109c3ba82e905e6269c83a86f113060e844998e3908b63eec0fb820503f60f944c383a906b203243f090591c6937c64d58907132e3ba44c9825d17a61d8c651835b102a075c1d18f2d134e41d43788983008a04b409580af213e3a246f8842716cd3a2631b8e88a13f18e47e8c429103937c649f809b1be13cb60eb825d17a61d8c49f809b11fe1dcc3ba857d213e19b433786c10c72205c24b8a7908c211747e88f2ca0f3061442f4ee984ba2f4c3b18ca3127e026c47f84bb166a39c42e686c10dee269c4bf821b13061dcc3ba83a3063238ac499826108523ba2483c9ab04ba2f4c3b185ad0c6603b483c89a70ee61dd48588907023a1752483c9930c6609745e987631946026c47f858b1daa241c2d984970d6e1b0437b821b13060e8418c893304ca217c42b8020a163269c2d6835b127e026c265857d0bae19b408e81cf10da220c74784970d6e1b0411f8706a0f326ac07685ad17a61d8c40a90750dde174a83acd851081328e36186df20e92f4e12e8bd30d8629cc4cb8baf13561b7c36386d701da260c4cf89a719462cea539c6c300ce41e453989ab216a267c3658983075e2fbc8588216a16b29cc4d58c15187a260c370899294e71b0c36f86c70dba260c4cf8a73132541e636180a9014a1f7c4d586df0d8e260c4cf83a717092f4e5fb881904ba206c20f898f175e26ac20b899718620224043808b0c4e18b44cd85f30bde05bc27e8bd301d204344bf81d70746049c83c8375216a0f6c1448abf1346146c85750b58112021c045835501ae3a9283cc21b1b9a267c12288c90a36130442085c09b9b19c43524bd38b920df424b847704361aac464875d133d2ebe044808701161f743ef89af174b401c7524ba38e82269c3768c8684bb097483c4afd8e8a217245ac6710d9630e2408c8b514f118563b68bd284bb1d8c30a880715fa262c0448815010e113c04590ab13362e8c3398b5d1346189c2f785f30a3642bc39387e10fba204412e8bae97472e8c4cf86150ec61f7440a89ab107a2bf44c18615015602a4044808701161f847528f7d0e5e2e943e94ba3810e0224045898b2156266c30a876315fa260c1c48425102a113c3b68777044a269c4d1874d0e4a1c9c28d90af1e2e363c4c38b1b131d18564c58425102a02ac0548089010e022c4d7861517461d044d38c830fa620e43f78c310dda1be48558b6116ba266c4cb86270bde42a42e04ba3935e2a244c388150fbe20e230ac9af13162bf44c18389084a24fc04d88ff0e5e1fe43fd8d2b16ba2c8c0c286150cc20ff46e6846095fb02ac0548ba3134e41e43b18afd13561bec859c7d3106a1cbc4d78a89195942c605480a5050e07bc1424c6b8152029403387df0fd60a1c14281ef042d2bf64c58ba3134e41e43b1838d0fca109440a893f013623fc6188c6b133e19c436387810f061ddc4d18d850dfa264c57e89af17d234ac5ae88691ede0ff41ff885c95fb021c044808b131642ac4cd874d0e4a1c9c28d90af15fa17ca857c08700ca42b400b82a902e142b60448067119205bc15550ab8c5a2d72854c477098d361605580a90fa61d3441c4c6b902a02ac05486f10fa6201441c4ba38f62205441e8ba318d625fc1da85cf0fbe4252635c98b084a24fc04d88ff03ae0e2c5ae86370c72117423082bf062629e4700866f1b0a0fe46564ba39316265c319858b174630744bf4ba3932e162c4c58425076a31ac2e889930c6620845c885b30ec6267c24b86f50d6d2e5e5cb8ba2a14f125c2d950a582fe1172851cb7d0635428631e8b90a13f086c11f8983213b0114611509b903a06bc2da509987fe186c3fe509787fa1fec1608462890b186424285a4a12b029c0528065028e051406080e4a1270e341b44e478626391a848cb6d0b6d423e074813ea11b1cbc392508b83e6) (q (ReplayFast.packedGroup 6 0x8e472b84c5119214740b78b20929f20444d580ed1975239e1cf909c902303b44d988e7090e269c2be8089010e022c0eb866f0cda189c408872f0e62268c3ce8727105a105c753898f14fe41b2408c487134e15f40eb840d074619b4313866f01da26cc47387f5013224fc04d87b90f7e152c3b18313062e20b420b845d030a253c4c58d8f06d23c5c20080ef1021253e24389a70afa075c206866d0c4e03b44d988e70f721d8c4168417087a3a9c4c748e79936121e07689b3106626ac41889af090e260c3788c8717a1121e20680ed136620cc4d583a303ae20c44d78099008a24cc096893f013623fc06a86111d461fe2206c0ed13661b7436c8c131355026607689b3043602644c9840d0d861b6466286b8881b10344c5838b0132264c10d8bad0d821ae424b84870de2260c10e8221008a136426b857508fa2e7449f809b11fe03bc0758a7a890f086c5d686c1092e1ae4206898b071602644c98697013623fc4d3857d174626ac383824f09a6121c47389a30e62245c3dc87bf17860af41798231113621bc43f885f1152253c10481d31f31239e04c821b01da26cc5d686c11862022c03488e70e5e1c943938477098a2f4e28e864d215e17ca5e1c67703be1a3a473c0ed0132264c206898b134e15f410d8bad0d82125c1c587b905e6134c24388e68f132aa43c448e78f7e26cc3848697013623fc0eb83170cda19bc313854b105a1e2420b88e720f211725d1c9a701322eb45e180ed13662e8c6084bc384361ae437a89831b8a264a5d6c0ed136602644c987630f261e744d389a30afa2e5e39887b8881b02644c980ed13662e5c4d58c1513061b845d687630f2610344d34bad8132264c5cb89ab182a260c02286e104361b0435c84970dda36e44d34b978132264c5cb804501da26cc1d1821b03ae04ac074837d082e10f422e8461131e0fb418c8bad135d2abe557822e972f022c044808713062e5c75280ed13660e8c10d81d717860df40748fe49787105c21e8e4f131d2e5e07689b30746086c1d38375082e10f44c78ea91cf9026610d809913162f0c4d58b9701da26cc26889a7178626ac5ea8bd301d20df420b843d131e393c0eb8461130e0c6457b898297ab03b44d984d1134e02ac0528bd497a712ec4cb858b17a52f0e07689b309a2269c60a86f313061ae418c86db0ec61e745aa89a28133026407689b3043613444d380f3132e12ec61e86bd0d8226ac36186f70ec61e744c189a30e62310c48b409981da26cc1c5821b09a2269c05580a501321f645e189ab17a62f56360879d134621046258bcc97a7125c25d85b7132d2f0e61e86f3132e2f0c35e4b0590821a34539c47b09f5026607689b3043613444d386971e3e0d9420b8b05135629cc36b8099132e12ec35e86c10dee1d8c3ce8983134609445aac7310f7502660ef893f013623fc2c58c1f013218d44368e6915da080c1184b05987a1bcc4cb8c0d0d7929ce07689b309a2269c48b89a30f3a20b43608627092e12ec6c08996922f1b5c63d44d18f262c1212ecaa10c2621720fcc78310360bc46e640ed84ba2f4c07681f9182a267c3b689a70df631aa0fcc98303f2265c0768bd30156029403484d1133e1db44d389171326172c37c8f4b207213e248bc0ed17a613444cf876d134e19c412e81f9132e29cc3b180ab01522e2439787e70fa5134612e835b01da07e462c899714e62f4c3b18ecd132601142448e1709ae15f424b89a70dda1ada0fccbd301da1d8c05580a90c6607e44bf84d113262d544c18615134e245c4cf86ed21652d56268899301da2f4c3b1825d015602a460a899f0eda19c436489a70df62fbc3e9877383ee1cbc347461583ae2d52268c1f912fe075c319825d17a603b404480870116185426883ab1d4a2e8430887dd135d185660a899f0c2a26bc308866889a307e42d6825d17a603b43b184d1010e267c3b689a70df230ac00c801b0baf046480544d18b1618cc3798c2683f303b40fc899f09a226bc5d18b9889a31f7407641f981da18cc2d68bd30156029404586970eda269c61689930ba21be47a58f4309f103b64d58773133e20545e987630eee268c3b689a71b0a1e0c3c0825d06b624fc04d81f9132e18cc07684d117aa19b464e811d0bae132c2bf88d1194621a264ec1f9132e18cc4d58773133e09741ad8bd30f021e0c3b689a7102a1d8c3bb89a31b0a13445ea866d193a328e2148b36993b24fc04d886d10a6220c46a8fed1d1d2f56363893f013623fc0ea81d7039e21b4434888310ba3a3c35084a113261bf44c183a1126513462c58da883f326ac3b9899f0d8e19c40fc897f03ae328c34684d10a5a380a268c9ab0ee6267c36381f912fe0e8c0eb8ca315a62efc5e987830f021db449f809b11fe134431c8817010a21a4230845d115e217418d818117a913464d58773133e1b1c0fc897f0746075c6518ad3177e2f4c3c18781127e026c47f84d1193a2172268c773133e19c44d586c719461a340fc897f07462f4c3c187810eda24fc04d909f1526075c3368ed709a1328e4d58773133e07e44bf81d707462f4c3b687830f021ddc40a893f0136241c41c87f518521d2c46f8c9da13e21a2614c2c1058e118a483c5310a5619ba0fccbd30ee6267c3bb876d135609740868907185207e2483c25d021a26ac3b9899f0d8e2f4c3c187810ce2) (ReplayFast.packedGroup 6 0x26c034897f129e42544208809014a262c4038089010e019404580e9020a411c60f899b0c4e17cc2f781710a3642bc79a40a99cae1c9a052c0ab014a30fa053c1f10425029607689b3015609f420c898f082e20c44d380a913060c644d5838d06b6026c12b806912fe029c0528087065a081477f8261123e0d444d1821b044a0f94064899f027a051c3ce86c1192216f408d427d8152260c4d5838d013601a44bf80a7014a0224043808b129e3a94196820506ca31cc1a840a9815630fc054821b13560e3404d806912fe029c052832d06ce03a409e80c911cd02a6206898f013626ac05480a50112021c045827d03ee24fc47f8417129e3a944a98d15123d253e3f080aa927f323c05548ff814a02a404d827d03ee02ac4d5838d00d225fc053836501d204f40648351187d103605589ab071a026c05480a508320cd41b1821b04fa07dc5da8c3e813702ac034897f014e0294044808701160dfc04d898f11fe262c19a841906ca03a449f898307663a941f38ba7069e0754064813f130e10344c9493f849e3fd247fc06912fe0224043808b07520eb4752896f1305026e1bf825701da26cc0558831134e01a44bf893f0136022404388ff0116253c4c583a9075a10f47528983040a0c6477f82611346086c1be80e9021a265c778858b183e00a42db86270c6a0344416879d133e19c4035821f1e91253e055894f187d26be7e68400929f0d6c1bf89ab04ae0d0419683b7049e386c4d7840d1326411437b899f14e6253c4734a738ce20cb407689b30156095c70d8831134e01a44bf893f014e029404d88ff0e861d14473886110ba0324068813f01d20d9c79c822b0ede2124252c4a50d4510364d580ed136602ac41889a704ae01a404d88ff091215f426d840d1dc6011a4d7c32d01da26cc05589ab04ae0dfc70d835b06820edc1278831134e01a404d88ff11ce253c3a1874510be215c02389871696264a4c3c0ed136626ac6948d10815702ac46bc7b1107d02ae4d580ab0742261c4c140ab91ae269c4d789870c222e643a487470e72268c0558d4700d225fc12b8a7313060d043e087c70e4e24fc04d806711fe1ff458883e507fe263c428885f055221ec42b821306b20ea44c58ea31326008463086ef203a267c06d82250b561a2c1314a7380d225fc49f809b0112021c47f808b0192037c30890990b4e0d8442e8df920e6266a4c3c06912fe235c4d789a70156095c37886fd0766267c4c986710c221ff41f28ad5091207dc4adc5ab01920d6246bc9af0112021c0458ba490070aa439340ab973203b44d980ab01521cbc39c904f0fa5095e4d5806901da26cc04d88ff0d861b1c36e86d7171e1b7c4cf8993134e26bc4c18c871782381426884bb096a08e44cb8257015a18444018f4f1202302460c83ff11ad253e49f809b11fe03444a788110916120c47c891f0d1e0fdc7b2494f81a224fc04d88ff0c1e168c34a868d040e07fc33a8a9a91cf386c49f809b11fe003c72983511c6a183c7c4885c919308dc1ba484b88322fd2206c48900d224fc47f8b951c1a3d9c33b8675008e034468f43118bda0f7204cc45d08c60b9c18d406980d2269c07689b3106201a44d380ed136626bc419861100d2269c04c811d01da26cc04d88ff011632dc4d1878d17321cbc3a487470e4a3094313909910be234c80484cb091242a42ec8c190b82265a034c0691f8226ba034c0ed136630141d18089010e022c03487630fc23a941888099133e1b146e68671172a1ee43dd857705ca2322188c099133e035c00786c50ce21d8c35184971b9a086c70a80ed136624fc04d88ff0e8a397442b889b0622209c41281d707f2049c096885d01d2103471a8df90b920df42be87b70cbe265c4c5895b0095103606b8099133e075c093800f0d8a19c43518dcd0f7a0b9479e866d17d608bc2aa849b10950c4606b8b510d160d4a034cc3f0132267c338893f013623fc06b800f00d2264c5ca8489192a1d0c3a28bdc80d302644cf806909960c445968bea8623132c04c87e50f6202ac052872f0e62268c392841109ea1c0c1278bea80d302644cf80ed1366201c36286710112021c0458069092e1aa435182f30ede1d944d18311081a132c25987e11d4a2324397872717a61c92464c099133e035c007893f013623fc5968ad3040e39747348857039a41f2206c99f0ce2022c4c990a9211a2e52188c9970b16125c04480870116265c26485b308ee3a1204cc099130e39f4206899306221bbc7e089a6902334942d24311862226ac206899301da26cc08e80ab014a23243c9879d134e268c4208a7317990c46656809981da26cc2068993013226ac61e89970b162e7c3088c10813303b44d988110f3a1c2406b840d1326026408e87e5073a232436186f70dde260c4d382051de240d41a98c3b04c2120c15f87d70fb20cbc19983110b4e184c83048c98156029403486b7166a12d42ea849309f52046206899301da26cc05580a5134619cc46489ab1022260c37b8bc1134e1b5c3988b04919302ac05280690de621048204811881a264c36f82050ce603b44d980ab01523bfc34789a70e5e1e4c37787d2890f0cb41b3440d813230c407689b300ce01a4265840d090e269c40889ab11ce260c37a894f135e1d8446489a30ce6325a464c08900ce022c034879d0e4e1c9435c86b708ee))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c17f82f713d21fac7514e738df6170c3ef87dd13f2395e0dd87f90bf6181c2f989ee98c31bec2e585c1096612dc2e187df1bc227cc69289f5106627ec3ee89f90e5e395c392872b0ec6318475281150222279c6b682a91ce5395e39786fb0b96170425984b70fbe34944fa86f91bc227cc4198e7d0e4e1fac4a98e571d0a3a9415382ff05ee27a4751c27f07dd3a163ef87dd13f21bec2e18de113e604540888d6d055231ca73ec6fb0b96170425b85c30fbe37844f98d2513ea20cc4fd87dd13f21d8c63087231d4a04540dd81c113ce0f8c739ca8d13d1395e37d85cb0b8212cc25b85c30fbe37844f9810b020e3a941528d6c9b2f365c39787e91cad39a62ad8eaa9caf1f7c4f589f10d9237844f986fb0ce2170424b897f182e1c926cbc7df13e233644f54d258fbe1f744fc87410ff21f7c3ee89f90df61d046f089f30bf6181c6cb89ef0be60b6c692481f882e207a701c3af19dd36e60b5875d011931863d087a50f2227c44fd8f2b13e91bee3ef8db90fba27e437d8c609a23070c0e283768df71bec3b186270fbe37844f9878d1a211bee3ef8de113e638d439787250aca1bec75281c31cae380c4fd86270fd60ddc5ae89e68df71f7c6f089f31c6a1cbc39389530fba27e43a089f51c060bfc17b82a713d20fbc37d87eb04fd02f605e81569c0720cc7014e5d8b1616344f6864d13dd395e0e287df1bc227cc39287270aca0c047524e359b721f7c3ee87f913f1380e3ef87dd13f236e46304dfb85121c526f8c5cb12fd37ae088816b018d37863ef87dd173627e26ebc2470d7136e63ef87dd0c2227e26d7c99313d536ae0e286b90d6e366e2b486ce9b2f1f7c3ee89f90bf6181c2f789ee9aef1f9c35b42db80ca05bc0b3816d0a32144c28d8ea500ee23cc15282db0e4e0c246bb8d8585b20f6a16dc0650a36144c0b3816f00ee0b6c0474d818e4e27ca6aec81d1032177417a8553170d34a66b489e89a4b3e7c4f44d1f848607d268ac7e70d71344640c89fa998b31bc4f94cbb894232e63648b40995b27a419a89e6993b14dc28f4c9b8c52199a64bc20513a532561c0839313a132460e08446991f17e42f7818f02e1321e03886248fff18443ff4c7f8e82286a63dc0c502e131e642086110fbe3182639c9e7136e27a4635c38b08323aa2630c7f90e822e344fa4c3f8db230fa629c6c90d8a28aa615c06500223862606c9f51da227c226fc4df09ca150a420c7dd14a620cc3f48a610d8a30344208a2f091215f46218a3d1ce6170254ec58f03fe2a72420c7dd1066294c60687e70fd229846158a4918a230f43ef84f109f6314c2b184770992170c42085f3037603145f9803b18d601cc03a8171082a3182635c1bb17e6031428f87a5105a31ac21f876100e205c2420c7e90b861f7441987df13f21f9429b86250a3e01c43b08c6b104e1e943918aa317e6287c08a810b07ce21044e584191a8931ae416872703820c045f94c53892e294c36289f90bf217bc2fd8d43031e18942a08c530ad61c9462b8a5a98a7314c2e184b3037603145f981710076318621f8c5985460f6a629ca53147a162c02186c5135a25d45cf8c09183238bc4e580d911f201344f183190726099a628cc4b0bf217bc0c7853d0c49312e2ad85330b0d310e36284a1187f122463f4c3d882217e42f7818f0a7e1892615c7dd0fbe27e42fe8c2b0b8228f43148c2d145e306423d84f10ae2199a615c58d092e30ac5068c3d198e28f261ec58d0bfa37946184c2b892e1b14338832d070231444168417187a18a46154c3d865a105c1c08d2718573ab451e4c0d8fba1fac33887df13f21f944148825181a1954326865717e629242c68c2b06ee32244204c2b8b1a17f40748c2b18632e7c4e54c2b8b1a3764420832d1ec2287c6098dc714b5303631387dd147a30846064c2784760dd244ec0d7072a2272606c7dd0fbe27e43f28377181a210260ac1d903b60644026814298270194153875a9823065c20a4c0d8b163c82602c3090f552fe625b85c097eb129c63b4bf380ca004c00a8011126d2fbe27b84f90a76124a5f5ce4f13952f7617d828497ab07045604bd3809a0a125e8c307081b01942064bc980ca195c6c5801300223dd401f803d06f92e2e1ce8b8a80030d040004bc1871642025d7c7091ab92eb61c28cb88c471cf463c46218c4201cc3114ba58b2636ba5d1c7d71e752e3e36c8bf296ff1b6464b402d804a00b247cc02511f12d8e36a8c38969700e47a44b2f86820fba590c0251bf5000640a8000960b00dc6f04a7f924a37aa539c673202126ce1ca8b7e93570e4c6eb49a78db63bc24abc6cb12ad268e2368daa933f19e45fc49978d963aba4c9c6731fdd263e3cb8f92921f028c487498b80723c8a4c3c79d0d81260e17f8e5692ff158c854494f818a3c9249fc0650026004400a88ea91ff2d8c47347c5818a1f12473c06500220054009897a908328343ee8a0a8d9f0194597440d8026366a13eca691cbe28f212bc38118a503b64508a788197073c5e440ab81960d42054c6cf1ec5029621e8374813704341d48378811718dc5a7408989a6197c5c84087884a3c5a034c2c3057e0982032cbaf00c9019e3088cae80cb03b44d980ab00d225fc04d80a51316253c40290951082019c0868065132d019e044806706ee0de4413843d0151019607689b30156) (q (ReplayFast.packedGroup 6 0x2ecc4f88b37098627b23e7c80f026227ec3e789f51b3a1d8c3b3872513e51f3e4078b63026227ec20b87cf13e22ecc78d89f28f9f1f3c4f6858b1d4e27bc5b1813113f6105c3ca8d6f13d6122440e85a50c4e34723e7c0651d4e27bc4078d2516c6025416d89f7026227ec20b864b0bde2de42fc8813155a0f6439589f31766206c3b3867313e21d8c4fa8d6f0d6e15bc4f587cf181607dc16f4ea7826227ec20b8b02901f04c44fd8417101e3a8e58189ee901f3494407813113f6105c58385ee9b3b04c464989fa9b0319c45ca4b6385b61f8c0328d9d0e5e2fd44f68b6313d604c44fd8417091236042d285ab103620742c680c90ec6189c4f78ea31d4a07040de814b1bd617242fc8537155a11dc28f8e2311e53a8e09889fb05b627dc20b8b6313d6360440e863910361d8c36e84890b4a16ac6fe858f0b2238a46ce872f130a24344a682e1060229e4393884513e607ec5d98993139e27c44c789f49b033674397813113f6105c4c2890d129a17ec2fe89ef02963a941708309060236043938e0113e6206c3be881d1cc718e453c4d9d85b627dc5b189eb026227ec20b86dd09122e5440886710bf617f440d881d13e227bc3b1865f0296134c3678b6c89a71b7424484d29b031cbc39e8d8096c72d8c5fa89ec9907059c1f04bf5826227ec5e9c417166d2d8e5b18bf50b9a2f4c4db4bf580ca0b6c4fb813113f6105c486894d05c20c2418283011cc627c45d989f30e4e1cbc3f186c715a61d343a989f502ea1db441087bb0f7218e415e8ed297a72d8c09889fb082e3a940e281c10b922ddc24b84bb09ce27c464182db13ee0e8c09889fb082e2ecc4f982db0fc6252c4fa874d0fa60c344234b6397a63a940e28b6297a704c44fd841706120c141808e6313e22ecc4f98727026227ec20b8bb313e60b6c3f1874d13ea1db44a58821092e189c2e04b638382170a2a5c3c50bbd13ce3bb89f285d71bf45e9414b838a06f42f9413393ee0e344f3413190520b6c4fb8d251b3a27c436381311d4e279c0a589f3106227d40998c0d0e6215dc3dc414b82623a9c4f38d2505b627dc1c6814b0a9620c44fa414b85b627dc6ce89f10d8e04c475389e70ce2105c4c2890d129a1d8c18486a31d4a125c0e084410b9227a44f683350b162b945fa41319b3a349416d89f70a8a20c4751880505d604cc3928563026104ce4fa89f1130a24344a689f3181a052a098c065012e0254175835b088e34944188ea3100e202440287250e4e2a4462584110a1a145c1ec82a1055227bc03b88f30bfa16342d285a7091203244f5819d018e076c098813309e50bae16d89f71b3a27c4692883113ea3a8c40388050a8a19c43638985121a25344f3843d13d20bac4f98725152213f44f785fd0b1a17742d287db0bc618bc245848306760cf40a88aa1108a217453c8745062e1dc43dd42eb8ce21b1c3b28731122e37343dd871517860bac18b8b629d47349441889f50a8a36744f8867105b627dc3638985121a25343b187a313e61cc40a589e7087a27a448b8715051e0a341488b6399da3734104822f10de22420a5c7310ce21b1c5b18bcd091612242418ad30f76340435182bd062608244488897117a21a46fc8aa110ca12ac07d814b0672033c05f4d9d9a4a0b6c4fb883113ea1b5c34b8417121a25346ce8ea713ce0e34751876306121e7475289f3088219cc3988bcd13d233b43dd84831b1e0c4c80e8bc320313a9e22284431d493a8e692883113ea36742a589f30ce60b6c4fb88070dae105c4c2894d122e2f5c5e68993090627ac7518ea50d9e110c35c86c113ce1bdc25d838d139e27b480e8fb500593a8e0de8441088a17cc4f489e713de3a1619a8ad08a970b6c4fb8d25100e201436b8417130a24344a687250e4e13f414483011d4a067c0de8441088a17cc4f489e713de0cd41c685fd0b1a1f6c34183cb0bba19dc7d083e90a9639026cecd25106227d420b80970f4e201474289f30e4a1c9c69d856313de1adc36085fd0b1a07cc2d2848913d61bdc6ce82489d0b0b6c4fb86d70a8a2614486894d122e264c39889eb09721adc36086f7043636544e78319126633b40fd84610ed6073c7204d9d8e4a34ec27e856313de1b042fe858d06e617742e48d9c9ce7089411582089c6b01342ea4de18bc617740d68fd49a4b0b6c3f14c618b161bee19a87da85b71f7c69289f505b61bb46f089f30f161ae470286fb106627ec63087e90c6627b45b984c10b8638d4397872705fe07cc7528e57822202326cbc1c1018d31863f480651b2e1f7c63089ed1a4a27d46f089f305b61e2c3768e0509821bec41989fb0b86045408881c113ce35b46bd8d5113d1365e16d87df1a4a27d43768c6113da2dcc6f089f30f161ae441986cf1d4a263c60983ef13d131863ef8de113e634944fa82db0dda414c70242db8fbe31844f68de113e634944fa883313f61f744fc890d130a27c45fb8763166e105c31986110b1619c44a687db183230243fc87fd09063f1439783e5078227bc39289e905b60f72630c7df0df61f744fc8d970b96170c2e084b718c239cc72b8ea49ce701942e587df1a4a27d437c86fb0b8212dc2598c611ce637844f987910e4e1cb43a8874f0a3a3a144f482db00160f82742cc610fbe1f747cf89f89cfb0ed469c4e738fbe37844f98d2513ea20cc4a98e731d4a) (ReplayFast.packedGroup 6 0x299c52e8bcd14c5454e15186270d8607d40fb881d223a29728a8ca1d171626ea8a7c30906021c9a8a4c01b092610440399148832327945348a5514ba0644531514d905217c28a4d149229707140de85f0a293005c0b885f6a28f11142218012a28b025404b844ca287062c0b8514187de287a88dd11b14c12d5e1978b56a27f27c44f689f3015227aa0c8c3190eca42520a1c143028a0644072513d8cf21a9289dca1713e2393c4e15139943627d472789c6a26f162c51c513593ea2c544e351158b16284a2fad115012e025400d8017092610440398171089a19442fa51338d222ebc4f9820513b944be0fb912e9abf357c534512f99961a42745ce8b14b1445688a801b225e1be4248512fa22a006c23d86c30822124437786fd225d44c63f08838a25744ac4fd512f9fe617bc31386511996105c41c87e10f9e44ac89688210eee31244ee512d9892276a895cc4913c944a652989e3195227e2893ca690c6628f2890c6331469445e52784a114554456890911500361b0c2498411092201d437986ff222d3bbe5308eef14b5445e7f985f707b2445c3ef8218a22f07d410d87dd05b6445c5348a5b17da294a892c6331475448e52b89df14be27d43398f7ca243445441e511f922e296a88ec6730d21446e5e68a5aa23328ec51c8bcd146d445e6a98a88a22344444fb51158ca2444e20885eea22327d45e689f2a21f102c03b510d82ce065c1f0510b94fa0d8a884c5410e49441e03b85131ae14416393874f1a6a440e7968c82a20306ec062811a885b1b1c6e6442b885610b453c41cd839a19a40d8812aa1ff088c3bd86a4a17f004c85f50fd89122f5c54ecad51c5e16ac54e85a4a1f730642d2858d146543e619e87da82ab05544d150f78f3a20b287ac79d166937163718dc49b7f05446df4ddb8742376a83ac4bb20e943ce20884f4a1e3195c32a840c8e671ccc60d50ef944615f479e42cf837e0f8c69b82cf055942a68548655105220945e490c1848e0df486085bf1ae942a68548017217a43bc2218445215943be85e882d0d6a2fd2854d0a9105a432c3ae90cd0b9142a62218445104e42a485688e701224354876c3730d8143ae0b6893ea1d322240ab50e78bfa2e7a872c831149d438e11d837ca1c3110c2228014a1bf08ec1bd50dd875a433a86dc6f71ec5432685e86572191436611b8cc0a1af17f452050d5802a12f46c5410f888a043c1be4f638f4e3d8a869c23f15c143464188a3ca19f1114084837aa02b1e4c80a50cd89820102865c11520d5432685e865500214306660837d17ea41ac860803c9983111466050c78986338c21c843b11cd43165e886bca1871b043ca87970025430626086c0a17f004400a89029cef2f1c18a826683a3074473b50bd8226172285dcc2b06f142e63ca8797185542de44a8860a16b195c08a86b50b9142ce4188a38a163146c7564dfb9bf60f6a857c3a719dd42b626084c300220102854c24500261e9c69e509d802a00440098942a12b1ccc3dd508d815e040a844c3eb1da54206142828305a60c9a83ec3a7184d41e65178be1145104a61d28045025141d637b86baa0e71574262506d848e110c1ba506b8f4e1ea46154d8b9b161722831c359027a064c0ec5061827a06240ec50598f220c843e94fdb8efe3f6a627c6330c221ff46278b36a09f181c2f150458f9a1f1c16f50418b1a17f42d34ff98be617bc0b3851300ed0e661fd8ff908ba2a245c682c11ed605fc1cc4d33881234ca81cc3a3071a26e264dc5fd193540d62218b62a0332edc7695011863238aa152c2a500253fd633c8db29fe3102c20480769fdf10945004fed848a113a7f2c81b16462e1a7f1c2c720d504861c481209fab0f646c94fcd8f1e1e440084fc58d8e1b7c4ed4f998dbe278a032c0651fc5002e032800a9c33019470c4dbb80ca36ea6c3c0651b0d35ce0328d729af701946bd4d7180ca35c2009c065002500460328010802b019400a4d8b80ca362a671c06519c51d6e032875a9a6b019469a4aad80ca2ab2257c065095d013e032804e80a301940284ac180ca2b0203bc06500ed1d4e03287529f27163c2c88a7c9f1301941ed83dd0542059c03b4f678d8e081c56982c706993d9637787951ec712e435d4f6180ca103400880150026010435d4f498f26134435b84b90d9d3d0e33886c70d1930ce1d68c32829b21840a6886c9e7719cc8314f39875a376278cc3951e313a4603280151d21333e03286510ca6333a4d5c84510be0cc44d54f2d80ca3fc2209c19b08253c963338ed71de53c8e03286f309ea13c42e8804e9e3701943a987269dff17042e485cd022d3bc60328077155a143c2f74e9380ca00547494bd580ca0de435e8bd50d713ba62b38ee38bf22bc42f78ed1831e203a766c43f07b60c0c4164d37838a34da759c26108a20d32757cba310c13ab6395872506060aaa753c0650026004400a88d89d4710646cec38d18ed364e18082aa9a4b158c23b851c99f7006c28b82ac98f71bd435c4ae18dee2b825fac11306f92d8e3d4882c902733e42fe858d0eda33ea407c1bb18f51f3e20b813113f62d8c3e7880f13e61464751480f96c61f3c2b2856317ea27b42e480e90ace0b6c4fb813113f6105c5d9881b13e21d9c36086b713ea086c1b986f113ce364c1b447cf96c604c44fd8417101e1f3c2b5872513e6))) (q (ReplayFast.packedGroup 6 0x1cc03a8eaca3ef00445f9893f002600743a08f42a3eb082c0fa429b8f4a0a6c39351f382d602328f8c25d107d47be87b8d3b0ca620944c3872705fe239a8f6d1d7230f08ec1ba837d075a461a8f5c7a9047a1b028b6c82d23d217ba88dd15708f645b488d868d0faa416a8f4c5671991479e37e8490a3cb10944fe51e3854a1c9a756c5f71ac2005c75651a182c205ac8d08076a3bf17bc8ef85f6a3c33b94382878b0e494686711808c84bb09742088d46a32728f45298b91145d32b620c8a0c97bf3344656425da342124412e86fd08f61b0c3f083ef232510ae4d8893912f228845338a5513ca283c19a8225071e1f6c348858f17be37341b181fb108a155c21551df837e030a8eeca2123b71f841f75159a2b220628ecc24706f9475e0088e19081a0df28e9c38d22e2279a8c9d1931431472620f8a16891f3b94247853f0bdd46ce20f8a1ea35b107c50c51a184ba20e27dfc20513f10976418849104ba1bf47df4d578ca2194c6ab514b802205c27dfcd3f0d8621ac23d914a90d7287c53289e3141a0e3c20c886a84bb20c412e4c4993c631244fc425d861234fc36184910dfa13b426e91cd199611ec5c0849308223efc2fb80730a4205c440780ad06fa086c8a5893512ea26b45298a6513c628f43488d071832080c0fd84a704b9452e5d78cdb1f5d34fe37784908baf1ff465b8cda89d7287c5f589f8861334fc8e485d709d60c2429f85fb08f61b0c24a86f90de61f748a5515ba26a28e2275cd3f239213ac2ebc4750e56453c53b83d90bf207148d644eb89d6175c8e4847308ea34fc8ad883d087e005432891b2a29b306488c45d7a39211d469f8309229a2ab42eb912f85421caa2ebd14d1a7e0c24556861f0a7e125437e86ef09de13b427591c908e611d423d915b0812475c361912f23a6113c00d8019087607643f080e523420ef42eb512f86020bec89782dea29b30f469f91c908ea11cc27591d708f607148a6914f14ee1e3c00a514d882e45328ebc43f0882005432887990add475637e848ea2b707148ad51d3a3a6113c0e081c50b8d474e21d85c10c9647460099194a39f2eb44e551cd8c9a17028e5c3d90bf147265c08308a38f0cbc1e851c58bce20ac39251c3871e2ac22fac0190a3617d28e0c9fb173e27328dfc58b1479331666289f4a27f44fc4fa51bda22a16928d9c8270add46b62b680149a7f34fc18491ad0bce46bc8d951bb838206f4063808c90d7287c5068a5310d6278a8dcc53f092946de1f78a19143e466479d4d5797e6005400980111aad46d63608ccaa2b702540de8cc90bf134fe184880706122e04208841708f61b0c69f915b2359452e665914b1ddd46b61848b81082200642fac5f50bf1452e8ab87f89a93306451e4d3f803217d441485f88beb063c0de8170861334fc6a485f5082e10448a590550bde0c24392882b0ada00548d64309861229dc0474d3f829635248a7844d029635242fa8829229e17cc69f817100e2364c3938827089946ce0e291b29a7f34fc00851b3905211328d8c32f069d46be1848724a35b2c1c481519b956e466c2f751ab8022159482a51a994b628345298ca513c5469e2e485c10b9e253a8d2c7ad11cd39e673c89fa9d7b280475e89d6965328744fb832f079924165948904983b44545098c1d137530be1978c2ea34719e481d51a1827e0dbc0a3519f87de28828cec097088d466e66484750121466664b89e889e713cc4f8519789422d028cac64b002a00446b6519393d2325c88e5191897a01028c7c4dd231b11cc2625187818a04628bdca5b22b31ddc5295143943228745e68a1a9a931f9c2088d490bde20a441e4d49a28610448bd85ef1052189c3f09159229617d43e68d4908ca00542fb864b07b20f540b387cf230e123437e80772313085416f5187882e11ec36184950a42461c40e9188a31730b451d5189927228fc52a8a3122ea33a28c3c4170d861bc440e9182a30b0e4c006518394ba19cc8954d498822124427685f702de35b46a451818dea3f728bfc011003945ee2fa915922f6104420b847b0d86456c2f7517d91ee2f3400e517b8822452c23d86c3151e00540088bf31aaf355c47b5179844a2a928acd1430822452c8af85f5082e025c1848305087e10e42fb85ef02de023c23291590fc21f743e786c122e245de313915f08f61b0c32e916f01d221cc2e284ed092a14848bacccb1e2620748b9c03514ba1a443118ed503fe21746fc8aa1015e16a28b8c3970702282a8b7c81d177a283a8acc47b229b189c8ac51438822452c8a1844d0822452c5478ad7229945ae0de844c95af00540088ad70925455652d86731ddd2dfe52e8a3114d2298c3398b7ea287450c3ee8093082217d42fb85ef105211248b084ed0c4e025c8af841708f6455406186c30dde1bf4665865d0b8a0dbc4078071031a084c1ac87cf07de325c3485143882245ac2f740c38186450a8b6ca65207e28ea8b5c47b0d86105c414915aa2d3354c3fd5167946229a452a8d6719b1459650f916393f225bc4f151618922125400c8ad689d713ac29d8494a2bf13742398490a2b31b0c8ac515d93f6279452a8d671659455640e9154a2af354c8ab5153854607d28a4c43f0882004a2fad1490bea105c23d84111fe617bc0e280130d9e10fc8a9515b8c4e456640e8d5ea2af296c3988a60a2ab) (q (ReplayFast.packedGroup 6 0xf9409f8f56863f189c23d86c319961a440fb831f091a1ac451e858b23251ac65d783d6863f01dc14c831f05be3cb43f146af87ca0b7a29ac29907b5124e9138c191471123e11d830a87af28a45268c2d146d09ae14c826b05bd0f3e1c68a7086232d74506425d96ba281a120cebb205e47ec00a41918fce090435881910612124c1e7825d08f632a429a8ff11dca23cc24791a884bb1ac41e78241092640bc188825d104a1c92188c30903220c4424943cf832209046ab83cf23aa14d42fb83d70f821ca21e7cd570612064412084931dca1ac435783ce9dcb3fcc2f69230879f11ec65485351fe20f3c41c4d578926189c1208191061233dc6ab91d500e601d429a90551d76023c04887af220e311c85f4d578d62124c12081910d5e0c2423d8d57079f123c1e74d578c4e0c446ab48f3995217b4918862707c60a841538077032e3b9447991aa9dcb23ac00e8c451205355e82a92410e4932a62fb83d70e5523ce0e180c6891f194c0b7900323550f3e47988eb19522382120c3cf23ce0902076cccb103a3c4c348868d058a206427982f5091e1ddc4b4874b085203b2247c965072e10a44348a7f1152075404c4241891e189c35882410d5e11ec3618d3f89ba460a624ccfd14a11376665881909e61a4489682050eee2772247c3cf0d62064469f86af061211ec361848f24861bf414e83db0812332c8998c48879f20f4120cd3f03220c241e7816d09ba090437e8ee5151e004c3cd82a3046a0c84185424189ba064469f86b10d5e0c24361915b10620f3c0b3847b1aae1e6c15183db07ca105418f830b048244a45d7917ca2b70c248b644dd83220f3c0b3816d1a7e005c35886af061211ec381870109da13bc26e91cd22da189c328801305460f6c1f281d901ca47b4705d101222204fc7059135941644d451d4e0ba2b62d445e689c49a7f1ac40c8919b0c4e382c82a88eb11ee34fc0c8919b1c1641548af808f08f61b0c4188d56a2bf466c705905522bd49165c887d50d51490e2f785f30a6a059c03b51e1884a281a69fccfd12051ac60c883090d6234ec03691e11a7e0aa400991ef82da0f8a8f0c6ef0de2478269fc6b11a7e06448f784938bde14d42495241988e240a8f7c62723de104482a51ef803a240c485c90b103134fe69d830923de1e7426e8cf509891ac669f86b0a47f44746aa87391f7d45f652c89f313ba281c102891ea2bf11ec8be46b183221abc23d8493092210448af80750dee415475d85ef04321ac441e5153a2a6090c00946b18ca245f48a986b115d145f68be8922a47b0cb491dca091e0a2742135c26b06153efe7df89e2a473023c048808d234948de530876714d148d62128a04a467075c4e1507b94ae41ec4ee523185520f8a831c64d10711abe5c086af09da1242357c7df09221f8483186ef106e124483186ef0fc2457c18486c30d5e47bc88d5063a0c644c28ffc77717ed47f6009824122a5418e184819108221b0c23d87e120aa124c290849123ee1bf48fe8ff3199613bc8af8a8f23fe473400982a307b617bc34881f70c4e0f9400991530482046c1ab835520c63d5e9088be1141a28f47ab89caa3fb2384475808f0062230c49b8091011a19c430891fd0d22163c2c8802d240f16ac0c087fca3ef1f8441f51a99246023c048808d23ed458e2128a0aa2a7454c00947af8f1a441a12ec72523f61eba0c8c25d0fba06426a7ce5f1469316e90381188dff025c6a74191a466097424886f30dfe1be4249807308222e048b1830918b61b0c91a8191246246a291ac7f106ee203c2fb52338fbe0972918d231246600044f889cf12be279a919c9d3142e288450d8a190eda1cca62dd1fb205e316a918ca2114aa27944af8a0ea2c7458c417825ca45f276c4b789f0a45b1064502516384ba11ec248915f09da1bfc8e691630fbe48846a45163a4161f7c3089162a45725bc4fc52298c2228f2913c61114c148963088a528d5f47343578cf4a4472c4450e51bd962246f2910c7fd07da2e344f4521f87da0fec4f4521d93a2376c5044089947e393460c84a10111486e0d78a78a433107c5085217a31628b290aca5b207e28da908cfaf14b546b640e92112359484e2068c2b06f548463bb91c8a41f286c00089f4a41b031401e4e4b9c962882905c611143d481e0e19206a41344945335207837617c2817c519205d40b628c902ca40b18cc5095203872e27ea1e7c5f30bee194466442eda0f6276a14ac3cf079a0bb414a520198ca284a8ffc6530612408a8fcc01102ca47e2573cae712193af65098a0108323af28fed05b17e547c6120837ca31f01c40b2808f0555454650e89e1222729444af8a0aa16f45444f44eada16e082260ec4191411060e2d481830b492ba64738d7512f509765c0825d08223aea195cc1d13f90976195825c8183030401e432b9702104475685ee84bb47c45c0911304ba0c241958703082217dc41e847b0ca219348f687e115d144d67ab89c895d32f7c665903b22310cae195825d10790cae8f88b812226189c12e83090ca2193466485f723be463c23d86c30926124456b807300ea148427684ef0dee1ea4407832b03b235d409f82b10616091c3f08c352222450c5748a5913c23c1452f4ae9a2322ba489a8db7179a25a44ee89c501ae00a28fdc72506061caa8fcc29b00ed3ab65c084930822) (ReplayFast.packedGroup 6 0xcfe44c8893067d2e4e66587b10d8632a43fa8dc3134225a44948a4d13e62c144ee48df87361d2c46f88e310ca03640918b9306a12c16102839b0d22120c7be852f00d62c143c09159085244ca8acc39b10d2237c3a5805d1ece0ccc03751339fc61d2c46f88e310d221948148feb87f21172582c20507361a44241806b1dce1a8c3528819103615540d9898b160a396c7f54dc399961b0c89989db13e23df439e873b13e2276c1cd8205124a25944ce91b70efa456440e84291b86484606c83f906a545663be877f0c7245628dbc819103606cc213863722b324944b2899d14fe39041988e1aa2671b0c5f68bb305e21ddc40c899f0aaa00dc6ca8ccb0bb62bcc8998985139e262c6528ee7083e2f5c44988991cb61f6c19fc33f000a1414389871d0e7a3cfa899c2f10366155401b8623226626044348085084a2f5c42e889f01b2003c11751338c460bc42aa8ef7083e3df410291329bf720643518ee7103615540d98e409be71e046f94ca999961b0c2ed8ca91bf626b45298a5b2366278c8ac917b13f22fb44cf8fbf077e109c3118f7d0aaa44ce4c586910e76224c44c84671e7e141455f5077996e41dc5624dfb8d86365489992110eee32a420b8ccb236e2f8439c8dfaa267332c4f989dd09da44cc1fd8205242f168c1a95211958627c28fdc0e90255479e08984b30081477e1d083a3136947560a586cea35b295c6e887b89aff0dfc8d68d7ea37b03a41bc4105820a00f28d6c0e306b146ae33d86a289cf172427385c2a353063c2fc519b82ca17ca8b9c1b122e545de1f9832f079545d69058b8ca2e7069c0955163a2c6299a8b7c611145d45b628f9054a2c311e4047515fa3562ada28ac515151d456e51784a1147944b621d84390025446e8a781c51d21355e0b78d57156d44062f985ef02ce143c03b50778bf641da831c16f156e0f742fc819b205f14dc3124dfb87ca37ea816cf411fa7002c1ee44b189620242748c0111d213d5e8a78d169e1b453c70543df9a860f7a772c97f0b91382e3c88c12961700546158b0a8a2b14540484d618a2a0052643c075190d32a66ca8ca89aaf17e429b8f2d195b0f741f08301055932a640d84f319522ecc4ce8965124a0e645294ca9934225a4494839914b50b6616c841498b717e40b7829d0532010425e8c4698932e344fd4c47802a05b42fc426b89da296a076c0ed100e09ac61e4ad787f627da53bc41f1c9520de8de8d488d5f306451b453f98324272277c18110b913b65c689f289bb32b450f44958f1a29da249cca904b910ae020803d0b8d0c262be8a2e84d71f9c135864d061109ae076826b0d5e17ec23d914c863f297c61b8a2c861320f4135c6af106e0c2407685e904d62ab42778493063e2af4239853f0bf61b0c24a84ed0dde1bf4665862708f610ac3f084dc8857189c2d28c250b22273453a842a957b102455e4493906e03b41358aad0d5e17a429f85fb0612124a41bc83104d5124e313847b092a1bbc7a08215183228fa135c6af01da17ec23d826b0926193441b44939a92124c637921484d7418c076853f0c4a066c35785e90bf60c2423d86c3092a1bbc6a483dd04d51abe27780ed0bce40b48fd80150ca6351c41e44ef970203b21abc3b118b506468ab819114c10c7e325864f0029064652d8c47145d003651489dd13e600344e240ed8fce064423a85ef032211cc23a8019061211ec31380ed063e17dc75d824123be35840c487e122c213b427783570d5e1944326882515ae355c36082471891355e38191ed1893382c88883e722851abe23d8ebb0bee458441e83578c4e1b0c41886ef06ad0c7e41f8839032211d4326824101da00642fb8d6102ea01cc232847b0d86125437786fd19961a44012826b143e25d44d689e3147a352410181fb0c1e2174550833d207509ae5d78cdb242108568d6881881db064423a85f702ce0c7c3f0801901ca090475d862708e6006c184847b01da19443268015106209ac3d491eb0d823d44383821505fe0be412384ed09de123470586af00ed09ae41887010e06123403b8409063a209413540ed81da20f2623c767171d29c662386c091e70ab417f83030d8103b60c888f300ea11d418f824108e6006c18480ed10121f047e986c091e7125441e86ef01db1ec40c88475063e1f843fa82411d76189c232830908f61b0c4798521091a1c141278a7107ca03b400a865d1892189c77290e31e7203a46ab89fb16a22732772cccb0c4e474c77289b1127225e452e89fb0d22283c76a862303fe0cb44308f0d069d3b968e98ca913e624a4503842522ea45ba076c6270a8a192c076921714a103b60768a3101122952538c19111e61234290807508ea09042fb831f0fc2052475d862700360c241ed82ad012e29c4624ca591892299a538c65d0e0a189c53882731e7203a46ab89fb113a27326abcd3f103213cc3bb889d138534fe4f9889d138929c6665862708ca11ec36191d314e232a44d8893912f227ec3488a0f22e63b5431181ff065a218442e88491bf23ee2654c819103a1ddc91a4a7193e62974503842522ed23ce0c88475063e1f84120862708f61b0c24a83578dfa34fa18fc19108ea090436188390c9a446c0c884750bee059c12088390c9a3aec32880150c4e11cc184879b1ea20c7c37786f100a61b0417f82472202174c1ed87e306ae)))) (q (q (ReplayFast.packedGroup 6 0x15e448381ff09b6049406d52198c4e19c493091590e12264450886370c7248643f089eb065e1f6c94c881708621a8c42988c508dd4a662f99297829230ba90cca11155a4a5c90c881aa52f0ad431c8637132219c48ac8af30fea1ec43c1885314f2231447287e113d60cbc3ed846f1cb62cfc0ef8bc30d2214bc3a552618e9a49ac841840906460a84930417f82fe026294accfd14514a4e3a4868f05861fea948d17b10314a16289928497d3028c04e89950942136224dc49b08e112165f487d509094a3e1a485a8a51b472440e528b89122eba54ec48915392f662d585a501b22f628e5c75123954a26150906524f2248a749ce930bf14a1e5f6899f17660bc42aa898b093606cc436889311322bb45dd81e5045e10bc79f873d05721a3a942c7cb0a854a0e30885d684232adc03a840304220b7c14e82990be617bc0b68d612503024428f527ba08649ec009527f820e49f62ec85c0a163006c858527b8f22478a93cc20b053e0b7a93bc04709b549d65888a16a4e72c44508514b82d6410c8a55271962223626c0ca531b0228ba7f9c5131fe549be0ff8e409b2f418c6cb8010a4db440c289872aa4d7146c8218f0d188d49a603b8f2d03320d62933c1670bf1440e8818076a4c30b7c83281f70416302c47a51cb88060c8c150821105bd088e3e3822314a2472c52c877724c22062932ced524c7199c42f854911a6485a930c627044629448e58a590eee20e44f08705116a282c3f089f72412139c074810d113a27228e5c223107227848e58a1d24bf25bc92ec7e113ed472e3828223107203b488787e113ee472c92e90eb038a10e48218e90a397088c41c870501da443c3f089f724ba472c875525d93c229445059163044a3c5a92dc5a31e49496606a8126a39710ec21c8e910a321e3c8e58728a4af05bc8318b0f07c6193c1538010a267109c8994c0780c6217c46a8a790afe301a92ac57f0ccd494e6b48a1ca48310ec21c8e90a42f29e42bf81cf0cd53a4e7f9816f12452c16010826692130cf45a5433f813e02842304223867e1c14111890913b62c143a680ed221e207420b87e107de43ac50b4b05924a25944ce84cb0f62294c58285210e9e144c2c180ed0a8617ec6538b99103220747148e92960b294c3618b049d271d2417a9240960b0e846b48a17103a105c7c483e51e5a1fec3fe89f11e66081490b86909213088c19f870510721d34076910f09961ec43618b05121139ae0088e92921326044a489090ce220645a7881d0f06105c735860f0c261f8492083ef056a274c03b840b1f112c163a680ed0d862c12928c5490d452c1633888190f062bcc8ac8db71609443e3a685130b0618742a14e6b8cd2199c814886911a215fc245852b0d192c1640e8417169e19c43a687f50e12132c3d88d6908522c14735910f0a26160c2a1510f8fc227a4875cf891a66443a735c86910aa0e842fd8aad0cd2309415a8455004239040fd82669bf723442bf4223867e1c1426587b10d86189c41c822313b60e847ab8a170c7224944b2899d0c4e1c247358c7d1bf63f941018e389eaf1d3484182a10812410c7ab90eb07c139ae20b9251239137ee31c8fe510360c3c71c82f31f76118471581fb04ca1984010885510ae37e46d3885e8447189c3d886c3044624244a489810c66275c92b89d30002495463e87831bf60e341d189d11cd626d26fdc6711bf62f1c7f1868e9bf718e431b8a7910ee494c6fd8e0100be000c83880db1c65495e3a690830542102483290431eae0f840b68e92a4ab105c20f925113a5494e40d878314f221a442f88a906363eea111c3a1044549466999082a0e3075c483866f0a4e3d0a111c6c304463bde3f08ef684471b0c265822312ae19c48ac8af320e23f8a111c6c30996088a927cd33155923062bf866e8447088c338915915e618cc31b86391bf62304436524d8c6e18e453c909910bd088e11187831b99492e7968f88a493122c6a492478a621a32921c2a100ed42961ff90a50ff93f5e3a38fd71e85456601c80370d513bde4c2839b1ded420e5568ff89b87109c40d4b93862a420a460c8c11cc50cfe3618b93067e370c8ac524180c6217c46a8a790afe40a43364c418d8611ec62080eca2b327745268ccb0fc245628dbc85f135e387c53c42cd859a029a8acca5b103a20643c18b4f125225a44d089971c2644ce84c904a9b870cfc5268b9319961f846e150779fc6255a838c3a10c7218dc40b84271dce37ec436895704060b04163885904ce258c0104dc394b627743618dc29bf718e47204dc39c2607e44cb8dc31bf5398e003821f09561aa2709c48b0e8e1a326fdcb23213224a44b489a110be398a6e1c92912d2268440b8dfa867f2e4c361833f13b6370c709892512ca267479d8baf196e2f84101852d030a41c26e1cccb0d86176c6e18e138fc2294a6e1c739124a267479d8baf196e2f8416181fb0a5a06144328063114e233c6548ac50e361dfc1f68292995315447e3433f9726332c38284cb0d861ddc19f8819130225243bb842d133e2ecc5dc8555084e06cc042886d113e2304117846f03ce1f6a19fcccb09961f845d9899f0eee10b410f8225044620641a086270bb60cfc83b89ac867f06cc2aa8037131621b444988c108de1f6c654833f00c20a4c709446f8aaa16bc23784aa99530efc1e08be12365) (q (ReplayFast.packedGroup 6 0x18662a6925089372174152cdf921f22a820f8c21303e249b2044c12514aa19c404482a514420f94533849b13f6480c1978e0f13ca3d9c51089fb0d862ed437e8a3112f224e44d888770c1e238a24dc7e10c310a960448619024a29547f88757081610247788aad156e240c7f98a67080e398a044c619024a299c52a86c3153a23943f085f30bde480c8cf849b0dfa1d3483f90430a2628c44bf848901121f042e487272342203c152918e91cb049452a867114ce17ec55682b50fc221da460c85d10be21a446981cf118121de3618a2112f224e44d889fb2406467c1f3832f1c5e25bc5da8e1d0dfa2e2c47c81ff146221dc4728bd8953b18640928a6714aa2a7463387e11cc7480c24dc9fb0d86297453386230ce225e449c89b117ae2f6c309885d10c2357c37e8a310912302c0ff8df90b5203442f78aa109fa126a6afc9fb12f224e44f29183040a120c2d1812306a20ccc4244bdb94ba1b0c5eb89fb0c4619c44bc893913621ec45ed4c67824a297452a867114ce25e449c89b10f621b0c2fd8aad056a2f5c3f089fb24062f6e71790fd14621bf44f29183040a43fc2418b89242219c442e885f00de22f455088d3242e18d47314b898ef21a8c2aa926496a70a741079044953b1d345ed8aad0f822a7230cc1250c322e245a94c5b843610b25c4cb890f8e29a41f28be114ba41fc55b8903055239b25c4cc6714d1186630c8b53824a29a4390ce3714411866092872117b604945a98a691ace1fec0c283fd14aa2d4c53483bf0ce224e44d886c30bb6186442e8871118e2e2452e867113ca43fc62d4b8994d2359c36186fd171228c262dca690c3229746b386711abe120c2ce8dc70d1e078c14987150e361de42824bdb956e41fc48182a919ee0f840de81671a6a49ea390ca690bf62d4c588872114412d4e5348d670ff11c862fd8a6916a615043a88d35031e2e344fd91030e4217e25a9d26b18b649ec5ed89030a322d4a6ffc2a107c1316e0b683dd07c207041548903018e17e40cc902e97b749ec85f8903054e419254ec2a124d6388c83289029233320c0b384d386020f72111cdff0fb5049609284d314b22944111874b8c4e33f2111c2230dfa20e409284d314b2294467e874b14b2294490485ef12fe2ecc20b91631e7249f23a5ca59145a29445568bb3082e246420f8a1d0e9617a4325864f157a3a4248cd12523151d2e30e8ff1155a105c8b18f391e820f6c2ec85eb18b61702269c1251072088c26986fd0d86332c31387b1153a1d2c4ce8965124a2464526474b8c4e2a743fa8cfd15e645644d0874a953b4a5451348e3865e07fc54e8bdb0fb5134e36182230dfa20e40928ccb049e134c5138a4d11c624944b2899d12332f5c5ca8819103a1cf43bf877d0fc227c454e8613085229fa471ca270d8624944b2899d0912302c5eb8b950e7a1f844f881ff153a184c32f8e0110ba136c42b8df91e8a011a269c8390d86088c37e812509a64a5467e8ccb0fea1ec44d0896912521d2e6058b95058a1f844f98df70e962a74471861310c9134e41c86c304461bf40928efd19961bf412787b10d86176c269915912321ddc9438eb189123c4a48ccaf30fea26846058b95058a3ac4309860f1bdd134e48c895914521ddc2f784fd0e261cf42694efd849e176c2fd8aad056a332c77e8af322b23ac46db8cfd145237dc54e8f578fc227ca77ec99d12ca24945138a4d17ae2a7494e4eb195e64564269915915e6122478985a50fb21f847588777250d3ac624485ab13e62a7406b887711cb15e4450c85724ed134e4c88a291766267c5f686330c6e18e45eb82f110a621a442e88c5095611bc2418182824b20e409288a109a6494c3a680ed1d624a143a68ff11f12410c88d44d384462284092883924a6134c84148a1824a20e411188a111c93ac655685e7225d228675888a11dfa4a32450c6fd1eae1b0c4504f579d623bf63a680ed103a105c94290ea9d632ab42f388190ec6259a472c1251072088c4728f57251939b63e0872691cb1b0c37e88e51143207440c8783169e19c48ac8af31ad228445ca8c0b058a2282472c67124c122866db8df71daa412a092c125224a049452888390c4e1d3411186fd114241fc2f985ef0a2625fc3e091a124f6248c06285c89143189c55684d3143a31f43138aad0c7218dc33889a912e21e0c53c84d3143a1bf4516848912e224c436187e113ee0cbc43bc7db1f4e1a42269c3230e9a49ac2049288824b20e40928222895b0f9c1cb845a824b1b0c37e84ad22421b0c37e8af30ce21c243fa87b111ca486440d86a31b9a2fa48cb87e105e227b4605898b040e21dc4508124895b16b494d8965124a289c24486371cda1f5433a85a90b4a197c26984ad0fc222fc77e89f09cdb18e431b84890c4e3d5c50b892512ca26743a687b118162e54162929f10361f8475889f11c0207fc736529f92ca267431387090ec6205c7f282e105de4a7c83f85f30bde144c28c91a1127d4a7e2fd85a50b561f641e5834b253b1f844f8529b8ce24564579921911ca206c3518dcd03660bc42aa848918162e5478981df058a29e472d8e010b49239690c867122b22bcc38487f50f6215643c186390912302c5ca8f13058a218c4298a791c022392092ce010249239643d88e5024b19c48ac8af30912302c5ca85a50b561d2c2c88e5b00be) (ReplayFast.packedGroup 6 0x2d266658a4d14b6268449489dd140e28dc5ed838d1c26162c6048997044a3c4c35485b106d242642108f2e8f9b408455c8cf509ce10fc61584b71dfe005c55b8c871aad084604481270f8220c43e387cd014e332c361870516ae31d41088c77169220de5c4916f24524a2c41b4cad8d520d7c3ed4b4997b62d2263bcab919ea17cc2f7843f07b22c2c285910298eb179c0444bdb8c22296a5abc705049e022441887c1024e029c66586c30bf6321c135834116922d5c5c4ccb7145e12246a44b5799ea408420b8cb7126a25d45178d81141a2b54244873d071a16943ec900d1ee52d261a08a5b134225a44948a291e9e384c84c84890ffa217443092150b4a16ac1f28df910f22ae42c881dd01b640847668d57195a23dc08e894f21a909ae665826b196e24d44ba89ad145e36044fc873d21f92b0e5118bdb13d5049e0538ccb01121b0c41881270c4e1934941853f1b6e24d44ba8a53143e296c2c592491daa20dc3ed85b30dfa0cec19e84a713c621241648860824f029c044883119961ec43619283126a25d44d68a53143e296c5eb81270a7e162c3ed8ae50676408c20b883709961bf44f183a121fe0b247da8e4110be18d40e788d3206d20de529858b15ca2f5c4d68975126a28bc6c0919309422d24244873d0c6a1aa41798183154d049e053808910624a0c52d86c317ae287c52989ad12ea24d441b8ac319961ec42f985ef204635fc0de80e9101e0314061892702ea2d5c26586fd10d6278c086844306de0e8487f82c913962fcc1ac81d70a8a07dc09388c10b461a425abc6c30e0a28bc4bf8ad50b8207dc2ec83b306b120de05380891062332c3d886c30bf6175c49a8975135a294c50f8a5b17ae20dc51e8d490b16122424187db15ca28bc19d833d0dfa0a9442289e311a243fc16492170c6a390241bc0a7011220c42fd85d714b61b0c5eb8a53135a25d449a8ac319961ec48118417106e132c37e84e710d6278c074810d074241dc87f89cb1712075c92c88c0906f287c5298975126a0d043618705106e3604127848915aa1cf42d585a503ee03243ec8f7303be0a4435483cb092e0f942e485c106b204e42ec4ac3811220c40538ccb18ee17cc0a48ac3143e27e463a8c2e958717cc0a49023082e04c45ab8ac3143135fe2738ee498ef1b0c2fd85d7126a25d44d68a1f13f2296c4b7862313c61bf487e883698eb105c8114943887e35ec047429b8022005414d48eba31e05c23d7cc2d14a5090628d82408bcf20c43f145bd962227f2053c0891062029c3f1429ba4e224da053c7c7014d063e517916f24e5029e053808910621e340c7829b00e601c485887270b7a09dc070918f04ee17cc06386270c9a03a460f853f8a7e28f22ded27b0ca646842f9453fa4522c44509429b831e029c04487af10621e3471190430e4a0a6c28d82772296004432985f284ef24dc0f8ce3711b1063e053808910621e34361818f00e605d4038840502ce492c88190031672105c22087250552457c28c851b126e23ac01888bb118600f402089410c2219c4578838d128614fc2c5848b09063d3c5728861174631da0c7c0a701121e340c782a12209063e076928500ed029e0448831190e17ec044878d014e1c140f885d9031e42c40928eaf0332066c82187270e4a131c2f391cd04ee08341ac837f2046105c2de8c19091220de9398a2e8b7b28f47548a1284ef364c811418f990e3abc039818f03363e248819003167211041549043238a2c2c00a88f1127e00447ba909d01e631d447a41f1990e0ecc0f890b11d5e06640cd819506b2083413b8147027a174c1ddc107007907c61d98c871d5e01cc0c78199033606547c492692006110413b8147027a410c8e285d30b7a49fc70c40a7990e02243c686fd106e07c46bf81990336410c3938725014e179c1ac83bb2046451c6c941f18dfa321c04481f11afe01cc0c7819b24d22ce41dd4d7f990e1ebc04448378dfa321c2fd80890f1a1b0c6bf87270e4a1ebc05385e702ea06640cd835920460dfc1d48417229e364c4358c9103ba49d427388371d7a302419f867115e6456470984831e9e2c4443089d313fa21240598ab09d5f321c3d74d7f8dfa321c0f885fb01121e3478690430e4e1c943d782a90bce146c2f581750332066c7e990211de2365c20b84411afe3dd449b853f11d600c445d88c311c22ac44cb848b09063aba789cdb7128e265c5728f249dfb20a47ea85f89de319342e6842b020e139a736c7711b9a0b943dd4e638e86398c42e425584aa2a82731c00f06a237e434585a89c1f034447c4da59b4a14126afc7d91c35319e27e8a72988319c456988f90d192f6e2c58db2849b0bfc0f9824c97b305bc0484bbd98fa2cc44fe4a9d872e0f9c8d84903872e27c2044c089107923962db84a714fa0d9a471c3490d21237e80e8a7c90ef0e1c5de412593762c444e54089824a21dc37e8a31049e02243138a550ce2299c4bc893913621b0c2448c0b172a3b546fb82c510ba218442c913113f607fc6fc85a901a2035c8284877824a20e48ee812514ce022441c870513ca0e8436186271daa29543388c410fea25e449c89b10f6244c44fd912b040a3df4297848311c61c2443b88df082e41da471ca6713ca19c44fd8f7d0d8644ac29783a1127226c452e8bdb0c46357c4304877a21e43aa3abc59101b5))) (q (ReplayFast.packedGroup 6 0x85c3ef87e90fd60b6c64f85c304e214dc3128199032a1f441f7832f1a722fac8c58a6897d7107c9108bea9e971b2c79d4217990e17ec09887e90fbe1fac61e87d1042e463a3e8d221143d085e1f79183009a3d2c27b85810fa21324143801b042d465e19789b2a31f463c9109186a31f2c444fc518b936627328c3ca3d1742272a8c1cb11147a449c6168a2ea2df285c5888a52a29727b44eb8f05146d44c639889f2a25f33b44e7512b87de285a892ce5f146d406680c8cb2a23f30ac0088142a2371224515510f94c21db45345109943e29a44e589f9220b46cc72747618a821d8287eca3f1742273287cc01322fd412e2448a309dd33cac50d4ed18b16275a64fcc9f0b8504c63f38130993f17044bf827089e713cc4fd42718bde3b442fc41318262029c1388a5f14b21cc45288c9f1dd1411683f91f30be53f5620c8e4e9f4f03647074ee98bde13f46b14d9381f20d9264fc8070262029c52f8a650e823e7c50e4c61949e44dc7d38a56980b286c60d89d297ff2ed44f94b0193d222744dd48eb8ace147a15cca37156a2712135c1d7138904c6053827102623ba438086c305722c042f985ef09fa159c475826a96030ae4053827102623ba43808c61011217ec30e861f16021f848a68c9f20952c0675e8bfe8573029c13881311dd21d8c3818701208a17cc2f78567180a1eac83e91870bde13f4273810d01d234fc53982af93ea22744e34131814e1c041388c6101121b0c3f0882d100e04c40a585f30bde052427e82af21aa23ac7ea83e7057123ae273880f018a01cc77f84b30a3d0abe0448c61100e17bc27e85f3105a052c3f08131082e029c381824f04e2332c38086c306b641dc6b082af11d62c046d9858b21612c061978ccb14ae29344d08969125228dc6c9858b072e2ed45e28ae50626388493748eb922a285c50d898d143223ac3988623122e2a947008e6d03fe2c02157c13109ce0434074811306e6203c01e8071055e07d40fb8d3f176a390648b8a1a8e2f0e34503426b8572332c1358d49216240ec19a8aaf14090ae66658a17143628643988bcd122e1d9472082b90e2d42c651c8a7320a328d43b28a389c83009c6658955142e286c4c68a1913fa284c88a873109061d946808e6d154a2b947208abb0c6a16d27ead1d317be3f544f4914320a2168c1a74fd597be3f52135cccb04d5327e5ef914d1996474c85883e7193d435604a919ca16340ec4f64c9f99960d3c2d08db297ff139c5ff85cd193e045a83bc443105941464aa8a171436263450c89e90e6238bc70d8c40a097009c4aa8a1b131a28644f48a131532245a5aacc0d16aa27d26c9c4ad13e52abe3b28a7291d724544aa8a17143628644f487650e62245c736881103fe10b47178483155d09c60538703011223ac3d287a3014e1c0463087e1208a17cc83f85ef0292144c38f872320962f7c6c99051101209c2828cea5201a30ba138c16102d601dc138808c9b273a9c6c98ff2a097412c5e88c2b104e0df2825c14b037609ca822c80718c13f567ea83cc95b3116c22e82e303422b62475cc61011220b440388051d9617cc83f8a9102961c9c28991f923c623aa81bc52d248d40be33889f0a0470ccc81d4fd59fe610645028fd51401403620c8f749fe7285c5098fd58ce240ea7e9c3131c613f261f389f49f4f3fd44fa4f5d94ae3cf44ee4f1387520462778c29109353ba604a80930f553b9650b8a1b1422284c5a68a189d7b15ac7744eaf818a327c2fc85370be53a8e25b91cc9ac719e46b149678a32259a749c51912ed388e19a8ea2836f06dc0e081449c331fe43fe83ed18fd364e2f981bb09cd360600880131eb935fe527922518bd352689b86fb141131de289910898eb1eac4164bff89ce473440784b317fd09c610581f504e249e2630c0a7107d2fa650f8a3d18c228325d7d11f14c12e262a085ee96a71104831808c8f5f142c03b45158a6e17e21f9cea507e63a9a053c0891062029c04487af0a2a333c5a98a59087e2994528867113521b0c2ed87c096a71f1c7864515811214548114b498a3220dc8d48a90914b2e6c52c45158112029c3d78a650a2a2942201c40316a5145621f84411d221f1c4528a590e722d2455b85f30bde14540b383d507b2142c03b904516a6082c4fb8b57965a27825a4c5fb196d229628c926b1d251ebe04488310f5d20de69a90428f5f029c5328e3714391ac61f68f9f07961cbc452426b946e28646308a06842326745f48990824f2e6c51e40a7824e0efc0538ccb0f62022436185db10620844313864d105209ac1a08db70d62132c37e87af0f8224d44ba8a53147a49244f18ed50b16307c1d090ff15ca1f3442f921b236d1f3639e89568f8332dc5d78be10e723cec013852d07ca061416183db10ba0a2446387151f921c6a3d7cccb149a296c4ee8a3717b6384c2c58f1318111ac63618ccb106e0f5a135c089042219343138831014e332c3d886c31b6e09ac26586fd1b2a1ac45cd893512ea294c4fc8a3d2492278c91f858b0052188c572925a8d63296c4f98bdb171909ae135916f24521ebc24486b08423022441887c1024e029c66587b10d86408410884cb0dfa31d43e68b4901121bf43e0902110621b0c5cd893512ea26b45298a3d249228344f1838d21fe08943548933094e40ec80e833717462d2c43086351da9) (q (ReplayFast.packedGroup 6 0x279a29dc4f909ee14ec2c34d7f9afe294a146c73115962b4c1468f730fb54ac62069080993b17e464e85f2a2df0cb48b744158b862fe47578414a55f296c4fc8a611e0a278a956c73124fe33b44ea51fba3f61722135c26b1ba219b22ddc64b0c9e16ec2068afaa55724944b2899d13862d1c4f851d18c96193c8e84c278872309a954c3810712273a91dc9e72476281a953ca07140a282493f89fea54b44c44fa4197940e1cc450440e782de402c0898439018e0f740cb80e6a547279c44e89b8a51b17042e18477232b253c2fc44158b862fe46cb811685fb0bf414242dd85ba10525bac10d16e93a062e78e811bb210e48ca500b9d0204341d88dd90c9644b4805515f901a3fc428990549db71b3c1bc4d4b807a00fc1bc42cd9a960b325a9cedb16a6427262ecc5d06c515963ef8564916b29a48bd88b495bf14146548ade916b294c4f188b51419113e0b7844f0022457c1ee806520853b6e4a1801322924a320f5c6310c6a21b442988cf125e1c6438981eb1db532f62068c2b197a3dd2554caa90f0d4a861fb8ed29dfb3bf4396529f9e820ab294dc421062611828d5c4a72355080642a885d00420804133529988422d2a2b2c7dd0ac9074e0e98668a52b073c336518783ae3ae46034cc586261eea2b2c5650fca45d48c389f113f227d479589fb198a250c3b092911d4933163088cc4a52311049464943928605bc801528d82da48c45a9c0930ca62d4c8e0c51b188d250e3d282a71286146c39647618ca240ac28c87a3151e17e4643876107b21ca28c3c565200e294c420910f252a29a287ecc870ec120de69b8f411822031a37fcfa7069915963ee82db251a1f7416d883321fa1bfc2af85692382159431387e522ea4a4441b904302ce1cbc2fb85fb1512294c8c38cd9253228ba948d007252147063138a55147e39345348611185a470451892998ba21be4278847b18314a369148b8d147943f63ee82db10661bfc3f2917524ce43f49439298a44b489465b8a4ca50f401c16d52678a32499c41b4e7d94d2359c5cc46ff90661f743f291751cfa197437f8d37037e070c0e28d4307c63d042fb841500e6065c06392869cfb1f7441982db0fca45d46cb8e7d21fa4a347fc9007253345ec94ad12710314a362068c2b251742745e9837ca1fb401c5344e7d8fca45d43ee8d9705b639f487e8ff919964a2c51e8c9914194a2e945922917194a2e2c591dd065a28148ff8a069ff33c343a88d351ff2350c48c50fda13a2d847ba4e7d8fba20cc16d87e522ea295451f90bf14d2184460490fd01922cb48ae8e7d1462459c9458cd8a2bb07640c98918965b29544f2915d165a4a2e3978f0c9b2f024c0b685f30bf214dc6a18c870c4a0f840cc8d97250f4a1c28f801b05594a1e28d82a9011945d69439175143a27dc3f092899c6e2992943d17505b549ce55d8aa4a40329cc5eb8504a2eb45d45288671240149be1d690dea40345d49374f079e0e27328bad2730c4e45d43388a17250e20bc90052878ce2294c9128b8c90771f7441d52019ad229528bad20122ea1f7450f5201a4e645d431392870fba4802943d17510814a162cf834ea4ff1d948e6527d8022005400988f4a4f30e544dc52019ad229a28bac7f5240245d293bce2f188148066d9858b240116562ca87daa4e749cc10b867114a149ce10b926f943a0cbc81d8a3aa4db036430985a6a4d736a4932885f1c0249a606c85a6a4cb1d141038ad29e4b008c7924df38d9637ca015c6cb005546563279194a183110c86042cf838a0b3a8bcc6d122f1413e2c6904e9f730ccc7dc510b86ca03ec07c910a80df1b2c0374e638e8a398a5a3c395168d46de19f91b680532c5c01443838ab20e0a603cdb7180d3c966db8f249eff36dc7bf402b9eaa00aa830c0c320c12a660138a98873310941cc4d9782de365a7b5c0a11ed549863628e6c9ee700947b950c18f524302167c093059d2f2632a8bc8a4b71b1c0fc42298cfa08a26c0c0151b012d263288b48a1ff19e487f4ee38c9a3b8a7a4c6ef1e913ee62c88fb89b0f091c6c349438f4a250a2fac5f520fd3f1e2c690e682470e6c0914dbb848e36ea53bc3bf14ed32a62918ca899f7025c67d492f8a463f1a23ac475125d019616e8064a4b3217c42e8a7904522a82929c2bd058a2efc33187be9c3f107470f5251976a0e5c710832f0d9a0f9c1a780d901a225744ca891d247e12963668f67188207fc3a18e3110ba1dbc2528aa0a497027c0508462a49318d4923c1cf0cd108a63b882290d4948fe3b882590d4948663b78a788a1311c42d986310a11383e52f8a51135225c4536873118810956068858b1b523d9c0ff8e0f00c621744678254a42f109c3c18820a42320c451051f98cf21b1c6d48f6715ca217443491e78ef608b489e49b3865e26cc1f38b8b14c9085e3ee8216a3bb332c3ed4df18b8637c42e44fa5892e3e928e9c5cb0b86479c2e051cd8e622e3a8e2c88902b1465e4fd8a691442465c4e64e7d8ba239f28d8c381071626da8d4c1f706b146761f3832f1e0d463e23d903ea31743544164195832a071a5f2c33507162f9269cc4970ae213c210bcd391082085c41d5183941a257c4f1439987020e628b7d18b13f5085e3ef82171a72287c53491b3253227e269cc7df0fa12fae912916e8fa318449104217842e17ec8b742178bf6) (ReplayFast.packedGroup 6 0xd5e41a906301ca1bb4248803f0a6e0d5c23b8c470bf21e5c0b386b90c4a0be42a0853d0fa500fe01f80410d7914de2f785f302da2cb423b80408923418c5fc878b1a6a25ec0b38af886af20d464380e50dda1af435b879717a20ab40b687df07bd0c1e5d48a56832312fc541406781ca019c0c887dd20c643f461e8307012a130c69d85c10b920d5c2e781170fda3002183c0e500ce1f748318c3d032243f418383570fbe365c6a18c5923490d5e6439239219a11e429b862511e62a8a183d06305d601b416cc015002600f20c8cab70bde17cc0c884c318f2159c8d38c030079064655b85f30fbe1f740b3816d0322469414c83db05b2454c86685c10fda0c1a0c8c5f302ce05b42f78ab720fe144c01e8f8905b2454a033c067012e025407281910de612e447f856106ae1f74831849100362b245c08f22892330f4258435780ce03940c886f3161617ba0c8c06701ca1f740c885fb06ae31320c8c7df0fba06421abcd3b249e43f20c8c0e500ce309c5bf81910eb231e42488ab701220d5c83985630a8617c40b38077053a0f6c1f2919086af2dfc0c8915701ca0d5c61a8a891cf130d65988c3498f3025c04a8d610bdd30d650086331ac90d5e1228c030eba0dd42b38356984f2adc3cf907f1af60242033c0e50fba1f7c8318d9700ce1bcc61390fd1a862fe41ed91a5060e0a8c7a34c2781ca019c379902d02ce1f743ef8d9720c6309c8d28307053212d402083db05b2347a033c7dd186a17ec87e8067189b455c5bf87f9032130d63ee82db184e455c5bf8a8903212fe683182eb00da1eb600a801300822fe2033d06301ca0bac036801500cd0c1e35e86b7060e1eb2613d06301ca0bac83f80670de62fe40208d7b0f42004a5fcd0c515d1019e2628ae90f4249f484e806717e5090e35c824303e647bc7b0400d986a00325c7cb8f13fd2ea661f8a28965b1af45e886b69617159c2b186b695f71ae42b586bc916b46c493c482185ba0f6a37cc50f0a851136534844d14191b463688c1a889b109422646c9884a35f216ac32505960b541ed45658a6a01da226ca3d239e27e214ccab705460a64880808e8857162c5004385a0521172175c27702da418c918808c84ef024c04a91c081cb03944198c788483103485d4217925225a44d08aa6807b010401e85c881cf0e1461d40e581ca1f7416d87df0856039c8a083ef225627f4338926681cf159407282170c4e1f7c3ee842b01ce2f7c16d864f0c9620ec1da824119964a0c5f58a69236628345f986c907020d8c190827684830904226427784360baa120ca8924421cbc2fd920b24f6090453b917704ee0a247e68726889b3564534442b8fba1f7c16d80e50856401c8a04415821a0ec420a442b8fba1f7c16d856501ca085c327864b075e113411d837508560de408685bba5064422215c44d08564424809914e889b11349094587864208ec142442b821a105676d8dd8846b184410ccc25024904468c18a1e81cf35648cb40e59076159407287dd05b61f7c07381110c96193c10c842b14d108668038c950b0d044607387dd0fbe159408885cb01ca20ec41084ed1169039e3ee87df05b620ec08886f90aca172c072900b009e08d410c862723a210e407385bb096613e42b884151752272a2ddcbef1ada16fc8f842198fbe1f742e591d317f2365c89691fd12a6361410c4235846a474441044d389a60f822c3ca5313f2278c506832d044a3e3a088c0e50fba0b6c3ef811088572cb485f4111a00e044220ac3fb232108d621c8e0a828f272c4fc89e3230a28ba088ca2f091244a2072c83b0aca2c2c3ef8111028e1f742c38a69141e08d48b7864b0c9e03920a3c1110aca20ec58587df0fba161c2dd928514d104462b2883b16161f7c08887dd0b0e08d4313842b2566294a072c5cb0fbe0ed4026911f064245741758c4d028e0bfc083910d01c908d63ee85cb0fbe10545fc85c10b860ed46cb84b3020e30ac6b68321046a0baa215cccb0c2210ac93387f9089f1ce44f941118aca20ec58585cb0fbe132c3ee82db0b0e16ec41086270c9e113c4e58a0d02221094154927b1a8a34d41f28c8290433fe45fc85c31b2e30aa2ddc7dd0b961f7c1da804d0b763fe45fc8d97223d16ee026864b0c9e447c70583210d9e0baa2c3c5cb075e16ec57d8c2717f20454615444f96ba10ae308858682231ec45298935139627e45068975084a35141f283f707f20444313921710421e048c341118b864a34215811124ae113c180906496171f7c41d88351be229545188cd90e5e459c2b28b0b1e1a410c32790bea50b45bc5074df18fbe37c28c8c7fd0ff640f639c8bda9be337c441d883523220b6c665903d140a499c529503d99961b2481e9267865a0fec1c087db250a1ff281ec9ff1afa3362364c935141a28bc4d6897514b61b24212832d07020d8c11187db0456081c6fc8bd72079464641a856505b62c2c313900706212c2e7fc8b0a9d03294c5cd8a4c9be3159457d80e910760ebc61388350fbe16ec5858e81256d2bee2dd83af15f617246f88377046e17e421d86cf02de46422ddc3af184e16ec8e84b0ba4ce365c58552b991aa15fa2ddc3af184e16ea95bd2b709db18443fc873909d94ade4e5889d13f13a061d78b751d0145be8b789faa56b07dc14051958b82170c4bf9194a56733f412e4587971a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ab42f48abc8acb20fc8e7864d107e35ac21f86270bda20142b290bd14da150c23d911907ae08445e68c2d14552a268e9843f107e2b2440483da8c2b2a24516861513912a264c98a89122d474e41f843f1ad6201407691d18aca150c2f691cf9012134a2b2cff10ac94706049809706ae43da5eec37d17b9469e095897ca34b04942eb8d849ec708fc7b1501fa03e17e28d0c44110592d5e7fc8b56a32f013414051918dde029a5abc9f716ae29428c6c44323e1123e1d6804d0b0d0c86190848ea3171b7c4ef51898ec63eb21dcc0950a32323a13fc3b904fd04ce8b88132a1c7110c871501f8ac611dc64e450f80e6143c04681708a6b10fc29a42998532407a2a7c54f125d461e61289caa30b14b429386669f231bdc7c85183943e36cc4fc51818ce6296a8bbc4b508f145be36b89f492331c0c02784f48acb24642b2516d8eca2a943dd82bd1ce5459e9488e90a2cb284465d8a1282c341fc2f785f30a26058469a91a0a2c305ac2fc515da0fe17cc26381bb15e1165633d8594a2a720a41be514187520dda896c6cd0da628aa895c42314f9133e24b84cf23f544a65298a3d145e296c3638c549d83404c4fc42118422332c4928965144e2934527857d0e6230dc7608b970f7e19b481b8769039e391a151c6510ca60a8c21f84d302de0f741ed85ed22c20ab2151c013054645241ed50bd945a28ec52c8a5f015229426c2cd85143d3bb6326809709863d1c85e8eeca23f27e47be89e2a21b1e746a3851b098a261c17f87c70e4d44263c9883ea20f20b47a38356a20702547c45101905a4404221823f1ec2158c35d5101a01a111a862c6d714c142ee4f08f0513ed41ce5308c1b13c53f7604a81bd088a32742fc801b08ee3f725f0cbe114312b168399169158a336a839ca6114e6296a831c5d722c940b600c84770d6617dc185817100e20ac2806c7a91f212096412900ca02730bc50f500d8ca2194c4734191832200525f8c9f517e227aa805d18d16593fe652c873914c93fb636e86df13a93f3618c8bf1145a3df44f5480f84e2147c64e8073101d3396328865319c93e2641681bd193a17e423b86b69ef7024c41681bd193a17e400d847723013d1e3d3918a9e1b110c8ec42b385664622776cc8f1ac21d9c9404edb93c6287c77689f89d27075c4dd47c58f8a0df2705c6510ca600526f8c011002a00ea6cbc011002a00725eed00d1d4d0bf69588bd105f91b3e86a84470d9e2f72275ca0d083213aa6c2ce4f13f131ce4808c729aeb48bc50b42458dda09126b2cbf9161617e26a2c7a11f2135063cf8e9299cb13145964cd9847e0ebc636cbd519dd2fee28d8c8e8fe31e8439643df9436363c504419b80ce066c329844109210eae0b6844115f1066e0338833033509163c98f608337019c07283df06b610f41228c6d003205bc0cd83dd0ca232f4417906d12860eac5fd4245887a1d74122906b014a1fc435c4c6d80ce0f7c1ad80e518da35043288cbd0fe241b2636c3df06b6019c0728c6d0ca232f43d48dd687bf1f9c1ef4c278036004c26287a91ae92a264ea820513d50f7e0338cd90ca2039412183df002210fc6134243802645243d4824287bf019c417806719b219346a2811b0ca203946b287a9087e250c04786b708ee1ae456487df047a014c1ef8ce515110f7e1ef85f699cb059c6898ce51ea23dea544d157028e2a2416d4d65802a00fa6a2c06719b219440728d43104a3d826a1c7a9011e12d435b4cd980ce039468f819b0fce33626a0c0e50de6066c07280671a3e350400a88e724fa00743b1879d239a23da6a0c06701ca02440c8882f1879066e07280671a3e005c0b78ab7002217e428c850b105e066a68fc43f16c533663ef8c6d0026039403387a70d6e130c08d8afb047223fc41788f316163362672c1671a26076409f4cd9a2ae014c3f487eb0bde050c2fd8c958ff2051a636c06701ca00fc62c835716c6005262cc7a7097e1ada626c2470d752fee5518d4322d92e065568d4295f3024c5bf48379706004a033c06701ca20ec376883517f220dc00d8b83002605b40e28d3724621f7c6a18aa317f520de072806710761bb45fc88350fbe2e043c58e050a6e441c0b38af9106e00fc28d8ebb1a8634da623c425141930d6500842b0b652be61ab8af91ec12e06072806710762e04049816d038a2dfa5c0c6ed17f20d5c5c0803f0022309e5648b4497031bb45fc801917012fe62b4856d0d6d2f6651c91370b652ea62f683e2970319748668b2c906f070c0e2883696ff4a7c1f14af98f420a9c3968b450a360102564c2ff06061ae2107c20f220526f64de89f49583452c51c49bd938e277c8c28a2a92f712245118ba1137914de15087510e4d14560b78515156d019e072883b0dda019c4bd8b830a6e02547f68afa8947128c5504aa380e635024bdc0e510761bb429b879516161adc2fc84bf17b114de41d883500ce0394376853706ad066e6438625055a066c83248f38a321e7c56647678ace158c601429d8c3a2ab47f8829d07c1145628a8c6c8a6f1f7c6cb4357965a1b3c56086b885bb1d9c539406781ca019c37682dd16e60d5a16ec067106a418c07286ed0a6e025404b879515f623fc35b84bf012208e40f98d0b07c6059c37682d519ca1f7c16e47eda24e16cc51e453781ca1bb41abc3571706004c248c16d2059) (q (ReplayFast.packedGroup 6 0x40fc3338669230a15242bf81a315251abe032811b1062189c3d88b171d9e162c77a8db707ae132c1708a5b13f2294c76a84a90d8e2f5c311806310be235453c857f25290f5e08d88310c9a0b8431383d7123a25745119229147a1ff433483fd039e3dfa1ebc11b1062193403286270b160f5a2f3c6c70dba289a1ebc3d71736464a076c83102350196326811b0c4e179c41880ed23222e0c6a180650f361aba371cecf0a7d1abe35784971add1abe7678a371426356c51e40658f3610fc0b78b4507ba0bdc79685830fa6019429c905481db046c418864d0c4e03b429f9283183e46040748f0d17d118563088c24824f229453240ed8c9a046c41880ed14522f6c24486ae81db046c418864d024e1934328811b087e20c43298c270f3603b4805861481db1934328811b087e20c43298c270f361f1c07686158b16189c60f8ecf01d2125c30a816f018e0f7406483e50b52122483c4615811e1b0423c82ff175117b651d89ed1caa275a2f4d1150b66284a2f3c5e70235165e50c8a11233219cc605411b8c9a046c0cd86e30c9a046c07285e903361f7c2f686f90d86165c3d486148df3165c36d89d28bd3046c0cd864d0bd21b8e89b8a1b0fbe295c3398db313e917a608d819b01ca17a43ef85ed94321ea44f985ed0b4627722f6c39312e620bc52d45e982360394326819b0fbe1ea42f486f30bda165c30acdd717be185420c82d113da3b1c4eb461593ce25bc4e845ed93d219cc3988597192e1a3a2f4c597105e264c4f58a1113aa3c2c51745a3847a31ea2cbc6f520190bb62c585b501d20b84221837706fa438c1bf83a904362a944e189db1daa30940eb80f1063209843078cdf05da0b0c53f45658b2e1f641c6912b2215153e25380fb01f249645a5874503fb07f434744e39dea138c3ed833d066a0cec0048a05119e2b7c6b144e3942e27f45729272842336dc665821107ae2bcc2c58ecf183e3b545eb8ae5222e129c3988765154a306c3dd8bc315760c5c48944a394b2264c52f4189871a0cd420c901d0fb60d8c5e3802d17863dca08dd1f70c9a062408d8a5913ee45d453683bf0c4e193451d8ed50b160b842ed85b30897297c3988a510eca26a44988e0f0c462f5c001806310ca233c45382930a9d0cae700885f1f6e199a08dc64d0312176c313811b09960c7e1708a6d063a09546308a1a84ab36dc665825513e625344868c0d226227a44f889ed16aa1a9470a91ab1daa0c5c5e1849a84ab36dc665831f125225a451b8a4d14322ffc762839707ce0cbc12a834e863f36dc6658731122e2f3478286231eaa0c7c4ae8a131f4e2a7218fc1ff0b163bd460f8a9924da36cc70088f9142e226c07c822f15490c766db8ccb05c210fc07b896d125a44dc51c8a5713ea293c5ec8ec51b5216d457283970c46498c60380e910ba09ac4e3886913be49bc7fb8a0881ef36dc665831d13e625344868c0d226227c44f68b550d4a38548d58eeb1daa12a460f83171c8e2f0c42e80f715410c766db831d125225a451b8a4d1d8a162c7678c1f24ca12a46d484a710ba085c07b8f3115410c766db830b8e622f343118bd71eaa120c1218a3520a2315c5cb8ed50aee217445e84aa8487245c0ff87311eaa2f5c3118bcd077e162c77a8ecf183e3e9c76288f910ba03dc43888c71c660a4c3b4854e831319340c4824314b227dc50e832f14760b462c5893a8487062408d864d048644dc52b89f514360ac63398db28487189c6db87a9048627cc4f68e5d0ce6307c3ed80e91e1a2f7a121c2e1048624a44b48a3714322ffc2c58ec51d9e0e5c1f3832f03fe081c6d4885d10be38841a78a7901a2128a121cf91048509ee3b48f3c848719cc48b8f05192e3b446d941898236062452c8a5f13ee3c143d48f9113c1062621f87a90236193432986510c4e062436182431a862d1417f86bb092e1b5c5ec41898f52046c265864d05c2189c6db818912da24b489b8a3914ae27d45ec8da924da0e5c311849724c609ac15189de84d7081401485a322390626313864d1b6e1ea441f811b04d6183c0c48969146e27cc2c585b3092e09ec4ee82a38dee405a13dc397040a0c6401482610b46086c8da86908313189c3268613087e1ea432986510312090c6a180ad168a0bfc35d849704f63b3c88c427b8b3a16cc13d4189979a11ec21f8809031214d427182a284f725744f6827991f2245a135c43f107e19348a6847b0c4e199c2b881898bd220148e8411b8c9a189c2e98565023645d42f68ee518c244fc1eb839707ce0cbc0c4834f171630dc2be80c90b46167c33684db1fea07240218a351386423c60f4189944e19e4561411b8c9a189c08d85fb063e050c361900d16f5050e8a68db70cce37440c487310ce6050a0c4ca2b1bce2f620a1c189186e050c4f54189972a28aa0a1cc371c5a1a3c54c8a228237046c41481888237193480680530ca61ea42e986270d723394123801902360edc0a189bd0c2a00320c4c6510c9a194c61387a90aca35ac3138707047a09e407686c1092e131481684770df20c742fb8077031209ac183873117b109e6383823d0f52189c397844b1ea209ac18582d1056109ae38386c30ba60c3413c827b20da16e489a8bdf14de0cac1358bf11aaa0f9c1a785a312f5153e38c854f1aa917b68968a270dc6293a2b2c43f107e17a454485648bd3) (ReplayFast.packedGroup 6 0x223c0ac8719066a363c5498be5137a2172549c3e908b60adc1e449bd90c621ec030860f0b4e399c06d81df1769209619f8e4710be0fa422d471994361b5c6d48e6110be494c3a2868e8ca7025c2d687a9060a162c22184170d2e0b84049808f0d820d5c0ee8c27092e1b0c2658f91206600d4439865313fa262490e8a791b523ecc1f4885e8ca700d42c5838d01f203cc7da833f010a29e4436889f10b200843298d8f046239dc7008e668ca70cfc4e98da91cee217a328c019048a1b02326c0650b162d8c18287a9214e1b022a7cf1b1016466a122c477191d0196328865300ca382c2068011002601042a780e5048a261c00e88f70c9a415c5f9464d905e153e329865100ca382c326909d0c4e333c412871917e618442a78cbd1c6e3a9a2a7c93f0026004402088c3117600c401d903f183e30b47678ed50cce11ec93e857109ea029c2a7801c86570cbc76a839707ce387c5c5834f183e3b3c06884a9198603f420d8881178a0caa38cc065199e20943288653127e19443298719185610348a949b39d4a2bdc73547198ca2194c0098e0b00223dd438c8e0b0ca619440088013118622ec326909d0c4e307c76780311daa153e07c84a9094e03ec53e86cd0b1619c46d4854f0ee23732412c065104925ce2c58c25171a169c653903f0ffa3a3433380db0a4e0ff46de471990620072078c6f709e9019603280f10e3203943d282471a291c6638c86270c9a19443298065128603c40728833105e38dc4b9497b806a330a4b9ca132416414c50d8b2d0de630dc508471980ca03c407286e3105e250c50f8a0d13c610641c4883301ca20bc53086e312861f7c76d46e38dea3512078c64d01e201944a1853f0c4e1934170806512861c648ba80f1107e1dbc1ad8beb12e61ec43718039092e12a42538c1f0d8e03a48c68db7162e162c2218a971daa38dc074870912f641f44f1837d0742086c6d489331bde00aa4bdc0e906b60b844fc8a991366388466148e9909223a24b9d20b184a26344aa86e30952302460f924912f51dbe29f87b105c225cc5f586e3007212a42538b171b6e1dba4b9c955131a285c50f920b0dc612a4250903f2492199c429918525711dbe71185e99c6e2832078c83101e1129625484a71c4626f2078c71914da1c642f480650ede1f8431389430c9a45d46db82e112e600e40788a35123a129451c40f1892e00e4221835b1b6e0b8458b8c1f01d2463454984a9152e2a6407889f51f920cbc7108b8b19852a661bf90df1b2903c676a835b05c22a6471080f0953329e46618c2503ae183c7008e4707d2118a078c0e9039e1074078866d08c226dc3db87b524de44ba54bc58b015a3a3404785a908f625aa549cc1f01d200e41ad82e1149e240c4f883e7065e4674710834f13863a349378cc313b615dc2ab8f3c92e736dc5ec8ecf146a24744ae84a593da3b541cb83e7065e2ed4710834f01a219c425245e980ca193438c87e10c4e250c6db9115122a255450d8a17142617a44f485b51daa129c33892651b5240ec42e80b908bd1dbe3b786270c9a0b84032894322ea36dc33e8973125a28e45278a09183a12a4253838d066a442a4b9c6270c9a0b84032894322ea36dc33e8973146a28041c684191b1e1a7c544d2510fa125ce01c86270c9a0b84032894322ea36dc33e8b1712e612a42538e230fc226f660f8bdf14de279c1f38b8b069e38844bdce8d198525ce3138ed5183e2c5c1708a05071a106419a8d8f01f203ec94e891380720f9c5e28ec7152e406c718476f8c4e19341708065128645d46db867d17b23b3c61a8a35123a25741c684191b1e3b54115876f0fa31f844f6476f866a10641c68e21178a38c4338876f0d4519f688a8915142e284c4fe85b30b6a03e407d8b4b0cfa0cdc81d47198e3201943e884971062250c32686270dc51f463d286510c9a38146b7910c8e3320fc38c8a5f00ca250c50e87d11226497c4f0491380ca091c3d286c1092e244a3e8c64d1476162c4a18a1d0c4e1f42489cd450dee229661f8a2c8fa328ec50585b30832125c4c391eb0436373c4f0471980ca19343d289430c4e1c6450d8bd9092e261c75b821b183a28241c683de8e33019432687a512861c6450988a51402091c3e886c0914b19341c684191b1e086c4c387d18d72125c61f8a230f831bdc3f085ec8e3301943d286271d9e125c4c382ff0df3201439346af93a646647b441fd871a363a08dca5914ca415c52f40ed9a92286a032c11b1066046c32681fd00ca20c429f406580ca19340fe862701da1abc3718beb183e36dc37c8a191c6e296a37cc4a9162e00e42c582e10cf21f6c37c8611207e1ff48c286111daa492468446f9817203a41708a1f17d20cec2218b4b06ee03c41d489ca8d5f03b403281fd0b160f5e5f583d7143227cc6328a5a87af19e43e8918283fb046c4188127023620c421f80650c9a176c0fe8a35132a28dc51e86790df107f608d883107ae132c03287b10c4e176c357843f0b16332c1708b171d9e307c77a8db703fa489438c8bdb1daa1b1c7098f4f24c51c666db86f883fb03a466582e114b6294c76a84a90d8e2f5c0fe8a0d21c60ddc1be89e306fe0ea410d8933180e272a0fec6c7095203e407d8a791696217c39e81fc8df31b1c3e046af8c4e046c3d8858b07ae132c1708ecf183e3bd46db86af0c22))) (q (ReplayFast.packedGroup 6 0x25945028909066a0e3480e8917179a2f5c3b487db06c62f1c0ef84830b4216746fc884910ba05340ea83eb030d1dbe03285651996024c2ed87630ede1c04484c92512ca281419a838d203a245c5cb8bcd17ae29cc1b181df0aee120c6d2476fa45a1c0662b849718ce2de22b2c093012e285c18e8c57092e2bc47578efe83130c2c14c8093012e01945b187a9082e110c1828651101e32745788149092e12ec0c489a512da24b450d8a57141228ac3398c0b066a0e3436e87db17ae0f341e8858f178e0fac7784189860e1b5c18e81490aca0d04716899313fe0cd43398731122e2f5c1e683eb13222f3424181888acb0c746178dae863b264c508430b853202a4049809700ca28dc51c8a13061628d43668aa504360c742218509121227b2284c67924a10c7651a8a3714721b3433c905112ba24742ed8a01066a340480e87db0b1e21244658a39146a1b3482890b1172e151c900430b942628dc4ae8995123a024c04b8b630f52105c2218305140219441c683351c4a1b5c3988917179a2f1c24584831b1e32745e18149054a0f341f5885c8533019421f8509053220fa17ec79b107d0a660328809053104de21f8cf50ec6025c03289430a2a347c0498ccb14da1a8c24b8af10b823bfc08b92a70e0204dc09c8c3905fa277495689de82371b343988993172e3104185865f1c5d03b62598efe815301942d680a9063a03b48ba8943087e142408d42ed9d3a2a4a076c31d00ca15942d680a905c220542ed80ed0f621e6c83b827b0e121dbc5f582ed11cb1b1c81f8483091612243088c090b163bd431a8631162e2c447a7898d13fa2304429886d071a033c4678231974608c447242ed935a24d44ba8a1f141a18c431a86c71552194a076c31d00ca159405485db14da35fc17687a520ee26f42d686711f8203b237dc6710df526f62d68d7f0ce22fa2176cd7f0b16332c8ab87db05da45a43fc922717b6482c3b283c315950bb62c58ccb0fb6455c77a8b1705c2296c53089ad143e460c7778765067a07ac176456580ca10fc284856492272f5c3118ec510bd193658b8fb310ba0b1c161868e8acb02a441f45098f3620b21afc5b706be1aa2225c6351f850c7605485ad00ca2d8c41f8d1f088609ec5b18305012e4704268910c84f74a0c8c08be8815320c405442318c6a19c42c585b101f21aa42848a7c8233162c77a8b17133a29344f8831d048503ee1c68419066a33541b287db01f203ec33f8681108a226c53c82310aee09ea054c64d0b5a04648ba858b05c201942ed8b171dea02a43d29077089626945278a1b14120e3419a8cd50e3215942d9444b8bb60b842d6864d023245d4536806501521e9483b87e108951c6631884191c46001438c4825962e162c2d689fd0ce236a47f9901d0cfb0cdc5d18b4b0a13120c28445af8b163bd44ce8a17140a36a41c68419066a2f9466a83651386086c07d80f90e3216cc2528577093a155c79e87bd144e276c186804d07660a12252cb17104a29e2225cb17080e1294225809f130a26245d3898c889718c431a8a6f17be162c77a8b170b5a29e47f98abd0896279a252c58b1dea16b46db85b3094a19f2203ca6f17be162c4ce8a17140a27c420c8cd51fee38746c98719122616ca054c5ad0c9a0464054831f94361f8463040a98c9a16b408c917514da01942ed84070152310c3f0831e89c70dd4789837c889710644de431f8b1616b45368ccb15ca3bd458b82e115920c7a054c58b0b5a193408c917514da332c2ed8065080e2b9477a8b1705c21d945528ef901520d041768635010a214c44b889f119e16bc7208731178633b48b6822e85db1d9477c8c57094e2a946658b170b1616d41768565032e1a345eb84e2815316b453687651df202a42c58ccb15ca3bd458b82e1063e18d44298a79119e16bc93589e8880f332c2c58ef5162e0b844ce8a4d142e2f346d9873123ba27c419a833d140a41dc176876303d5046632682e100ca176c4a1811914b2101c4fb821194a2297c4d489711262162c53682110c6a18c455e4211877e162c10885b2880f101c14c421194da49b42254119887e250c2c585ad0c9a0b8404980970bb629b46658b171dea2a743b18bd1060640c45a28211063a2b94351849715922a5c052837d07c604648f68139026a1c0c29d92ad222d2b262c589a114ae27cc31a8abda4d629e254bca6f19962c5c2c58ef5063a46ac5728635157a269450489f510da2e8c54b4abd8c6a29bc2c58ef5162e3be40428a79112e2af493589e6957b3be42c58b1722f2340455dc91724d6494c104431d933a29345eb831c953b10fc54cc06510592a5e76291f8863b29344f886350c62188c7628aa6842316b4170821109960c72484c37d06ea0ea475781188ca746ac71145af8eca315c8d585af17761f6c14889088a6b312c8794299853214d45564565894e12a42b28abb0b6919363d4806516c60c140498d1f0ca2162c221883105c2193431a86310ca624c44b889a9143a297c5058a79066a2a5c0568f02952f18c431a82e112e226a453c80970b5a1ea42218a0b082e024c0478c271f2227841c48971126226f62c58da91049194e31886350b16110c20b82e10bb6194c0568719141227f44a88911131229e46d488250fc229ba412cfb510491c6631886350b160e3458b8ef51f6a0cfc4318a7910d2) (q (ReplayFast.packedGroup 6 0xcfc0a18a3714320c1c514858b095a12746d483130949050e5378bdf1c360cfc5e28e2d15ce0c7425683e706260f2c76982911c621da45cb400d80ca02a4006835b204210f43d380f1892232f2006c143088220c4054800d029a1e9c00880f0829b02a44188143082e110400684cb077e1fd40a68279134a25b44968a3914be295c50489df076e0f3c33986df0a8a2f5c7da85650dbe2f5c3118f1704d6088446042798fc2050c220800d029a09e485d8a5884f30b7c032883102861104006814d247602a420b8ac10b1629bc58b8279056a112c77a829d1d8a0cb48be89dd1eba0d8c1fb82211da50b7e4188143088200340a68417077e1fd416f89a512da24b451c8a5f14ae44dc4ef83cf0ce61b7c5eb8fb51cfe0c141a08565894612c639e8bc70d1d128e8db89af061e116a1dbc4412292365a182ca5f13be1b7c52b8bd712da26944fa9123247a09ac34142df82861104006814d082e0c0416f8a590ed61cc43f089e10632282c1c48971126227dc6e583f707f2406216fc7e100ca050c220800d029a02a4537841704f2151414e8a3722fa281c4ee89f31f6a3fdc1fb832d134e34b410b429d90620ca43988917179a07dc23d829d0ce62adc0b7880d0bf20f8427e82890e350a7625c84b10d8207cc402880710120b7c2f78c830f5d09e62209149002200547528e6b1e0a23da0a6c0a90dee23fa006c143088220c4054800d0ec61e9c056c011029900363f0829d10621594418800d094628b2006c1c7015201940a184411ec209e40ec85d31c5a02b402983b70b72003213cc1670c3e2c2c2f8400d838e0034339873113263f344ea40ad94de11047b08c59082e20c41828651012217cc05685fb04f24532328c23915f50a763f08831053a159651c8a57141227d43398c98853b02a403288310286105c22086c30e0e0c142f985f9053a17ec30e8d61229a4a0417e80ad14de38b413cc489144628a44c889eb1f6a09e2182c44102de0f7c1828e9087bf0f7c04882390d8212be2b18a8087bf31e48dc8190860b11048a4801524fa41bc47b43038602462c52f43018db61b5c4f041438286019441687a70a2a20c4054849101e10ad6898912e81e31e9c3b18e91095e00540098df111ee00743988bcd19da1b5c3dc847b1cd615c4078414380ca20b43d387631062019428a80a9029a05b42f98b1b0bf62ab415a81430533071c52f86dd1455071e36b86d91459050e8a6911b229a009c0cf82fd0286065c14c81c90cc6071c3dc8fad01d221dc9524197832e2e3a17ec48914590a661c68e2d0cde4a6c2be8ed314463b144f5414d802a004c93e88f7239a0072062c7e90b8502a605480e500ca066c06241379f3e2982062c0930f522d8c22187e7220d02a606280a914ca18440328137087e488a09bc2fd105902a60628137143a019441880a91476024c04b814d20ee110c3d287a917a204c45fa8c8f0602312c664847715e2170408689c90bb213d4027907d233a27da129c9c91c9e49720a6c0c5015228ec0a687a519ea20148a7414d818a04dc0328831015228ec52c8a5f0126025c0a68a5114da49fc51680ed101e2bc424b8c5681db0064076414d94b20534122c99314590536049809716c61ea425d830515e21944407413780ca10fc4168303026e202479a413780ca347c06280a914a228ec4188136818b019414c814d048a1e942b280a90a7e33d41298beb02620bec04980970e021dbc7cf872f24f646bc3e983df1d562ddc0628cb10be51dbe3d28cf504a604c42fa82fb060a105c83b8097141a21ac19a86710d8e0e341b280e915e2170c26384e909c20a043b990588e0301943d28cf504a604c450f920b196a0bec049809724f646bc3e983df1d5615c45bb866f020e3a4a129d1c10f8e453a122c299029a0194054853f0aca1e6c83b8cf5082e094c03280970b42332c5f58093250626b449a8a5b141a0cd41c686c70fb63d6c1b280e915e2170c24b8245098e173435189cb0ef203bc7c9425380ca02a414c814d0a7e15943cd8cf5060a105c83b8097012619444078c9d15e2052424b84bb04a61b0c1ab42538b424a0c0c78975141a404c8c08489066a0e345498c0b0fb6135c7ad81df04a63dca2d0ca1f173628622b2c14d107d0c0604b880f231a023a0a6c065053220c40a687a50602024c04b880523c50c0618083de8a9f104462585351c6a13c2180c7a5105a0c042a7914e87bf024c5fd808e861730fc4f54189987e28420a6c2990126025c032830b0312053483b844317a22fd46478c4b19920f7c52b8a4f0cf2293c83b8763088629b4351849715e21704074810d0aca0aba1efc0970126019414c830b029a110c83b8bd117ea323c6648c4b03120f7c52686cd149a41dc3b1844319961a8c24b8af10b8203a40868d3f0acb176483e891887bf025c049806505320c2c0a6844320ee2f445fa8c8f09fa1d8c539414d80ca025c14c830b03120b84049814d12da24b45278a1b14ae282460e8679066a0e348e187db07be0d9411580e91bf22bc42e188a9048a327426381490b9a2a4c4e3831b108d053614c830b00ca06240498097029a286438b8a07066a10641b280e915e2170c12284c70b9a27147278f56829b0a64185818914da0532122c0190489053603282e10126176c66585650ede33d420b814d0eca1c020a6c925133a) (ReplayFast.packedGroup 6 0x1f842ed835b0a8a162c3668305162e19e43b28aa51df246ac121825513d1090e3ed833d06763b7c12142558bb62c5c1828ec50d9a1d9413c87b10e620c74930863504a9090e19e833b108a002444d88cf17760a3c1e18ddb045d07ae3d887ab105a11148a390e11d4e00446f8804111ee162c5a68ff511ea3a9429d8d4b0752175208dc58b142e4a7419791dc823302040068065204210f43b187e1023227b451b8a350d9a44f410d80a506fa03a444e89bf075a452a08cc00d010202a43d8806520421f8415887630d9a46ac77c87ab0a8a159c08d89f302323b142c5896912521b3466592651b52408c92c411b801a0204054843d0f62019481087e105621d8c36687ab0a8a159c1df85db154a086c052837d06fe03a458b858b0232307c08d86cd0cf245645528ef922621b449308bc3048629e208dc6cd0cf2456413c91ab1df23b140f5873524b22174444811a856b1cc493042b18f6202a403290210f56159c3b18a4d13e2046415887b114d90ac67628965124a09e418e4119a49217ec5474081801a02045058a5924ba294408c8a3a81ef1eac8d08e908103020407b829d9062295a07bc0812166020407b8831141103de006808121ca03dc4188a6c851b1ab41b184a7174503de8f380f682373b140ad8fb881ef20c42c5844b162e19e44d291a306720cdc5a5835e810300340408a37140e1c5c52680f701f712a415c40f7949a1b342ed80f701f608b42108c5c81f7162c22589a112d229e4436889901f503de2c5844b149a26844b489290f621dc453c80f70fc2303207dc58b149a26844b4892919961f6c80e8da90cf903de366858b24d502063d8800d0bb603dc040895d142628048288a350a120cd420c86cd0cf2470c680828c8103162c08d86cd124a26744b28a17140a48b419a838d207619fc34080fb01020a3c78f8fb507a203e46d881588237162c1828b1702361d9433c91ab15ca0a744fe87db067a0cec42488cb24010a763b28ef90b1619e45728aa5162e112c1168a7910fe1cc448b926b22d9046e2c58a17140a0cd48ee40f7801a03dc5008a350d9a2a9411687d10f62414451a838d12ba26542ed832d1c36046a13cc3170e6e1eea07bc7e101ed090e43f8aba83d73be458b87bb0f723edc72341198cf2326207bc7b1001a29b453783050bb62c5c3fa80a900ca07ac2a2824302321ec439889930f760c4c54b80f682330bd43b2811884870cfc7da83bf122e2f5c13c8bc7010218d412191b683d71ec43d591a10b163dd449f8ea50896188c3b28ec50639050e1168dcc801b20c400681431472286c52b87e103d50916222914721c245fa0f5c2b113e9050e0a1800d03d6296492e8a1d015225bc4f0823f048a3a4486e919d13910916168824484d718d460f81a30cd907ae0a180a900ca07ac1d18397074209ac2228f570fc2365475282d11b5d09ae1bf882d0f4e484c13590af06ee04244da426b9b2a0b7c4db41eb8286003403288310152176c13581eb033e11144168763053a0ad41c4836b13e642bc4ee9011138a0ede084914087130cfc182819f0dae2f345cb8a73159615dc497828f1cc90ad61828445105a1d8c0cf841b056a24a451b836b13e642bc4ee8f5d19da1d1476981d51f6641ea1b5c96f233a27744e282df847e437215ac305105a1d8c16f90af06020ad44eb83078e62306a16fc2b5123a27b436b832f1c360b7a15ac58b0ce62b2c1e387da853b445448a8955131a286436b873117ae2e5c60287bb0aee42bc723926d13d109ae0a1800d00ca20c434b85450f4e20b420b826b0fc20cfc2a2829d125225a451b89f317fe3ed40ff832f1c422f147e984ac853b0a7471289930bda0b44561429d8a8a162c58b8ef5056a0b4414e89cf04f20c640e7846085a308fc86d42b59b5e0a7619f832f07ce388461784ad1b660d3c05883130cfe1a0453d426b867e445448a8955142628648a18e411b523ed413c899309062f1c0318635118a012476741eba13a10340088c2b002a004c75382b50b162c5c77a8af7118623dc4708673122e2f342718da906320b240fd8483082e3eec24d4143801a20c40a18a391436295c504833505a1050e00680651e8e20c434b80a90bb6050c498897113523a4451d8a59141628740cf858b066a19cc398841917ca36a44c989c9145a0a741bf838913c209ac02686f70ec6420438a871304360a3c14884fd06d603e475d89a30bf63b3c0f58c18853b0cd420c8365053a03e438a8713051e0a444d184a5057318c47674143801a20c43f08142853b0cd420c858b1a5a39fc2524279922e2f1c36b87311eaa2f5c19f858b1f6a0c7442f876b1cfe29e20a1c0651e8e1a5c0548bdf14de2b9c14e876302860ad40cf8279060e28641f3917d0dee0ae2183ce1b060e2f141db427994de2f7c57389ed13d244c44f9894d13ce26148b7858b04f10ae65378bdf15ce386c1838bc5076e286450382b917fe12b46c7804d03ee0c3483343b78dae0c1418ec731172e41343dd42b18b160ac2183c6d7060a0b7c50c8419140d0c1601c80352066257216fc731172e188c3dd82e71da50ad684e8011002a004c7538ea50b160ac447b4143832e02b40cf814308320c7450c429d815201944168417088e067c0a1826b1fb909e67d080fa84d71bdc8814143838e050c0a6c9eb091244420a1ca6f1c5a)))) (q (q (ReplayFast.packedGroup 6 0xe9c02742af8152475a14ec065015209dc49f829d0fc2285c6ba89f1119246741d689c2853b201c822427b900e41fa122c065015209dc0988831105a17d41229147088a1324008893f191e37c429a8c4324f909de87b879d088a239a135c00d00ca20c414e879d14da02a4078830502621d8c38485db04d628144fe8f7501f632ec6e6867113fe1a8c24b827708360b9413d427780ca00342c582771b52067c5048989162e0c1453c886d10d22bb432682b107420aba158c9d1045e153c0ee916101190abe18c8ced08c61d140ea885e84ef41fc4b585fb190109ae58b826b066a162c225838d08320cfc13b82af1a3212b494e42af949e16bc203426b8b16112c4c68a1701f646ac6e6826b14fa0ce46ce427b895a09ea14eca99015203c4223814b900e052a13dc7e113cd09de1c680fb162e09ac6c78653045a1a8438c8ece84d710642108a7910da226441240f1801a02a403280f103d609ac8b341eb826a3a442208fbd234103c600680a900ca03c412181eb16a609ae3d18519151e17e4643816718ee01da121c35b087a40ac1758cbc83d703c400681eb169220fa0f5c1eb088203c40548bf31eea18442208bf3207e0e3420b8fb50b16169c0088013002a230c01888bb200e090a0f5c0f100ca003408cc585105903c600680a900ca046409a80f1213a11040f541358f4604d20f5d02b105a3ef484e411986b610f48158d3321d632f4556851302da17c2078c00d03d61e8c3b18065106202a40788a6d0232110413b893e8233019405480f104d6046413bd1ab162e162c7ba8011002a004c07d844b118619c446f8dcc84d7046449f41eb80ca468400680a903d604d42c580a91eea19c43ed832d04231f8475241eba34203c449f81358a322a3c841880b05421ca208cc27702da48c4046924f156d03c687b879d0882239c28c88f312ce3bf2040d1cd145d00360068081024d033e884882c810302040679282810301942ed800d01e228f40678a1f107e02043cc882d082e15143d88a5b14a619e42c587db067a0cec108860f0c26162c33c87db06760cf46d98975126a26b436381eb02323d0c348873d1d59046624181190012235409a421192ea24d44d68c19249204662418009108a233c53c892f051e1dec55f408180ca02a4006808101e228f4067883f17e6111441687c30ec6162c09883d7076e175408c847b1992347460c411994b6294c33c91290d8e2b7427840f1819e003429f80cf250600340678081107e03c405480650f2620b42228bf318b208442a2841714b6287c4ba8935135a162c8c0903b02320cbc19e833b0bf6183c30982311f32278c1648e0110ba21841528879090635542d4872f01b638ac186830f0fa629e42b8826a846320b42229101151d08461d183970742272c4fc89e3166619440824119943e25d449a89ad0b1640ec19d8da918323ed42448483031e0a94168885d0592278a078ca5b143e25d449a89ad0b161b0c37786f1031e46044f18c0b0fb636cc6d4848905920cf40c185a910c200b443c8be7008a036a067c08106b600340548065204210f441f879901e10206006827b0102003408c8211014e02a440a85db019e24744ca895d245228f45008a37146a0e3433c901d0ffa42643fc83e507fa1cbc39f886100c6217444188db046242742a28799053a21a43248421045a309407f8368853b073c5db8b3d0cdd08c60b6844107b9033e040800d0232033c5068b9b140d033e7408ccb0bb60c1414e86c7071a2c5c2c58ae50c2240fc2d38b9b13422e346d48f4f09123c9412a838d207e120c3088f4f0b1636a44d085a70896108474c821710da22640678230853b0e341828b171d02332c2c583bf042201944d68a5b01f6112c3638bd723ce29e443489130c9a0a743cc882d082e3ed422d91b7057a1cf4347429d815201945f9828d875605b400d8c9c842326944b6892d1472295c5048a4f14c2489c33c838d12e640ec318863506720cdc7d790990ff20ff472c873f10c208b4210877b05190206006827b001a020451e8b9b146d0206040800d042202a43c98065105a11043618f61082e0a745cd8a071a9a1b7c36e89c513ba28a402684b90b02463c27a429d8d8601943c9882d082e28347cc8d4d0dba272c517804d0972160461e84f48423003404080650f2620b420b8305162e08444d08bdb14b6281c38b921518122e3412acfb50487162c6d48f4f09062144430887b17460d9455a80f901b508460328793105a11041df80a917362c5c2c58417135a46045068bf3071a112c5eb85451f6a08442d286911aaa16a41628e0110a229e445b82431a32116c1a584008487219444b8337065a128c104421189123d245174119801a235a040c83f001b0204006917510621f844fb85db14be294452c8a3b056a0842040c119053a42cc00681191062020418f41eb97ae162c33c87db06760cf41d082c91f6a018c46a813521fe396209ac63504d630b42bf408182320204032800d03d620c487290210ec615ac2b087e114da10f462a913d1456086c052837d01d20abc1d6813502721c0c27c41eb80ca02a4418824518e9046e81088310f5504660068119023628dc51a8a130a121f4208dc00d0102046408d835b00ca02a409881eb0a8a090c50c87e113422c5c366830513e60e5c1f3832b0f62332c91f8ac88487) (q (ReplayFast.packedGroup 6 0x2a43f18a83029a005c08b8eff027204bc053850b0bde14f42b787630f32071a053cf2d06b20b34107400b8016332c0678043001a02a403284970ad6158c25e855d19ea20fc2f785f9014e321c0b383d9029a18942a087d3064a1f8c10681f504363374740400b801a033c0328c3d008602540548f2709861e9c0c88af10b8220fc0a68017218607bc08b86b70fc604e4097840306b20f54005414d815201940488ab7190e0ab46ab8b8120c904d675e90d519e9033e021800d00ca20c40a687a30a322c3c548902b026a3b8c0a4880b082e1f8424b84b70e520a2406791c7061627d20a6c043001a01944188189029a06f475e8cf5082e2a0427e856315e203a408687e1227234fc557913a837b01940a68043032e40820a6c043001a019404a80a9029a3af42238cf4829b06240218095001a01940a681bd096e041e0838efe837b17648ca414d808600340a685cd1d450536021800d1062062495381bd082e07f457880e910ee1f840a641fd80ca12ba0dec043001a019467a81978ace2a020c4c043001a3c9c26187a715e243b400680650086130c578809501523d1c0788117020f201c55b40f18986170457887a71062025408385cd07be1c1c35b4043801a02a403281f1008603c40c484450231063e2ec8c9e831303c40068065015207c40218119037a17cc2fc85130c4a05d494885f50312070457884c705722fac26585fb092e20fc3d88197031e1b1c1584197801a019405481f1008603c408c81c10b864a442fa818915e2131c15c9039037a17cc2fd81250bf2144c3128199082e13a40988197162221ac0fe820d1b0907f60fe81d7043624ac23041978bea37ac01e418f920a04944aa898d143e08d48388d071e9e156417988c08313010c03280a9001a07c4078929121ee1e7413b8417038206f441f8e7115e217e42f984970a2617ec3128175033237ac86681dd032e063c36e8189122a25544c68a1f09123d3c2428ea0832f08e480a4189962207f44f184891cea38f2078c00d00ca02a40f8814b001a33d43b18065031220c405481f114da03c408a8af1092e065c26582b90fc20ddc1be83bd0436093c35592aa81e3010c032800d015203c40f882b515fe03a408587e120722f7c5808be325450ad60c4804300ca20c4536800d19ea1d8c05480f103e2125c0cb82b90fc20ad215cc10b1f610ad61588b41245a44ea158cb41142d065e0c48043001a019405481f1100e45720c4c0650152003402181f102d7052c87b40cf8312286a021c00d00ca02a40f88043022a2bc424b85c304f633d406781970ec603e466582b1096632740b5804121b23f143518bea8563332c2d085d9076e0ac45298c6513e1010e0068065015207c413d8cf5019e1eac3e180f90262065c15a8ee315fe17048f480e9021606ec2ec90390be613d42fd8043173a049215ac065001a02a40f8827b032e33d406780f90ec6125c5f58ccb05631b1c35142af86b642a2067c00d00ca02a40f8827b032e033a0e3c1c714c22e6c52b41c7a2ae071c8d687b920ae0c2214eca1b143e482c62f427b838206f480f8af0832f0194054800d03e233d441887ab032e432c85a8af10eba2fd486641978152003467a806510621eac3b180f904f6203c64e8af1029212ec3f0828d029a30bc20c819718390a3650c8a1b239a284213dc0a9001a33d403288310f5607c42608aff037609ae40385f283e3004416c40f1a1061d54150840920ca2a7c0788cf7007903e600680a900ca145414682d881e311048a480150079003600680f101f245d43ce826b0a32259c0f8872d14be260c360849709722292135c00d01e2019407c917521ee105c3ce8a1d015209dc505833504d61ac4532426b84ee43dc74881bd082e1e7450e85f909fa1f844fb8a0b066a28ec2c591711d8a364c1f3834d069e26a44b889311b5225bc4f0810f040e07fc7d385fb10ba41145508f6d04722db4238410f8dfe169207cc0f1001a019408780f9107e095628c87a3077217e40b28d7083e3146456389671a8e260c35c40f980ca02a400680f9021e03c408c85f5228e11145f9801103e103e62ed80a9001a1c24078810f04d603e20a1c771028503e629f8beb04aa03e41c685e881f3162c58b85e9060a03ec22583350832335419f8fb506ca08b41158a7901f2222c1768e5884ab24544aa898d143e482c4fe8ea7033e1b1c3388c1909163d3c07d900704aa108453c886910be193476a8fe111c909ae08780f1001a02a403290f70f3a105c2fa883f0a7e09ac35c821b04f60d0412a81fd83fa17a212ac58b122a25544c68a1f241627f41c685a704aa40fa13dcbdf14de3d6c1b186110b7909ae3ce86ef0de21f1c2628727130e09160f98248821f003408787a300ca1464765410f821e00340328831147202a41228277146a1b3484e8445105a1d8c07881310ce23734351821b092e0df41ba80e9021209c42ea89bf1896104444e84f113da43bc1d389d6848b043c032800d01e228044188a39048a28d43388a8914250916509833521ee1e742fa838d19aa086c36086b90f821312087c00d01e209ac1228827001a019441880a904d609dc53680f1048a04c414e827b09920abc3b188311976373410d810f06fa0dd404680e902121754158827118961c8c20881f509e207dc5da87e113d50ac68b28b0117de) (ReplayFast.packedGroup 6 0x242c00e430b86161fbc18585cf11e2172c93e8013002a0044120801d063a03944cd85fd19150c7600887ac8617005400880131ad909060098015002209047ba883510662fcc85f86112156233403387df07e61ff2184c6ed1c0909064198241217e30ac2068015002600443f98d6d25150bb631e8b5c815320c405442eb80e20a8478d403d802a004c008881d166e189c01e909c85cb2edc94d92a108c50b7e3088a6885b3076476e8a4885a316fc0e18b2c859b03542d342c98912204215cc57d0db6385a15ace451ce2042c85c42b38fb20e741a741f586da105c5da83e7065e07dc1e5834f051203240fa91ba856314043bc8712851b266400589b084f7163457787f90b4a0b1c0c0852f10ba214443d827b01b60d1c7b687da84f702cc7c54277800a02c48278f1104eb154428342718c6618a4507800b140509ae0f7800b03d509a6534862d149109567b28c2a84a72834534912716b909465068a6921562922121cb5d140108c6726800b0269083e7258a7723c908365f08a1e83fb35f450641ef9ace29a20f5ca490e72290a0ecc489145d074e2128a02838f30944df41bd9e8230441ee41a59436252c50b41999eda065e3a18afc83231f74534418f8c06074a0b8cad30f762f0c15e82511d5905ae55083f910b9059634087da829b30841bb414b838604e20a3c853118a162c60f85b31986001402441398cb2002c32e40898016022209bc135025e169a09ac58d0b1628ca098c5fd023718a408d412f8c2217f45244127861e106c71540ab873a0ccc055411b98323434333847b1f49045e05981811535041e16d806714421f746328a6881f323e42d440cf80162852061c5931fd102b60d281a306c902a600a90f8810330ac20689b280cb1e9483b404f882e0d8a01fc0150022004c47b400d8b160e1c7b38ec51b5203ec2258aa68017002c03280e5007e1e7487b8833001a066c05480811ea6324402785f30b8602b43f786b8809f002c0cd80a900ca039401f90f70f3a003441980811ea6013c37986b90be602b664390fd13061c9a040c2770a3234ec5c48d40809f002c03280e5007e1e740cd90f70bea013c2628d76809f066c7a380e4807f002c0728065007e013c0568793001a3b243b1819b01020a32027c0c3104e1d8c027800d001620cc01f819b01ca019461e8c51020e03e42fd80cf1d75041e04a8107101e36e464e41078de612d466c8f2281f3002c4198065001a314461e804f22ae00fc04a819b01ca041c4078c9d036a1f7c3f587e91a26050407c8c7309d5041e37984b50fd213c207ccb99143d03de23b84c481e31bd466c404f81861d8c006800b1066066c02780812415013e0058833001a030c3b1819b0102013a067c4fd158902068ab813722ae3e7c0408a5a8187002c01f8065015b20b4222809501ca3dec7c4403f8016066c07280a9007e209c056813911cd02b601f800b01ca02a441380ad0de623fa056c00b033602a401f8447104e20cc00680e500ca30f40c880ad0bf617bc0678767228d02b600580e5015200340328c3d032220cc628819b007e111c41380ad1806033c061856f0122142c2f5862503321f7c06383730d761bd483140c3802232740618c8e819f1d640cd85f30bde030c048850b02ca01dc07887df081e033a078c19b01ca1bd411840cf86520aca061c0110a1e147a056c00b03360034419804f01ca02a40328c3d0322455c01f8447098a407c2b182710fbe02b4006800b03360394584805320c20b6c7cd8146815b455c1d883af1929013e88a8ab3142100fe00580e50152019441688330ec61e9c0568011002a004c379803e801b20bc005c00b009e2874944800b009e0034061883114be033c28c8ee3092e12dc45240cf8186013c005800d0152019474880cf04ee111467a8763022a2bc424b8a51106229b43388cc104361a9a067ce91143a282c0678af1021627243f08fd513ed033e24b80cf14a220c45368671182e3a440a58cf4819f05ac74840c38016013c50e800d00ca030c75e8cf5082e04d42578af1021a094a061c00b00ca00340548e9104f633d441887ab14be1d8c52c804f239a28b425d8c671dc5013e005800d0152019402790210186045c03280a9009e003400580c3048603e2061d02103d6065c8108e910236029e85a8cc0809f013c005800d0152030c8b387a30a322c3c8158761159a059c0b783d9014e248a061c00b024e013e005800d0152019441881eb14b2297c0278af10186033c528927f020e28b2067ce9101e2253c13540c381d211040b6810b1636272444e89f6809f297c0f58a59009e294407b927f096e28b2027c4c309823a44021c16d1939002e0058065001a010c75e8cf5025e033c41f8255027204c420b8095015230f40a68af11dc64324086836f0a16156c0c784f5009e030c2f985fb190e104c312875f03321f4c13a83592349030e02781490186249c0b88f4d0fa609d41ac8189a5063b020a6cebd19ea20fc12a8139012a12dc2b1818f191e17bc2fc8271002e321c20980c302ca1f8c0ec809b07520d6409e82691ff904e604a84c31dda142c771412f80ca003402181350017033c02180650016408408bc799107d002e0678043001a002c3d18519161e40ac3b08acd02ce05bc1ec8091014f34d454f400b801a019400585c115e2033c61e8043012a))) (q (ReplayFast.packedGroup 6 0x70c51f85b70b26102200dc01b0806101c1d78a6713f608fc37886bd0d722bec1ab8ce303ea2882204d01f149507d61bf81f4880f08fc3788c6c880708fc3788402803708fc378801b08070e9c5ea90ae80371bc411f86bd09821ae4194898f00360cac4fd8a5d0ce6100c51082311b65100e671837d03762dfa1f9c78f0f2200c21a3c6cb10c239447ac40ab81ae0e743a280ab0b522d443ec83468157035c1ce800f0d1602ac1a981851eb10f7e422848110bd0f663cf8d3c87af1c9c39685390a390f5621c8ee0879f0c6436d826082e31b14932874502e10f1e20b8cee82ef3a0c0bb43c38b1a2e7a1dcc441087e00c21dbc65700610eae4fa89b7191627aa1c4c9eb185a27b2073c32d01cd0dbe83f8ab700e506f668981bc86db1e0c218881a850319ec6f1420b84160a048fa42d18b8a0b442e042eb97f22cb2027c5391a4a013a0aec79f0f4200c2048c5c90b8612ec2ec408f8dae2912046c1c5199901ce0468091011e00c2027c71f0d6d01061958a0f0de21e2c53388390e9a1c9c392898f1e2a1adc585821b047211dc020803100e601d44c1816910121f844fd832d071a013c1ee40738de220e43a6878b0e4e1c9478a86b70472263c585803100e6086c1958a0f14ce0e3403b82eb19ae2882039c477008201cc038815d1a4a260c30f915f1a6e17ca1b5c78b0e9e1f4c299872486bf0cdc7ac4347830a398a195c23f0de23c52194c7970f2a00c218fc63d14910c7625c8d6e85eb1b7c53c885310be23bc3a38fd70f0a1fe42948cb285cb16d42d980fd0106012216bc6f104910a6e0eb86010cd109fe32a865709760a8c0184241a32e09fa113c3a91bb108463c98e7083e31d8c5b541e9888611147b18030839701346f2810d186606e460a41a7806a00dc24389508153206417a881c807f1634850403b888a00c200fcc530d4900762be8c9a802b1d0468240138e6228a2008c01f127e00540f890bf0022004c0208ae90ec602a400e831d081a261c01f803b0e6639aa018c03b1cd6004c00a80110082007c49f840d03e242fc4c3803f01520074398803119d902a60f890bf003e24fc3c988e680631d8c473401f802a004c0088c2b081a00c44a08bcb003d00f68c285a4803f007c01e90be80630904748803b1cd60e8436a801f217e004c00a8011118622ec0188225084a04841b48f8f0fae1f6419c8b5d00d6206c35485b103621e0c53c8863108a221423380ff0b4a38ac18a8e0080d72d3c3c085550d55007e005899b0b1a0054009801104823a44338800b1336007c5f987db102a00ec73588bb006202a47a58e97163e01ac65e8607053501ae33886d5071e089461c8339066e01ac59f855708ce23a43c340a9802a004c00882411d2219c4005899b003e2fcc3ed803b1cd6265c36a88c3117600c40fd860706c2384c2d284830d16045c400401f802a004c00886710fc23a9400f87da81030b5c193403b83e242fc005899b0bfa07c485f800b133616341208e91049e00540098011118600c401d8941197a23640408397003e0f9c08785a68077005400880130076236419a80a880770904748838d007607c485f800b1336163412780150026004445d8031077e02a400f8339066e169c2d285df0bba05e4234848917462134550888d10f621540ab80db0096072c0d4812a827b16347c540a983e242fc005899b0b1a0ca40f890bf0016266c2c68da2807707c485f800b133616341208e910152093c00a8013002200ec61581a7128232f446c8081072e007c1f38b8b0b4e23c406483ad1ffe04f20d3c013002a00440f890bf0016266c2c682411d2202a446188bb071a169c2d281a711b2212c19a8d8f036202bc3ed831f08d624fc3158a7c834f0904748838d03e242fc005899b0b1a169c009801500220b9449b80a9077e07a422e845b02f6069c1138bc704ae0842113c1f1217e002c4cd858d04823a442d2838d015200540098011118622ec018832b044e2174430888910d2378468c846917450cae0f890bf001618ac4cd41e9877e004c00a801105ca24dc19581f1217e002c4cd858d04823a441c685a703020b9405480150026004446188bb006207a4315822686570fdc10842278b1a169423f85230bc6378405881ad111a222c4248a791746089c1b141e98b4e06042d288c3117600c44d7885d003e3c5c71787db03d211ac55042e583e242fc005899b0b1a00540098011118622ec01883610b4a42649388b110ff21ff465e82c70a5e21744308889118e378423485511746141c38787da815307c485f800b133600540098011118622ec018841701522fcc2c6860715de426493887f90b4a0f941fe8cbd0a5e0f7442e8421084605244348f110aa2413a054c2411d2207c485f832b197a0e340058211002a004c008801f133622ec0188e1b0bfa0d1c22984510cde0b94054434783e242fc005899b0b1a0904748832b197a0e3410885fd0b4e00540098011003e230c018810e8657105c615840d17b90ca649f831f0fb507c60f8801500260044615840d16ba20745e5894085030b2c14041f18c4e18cc0f8909c863f004c00a8011008210344c38673007d0c761208e91002600540088041081a1b0c36686bd127d0c2e1b3836906720cdc94c42418616002c4cd8241105e2fcc6c08d04861742fc185909d0c66004c00a80110482) (q (ReplayFast.packedGroup 6 0xb263a283f7040e3cdc54a40998eea370a014c02901324a1c50e41c5876210542e7810d1bb203942e28de50ad2071432d42b38c4e16fc53842018c9e3a9a091c639205219a204cc02913fa080417283a3005227f410082e50566184450b87f90e921d0436386711c2624544c680990b4e169406a848902450ace1728611059227a406b85a7243e0aca164c23f0c220e9c8578bd50d861bc437b8c7f05922842172c611122a26344aa8cb714321fe463f87470e920cac11a8a17142a002c5108e2924b644cc160d24d1039088e0c085aa8403274c1d089d3005208043088915131a255411a8223142908d613d836084471fd43f2800b1071080601486110dbe24544c680990b4e36a42d280d509121fe43a087490247217c469811d0c221fd411a81d72001026608e87f50c2224544c689550faa16342718e13142a1d240058a211c5208d40eb9133249a2d9c40d402993fa287c3ee87e1143a27a4014809913a6466436f839b034a36a4936839b0dbe088c48a898d12aa072c244812301ae080434786770b3a3cda100c4830912088c0d28915131a25541008f311eb1080616382c1069a117c10041238736048c1a883531eb21f5c1638f7c83970e6c36f8e0d0d2244746f782c71e65026650d8a1f2422287c3ee8a1d0fc227a41cb8a1f0fba093c3f089e9122a26344aa80990396284c17283ad13762d1c2448b1485cb397c0748bd306ed072e40a87e113d2072c24485a51e8a17ec2fe89bb142a0eb40868f3906f245148ea41cb849e24544c6895514222d1c4dd80f9875a02ae2e681ca8133287450d89e90faa1f6488a8e1b013206946058c3b0d8e28444dd82b5142d026688a85910fb2093c4f48915131a255410381ff11f2396c6fc88ab10ba183c2d5834b216e026479c84171ed6116a014ca1f0fba28743f089e913fa24544c689550dae00a407c80ab0faa1f642c881a503fe37e470d88f9032e1a3207cc7e113d21f741cb8a1c8157287c3f089e924da274c05580f9066603447c340f9931a287c3f089e924da24546d480ab040e21744aa8f6d01f206661a487da8157287c3ee8a1d0dae1f844f48915131a25540558a950d22065c241822303322a82111c33301a20d420ccca1f0fc23cc44f440ab8fba287436b87e113d224544c689550fae19c41a88c3b142e03444dd823f1eda0eb40cb83751c4e2f5437b8a1080531f7450e86d70fc227a44fe8915131a2554102839b134e0c0451081a524da02ac0cc8a13005218cc72f80d1044639847d58b370152486a111c9a70736081436b8f7d18161a443a2819709060d1c43388bd05c906963ea87d9044506661cd82050dae1ec448a898d12aa49b405589bb034a2844713802f03322b52055c39b040a30ec5cf87d701563df20d2c10d0b9a39242e2849703490c064f4839b134e27f448a898d12aa002c50a858d0bfa49b47e38e3d0b4a38bc241830114260abc50b853f068d0c063148ba481cf287c3f089e9065a1f7450e839b049e0c048cc8915131a25542b689a706a2039c0c080d10b0a2a547068e270cee16767b68f59057e08022c2ca1f0fc227a412791990fba28741cd832d06a20344180856d030224544c689550e8a065c3578f6d043a3d64348456d8fc2466448f89e887bf3984347868d03fe0f7a2b5c6d71411133626685a48acb15f453043839c3a0e0a0b8c06102e1158640a87ec8a131fd428441178046045a00fc671003d154636b8b96856319e4158454f8f3a23fa2a0c16915f114fe362926482e71e2c6b841438d8a050a0b1c79d0e4901ce0b1807282d305a40394113822601ca06ec0dd00e5037e06f807282df05bc0394019803205ca00bc01702e514f61cf8f688a7712dc2e685c68a7317f49234065812e024c09c80648a6b29243148a3c8a3f311c534451584e2279a287c1d71395142e31e8fee8a133e7c90544f1871a2822275c58b163913a6018879f11fd138e3ea87f90b3a1a32264c8bd00910a1e0648f7882fb05f40c2866880cf0a1c03387df13ea0fec0728aef1489019e16d83410992298c4d2896d125a1f745308b5f148a019c90780f107322822264c00b148a20bc5308601171a0b6a20ac3b10b9e379453a84151686132220ac5cf14ea130c6f281c50829132686685bf0eb90be63798470850f1f745304081850e0a0c47d82f9064e020403a872b1a4a14d2262c1d50cd909c621289fa831309c4500410781ca1bd408385a31676002c03380e50dea131401887df0fba002c6b281490311131600584c5098e019c3ee800b1cfa356494191268313083c0c441078ec6041a263c5cf021633ca083c0e501e2002c033810688e311c459a44c58fba1f7c00580670b75041e083820f103512be26086b6833303440cc44a9a36222d44f344a5939628344fc8fd5143d128e3d187a5006112764e18a4121ce27c224dca1513763f1c4f444918b1a27ba240c41f142911fe59b89d6818f031c039447794420cbc4fd44718b961bcc25d8ec908d715b4168445186321ec44f586e717e110c62a88293114e22c404286431951104e39c89dc88231e64810416b801e394c0b58352881f106c20e83e9211110364f68d9f0c66102600589fa864b0c943e94407882e4042070c0e100e5100e2b6813883eb15a40e1803080371bc4195823f00360df407486bd0d72125c19481150376) (ReplayFast.packedGroup 6 0x10c31681ea893f0e1408a837d047e104c1bb837f1646067c1efc5d7214a1fdc298849e870b136c3fa84c3070a0044222843b07be20e21c2c41705f61fd41708247088610e40f786b91aa61bc43fa80e7214a175c59187f70a620e1412043df8fbe0e641ef844e89cb189c3fa80110caa20740f744db85f6136c87685c9011a105c3fa86c11d6e361c87881eb160607ba26dc7f51aa60bec29480e70826034c1ad84e503de136c2e48eb7179114a6378823f0d75139606982fb0fea104c07384db0b923adc3138487194e02a46ee881d03d610a43008e290481136e074810d1bd2033a180c0a904810bee3fa8d530f2607bc194830103e204543b18cf903d62bfc35a82fa86031fd46a98793060207ba069cd53027a034c151c7950639034e09e80d30fea354c25a86ef0d6e1e4c0f782a303e20c063b18bf681a7354c09e86ef0602034c1948c4d0061034e0698d530dde300421d854081a7067c15181f10fea034c07384131aa6136c0f787931add136e2eb85310fee1fd41068d69083e1914852849f88b60c3c1204301892e04f415181f10fea34340f5800b175607ba17dcc9306f90a8e6a986ef09763004151811506010a8e25d8e49019e1724313861481a7034c86981f081a7354c24f87930fea07bc3b1872f05f6067c15183a7089e0eb40678b8d0a62206c40c8417084e1914421824101d2034a24fc6bf1aa50bee15183af047e3d94018832920ea20e409c9034854708fc7b286ef19de2c240e0803106520bec2c382a309ca1f4a243c64f0c9600c21efc3df090d126e39c8a4c890f2cbc3fa8e9f020e07aa242c60704690f7e4198d5286030ca4257811285ef13042618115106e044a0b2c33702c90a761d6829c85d717142e0810b05d50a760868b0884ef18cc6538ddd04f638a413b427b8fea40f213bc0a91946090639c8749042d0846323909a83e31ce451b413d8e7228a2073c13d01ce278a09ec41301cf0e841c982db1ff1033e39c89c4803300640dd8016803348340dd80188197199c334852b019502265a78781201d01865ea837480530e6450e8915131a25540448a110052039c3f089e90dba122402385a51e8a16a40688061027a25544c68915011228441cc8a1d0052039c3f089e90dba122402385a51e8a16a406880610fea081c3118c0b0d2a28643388745058e285c50d81cb123e033a09ec85d1eda0664348406180c214c429483df1c1a2282023c4890dba1f543488b95040a081c0ff8df910aa2174298852b0b56136c06b804681cf039c1cc87e281cf482c1cc8a1d0112284436e8a1f090a12240148915131a25542d288110b561ff43ec858d0b1e16443a480c91bfa0f9450a886103ee00b4005884906b2274c51081df06fe0e9c7c789fc80530224508802913d21f8450f84890c36481a014c399143a02245088489005203641c3832d20d216aa06ac781093d033e4e9832b13f902260678089142e1bbc50d86f713a60e6406a83410fc61fd4073802881ab033c0448a170dde0842044c399019e1a5c0448a15027a27a43f080d4827b07c44e9813d04f6288209ec0cf0dfa0e6434b8089142a3ba409e8a1e83e307c41ad80288403190c7e841f1819e0e6450e839b0d8627f41a08bdf1562089412791991d65033e0f88a13019e285c1008a2100162854314813d04ed08065b0802883e3033c50b827b00520d6c10781f11442132c10085cd137609043f08b23053909061cc8a1d06b624544c6895513d22f7c8e18b4684030e6450e80cf142e09ec5108029177228648558a1506b6083c0f88b310ec61e043b68a1b053a1f843a689e917be1c9c8218f1710ee470c4a9821b01d2274c12085c305ee080214ec399143a24544c68955143e246c8528d2b05c909ee0058a15027a03520f8c399071a287206ac02901aa163450f8601122a26344aa827b0b4d04f6014835b0732287448a898d12aa1fd43f089e917be0e1c33886c70b1a17f42d285a71c5e371c24580d91f4e31047b388651eb237bc453822b0452417a06ac5fd0b1a24544c689550b4e035c06a89e90fc2169450f8da909061fe409e8ba30e922182067c1f1019e286c23585cd053a288400590f5142a28642fe8c6f0602126a235cb35097611ac542429d819e07c459a84bb0d7a086c3b185cd00520e6450e89bb07222064313809101d2121c108c9e90fc20a72067c1f1005212ec35e821b166a1d8c1cc8a1d122a26344aa8f81056a08445b98329137628840cf83911036206421a8627019e18b44368091142a03a4407836708ca2e8a0f8c1f100510d7e3438f8283e3284c88a835f143e0d6c3f08bdf13d232640f8800b1b6a285435b8585892e34320f8c399143a0e341ad8a21041e07c45de435f94260d7c0058c4f14410d7e84c8915131a255450a860706c23e2c87d8f4f046a03341af44e38c0e38621a5c39f008a0c640eb812d16b6258c614834b0fee26ba1ccc4e3144224544c689550fba0b6c0148399143d138e41787df13d220cc271427784ee287a2b6c7d70d3e0d9a271ca1b1516287a0d2c1ff034a3cc222fd0371b4d033e31b862b019e28821a9c55905d221a21a3c6d90e8a080c71343018fc2287a13bc9150b1a17f42d387fd030216943fc852f131a0b1c42e88890bbe02c40ab81a10cd1020e2c685df0bba09dc0ab80830a0d0b967eb925b154d))))) (q (q (q (ReplayFast.packedGroup 6 0x1a407487f50daa089409083630fae2bd43544121882e09c44168763227a04644f940698daa08941b48367082e09c43eb81a31a0630e2021c9e7024204a4090806913f2010c09ed21f15dd010e4db82db13ee048403489f913ce4aa406189ed034604f40748042827b04f44f987cf21ed04f668f89cf027a2ae401884c30b9104f63b187930279010e4fc80c313da068c0218d1f0f3a43dc55c841700620da410d83d88347189c14d404393ee27e40218d04827b27d418c86e5212901a609089b713ce01a406189ec80d31fd409085db05b627dc4db89e72552273c4c2890d129a04f44fa83190dca068c0eb90110846108420c896303d601a40f781810c0612442d341ef935e3b4c4838cb280d312ec37280690586086c4c3891713e507ae4db81d713ea261448689eb08a20eac48386030695068e090812913cd04f609089e7106204a685589fa82430b6c4f392a9139e27bc09489e7136e03cc00589fb01ce1d8c28a8985121a25345e0812106d21f5c3ec833904360bcc58e8ce70b6e29e44348497108a1aec2338f1d0d8627ac8c889f506321a347dd81968253273c16d89ef001627ec4f689e72552039c3b185150d2e26dc4c2894d02521c2409e89eb008a40440eb8e2b02563a2418780ef170d04f6738901113e904a64f6876313ee27bc00589fb0d2e279c95489cf130a24344a689f31cf21dfc3be8e7113d60114374881d1cee45cc7ed8853118a075c6f6812d08ba15e427740e7902a145440d40d594c23f7c52d40d38ee24862067c6f5167501fe3fa80e700230b0413d807f0252332c0fe80111f8a1fd48ac80d503de002c0f58b69090901fe3a3807900f601f412040118fea03540f7800b03d6180413d8b690e8e0b0400882f70c5e18ac120807b00fe08d2008c7f501aa07bc00581eb0c02004421e85d680231fd406a81ef001607ac3008b8d089e0b0406783b3058e034c09e804d036e354c37e812919962da43a386cf087e068c00881f10b0212dc27c42f78fea03540f7800b03d618043fe85d707ca0f740a48f10858f0b0416380ce85831fd406a81ef001607ac3008c250c5e0b02163c7f501aa07bc00581eb0c02354c069813d0dfa01342e6811b03e10b063fa80d503de002c0f5860104f6034c5b487471aa61ec41d181d7184a18ac120807b0cde30a4779427b8fea03540f7800b07fe3e340f540d583fa421c3a3808b213e0bda069c0d30fea03540f742778fee1692069c7f5001607ac09480d31ff21b740fe8ccb16d21d1c30081a303e21ff48ac825b07fe08d43fa80d31ff204a436e860103fa332c3a383a303ae31c461285750c4e18bc267824104d71aa417986a281ab04a466581fd0fea034c7fc86dd22b22da43a380d5210e09ec3fe82c707fe090403c84290581068e31486010ffa0b1c0d142218caa0eda0d1c5930b6a05f4334825b0fb6177c0d180b910ba0f1487441fd8252126a0bbc5930fb504a63fa804301cf3fe4069c7df09d9010e3fa80d303fa0e343a380e7008604a40f786c916c234ac5ae90a510362c8c0f8862704820b8417980112126130c650412981ce0efc3fa8747001607ac30087fd04b60b1c1ff812903e218a42c990470cd2177c439817682531fd400580d303fa07ac30087fd07fe039c6a9804306520e343a3872f0252189c315862f105a090420b822103ae1184337830d061e15c43e986f1082508863a387f5001607ac094862f01a607f430087fd07fe18ac120807f1aa6039c021832907ca189c76688e7098620b420b825b0d6e1bc42098221212621cc11a412981ce1fd400581eb0c02034c0fe87fd07fe0f946a9804306520e343a386670cd215c40e78453025200442728545098615bc12086b709fa1bc42ee84130fb23fea094c74705c2134c12081490a8e1782073c7f501a607f41c685d701ce180413540438fea034c0fe82fb03e204a4067810b012a354c18081ef04ee2d740f5862715fe130402141298fea034c0fe82fb03e2067c1c687471aa631ac0eb8129060207bc3648b2b214a118440d82e904810c063c98ab885f71fd45b081ef001607ac30086290b26175c3fe85df08820f947e742778c5a18046538e2904ed039e3fa80d303fa04a419a842f0d2e3e5407342778e8e34ac18040e7964620743a38d530f6218e412080550e72039a094c7391431039e4b48fe481a704a40f887f501ce07bc13b80d285ef4264120420d8c0e3022073c12903e20bec6a987f5001607ac1068417088a110c21e80310a8a039c2c2852881cf164c3fa841301ce0f7c31f85b50bae068c3fb845c841b083431387f5001607ac09481f10c0230945c680cf089e0ea41bb80e9208d083617d882c82530bec3fa8385025207bc416835b21822f22094c4db09820e14094811506fa08fc20986b30eba0ddc24f849705f6034c3f5811506fa086c1bb837f1aa61cbc3fa8ff905ee033c113844f07f6107c2a0820c85ef1ba40228265167a1362094c49f070a136c261849701a6354c3fa8dbb00620df41ba82e101d20bdc086837f0d861bb437880cf1ff2104c022812909b204ac74d852b161a167224fc38509b6130c24b80d31aa61fd424f8dbb00620df41ba82e101d20bdc086837f0d861bb437880cf1ff2104c022812909b22c8c40e812b0a5645cc2cec17b0481127e26d84c109861fd440e8627093e) (q (ReplayFast.packedGroup 6 0x1f7c16d87dd1b5606fc06380c9037a33441204073892e016437186f5076a01ec35c8239107601cc25790ad0b9e131c08585c3037e06e4063814501ba09bc6b8836b1a4901ce3ee8191250e01ca04eca8b149228341768a3c80f71e2c41d407984f6066c5de4073a37e158202cc6e30dea1e7435b849700e620bc02c82db0732002c6328a3d0a6a3b3a02cc0790dea1e741da883300ce20bc371807300160b6c3ef87e900b201ec5178a3d1492159464d407b801604bc3a0890080b301342748059036e254c3ad40798dea1e7441786e3019e1ae4039821b00f201ec51e8a0d1a4602063ef89f880f701e437a879d019e1ae410d86e300e6002c03d8a331406348c3ef89ee80f701e437a879d019e1b8c039807b03120a6a03dc07907161bd437180730c02030c0e3862721ee20cc20b8a391916288c27484411d520e6203cc6f50f3a1adc24b86e300e6002c4df8d0d138101ce3ce82210fd2068a02cc04d0101015602a89a900b203944cc85fd0fba0b6c5c689ac80b301544d4821713021f7c4c280f1131201644d683fb0702492a02cc3df00ab0154363899d0dba2644055809d013e0dbc4ca84bb1b6e189c2e085c90b9a104a02ac07b00e6269405189b100b2105c02a87930141015603c80ab24960f9402a824d07b5028e03c821b00aa26240558cd71319028603c8217130208f405580a1013e323403c882d21e20f6203ec6cd0eca1ee203cc26500f2267410b898115c20f6203cc07b051a26c403c83c5089d01ee02a89890156109419f4079934a1b34039c055131202840518059082e10944d887bd0ec620b43138db680b302ac19f405780e601da02ac055130a02ac10b89810142027404f8db7061a265423084171e723f9c4be405580aa02ac050809f014619b42308417044e265464d825a80ab0994265897d0156085c4c0809d00fa01ec03c8059013e015402b812d025603340748b3314fe1b1c11d83d9932a0dbe6db830d8c52096e319828c847701e403d805700fa015402c8217130203a45998a7f06820d6c49e88fd0b5a040c57b8881110a086c43f8e6111462cfc255800708ce082434840ab815626c4005830d134a20c4097825a8157027c05180ab132a18cc33640ab872e26141c68989074625f41bf8217130201f403d807900b2015402b809b047e29fc11d86d30156264211dc07900f6015c03e805500b2085c4c0838d13120e8c4be8397130a026c11f8a7f06fe2dd411d821b044e105c40a809f01462fb44d08b030cda096c4cc86270bf60dbc8b585f2861b096c18685fd05190c3604f80a30cda0e344c483a312fa085c4c0830d0c661b344ca829d13390c361868ef8878b180412d430d8ec6085c4c0809d01461db44ce823f0d822cec24b86f709b22642132c9910dba3ac210bc30d13520e8403c807b00ae01f402a8059042e29fc18689a90daa028404e809f04ca086c1128989078a25f42308417080d0f16050809f08c201e403d805700fa015402c821714fe028404e830d13521b541e289ad04ca08944c4821b082e0f644c283a906e9101e292812a878b101c18683c51351113e41889ac882703a48d344078fc226121ecc3fb24950c363ee840705b5085e10b8985061a26a41cd83c5840a1b7c71f430d861a1f744d6430d8826085e02b805900f201ec03e8055061a1f844d68b9b042d0ede03f87f8861b113c4d483d9135a028405186df061a028422789a90742027436f83b70789113e3ef844e880f101c4d6444f87b226b4209c985080f028404f83fb0726118a1ecc3d907bf1f744d443d987b2269436d8ef687b320d44d486df07420edc050809d078b099410d8f14876f1b0c1db89a91dee1b0c05080a3135a0f14377830c878b1b0c7588990876f1b0c16d86ed0de61f744d28991135a1d042448e0c81e703cc36b8a62843f3b9c10f8b3f0aae12aa1d5d0010cd10e161c2860d0c1621921c2c7fd0ff20ffc3a3886486d319d43ed4357804a21444308685111e21243ed859902b10d2e4b8893114f50c3678489a486171ba426b421384260d62180ce2f0b4a49b47ac42fb81e2039217bc5770c56199a17ac4690a0d0bce317853885bf19dc7ce42c78ed21542160c67310ca2184453884908d229cc38d876b052509ee40c881b0a16074a138cc1908f6199c69c8ece832309c430b819084e320d453482df0fbe3122120cf29073107f60eb839f025507c6393872b0ace14720f4c1e91c0507be6eb88ff0fd61114688882c83d707a485741a38d6e130c2e1882d03820d5a0b0c58d1b8d04a68878a5282431bd4371878b16e6121c0b08030823f120c34840f38fca35e4363804114a903be37b8b8481d708044348fdb0c8101ae314811f208d01a658385c88087279c03589ef025201ac4f7806913f2273c16d89f7008627c44db89e7255203ac3b189cf0bfa30943138831105a101c4fa40eb8daa279c11289b7130a24344a68c390d5634043eb867b0ada0d8c0758421108a262c073c5fd184901ae02189f105b627dc4f392a9139e002c4fd85150daa279c11289b723861f5c5ae86a906d2189c24b80e901e617244f64069939e0b6c4fb804313e21b544f38225136e4aa44c2890d129a01a44f7800b13f614540738ca500d6421c8528b9306d203bc17a4069844a2614486806913da03cc2c985b718d20c2a034c1a313ee) (ReplayFast.packedGroup 6 0xb6400584a508e21f7c2e889f903de07a402c8a0d23020cb42358177147907be16c87df1066135c957879d03de002c3ce86b90d6e12e425a83d7048b0bfc12244718fbe272c4fc84d705b2002c238812f174228f226bc2d90de62102269c43d1af507f602281fc85b3002c09782d8899f063400c428581a20364209412d808a049c142812c898f479c120439d938228541ce8bb0897b12f455544af8dfa160c27d4105875a04141bc42d3813a22ba142c88301890a0e14182d3050905166c4814b027206e40a244a9831a0f5215cc4890571129616d87dd093f292404bc12f1719024e04b8093027112760628aed045d04b60eb839f03fa4234096449b918e01ea248c0970f320c921b8c43d0f8a2ce2063c371018d00ee221803a890f2dcc1948dd70061121669489fa87bf0f7c2314479839e0e22239c939124a1ddc4944453903e0dda228ca3b241218a40058a46889f07540e791c500f5113665685b688930484062413f827e223a21bc1cf01fd10c64f6859313dd104e06e807a870b02dc03d43578d3239cc348405580aa0e1200fc01f00aa0d5a1a5c05506950c0600f805506010b0602a801f0581011e00f8055008d103e00f80550909032e00f8055019503ae00f805501d5034e00f805501a5072e02a81ca86a7015400f835285cb015400f82e4846b007c02a8234880f007c02a843082e301540b843df803e103a0cbc055032d0f6600f805524ed05ae02a801f02d5045e00f8055022d0f1602a801f0f11051e00f8055028d0ed600f80551eb10e6e02a8eac821f015400f810e801b007c02a800c871f01544bd438b80aa37ba1c4c01f00aa391a152c01f05490e0e02a801f1f4d0e0602a801f18810dbe00f8055168d0cfe02a801f24990c9e02a801f1fc90c7e00f80551b7d0c3600f8f6c8617007c02a8fda860b01547c942ed803e01546ae42eb80aa26ba168c055003e26aa15dc055003e204a146c01f1be909ee00f8ba284cb015400f8f5e84c7007c7b5402d803e0154016425b803e015447c406f80aa007c0374251803e243a015c055003e00aa126c0551315090602a8b4a847b0154797423b803e396a11cc01f1bf1085e02a8e00841b015400f83828417015400f8df2838f007c02a8e30837b015400f8e32836b007c02a8b20834f015400f8dc08347007c7694195803e01546d6415f803e015474c4141803e213a004c01f001104fe00f884c8257007c4224121803e212206ec01f1541033e00f805514f1031600f805510d902de02a801f10d102ae00f805510a5028e00f805510c5021600f80550109027e02a8850813b0154432406380aa018a04ac05510c1021e02a885e80f7015442e406980aa29f201cc5090ff100de79d918103b21a4201ac0df07760502019c055003e0cd45468d51085e37247ca84370ab236b404280bb016e229c3ed8ceb07a20aec38840118022341200fc08712e2007c4a283a300f5007e0198949012a25e40438971003e259401b8035060a0a744a88425212500ce04389710dbe0c140438971074200cc77d894c806702544bc806912aa00cc01b801f12ca021c4b880391846107c4b6881b0ec639c44ac8489061501a604e8951006602544bc803500d2089c0624069803e259401b8033082e10e421d80311846130c4b6832921da01a204ec037012a25e401a8bce812b021c4b8809f129202544a8838f0146253404e800b12c2163401b80330dbe098c2d2868b0fc21fe44ba4095813e252404a895d0156256400f8965006600d472480c583fa2512055c09d0016334c4b040a3813e252404a895d010e25c400f896507360abc0d3409f803e259404a895d013e434c4a8808712e202844a2839100f5028637b84bb0b9a0baa04fc09d001625842c68ab312b1027600585fd12c102562d68304810f1f744ba87df200e253203dc033006a2e7200fc01f12e200dc01c8d06803f01ec4bc808712da3cac00f408785b620d4803897480f7002c417883312c225d400a896c803f1f744ba401d88820f6c15083dd02be01dc03c8d37003a201c2208cf702d2057c3a987250f1a1d8c0da81bb21ee002c04980950fc229ac689801f0a8611e42c48b77092e137c2708135027e2d0424e401f94d61484232800b08f611cc2468d8b026a16a42d2818321ae015401183051e86007c3388691058a077c430884901a210341c4401d88820f741ed807919ee05a40af87530e4a34dc417878d054201dc0dd800b0126025452f8a47100e01ec239848d1b1628b400e8a3a80f716342a184790b122ddc24b8cc7147501e615482a102d2057c288807680e70c7c51e40518fba016407886e30dea01cc70286b700ce1e7c018807905a2173c05080510c9e30f44b540798dea01cc35b876301e2016403c819080e71f7402c80f10fbe0b6c0c886f500e601ec04e8f150436027c0cd844d010e28044dc8a0301ae083204ec19100ce027c0cd809c813f0e641078c65141a272c5d68a3c80f701cc37184c1098600c403d805181e201643ee87df00ce1bd4238805109520b6c37180a10336027c66884a5243e08e4105834d064e4ad2050c12f18be094204fce570952066c8f98cd1094a487c06380c9069d01ee371803101e21f7402c86f50f163c5411c8e5700f6066c327812123e6112463b81950c4901ee3ee8e570f161f7c2548251018a))) (q (ReplayFast.packedGroup 6 0x248420b843d14060cb478b9005036e08ac14a853100f619c4178c2390fb50a5621f84411336151421e8a0312421d0c04380cf0362073c5db87b70cd5098e1998120812f1fd404b4261814228920e1ca430cf2292c31b8a430eee206c708871d133e44f4178846d0a0a2264126418d886a42120a6cf3520420a9c1104017831a005a082c105029a127c4f7414d829a285421e826300b204145198627025e307c61280e9228227020a6c3af020b098c02c8093052a04141be81c303ea41ac3604105820a098c3138921047e27640a68261075227040eb83071062291418c901107be19b2183c14d04c20ea44e081d7068208fc4ec821b094a291c08287f504c6189c4908831148a1b9418c853d1d72118c5df817d05d5098611f89d904361294523810513de20c452286e506320814130414d852a098c02c8a330c4e053214ac82904c5041613184a5148e0c1c4ec823f07460a544e0803b105615a41bc8c0302090c1e25283a1148d098e1838a150762007c13143b1860e28541d7ca49025e2c421cec0c905c90de687084bf0d810c1e2528d1f087a40843d3879300620c1c1be81bb1672202441f4307894a291c8108793148a10f487b8a430ec608fc4ec86e5060d0b963f08a48836706bc0d942e391c616a2163cc091ca616a4296848300f604841998e1a852b1294523838d07420e5c50189d9215e27ba134c4cf07c5098e3f089ee83e3490c0f84079865a3e5202bc2a7054201e4018850d19f6015a0f4c49b0a0903262528a4701920e844ec40c983d20dfc2528a4701921b0c3638a4104c6280c85782691665098e252838d148d03263fa812f03d224847a787f90e821d1c3fe837f07ca0ffc22b80c900c6122446a83aa819316942d580c9235237f2116c67101120b920f4c4a5148e0e5c4f741a18846033a0bdcbc3066e0d8a0afc3b50d19056626783da803f0cbc1f38263077e05642408a4b0832280c0f4841b083a105c2528a47072e0d3c5da8921003e115418c831702f62764313815f105a28cc3b181a10afa068c51280f9073906863dc866f0d0a167c3ed401f87ce098c1df81590902292c0f48417094a291c1cb8463003e189c3308663231220b20bdc455062e068200fc159083610742528a47072e0cbc1f3834f176a098c49081ff040e06840bd845503461efc0cb87430d0a21c43ed8731052a02d400f41a192423b5c116415987ce1294523839708ba0cbc1a7817b04c6116c5e28bb512420f2c61781e1034202c41718ad902b2223c04f80a30ae60b1a131c3e7077e1294523839704c6292c240820d98fa08346b44263948a31944188a4883d31ec4252808f148d057e2d68627142a0f9c2528a47072e364470f863103d2291413184170836057c416876306f2118c3308663011e3eb21bcca1508361294523839707ce07a45228e1f062e11547628a45094a291c49081a3010e19bc298808f0f71098e2528a47072e0cbc1f3834f176a13545e2845b0626098c0588c2e84c7028c447832f124205640e381e1079107a650a8c65149207a4418826286e722a418d4263894a291c1cb8a15065e0f9c1a78a4b0902191c22d845d185e05ec13180b11d2907a650a8c65149235a44188a4a829710f43cc8403029606fc0f443478e620b0e4188a4484ef2484162807b0d1608e482d41199f96129452383ff071a0b0c3fa892100f6219c13b87d90b16164411c81df06c60d9c7c784170846292c07f8611076e3094313811884ef2e6434582768623120c343827b0fb506ce0d98c1e861316a40c180da85f312ec2e4426986e62f52116c1a30cd9084623e868c83d30b3c845837c838b12ec57541b7845a10841b140ad884602b422e419b844a424a083c4ff0c0a177207bc6c71fc62f1c56940f18242232a072cb0b01ed029e05783648103141c6f04073910218ac31780cf01fe3c7a02cd0c10441014e053803080a302c40bc8156805f19a40eb840e800301640288a6900a600bc00080f1062100be028802f00b2189c764912680a7014401782f9237d0006017805300b229a402887df13f21a5c0408a3d0002287c0cd80730949020602989cb00b229a40288415062101ce2658a87015208445ae8e7f028d014e3ef89f903d2129409783c280a301645348051147a014c4fc827d166e03a420b8b130a3d014e0288a3d01ca0164134812f094a16345348c3116ba283413e8b3707624122028c0e500b209a409784a50b1a29a40408b9f16ba272c0e28a0c807f05a41ee40378916181460c402f8fbe27e4028846b076200fc0298fbf005e00dc2e7810d1bb229d46f28379036e366a01bc037020e28bc02c8a69147a01cc6168ecf14a6125c184402f945e278c37081d9126a29844d3869116320d1c33b8285072600ba01fc05101e2294c235810700a228bc02c8269185a071451e40378fbe28bc01f89e30dc2296c7df8036807f01440788051075e016408384a5145e29a4529917b007e28f423585cf021a3794313845288d71f7c4fc8107094a16340ec8f4513950bee0978cd2820f014417d89e30fbe066c915839880a32834235847113c61f7c4fc8051065a041c8c08ad1094911c602c8a69141a11c40cd90ab094911c616d896f073111ae506808101ca12942c68f2114a50f5e185807a83df2c3405b8dfa83d30164534819b220a0e6202cc84109ae) (q (ReplayFast.packedGroup 6 0xe5c49080f10206135440d807b0d42082c81b822f20e20cb48028cad01760652081c21b006a129400280031482421c045909f082e074c212849d06fa0dd41278cbe81e31b1c33883971ece03dc1038333102e1a440958467168103262528a47000629043638005006a27bc84f90870116033c449801f102a290c67e862317da3cfc0e140c7845e07940038bba8007001440a80c71b2228cc0018425084e1294523803513de427c1cb8921183e04d42758f31016e0314163888301a2035c07e40c7800a000c0e9801f142a105c01a89ef0fea129452383971242031c4e0810d1e720df44ec8e49043628940538627040a0f3c1028ed51bee12240e540c78b5a00140018425084e00d44f7909f1242075c59580cf018a220c44e80ad1c5e040a056c89d042e040c1fb8f188007001401a89ef003e285459b881d1466189c0018a03014e2704252805e814f04346f285c90982431c6ec837d0eba04ec06381691b75017e08e889d01d20242001c4a5000a00d44f7881d0c4e2cdc519900501d2024400284a5148e00d44f78397065a2f1403c8b3710362c8c26a909f124204740ca8003038d00d601a89c103ae129452383a3000a248484f805f084e1f845248b2b212e02dc0538ca71d7201ea02fc005213e00d44e0801f103a206c59180ad00be2922056c1d7094a291c1d1800512423dbc1fe846105d2029e19f89071a41017e0eb84a5148e0e8c1a087f508c211741748353057e22a445988d10802017c0c081850cde1ed4851857e814302cc05340978b4e32ac2c88194806b0d043f08a49025e00d43fe401f803e27bc04b82e480672c8c19a80330006065204bc005083e03241f68f6f103901f6113803b021a195429d4005800a27bc3f084a5148e01f44e081d70746292c4908a49025e426484b8b1118be1ff461287f9076e28545228627012e1e34031902111aa280c1d5811909121b7471d408f8faa3e1203ec00513de01f404787ff05c9023e00289ef094a291c04786dd0d8e1b7c3448a25148227640508a33015a3062047ca4b000a27bc04b808f0faa1f5c34180ad8fc204ba04bc7470e860412047ca4b00fa023c04b813501e2163c2c585910fb2047400289ef124202b422e8fe3039e113c04a83cd1106285407f8365140610f411340ad823a12945238921082e089c50180ad022e0254441812101fe0d9c115821d03be29044ec8c0b04c103c684c81d50c262924231866f0f6e0b0a04bc08f00fa047400289ef149624846d487db012e280c80e833701e2108408b80b503aa3b5430981830cde120c0958250822f1d243a2810585862922078cda908ba3f8c0ea80b5812a0ed443c8308812f12945238da9124204141d48a41012e28cc04d82270436105c01d842d08ba116c7f18545039e07541748384812f041452084a5148e36a44908ae5012e02d420b837706ea03a410d8c1f085a189c68140b588b63f8c7da807b016e0964174842c812f073c0d9845c811f00141ce89ee80fb00144f782e5006b0474490861107fa0ffc3fc8747012a21e401a85a50eae16aa01ac9ef023a317c3fc807d13b20ecc1fe892107fe1d1c03188d5012a21e403d8a450fea11ec2448483144a0eac02686fd0392023c0ee800301b604dc2e68035096613da047c7f90e8e08e47c581170b4d01f61fe892107fe1d1c03188d5012a21642528a4701921b7c03e81fb04ed01f671e83ab0042116413340059496025c5248005148204145018831094a291c0478a4512420cb41cb8e1b059202d40d2807d0472065a05ac3971c361b5c16481a500fa1f542c8815e80fb06943ed8da9060219d41af82850b51001604b8a491496067c1a384a5148e2484002833301e20b0a002c4a5148e0e5c4908831148a1b346e3876500fa03c42bd8577000a02d41a78d6304f20fe40f440f18cf21b343b2807d0af615dc6b1871518ae2a94236850503ca03c20cfc09714921294523801f142a0e5c5258921033e20c452286cd1cda06bc20b843d09aa280c19690051e2e2f141c086cd017603d43ed81a30d3a1ee20d7ca4b094a291c04b8a49148620c452286cd033e0a540d783f90ce21a3c1a287db0b220e020d7c2c5094a291c00f8a151062291436683971cda248417887d906620ccc1968a03204205343138a330b6616d412081cf035e1172178c4a5148e0e5c4188a450d9a0d3c17880d107010bc600f8a1502ea1d4c1bc42c5803e285400e84a2852b025c4048a48833f025c5248a4b05861294523801f142a0e5c49086cd052a067c20b843f088210f426a845b08ba3f8c4cd8a0306261ecc0e785451a02071a0cfc295094a291c1cb86cd1486292449083af07621d8c251819f058a1f5c1988333065a48fc35286a31406086c1208cc114650b162528a47003e28545248ff10a420e5c490834d058a386c03d867103fe0bc21d8ca4914860a541d783b1105a0a542528a47072e0d34162834f003e28545248ff10a42290c4908627078628cc2ca8e8d1dae02540ff81208787007c50a840b04420a9c78d43b1894a291c00f8a15072e1b343eb87d906620ccc196923f1406408431383b1182608821d8c921146616cc7d181cf04810ebe39783ae852b1cbc5218a49003e28541f2829506f10ebe00f8a1506f333dc1ee83db003a015c183c4a30e490a561fc83f7094a291c1cb801f142a) (ReplayFast.packedGroup 6 0x43401480731622037c49a89cb07d216342d285a7019a0ed2039c00113c227241cf807281bf477c588850f08b9026e110882d011b0234223403f80021c14110882d082e002c27385c1011a03a42e681db006204bc310856f0a2e044c90680c1088e026c01f8a5313c6066c506403f8a2e143401f409b8002145c2868a65007f1ff41f2814a802f013c3c6800b0136200c036801715720884856811920420b5c4c34017809e058c27e8831014a1e3404d804f02c600fc780898700da200c07286f10492408410d86c3077e13f4418800b0006045c49a8a3d0a6a28bc4f18593074217742f28933002e377c30181a91d0e04140ab403f8002013c04d806d0f1a200c0b1883100160c7426886ef1ade153c25a83b908ea349401f882d06d62a8c29981a303ea06e4137826d095e175406f8d0e822f013c3c6809b1006062c03681631062002c07286f11e02261c1248b3907ca04bc3fe40e581ca1ada04dc04f02c613f43c687271062002c001809b13060bfc0f980751a4a3814378824901c604bc08b81390a6904f6005813d0005038e11090271059026e41884d105b2002c032c12f162200a2027c00b0ea2019404d87c7009e3c544c18ac681371cbc418800b0006026c0718d0500cd0536721802c81c70004005800310621cbc032809b1a6a06fc0a68d0502ea287c51e853514a63d0c2c986c70ce22b4c3ed81f7065e0cf48238e43232646144fc80e9005a0ea407189e31a1e064c1ac414d9a0a287c51e859302b1026e03287510e9e1cbc418878d029a002c001809b1a0a05ee50f858d02b1026e038810d0016089c04d882913061cb469285c8829b000469a81751062002c00187b1029a05ec49a8a6514a6143c4e583a301ee04bc17d8c250cde41c4315800482f7002c001872f1a0905363c68417105a189c03288310016000c0a68a1f053626ea0a6c0010f1a105c416822105c2189c418872f1a6a05d40058003083a053449a8a6514a6143c4e586c70ce20e8c6128ad30bfe19b45df807b0c3202da0a6c00b1a0a000a039c00114ca287475489c880cb1cbc418800b039601943e3878d1a6a053455c81c302ea1d3c397883100161ec450680730232294a039c38d126a16b41df800b000619c4363868f1e8601cc4fc8f2d037620b420b817b178e060c19c83b483071f6c1408ab10b3603747b84073871a1b1c7a186710d1e0cb47be81ff040e1f6c14081b70b360a34095888d115a025418d85ff20e2148c5db807302ae1782032c1c31a6a05d439788310016000c0e98065039624d451e8535141a294c7a18593071a19c4363844d15a61f6c25381e306720374823918506ba03dc03d406583a61cbc418878d0016000c810862703ca072c418872f03861e3481084d300ca07a43e487c70ea21d3c69a8a531e8619c48ad847b030613d4026806683d310f40fa856906fa0ddc018824b075a34dc678806683cb349c6828a3c83a71e3400587c70d6e125c3978831000607240e5c12f0ff107266868a3c8387000439788310016000c0dfcd0514c9046608c8b73006106ee11088291a2d0536810814d095208820d9c0050ccd056652986fb1419052e0ce81f082732c446d041178016000c097858d0bb9024e55c8803054e00c41108092814b000400580031476164c2288a651b1a1772049c5170ac60eec2e440198002002c6c687fc8023000441f8011001601c409780190f3640843138093021a04e200cc43d0016006408b80a507520d5459c837103760884208803080e300043f140178016000c31382211b3228f2008c43d06fa00443ae824716fe05240c287932042189c0cf4011800210f41bb837d0436002c001807103e6342c11b83e3002e0d540df90210ec600445ab4071829610f41be824b00e206120a5c001087a0ddc1be82ff07b60d543f14139876e461a00ccb7f00320562038c43d06ee0e9c1be8237038609b413981b3059e08840a580710271070e7a68d31104106ce21e837d047e002c0019021032206be03f8d048323064452941a385aa1f4a008cccb1f8a1a940088a5280e3157c3e9401996fe0ab40388018833f002c001812f1e21005e1ed801707c50646000876314ca316c1be418b8e4e015c3924185800220fa0c1c00114ca447c7968b391e6a05340c582a70426092c1d4837082d302ac477415f854e10e419040679396002c001853501cd00060af82db00ce1f74545800082bf20d494380008027004c515413b8016000a09bc1d508f104d60748b0882330a9c036804f0fe1045e0f982691a150416444807a82070e6450e40c98322299a05dc3971f2d00d63b58cc4803f199c262903700f50016043905c8007000c0028815094a20e2001c4a5148e00d44f78397003e001484f80031482022c84380cf112619c406487090176040c19881ff03da3d9c14b4103800a1294523803513de02ec490909f0006290484386711a0e1b1c04580cf02061f6c199812b08ce0b8a081c921047502ee0648709094a291c0018a410d8e001401a89ef213e421c04580c511061fd449080bb103a2d7440c8c450d420414081849d1466099474741058d8e19c41cb8331001e07fc5e18f671dae1a44297838a81771294523800314821b1c01a89ef072e06940028633102a36442528a47000629043638671006a27bc84f90870116031457680cf016e)))) (q (q (ReplayFast.packedGroup 6 0xa109c5ef0005082e2f9800282df05bc00141f58c3e000a0b3c167000505b60b6800283e7187400141f18c9e000a0f6c519000507ae325800283d3146c00141e58a26000a041c607010505c6338835680b7016c0b841dd800e087a087c10f069d01e61c3807883b70e5c16441d3975e026a083c58d020d072e1d28b7c83871b1c569402380460a120e0c02707690096012839a837f1bdc0f540578552015a0ddcacf01c906e627880bc81e703cc06441b38ad60302020c017008106b68b780548347431404d419f9f32026a0cdcd79019104f64a380e4826b36540764109872e002a077c04d0dee03ba005cd9502660dfc1d189b7033e27b4206819b021204d44f5804d0016480c0d18903027a31144fa41a38dee2c24077858704a9002e0cf800b086204cc4f6819b081a0dfc8de85b4826b067c4f6819b0269067e6ca8133074626dc3e78f38826b04cc1bf85ad081a067c4f885ad1b2a04cc1bf81a3026a16d20d1cd9502660dfc218800b24060f1c40e419f8b5a33a4074837b1722105c2188b370811066e2d6840d1b2a04cc10d823f1206066c4f586d3094249120cdcd95026608fc48183a3136e16b4206813d13ea066c62292028337002c0018d95074626dc026837f208e03a42fe8c09050e2dba084c133072e0e8c4db810906fe433c1bd8397026610ec24241458bf2000a09ec37f0266365409e8903033620c4901804d0dfa03e420689ed028a47fc4f982bb1d9e09c400184970bf641fc5f7419b833620c44fd419b8b9a10340cd8cfd13e5066e2e689ed081a04cc6ca86fd091e0dfc0cd82bb0006307c074874d208600c40cec43b06ed066e40a85cd081a121209ec13d002e480c0cd8d95026603e462789ec81df08fc0778283204a33ba09ec19d000627cc0cd8903026604f467f9202827b004409e419d93e60e8c4db89031b2a04cc005920309e606748ff89ec833b043407c89eb0da6346c4cf419b93f20e5c04d405f94c2311452940018002017a0c9c0011d1504ce000813283170004181418380021142048c001012105ee000834a82eb00047614041800201020afc0010531052e00082fc827300047fc412f80024902092c0012225046e0009162823300048b8411780022ca2089c00110d5041600083bc81db00044f040e5800224c2070c0011079037e0008a588183000450540bd8002297a052c0011071026e0008a6481270004516408d800228ea03ac0010bb1015600089f6809f00044e4403780022942017c00114d9006684f80a9016d005e3c68831009e005c00c8037102a08c4005812f00061ec403a802f147a294c02a80670dfa013408d4075804e306448e402f805e18ac55987fd0b4a0ffc1fe848b046a0014638403780ea002c00188151f8a2d640468a3d0a6a294c0cf89e305e6343431d80371daa3a1c1d084a700dd02367e28b59025e023451a8629005d02367e2812f0ffa0ff41ff8b5916221fe411887470ce201ec3ed88891d6a17742f181ad017901d639284fd0149019630089f880ab456c0e4403f9d0e177a00cc78d009e0194418803f0032125425e403f95720ee4018882d2006189c0a4819e80331e340278065003200fc8e5800b1062188432a882d1572200c393872503160f4c286809300ee076c070819c8033019403a8019007e093c00b88310016000c3d8808d000204cc0058003013601545af89f081372d7c4f340558016000c6828aef0016000c40a870907f60ffc1fe890d205e1d1c3638055012a23b404d833704f60e6c08f409b8d8e1f6c0db828d0456340468385570f0d02365298a0d13f219c41968ad080cb02344188017007e1ec4032800b02f6000a046c831002e00643d8800b000602343638b591a0a180457787490e8e0ffc04388d30b1a2acc8048234811b294c300927480cb002c001812f00ca01ce49a8a1f14a619c42c68ab30b4a1f6c517848309160cf419d80f901ba143c46883aa803300044188a6500e62b5c00c4075807e1e34810815f044101ce000800b106229946c69223000200fc02788310f1a002c4018ab9239601cc313882d20420ee40468a2d096e160407680750b9218842b781db0182483428680771e5a0672046c001001620c45328d8d19a6000a039c0010f1a20c4532800b1b1a01cc41683b900061ec43fe87f91e9e0ffc3a38001126215142c68ab3036501d625b85cd0b8101ce63181ba807f1e3401f8073182601cc00580030f1a20c400b803f105a189c03a808d0136089c10c409b813627e458889e8813748840008a65143e39544f1408d9062002c097407580020b84435860100ea2c443fc8915142e274c4fe8749044a341c2168557019501d6000915080e700fc027914e807f000400b878d044220b401f80730062070403a84e70e0901d63c6803f009e002c0468d2500ea14cc192408d8f1a013c39240738002005c027878d096e158c2ae87050e521f4c1658490807f1e34110882d007e01cc1dc804f0f1a1c9429b809a80e71e34110882d011a1e3441680171062002c3d8803b0a8a172409780728137156c2484073882e03a408680730136037c3fe8a1e813704940148fc516b22c441f483eb14a6278c287907103fa0014337403f80021e34110882d082e005c02788310016000c3e58705007e077440187270e4a0a7c04d803b0a1a04bc03b817509ce) (q (ReplayFast.packedGroup 6 0x4e60b381371ae605ba09bc1e90e490466392853703ca01da08bc1e5042502d60b3800280cb05bc10540618192046c40d4059a3460232029c52100a63842022c0450755014e1448ff107b5006658e8018807f019406f8053019200fc09c873d0e7602d403083411766016401b406180c204e2073c81b0efe038e84f8b23019d02d606480df00c21f640728429084e02c405b926d00f502c63be8fa880cb04e406f805301921cf439d80e500ca00dc0c980b10b16023407184170236039c02780b500c1039e0868f3906fa03b410d86cb1b99038e06f8053019201945d980368163019406f8dc7006d001e06788990ce62afc5dd800708da267c59386cb0939019603280df00a6038c2fe858d019218b439e873b01ca169c7888179013e223c2c685dd1e221c2c05881570356208a071c0df00a6032439e873b01ca038c046818319463b541eb881881c704e4032810300a600fc3f080e7082e038c08d810b814e04348ec80a081c71f8402a80e30235039e01f80530192037c39e873b00b1038e06680a1013903364c78439048e04141ba405980aa039440d8b23017e1d8c3bf805b00f601647f540bfa13e0c2c40d40b581ae0e5470d8c3b001e01ec34582390b510276027809100e703a444e406581be014c064803f02721cf439d867300ca01cc313862d0c7218dc3f080b5083e015406f80e5017e0f2c04e83f107ad02fe02a83bf01be03941478291019e021c06c83f1022e05240a7820b028a05ec0f9846511d601641a740b58192064c63e409d87a21c740a484fd028901ce06f813900a60194039809d00c102860f881eb0061027604e80c90e7a1cec07280b5017e1df43bf80a1011a162c9368c1f010e069c06781a907a1028620f80a0817f032420f8822816b032420f870d10460322059cab31c92024a050ce4f12de013c14e80ec813b03241df8d5880e7014c06483bf042901a630982cc80cb0cbc030c7e100a9016e0ea81cf0709016602a811907261afc0764053807e20c409c404980fe4344665813b106217f409d807f0c52004450f8a5b0e7a1cec49a85931832120c3ed8f1106760c7a021c0cd038100ee00587e1030a002c012801700fe20c409c8831002e004409d80490076010c11385fd0f363ddc10c4049827620c42c68a530d8e005c0088a1f126a296c66587b10a8a17f43ed80730b4a0b7c19e89e321fe0182021c221007600c44168115032100fe06f87310179009600587e1004a004409d803f0076209c021915700fe0a8c52d8a1f126a460451e8a2f0e7a1cec0e481770b2618a424c833d0676037475f807a8087110c01d84c301c61b0201fc03f00b23c9c4168b6300a500fe01280110276455c3c9882d0c4e01fc52d8a1f147a24d48c0873d0e76164c01f87db1d7e0b7c08e833d016900fe31380e71395009600580170fc20612005c00b0d2e0154486813b0212009403289eb007e1b0c37786f713ea273c034804313da164c6868497127627cc4c3821b12660f3c0fd83691a1a164c02484c519663cf40cb8e7f0991012668690470aee15ec02488bf0256021c0578e8703aa180c0be81868087002c03289eb007e015408486f7004a12ec15789e70086016c7224069801601944f5803f00aa042437b80250c4e103425d82af13ce010c2e685c700b703a4085836720d62dc201fc0250276016c4f68593007e39ec3ed405b801601944f58025027643d473d8ad0807f002c03289eb02761e7487a86b70b0a27b201ac5490b2601244628887007e03f2012c05b030a00943ec800b0d2e04ec01a879d00ca27ac82085fd0b4a120c059806921ea12ec37b8987055e091437c40698bfa41044f6840d1d9e01ac76a804901b621f446240659cde04ea01ac05b004a04ec4f989f5035a44c42fe8055006a1f5c34781e3179a243403080b31955018624182f30891016e00b813b10620182012c7d9027618ac01289f5002e27cc28085dd10620192012c577027618ac3ec87d700aa1b5c02d8a950f7e32cc3dc81e3062e154c2ee90370049016e09d87b10c561f64005872f254a058c27e85fd0bb9002e0a980bf0fb2016c00b89f500aa002c05087f50e1227c4363902f121a04ec034809d152a498434687bf0a4e04dc2308463177e0f041758603030232aa09bc527039e199433180cf0bba226417a409d80d202fc02d801713ea015400580a10fea27c4363902f121a04ec3a18745026e0754043809d1172073c0ea87d9019e034c91f87bd08021994331854a826f016c39780bf001602842308463082e0f041f2837913d101a605f805b002e27d402a89f10d8e40bc486813b062e0c4c18c81df0e861ecc3db8137085a2d040f38209018a127444a833900d2119c0b84209827618bc33641df86320c4c18b8055152a1a340f18209112202dc0e7862f230a19a4012c6030049054e02d801713ea04ec2fe82f6817f40bc05f87da81eb12ac45f88c5025608a405540bf8b1a04ea050c05b002e27d44fc80150275016e09d805b00c327e403f806080b704ec005883113e601544f886c7205e24344fa8c0d254a10b454a81df24c2016c5398acb0562306c1048503112221bc43880b701ba08bc1498153083a166c19c80a101ea02fa005c00b00a9018603287f880bb1bbc030405b80ba016a006c32d0019077636581dc843b068c8aa40038bee) (ReplayFast.packedGroup 6 0x28a04ec0550192107c1f78e4f02f1025e02a80c90236207408d858b011a0324313809d056a052c04b81ff0d25025e072823b01cd002604b800102ea037c01f80088147042c06640098d2e032407087b10fc2015476a8b5d01ca1f6c79882091b520ccc241848904b607040d380090282037434788cb11ba227c375814907260c54145816b04663f6412f40978002060c313817501c21f8402a809700ea36cc081409780aa3224060405183aa06041d5846308ba234417380b680371cf45df868e8003000452e893900a23b543f0810913f6006c52a86c700a706543118673034a025a00dc0010fc227ec08480511daa0384029801b1daa24e43ec804714620ad44e681d718760dbc75c81b4803729743398f310fb606b400d405380021f844fd80511daa29740708231147e19cc79887db1932006e1998a0f0036066c02989e480a300040288a550d8e297433989390fc204244fd81a5043e188c0ca809784721f6c19981c10b520d2488e40798e7a2efc56940738ce61cf404b40518c4e000452e80e100a2006c0ab80730fc201d48cf4073803627940cd867304621f6c3f0840d043e3cc419980538c4608140e0911c80a3189c0008a5d0ce624e40708a0f071a01440d687db0fc227ec10f8047146212ec15a85c900e62732028c00114ba19cc50781c9147d00662d380511e21000600c8201000203843d880530b1a17f415d82ec80a702a440c80e10f6203ac3be88d1020e17f473792548033029c2d6800100a603843d88ccb0926006452692170d8e24a476a8d6906b6427c04487e101460314067810913e6223c4428079034a056c08081c71f72081c08f8120814f000402980e10f62332c2498019149a485c1ad8a37224a162c07d8c2d1b52024684f87db03de02e433681d7071d006676a835b19fa207440c80a9213e249420b877d0616028c0678885003216b43f089f1032a01e47e28f391385006640c877d19fa249484f80a91daa28d46a7858b0031014e00080531ad2029c00080e1103a105c3f080910142091c159837c814f000434b80e10f62029c51b88190152427c2758168814f2d9476a80e1103a2064054909f082e1d8c3be830b0146033c44287e1014e19cc1ad811d015a27b40ca86df0d7e275a056ce5f207602e407e40a796ca0d6c05389ed00f226fa053ce5f1d9e03a424b83770a52041204bc2030d1d014e12e8ed500a616b40708673103a2d7440c80a9213e24443be87e10146033c28a888500f226e415a89ff008e302c0cc885a80f302b4612405381c21ec412e8ed516ca19cc40c80a916ba427c121877d0856397c00cc7db1b5202e400c838f172a075c0f7866c800318b407087b100021f8408486370c72036c03c8ccb012e014c49489f301e22932029cc7d06b6206c21380850156227c45388cf00a6029c2164053884e031420b8925239227c410f8053031229fa04bc10900f2332c31c863708e6205c27981e90eee1dfc185809701cd01e60dd8ccb00f2206c91a851501e31b1c0784079837613cc03c81e9949a1b1c10c40a7818e001c3e68f3e80b7021402d88af039d025e45482151f8a179c36f80f92466073a03cc8170c7218dc31987770efe0c2c50280cf10ea22a41c682150dbe073c0ea81d70cc2025a000c0db0c7218dc31380e100021f8463e809100f2478440d40799036109c21280b700f1024603a8091053a39242cb4091812203a45804075814e02440668115065200c473884c300ea170203cc1090376145410f8079056a27fc36e819597ae07a203cd2a301d20242000c69701b618e431b862701c21ec440b87e1021206540b489f305d201e400084ad140e27140538a18832b205c3b186390c6e18cc313877f0616039c0ca822104460a7472483ef0b2d088e33987b1120a024410a81150d86121a110c6730f62029c4828e710d7e3fb410a4195915221d433987b10376085436e86df039e07540eb8661012e27fc15a89b8812f407404b832d032900ce6e4803301d2047404840db8c7218dc3198a371c4a036c89087770d8e2cc4351913d1766421c63e824d010a001c4498899113e3cfc3e680c681b718cc48e86390c6e03843f08109081a087c06d8c7d1036481420b8427018a02dc029807b031302ec39e87d9034e03fe241820881b704242068633123a18e431b87b10ec61dfc40b830b0146033c4548885042a1b7436f836f08fe073c3308e2f01fe401435f8188812f407406d8096842b23445eb84b1042e01ec10a805b0afe11742448222822f07cc08b41478bfa02342c58b9f195e051a10fcd5f24d903c633886a3034a206c843824d047603c49368da9047908663c187810c72205c0d284d501ee071a0ddc1bb1219085602d8213842e19ba108c6c31676062a00cc6330e7a006403d42098fb64a3c34941f1865e0f9c7878bb483d3188c03d41e78b1a182493441df9f2a0c9a0d6c32d0359073e2308d2f08b9072664c81ad8fc227ea0d5c389032e1eea0d4c58d1c0d05a60b4878482bf1824166401382be1a3c6058012834f0cc413141a180b619bc3368603010e054a0c8c1d50c062dba0bec1d702ee063c002866c82f30a7402741778bfe41c20b8c6dd0421000e0f28003027304e40b683f281df0eb407741638c5218b451f4157874227920a9c62f019d053e21081a082931c6c38a877d0a09))) (q (ReplayFast.packedGroup 6 0x2240fc822d010a0ffc457817f0ff900a600081848047059c69a8138803b00040384013972a2842007c5ad1aa22a3421786270065002e021800e80030004418801300021f84005801d0276008c01b86710bfa16342d383430fb50076000813b0fc2002c0098023017a00bc01480370bfa1634072853f03ce06a471785a5012a0f6412d8483034e1cbc01f834d07ca0f9c0818b391e6a007402b8306805300dc2fe80c1026616341968e1b028619c40728161021e0f6429f8e2f0b4a0f9c0cb81c104b621c4115905e8047000400987e10016008c0998393072a04d4027883101de011a011c00100261f840058831017a04ec2fe858d01ca079c0d48fc71cde38bc2d2804f0126096c241802301de03b40c5831905a2215c58240238276163406080551e620702009c7e10212004c000800b027600f40f3858d005e17f482082f31c5e169412d8bb5006a00a405d8022805316342fe85a5090606a40f38adb034e00a444688cb0c56020201ac1e715b6014a009c00100c21f84418806b0016004c3ce8211001604ec084806d03b6008e0f380231e621f6c19981c105c5004e035813b03ce06a456d869706b601b40ed807b0bfa3f1c82082f31c5e16941c18035061a245c0098a371c922712036c69706b604ec17982af006a28e2035c815055e08c2030c7e10002018409d858d002e002c09d810903763cc401187db065a28242fe81db0601008e3eb81a901763cc433a8023011e0d42030c00102761f8400588310212079c030858d0fb619dc33a81a90176008c820406183760cb40d98053140d015610383f704ad011e09d8e6f0125010e3158152806b17f42d285a70c5234348238c9b00d6390c26680348083163416f82f70b4a120c2d38adb03522acc17980410ce20a943ed833d0256033c069826b0356064407a4041946a18a46869047193601ac01a403d90620002001c0690085000600187e10002032402a80e5007a2ff4081403d877e17f43168201005338bc02040018fc200f400180e1000227ec7e389cd0b1a17f42d2904101a2079c1798939209606a41c18483176a288401480418b1a16942418f31027e003a014c9fb0212410406889390c4e058c315807501f2295403789e4800300040708029000500f600180e100021fd43f081330e121ec40148939141e27ec2c690410bfa03cc19680d901a2043c2d2825b07ee122c1c5807b061a1a3a014c7090f620036316858d057617f409182ec80070004070800d005200f400181031ad2032201ec00d0192038400080290006040c20f87e100aa393c0278627030604346f285c90b9a000c08180c9083e00f44bf9297028900f60018041020500a600680c90236207400680c10fc2015419681330236032400080e10f62189c0c186390052011c01e8103024a0f9c1e5845b18fa0bbc15b835306e500f63a681391fe237fc01e404781c200043a6878b00da3e043938725020639a41f786f1131e32143e98323055500a63138116801b0384000800d00061c243d887f5005224e451080f3008229543f08109233e11dc4fd80bb1c360f9c1a78f0701a20e041c58da90462011c07c8a3080530384000800d00c2000c20f802880c30384000800d00061c243d880610fc2042403b83ef1ad210cc1b6801f1646093c07180b7112622a40f881cf0cc203dc032407793d2245407b84d50d8e0694591909f210e071a032c0b710ea04f43638671037a01ec22f90710ead01860708001001a000c3f0810900c227c450b83e704190186001802900830cac8ed40038e9a04e402081f3000501061ea8ff107ba0f8421d82a1006201dc0f681f5016900f608b820b03ea01da006c00101c200f45078041001a295200fc1d507d61172006c671071a03cc49c87090f621fd43f089fb065a087c7b3901d034a1f6c0068381047608e41c5852b029e007c2aa8ae2801b0e34196836304562ac41b281b7001a3d9c10f8671203a1f6c1c0823b008e0e2c483888106de10da020c00101c201043f0806d233d00f6000870901c21ec43f0809700ca083c0848bdf03762ef484f8b23007a1e0c0678061112619c40f887db13ce0c141b140658002038404b87e1021206ec84f8065246a109c28a808b018a033c10f86c70ce2069411d81c70fb6081c08f81a680cb1d3440d881d0ec6189c09b880300ca07d408c40978fc2038400087090f621a5c036820f17be04245de909f064e34b417489fd095a279a036c00101c21d343c5872503ca04dc09c806d100604647f883dd164a07d4032405b8c6e18e402d408d83ba07ec605406193fa24541c68671031a207431b863901c603dc062821700b21f6c1828f8e80b31f646c1827a807b281450b838d066a354431c81de8033183c01e400f8b1a0062004c8a9039d000600080090192037c00780df19fe00da007c00f06b617f42c680c90d2e1f8402a8b9f009e02cc316909f103202a43be8146801f0324316811b1039002600080c90012064c01b80df011a1f642c7859100b201843f08055013a025c67e86370c72035c1ca800f02f5023600080c9001200dc0ba80df007e1f840468054813b013c3a5810d1bca17242e684971972024a046c7db19fa18e431b808d012f109c5d9408d86620ccc07f817a801300040ba80df01c200fc004858b011a1f8404b809d020601d40f580a1025e) (q (ReplayFast.packedGroup 6 0x362c6815e800f017c00040038016007c03680050002005c008802102761634038807702ca02ec06890410bfa006c0018edc8003007c00283bf00aa000403b8013000e01ac05a80d70146035416e8c0f04f20092003c7b1003e0154005806d000201dc0098bd701760e8c04080d1000e427c058801b001a003c0234013884e3822007c0b7019e234403d8217008a0742006c00b00da0e8c02a8081049e007440d881d0efe016a003c01f000201dc05d800b00da0e8c068801b00aa02c484f8ce1000a0efc03080a503f247fc5dc8085015600dc00388a7118a02341494001803e0154005806d001a01ac04c8005074602040688ce1213e3eac05b80ab118a00040078417003a011c6e982b907ca014c1ee83db19ee05b40b7805702ba45dc246808e801f02647d5909f019e206c23083170f6a084a000c06b00aa0204030800101a6252c70a81ab0c2601a4645846e801b1ec40028709003e002c03683a300aa0344006909f0046003c0308019082e0f7400a801303ca05ca00cc81b16ce0c9a007c01f00aa002c03680d11656427c384800d07460204002867103f2006405b80ab019e16b445488c5001e011c046823b00d236a403d8c2912ad003e127800f0192073a012c1e1080d007620b801d0191007e03a813b035e01d409d87090b1a181c00283bf0ffa16941ff83fd004e0d843fc852f00c6027c467888f1bc211a4041400f801e02441ea803d0061002e0058028803b42bc00e40159e5a0072009c4050039003e1d3801c8017001403a8017002204ec01f808100ee01c405d800b009e164c3ed8165067234342258191092e003c030879300261bc435b40138c52020402380950d6e01cc37780531db2377c209400f8d8e131a005c03f00ea005c05d8005002201c403b813b0016018415a80648017020400283bf0d8e479c2c685fd203a16943ed816505e6120c02c812b111a002a002c035001e00141d1806c801f01d409d80050026003c2718075002e00140099283001d004e0028013003e01d409d8025002a06e2012c005002600fc00f401380ea04ec012801309c60192009c02500ea04ec00b801300c9009600e8075027606fc01284e3005601aa012c01d00ea06fc09d803f009a010a010c071072201b200fc38d00e1003e1d08046800b00a401a8043000a003c00f813b002e02ec0218e8500e1007e0608025003e014c157804f004201ac01d8dc5008d00ee00e813b0b2608fc8578b33088a03a483590908043030400f8053004a005c05d8b94803f030400e802506b604ec40a80810d2e132c0df8047012a0abc027859305be007c03580b3063232cc01084610b2618a468686650bbe05542ee40218a9a0c6420e841b010a03141e2889f10b219cc6ea87db00420f046e9401f8182007409d804f0b2606fc04a8047004a005c03b80bb1aaa1f6c347833d0c5206448c2814c801f038400280350086015404b803b00a61b7406380551ad20204053909f003e003c038804100ee02ec0738bd70962021a020c01d213e35a463e87b10d2e1c241958327008e0c3c71c812708b611840fb806d07ca19841d4895a807700d402a8043000a31f46b487631ce2029a009c07f0ff6336c1f68673002500e609d8074806b00d409d803f09c500d601f80e08067007411f83a700b900160028028805701843668043027616342fe80d906b6019c0204005807200cc0218061006a01e403680d1015a0304023806112be005c03b86d521fe19e404087b1027601243e681770b5a00ec15881a1000a07f40e58171025a06c4057818f005500160bb817d000a18bc32f815107d601440c34079806a00e4019813b0136012403380648093011c03080170276013c02485930c52411c0c88f43038647747219185017200b2033c07d003900d601c808901a201b41278033002e01dc03087b10276019c363817700f2022c021808100e2036c8f3801f0069022e0608043027600ec7a1858d20820b7c0014089807200cc021813b009a01967378052809b1bf4026858d0262036407c804e807300cc00b8033035e04ea019c0c100660204030804300aa0db4219808b019e025c00f80f7042e0192019c0331f8a2d6406f87210ce200e43a3874924b60224049803901420cfc0654033849e037c36380390e82037c5ac80330e41037e308927481830d0400e408384ea020a049c3f5086608b2048c11503390066045804f014e03040498b611d9e30b440c80190d36024202fc017005100fe03a813b0c0200fa000c00100bd019e000806681b7000426e40d980020562008c0010021035600080d481af000491b40d3800204a2068c0010a1d033600082528193000428f40c780020762060c001237d02ee0009180816b00040e940b3800241ca056c001022102a600081a2814f000489340a5800245ea051c00104390286000920a813b00048ab409b8002044a04bc00123650256000819e8127000413e408f800225da040c001126901de0008a5a80eb0004052407180022832037c001013501b600089ca80d7000453040618002294a02ac00114d1014e0008a2e809f000451e40478002278a021c001143d00fe00b83b6807b02840f68144806f00045298089018a2bb405588cf14b645ec67f80c717d900ce36381f91fae19c49498033205210a4852803585a6073a019c6c70ce2) (ReplayFast.packedGroup 3 0x390006341400087410005000600280010179001601f800380de000600080070152001c0028009002e0044038800300161e4c09d806d0002025436e80530186013c0e2827f05f2086c41680e9082e424a004c003000e000404a86dd00a600cc00e824f00aa002c03683a30f6203440668f8100ee02fc0098008800f00fc0144003800200bc01f80010d8e0182000c00b003e01b41d180010276007c005806d0352000c035858d010200141df800d000e01dc008809d016a028c4c9893b00e2078c241831106720b0406e802d057a215402587bb0ed21dac06285fd0399)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474881 : (runProg 6 (evenMask 217) (s2474881,get4 s2474881 0) p2474881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h42 h44 h48 h50 h58 h59 h61 h122 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u106 := (R u42 Z2117 42)
  have u112 := (R u48 Z2435 48)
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
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2474881 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z4067,Z856,Z856⟩,Z1506,(R u48 Z2332 48)⟩,⟨⟨(R u7 Z295 7),Z3424,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1000,(R u50 Z1699 50),(R u57 Z2506 57)⟩,⟨⟨Z499,Z3901,Z499,Z499⟩,(R u71 Z1150 71),Z1866,(R Z2694 u114 114)⟩,⟨⟨(R u6 Z650 6),Z3981,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1376 32),Z2043,Z2823⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z4089,Z903,Z903⟩,(R u32 Z1539 32),(R (R Z2376 u106 106) u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3517,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1039,Z1754,Z2613⟩,⟨⟨Z529,Z3921,Z529,Z529⟩,Z1196,Z1905,Z2736⟩,⟨⟨(R u7 Z688 7),Z4005,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1393 32),(R u42 Z2126 42),Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3317,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z4134,Z935,Z935⟩,Z1576,Z2396⟩,⟨⟨(R u65 Z396 65),Z3645,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1073 6),Z1786,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z576,Z3941,Z576,Z576⟩,Z1269,(R u70 Z1951 70),(R u50 Z2764 50)⟩,⟨⟨(R u71 Z729 71),Z4023,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1429,(R (R Z2217 u105 105) u123 123),(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3375,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z973 u148 148),Z4163,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R u48 Z2439 48)⟩,⟨⟨Z453,Z3811,Z453,Z453⟩,Z1110,Z1830,(R u50 Z2663 50)⟩,⟨⟨Z610,Z3961,Z610,Z610⟩,Z1339,(R u71 Z1994 71),(R Z2805 u114 114)⟩,⟨⟨(R u1 Z798 1),Z4045,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2300 u61 61) u173 173),(R u122 (R u121 Z2979 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 (R u122 Z3197 122) 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z4073,Z866,Z866⟩,Z1516,(R u42 Z2336 42)⟩,⟨⟨(R u71 Z302 71),Z3441,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1004,(R u50 (R u42 Z1707 42) 50),(R u50 Z2553 50)⟩,⟨⟨Z506,Z3905,Z506,Z506⟩,(R u71 Z1156 71),(R Z1876 u5 5),Z2700⟩,⟨⟨(R u70 Z661 70),Z3985,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1380 32),(R Z2062 u112 112),Z2832⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 Z3247 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z4108,Z911,Z911⟩,(R u32 Z1544 32),(R u48 Z2383 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3545,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1048,Z1763,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3929,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R Z1214 u96 96),(R u6 Z1920 6),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z697 7),Z4009,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1404,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2850⟩⟩,⟨⟨⟨Z163,Z3321,Z163,Z163⟩,⟨Z945,Z4138,Z945,Z945⟩,(R Z1582 u96 96),Z2408⟩,⟨⟨Z421,Z3663,Z421,Z421⟩,(R Z1079 u150 150),Z1798,(R u50 Z2650 50)⟩,⟨⟨Z580,Z3945,Z580,Z580⟩,Z1277,(R u7 Z1965 7),(R u50 Z2771 50)⟩,⟨⟨Z739,Z4029,Z739,Z739⟩,(R Z1449 u157 157),(R (R Z2222 u105 105) u123 123),(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3382,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z980,Z4167,Z980,Z980⟩,(R u1 Z1647 1),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z474,Z3821,Z474,Z474⟩,(R u7 Z1120 7),Z1834,Z2667⟩,⟨⟨Z618,Z3969,Z618,Z618⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2002 71),Z2809⟩,⟨⟨(R u1 Z808 1),Z4049,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1483 32),Z2306,(R u128 (R u122 Z3090 122) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 Z3202 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z4078,Z882,Z882⟩,(R Z1530 u96 96),(R u48 (R u42 Z2341 42) 48)⟩,⟨⟨(R u71 Z310 71),Z3488,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1022,(R (R Z1743 u106 106) u114 114),(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨Z513,Z3909,Z513,Z513⟩,Z1170,Z1884,Z2713⟩,⟨⟨(R u70 Z670 70),Z3991,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1385,(R u57 (R u42 Z2074 42) 57),Z2836⟩⟩,⟨⟨⟨Z88,(R u128 Z3292 128),Z88,Z88⟩,⟨Z921,Z4112,Z921,Z921⟩,Z1549,(R u48 Z2387 48)⟩,⟨⟨(R u1 Z373 1),Z3555,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1055 u69 69),Z1773,Z2627⟩,⟨⟨Z558,Z3933,Z558,Z558⟩,(R u57 Z1225 57),(R u6 Z1925 6),(R u50 Z2754 50)⟩,⟨⟨(R u7 Z704 7),Z4013,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1411,Z2188,Z2859⟩⟩,⟨⟨⟨Z189,Z3327,Z189,Z189⟩,⟨Z952,Z4155,Z952,Z952⟩,(R u32 Z1589 32),Z2422⟩,⟨⟨(R u42 Z431 42),Z3689,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u70 Z1093 70),Z1812,Z2654⟩,⟨⟨Z590,Z3949,Z590,Z590⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1973 7),Z2783⟩,⟨⟨(R u32 Z751 32),Z4033,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1454 u61 61) u157 157),Z2269,(R u128 Z2905 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3388,(R u70 Z277 70),(R u70 Z277 70)⟩,Z984,(R Z1661 u161 161),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z481,Z3854,Z481,Z481⟩,(R u7 Z1127 7),Z1846,Z2680⟩,⟨⟨(R Z627 u69 69),Z3973,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1356,Z2011,Z2813⟩,⟨⟨(R u65 Z824 65),Z4057,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,(R Z2324 u105 105),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z897 u114 114),Z4085,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u32 Z1535 32),(R u42 Z2346 42)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3498,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1032,Z1748,Z2604⟩,⟨⟨Z522,Z3915,Z522,Z522⟩,(R u32 Z1181 32),Z1892,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u70 Z677 70),Z3997,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1389,(R u57 Z2081 57),Z2840⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z4128,Z928,Z928⟩,Z1571,(R u48 Z2392 48)⟩,⟨⟨(R u1 Z382 1),Z3603,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1063 6),Z1778,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z563,Z3937,Z563,Z563⟩,(R u57 Z1232 57),(R u70 Z1941 70),(R u50 Z2758 50)⟩,⟨⟨(R u71 Z721 71),Z4017,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1424 u96 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3353,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z963,Z4159,Z963,Z963⟩,(R u32 Z1601 32),(R Z2430 u112 112)⟩,⟨⟨(R u42 Z440 42),Z3756,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u70 Z1100 70),(R (R Z1824 u44 44) u164 164),(R u50 Z2659 50)⟩,⟨⟨(R Z602 u5 5),Z3955,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1316 u89 89),(R u7 Z1978 7),(R Z2800 u114 114)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4039,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1468,(R (R Z2275 u106 106) u112 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3415,(R u7 Z285 7),(R u7 Z285 7)⟩,Z995,(R (R Z1687 u105 105) u113 113),(R u57 Z2499 57)⟩,⟨⟨Z490,Z3897,Z490,Z490⟩,(R u71 Z1142 71),Z1850,Z2690⟩,⟨⟨(R u6 Z638 6),Z3977,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1372 u89 89) u123 123),(R u48 Z2022 48),Z2818⟩,⟨⟨Z847,Z4061,Z847,Z847⟩,(R u32 Z1493 32),(R (R Z2328 u105 105) u125 125),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u50 Z858 50),Z4068,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1512,(R u48 Z2333 48)⟩,⟨⟨(R u7 Z296 7),Z3425,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1001,(R u50 (R u42 Z1701 42) 50),(R u50 Z2547 50)⟩,⟨⟨Z500,Z3902,Z500,Z500⟩,(R u71 Z1152 71),Z1869,(R Z2695 u114 114)⟩,⟨⟨(R u6 Z651 6),Z3982,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1377,Z2049,Z2824⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z4103,Z905,Z905⟩,(R u32 Z1540 32),(R (R Z2378 u106 106) u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3519,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1041,Z1757,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z530,Z3922,Z530,Z530⟩,Z1202,(R u6 Z1912 6),Z2742⟩,⟨⟨(R u7 Z691 7),Z4006,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1394 32),(R u42 Z2135 42),Z2846⟩⟩,⟨⟨⟨Z141,Z3318,Z141,Z141⟩,⟨Z937,Z4135,Z937,Z937⟩,Z1578,Z2398⟩,⟨⟨(R u65 Z399 65),Z3647,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1074 6),Z1789,Z2647⟩,⟨⟨Z577,Z3942,Z577,Z577⟩,Z1272,Z1952,(R u50 Z2765 50)⟩,⟨⟨(R u71 Z730 71),Z4026,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1433,(R (R Z2219 u105 105) u123 123),(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3376,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z975 u148 148),Z4164,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),(R u48 Z2444 48)⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,(R u7 Z1113 7),Z1831,Z2664⟩,⟨⟨Z612,Z3962,Z612,Z612⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1997 71),Z2806⟩,⟨⟨(R u1 Z800 1),Z4046,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2301 u61 61) u173 173),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3198 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z4074,Z872,Z872⟩,Z1517,Z2337⟩,⟨⟨(R u71 Z303 71),Z3443,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1008,(R u50 (R u42 Z1710 42) 50),(R u50 Z2560 50)⟩,⟨⟨Z507,Z3906,Z507,Z507⟩,Z1158,Z1880,Z2703⟩,⟨⟨(R u70 Z664 70),Z3986,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1381 32),(R u57 (R u42 Z2067 42) 57),Z2833⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3257,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z4109,Z913,Z913⟩,Z1545,(R u48 Z2384 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3546,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1051 u69 69),Z1768,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3930,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R Z1215 u96 96),(R u6 Z1921 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4010,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1405,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2855⟩⟩,⟨⟨⟨Z164,Z3322,Z164,Z164⟩,⟨Z947,Z4139,Z947,Z947⟩,(R Z1583 u96 96),Z2419⟩,⟨⟨Z424,Z3665,Z424,Z424⟩,(R u70 Z1086 70),Z1799,(R u50 Z2651 50)⟩,⟨⟨Z581,Z3946,Z581,Z581⟩,Z1286,(R u7 Z1967 7),Z2777⟩,⟨⟨(R u32 Z745 32),Z4030,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1450 u61 61) u157 157),Z2257,(R u128 Z2902 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3384,(R u70 Z274 70),(R u70 Z274 70)⟩,Z981,(R u1 Z1650 1),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z477,Z3823,Z477,Z477⟩,(R u7 Z1122 7),Z1837,Z2672⟩,⟨⟨Z619,Z3970,Z619,Z619⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z2003 71),Z2810⟩,⟨⟨(R u1 Z811 1),Z4051,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1484 32),Z2311,(R u128 (R u122 Z3091 122) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 Z3203 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z894 u114 114),Z4080,(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1531 u96 96),(R u48 (R u42 Z2342 42) 48)⟩,⟨⟨(R u71 Z311 71),Z3489,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1025 u5 5),(R (R Z1744 u106 106) u114 114),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨Z516,Z3910,Z516,Z516⟩,(R u32 Z1172 32),Z1886,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u70 Z673 70),Z3992,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1386 32),(R u57 Z2076 57),Z2837⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3295 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z4123,Z924,Z924⟩,Z1550,(R u48 Z2388 48)⟩,⟨⟨(R u1 Z376 1),Z3598,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1056 u69 69),Z1774,Z2630⟩,⟨⟨Z560,Z3934,Z560,Z560⟩,(R u57 Z1226 57),(R u70 Z1935 70),Z2755⟩,⟨⟨(R u7 Z706 7),Z4014,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1415,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2863⟩⟩,⟨⟨⟨Z190,Z3328,Z190,Z190⟩,⟨Z954,Z4156,Z954,Z954⟩,(R u32 Z1590 32),Z2424⟩,⟨⟨Z433,Z3690,Z433,Z433⟩,(R u70 Z1095 70),(R (R Z1820 u44 44) u164 164),Z2655⟩,⟨⟨Z596,Z3950,Z596,Z596⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1974 7),Z2787⟩,⟨⟨(R u48 Z752 48),Z4034,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1456,(R (R Z2270 u106 106) u112 112),Z2908⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3390,(R u70 Z278 70),(R u70 Z278 70)⟩,Z986,(R u65 Z1670 65),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z484,Z3866,Z484,Z484⟩,(R u7 Z1129 7),Z1847,Z2681⟩,⟨⟨(R Z628 u69 69),Z3974,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1365,Z2014,Z2814⟩,⟨⟨(R u65 Z830 65),Z4058,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,(R (R Z2325 u105 105) u125 125),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z4086,Z898,Z898⟩,(R u32 Z1536 32),(R u42 Z2348 42)⟩,⟨⟨Z315,Z3500,Z315,Z315⟩,Z1034,Z1749,Z2606⟩,⟨⟨Z526,Z3916,Z526,Z526⟩,Z1186,Z1895,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u70 Z679 70),Z3998,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1390,(R u57 Z2083 57),Z2841⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z929,Z4129,Z929,Z929⟩,Z1572,Z2393⟩,⟨⟨(R u1 Z383 1),Z3613,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1065 6),Z1780,(R Z2643 u113 113)⟩,⟨⟨Z569,Z3938,Z569,Z569⟩,(R u57 Z1234 57),(R u70 Z1944 70),(R u50 Z2759 50)⟩,⟨⟨(R u71 Z723 71),Z4018,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1426 u96 96),Z2203,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3355,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z964,Z4160,Z964,Z964⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),(R Z2432 u112 112)⟩,⟨⟨Z442,Z3757,Z442,Z442⟩,(R u70 Z1102 70),(R (R Z1825 u44 44) u164 164),(R u50 Z2660 50)⟩,⟨⟨(R Z604 u5 5),Z3956,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1322,(R u71 Z1988 71),(R Z2801 u114 114)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4042,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R Z1476 u89 89) u125 125),Z2276,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3417,(R u7 Z286 7),(R u7 Z286 7)⟩,Z996,Z1693,(R u57 Z2502 57)⟩,⟨⟨Z493,Z3898,Z493,Z493⟩,(R u71 Z1144 71),Z1851,Z2691⟩,⟨⟨(R u6 Z644 6),Z3978,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1373 u123 123),(R u48 Z2025 48),Z2819⟩,⟨⟨(R u50 Z849 50),Z4062,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u32 Z1494 32),Z2329,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u122 Z3195 122) 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u50 Z860 50),Z4071,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1513,(R u42 Z2334 42)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3427,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1002,(R u42 Z1704 42),(R u50 Z2548 50)⟩,⟨⟨Z503,Z3903,Z503,Z503⟩,(R u71 Z1153 71),(R Z1874 u5 5),(R Z2697 u114 114)⟩,⟨⟨(R u6 Z653 6),Z3983,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1378,(R Z2059 u112 112),Z2829⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z3245 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z4104,Z907,Z907⟩,(R u32 Z1541 32),(R (R Z2381 u106 106) u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3522,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1043,Z1758,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z538,Z3927,Z538,Z538⟩,(R Z1210 u96 96),(R u6 Z1915 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4007,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1395,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2847⟩⟩,⟨⟨⟨Z161,Z3319,Z161,Z161⟩,⟨Z939,Z4136,Z939,Z939⟩,Z1579,Z2399⟩,⟨⟨(R u65 Z405 65),Z3651,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1076 6),Z1794,(R u50 Z2648 50)⟩,⟨⟨Z578,Z3943,Z578,Z578⟩,Z1274,Z1958,(R u50 Z2766 50)⟩,⟨⟨(R u71 Z732 71),Z4027,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1434,(R (R Z2220 u105 105) u123 123),Z2895⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3378,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z976 u148 148),Z4165,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1640,(R u48 Z2450 48)⟩,⟨⟨(R Z472 u106 106),Z3817,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u7 Z1116 7),Z1832,Z2665⟩,⟨⟨Z613,Z3967,Z613,Z613⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1999 71),Z2807⟩,⟨⟨(R u1 Z804 1),Z4047,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,(R (R Z2302 u61 61) u173 173),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3200 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z4075,Z873,Z873⟩,(R Z1528 u96 96),Z2339⟩,⟨⟨(R u71 Z308 71),Z3445,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1013,Z1720,(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨Z510,Z3907,Z510,Z510⟩,Z1163,Z1881,Z2704⟩,⟨⟨(R u70 Z667 70),Z3987,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1382 32),(R u57 (R u42 Z2070 42) 57),Z2834⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z4110,Z916,Z916⟩,Z1546,(R u48 Z2385 48)⟩,⟨⟨Z368,Z3547,Z368,Z368⟩,(R Z1053 u69 69),Z1769,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3931,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1220 57),(R u6 Z1923 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4011,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1409,Z2170,Z2856⟩⟩,⟨⟨⟨Z187,Z3323,Z187,Z187⟩,⟨Z950,Z4153,Z950,Z950⟩,(R Z1584 u96 96),Z2420⟩,⟨⟨(R u42 Z425 42),Z3668,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u70 Z1089 70),Z1800,Z2652⟩,⟨⟨Z583,Z3947,Z583,Z583⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1968 7),Z2781⟩,⟨⟨(R u48 Z746 48),Z4031,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1451 u61 61) u157 157),Z2258,(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3385,(R u70 Z275 70),(R u70 Z275 70)⟩,Z982,(R u1 Z1653 1),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z478,Z3824,Z478,Z478⟩,(R u7 Z1124 7),Z1839,Z2678⟩,⟨⟨Z622,Z3971,Z622,Z622⟩,Z1353,(R u71 Z2004 71),Z2811⟩,⟨⟨(R Z814 u145 145),Z4053,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u32 Z1485 32),Z2317,(R u122 Z3092 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3211,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z895 u114 114),Z4081,(R Z895 u114 114),(R Z895 u114 114)⟩,(R Z1533 u96 96),(R u48 Z2343 48)⟩,⟨⟨(R u71 Z312 71),Z3491,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1027 u5 5),(R (R Z1745 u106 106) u114 114),(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨Z519,Z3911,Z519,Z519⟩,(R u32 Z1174 32),Z1889,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u70 Z674 70),Z3995,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1387 32),(R u57 Z2078 57),Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z3301 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z4126,Z925,Z925⟩,Z1552,(R u48 Z2389 48)⟩,⟨⟨(R u1 Z377 1),Z3599,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1057,Z1775,Z2639⟩,⟨⟨Z561,Z3935,Z561,Z561⟩,(R u57 Z1229 57),(R u70 Z1938 70),Z2756⟩,⟨⟨(R u71 Z714 71),Z4015,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2869⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3351,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z4157,Z957,Z957⟩,(R u32 Z1595 32),Z2425⟩,⟨⟨(R u42 Z434 42),Z3696,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u70 Z1097 70),(R (R Z1821 u44 44) u164 164),Z2656⟩,⟨⟨Z599,Z3951,Z599,Z599⟩,(R u122 Z1308 122),(R u7 Z1976 7),Z2788⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4036,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1457,(R (R Z2272 u106 106) u112 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3412,(R u70 Z279 70),(R u70 Z279 70)⟩,Z989,(R u65 Z1673 65),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z486,Z3868,Z486,Z486⟩,(R u7 Z1130 7),Z1848,Z2682⟩,⟨⟨Z633,Z3975,Z633,Z633⟩,(R (R Z1370 u89 89) u123 123),(R u48 Z2016 48),Z2815⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4059,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1491,(R Z2326 u125 125),Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z4087,Z900,Z900⟩,(R u32 Z1537 32),Z2363⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3501,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1035,Z1751,Z2607⟩,⟨⟨Z527,Z3919,Z527,Z527⟩,Z1190,(R Z1900 u69 69),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z682,Z4003,Z682,Z682⟩,Z1391,(R u42 Z2122 42),Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z4130,Z931,Z931⟩,Z1573,Z2394⟩,⟨⟨(R u1 Z385 1),Z3642,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1069 6),Z1783,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z574,Z3939,Z574,Z574⟩,(R u57 Z1235 57),(R u70 Z1946 70),(R u50 Z2760 50)⟩,⟨⟨(R u71 Z726 71),Z4020,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1427 u96 96),Z2205,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3372,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z970,Z4161,Z970,Z970⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),(R Z2433 u112 112)⟩,⟨⟨Z448,Z3800,Z448,Z448⟩,(R u70 Z1103 70),Z1828,(R u50 Z2661 50)⟩,⟨⟨Z607,Z3959,Z607,Z607⟩,Z1334,(R u71 Z1991 71),(R Z2802 u114 114)⟩,⟨⟨Z792,Z4043,Z792,Z792⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2297 u61 61) u173 173),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3420,(R u7 Z287 7),(R u7 Z287 7)⟩,Z998,(R u50 Z1696 50),(R u57 Z2503 57)⟩,⟨⟨Z495,Z3899,Z495,Z495⟩,(R u71 Z1146 71),Z1852,Z2692⟩,⟨⟨(R u6 Z647 6),Z3979,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1374 u89 89) u123 123),(R u48 Z2028 48),Z2820⟩,⟨⟨(R u50 Z852 50),Z4063,(R u50 Z852 50),(R u50 Z852 50)⟩,(R u32 Z1496 32),(R u48 (R u42 Z2330 42) 48),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 (R u122 Z3196 122) 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u50 Z863 50),Z4072,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1514,(R u42 Z2335 42)⟩,⟨⟨(R u71 Z301 71),Z3430,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1003,(R u50 Z1705 50),(R u50 Z2551 50)⟩,⟨⟨Z504,Z3904,Z504,Z504⟩,(R u71 Z1155 71),(R Z1875 u5 5),(R Z2699 u114 114)⟩,⟨⟨(R Z656 u142 142),Z3984,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1379,(R Z2061 u112 112),Z2830⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3246 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z909,Z4107,Z909,Z909⟩,(R u32 Z1543 32),Z2382⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3524,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1045,Z1760,(R Z2617 u179 179)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3928,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1213 u96 96),(R u6 Z1918 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4008,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1403,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2849⟩⟩,⟨⟨⟨Z162,Z3320,Z162,Z162⟩,⟨Z942,Z4137,Z942,Z942⟩,(R Z1581 u96 96),Z2401⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3661,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u6 Z1077 6),Z1795,(R u50 Z2649 50)⟩,⟨⟨Z579,Z3944,Z579,Z579⟩,Z1275,(R u7 Z1962 7),(R u50 Z2770 50)⟩,⟨⟨Z735,Z4028,Z735,Z735⟩,Z1439,(R Z2221 u123 123),(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3380,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z977 u148 148),Z4166,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1644 1),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R Z473 u106 106),Z3820,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u7 Z1118 7),Z1833,Z2666⟩,⟨⟨Z616,Z3968,Z616,Z616⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z2000 71),Z2808⟩,⟨⟨(R u1 Z806 1),Z4048,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1482 32),Z2304,(R u128 (R u122 Z3089 122) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 Z3201 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z4076,Z876,Z876⟩,(R Z1529 u96 96),(R u48 (R u42 Z2340 42) 48)⟩,⟨⟨(R u71 Z309 71),Z3446,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1019,(R Z1742 u114 114),(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨Z512,Z3908,Z512,Z512⟩,(R u32 Z1168 32),Z1883,Z2706⟩,⟨⟨(R u70 Z668 70),Z3988,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1384,(R u57 (R u42 Z2072 42) 57),Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3291 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z4111,Z919,Z919⟩,Z1547,(R u48 Z2386 48)⟩,⟨⟨(R u1 Z370 1),Z3550,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1054 u69 69),Z1772,Z2626⟩,⟨⟨Z557,Z3932,Z557,Z557⟩,(R u57 Z1223 57),(R u6 Z1924 6),Z2753⟩,⟨⟨(R u7 Z703 7),Z4012,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1410,Z2181,Z2857⟩⟩,⟨⟨⟨Z188,Z3325,Z188,Z188⟩,⟨Z951,Z4154,Z951,Z951⟩,(R Z1585 u96 96),Z2421⟩,⟨⟨(R u42 Z428 42),Z3670,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u70 Z1091 70),Z1806,Z2653⟩,⟨⟨Z586,Z3948,Z586,Z586⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1971 7),Z2782⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4032,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R (R Z1453 u61 61) u157 157),Z2259,Z2904⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3386,(R u70 Z276 70),(R u70 Z276 70)⟩,Z983,(R u1 Z1655 1),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z480,Z3825,Z480,Z480⟩,(R u7 Z1126 7),Z1841,Z2679⟩,⟨⟨Z625,Z3972,Z625,Z625⟩,Z1354,Z2005,Z2812⟩,⟨⟨(R u65 Z821 65),Z4054,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,(R (R Z2323 u105 105) u125 125),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z896 u114 114),Z4084,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1534,(R u48 Z2345 48)⟩,⟨⟨(R u71 Z313 71),Z3495,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1028 u5 5),Z1746,Z2594⟩,⟨⟨Z521,Z3912,Z521,Z521⟩,(R u32 Z1178 32),Z1890,(R Z2723 u181 181)⟩,⟨⟨(R u70 Z676 70),Z3996,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1388 32),(R u57 Z2080 57),Z2839⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 (R Z3311 u112 112) 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z4127,Z926,Z926⟩,Z1553,(R u48 Z2390 48)⟩,⟨⟨(R u1 Z379 1),Z3602,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1060 6),Z1777,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z562,Z3936,Z562,Z562⟩,(R u57 Z1231 57),(R u70 Z1940 70),Z2757⟩,⟨⟨(R u71 Z720 71),Z4016,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1423 u96 96),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2875⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3352,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z958,Z4158,Z958,Z958⟩,(R u32 Z1599 32),Z2427⟩,⟨⟨(R u42 Z437 42),Z3754,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u70 Z1099 70),(R (R Z1823 u44 44) u164 164),(R u50 Z2658 50)⟩,⟨⟨(R Z601 u5 5),Z3952,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u122 Z1314 122),(R u7 Z1977 7),Z2793⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4038,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1462,(R Z2274 u112 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3413,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z993,(R u65 Z1679 65),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z487,Z3896,Z487,Z487⟩,(R u71 Z1139 71),Z1849,Z2683⟩,⟨⟨(R u6 Z635 6),Z3976,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1371 u89 89) u123 123),(R u48 Z2019 48),Z2817⟩,⟨⟨Z845,Z4060,Z845,Z845⟩,(R u32 Z1492 32),(R (R Z2327 u105 105) u125 125),Z3178⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z3235 u61 61) u64 64) u191 191),Z35,Z35⟩,⟨Z902,Z4088,Z902,Z902⟩,(R u32 Z1538 32),Z2365⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3505,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1037,Z1752,Z2610⟩,⟨⟨Z528,Z3920,Z528,Z528⟩,Z1193,(R Z1901 u69 69),Z2729⟩,⟨⟨Z686,Z4004,Z686,Z686⟩,(R u32 Z1392 32),(R u42 Z2124 42),Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 (R (R Z3316 u96 96) u112 112) 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z933,Z4131,Z933,Z933⟩,Z1575,Z2395⟩,⟨⟨(R Z391 u137 137),Z3644,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1071 6),Z1784,(R Z2645 u123 123)⟩,⟨⟨Z575,Z3940,Z575,Z575⟩,Z1237,(R u70 Z1949 70),Z2761⟩,⟨⟨(R u71 Z727 71),Z4022,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,Z2214,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3373,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z972 u148 148),Z4162,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R u48 Z2437 48)⟩,⟨⟨Z450,Z3810,Z450,Z450⟩,Z1105,Z1829,(R u50 Z2662 50)⟩,⟨⟨Z609,Z3960,Z609,Z609⟩,Z1336,(R u71 Z1993 71),(R Z2804 u114 114)⟩,⟨⟨(R u1 Z795 1),Z4044,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),(R (R Z2299 u61 61) u173 173),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3422,(R u7 Z293 7),(R u7 Z293 7)⟩,Z999,(R u42 Z1698 42),(R u57 Z2505 57)⟩,⟨⟨Z496,Z3900,Z496,Z496⟩,(R u71 Z1148 71),Z1860,Z2693⟩,⟨⟨(R u6 Z648 6),Z3980,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,Z2034,Z2821⟩,⟨⟨(R u50 Z854 50),Z4065,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u32 Z1497 32),(R u48 Z2331 48),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474881 ok2474881)
