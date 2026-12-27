import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138549740404776) (lf 286725) (lf 286725)) (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 69826438291535)) (node (node (lf 1302663) (lf 15301640278) (lf 1302663) (lf 1302663)) (lf 106114751766697) (lf 8265082710607389065360) (lf 3227907)) (node (lf 88520954912905) (lf 1548349) (lf 139103053766861) (lf 3187075)) (node (lf 123705863954585) (lf 141300197728417) (lf 60480119693382) (lf 16912539772))) (node (node (node (lf 172037) (lf 105565599039546) (lf 172037) (lf 172037)) (lf 837765199746654370) (lf 630859) (lf 132507192074449)) (node (node (lf 1543675923) (lf 15033221216) (lf 1543675923) (lf 1543675923)) (lf 103916265447589) (lf 120960574849172) (lf 3260687)) (node (lf 120409073868947) (lf 106115557187741) (lf 69825498701911) (lf 13422362629)) (node (lf 1351717) (lf 55531042021443) (lf 66528037642313) (lf 14228267092))) (node (node (node (lf 40134926082057) (lf 119859653066816) (lf 40134926082057) (lf 40134926082057)) (lf 846773498580123812) (lf 7449747535) (lf 1040443)) (node (node (lf 83418980732527781374738436) (lf 1032294) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737953542185) (lf 122610379350219) (lf 3227943)) (node (lf 10805813397) (lf 9298023808193998979228) (lf 53332690051153) (lf 16107217008)) (node (lf 125906229469349) (lf 125908377247941) (lf 15973834922) (lf 1187960))) (node (node (node (lf 1417349) (lf 131954818023496) (lf 1417349) (lf 1417349)) (lf 16040452263) (lf 62127843434569) (lf 8523735103)) (node (lf 10256524826167014998022) (lf 106115288703145) (lf 51133398294557) (lf 3211601)) (node (lf 12819095707) (lf 12819325087) (lf 9445746397716005191888) (lf 13422878792)) (node (lf 783718705347707014) (lf 113812943986883) (lf 8389435469) (lf 10201530392)))) (node (node (node (node (lf 1204357) (lf 109963242962996) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 120410416455883) (lf 132507192090831)) (node (node (lf 1695903) (lf 983126) (lf 1695903) (lf 1695903)) (lf 7084346957107568115856) (lf 51132995510293) (lf 3178761)) (node (lf 7969714099905612644488) (lf 68723839311931) (lf 123709890928797) (lf 1089553)) (node (lf 123708011454621) (lf 9445602264933595480224) (lf 62129454243941) (lf 10201735192))) (node (node (node (lf 1220741) (lf 119859250413626) (lf 1220741) (lf 1220741)) (lf 1417261) (lf 6241755205) (lf 141303419117745)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 846777897163456660) (lf 6308945942) (lf 3195157)) (node (lf 1286173) (lf 139100906021045) (lf 52232909938767) (lf 704517)) (node (lf 29140078370853) (lf 55531042086981) (lf 132506789388489) (lf 14630920282))) (node (node (node (lf 110512261243017) (lf 128655746220096) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 14027448523) (lf 13946306041454304903226)) (node (node (lf 117108525670547) (lf 15704506474) (lf 117108525670547) (lf 117108525670547)) (lf 66524279119913) (lf 122060556427466) (lf 3277117)) (node (lf 14832345237) (lf 69823350956091) (lf 53332622934048) (lf 16912523388)) (node (lf 8412526040113556504708) (lf 8412670172895966150788) (lf 7584178277) (lf 1187966))) (node (node (node (lf 1679533) (lf 14227783764) (lf 1679533) (lf 1679533)) (lf 35737416622121) (lf 62128917192781) (lf 141304224686305)) (node (lf 10671546515) (lf 864792845361676440) (lf 68725987057741) (lf 3342685)) (node (lf 14966841503) (lf 35738356162593) (lf 9445746397715736690848) (lf 14630838362)) (node (lf 26940786647049) (lf 468414498119122952) (lf 13429788190295175299116) (lf 102265856147496)))) (node (node (node (node (lf 1335431) (lf 123157382692916) (lf 1335431) (lf 1335431)) (lf 129204361732267) (lf 129207314784459) (lf 131957436039342)) (node (node (lf 139273) (lf 125358956118106) (lf 139273) (lf 139273)) (lf 8855301943827363070096) (lf 50583239688212) (lf 3195149)) (node (lf 1269787) (lf 35738221977645) (lf 139103053717661) (lf 11274616837)) (node (lf 8265006124671624773776) (lf 4765294659) (lf 66528037642343) (lf 12080783412))) (node (node (node (lf 188423) (lf 128655343566906) (lf 188423) (lf 188423)) (lf 368677) (lf 13758980293) (lf 9445818464106941382832)) (node (node (lf 46730922074131) (lf 131956697071716) (lf 46730922074131) (lf 46730922074131)) (lf 103366241058964) (lf 123709622493337) (lf 3227927)) (node (lf 4093878293) (lf 106115557138589) (lf 69825364418591) (lf 15033475168)) (node (lf 95119098552483) (lf 117111478853827) (lf 131957033566408) (lf 15302008932))) (node (node (node (lf 368657) (lf 12885934144) (lf 368657) (lf 368657)) (lf 11879702699) (lf 14966972619) (lf 141304224522429)) (node (node (lf 117110136316053) (lf 16912449656) (lf 117110136316053) (lf 117110136316053)) (lf 66524816023577) (lf 120960977551514) (lf 3350935)) (node (lf 4228112407) (lf 96114251527134608856825886) (lf 141302345490653) (lf 1105937)) (node (lf 56627600613411) (lf 56629748359235) (lf 8389484645) (lf 105563317338136))) (node (node (node (lf 647185) (lf 14227914836) (lf 647185) (lf 647185)) (lf 62126769446957) (lf 114912858317001) (lf 141304157569248)) (node (lf 18143619768329) (lf 105016045559963) (lf 105181121517887267174711324) (lf 3178861)) (node (lf 53328528793625) (lf 292768064398032928) (lf 57181383196708) (lf 835591)) (node (lf 3837174995301750308872) (lf 128107132035269) (lf 69826572574823) (lf 11274993704)))) (node (node (node (node (lf 1597603) (lf 131953475846196) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 129207314768067) (lf 62129856716849)) (node (node (lf 1187977) (lf 14630715482) (lf 1187977) (lf 1187977)) (lf 32989107363860) (lf 120960776315076) (lf 3326221)) (node (lf 120407060603027) (lf 95509714830349899919622172) (lf 53332690034767) (lf 12482723845)) (node (lf 11208532131) (lf 13624729795) (lf 66528037642341) (lf 12886089792))) (node (node (node (lf 1237127) (lf 12483280954) (lf 1237127) (lf 1237127)) (lf 12684992683) (lf 990906280989769924) (lf 1024091)) (node (node (lf 46731190542357) (lf 15704342630) (lf 46731190542357) (lf 46731190542357)) (lf 1564839) (lf 123159866671256) (lf 3211553)) (node (lf 10805813403) (lf 139100905971885) (lf 123710025195679) (lf 1089638)) (node (lf 125905692565667) (lf 125908377182403) (lf 1925227) (lf 15704662122))) (node (node (node (lf 1286289) (lf 123158724870216) (lf 1286289) (lf 1286289)) (lf 11745452199) (lf 16040845519) (lf 140754468700348)) (node (lf 7822230220957683957892) (lf 12416622745) (lf 68725987057755) (lf 3162439)) (node (lf 10805829783) (lf 106115691405471) (lf 123710025113761) (lf 12080701492)) (node (lf 96218610196643) (lf 56630687883331) (lf 7584129101) (lf 125354526933016))) (node (node (node (lf 9961593105864873607174) (lf 138552693194836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783085) (lf 123709085556937) (lf 3162371)) (node (lf 252219172996694024) (lf 104466222637210) (lf 123709890977949) (lf 3285391)) (node (lf 53330676293661) (lf 141300197744825) (lf 127558718357668) (lf 16107044871)) (node (lf 128104984289445) (lf 8560262142083443769540) (lf 69826572574767) (lf 11275124776))))) (node (node (node (node (node (lf 286739) (lf 11275321384) (lf 286739) (lf 286739)) (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 69826438291503)) (node (node (lf 1433735) (lf 835670) (lf 1433735) (lf 1433735)) (lf 132503030833321) (lf 8855446076609906966672) (lf 3252619)) (node (lf 119307280490633) (lf 35738222026805) (lf 139103053766813) (lf 3219847)) (node (lf 123708011454623) (lf 7121298999747529801888) (lf 60480119693350) (lf 1032199))) (node (node (node (lf 303109) (lf 109963645616186) (lf 303109) (lf 303109)) (lf 1053937981860438178) (lf 5436448837) (lf 132507192074417)) (node (node (lf 14295127719955) (lf 128657893703776) (lf 14295127719955) (lf 14295127719955)) (lf 103916265447573) (lf 990910679573102740) (lf 3293455)) (node (lf 837756402579759250) (lf 139101174472891) (lf 53332690001951) (lf 13422862408)) (node (lf 29139809902627) (lf 46734412161093) (lf 66528037642281) (lf 704529))) (node (node (node (lf 79790579942186610048679940) (lf 123158187999296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 6375989319) (lf 876635)) (node (node (lf 86321931657363) (lf 131957099724906) (lf 86321931657363) (lf 86321931657363)) (lf 35737953542169) (lf 122610379350171) (lf 3309863)) (node (lf 12684894365) (lf 1564735) (lf 53332690051105) (lf 983045)) (node (lf 125906229502117) (lf 7822338331541218279556) (lf 130857655943338) (lf 16912449553))) (node (node (node (lf 1679493) (lf 13422755912) (lf 1679493) (lf 1679493)) (lf 16040583343) (lf 62128917192783) (lf 8523604031)) (node (lf 10256777031044682629126) (lf 106115288703129) (lf 53332555767885) (lf 3342673)) (node (lf 14966579355) (lf 864796144299262110) (lf 8302034753247350751392) (lf 14228185172)) (node (lf 1384489) (lf 113263053914246) (lf 8389435437) (lf 138548666662936)))) (node (node (node (node (lf 1335429) (lf 116560312827956) (lf 1335429) (lf 1335429)) (lf 25841543503907) (lf 129206509478091) (lf 132507192090799)) (node (node (lf 1695919) (lf 16912449622) (lf 1695919) (lf 1695919)) (lf 8855234388183685070992) (lf 6174711876) (lf 3211529)) (node (lf 7969822186296669536392) (lf 33539064504365) (lf 139103322218701) (lf 1187973)) (node (lf 123708011454617) (lf 9445602264933327044768) (lf 66527500755045) (lf 11274616849))) (node (node (node (lf 1351813) (lf 123157785346106) (lf 1351813) (lf 1351813)) (lf 3288703013) (lf 630853) (lf 1153054011731804368)) (node (node (lf 84672462880915) (lf 15033417824) (lf 84672462880915) (lf 84672462880915)) (lf 103366442524836) (lf 5839044630) (lf 3227925)) (node (lf 2214830101) (lf 139100906021037) (lf 69825364451415) (lf 1089622)) (node (lf 55528357437477) (lf 97926090784102505085681668) (lf 132506789388457) (lf 15033171985))) (node (node (node (lf 7379382255801213173892) (lf 131954281152576) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 14966989007) (lf 2072701)) (node (node (lf 117110136283283) (lf 16107110512) (lf 117110136283283) (lf 117110136283283)) (lf 66524279119897) (lf 999920078253801626) (lf 3211583)) (node (lf 14832607389) (lf 69823350956079) (lf 436900847076114464) (lf 1032197)) (node (lf 8412526040113757855876) (lf 8412670172896167501956) (lf 8389533803) (lf 92369177608216))) (node (node (node (lf 918828892453732484) (lf 119860995244116) (lf 918828892453732484) (lf 918828892453732484)) (lf 62125695688745) (lf 62128917192777) (lf 141304224686273)) (node (lf 711652314142883974) (lf 1531963) (lf 68725987057693) (lf 3162463)) (node (lf 8191210140627843104918) (lf 35738221944865) (lf 9445746396616225063072) (lf 15033491552)) (node (lf 3837174995301750325284) (lf 468418346611163144) (lf 1957999) (lf 105564391079976)))) (node (node (node (node (lf 1597575) (lf 125356405981236) (lf 1597575) (lf 1597575)) (lf 102815948431523) (lf 120410416439491) (lf 1974385)) (node (node (lf 270353) (lf 14630568026) (lf 270353) (lf 270353)) (lf 1482805) (lf 121510599237829) (lf 3244301)) (node (lf 10404369013426501156891) (lf 35738221977629) (lf 9298167940976408625308) (lf 11275378728)) (node (lf 1335331) (lf 40686628405315) (lf 62129454243913) (lf 12482723857))) (node (node (node (lf 319495) (lf 131953878499386) (lf 319495) (lf 319495)) (lf 499757) (lf 14832738507) (lf 1153054011328954544)) (node (node (lf 46731190509587) (lf 15301804132) (lf 46731190509587) (lf 46731190509587)) (lf 846777897163456660) (lf 119311307448473) (lf 3277079)) (node (lf 6241361941) (lf 139101174472885) (lf 105784551419033653416149022) (lf 15301640197)) (node (lf 99517145063587) (lf 125907571876035) (lf 131957033566376) (lf 835601))) (node (node (node (lf 630801) (lf 116561655005256) (lf 630801) (lf 630801)) (lf 11879702695) (lf 16040714443) (lf 17181941980)) (node (node (lf 117110136348821) (lf 1032312) (lf 117110136348821) (lf 117110136348821)) (lf 66524279021593) (lf 122060489179290) (lf 3178821)) (node (lf 6375596055) (lf 11732696719070832476190) (lf 123710025179345) (lf 1187975)) (node (lf 56628003282983) (lf 47834058006599) (lf 7181475917) (lf 109961363914776))) (node (node (node (lf 385055) (lf 128657088397396) (lf 385055) (lf 385055)) (lf 62126769446953) (lf 123709085573321) (lf 141304157569216)) (node (lf 18143619751945) (lf 103916399583387) (lf 123709890978005) (lf 3195245)) (node (lf 53330676293663) (lf 292766964886405152) (lf 128108474179749) (lf 1106022)) (node (lf 92919941079177) (lf 128107668906181) (lf 62129856897103) (lf 119858042454056)))) (node (node (node (node (lf 873787397950718084) (lf 12080578612) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361715875) (lf 981897982156300482) (lf 7583965233)) (node (node (lf 1319057) (lf 138553095848026) (lf 1319057) (lf 1319057)) (lf 30789882642452) (lf 990910679573102740) (lf 3162383)) (node (lf 120409073885339) (lf 95509714816837451367415836) (lf 69825498701915) (lf 12483338298)) (node (lf 11476967587) (lf 111063963566275) (lf 62129454227529) (lf 13422362641))) (node (node (node (lf 1368199) (lf 109964048269376) (lf 1368199) (lf 1368199)) (lf 11879686309) (lf 1695823) (lf 1024059)) (node (node (lf 46732801155093) (lf 16107044966) (lf 46732801155093) (lf 46732801155093)) (lf 1368215) (lf 119311240331416) (lf 3277089)) (node (lf 10537361557) (lf 139100905971869) (lf 123160269275294) (lf 15704342533)) (node (lf 125906229436579) (lf 117111747322053) (lf 7449960523) (lf 16107044881))) (node (node (node (lf 1417361) (lf 125357748158536) (lf 1417361) (lf 1417361)) (lf 12819226795) (lf 8781650092566125297862) (lf 16980345020)) (node (lf 1237015) (lf 12953526441) (lf 53332555816989) (lf 3227975)) (node (lf 12819112095) (lf 12953575599) (lf 141302345490593) (lf 12482723847)) (node (lf 11342766243) (lf 56630687948871) (lf 7584129069) (lf 10201382936))) (node (node (node (lf 1302673) (lf 14228111444) (lf 1302673) (lf 1302673)) (lf 106114751783081) (lf 132505178579145) (lf 3187075)) (node (lf 252219172996677640) (lf 855787295844155546) (lf 121510733455565) (lf 3342703)) (node (lf 53330676293657) (lf 141300197744801) (lf 15369535652) (lf 16107233392)) (node (lf 128105521160357) (lf 7969930299079227113608) (lf 69826438324327) (lf 128654135607336))))) (node (node (node (node (node (lf 548899) (lf 102266661453876) (lf 548899) (lf 548899)) (lf 8560118005452542083208) (lf 12175328519692063703115) (lf 110621361578709332567638062)) (node (node (lf 1695879) (lf 15704342614) (lf 1695879) (lf 1695879)) (lf 132504104607917) (lf 8855446076609772716176) (lf 3326211)) (node (lf 119309428007061) (lf 35738222026797) (lf 123709890928845) (lf 1089543)) (node (lf 106113677893785) (lf 9445602264933595545776) (lf 57181517430822) (lf 1106046))) (node (node (node (lf 565253) (lf 116560715481146) (lf 565253) (lf 565253)) (lf 1053944579064430763) (lf 6241787981) (lf 141303419314385)) (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (lf 101716973625493) (lf 52232641372183) (lf 3326223)) (node (lf 981871590655615122) (lf 103916399665325) (lf 69825498701903) (lf 14227767301)) (node (lf 55528088969251) (lf 55530505183301) (lf 62129453998121) (lf 1187926))) (node (node (node (lf 79791760533807327459983364) (lf 125357211287616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 7449731143) (lf 876603)) (node (node (lf 99516071190675) (lf 15704457322) (lf 99516071190675) (lf 99516071190675)) (lf 66524816023605) (lf 121510733373595) (lf 3195179)) (node (lf 14832378013) (lf 35738356244527) (lf 53332689952801) (lf 1089656)) (node (lf 6641602578041397330052) (lf 8412634141899923931268) (lf 15772237994) (lf 16912621692))) (node (node (node (lf 1417373) (lf 138551887888456) (lf 1417373) (lf 1417373)) (lf 8781505959783715651750) (lf 53331750395977) (lf 69826438225983)) (node (lf 10268893331) (lf 101716973658265) (lf 68725987057749) (lf 3195229)) (node (lf 12819095703) (lf 1581121) (lf 9445746397716005191840) (lf 704519)) (node (lf 22542605918217) (lf 1646665) (lf 13429734147099646853164) (lf 10201579544)))) (node (node (node (node (lf 1597573) (lf 12080300084) (lf 1597573) (lf 1597573)) (lf 10994736881380318609451) (lf 120410282221763) (lf 131957436268750)) (node (node (lf 927837191354318982) (lf 1032278) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855301943827497320592) (lf 6174711828) (lf 3227913)) (node (lf 7969822190145161576584) (lf 33539064504349) (lf 139103322218653) (lf 10200743941)) (node (lf 7084274890716363292816) (lf 9445602263833815416992) (lf 57731273498697) (lf 11275477032))) (node (node (node (lf 1613957) (lf 125356808634426) (lf 1613957) (lf 1613957)) (lf 4094042157) (lf 761933) (lf 1085498367650955440)) (node (node (lf 1220629) (lf 15301656676) (lf 1220629) (lf 1220629)) (lf 103366442524820) (lf 51682885550102) (lf 3162391)) (node (lf 4093911069) (lf 139100906021021) (lf 52232909938719) (lf 14630469637)) (node (lf 55528894308389) (lf 97926681079912863791333380) (lf 128108474212521) (lf 15033573472))) (node (node (node (lf 7379454313395251101828) (lf 12885884992) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 16040730831) (lf 1024093)) (node (node (lf 99516339658901) (lf 138554572243056) (lf 99516339658901) (lf 99516339658901)) (lf 35737953443865) (lf 122060556427418) (lf 3277119)) (node (lf 2214846487) (lf 69823350956063) (lf 53332622835744) (lf 1089662)) (node (lf 1368103) (lf 1630279) (lf 7584178253) (lf 98966247473176))) (node (node (node (lf 253969) (lf 123159530176596) (lf 253969) (lf 253969)) (lf 62126769446959) (lf 101553310987325458780586000) (lf 141304224555201)) (node (lf 1253401) (lf 4094124075) (lf 68725718556701) (lf 3318163)) (node (lf 1318945) (lf 292768064666533936) (lf 1876069) (lf 15301640199)) (node (lf 3837174991453258285064) (lf 468418346611146760) (lf 62129856929895) (lf 109962437656616)))) (node (node (node (node (lf 1335443) (lf 12080431156) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 129206509461699) (lf 7584211025)) (node (node (lf 401425) (lf 128657491050586) (lf 401425) (lf 401425)) (lf 31339638464533) (lf 119311307415701) (lf 3260685)) (node (lf 87421711769747) (lf 68723839311925) (lf 1826911) (lf 12080021509)) (node (lf 2617548835) (lf 13356277955) (lf 66527500755017) (lf 12483436602))) (node (node (node (lf 581639) (lf 12483231802) (lf 581639) (lf 581639)) (lf 11879686315) (lf 14027432133) (lf 1040509)) (node (node (lf 46732801122323) (lf 138553766936676) (lf 46732801122323) (lf 46732801122323)) (lf 12819308695) (lf 123709622395033) (lf 3162395)) (node (lf 6241624093) (lf 139101174472877) (lf 105785658228184424664121374) (lf 15301910628)) (node (lf 125905424130211) (lf 117111747289283) (lf 128108407095464) (lf 1187942))) (node (node (node (lf 630813) (lf 13422477384) (lf 630813) (lf 630813)) (lf 12819243183) (lf 14966972615) (lf 17181941948)) (node (node (lf 6641530511650192507012) (lf 16912466044) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953526453) (lf 1810525) (lf 3227973)) (node (lf 6375858207) (lf 12953575611) (lf 141302345490649) (lf 10201653272)) (node (lf 56628003266595) (lf 56630151028807) (lf 7181475885) (lf 116558433779736))) (node (node (node (lf 647199) (lf 131955623329876) (lf 647199) (lf 647199)) (lf 91882494582086001678942224) (lf 132505178595529) (lf 141304157438144)) (node (lf 252219172996694036) (lf 105015911211163) (lf 123709890977997) (lf 3309933)) (node (lf 35736342732825) (lf 141300197744829) (lf 15571132612) (lf 15704342535)) (node (lf 128104447402149) (lf 128106595131529) (lf 62129856897071) (lf 123156577386536)))) (node (node (node (node (lf 1089541) (lf 138550545711156) (lf 1089541) (lf 1089541)) (lf 129205167055019) (lf 1053955576194228418) (lf 508967238012370992)) (node (node (lf 1450129) (lf 14630764634) (lf 1450129) (lf 1450129)) (lf 32988905898004) (lf 120960776315028) (lf 3211535)) (node (lf 120407194820755) (lf 106115557187765) (lf 53332690034719) (lf 12885426181)) (node (lf 11476983971) (lf 1613893) (lf 66527500738633) (lf 13422960712))) (node (node (node (lf 1630343) (lf 116561118134336) (lf 1630343) (lf 1630343)) (lf 12685025453) (lf 5436465223) (lf 1040491)) (node (node (lf 46732801187861) (lf 983142) (lf 46732801187861) (lf 46732801187861)) (lf 104465954029718) (lf 123159866572952) (lf 3162407)) (node (lf 12684861595) (lf 7084401006900703232156) (lf 122610177917086) (lf 15704563818)) (node (lf 99517413531813) (lf 125907840344261) (lf 131407411765419) (lf 16107315312))) (node (node (node (lf 1679505) (lf 13422608456) (lf 1679505) (lf 1679505)) (lf 16040452267) (lf 1712209) (lf 140754468700348)) (node (lf 47830433718291) (lf 12953526425) (lf 51133398294605) (lf 3195211)) (node (lf 14966595743) (lf 12953575583) (lf 141302345441489) (lf 12483354682)) (node (lf 11745435815) (lf 98530627489893313900199942) (lf 8389533773) (lf 128653061865496))) (node (node (node (lf 1433745) (lf 14630469718) (lf 1433745) (lf 1433745)) (lf 132503030849705) (lf 132506252353741) (lf 3195139)) (node (lf 88520954929289) (lf 103366643761306) (lf 139103053766869) (lf 3252619)) (node (lf 87045020344130017658339344) (lf 141300197728441) (lf 127558718357668) (lf 1106040)) (node (lf 128104447385737) (lf 8560226109437932765320) (lf 61030076833871) (lf 131952670539816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105565196386356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 113813212455107) (lf 110621361574202983892762670)) (node (node (lf 1433759) (lf 16107044950) (lf 1433759) (lf 1433759)) (lf 132504104607913) (lf 1744981) (lf 3350935)) (node (lf 6789122479188201341064) (lf 35738222026781) (lf 139103322218709) (lf 1187845)) (node (lf 123705863938201) (lf 9445602264933595545760) (lf 1908841) (lf 10200743953))) (node (node (node (lf 1122437) (lf 12482953274) (lf 1122437) (lf 1122437)) (lf 1053944579064422562) (lf 663629) (lf 141303419314353)) (node (node (lf 10403094675) (lf 15033368672) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 6308945990) (lf 3178773)) (node (lf 981886983952629915) (lf 103916399665309) (lf 69825498701855) (lf 14228168788)) (node (lf 55528894275619) (lf 55531042054213) (lf 66527500509225) (lf 14630469649))) (node (node (node (lf 79791760605864921497911300) (lf 12885737536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228259887) (lf 7449862223) (lf 745531)) (node (node (lf 117108257235091) (lf 138554169589866) (lf 117108257235091) (lf 117108257235091)) (lf 31339638497305) (lf 122610245001371) (lf 3309873)) (node (lf 12684861589) (lf 35738356244511) (lf 53332622934096) (lf 16912449541)) (node (lf 8412490009117514285188) (lf 8412670170696942895236) (lf 130857655943338) (lf 1032209))) (node (node (node (lf 1679517) (lf 13422805064) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 62127843418185) (lf 69826371108926)) (node (lf 10671562903) (lf 106115288604825) (lf 53332555767837) (lf 3277149)) (node (lf 14966579351) (lf 35738356260913) (lf 9445746397716005126304) (lf 1106006)) (node (lf 26940786663433) (lf 468418346611163204) (lf 13429788193594112835628) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 119858847760436) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 129206375243971) (lf 131957436268718)) (node (node (lf 1187857) (lf 123159932829786) (lf 1187857) (lf 1187857)) (lf 8855301943827497287824) (lf 5704810516) (lf 3178765)) (node (lf 7969822190145161560200) (lf 68723570860085) (lf 139103053717709) (lf 10201636888)) (node (lf 8264866511433774596240) (lf 1597507) (lf 57731273498665) (lf 12080021521))) (node (node (node (lf 73735) (lf 12483084346) (lf 73735) (lf 73735)) (lf 401453) (lf 14027432139) (lf 1153054011731607728)) (node (node (lf 29138736029715) (lf 128658162139236) (lf 29138736029715) (lf 29138736029715)) (lf 101167217803412) (lf 123709622493385) (lf 3211543)) (node (lf 6241394717) (lf 106115557138605) (lf 69825364418639) (lf 14630821978)) (node (lf 55528894341157) (lf 112713432342723) (lf 132506789159081) (lf 15301640209))) (node (node (node (lf 237585) (lf 138551351017536) (lf 237585) (lf 237585)) (lf 7449600047) (lf 13893198023) (lf 1024061)) (node (node (lf 117108525703317) (lf 16107159664) (lf 117108525703317) (lf 117108525703317)) (lf 66524816023593) (lf 999920078253801626) (lf 3309887)) (node (lf 6375612447) (lf 11732417495893935505438) (lf 53332488618016) (lf 1187847)) (node (lf 25841275035683) (lf 47833655337027) (lf 7584178221) (lf 102264782405656))) (node (node (node (lf 385041) (lf 125358553464916) (lf 385041) (lf 385041)) (lf 35737416605737) (lf 101553901283135817486237712) (lf 141303419248833)) (node (lf 13745439023113) (lf 105016045559979) (lf 105181121531399715726917660) (lf 3342687)) (node (lf 35736342749209) (lf 292768064666533920) (lf 6778560549) (lf 15301927012)) (node (lf 3837174995301750325256) (lf 128106595147973) (lf 69826572574827) (lf 116559507521576)))) (node (node (node (node (lf 1597587) (lf 128654940913716) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 129207314800843) (lf 7584210993)) (node (node (lf 663569) (lf 131956025983066) (lf 663569) (lf 663569)) (lf 32989107363876) (lf 121510330671253) (lf 3293453)) (node (lf 120407194837147) (lf 68723570810909) (lf 53332690034775) (lf 12080685108)) (node (lf 23092294615075) (lf 13624713411) (lf 66527500754985) (lf 12885426193))) (node (node (node (lf 1122439) (lf 138550948364346) (lf 1122439) (lf 1122439)) (lf 11611234469) (lf 14832738501) (lf 1024107)) (node (node (lf 29139004497941) (lf 15301853284) (lf 29139004497941) (lf 29139004497941)) (lf 1515687) (lf 123159866671304) (lf 3178785)) (node (lf 3394471143134332141588) (lf 139101174472861) (lf 123710025195727) (lf 835589)) (node (lf 99517413499043) (lf 125907840311491) (lf 131957033337000) (lf 15704342545))) (node (node (node (lf 9887797121271134814212) (lf 119860189937736) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 16040714439) (lf 140754468700348)) (node (lf 7822122132367603810436) (lf 12416622761) (lf 53332555817045) (lf 3342661)) (node (lf 10805829787) (lf 106115691405487) (lf 141302345490641) (lf 11275395112)) (node (lf 10846892702916925472774) (lf 56630687899719) (lf 8389533797) (lf 119856968712216))) (node (node (node (lf 647215) (lf 14228062292) (lf 647215) (lf 647215)) (lf 97318524526761) (lf 132506252353743) (lf 141303352131776)) (node (lf 252215324504653832) (lf 104466222637226) (lf 139103322218715) (lf 3342701)) (node (lf 53328528777241) (lf 106115691389105) (lf 15571132580) (lf 15704580202)) (node (lf 128104984289447) (lf 128107668971721) (lf 69826572574799) (lf 125355600674856)))) (node (node (node (node (lf 73733) (lf 12080627764) (lf 73733) (lf 73733)) (lf 129205167022243) (lf 1679437) (lf 141303419363561)) (node (node (lf 1712273) (lf 125359358771296) (lf 1712273) (lf 1712273)) (lf 270246767524872212) (lf 118761551593620) (lf 3244303)) (node (lf 120409073901723) (lf 106115557187757) (lf 53332690001999) (lf 12885991488)) (node (lf 93469629776035) (lf 46734412128323) (lf 66527500738601) (lf 14227767313))) (node (node (node (lf 1122313) (lf 12885606464) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 6376005711) (lf 1040475)) (node (node (lf 83417800140907063963435012) (lf 16912449638) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1515577) (lf 1794139) (lf 3211559)) (node (lf 14832345243) (lf 9298023808194401632412) (lf 1843297) (lf 16107044869)) (node (lf 125905692598437) (lf 125908377215173) (lf 15973834954) (lf 983057))) (node (node (node (lf 1286277) (lf 128656283091016) (lf 1286277) (lf 1286277)) (lf 12819226791) (lf 53331750412361) (lf 8523735135)) (node (lf 47830836387863) (lf 12416524441) (lf 68725718605909) (lf 3178833)) (node (lf 10671579287) (lf 12819325103) (lf 141302345441441) (lf 12886007872)) (node (lf 11745419427) (lf 98531217785703672605851654) (lf 8389533741) (lf 131951596797976))) (node (node (node (lf 1695889) (lf 15033172054) (lf 1695889) (lf 1695889)) (lf 132504104607919) (lf 132506252353737) (lf 3219847)) (node (lf 119307817394327) (lf 104466155389082) (lf 121510733455517) (lf 3162491)) (node (lf 87046200935750735069642768) (lf 141300197728433) (lf 61029808136231) (lf 16912449543)) (node (lf 128105521225897) (lf 8560262138234951729288) (lf 61030076833839) (lf 11275272232))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28a618e832101b118c6337847f0c61289e3d0872707060c8418f806b08f618b2512c521127221b24a3c2db063a251a486c11f01d20bfc48684d2944721c43d087270b0e236c2c585970b2a21bc3f78853050e0e0c190831f144301ac50fc3bd0ae928762c184a9039a036c15e4a1b871619ac50cc63510f1285e12c85c08db31c0436c4a158be2160a509c3d709592846288850f00d5283e285850d00d5283628f854d087a129a505c06700d20cf2504c16906c5281e2c58584940b0abc155814701ad257601d895c940700a4016849e939708f419e46a984aa18ba34dc7010d351a461cb841c8cf300a401684a084171ed43d289e709fa1e8427b87ad0f821ec43a7808f09aa162c50184b901da082c24685811256161425584a7049a028429186b284171e941e689e709fa13dc26a87ad140612dc25c87b10f42027c04c89cb0f32122c1ce83a907fa12343e480ad0f620f641ed80ed0136026429084a90a8e152406d80a102e605e4083820b05be16ca105c3e50e9e023c38386130b5e11bc3c686df0dc21c0438186790d361a44354800700f2015c05f81d1034e082c0cb49cb93ce13f43d284f709aa1eb450184b90f42026c04c87c90a4212a406d848d015a272a501c7a10f921484245839d13ca129a500c1cd0b09279604f8099079a0f5c4f249ff843e17124fec4190b7d27161e689c493f7187c2df49c5938a16fa4fcc09f01321d4c03f840108060ec41f149f780820fa24fac5910f6927ce2c9897693e30f5c23583e693df16a447249ed8aea0efc3ce469f8d3e01e24f5c3d7095527a606d810693cf279c3d446b380f21a8437c86b301c1279e31f87c8937f005c09089be93cb0fec3ce49e38bae1ef24f0c6110b7d277e2f6858093b702b44ed49dd927a0a5a4edc39d093d27660d6857093af027c04e862c93ab02ec14d49d388d6151a4e8c07f00f61f2429d853d139f13dc4e6c6350f89272e16e8106939302b424649c782f6152215ac109056a043a4e2c5eb0b01270e2ce891e93830c0432d49bf883a134a4dec5fb0b0126ee2fd858293730b541c649b789aa12824dac0ad055d26ce27e86528d8305d405b80f48cfb1c0c33e469d8d3a01e2341c0790d3e1a0c36081d6936302dc14c49af8176123a4d6c1cd0b0526ae16289a986060a5a347c68f00ad23fe1ce83fc8cf719ec47f49a787ae129a4d2c0bb0919268e05d829893430e5c21883c8933f19ac4a5c655129624ea4cec47d0c6524ee19b893a933326644cdc50b0ca5266632986550a1a24ea4cbc91d0835265621b83c2932710dc1e449918ca6195419a890e931f0b1c02080fa921f140c487498d85ce062c086498b86660ab24c4c2870709261e0da8576930b145c2a44983847e01aa4c0c5010cb524f618086548e4305b408647158e8624f416982cb05a21c4438a87210e3925fe4988732927b1d2c01180210c8218d431f87190e8e1cb449e8329129225cc392497d80f20d3c366c6a10df21b32482c9050dc925ee19c865492f316444bbc3d70b0125d627b865892e713f432d49718a0e194a375c7010dd525be18e82aa8d4b0b8414383828d0f01e434386a492db11ac2a6496b8242134a4b4c355070d259e194865a92cb048417f47218e6e0afc3908707003a252439289310e660704155832f0662238603583c10af51c862ca89490e42238439249638be216024b0c3d70b09257e2f885890b05257612f808c91c3161c2c585970e662384388495b8776126235ac7010d692566143838a92af0ca417c4955862a0a7a4a9c1c10b5a15da4a8c32305f1253e1918654929b0ed424c494b8a1e194a4a4c0250042123a4a3c1c1055525161948654928707042bb49418832134a49fc4f3099924f614d871492770cd4035493988fe19bc3194937877e15f249ac507093124ce1d9801a926300940118570925f1bf4360492d8046008414d492b87b6129c22385808db71bf436d49298a52249e1ed84a6924b0f342c04923861e0a5a490c43700d5247e1d38570923b10cc32945c7843e171a486c419043e006a484c39d0915241e48388a30c7a22aa483c8ab123a22a4484890d043a087c10b87ad0ed61cc431f8907111e106420b84110036023403581210a06246a488c68f1221247631a88aa92370be40b484cc92330484266491786b20be248ac3a7091524462ed80569213243410e82170f5a1dac3988909115618d431f88a9111e047c08d808d00d616fc280845909912426486821712121eb439884d1115618d445489110a0601aa489c0b5091923e600381af11f1244628084d0921f1404035490d915624342e282fd120f18d4454832d120d2436486813d1156241c2e2490d85ee17040b087ad0ed6098c046890b88a61712484c88f0c7e22aa483c7ad0e6218d431f88a9111e0cac208806a920b1c0c35c469d8d3a19fe02b867f0d21240e2f68582920319ec05a88ff8cf2001a47ec4190b8923ee00388f980ae19e4380868e91ef1a6c38086de91eb0cac32d48f3863a0be2478c3e108260e6a477c00700f219f4381869c91db1a7403c48eb872e16fa474c2df0219239e0d0857a91cb0efc2ba48e381a2127a470c3bf11bf07042bc48dd902a164440c48db90e2164443a48d991b222cc45e85891195236646c88ad0b2222c246cc58b0b3222ea46bc029014e04ec091807b00d5) (q (ReplayFast.packedGroup 6 0x1aea52ec4e314b70ea42454a5994b20b3c16287e694b31fac16488068ed70c0c3b54a578c8218fc4144a5594aa295c447852b10fd295e28d852110f92956455888d0a2e2272529c2110b85112e22584550801294623484630d39293e37c85d10e5d2936169804103e1136645584d91139292e45b859f1005292612e8261033d291e10f85c0948b11442df4a4388aa11441cd4a4188aa0f1a51fc163024528f646485d1116d24e649c88c30ba222c251dc0870a7528e60158029055d28de04280810a75266631d8635107126560b380ea92a30eec1fd4037813200da49cc5cb0bae22ba3c2c2350b811e0601c803b05791df603381228ef717043bbc57b0ec3066c3b04773898216fa3b7c2af055a08fc0e3476b85821da60d682968ecf10641cd476382f60b341b94761846e07123afc66d133116262c489628ebb162c498401b8e82006a3acc72b0ec11d5e393875e8eab1c7c3ae47498e921d623a9c7310ead1d463a287548e7b1d343a9472f8e7a1d42381c7230e051c0638b87008dff1c3c37f46fd8e721bf237cc7350df11bce38986f28ddb1c6c37646e58e5e1b92385c35512a11b7638586dc8da31c24368408d805624e2025c251132900de0138036808f009c025401f8122007a021c091008500be0488046803f00bc00f4043805e010a023c02f008d004e009808c80230044046400f801e023200dc77b00351d863b3801a8ebf1d8c00d475d8ebe006a3acc78100351d5e3b5801a8eab1df400d47538f0a006a3a8c77700351c0e3b0801a8e031d6400d46ff8eaa006a37ec77300351be63b7801a8de71d5c00d46ed8eba006a372c76900351b763a9801a8da31d4400d40838106006a040c081003500f601e801a807700ec00d4085810a006a01cc0390035015e3688056800f1b4400340798dda01e234ac6f90d291a1637c86848d031bf434046b18dfa1ac2355c6fd0d551a3637e868c8d8b1c0c37946bd8e061b92356c7030db91a8e38186c48c931c0432446a18e021af234cc7010d59192637f864880f31a8c03c46958d4201e202bc69900ad1a4e34980568d0b1a5402b40078d0a001a340c681000d0d462f8835092f319ac4c846c185861b02236c5ed12f109d604a827482fb024c0be417f812605fa060c0210181038e01880e281c300c407041d78066075a1eec03507b90f7e01a83de875b00941d643ab804a0eaa022c09708d9007e00f80448087007c021446f812e11ba023c01f008d02fe01080be927308dc49c4995813a28da4c9c02d13290f8e0168992878f00f41f1404d805a0f1a01bc0370099121604f84848903027c2404483813e120a06ac02901a9035e01480d681b300a406c428b813a0a2a144c09d05110a3e04e828e85230274148418d81360632025c0370095063e04d818e81d700e407543c3805a0f0a146c09d0519072e01581ca8323026c0c841e1807607821e4c02d07910f1601683c4879700b41e541c9805607220e3c02b038d071601581c48c63026c318469188621a424d0c02d134128de11a828c946b05ec161836e929f19ac4a74a33882e1322517c4170b8903f61aa80fc945b01242004a2b882e116a514c5150ac5289e024810e944b0ecc1cd4a2382c60be2510c21705ed1a6e34d8078943b10dc2bd4a1b88ba1532509c9330a9d1a5e02b86ed0d2d26761db85748d9b1b3403c467d8cfa001a4b0c4d509911b5602b83ab0d261bf436a4947843a0bda49cc19b039124ce26a865a921b08dc17b457d877a15f21a8c5f30bea01e4366835091ef11bc47b807891b7087c17b47d5945a21d20c2c3cd145d03f63d0872705b621c4434887710f603f42c388db0b161654511828710de214c5128185127205b43d0886d0a9a117431882f9070218ca318c1570272063a0c2c2870092061410481bf1441080e4d682bc81fb0b6c07e82bd039a21a4438820312c2214a101c87105b603f415e81cd10f621a450a858310ea17ac14385af0c6221b42908a1b02da153422e862c81fb0b6c43b887101b60aec07e858711b6162c2ca8a23050e21bc429816d040e251c024803f10161f5416580f881fb0aec16d87a10e4e24cc101890d10ea0a1c2d5838b070a081c0ac8143063e03f4035899d031d243649982db10f621a443885f1144e17c443487630f421c9c50e85150a5621ac4c88a29145621e2101c9330576036c16d887b10d221c43b187a10e4e21bc4868875050e0e2c1c2815902860c7418f806b0406214c50985150a4214ac436886b08fa062c27a84bb0ac1080e2d78207040601240e4801501d5243643882db10f621a42f8890d144f289c4bb8852921b17c443487630e4e287428a852b10d628a44868a318b9221ca514c76301d628cc054895110f1289e49982db10f621a4438872701ca012450e852110da062c25a83871452043a499c2bb01b60b6c43d886910e21e844998875050e19bc4368521143a284c2f588530b5e081c513804902b20e040c7813905f124ce15d82db10f621a443887630e4e17c4518886f143a1454290852b10da21ac33688790b020f341eb8853126628cc515c90d145528ce3b187a1146628aa499c4b5126528ce07580a905fe134c10e8417011924ce2d680e5009208141ff81b5126528c643d88710be20b6c4348a1d0a4221b43368a2c945f11741fd4a2d8bae21e2515c5cb10e5) (ReplayFast.packedGroup 6 0x175c00d4b59817a2d5e1d483a111f52d5622884d096a703441564b5187b20f6c4774b4f86720cec03549218caa194c19c833b1241260e32a86530aee052c4c14a73865629ca5a6c395078d2d2e17c823905fd2d260ab8562968f09cc2d1861c968b241c4154b438f5a0044007875291f3069c47c4b418886055447643cf879e12aa59fc0af05312cf62d6804907fd2cee2b98438967300440098038966f062c0874b3585921da2599c029005a128a598c09701220fb43cd4b2f814a03524b8c66912e12cb6142862e965719a458849758cd225d2594c50709e6226a593c5f116312c9605a868095ab02d456a4b238b6e15da590c3ef072a0f1258fc4f309392c761ce8b1b815a123a4c7c0bb131d2c6604b80950c392c5e55381ad0f5d2c361d183e693a327445864b15805200b439385070945274604d809f13a215aa589c4a707ae22ea588c4f70ca52c3e015802d0af52c3604d809f0ad12c2e01a803109552c26257850715892bde02b86e292030a6c480868e95e30b24160884c95bf13dc32d4ad9895e13cc5624aa19542212a56ac0e109512afe166817b06e103060608abe952b07442c14a7d95ee1702525c397143b10c41e2476b899a2b74250461b90220bb656a881e858f13544e040c18c7603020e7c3d707cd030632088d510061f1c3c1874b11562a5446982c9018221ec5428ad9058e22dc52581ad0ed21dac14d82ed10a202ec05a891f0ae219ac21583a10912233c34986850d1a1a0435d801f032e07c40e7861b14fa150e2a3814f0a9d0b1e32088d51156200c46980c110f62a141648a95058e2b7c3358851060626ac2a18af08e4328743904af190f6068455145438f8e1e0c3a58543150e0dbc1a28acf11192b7e32080c10ada200c469887b15b22a143e3874b152a19dc56f84d50c8a122c2158af095bf200c2b68ad9150a23543e487c70e961d34322865b1276107c57842c78c82234c54a82c70cd621444d581a115be191453388c90a021c8256fc66b10a226ac0d082eb0c8a196c4648a0b0e4315ec2bb861f0b5223ac1e142c78cee0d9446788ab1006234c43d82c70fca2b6454282c90f921f1c3a5874d111a12a406d8a5f09aa196c180893b06fa0a5c39081a110ce0ef42bd42c7858e0c04071c93313490306320880311a60b2446a8a9515be19ac42883030ed222dc06085150cd6214418182c9053202b44d581a10f921d3452a84fd09921334250865b086204f4035823901c61a9e32288c881c7170430f857681831904455880311a6235454a8adf0cd621440718a6706060b243f284870f061d2c455888d13560a640d180ad158e2c04259886706160304353867b0d5f0f3c253430b82f204cc2a440e385920c0c3e387830e96271c0bd89ab053215341b78763015e10941a2834703d20c2c07c86af11da28340714adf8c82234c4018a950cee235458488b715be299a584c6411006299c16487c90e9a13f432d84fd060224ec583c299078202b42504b058b922322581c8e7052d2b7e27e8ade960313f424e46958d2a05fa57fc43109a10b1e16389a2893f0efc24f4a51812e294257ec10b021a05040c84afb879a129a185c2c7061a0c2a536c30314d92b9657284c895f315ec3b085c495ef1d842bb4af589ce2bce05e848c8e430f942358037096e1c842a64af18d2e2bbe37a85e895db17244624a5f8a92151c0a6817d08d2297a575c34915d30c0c51a4ae7877e12f256fc2c915bd2b960b184d095c705f434ac6950d752b862a684250a9126c64d884a095bf196c180876895bb04ec05380d4936302b44e08298861b0c344d84adb919617c445e4ad985922a6253eca5114f92b5e2f1867e95ab14844064ad382f60dba3c8c791001e004c008870095a329ec2c14acf82aa147c4764acd8b1e15c2565c0110de52b2600887508f531ea40604ac7814212a222fc45f0a992b161df849886170c2c33f4ac38772126254aca9505d62662560c445094d2a5654a8abf8c82207a55ec3a90d392aee40c85f110292ae605c80fa81671a6c4768a87091a122c1d483a10d1e02cc33e4ab7817202c4347839f0cf92ad629084a8952b2a54559c64111a92ac654389a4955306741104a95952a299c3208aa911a52abe05e80b50d1e1a4c33d8aad8d1a0744555c01f03d92aa63208803155221443b589ab116e0684329857b121313544844aa98c821f243a68990954f024404a81f08493092412681ea954b1a6c34f88ed0d1e2a1c1cf89130d010e7e1cf848a9547122c1ce857a954317c44234a9f842a170254ec303153705cc1b74a99861a2a5e05e8298952b299c3208a8d11a92a4e009800f00752a463b085c0951f01041f64a8d936621ea545c4510d21296e26e8a5a95130e744734a8789ce138c33f4a8585920c2a53cc4e314f12a0e2f380570ded1dc63d987710d392a060d689da94ff169c42d49db8ae2276c14d4a7d82fa153a53dc1d303a223ba369c69b0da529e6232854694ef0e742ba4a7584e60db2185c30b035306a414b4997932e29ce5088652932f195411f82390af617042e283b908a6265a538c4d7091929be0d0857694db09cc160836c8f531aac34946d7812e024c2a643ad8f52004c00780110dc9001e1d680070dad29ae34c80e094d317244664a678c82191c44e4a658d621a7a531c4d50ca529860be8a5f8d0a))) (q (ReplayFast.packedGroup 6 0x1cd424783a10b1e1c24382801d01ee03ec06f80dd02ea29ec0f681ef035609a422246298b1e0f5c1d389f6855313cc33c4287835a0a6a07fc74d161e1cd4006800b0012017c16a870105b61bcc0d682dd0dfe0d9407f425381be03745a840ff8976003400580090c6a190431f82970e921b941198b9304a5017e02f874d01fe0d545ae40ff801a0024005874d00be03fc14386290e810a1e07f800d0012002c37e8b0f0e6a1cac3a6805f0bae2f1c3a480db0ed103fe006800900161bf43a88a390e021cac3a6805f09762e6c3a482870e2603fc00d8bc701b62cdc25486e50a422c443984287961e1cd40d689dc81ff2c3c39a802700560aa4143872304020f5c07f47698cda2ad439846298cd60e7e31a8748855316bc5b1406380c60782129cb970ead018e1308a1680bf003400580090e3e1d441cf805f0036094c03186f281ff07345034063961e1cd40168027001a002c004874d0e561bf42f8858907ae2d1c1e6870300c311741fe405f80c2017c0318a39067a03fa031c06301ff002c004800d005600a41548701073e1d44587873501fe1c9c01680270e9a1cac37e858b0c521cc40e787690e060ff420183cd078e290425a84a7089e1bfc29589a512c21b923b4cb0f0e6a03fc393800d001600243a886fd0b161cac1cf802700562e641eb8713140e1c3e0e68204839f2c3c39a845d08fe1c8c1d381ce8c5303fc393800d00160024395874d005600a415487010c6a1c3c499874880c70e7c006800b0012018402f802d004e00ac1808a390e9a1cac37e870106821da42f585fb0e5e17042df82ef043a018c33487310a422ad425389a701b60f3438182bd07fa0784314820880c7002c004800d14721c041cf80ff0e4e018c329862b09aa1124387841b09ee1cc23b4cb0f0e6a12ec006800b00121d442c5839f004e00ac2c181cd040a1da43794b378a5612a21cfc02900560e7c59b464d8c9a122a1cfc4bb001a002c0048587161e1cd407f87270e3e1c1400e8b650e822efc38985af0e461bf41d3891f0462069c24780b5017602f45e08427085a0e7c1f6867b0d12010a5e0c7090e0a007433f868f0d160f4633d804307a20fa25dfc587161e1cd4006800b001206b45cc86fd159a2abe1d483a1161e1cd40d687090e0a007414d81a901762aba5cccb0f0e6a06b448f4b65961e184c2d98613001a002c0048587161e0184016802700561bf42d88b65178e036c15d820104ce0a343a6872b0116021c2f88ab5078e03ac30e873108ba12d41fd4b65801a002400586130dfa2c3c39a8061004e00ac5dc8bc504011c3e01480270a42269455a854916ca1c3a07fc00d0012002c07f8b60962b135433c40ff81fe00b40148507094103fe006800900161d4407f86ff0e3e00b401487310e562e6c3a48b970dca145c4dbc9b7138d03fe07f87389403145c25440ff80160024006848700be00a401380ff021e042c599815903222c5427989e98e9218e437240ff961e1cd40148027096212cc391872b07ae281c0e680ff13d11d1606d84aa81ff017c07f819102b60af225dc00d0016002415f875114721c0425d82c50e3d12ee006800b00121bf4006800b001212ec3ab8751057e28e438082cb0e1e0b243898b0f0e6a009c015858b0e8a12cc5cc87230e560a1c1eb8a0104011d16004800d001612ec3ab8751057e28e438082c90e260b2c38787450e6200a4013810f166605b439584d5179215225ccc00d001600243a88b0f0e6a162c013802b09661c8c2d8872b07ae2804102474589622e6225dc4bb0e892626272848a89770afc014802b178212ec39882bf00520034005800900562f0c154870105921c4c4c48355177d2626006800b001226245b0cb9b0e912626006800900161bf44c4801b178e2d843958bc98a421d325e3cb0f0e6a0af45e2c1cd12be1d325e1c00d001600245cd874906462efe38d86410e9912ee24382bf00520034005800900561bf45df875509761bfc1658b36977f0afc014802b177d2f0638f8bbf858a2cde157871689772cdc25a84ba977b13245ddc4590b7d2ee612a828c89771c8c01480270e5612ec25b83d7031627a64f484aa976f0b5c1574bb58d7e075a5d8c24b17612ece0ca8296976309141b64baf8a9e10fc2374bad805200ac5d5c329056111163848705003a16142c1844511da19fc5d4c3a9174f10b424544df89be12325d2c273174711ac30e41a9862206a2115c311052e08ac1b640a3816a028a5d0c31302f20dba5cfc21d05fd2a5e1898a96973b14bc1e984a6973718d43a64b9985ce2cda5cbc02d00522e5627e84a0972702ec384801d134a123c09a842917230c645c7c6850d9126263358988962b0024006800b0eae12c458a4b378052009c59b4b8d8db60f7a5c5c5cb00352e2601780f6970f095c1454a9d868e2a725b0c0db16c12e162fb852f0ccd04b61b8812d06d91096211842509152e0e5bf836f170304bc095848c96ff04d45bec13109192dee4e0836c96f318741b4854e96ef19b432b4b75835e2dce188829696e308742e04b6f801a002c00484d509ca19e43ab4b6d89120a6a5b5c29b0ade12425b4c1770a9d2d8e013802b16c52d9e0b4816305f52d9606d816d020d2d8e143820896c312a4395425380c2009c01582050412094c1464b5f84e607aa4efc3d713bd2d76320871a96b7) (q (ReplayFast.packedGroup 6 0x273e04f809900fe161c2ca89830f3926de29087ad00f601f403f852b075a026c28a809f139e158a341c7b10d061eb429087b10d061eb403f807b0a76162c04d809900fa278c3c489b7093a03443c884a901b6043425389e5073a15c40d682df0f191a0e34189d093c701ec03f87ad0a7626dc24e80ed00fa01ec03f863f075a273446bc05b00ba196c26688d706522b724dbc07d00f601fc3d084a713ca0e744d0848b09ae267e26483ac932f14844e3499181a21272341c58b0d0627324c1c401169a100a341c9830f32027c04c86690f7a257c2c483cd07ae27943ce839d080215c40ca8682930719b433789e30f891a0e2b6874f013e026c047820b0cd2158c3de85b30a2a17c44af858903c6199c0f683db06961a0a4bcc3b70b7e115c1cd496186aa258409d88f292c30b54156494b86520bda49dc8eb14392486155890f864a0c9c03548fb8d0e1bea47cc2f905fe052c11c806a91c304e409247818ca61b0437bc32b0ca9193623f84af0ac115ae23f866f0ad517961628315122618dc14b864d152e08c407f842b00ae1bdc2f2476996aa13323afc7890022004c00786fe8e9b05e427385488e83051c06a473987e6264a138c2710d390e461c884a68e6b196c1808372801300244904731801229ca395c009169d1c9e0048b388e4700244a5471f8012260a38dc00915251c5e00488e08e2700244cb40838012020a384c009146d020600480808073002401c470580121e02042c009010900ee004803a807b002401e46cd80122842360c009141d1af60048a048d5b00244cf467d8012264233cc009127518a600489788b770024487406b801201aa276c0bb02f6073c07d8ab10d1600ba26fc14b027e0bea26ec4b301a912ee2598108888b10c420d4421847a0a32202c2d115a50f3e09e81228727089c12042a986aa19043764269846e0882124c2d5070907be004875e83db14c41a6866683cb14842a340ff87520e8447c402d803a009c016405f8956110c254402d94f623b40f5822f0cfd009e0e982490b0500760d581a511f500360d3829a80170b6c15e40098e720024006800b0eb22c3c39a84bb01fe1c7c0058009001a017c01382d70e021d4416f86ff005a1c9c05d81cf0b16078c3848705003a24ac24783a9074e0e8414d81a703ca0c4c5c186c102ea2cfc1b980df0cfa091c47641e58e121c1400e868f0cfe19ec34580dd1711073e18881af053d06161eb80f98a2e129a016c00d001600243ac8009001a002c07c86e500be009c16f86ff01fe1c7c01687310a2e2c544e340f9801a002c0048b9716c100b65878735001a002c004805f004e1d442c582d70e020b7c37f81e301fe1c7c25d87090e0a00740168b330e5612bc39183d7140e160412680f90dca2e5c3a48315167e2ecc0eb86bf0d8619f41e7892b134e054c03c40f9934e14ac3a6402d801a002c00484f30a0e27a2014ca1b07f5009e395800d0016002437980ff0e3e2c3c39a802d004e03e43988029090e073c37f84b902f618a438181e5094e06142a641e58e5603e45e4873080530024006800b0eae03e4398872b0de603fc38f805f09762c3c39a81e50dca2e5c3a4802905b21c04015c1ad062a0a5a014c00d00160024379871f00be12ec3848705005200ac37f82e902f62dbc2a782b1138e18ec21f83010a42148c3b1836f04d21b341a941e5801a002c00487310e3e00b40148517134e1c0c50184b3136e1bfa07cc00d0016002407c86e503ca1d5c006800b001200b401484a10a0e18e43a441e5961e1cd4395800d00160024379858f01fe1c7c25d81cf0dfe07b40d681a50e2e1d44495825303ca281c2c181ef09be1d245d686470e3507be58787350b1e1c24382801d01622d44134824f03de03cc1b841e5961e1cd40d281ab0e121c1400e81d303ca23b434d867901722adc26e867e83db2c3c39a800d001600243798acd07420ea42c781cf0dfe1cac07f871f09761c24382801d1256094c154858304de07b4124848d11da138433f42a98e562c3c39a8253001a002c00486f30b1e24ac3848705003a29ec06e8b370e99094e06f825283db02e40f681eb01de16ec129c52d0951073e5878735001a002c00486f30b1e03fc38f805f0976073a07ccb0f0e6a003400580090de6163c07f871f00be12ec154872701f2073e16c8701035a2b3448f8aae81f31cac5878735097e14fc006800b00121bcc2c780ff0e3e12ec37f875112560e4c20285830bd603e406f86ad04a606940f681eb01de099c13985bb091a1d0427681cf0c5e19a43a440f9961e1cd425d80ff0e3e003400580090de6163c3a8853f097e1bfc202826f0e56160c1c9892b0952108407c8175088a1ab6301874c84df09bc0d581ea81f31cac5878735001a002c00486f30b1e03fc38f84bb0e121c1400e80f501f202e405885bb06e207ac12781a516a116ee58787350e121c1400e826f04d207a455e8570884314c43a6440587261cac5878735001a002c00486f30b1e24ac07f871f0976074c0e88253095210140b7815501f2079c1b8440583a607441298b0f0e6a1c24382801d11da2d4435e80b1091a123c07a83a902ea2b5c27742538e121c1400e825287271cac5878735001a002c00486f30b1e24ac3848705003a12ac503858101be03740e98a7b11da0e841c986ad084216ec2024679961e) (ReplayFast.packedGroup 6 0x1e360a383408ef7096c2e0477180b20044009800f0e910ffe1ff8401086a0f2238dc04904111b76130807b80b201ea03fc07f1169183e02c813b00d51836306808b0c1d1a5636b8a5e803b008c00e40ff804603fa341c03516a119660198a7a880f101c4bc45a781262b8a160c7370ee106a616081a88af3116452244b98b4e29321ccc59313bd09a601a8b4084170964554409b833609a204cc0590022003c00986fc811f0164008800f00261d5203fca69118d01f602c895c80f7004438d405b91aa2ad444540598f92023c3d8820b0f3a01643e085a90b5a01fc03e809a80b3016403f807d00f6016c3c88099058a1f0204cc099157a235c3e2808f0f6215d41ce839909aa122a1ccc07f00fa01ec02d8791013f0684569405980b21f0204ec3230cb10166105879d011e1ec425c878d0b5a016404cc9ed0f4101663cc84b90f1a023c3d8820b0f3a16b402c87c50d061ef404e809905b627d43da82070f92073450a405d83420a5a02cc6950f5a139402e8059090e192c289808f0f62082c3ce85ad013e02641cc88ff091512e625c857911ae1f122bcc4b90f3215e4341c09f013a19ac31945798f9212e40f1805b011e1ec403e807f0c2218f453e87b8897301fc03e81e304161e7404787b10b521f2404dc6110f4a023c3d8820b0f3a016c31e86830f720fcc3bd405b94361e642bc87c1011e1ec4105879d0b5201f403f87c90c221b7404d863d0c6a1ee43e28a0300b5026e3da87bd0f9217c43e086950f5a027404d87a50a421a0c31a866709721f141a182e306660e0a36ec20b0f3a1f241f98a108af31f0450d879904161e7404787b10d2a1e943e48683155e0efc1d987a1143a12e436e82e3037615e250ec7c10f4a286c3cc86950f5a026c04c868309720b8c0628a65020d27b604787b1041627b246bc20b0f3a023c3d8857511ae0efc3d04a1b946e023c3d8820b0f3a0efc50d87c5011e1ec4105879d143a15d251bca37011e1ec4105879d15aa28762d483650f922b041948a1c95ab1e943e087a10d2a1eb4105879d013e026c04c87c90d06148455a84b9094e036c16c83cd07fa2c740834579811e1ec42bc8b1d055d235e04787b10d2a1eb427288d695a7270414b4ad18cee194a560c6950cee195255ec08f0aee1ec2105c7c90f6a082c4d387a4815f02bc14d4ab780820b340f84ab18ec20bda557c08f0aea1ec206ac01501a92a4e00b812280b7023c3d8807d00b6170432d857b03360c8c1104a6581b62ad24ebc3e70a82269a4e6c0d1133f0b94157408f811e1f22492c19b038d0c6e5c7831a91f724941fd4795896612723c4c0d1094109d61b78373048e09d23a7c0b909190e661e686950f5a01f403d807f0f4a0f1c2538399133d181e47d86068e0f0c8c32d408f8c82023a105c69515261eb2047c795139a023c3cc832304150eb62158b90841715b4105865a84df005c06a408f8d2a1eb43e087b5075a17ac2f887bd13ae180c300874f011e1e942908683155e2ac42a6826f01da12f41f2846f0dbe299434d426f8d2a1eb43d285210f821ed42c583ad0c02180c2f887bd0bd6275c3418aaf156215342a4808f0e0e1e2425389a70afe1e7423784b30b5e1b843d0878d04de2a1a558c58b0d2a1eb43a7808f0e0e05e40b9869b0d1e129c2bf83d70f3a16bc3c6826f859e09ba557c6950f5a2b840bd8789094e0f5c3ce84b314ba1e8253bc42d084e153a22fc52508bd0eb634a87ad0ada1d3c047807d00f61c1c03f8aaf06860d241a6834b0f2a1f043d28521095218d429d863f0f8a18f41d6820b094e1ee426684c90242106436e8a7703260bdc4a587b506021e445a882c501420a62557c6950f5a199c549c5210f49072610482070332072253bc07b00b229dc00a821f024529de03e805b0dba04841104a738a56269a377c10f021a029406c427184da09c205fc0bf02fe053c56345358d0e1bbc29a4a6581be14c42544a39888e2b0234ac695146f1f1450dc6350f91235e53b848a8d2b1e9446b87c10cd2286c3e4807d00f601fc29586950759279e20c84c891af279c32946958136279c04f8a1b0a2a158c34a87a10962133446b865b0f9201f403f86410f2a0bcc30885c091af132403f869111ae128234aca1b0cda1ef43cc87c90d2a287632087948d2b279c32d83010136027c28a85630a7e01f403d807f06521e4416289f513461e2425a87a50f3a1a544bb87b48d2b14bc298874f011e19942fc836f17061a5250dc66d0f321f244f3807d00f601fc50d834b06920d343ca865b06020ca43c882c5143a28dc3d080ed0e9e023c14c8a11096a1e943ce8ad5173a299251bc4b1142128763c489a30f420a64056849d0f4a1ed425789a70f39279e27b89e694371f2403e807b00fe18f433387b90c8218fc2f58795075a170427b865b05e613342aa8a10942f0f5c2c44a118d061e924d1c2cb134505c60b88548941f0ccc32d4a07845e0db2502c61716f5280e27e89e693f3048417e49e981ca041a18bc317052d279609589e395ee11ba4e8c6e108dd267e28a8517133d273e180829e936f0484268496389aa1232341c7b50e9e027c04c808f0e0e273c4db8683134e1e744b187a10952129c1e683d907b62794200839d0b5a16a4247878d0f7a2b1c2f8866702a22b42341c683041627324b1c9f90b520efc3de89e512c5)))) (q (q (ReplayFast.packedGroup 6 0x1c543864b8997121d221ccc83f1076211c1cc884a988f18f44624c45818220e2621c8c90b96233a619c63d1091042608482e8979730cc5e54c418cea18bc2d84c3f8d220e5c0424c3d8f62201246bc8d710291dbe16a876e97f730e45fd4c3b85ca0ab261cc3f1086a120261bc9a71111305631e885f182a22e261acb5b0e91293e527874898670bc432d8bec8efb004c007877d07910f3e1e7865a98433084618c6410c7a20c2610c6a710710de60538c20844b0fc421a83ca80fb01f411289ed1639097e0db824080fb08944f6801104b601f412f8573033d097e3bd825f010e30c41f9801506f130c60438019002a0f14033812317950de624e8c211795097e112801906f230c42b9825f0022047c0b484cb0d22104410f83c30b8216a4308425f84be08640cf4c3186f208944d08c3102d22c72618c4cb023e2c72614cbf111752fb65f78bec86f30894614857306f21a443bd801102d21dec4bc8010985f2664616c641106d30ae41a882513461f3a3bdc2630ef50de61bc8c2d02d230aa616c4cb022e30ae008807d04b6067a614c0190792268403383789847235461188b6984f26645f64c2591aa308e2eb88ce981f19bc317437986f22fae0b4816109950de600a8c0e844b0de45f5822507e6022400a8769093a308609d8122844b02241bc808b002a30842b98c2308a211642df8224984728cc044808b002a08963b4812300ca089415c4c2181120de400c8015078a019c091876898230fcc24e4beb86f2022c0448019073a30442048417089211441e183f306c630745f5856106f6158a60fc7f9105e211c5368814982f042c086814101b1304e43989bb10e130461bc8c130112022c1b18573073a3044264853708b216fc60b83bd17d6307633c865a98370cbc60cc2d50555305e00c83c3167e067c0348224982302241bc8c13003200542d48c11078530564d3888498270de404489a1002a00641e48c1180ce303e09184d086f31da417a83790ae60ae2605c3d713790de63b482f10cb6302c22889ff18110dde1bc83770c5d30361718b5298171da417884c9082e196c604cc01118f2fbc4634c0793122352602c63d120e212440b8a350fb92ff65fe881e980718d445f4c01947a23525ffc571116d2ff640189d9116d2fee33a862e97f30aac15882d901ad2fde46a888b0a4222a25f1cbe311012fd6450852111052fce46788870a4222925f8c5c911712fbe31a863711912fae5f58bed91aa231e31e88c697d718d44c4c8ab131221ea15cc2b9033d2fa64448521114d2f9e32d8653064619da5f2c1db033d2f8e290889e97c30aac15882e501ad24e643788730b9221d203fc93900fd1f1640c87c5102d2f7e45988cb0bae23425eec32d00d52f6e31a8b9696b72d6c37c4bd980d62f5e20885be92bb243c4ae4bd582ca057c17f45698cde15a25e9c58b0b0523e60e681db118223e42c142e183820b841594bd183a62f3e2ff8582972f00445cb427b84f62f361ad838a870b16ec19a850309ee1c2c1aa811f070a0e2416e818e97971da434884d0979312840568298978f08542e246cf8d16010a1a9c6cf06a529d61678a74978b058c17f8a230472088a5e1c2dd05792f060ee82bc8aa315542a88498977f05ec4554b9997262e625d6c35505f12e6e33c865c971f2e3c46745538aaa154c3174b9982d211641318b97801e004c39e4b9388b205a41318010957305d455c4b8f9192172445b4b8b8b961fea5c4cb8b0e5d2dee009800f00221d625b7c5d7117d0a36103820504760a325b2c06b16c70f0424c4b618962141424e4b5d806e04325aac1c30af52c362128b0c96a3189c120432f86620cbc0354b4f899a132408d841100d528861958a20969b1f74168884896831954329850f0e55086e10d8010967f076c2db4b398c4a1592599c2fd02c2049258ec35f00212c56190831f00d52c3e32d8af7865a2b8e195806a95af175c4454ad58caa0cac3664acb8cd21e02503c233140d2b26304860b001d23e62c5859f0ff1016602c88f892430164490478180b21e02004c05900111cc602c87308e570164395472380b21c8a38fc0590e3d1c5e02c87168e270164389401180b20042007c059001d004e02c80128d9b016436646c180b21b02356c0590d5919f602c867c83df01640f7467980b219e2314c0590c5116ee02c85ba808f0164023406b80b201aa560c297053615c4098842b0d252af60d78233052d2abe02c84ff09f601aa554c2c3167d29f602c80131591243e02c890e93c7151c18589e294f7016403585bb081a1322534c059065a0cac178806b0b7610442674a5f80b2004c5654a2382d2288a284c49d094212bc1e2450580b21414284806a949b13ec2684a45946e235431c889c946f18d431f889a943b233431a88ce9407280c32989f50caa0ca450dca57107128562e285bf04ba0882508c0590022003c00986ec9407194c53389f580b2140439586548f43057c3d049ed82d225e24efc59d074e0f9a4bcc1610999257608d82fc91ff085c2e048d78bf6205a3e4c7c110311f162e488128ad3062c2b447c18b92205a3dec28507191ee60b280aa8ab3156431747b58bae21123d8c82d035a1fa23d6c0650a251e962eb882c8f4302a4091472780b2003c393442f889210bc241479d9342134c264813f086e144a3ccc0490215) (q (ReplayFast.packedGroup 6 0x23e40354c738776161c2668c730c1e029c0408c6911f306dc0cf81cd11f2160c45e48f9839a23e42c1882e91f3190447c88b698d70e74640853918d6323e060882d0fd230f4566882e861330842da83f3190e1274644841707760c24646c60b185e2e5a184c5c118d6086c645821106121dc2645c06b044203240414c6b81a6032c0358a9f18d532262648c7909a1321e1e489a100ce01a42648c8589a228fc641c01514290c260078a5f142229f43c886f906122cd2640c4cd18ce183c0538c7f953e020263ec88b117e269c4324c7b8c8220d263cc16306f131de2da82d7176e31d60fa82bc98e70fcc1f88560987320b41a488449813292c1e28437099123ae41b8349109d17be0d6881c85eb13f41f142b589e60f8a147c28f0be217bc45c428f917617ec461415b8a2a134a03ec15b00fa0a3c2dd84f70656195415a82b986aa19da147c28f02b62fb41cb85c50ef623ac17a84d302d20ae23afc48b12710ad6147839702b601f415a8aaf132e01f415a84fd17d90ad6147839702b601f415a85bb0ebe265e10b85c48ebf01f426a839d0ce10ad60ad828f072e0ad426982f511fa2fb2354c45b00250ad6147816917da1dec475860900250a3e0ad807d086e0a3c27e8aaf056a13fc6088bec89ff16ac2d783c48927221429088a2856b0ad414785b3077e16da15ac15b06aa01f414784fd02b6125c4cb83bf09e62abc27f849309aa0e742c386750d5200dc1b08191056a27dc60482170b8a105c5bd875f011d302631e8c548d53022c61c86a8932f056c1aa807d086e0f141f883f5051e2abc27e849709fe13cc249815b09aa19d4354836103220ad460482170b8a105c5bd808f172e1d7e5a189970ebd31c62e2841717b51ce62b886f8851f01f40ad8437073a0f8c4c985730b5a16a414784f900d61ce4608c77b042e17042e284170c211ce626a867189163042147c4370e721dec338828e8af30bd4269428f86c20d5414785790a26046c269841718df2f6c3b8473986aa19dc5f686f78dee16ea2bcc5bb14d2085c120437b89161d5a0adc07d18421dec0ad837b0af205a4009415b80fa1ce4279815a98db116429d473980fa13541ce848b145d19c626085bf08b21842249c4930e71056e0ad807d0ce213f4632cc650c762aca634c0c118cb266441b46718ae610dc1ce89930b5a16a426a8b5b183619c433b89f50a250dee00b841906f5317e27c806a98bb002460d8676982321cc5e5c63d10f519c60a4867096b7030457fc48b104928ce0cf8082945f2094320887a8ce3052c158438d85b20aba15cc4590025056e610807d02b6130462e8169057213cc0b485790a750ae61f185790025056e610807d086e2c8451983f307ea0fc457f84f309fe125c27e8aaf0762056c15c8089010e0c3c3088a9e857319c415c826306c60ddc61a800f082e16cc269828105b61e840858631071a28ae11c85c486ef0854517801085731dec5ad415b955e13f427984d50b5e0ddc305860902b60d7450880110ede03020adcbcb02b60c3c15a8215057206dc0608827105620843e7899710710dde5158a9f061e2f2c1ad8b2d06ee28441ba82ad01810c3e0b2816101560202184c30f0612201a5adca2b153e1dc40078b5a97970d8c33a86a984c61aa2519c437149628cc1e24b99891621ba57fc3e3134228ce00b837b86f6134a3aac48b10f10dee09f8161024501f603e8bcb06f61d542b9877b15fe28cc1dc89ed1732316c5f54b998ef624645a784cd010a085c17885c10482188c3084aff8cb60cac19682ef00d610c42e24a3397961d543bd837b00fa28cc0b48c5b15fe0ecc5f54aff946605a45e5877b189e16fc22c877d173128ce5e5837b00fa279c48c8bea92f3243c158475586f62bfc3aa89ed06f625e46328c5b179601f451983b117d70e7c39e4a339496134417a85c492f327b41bd8bcb00fa279c48c84cd05e2196c39e8083010a1df631a87708eab0dec5e5807d13422fac4db84c90eaa16fc5cc845900260e7c2e282ef0cb51d5613188eb01050dee5e5877d0ef60dec4f683c112f21df41bd83b900fa27b45e5877b146615e40078755142128ce3bd84cd1466048c376813d0cb61d5631d874886f72f2c3be877b00fa0dec0b48579002624ec1de87550ee225e660e83628eab05a431d8a1086f72f2c3be877b00fa0d0c1ce89e712760fcc1f885ad077a16a44bc8a330de61d4400d837b0cb630741808a750ea928ce519800e86f70d0c3ab8749010a1bb43798751091613945a185630ac205b41bd875506120b3c1b7493b989e317c1e1477d93da31943be865b0ca60dd41b1477d98ca2f2c3be89ed18ce31a4007876908b20de4608893a98d301f45e5877d13da31a41d88c6b93321d22634ca4b09a2048c0328a14927724ec2df4c67899213345258379182131963bd8bca98c70a644024c618532207a3bec9a117d631745de89a10efa134262fc0691429317613185be97972f2c6104aff8cb60bc4195832d15fe01aa31bc7490c6e1cba62dc00f08a226da62cc919187e132262bc8c910ce233c460846d1119302e4628863117a302c44449f790ce200c460888d13ee1f9262ac85f0ff622e444289f70fb9314e242845a98a32e5c3208a10989f10c41cb83c2989b20d432088d295672acc41b4c4b8c82209a4fbc3d713ed312662388d28e1b) (ReplayFast.packedGroup 6 0x77e10c807f0cb601f4026821906120adc5458ae509a201fc30685b305e62f9c29b801103b207e40ef42b78d4a243210cc04d01d60e742c38573061200544c885ab0b5200dc5f68acb0cb60c04195832d0e2e313c26882f3033e073425b82b70576305c4fb8c0b18aa26ec60982191029264602683090ae62fb45f3865b0656243429b853903bd243626484cd0862046c0354309809a316454589b70e5e18f439e403b807200ec18448f591ea01aa3edc04d11ea2d3a39cc91918691c26398865c8d4b084c17b832b00fd18de2e488448bdf084c0cf443583ea09921f1c5ef100107e60fc826485472524392421993461f6a0ffc21f05fd03ae026807d07c603ac21b8497155e07de487890d12f103ae02683e3073a07dc1f9849503fe292c4db80eb0b0e16d410c81a103661ce210cc5b5133e12f2075c3e303ee0fcc026849503fe292c4db807d18e603ac63b41ff8ae60f044bc41f794760f8c24e80cb01a601344b3807d0c6e293c21884c90e1201341f1807d12ce264424e80d3019628ec31b8a4f0862132452686310776011c2da8ae5086a2bfc0d9821908b203ac0fb86a5055607fc62041f78b6a0c741518c4103ee0af2527c90f00d60bdc1098217149d18de2b983c10e2e243c31b4aff983e0f04487806b05ee085c1098b8894770f8c026896700fa127457f80cb132230fc51d8a4b0b6a011c6048ae50a6e086404182d718d508660d980110432076413e82f70546080251dc49d0196034c1dd8a3a987f2bfc06580d3183f16c41dd890f00d60bdc1098c3495ff032c06983c11477243c035863785ee085c109863687c7013403e8a3b086e0f8c4c9890f05f2048457f4a3b809a01f451d896717da26dc4ff8bea83bf004410c81df033d2eee4ff8085160316fc12e861095ff15cc1de890f05f2046c5fc4a3b88622684487857305ee0be44bc81210c1e085c1098c3e81d72eec0754a29811628ea4f0c08906f1133e12e8b4913c1086e26788be809b01342b9821b18ca13f44c985ad0b5213dc27e84d5073a2d6c27b843718b9275e31d8afe920b230443388ab0c3321ec446848b07ae275a10dcc21009a3194329865b120a0e742c38a290b56086c1e08c4d0ca6196c33c86770e560c0430c8641104620bc419882714db17c44bb4619919e2304433888d103e28fc42883d7053202b458083e907ce12c43f280f306e618642c04a298ca6196c48285730b6e187c33489fb0b8210c462782390e561c5c09e84cd0182208c4178515134e209a482c3010c960e7425f83f307e20efc2d683bd0b521cac33c8677189a14fc5178a2918c610942f88c57183d10966318a590c821fa441388051042122c4d7813304e607b45a38373084a05fc48284ee9453296451787c70e9620e446788c11006223440f885114da123c14b8273068e0d1405a81a306e61a0c0b68a29094d31ce258899098d701ec39382bc98cf123c43d4c638c8220ca054c0a90071315e4178349108d2eee0b38bba977b315c4694bbb82be132a5a4c41717790846108827984f2090258fc41717752ace4158521104d28fe40f82c510a128ce3208b9694630b5c155493b8a82187210dcc4f078624ec2df85c504ba019c00a821b0112184215aca110a720ad42664a11882e14dc26448f98b821b74519861090a708bc30e478585b61c121fac87110d2269c42942f58dae1eaa12fcc2b100904ce24781330915013612f82f5009a0fd40448ae50d221044525865b0cf20fcc1f886530cee14e45a484cc87eb097c17a804d18421e1447c865b0ca6319c18085550a6e2c7c0568c89028e1044525806b0e560fd411e823f047216cc2e086dd04020afc630864118c523e6610825f05ea0f244d0806700d2134464181228f0b308412f82f5009a16c43c283bb0f4b194c60e86768f0b0bd4643476f946221ba267c4e51141086e091821b08b2133a12ec5bf04ba171212fc04d04be2aca2a9c1b1033d0ad6043861118d10abe043861084bf097c31d87a484bf18ec41941b7837a0aaa08ec6730ace055c0c6404d80fa047417a81b709fe16bc0338431009a30242688c890cb61ab451f80a918ee282a0dbcc210b6a0fcc08e82f50ca618a432d861f036e0eec580872b028e0cf4124c2390b810476610807d073a047412f843707c6125c55782b509fe0a14647832f055e187c12442af991e2a7c3b7425f823a30841ce82af15ca10444d08a4b09fe0fcc2a986230b7a1e14647825f09391e160c1856a84bf034c065832f00d6097c040455398420abc5728a4b07e6104427f89a1073a31a4266849d0a72323c06980cb11f10abe61082af09fe16bc03380690862321460442af9842154c1574309857e0af2157cc210b6a0fc41f9811d036e0eec2e0849d1912105c1108c8b042208d411b8a11181e306c0604221843617020dbc9a10b7d0476610839d044210dc1f18497155e0ad41e284ff07e21e14184811d098a16f464781b7010203a405541b7836e067c15b82ae823b2f1c040811d09a62fee0b380aa861319d418447858cea0c242a9c60919190c263c2862e8443308418484ff0b5e019c0348431009a30242688c8915ca28fc00a8ac90b86088424e808b04fa154c5fd4c69822e047447ccc7f00d50c2661085b507e6161c64383bb093a32241848c6b0bd616f430f8c730a7231a4065870901a6))) (q (q (ReplayFast.packedGroup 6 0x116e1b0835f172d104e1c7874b0f8e10ec209845b079a161444686590a46269a03ec5ab003209842bd84df0ec22b2c03e81b9033216ec329865b0c4a187c313832d00d610e4204826505e213340b4853a8543305431e849284cb0bfc132811f002101f62d58261003215ec26f8761038a08fc32d89f9054212dc5b384c31486004c1af807c89bf259c0e185ba85430064130857b159616a42d58587038a08fc32d86550c4a187c15084b78c7a1cba150c1c5047e1d84150837b096e137626282fc896f0d7c026437b838a08fc55842a18826116c1e68c1517ea26f4249426180320a845f68261096e121439e837b163e13743bd8169172d09864ff821f04c2104420b85c1037201ac308811b0ef607fa25bcbed054212dc58f84dd0ef605a43be44dd963e2c0420c84c1082217ec27f44b797da0a8400c8587143a18d445f85f10b060734242837b17761d242088417043e067c0dc85c1169e01ac308877b09bd0dee09083ef1232134c608877b0822105c035837b001d121620c839b0b7e115c580426193fe087c0cf84170b8209843084435899a132408d840d00d50fc60df857a87df048448c8b4b05f2134c557822702960f2e219851287932abc25084dd09310ede11382ba85f723c404242bb8ace0fdc2b242a1803216ac2d48bed0542230443382bb044a09e45cb83b7044a09e41e48b9680fb1d8403e81c485430bec5f682790b5600641e5857b037607841f7816902ce288c15082bc87df09e4112877c879709e411287770b8a131c3be816905fd0ede2bd81c3076d0dee0b2837a879315ec08f8761079207141b081fe879308fc17e4393801e29f217dcbed00320bec2bd81c307260ede08f8b4f09a610441b08058872709e41128c6e86f7052405542fb97da16a42d580190b0e15ec3b085c10bd618d44ec42798c162dc213bc77b128d089e27a8c5e844b105c30485be832f0d545e1413f89e61262091c4990942034425e4109834607440cb40eb80d21eb203ec23f05f50136009811f09a500664c8804d134203ac21b83c9076e04242698503002e13541ce807d0246022400c8b010ebd00664c8804d134203ac21b83c9076e042426980170a0601f4091808709ee16ec26a801911fa08e44974019879616bc1e48019073a161c1138b5b00121cac5a881a10ae22e6203ec991009a2684075843707920edc08484d30b760894590807d0656265c08f813f0b66183422d801304ee10d209fc991009a2684075843707920edc08484d3023e16ec1958225164201f432a861f0d520bda084c0eb132213541ce86a504f1013609f804d002e03ac1bd8503072e0edc2698123011204245808c2082132644075837b09ee04fc02683b3096e10dc2b98019072e16ec00b8503076e134c0918089010e0e4c0ab87a100fa16ac01b81e1057a0fbc06c810887df1cac5fc43938c5219e42db8b0105020e4a1bdc13f01d6264426a839d04f3275c3aa413f827e15cc4c883b701d610dc26a807d0d4a16ec28184f70656195433b8279090a0fbc1f889bb0c1a267c1d9839d137e0dea242cc4f078612144cb83950c1a134c22d811f00251a96075843700fa1a94035811b00b1267e4cf845a8d4b01f407589bb17d90dee1bd811f0d4a02021bdc01106f504fe2b98991076e03ac21b85a9189e0f0c1ca84d3027e047c03589f706561954312861f0d522d424fbc9910b52313c0758437076e134c09f806b132e2fb24ecc88b10ca25dc45f49bb933e265a354c20f0d51264607584fd155e26445f68397132e31924c8c0eb09fa01f4026899117da2abc2e2899f898a2d2a4c8c4fd155e085c5f6490d962a0bea3edcad7110d0ede07587db0b760edc261807d169630823edc3b717d91bf62618b4b155d0ede37e801901d6130421b839d11fa2c7c12e83b70fb6243450a80650472144c580892f93f61952486c4d5042e16ec60386350ea91f6e37e80eb09fa23f4557821718c91bf607584c3086e01f402c804c8d4b084c17f43b78a6e14e400943998732212213ccb1504f201aa075c0eb072e0edc26443cf9672158a1dbc0eb072e005c1db86a509a22b941e746a581d60edc1cb8219184d0ede35280eb072e1bf4268811b076e0ebc3ed85b0920b202c0d687ee91f3196c1da8ae28fb703ac1cb86a504322b941ce85870dfa0ebc1da87db159614ea47ac92f03ad1f6e28a8537182a241237ec0eb072e134408d88f50d490ede1db88f48df30c7c13cc20f04f11bce456885b134e220221ac20f086a0902352c0eb072e2fb410ccae51692077e12e801281d7077c026807d01d61a940ef804d00fa236c075804d00fa196c10c46a583f210c457b85fb83f2131c0ff82ff042e0874035814717d62fec62d4219843226dc5f544ff9602086626382f883f3134417985c481d7077c026807d099213345a78431082e085c07584ff05ee085c08f8919047e23e2075c1f901d6077c0268b4f042e133408f84c9082e01f41ce82f7123208fc10c8a471492004210cc7010df21bf437981ad159907e60ef804d0992105c266811f169e085c2e086dd0ae61f6c48c85ef0e92020c63841df83be07e428a82190b5e305418441d983b20992184c86711820aee28a89a71119086610c80eb0b0e0e745fe863d115e205c4ec87fa856f1fe42fd87fa83f30134184807d121a084c17b832b17d9) (ReplayFast.packedGroup 6 0x16e43098635090a207447586670c02222c2b484a917060c6c33f836f029a23b20d5c8eb090a2072013c07d013a16d44d0802716562fd4595840d165606ac16786290bf506ae59581ab0c450cbe314883c845f05ec53b41ab965606ac04b8093012a1eac314854f0f2e135439a41ab8b0e275c0198b2b07ca184c19781ab159a0e8411789e90a421494293869f0db60f7432f8580845f00cc498864b0b721214503822f13722042197cb2b065d27a63148842865f161c1f2832f13b319045a249b986860d24415896711c728842dd4027804e300a352c0190d49009e01387558c6a2002013c027076d188e436852110d1124e237854e876f18d45fb432f93ae00cc49885210a4a149c47184930d3d009e03e85b508fe268428a809d0b0e006401386a5076e18d44eb8183109e23ac1678754830719bc19781890c4618243058771030626e24ebc1d30c06160a475c34311d6243c17b88db05f2085c0e3860f05611d560198931140e222c2978879111615a42988b830d3915a643c83a9085a1d521dbc47f006a0b3c16987970ad21e1a01ac587154e068401a8c1b0f2d00d604a8093006a0dc20c4c47f0cde2cb40358189076d273e197835512c20bdc368c21700d51a9620884f5087100d604a809306860d241b9879306020bdc46d82f9042e048411389e70da1009e2c38033126216e430989bf0c6a207443c83e30592109401385710c0210ac3528531111500ce01a80330b0926fe3c782c9162d26ee1138b4e934301f4478899f96562f8a4c8c8db044a09e417e81610021251e2dd8b4e8ad312d42b4492f882210e2478c635116919c635a867b0226028a249c6db0f59027603e809d0c7a124c3388bed09fa19044b38830827f12bc09f46718ff622e4457873b0eea1edc149887317da192c59586291146212416786410e9a20c447886670c02180c3388a07124919c61d484e30ce1249633f831b153623b2478c3290686252c4ab811b02422fe4332c2371249124e31e8bed1656124a117c2cf0a4e1494332834b152a238c34f81ab045e08cc34681f10ec6007a471c52701651eb600281d107ba16123afc1790a9d10363f885210fe9027603e86130b0e2fb4325863d0f6e1dd439d88af1172205c3fd81ad059200642b8840d085621cc24288490cd61bc41148a850b76027441846f18592179c37a8697017a0a6a212c1ad059215c41d08a95157a1092242c1ad059215c42158027090a1804352834d140e179c37a8a970d2d1a96164869b0de22af42f34485835a0b242b883a1152a06a4212cac1164a0a6a206c4fd0942196c05689ce852302f4189829e820324fc23f84af09e60f3c0ab8139003206341fd81010935071616782d10f9501f60e2840d00320a4433e866d0d4a01f42bd86a9188a06fc0da85bb142a104460e4291838a234c206801910a21a9403e857b1072068435489ab103d07f606584a0838b01f463d8019081a1a942bd8291090a01f40e281c1036a06fc0fe81fb142a16ec208865b00d60c040a381430942190437689e904bd071600c840d0d4a15ec148807d0b0e16dc0e2836503de10943b085c50822307426a85bb09fa08a46318a2f01821c64402882b104e12344d28521156a02f434a442586661eb20e2c1a10c9612fc3af8301047e16ec32986770a7e2b644718a590ec207146318a2f0b8217140c985eb082e18442128243004a2c64320882f100a2084413829f03da02d4341858091c708fc0dd872b082228523d6c1c30b76196a3d0c64110491dde32088048ebf196c382c65509ee19da148c40d003201f414886a50af61aa60e181bb0b76285432d84110e551a9603e8c208bf7210c290883e8523103403e8019184215ec14886530acb195411f85ba881b103403e855791aa18ec41c44ff8966238a209c0e50071103603e8c2e85f70b2416987cc85732c545d6411d899619cc2b084b50239098655784cc80fb0064130807d0af6137c1328291090a0ae42dd865b065a01ac20889b717750ae611f8c111376196a148c5ab0c3e2a42132c6f70ca501f6132807d052216b45de429184ca234c13080190af6137c03e88030ec20a445f385bb047e195415c82f68523137c40f82c9034213dc569426580fa098400c857b082622f413285ad036a06fc43185bb0ca62f9c32d832d00d610343a889190a2a30da132c41304c200642bd84df00fa18342db876104ca2f9c2dd823f037219544fc867705f61d42132c4df0ec213dc329865b0cda0cb4195829100d6071423c81990872102413284b786c22c72209c261003215ec03e828f082606d40df81f503f616ec3298be70cb60cb4035840d096e0d0c17884cd0a2a199a25bc7051232145415e80db0952116e31e8884881b10d420685571675104e13080190af6137c03e860d0b6e1d8420981b9033216ec3298be70cb619b4180832d052201ac23c8439081209941a1863d1866230c53a87fa882715ec26f8761038a08fc32d865513f213dc33b82fb096d0dee2908b7a85f71d840e2823f13f20bec1bd835906ae004a03ec2610b5600642bd84df0ec201f420981b9033216ec329865b0c4a187c313832d00d610e4204845b04c9104e2c38261159616ac00c857b09be207c2d488671156200c4608761038a08fc32d865513f2135427e86250c3e1cf443d891309fe290c20944ff86f6)) (q (ReplayFast.packedGroup 6 0x1fe24b7c1690e060d7c62d495d882210e43128652927f19a423e8af70cb9241626a85bb09fa13044cb893e8de717ac2df42e98c1e03ac01385af00fa0ba437943798c8220ba174c5870b5e0de42dc864b0c262cac49882f50c8227641748823104a0e9c4e18a7912090ba62d7837905d124fe3208823122a2092307c0eb0c1e2cac5f447358506152c19587348c1f01f407580270c1e267a3abc5bb0a021d5a307c515127e0de600c84fd099a132432d89e70ca61284208861f0c1e31a41958378927f24fc5958bf4927f161c2dc864b0b5e184c4988b2b11d61d4432f89d912ee21a41d389c314ba241609987f891d7215429088588ff308c454147578e56126a174c54b128e0cac141821703620ba44fc87568f730d0c15e476981b6073400540eb81d6009c2d7863518f91d4604b80910f460f5c1f546a58402077403d447d88fa1a923a0c3a7138608c448a8133085a2a0a39ac21713f206c43a840eb81d62fb2388c325036d188e5d981d68af30c9424dc1bd146110960de8be084430894008860b044103ae0758c2e842b10644e2839a836306c410a8240881b010c1f640eb80fa03ac478439f882227fa1c2c411029201aa075c0270b5e03ac1c285150306085c212851503060a0c10b80690a960e7c09083ef13f2134c18f84170cea1204317836115910e1628a854b09e624fc5088919023e10341cf40eb8b0e009c2d78515070a03ac5a785150a96126c10f821d0af2144c20884d302420e7a2bcc1490236134c20b85530e9202045ed455387de1ee4007449b8aa6126c28945538236052c17e454b8832089413c804c89bb019c5ec449b8822171210dc95d00d503ae07589e71232126c42e88710436245224dc217073e2a7c2a985eb13590e1628a80270b5e26ec28a821711fa0e1448c839f084b06c45f2440d84f200421c2c4d50c6a219448a887885d309044fc81a10362270c3814027804e0ba462342858b760a141c243e38e9a151c33f843d0dc200d2174c02718f601f42da802707c600642ac82e9034a05a41af822507250ba601383e300fa16d400c855905d206921f1c0270c6a2342197ca4713fa1d42174c36106be0e4c20b86090af2170a059c019027d027630083db0b0100d6476846f02e6152a013c03500fa16d404e802701660ba427e8b2b03122c3c19742e980fa00d44784183955e2d3a01ac07d0b6a027401380b3006a13f435686530032196c0c48499094219a42598add05d21d042668769002a029429d8a2913da04060f082bc806b300c04e80270202006401a807d0b6a02cc309858703060d9461786410c6a1d1c3e18801139e20741f182c9159a2af414d8297085604c45c843cf962a0d5420643b7962a10320c1c5b90c6a27643a387c31002213c4eb8183103a0f8c26e41839002213c16787c30efe1d1c14988eb09fe1f8c4e3817b15c20dbc09a81828203006403e813f0b6902ce208847b077613ec21c403580fa16d404e80270a2a00d41db403d845201aa01ac4af09e624fc32683cf1422279c30f866f0272055c00c8101031a088424d80c70079009e04e85b900fa16d430980270f661cdc3fc88ad10e2300c32580190ab22cac450864114ba20bc2128815035a0b2414b82330de1009e013807d013a16d41f286130b0e00d400c855901661ccc3d7886f1656227c320882d161e071e26a848b0a8e108c31181c6865f030441640b38032156459580b30fde1fd43208a5d0fd210943f3832f0c521faa36dc00f14bd0cbe3c587110c9616e4309874d058a2af454140b3965600642ac864b0b720f9430985870c8202cc3cf8725104a10944058905065e1376167829703522b34189842b150510963958189140616ec30f821709ba170a059c9d90b72184c4988a5d05ea02cc21284d5038e151c311c601090b10f42c044258c96184c0c48425126229644038abd035a1bc20e3c4d50b7612342a4854704522792059c9d70066297449886410c9616e416784850e9a060c1a18661069a071c2c084d5016617ee21e85468ab3104423d8501087110963358b9a856711ec21c41c7831220140d2c40d14422f720c4c72b0cb502ce34d8689059e13542dd8549138e08a41b4801f016606940f8403580fa23c43aa8027006a0bd450c8189006a01f404e85b5185e18d44ec884f0032297415982bf059220744e78355063a01a446d81c712dd0ace2dc8613084a0c744e78069082211ec21c89ff09aa071c24680ad05aa0aca212c747103a0f8c55e86f087131b7c2374189806a009c03e809d0b6a161c00c82f51432275c0198931059e0d942dc83e50c2618d44ec8485103a1d3452e8183069a19844758581082211ec21c84d50a8e10f447b41838c82199c5038601124900d603e809d0b6a11fc3528035059e0b240c185390a6e0e220c1c63508fe1a944278183103900d604e807d0b6a11fc3528587006a14e429b81ab03120e266178635109e1dc43378b150c1609fc1ab8559071106ae31a87c28313184c50c8033126216e46178635090a1dc440e821d121e0d7c17b403580fa02742da8027006a06ac50c8587006624c423f86a50c6a213c0c18189103a17ac212440d85f20bdc08d86d0806b11fc3528587006a26fa0d5ca1906ca161c019893108fe1a942dc8613081a178c0d58a06881b161c320836513ae00cc498847f0d4a) (ReplayFast.packedGroup 6 0x234c01585b5165622ac40182cf0b0e21ec45b88c10032192c3a587c70c2600d440f8bfd035a10ac01685b901d61bc41a18a06805b234c4018587059e04dc01640eb8ab2069201ac02b03b20ca44b385bb0982265c01a402b8056009c0ec85af061100ae013855700fa16d41f28027100623540ec8515116e234c3a587c70b0e00ac07588ab0222121c10d881f035a0b242f085e30ae222341c883170da9086e45b88c10b0e0c7451183c9003207f429d845108b228f410a85c70e7904460ec807d004e22dc46088d30b0e21ec27280190ba22324088881f05920fd2088c31d14460444090821504421cf2088c31d175903ae015802700fa16d446a81d90a6e14e423f8b9704fe0ba451e402b80fa16d41f28027100623540ec8515116e2304469874b0f8e184c2c38851059e00642f180eb1156086c08887e509fe00ac40f4111938e05ec27484eb0222153210dc5150e961f1c43d85e109ca1d342a381118cfe1b842378441090903ae42888d5027e14dc29c8b970c26161c43d8a3d08fa044448780ea822322dc40188d3059e1e0c3a587c7103e2ff408885e481d711f410e82fd0436131c07541d983b218a40138557004e23540ec807d04c228f448c83cb13ce2c541cf873c84c3009c46a81d900fa098443d8aaf147a0c7c10b854b05e5098626a802704c2207c46a807d116e234c1fa82c9100616bc48a886687eb22dc40f891510ce16bc40181ad0c9e0a5a1e4c8c10b0e2abc00c85d11192085410b82f3927e0bf2130c02703b2235403e88b70ba2232418e8355175a236c090854b0e790766013807d116e098421281d905220c0446982f3103e28fc59a8299100602b400c84a10b0e16bc433864b0e961f1c309887b184216e459588ab0bde138c3fc42f3884a0984013807d116e076414882f187ea3082148c8d309aa13f4280872b0bdd07662128261004e01f4460829104c21094196832b14f6009c2dd89190e7a2bdc00c832900fa13341e484c90ca60bcc178811f0b6a102430f862703b22e5a148caf7065a0cac53d85bb12321cf41cf88d3065228fc4288291159622aa212c26112ea109432d83e3804e20e4455885100fa22dc46088d309aa13f42dd887b045217bc21f85d30aa6161c3c1874b0f8e184c1f285af10060b3c5e883e3092605e4183854f09020dba249c68f0cfe1a6c3708173092517be43d883910a2207c1818734887f234c11488390c96214421f8553893616d221fc8ab0b0e21ec26a88b70f061d2c3e3861307ca16bc40182cf087e0ea41178bff09221f940d080ad071910fe26a8a830e9a05e4183854f06de10fc1a28481868e23da212c261004e120401a865a8523161c45b887b005a04dc2d78867074e186209bc81f116e200c5fe8111835a2db2016c8c90b0e22dc2e9881f0baa1e0c3a587c70c2600b201ac0271192214403e88b71182234c3c1874b0f8e184c2c384d509fa14042dd850309ee21ec11488ab0ba6044440f8a3f005b244c48a88670b5e200c5fe81ad17a20e841f182910d1e19fc01686d90cf61b8401a85230f590446013887b00fa22dc2e9822905d6192c149855302220be417e8343046e248415f836f02f60b643f24111804e230403e88b705d621ec11488d30ba60a4c2a98111024204dc21285b4826f0a4c2c3822905d61e0c3a587c70c260f942d78803059e2f441f185ef02f204dc1b780ad068607da2f7c68f0cfe249434d86e102aa00d21f1c5fd0b02110c1f145538e961f1c5be831a89030f2c2dd86210c3e1952130c02700fa22dc46082610c4a235418085d11192234c4828183047e08f4192854b103e28fc48f88d311aa174446481830a9601a4279867505320a5c05681ad100616bc49f84d3082e120431785eb0c162f4c5cb8553039a17bc040493f898a04845e3873c920b234c43d890511aa174446489e7123f246439e821f0442047c1b082fe920b235418085d1119213542a58735121e10cc4ff896b0e791cd640f8a3f122a0a5c43381ad0b5e200a130c02711aa09844cc4625804e155a130c07d004e098446a8a3d079724644f3873d043e2642130c8d5180218ec41c86250a96098411087350e7a105c4b54261823e0f2c13088af842e0bf21e5c11f05f20bf40b2821f0e7a02ac269814907951cd61108b970e7a08744fc4625844e188410b86090c162e5c08f82fc8c43085c2a58a9f13f21cf212dc25b05f10ba63058c0e8493004c5a140eb8c16294a013c249004e03ac2d78515182903ae1248c2101d601f401385af04920ba448c84cd0992194c08f861f0c4e196c1958af705e60bc421a84090c7a1cbc0ec80108c1f0e9c59842e989aa13f4174832f8c7a22ba174c2e90c7a245443942e98c7a217a124c0eb04920cbc17443f5803225740c4432f98f600641fa860f082224bc4db8621065d183e1fa8b0e85d3009c12480eb18f61cd44a342498c1e03ac013807d05d2092431287418c8220b2312c01907ea2c3c0338069125e18845ec43f58b7613044cb42498b5e241400c83f50cb6194c25086250c3e051c497824900d50fd62dc864b0b5e184c1fa86410e321e4c41187411049137611c865a87eb241449f82f507ea24fc4ec8587126216e4325861314ba1fe448f86670686137430f865289bb069451084dc923f17ac5eb81a50b7e05a420c822112dd1fe648a891f09ce))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc1f98883038e24bc60e402983b22284173804917ea220c00c84a901b6129c08683cd02da00a20e3c73709aa13f42dd887104520a42005c1fd038e17c403e80270b6616c4012810f03b2257c0e685c9114622142908ab50cce036c1a1800a83fb071c03e80270b6616c4012810f03b2012409b81fd07ee12cc1f982210cf2140449742218b0e257c0e689310cb60b9c1b280ed09aa16ec11482810362080404688fd056a088415dc0fd0f4108861488220856b1d644fc8c4a8523148455a848d0a9204ac34a42218ea627e4320882a83fb01f401385b1004a043c1488221038e01f401385b30b62009408781d905ce012409b85010b760a044af81fd039a10bc2418201089a02342e141c7804e01f42d985b1004a043c05281c7052319e42808411003210e413dc4711601071e0ec8587038e2fcc44384a90c82036c419858304c307340cb41c783b2229439f87bb07ca161c13084b310ea2fcc0e3865a84c3180c30081d9114a0b9c024865b0ef21eec1f284d509fa21d413080db156a221a130c10b021a02b40b684910a92153c1d4852711ed0766173804909ee19b40c584b5131a0aec29b853904f61c9a087c027021e0762123c5c9106107a62598498821f009c08780a517e201f401385b1096a07a42d9810f014a012401285c903fa190423c8af7106107a601381e90cee195401241e995be0092087c027021e076633b81d90ca60092087c07d004e16c425a824703d207642d98049026e009400c80eb15ee0de4130833d030e051c16f810e84c308f411f895f039a0b7c100424783d20764012807d004e16c400c8ad101d62bdc63142218cb600920fec5870be2006447d41e9804a196c0ecc02500fa009c2d885b30b7607640f4832b047a0b7c02481fd0401086e42382c5102907f66318379039a257a0f4c0270e0a00920f3c4530c210766013802509ee19dc2b2411d80ca047433b4137804a01f401385b3026e0636199865b0a0216ec0de8c1a826f009403e80270b6604dc33b87570ca504de01284f7026e196c0a0c329184104de03e80270b62009408ec4f7003203d607a865a81ef12d417280cd030e289a07ac4f70e5603ae23c892e816719dc03240a58c7a230a032c9f50ca500ae0de806a804b01f40138c2300fa23c40158025004e01f42d98a1d0bae22fc5fb888b0be2257c25480a50ccd00ae03e88f1004e0194012802700fa16cc31a802b119a17c44af86670fb612a4052c3430ed100ae013807d0b6202cc01387d50c6a23342f887c30efe1d1c012807d17be16c41f285b303c6161c25f80190b120f34015881d0fb615a429884a507b202943f180bb0596269407a80f7001a04bc01786410ce21a22052c53f05ce062c25a8049021e04341fd80ad014a036422e848d0252214c02dc0570dd213ba015c515185e0c74015835507de25845fc402d843e067a012c02700fa2f7c2d885b3004a00b4478805b00cb2dbc45d405b87ca078c2c38635119a1d1c3bf87c3109e22a42f8805b103a0b145e981cd0bb22af45fb866706860d341a587db0952027406d869b057a1a2434782df005e0c2c0bc80fb0fc5016e31a88cd0be222a4427801912be30b427f81cd0fc6231c02d85150cce271c16b834309aa0af40fe899480b715e40c1402d80fa23c403e80270b662f7c012802d00ca161c3ea8635119a17c42ec884f103a0b143e1877f0e8e2a5c55e868f17ee1f6c333809d03da0d2c34d402d80ca23c431a88cd115217c44af81cd00b62fdc06d866705ae1ee2012c02700fa16c4059802700fa2f7c2d98587004a145429b853900ca00b447887d50fb624c4019809d143a18d42f88b19109e15a440e877103da0b141218abd152e1a72016c8f10fb612a416b80db143a30bc31a895f0ee207341af82bc804b009c03e806500fa23c4617802d004e01f45ef85870faa009448c87db126200cc50e88c70c6a17c458c858912be279c4278569103a0f640e68c35058a064c10f819f157a2a5c0d08900804b135411382290fb6122c01283a907421234019809d143a18d42f88b1912be213c40e81ed122602f4347867b03aa1a6a03fc2c50f99019645d8b6f115900b603e88f1004e1f54339807d0b6216cc16b807f0576044401681110faa01fc075806500d504460a081430559019603281bd031a1af40448157002e132c15a841c81d712d40248187030215840358473037a0aac11e86a480ff1354113848d037a26d201ac6410f9d00b623c811d082201fa015c1bd0366089c21a8738804f00ac31480270056234c01a84fd0cb60c0400c802d103e28fc5e4402d805600d427e89b3003219a401685af024500d60138851005a16bc43381e30056076428a807d116e230446987830e961f1c2c3887b074e2cac45589c30e9a29e4118868f0d261a3401a881f034e123c05a80bb07a100d603e8027116e00b42d7886711a621ec0ec802b165622ac309864b0a2a29e44e182310e961f1c428874d0d2e1bd42f385b9006a3082016c02b0c52009c03e88d303b200ac2da8b2b11560f944018515116e23043c187c70b0e21441678019005a121c27e84a10cb612640568301111a12cc3f2817b080a1d8c570854d01f603d40a8824703d2079c2b885830722110436983aa805b009c0158b2b005a3114178802b00fa009c45b829107c500b6013885100fa) (q (ReplayFast.packedGroup 6 0x254237bc50709391bc656586ec811b12c4561404b811a012c10044e590f6139446a46ef8bae226a36ac14b0da91ba60a5857b0dab10dc1cb8a2b00d51566012855885d30ba442444d989b22352369cb4b0f1a0be235ec5070e11055e0a1815703211ace31e863f112906de0db806a8d4b1764488469d838601aa276c1a1053d136e26d84ec826f04dc32946958776128a184c309091d19f60b3853a80c3135c28b80608ceb06cc0ed8204815f0b2c0574061891603e42a3839d00c110ce2bd81c303762854219806a879312541e48adc8c9b19a4326467196fe0a6219fc87b067e22da327c013001e004439746378fd60b4c3e8413f827e122a319c5910b05088e11b82228c5f0f6c317405f81c2017a317c51f094d18a61d389c3091e0684313c0ad175517961d1869c8b37166c46588b10b3a21822cdc5e50b36218a2f2c5990bc918962bb81bf00d50fde0e083f7146100c601886b28c07180c42e85a11175188614182408977012425d427d85be012413e46198092260a0f4c1e90ed5150e21484230a8d0f5623588530a862f4c2ec8581048a1a3c1ea869a8c0716442ca88608bfb16544bb45ed8b2217b22f7c06b0cb608fc2bb45ed8b4221722f2c5a110b5166e2cd88b28bc323342cc88b48ba30a0c316459f8b3a167c3f6432592f20c9411b82fc8b6b212c3da884e89ff13fc17f45b3943e01aa2c9c3bd15ed0fbe4cb8226809b013408f83ef03fe0202026c087011201322c6c73b0eea1edc34e457d8e661db43d7869c84fb09f40ee820684b7096c17e42898c6618ac12b82888af3196c21c8af68ad30d7c1464277847e09da2b2c41709a115860e185768ab326dc39e455788f60ff22a9c90f12420ab40e180cd00d5137e26f854b8af600642bb45438b262e8a27fcb4b044513be1ec858089db05dc2a443698a9a199c1b4861c89d31d7c33f404d8832013209fc13f052d133e16f8bc0887f003c00980110e050a0614081bf087d132e25a847f1459131e52e85db0cfe2a1c57944818042120223ec16908f9124e2c689768723184c1c8448593661c4a241c66912f61b0432944818dae278a23ec087178907de03481f688e30b145d0446f89fa1262236c2d5131511360ab88e0888b0e5c22241c78cfe1a3c47681c70cf510fe173871a886b18742a28370885f0d1c54d4095812602541b944258a4605cc2a441c78bea071a204c5f51762160a1fcc34b0c06199a030c3cd00c10fde2be872a87eb070451843f38aee15d462783e384ba026c2e243d1879a11741fc43cb83421c3a06bc0a70276035a1e4c92f03110eae4428ab511450abe04482ae87230a3c2f688c8870306ec2bd433f874e219a18bc41109ea1322184c1a113690bce46b881e827f02f409f42f188a61072174c8a302f61f7215dc1c1176d0ad619c849a852318dc42542198cb6133411f813d00d507f641788331046209c2368830823b0c0c14c40fd8b8208e419f407d85020e0a032c77b0b82026c2bd40358f661d443cd4027905e209c4d38822804b106410c400b801601f40138b8f00ca00d40128027003203f4005811d103e01f445b88d310f607f43f280bb059608820fec11d00ca00d403e800b004a009c2d885b30cfa07f417380490032307432d8067125e0e041fb86ee84430a6c2b7848e83fb233c46085bb045222ac2c3887b103e135448980ed06ca22dc3c1874b0f8e122c24683a1017a2234495818d14ba19fc347852301d619ec47681c783aa160a0c6c695095103ae2fa86150a8623b2014c217005223f439e4065801600d403e802711a600942d885b30cee21440328a3f003203aa09fc0b501fd03ae032881f115622dc3a587c707ca078c07587e509da2a32075c0eb10f613f40f440eb916e194c032881f0f061f1c26a86f7122620e454c89ab01fe122a01ac07d001622dc01388cf004a16c401a81c7160900d603e800b116e009c4678b05001601f401388d3004a16c4467885109ee00640758189103e28fc09f887b0a7e22dc3c1874b0f8e192c25f803510720c0c4d58a99157a318405a80ff0bb2015c37484ef091504de5078676801701f401385b3004a002c2d8813703fa063414887d91026135427e89a510dd0636032818d0ced07f603e80270b62009400588b1026e227c0fe8221052319045f3882c84f71044267422186ca03b439984d509fa16ec4378229052222020fec6770c8220b437b8be6823b009403e80270b6216cc0c6811c826f04dc19741d988f20fea0e3c66d09ee00640758b9a826f1904416803589ee00640758b0e8017009c00588cb006a2bb207ec4fd09422f9c60e84111911002e0058137004a01f401385b1003200d40e380fd17ce308207ec13f0f92196c18080fd134606c20e3c027006a002c09b802509aa13f43e480fd134a06c631e887281fb18f43ee4035803201f401385b1006a03f4208827b125d03f603e80270b62009409b800b003200d460e80fd01d62b4207ecad1027e196c1808af70eee19046154035801604dc012807d004e16cc26a84fd0a0216ec01a8679057603f43208805134a1f3a07ec21711fa03f201ac4f709fa135433b86f7006a1ddc4d2886d107a2bac41240fd850206c407e80290dfe2694380410f900a0b2c3e74029842e27e2005c07d004e16cc2d88025021e002c61481d9114222ec1b280ed0052) (ReplayFast.packedGroup 6 0x27c4168221175201d402d81af16da15c203acc2109ee027c41688390f261d6c246813f0602197403a8317021d08862c5882e843302f433841258c822094087cc2f14ae13dc3208835031220143368821058a043c416866910662a5c2ed853f0e321e4c3ad863f0c6a1764110805b138204fa03ac641185e19b441082c50cd220cc54b85db0a7e1c643c9875b0c7e18d428a855b0aaa209c25480db0bb2088402d8ac7017624543e7807510460e2c3f4410f89ee027e04f854a807f19046108a57185e13f401f882b03de196c329810f024a152c1e0821904b2155437b412589fa196c1808653004a07bc41085e5191211bc20882c50249179627e85090dee155418b446f815a322414c8411024b0624402410f89fa2e5423785510962157409284cc807f295c61784fd0c82308429f803f021e2e542b5cc89082204de27e87a4821f13f409b865b0ca600642f28805021e0c0433b82970cf20dfc0d083bb0782011c1048c3c807f14fc52b8c2f09fa20cc610856b09421e541ce88230b4211ac413852112da0fb4254816d007e036c08385e58cb6194c1be86768ad713f464484110f49159e0f7882089cb06fc36043d5815a02aa1e4c42b091505c62938170826b02d414d40758bb20b240d68599138615c42ed86a5074204d434c86d900e9045601c81150155071e2c583d4806700cc0e3412589fa0f22065c5070c9902060658080822b045404040c381860202063c0c7010103160628080824304840404017802e049200ac015024911de1668b5e889b1fa44108a7510650e2e02488e8870f02b406d810a851713944554119823202020a4c1ff1726171a00dc1490d9a13f4065823700350a1626a8be684ff03441c6426b932e2aba12cc147047e0a9c19e425189320f04587423d909218f4428419d902e18f440f413b95aa194a074c6b31192190c44e40e584d6179454740d990820d2441440ab8156020201cc0e90071029e1948bab05fa029c09d801a807716a450f4037806e00ec06087e8807700ec3f98a5906aa036437286391001036615f8a5906aa1fc401d87f3047a03940ce80d881cb29641aa803b057e039211ec25901b103963f987f103c2036615e80db166e200a01dc0370fce0b2c3e58a59057e03043f48355007600540728965057a09640f0403b806e296406087e906aa0364128803b0479094601b880314b203043f483230ea908d6005857481b300dc4018a5901821fa406c87550cd60a1206cc0370fce0b2c3e58a59057e11dc11a80c10fd2036440083230e16048411e8a210b7600ea11ec711100500ee46d8025007508d63fa87f30fe211dc31c880101821fa419187f30a2e1ff4385823502da11342a4896d014e135426b87ed0f2a1fba01bc7e70596296415f80370cda09fa11ac383047a08d417b423d8516094417b40378f96062c01b847707160e1c11e828b170e200c3fe86410fd20c8c4008b71171511de1aa880307bf19043f440378f96062c01b827f0e1e1b0213fc80101b318d44014037831609fc1ef8477001e0d740738387057a159c25a84b1006e041c0a380d9002a07822b3c18b0ad62d7223bc18b08ee159c29b8a4487bf062c13f83df001e11dc2b3845108b2200c2df87118c7a1fea387c3350f790f7e0c5835d13360f7a13fc27f17991a76360869c8e131b044b34433819a0b641564009928a194c32a8009029610ca34ec33316ed182e34e82aa8b1f1824305800e826b163c3498aad16ad02be05d85db091e02ec165800d0ade02bc14f813516ad1c1648585c08e070d7c5cf4701974a21422d2c08901160d8a009c2730b4a004a378c5c911211bb649e813e8193032404046e586460bda36dc9e712320202088c111031d193e10f82fc83fb07f441a45438a0a2d9221fc5770aea070c1e0806a8107020c448408586b2003a041c599112d020604080850106003a08bc11709a10f7e3368679070d01d625484a701c201d41ef440190de166443a43f5895e2b121d6c4b5009210021c9c0d106f712c437b42e7834e000c006829702621ea2154c2d70e221b344b342898c822142124c2e712b108ce2d688e4834b194c2ba84370e3d0266333863f0be2225a00dc3291666252a009cab715122a3a007c00f0131004614b8571053604c411983ac801f2e5c007866300222e5c0d2877c8023003c3308b96801f2dec1c982a90db6165c5cb800f134e197c4bb400f8022004c0078b970c821bb431f86e50c6a1d2431e864f087e006c12485210cce17ac1fa408f8a86122a00dc00f0022004c5cb863f0dca002c32086ed0c6a1d24154837b09ee006c334847f0cba0cac144401b8022004c0078b970c6a1d2431f86e509ee0e4c15486db06f6023c00d89c114e90dee007801100262e5c31f86e506f62f6c3a48a330dda0c8c4c083ce86f72e5c31e864e85532e5c3be8011001e004c378801b06f60924154863d0c9e02642f881a50c82145431f86ed0dca1c0451089ba8e0313dc1b180990be2069428a8a690cb51bc61bd82490026004400786410de10dee31e864f001e0044009863f0dca0dec628877d0bd614fc1fac8ff0a76251a1bdc77d06f606920fcc32907e906960098011001e3144333863f0c7a0d0c372864f034a140420881f90e010aa65cb80130022003c15487848e03238c32d440188fe16bc20046ff88f2))) (q (q (ReplayFast.packedGroup 6 0x1e1c16582d10f1e1e5c169c0970f161f1c0d582f5037a1a7207bc0f70f7606e4132cb190f8e05f62f887b281ef0afc01a878f058a1e5c04b878b01ea0d541904035812e1e2c0c580f702fa1ebc4a18587006903de04b878b031603dc056879f00e201bc0368053009e0144132848f073a123426a82d30b5e1eec1608b190be21f1a169c05100a601b40378071009e025c3c584b500920b4c2be835b08061eec23c85d703121f0a169c5ad11bd099604b878b0b0e0d6c3dd81b98b221eca07bc0970f161e8c038806f00da014c0278051057615f40be80f7071905f63cf879b0b3a183a07bc1bd036612d402480f7021601ac06d841308f20ebc0be83fa831703444e681bd16c1025e3d187c70126025c0c581b90f55062e3df8265059e1e5c169878703160b243c782bf063e1eec3378321063a25a2190c3150f8d0c7e3e3806d00de0144038804f00a60b043df8597164d09963e3831f04ca06aa18fc7c700da01bc0288071009e014c16087bf0b2e2c9c3dd42f586663062132c093012e099433586690f2e1eac04a8301142509963e3831f0f5619043c982650f4e146c17a431f8f8e2b2c18ac6410f250b8e18a809485c30ec424c428b812a1e5a04dc577051615842ba83e3013610c462786cd03110a2e26f86a8849b08e436040b3882602aa026cbaf0a9100a6325899917de2914026828b016627fc1268029044d0a2e52284f902360c842ad4029863e00a213cc41907de0092026c2e110f6192c5f7899905160b8c245839d091a02b400c88d3148a09e445b8567016627fc12688c10a262f5c2f5858f0b020d6408f804d02ce03761e68767015502ce2088b1500d602cc06e8377005109e6072822504f209345cb841106b20eda171c64b17de26645228067079d0b863258a4517de2664135c0b304d6104420b8b1501ba003a135c9ff04d50ae6035850512b509364ff8558846b2fcc24b41eb8f56024c04b87a3037314842a641838cda1c8a0bec3cd095504ae489848b15ea2d5a072c0e511aa1354095801913322fbc13c8225172e0d8408f804d03fe145426086fd0cfa21ec4468989091a129c1ce80ad079a0e6c055412b81ca31940728bed044e265c10b84c5082e03ae32682fe81cb002c2ba84fd121221ea06ec11f122d017626d80dd0065006646788d50bae22dc00c805d11aa07ac45b40b386ae0974020c411076d0066467801311aa310c072839d116e29142a58c0711aa310c45588cf11a6219c52288b70026039400c846b0b420e741f685df0bba1f1c3a583b907820104075868b0cfe13ac0594041834201044018943037e06d440f806b0596248c08c82b9107103ae00987e50086078c07583cf188903ae171843f06622d4a072c8b711aa177c2ee80e5046a1362072c8ab11a6219c23588b70167274c2a7851511aa266452280b310f6060c2a5823f037200a2059c14f0b420d943e3874b0f061234056812b0d0a1aec0be80bb01e6207c1f5831d05c20ac422188030342039425c4013802602cc46788d50bae22dc43380eb03d729140058575073a2622075c8d50bae22dc02ec8e500162912009c0b310a2234c46788ab0ce222dc02e881f0026152c26c86ec802723542ef85cb0bba22ac2d0846b10a21f1c3a58783034207040e18803059e09cc380801303d609343f285190de20a2c4e9854f01d6053c22386068a3323542ef85cb0bba22ac3e3874b0f06227426c89d301d6147428c86068de3034455784a1073a22341f383d71181017646988d5058a0c5402e854b148919c60598c2481ff0d743c440b38ce220e453380b30ce220e433b88d3103e311451f80ff10f61954505813714cd1bb652a89d281ff20e4428830311a6121c4d58299034202d407f88b70d4e1ace32a81a50af6194c37485ad132503fe428883911a62a644d587c70f0603fc531848a8ce3234c33888b70cee298c3e38783027621ec359848d14061bb440f46b3928a28fa338c671119219dc46986530caa00241808af7103e28fc33ac437160519c633b82650b7203a208bc14b028e045c20c80aa8cbb08fc0a3806a87a3122c1ce854707a2129a04dc57707c615d422283bd0766022c04d862a8c9b1c0c1b0800e8c73127424c80cf11f109ae13585588c5717042e2845308350d7e17b836106be003a2f9c08b010e14f206fc0df01ba23ba184c3090ae11796378889487230e4446045678b1623022adc55b04b613342688451001d156e08f891a892f125c44344e981b612a224bcb1310c111be290885088ab0f5c41d435d8d9a0ce436681c305621b340e184970af50d6e024867508fe12d42658403072a0314209810a862f1614126858084930b645a9422188aa113c264415f829a0dba092c4570c55043e1ce857081530d6c1ae800e802b02a40af8014815302a40af801681d717cc30a84e901d503d60c5866f0491027e246848b12262d6203acc65184220e40f78a5709ee20d404f8669007e196c07a880500ea20b4354854a80eb295c27b81ef106a027c334803f0cb603d440281890822209403a848b073a0e9c21c8479104503d61498a0b0249027e5888a5680eb10b4110864b0e321e4c29f8075026615c4118809f00b501d61ce83a701ea201403a82c50acd03d641184d5107203d452b40758c9601d404fc63f107101d641b82190e321e4c29f882909ee) (ReplayFast.packedGroup 6 0x95e2eb889b1652196c0ccc32b0771032617080c8832b21ac12b83bf02b2210444c81950fe60b3c2bd84af02b221040d081c3101e2c2424f889b015a25520cac5ad09b1032e045886b0196066207ac2331121022e135889b113a022c32084488117227444c889310fa145444b85f113e6215c2c8863502b22104045853f05fe21ac2c084a90a6a0f6c06d858307f207b40dc81cd09ca1b8c15e80f500062b1c275848d091e2d1c214804481eb0f6c1ec872d00620d4407a81950fe6275416b880e85ff226c0458397165212bc1fa849911220ec42e4889505fe295a0c5c18b101d0bfe5238a21019100561af801505fd112656588288117112404581690a7911261a181591412112444b889d159628da224c515089113960ac884111320afc13582cf058a226c3f9880f06520aac0de86c10cb51126309889d0132224a1cbc39711390ee65338828876f2b2c29a439794ae28dc3c08a450cd211642f9861087131b44315438391321644449437d84c605a422c800e86af25dc43e419984d6226a042c3570109056613581ef1135044616a80a9070604440ac808703320af2040c94d0101062e44c82cf05a21fcc0c587d684f709ec3f943759132165c449435381b2227218fc61d0462109c07d41e98a2a295455781e8858317142e082af08a61b72064c499093a0eec064806a80a3014424a857a857701e41a942a5893a126406783c10bdd03fe1e080fe838b071431b427b838215ec1ce8b1b057509ae3258a4484cf01e43634257895e1414562424195ee196c272857683b709042e14181902e02ec3ee410d8302039c086402d83b600b2120c417001d08d60dc86e2842307ac1c4412d825a07d602280570dc5079e160838c833306640f041c9872e15d20e3c54506e5005609e8014816b02d405e812a831f11242e841718e06003a09bc61513bd04be09783330cb61b3409b823705e904de09783330cb61b3428881830d5a303409b846d0b8217141578453031e003c1088257054a0e0a09bc6ad0b8217143bd81e6825f060c356813703ea0c8c4b9812f114e232c43188990a360a144e9412f826e060c4ec86ad0306152c097813703ea0c8c4b9823509aa1b3428e82170c7e215c44987d70e5a072423585f102e218740e38267112209041dc81bf0b6d08d6356818317ce07d609b8a5709fa196c39186510cf21ab413d41c986462f9c4b984d5111e215c3eb846b16d104de09780470ac21c8c0c186ad00160ee44b9826b066a0dfc1be81c9188904be2a581830d5a08d409788ab10ce230444689f1030a0e7444e8b9509fa09ac2b5412f8d5a03b4097813703ea216c31f83b90016215a0fac6ad03ea22cc31f83b9001622620fac5f10d5a27cc01f863f064625cc43e413783061ab4450885d17ea22b44e984d517ce07d2097c54b03060d9409b8737114221745fa888308d6274c4b6812f173a0dd42fc831f029b053425443758952214c2ec83b6826f152c0c183650be204dc475885509521904495895f0cce092c0a883ae826f060c3568a170c7e21f427e827b026d07d639186ad0772196c2db833706ea0df433c83c10af60f8c0da81f5081e12840638b2f057915860c188ab10ce22744608559830a22322a5c6ad0b0e0ee42cd453594ce286a28ec8970a3318fc46743b9830615dc2ba83c1077219e409b862b0cb608dc366428785920a1a225c2050476081a0aec44b0cfa14ec0ae810c876f05341db451383d60e32275c8f504c90d8e157836282fb05f4577408181021272120c65b04821b32159c50f07760aca26fc5070cb513660df8936898f09642bd44c18eee207a25cc371045b08b418d44978966128a08bc11f010e2d2c17c84ff022e0d02237c8d3116e2f4c460443f823e0be45a5841103fe045c03543ef824213421e7c40f0b7d04ae16080f680e307ac07b403580e200d4095405d806a01721dbc03514c1037e038803501bd027e01a8071013d0ebe038803512f902be0388035015d0e3601a86a485cf00d41734011806a00420e3c03500e2071a1bbc071006a14d209fc03500e204fa018c03500610d6e01a84c6806700d4019400780e2001a1acc035150509c6038803504e1016e01a805a863700d418d401d80e200d400e4269806a09a21a8c0350d050cc601a8a86864301c401a8aa4863f01c42d3431580e22942171c071006a2b3a169c0710d010b06038867a851701c401a88ec84cb01c401a869e83d700d4038869a837301c401a868680f301c401a8078835700d4342417d806a1a5a02bc03500ad03f601a869281f700d433f40f7806a1a3a07ac0350cb10316038803506a1025e2c785be812b210c237883e8127167c53f87f681230314156407196161d92037c5c1043e03f2036c1190155014e044835e806b00d43df405186ba12841e0872b0561013e48e8af6806b01c4037806d00a6013c02882c1006a1eec2c88264806b02443cb80350f1e03dc04a83030f260b8c3e18acb051502463e381eb0f5602441aa8314812306ac01a878f01ee02440be87ba8123025c3c58091012603d43c380fb01761ab43cf4035812e1e2c16b81b9006a0a2a0dcc1b905171eac0f5c7a30dae14843e341b98f0e025c3c582d701ee024404980fb015a0ab407b830105a60a2a07bc7c701ee07aa0bec1b902f90c760e082f482fb05f458c40f781ee)) (q (ReplayFast.packedGroup 6 0x178410184f310f2122c1ce8215117d080e466888b11522fdc4e984a710ca0f343b383b10f390786445841918ca250428a81e102d20be436a8afb073507864a08c6513fa09e463640f5823e046c20c899704ba01ac203800e81bb1d9c21b899700d5010663280dd008203d40f040418aca1344042804083c321e463281e106aa319446888f305f2207418089a308261f8a0f0c4191282080c0b381de81bb31940f080f501ba13540fb40dd83c2222c63280ab1282080c04282f90daa0372101cb1f128107de4e4887883c3319446884d108221064055855b015a0c0458a890f109e20740d7c2c50531037628a80dd094d066e0cd822282c320f426b884281eb13ec5578b15115d03a60a58340817308740f0409982e60d341b7401b842e1882003c26b1136006c4078099108222640038a6710520b1405c889101d219dc5f38655060219d457b40e981d2026442088990036203c533882901722244135889b058a05841808af7052e00ec07a81a10aee15ec21b8c4f13f6194a0b0c0e90036299c41480b91122058410b826b1136195432d84d50d9a21ac390848b0ec20e742d5857482c309ac44d80e90036203c44c809910820b1400385c50b82114c222857b0aea068414b83010caa187c33b40b9800e223c04c88411132006c407826b1136299c414872d039602e433b8161035e04ec43541af834e0a1401a41619132026400386771082006c407826b11360b144ee40bf8b8a1704229835e8173226404c88410036203c135889b039602e442b8007111e299c4148161083e297457b886b0cb6135436681af017e02644208007111e12cc52a89c70fad02fe00d880f1132026442082c513b602fc44941af81d2006c4078a671052085c0d081ad035d072e1628b7482c3184c003888f0132210444c801b101e0b14135889d026218f4396835882630c4c5d082990cc60c2a05cc89d0c7a09ac44d801b101e02644208899000e223c5338829058a1cb405c886b027619dc3098161073a0e944d886cd045204c20d7c6210fe5058604c800704d6226c3968899111e210400d880f113a18f405c886b14ce20a409d86770c2616741628571035e04c4216846503ca21f2098c3590bce2e840bc86f5069a0d2c22f80788173167457a8a5d074e270c48a8231135e06b419883590d1611ac20640a7835a0a1c14b81310719006e003888f003621ac135889b0a6a026444e896709aa21040538329055a0afc245848d14ce0a4c39682d705b21fcc3eb817b0172271c2a7866308462afc116836e814f006c435826b113602b429a896312cd006e0b0826b1136072c366853501d2006c10b80a682c309ac44d81cb0d9a143c288853501d207dc192821702c2005c31541cb84d6095c44d41b789420f040c4419981f627420cac72b086606da0acc2d90e5610cc305415182e6022c1b7401f922a013400f836b03e103d603486cd078226c2062c65b05ee085c36640bf91320dd42c580f50fe50266449826b11360ee44a78007112e02fc44e8a55013102fe43e8007111e22642c8836501160ee417580c50c5e02fc2c140d9874e162c23589c3035a06bc24583ed015e0cc436740bf84960eba058c5f1013212a41a180db0405020e1628a96803b085c3604015837a1c22003c0d9101e09ac44d801d1122001c20f872b0332005200ec0070bb20652003c1cb1132005443e81591082065430981510106224406c826b1136001c29f872d170609ec26a86c10916123411483a101f603f435c86ab05361fcc1398371017e02c4079801d03e10a6e135889b01b2203c15a86c084f709ac44d80d9101e095e4b38534839713941dc415181b2203c44c801502b221040a882cf04f5054606c880f04d6226c44e8007002a21f40ac8841032a1cb45c2863d170622540a8827106da0c040ccc65b09aa1b04245839d16a905460f685350bd6259c47f86c081b309ac44d80071132005443e81591082065439682c51706054406c850b0cb622741808b8506de0db413885310299054620f80d994ce20a4135889b15ee227431e88950cb614343608389042e265c20a835e800f06640ca861302b2001c339408b82a20554254400782b20d0c44e80d9000e1b0451080e880bf2694489805e800f095c4078159113a03643258015032a072c29f872d0cb60c0457b841f000e22442ed81cf00b604fa003c19510fa0e0c2b6841f101e22640ac8841032a022c44985f109de0a6c1398a95168e0dcc22e816d0ac625dc00a815910821cb442b84b50fae26bc5548006853706543f98a6d10ae0ef42d6857484af056444e80d9002a0d0c194865b09aa1b0424680ad03ed072e0ac84e506a50666135889b0396095c0cc86c084af09ac329889a827f04fc24641cf826602f42b7829a839709ac32a889a832b09ac44b83b71135062e54b8ba90196062c246813f06220d620c5c489039e016a065c48b0ae206bc02d40c98baa174c07b401590d6032400a889c819305644208899058a062a00ac86b002a224429a8a450a0e196c4b3830115ee032440740158c6a224c44d86411052226400a88570b3a2b2c44b85f106ad032614b83c111cd005643580cb112e06542f28891112e1bbc25788971122095c28280c9113a196c320882912ce2bdc196821f13fe0eec2e082c108a6128c0cf84b70c2203540e58015099d) (ReplayFast.packedGroup 6 0x1b40358039077a162c422406d830e05842b140398fa200b44de85bf1091000e0148a59108e201c16587d1001600b4578800280630574329400390a216544d389eb173a054c2c2831709d6000c018402d879a0eb422a883e8017211c005883b005a0f5c41f402d900e2bc41658847001620ec4258591107e269c4f5802d0a5e2142016c153005a1a2402183eb0c2a25da016c31703d5002e40382cb0fa2296401482bf005a002c41f84b500920434007806d073a00e41df883d09560e1c247406d88e6100c2d6803990a2211c4228589109500b6014880705961f4425a8a59079a00b401c8b3d03c100e601683bf108a201c16587d114b2012401483cd01ce212c01485d70072141c144865b15ee2082016c84b0052201c16587d1096a0afc52c8049108e16441e6883d00da0064144882110a208f45508583039a012c1ce848f015a0a540858571082621140da802c809712d402483fb167a11e4239804b15ee0d7a036c02914b2211c40382cb0fa2212c25a83cd0b2201b442281e5107a14fc38e80191752192c428823d0c7e05141cd839d0266032a0f2c3b103c324d42da4017897e005a0efc4bf0835049e25f8126800f134400341db899a001a090c121000d046608c8006836f140c0034195898a001a0c8c4c3000d046e08d8006823f047c003417189fa001a0b4c501000d059e29c800682cb14dc003416189f2001a0aec4f7000d056e27a80068293105c00341458832001a0a1c411000d000600082e68047008c18f4139889a20d2092c26306c5045e25782b881eb16ac31240b586ba06da010c0210169037e38a80de81d70b640ca40e98b5a0a02073c4af0dfd03962b388d281bb100443b40b3843622f2058ca3f11a502565a688c481131d743a14037806e1ffa037ca03003101b61d98b3c8017296440382cb0fa220fc0ee8049057e28fc00587450579002e12a8207001601ba014c029058a211c01482c5107e022401482c500da269c41d408980520b1404a407b8992001a036c029058a296415f883f012a01b42c3800b0b5e212c058885080db00a416280e500da073401482c501ba01ec0148a5908ea0b1416587d1107e012415f808915fa12cc41e80950512129c41083cd07fa0e74245848f09aa05840568007020e064409c81430ab501ee0368a5903ba01ec0e68029058a02cc06ec851109616445508582816700a4059801880db00a41628a5905961f4415f80dd04fa039415e806d001e02cc1b080390c762082036c2bf14b200a416282cb0fa2039406e80490896081404a883f011211d457e84b301ce06d441e84a7079a0ff41ce83b3077a122c247806b02c202b4036800681cf00a416282cb0fa20afc52c804901ba11d410281a1089621142c58a3f0c6a18fc2b8884f000e0e742dd822107f9039606d8095095220fa06ec0490896081c04a883f051a2ee427484ce8053296415f880705a21f34406861b01ba03944048049147e086c014881911ba12a4058864101b6002c402856905790396406861b134e205206ec61b043603744d3880881bb086c0e6880705a21f3401488dd147e2aec2c140c389a6001a059c2c505961f440738087147e18fc0038641104218f40618848805329642d7827d00920afc00c80dd0052043423f84cb0cd204943c84029857e296400c80dd147e01242d7881105da20340ae84c1016618f440b80e5101603a40148403011218241d88afd148e104a074c45d08f6079457b893281cb121c31f84a707a2001c1e684d513ce0ffa06ec81f01ba18f440b40dd901a12d430d8a590b5e09f4260863f000e12a406d80c3844a003c1b0811f087e238c26840b3809216bc2bb8575007606d41d98af70c4a104c32d80c3028a041a037c63f000d01064f788088073207446882c5109d00a62d7861880332fb400c8a44804b18140dc86fa8033319400c80250242087c2e0801918ca0094090811f023603741cf8b4900d6003c13b8a48804b006406e8024803300a400c80f50c6a106426889410a2a319417c86d507362bec446402980321064268894106fa1dca00ccc6501d600e417c82fd0c9e085c2ad8041016618d40148018808305a40b284d3070a02aa00ccc6500720bf410b864f0ab6089c4838aaf09aa0be412d863501ca006443d8851116e184c24583a7075212342f180ad01560594007843b082e056c240403981d631940208c6501d6291c63280390c6a00a403786db0aca1c0c007816902ce045a037c0390c6a3194075802900de0c040748c61042e02b42e180ab082e2f540b8406f807218d4469806f005228fa037c0eb18ca01065eb890e807301040758c650072243c1938411149a01bc1f7887909aa134c059848d02ce0f52020c0eb18ca2c5420885c7008100e60758c650e06052401c80ab0da60bbc1b081da8073319407581490e0600e400780b30ac905262e381ff082e12da075cc650292105c2de80ea8293134c632899708b205241f784d5044e2abc33e80ab015a07dc31a848d10f503d620c80f509a1037626285bf18ca078409084c5023e077c63281e10242131408d845701b9078626289ff18c902ce07a8c650166048426285c68167319452380f509aa010442781e1082e134c28a85371152271c3f180b3018e07da0f0c17118c903d6632841903c2047c04b8c6503c203d426184d511a2)))) (q (q (ReplayFast.packedGroup 6 0xe7405b83e907ce03cc077846108ce0dbc1b984ad02aa09c205ac03f0126141c05a80d18962094205ac0930a0e014405580e70cb60cac57b832d0782150c06884a08127024c258850700a20dec24c80cf149602d40f281230cb60cf411c8116816b141c04984b10932292c1bd80b501ce18e408340e78c7e2ef205ac507012612c424c86bd06f602b4028865b06022bdc1da810f047a06bc0ce409381ce014428384df0602282c0498509071e00fc40f874b10a202c446788b70fca20e414b8aa9034e0c340f3409380a2039c26f8a0b028e09bc1e280e70a0e0144049881f10a202c40ab88388127039c05a863f0125055e1818bc88127141c0288165027a0cf411c8653022e12842a88092827b051c09e84a11496001a068c13b0a0e157c2ae855501a1039e02882eb0156141c32d830115ee107c31f859b12fe214405888cf111a1f9446081f304a6102415d815681a3196c1968af715ba125459787030af2102c007836102d502ae28380ab0cb502d602880b50246039a05ac1230a0e0144329855501a202d20b1c2c50005055e28c816f02e905060da8b0e822f292c2e2410f828609e4083c9ff018d039e28384990dee2b740d940d180f62b7413d40b583b606cc2a840ab8a0e2bdc142873081272b740ed405182ae1cac287805101ce0344055832904fe02d404940df90ce025e44681071155024e0a08156810322ac1a4882a80d3001c0b1809680a3055c19480d30102045c0ab872b00d20f9420f8329060201440878093168218fc33b8839111a22ac3098345085e03fc0bd8a0d04221532040c1570e5601a41dd850f065212840f28143184101a608b81570e56143c194830100a212f4040819300d2034c08780930c7e20e4433888d11560d1428b80f914021abc1e980de821f024c31f8bbf06dd01a6287810f00d2127208bc15706760ce408b848302ae0ca40f081dd040b18fc0fec647107107760ab832903ba0e645de834903f907860ab872b083e0c04028870d03c214640ba81f302df05bc31f885082df0db40b7836e82eb18fc3f2416f82de05d20f9c63f10ce22341e98529094d07861948c2103bb1cac2878329028607940ee410f821e12720eec50f04f22d020abc2490cb6141c0ab41b3800e2a2c0ed415789aa05c431f8127915621443f280ff138d048e31f8b8e821f07940f08498820f061446040ff8a2e146c44640e781a2043a05ac4a114960f8a055c72b06520f0426384a080d3050c0f2406786ba062405a865b00ce01a4153871680a302ac091805105520712055c12300a202ac16880d385122082055c7cf0c821f92049c6470f9d0146069850f00a2019c15f827f01a2039c12480930366128421883b5082602ac0ab810703e60af418785a5024e14ec03d409381a6143c068810f024609fc0d080ff01ce024c250839d037a07742b8884483bb0b3c1ef41bd90a20b3c401410f8776125a028c39309be0ca4241850701a6048c0e2805104b2070408784a105a210c414883e301290146069806700d20afc09181c5022e137c24181bd00a2150a0dec0470b62086c10281dd0841043e09184830fbe034c0338069038a045c3e985a109be0ca428381a104b20704250810f0fb1034e09182bf0e56092415682ab01a601ac0de81c48437011c2d8820882472134091821b0fc20b3410e87fe82472134091828d0ffe0b343f0827f01a20924259823f0e561b3434a428d82460afc15a86cd11a60a34069811700d618fc14a86770566050c62442958cae247419481e4851b0ab425083bb0e55048e469863f116605c414681230906232c11181e50b92231432d81430e55048e0b881231496259c0f2428d82e2234c24e84a11496001c03d865302c6155463685bf188d03ce05680f306f61f920bac17504e10a1613c8add000e076c218855084f312742508555086201ea0c1c1830d5a09e4624428189da15ea13ec6790a1e06d213cc63f04f209f4191803e84fb18fc0b2427b949612820d5c4f103561b9a13cc17115a109de0a4807a84d7050c2e24145828a291c0904145828a16fa042c705042e265c04281951219097627384e3063206ac364421f89c6087a0b3c25d001e059c03d415b8292265c0ad42638b7e050c035416582e2196a0adc15b0292059403d425b828601ea12bc3370b65095608d800680bb145c02e422d82e22f9a113c293059200da112c391119d058616c855282b7056c0b0806a844705744b341c98322048432d899d15ed063e2d58987031e046c09081c90aea03d421b807a831f16ac0ed80c3036e05a40e4841d05e2063c035405980b215dc2bd811f024206542d6839518a6003a110c6530caa05a457b421f8856124210ec1c106ba28c40288b630e55066e0db819a843703fc0ac421595ba1284573849c833705a4035408785fa096c0cd4053810e066c02942078652252c4ab80d7055a0ac416b8664840719ac0ffc6550ca605a433c41f789ce1d3a0f2c07b18f2001a0f0ca8b0d2227840ed41b58966256a0c3c07106dd042e27f8a2903b5039e194824880e305e40b9807080db2ec45e740398aea15ec2d68760805b123426a81888017109c30e4003907e00a452c8847100e0b2c3e8800b005a000c41d85af00920eb425a847f1306115c1f08a410ba2214425387d1075a113c22b847f096a01242d784030a56) (q (ReplayFast.packedGroup 6 0x90c03b83f880f301e428986c3062602f414e81a703ae257a03bc51504ee003a039c8bd00e614bc49340738e860f9429f81ed0209017e00580e6800b2b6c001c2eb0a7e000432580050e3a20f442588450b3218fc1118003100e176c00882191752069c02d809e800b020c2dc864b014e028400287331026058c10c801b02fa0c44025c231052d006e2158ba6800b028405380cb017e020c02183e50a7e16640258729101a058c31f8a97110616045e9800500ee110c21e838d0cce2d1c30e86a106ce188a002cbd30b32160400d8073069a199c0a7837104e60e3435086d903ae00141ee401b97a6006c1fc85330dd60e32025c59900860f9429f8001054618fc0f68ba900be0afc03f80b314b2160404e895f079a03cc0e68133073a012a02fc15d00021664151804307ca14fc325805f102a02740798129170604cc1a1839d144201ac077c47901bb050c21c405f8b32176c54b80fd01e6016c358805e814f032c05f804307ca14fc000872501ba21bc43480a11016058c2ed81ed10e22f4c04e801b069609b430e800b0259006e0f580a709d6006c5d940cb817e010c2f880ef020622b42fb85f107ca14fc32585990c7e197c33088830e6e2aec0598b830bb6129c5d480cb01fa0e845c64103800221c2077c01d010502fe04185b90a7e0004325873f10ea22c4050881902c618fc46c818a814318fc111408398422e3c041800118921f140b18939014a0cbc4a4853f0c96176c2ec81cf0c7e057402d89c1027d024e0458b828107048c11140438126010c04188d2803b0ca44b3801d017d020e31f80d118f50086010805b0919010e000810310f6233c43385a110a21d2c29f888d1182269c4f583d702a62c340418c67091604cc1f383e9014203bc26a84610cb609c41808a6b0d121adc021817f059e0dca041c0830686040c4468867020e23044f580db073a15ec2ba85b703f631d2041c103111a000446788670b42024c4608083189e16fc2f589768107040c446800110f6233c43385a10126041c46083d7161a27ac4d3815310a21d2c2bd8575034216dc0e083f1103e02c436080831356196c41c830101a2043c1b641078206000445b887b119e219c460888d020e124a087c1f304e1042e127887b0e962234099808b0a25041e1eb8136820b2a5c5d480f28207024c06a807481e709c42ed80e783ea187203ac64100e9037e5c1838c81ab18fc068c15b02ba033c0b3814315ed033e0ae865a815714b40a6409398922ef4301845b051e18f442f8977117102364b386c112c601060e18626800300040468041012612144f7867680830104626808d0082229c04980d1117a218c0c288888127010462440518c822082020c0410156034a020c001012627bc05580410002024c028808d019e20e462289ab0b5629ba067c08d0156033c32080268157000404989ef0156035406f863f0ab2219a06fc63f11810356055808d1156228442c8a7310fd02ae020800100a2023401481710cb60c045838af68083010402884c080830234000809300a220440558041102a061440640ab811a00040498051102a034417980410bfa203200dc31307190006000801b01aa22dc02880b1103e20e44288303011a0a6405688d30396004c3098c4503c622ac4468647153a0c0c3a584870c9605c424e84b30fca05ec574830d015609d41a2851f04cd035606a801b18f5035631f8051011a00a400d8001090e192c0b880cf098224b44ec8641104e2084416865b095204c40e5830101b602ac14b829902da05ec3d880ad09761f3a067c6411565006e028808d01be02c445b80130c2622ac428874b11a6207c00083e5111a033c07f8643119204ec07288c11252072c06a87e5096605044ed8a810d9a19440d0801b100503560bd822f09b606642a640cf91a6023445588510e96014440f84870c9605c406781410fca05ec06a834308e203cc51a40df81be023431f80d081bf312431f808d000205c40a080d100a200a4243864b019e039c06f870d01aa0d0c31e8c05047a04c417480f3862202aa06ac0d102e201440b28af7065a0eec0da84a115ba035408540e7811a0344028819c81a305c409d867701a2196a06fc08d13b1034605a8af6819f05c4028865b06562bdc1dd81e8818f092c23740ab8a922b840d54001800202ac0fe863f0155020604088428157000461081710002024c04680510ca6196c180813d067a272c11c823f022e128424c80ad097a040c08285c10c3e08240608c3d106a2014014829e8003023400081710156037a05bc64311910006049808d0002196c57b80b501be18fc05ac143000e01ee0a2811f0b1d000662480b51192190c05a88c900a2207c0468029116e219c2ea888d115621443a584870cb60c0457b841f053202b424e84a1097a292c076807b00021454357830b158e04aa05ac08d0541024e0468013012602ae31f817081272b44046c971011901fe00182d100fd02360468093189a01440468093095e1bdc056803f103e2144058811d1071024e28384af09320eec587408d80a202344698c7b11a6141c04980d10c7e02aa049c8891196234c43188b3142e22f2046c0930a0e02d4258808d06f60a9424c80c7019e15cc59f854309ba067a05ac0b50a0e196c1808051103e1d2c42880b1119e223443387e511822f242f683d70532) (ReplayFast.packedGroup 6 0xfe41d5888514ba036c2c5874d0c82008c33385830686073410382d90579008e14988b90c96198401182cf012a259c15b816901d5008e317873b140e163418d8150803b18f44514013801a148422d400d80062762002c003002619dc002863f044100160028c4c801705a412d4005800619dc00980050c7e08840284005800619dc0068005001617ac0d2858700020024014865309aa19540a583010026276404c863f0c8208843d088330e32201419e8af5045208e411f87050d66184409c8243062a2de2005c6530caa052c2e085bf047224740354005800619dc00980010c962364005871d107a210c42588451542211c31f80050052201c4af801d0c82199c008824b06b6069c0d68bb4803b176c4af85250a4e19040088af5034e144c01a82451275002e46c800d0b72000c33b80130002192c01c802912fe27640218045003a00bc456881315ea002c333836907f20d34029846305160c54138802316e5002e57a85250a4e198c115804b04da002c0be404b8516012c19883c880a7138c2348b78809715f413888530622071a017c64b0002000c009800d0b7200e401489d90cee23640218045005e007600e886e808b276446c897f10ea22c440c8ba902622af41ac40438006004c33b80430be218fc3208221105d010e00180130cee18fc3208221106500e6001867700dd00c62e085bf0ec2313c2bd402f800619dc00985990c7e00140148031129200bc2cc85d91292149c17681310cc609c421a40318a4a118c1b4402f8cce1d341a6834b0a25007639288690a4207b4333836900de0d2c2ec84630052202c14585db026203ea00bc1cb06b1003600180130cee18fc1108c20800b195432981690e55000e00188d3000a31ea001c017003a000c00688b70906207c058800110f621443a585b90c26192c00288391532006e0e5801b06b1008604582bb049e031a00ec01d00050036334800d006100765658074802f000c5658c20802b1384579400d890619a456586550ca60054505800d0d8100563348653049a1952006c23f0e0a171437481de800b2b2c001c00d000601d446940038086000c00680051842005c15f8015038a05642858479077a0e0421c8063081e104c15e812500c9005e05881630eed00562d683f6801b00140018043001a01cc00e803714b22bc440d400d98920014001800d02c60672006c2bf065207e415682ab038a033404381bb00a6024400b8222800b00144698c7b000a008446940058006010c1f2853f000200bc3a5885110f6233c446800d107200e44608591002a24a402d880304e6012c03c8005168e002c02f8a07008a0d1411a405b8b5a254c2bb881f034226a2025c5f5125216441398079000a07ac35b804b060a0dcc118817f03e211dc078857f0955012e00d80f6802b20e43a5853f0c960574067801506021cac40f8a97052e06842bb857b0b5a0e74401848b150a006c02d403998420036000802f10f622344678851000615b402183e50a7e192c01c804b0b720234460800d103e164449485eb00e6200c1398b470016011437086c5035217a2039c5ad143e0902025c87b111a02dc01cc8cf0e960f9429f80d1119208944608591120624ac2e7803904da09cc40181f9103e08642e680cf04e20c04045804b02be12a2025c53f06ee053c1b78301019d00e6005861d00be01145c186df0116092c0f5402f80ea008606a8075047a18fc00180210ada192c31e873b011a067454b801b019e05f4180804a804300040d8401588f20ef406e400d91fe170436080390b26196a001c0830086000400188d310a221ec46788b70b32003415f80b1037a0b443f284b5009203ac285847906120e7421c83fb081e0052006c00311a622dc4678599111a003449588c0801b020c00188b7001a01cc41c88d30002233c2cc888d10f621443a5804307ca14fc325802f068e2e0c03b8803118211bc2778a0700fe207c181864717662ea4010407f85ae0c241ce864702ba03bc0c440778b3209cc03b402f91a616643a583e50a7e01fc54c8133170601e440f839d068a09cc13288030d1a00bc4608ab90b021f941e684b501d601240ec407f8bb203ca039c8390002233c446887b10a21d2c0218a39118217d4039880304e601e4289834706e2053c0a64079860e2e041b94073907201cc1a3864702ba2812039c1e3118217d4446887b147217ac3a583e504ca07ac34680df005e042c1ce838d15322ae440f87e5096a03ac024850b08f20f3c21c83fb002b102c1e3400d8006234c00680b1002a06f2006c2eb0006234c00088b7119e1664446887b10a21d2c04185b900860f9429f8073118211bc49585db001a200c13981d300be024c03c400d91a61664446887b0bb624ac175874b07ca14fc32581e3002a207c03f80791752086407d80f70d7e19240eb852d04a6003425487e5015a036c25a82df0f3101fe1368bb10626017a039c2eb111a21ec3a585b90c9628e446085f500e6207c1118015100609cc002807983d60aec06f40738bea223443d8a390e96176c10c8ba90a2603dc32486170009005619480151461001604580ab06e1000e03a800311120014050807280ef176c02f40739036000443b88b3119621343a1804311b222f403982c315e21f843ff809d0086020c31f82bf096a0124086807715e207b403c407782ba))) (q (q (ReplayFast.packedGroup 6 0xc31f803f02e2000410a870a805700042bd83bf025d00a612b865a802f0004119812e802306b40084013802602940098016804b19e41dd89b0802f190400b883280271904000801305ea11b40568333004a1994013863f0cb605c40b4802d1049009e00083550dc900960008333093618fc00f4013804a0cbc3208025048e00940098003000218f445c83ab12be036c1304025804a005c3a040258c820094001801d002e00041b28805104a1c6441785f112be0d6c3658ab3104e199c045824b069d009600b803e803b000c4ec40138006004c00e889f0fb2204c43780bb14e21904416800b065d0076009801d004a1dbc3e085c903020a1c3fd40258006007431f80239842000416d832306aa1c2c318811b00fa0084035401d8006004c2cc800106ca192c4ec897f002e190412f87cf100a20944d285db04b9005e31f800a802700fc006818300010036000835506460312005c00b000206dc0b4806b042e0212005c7070001002624c849d14960792002c2fb006d000e0f780018012000431f88d2800300340018009000a004c000864b001621ec45584d709160e7400b85750af616a42d58761188a2be401887050c3e013c1af401790f6207c00a88510e9616e430988b714b6005a00dc06111190036004800b03fa0004001800b001221ec4558a71015a135c19482ad05b2049a005c63f0013004c00280030002002c0228009003603040068834803701142d5898707e615dc2ba803b07c606fc1d980f5029206dc08c865b0086197408a853a801b00040028013001601140048003005220e4410882b100a2acc4138039105e0fe44128af5105e1c644138027003a18bc2d4828b0aee03ec0d08b728013002404d85a913f6050c627818916aa0102005c00b11a60014009804518f5002e005800500260114069400b800a004c2dc861300060004325800d0e9621ec45588b7001600a440f81cb152e00aa005c003001a22ac000887b002622dc0728005008a20e4460802300360d1c1a2800b0e9a012c26a803d006a151c22085808017011441c8345068e22dc07288c10b72184c3258515001606dc0b4806b045200942c0844304d200d436280550bcd009622380248047003400981bd05a200bc3f28515009a03aa00dc87b116e281c022883900461d2c2dc86130c9600aa006c005002601142dc861300060004325800d0692020461c8719104a01444028af5003501460228349104a0d24022882f0b160d341a58ab30cc2160401e804b80be062201ec74d09aa17ec01ac1b702d200f402b400d800a004c02285b90c26000c025800d00a200a4320864b105a201438c8a07174200d2028c0510096003400280130006014c16782d10c82016a02fc14300d2013202dc0450fd21f3c0758143009a1454379866680a70114325864100a5015e0f58089175203da029c293105a1c645038ba915660fe4333874d0c020c6c0c34051800a004c0228378809b05a4005c00b0311012e0028013008a00043d0404580f601140b480b4808b1c0c57b82f905fa0d8410b800f00d605240db82548087002c0ed8041836e01aa01acba906b100ae52e8358804705e4183836e8027004c624401d89c6023a009c01d016e004a00ec63f002730841758003003a228c00088731092232439d80050026221429088b9004600a440b84a70e9a0f6c1eb885f07f200e401a828b0ff61a8c0d4820d02120c82011c96709aa05a44e381610fb90076610863d003a23044468003115621443a580050026008c014881f15ea18bc01589a710ce00d4401859717a200e414581a90662023c07d4039884a0b1c0a840358b52261c0c7847d039214ec636847508a218b40038283033500ae3178af50e961454291818f1006165c5e8828b04ca1a340d4833101f60c8424589a5074607440d18aaa8047259c26a81b702d21234020806a804305a432d401f8336196a00ec0011795004e62480131192190c0008013000622ac45b88c910a20014011801d0052207c460887b0e961d342c580c90d32174c2ea8613111a12a44d3862f10ce06642a6817302f601c400f87e50bfe200c070804917a616bc16f83cb026900760118001002621ec00188ab119221440178c210c8a223445b88c10b162974149874d0e96192c317801d0fca00ac40185d517a203dc18d815103d50076460862f116e29743a6874b00420072017c00110f622dc4288005057e06f416887e501d623042c5888d0612129c1ce833f079a16bc024855680470004009887b000622ac45b88c910a21d2c00286131182162c2e98c210c8a00bc014819d15ea175407d801f0d16008c446858b15ea032435a85d50ba603f42918035022617fc18b8bd309de12940ea80a305a500be00188ab10a20014000802f037a0b4401587e4805f21ec45b86290c8a23042c585d30e96184c01787e50056200c2ea8bd1111a00d6291862f03720a2c03886e306620132017c29310f622dc460858b0ba61d2c32581f70baa0c6c07d888d00da0b8c202402b86520b9461d8967055603340b4802a803f297457a8287035a015c07e80bb0ae20a5c371868d0912007a011c59d074e24544d78541081900760bd84b90809004e31f8c33065e000c0098001000a184c0d8801d0c7a1cec3a6864b14ba008c00b8816804700040018013003a06c4610863d1172) (ReplayFast.packedGroup 5 0xac05b4007801200140018001001a001c008800f1072004c074819b005e1a9a009c0050006002400680070022003c0148c20802300c45de4007800e08cc5de400d800a000c455881f0012003443385ad046621ec26b89a50fca012400d400d800a000c04b4009800a2e3c00288cf116e1664001881f0e9600041b2864b0012200c06082270021002600288cf116e000c455800d10f6000400480ed103e1d2c1b28013002a219c024888d1182005c26a800b00020b740ff80350cb5005e2cc862f0bb6297457a8913091606341d08523006500563a580d91181004e076874b06ca005426b888d01fe176c0c6400d800a233c45b8b05001200040068171002e04ba006c00500060004004888d1156280406d800d188a0c8c1aa8027032e236c05c400d800600144558001025e12cc13e865b071613540b689848013001440f87e5001221ec16588cf116e1d2c0094009800a2e3c002881f0fca0b2c00188ab116e233c000800d003a05c400480250cb500260b884bd0011007640f87e5059616643a585d9111a094c07c8a0111822af449583d900b9005e0da8c1c802702ec0578b6a800b00040098005002e0ccc0ac863f0041005e31f8017014a002c6314017803a18fc00280130006000400b800f005a030455983790be20b7433383430c66073415e8a65104d00b600180130c7e005c0078005000203a40cd802f1841005e00b863f0026000c01b8023005a308201bc017000618fc0098031184200041aa870b004e18345f3819b02d206440df86f904260162018c00b006e00be000865b0cf20cd419b814304c62c041578c6d04ed00b600585b707e5005e009863f0006001c1168c30800f05c400080170cb619e41e0814315f100160098001000e0ccc17a81c3003e00140098001000e11b40568003114a29c40338874800f001400980030c7e001c6318023801e00c2003c005005a18fc0098029014900160098003000200bc002831d08da0bd416a80d70376070c31f819b000e076c228867d145202a408040058006004c002863f00463084007c0010e16009c08f8be7033606541078213001e04841f08a248047008c0028013184200c601387611645008e31f80050006008a002c003005e004c31f800b005200140608a2f100a20ac3e780bb0062038c00083010cf20ef414040318fd2168c40280bb0e3216e42b6864b0062208c2f5898f08d6087c0bb885302f900a6005800105b600e42d68577037e066c0144039800207fc02380350cb600de0cd81b702d20fc462783c30b7e2c0415784591526030a01ac0010cf20cd41bf826b0286082c1f18200805f004c033802d8026)) (q (ReplayFast.packedGroup 2 0xbd405681c314e2007a006c00900ce001a004c001000e0ccc0018005119e22dc23680ad001221ec4b1865a8013000417a833304921724464865b0d9a0ad411b823b0e0a0442003c005000600240038c450046001c0028003188a009c3b080091156003443d84d71545003600380050006311401387610012) (ReplayFast.packedGroup 1 0xc8001000600144a78204800b0014001c00311a6000c62480030c7e002c63d400584060002001c00100060014455800706660024006887b08da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  intro h44 h54 h58 h59 h61 h64 h91 h122 h123 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4046,(R u1 Z6 1),(R u1 Z6 1)⟩,Z998,Z1850,Z2823⟩,⟨⟨(R u71 Z308 71),(R Z4125 u107 107),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1200,Z2059,Z3321⟩,⟨Z564,Z1481,Z2363,Z3866⟩,⟨Z772,Z1629,(R (R (R Z2615 u49 49) u59 59) u179 179),Z3976⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4077,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1051 u69 69),(R u54 (R u6 Z1915 6) 54),Z2891⟩,⟨⟨(R u1 Z370 1),(R Z4141 u115 115),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1306,(R (R Z2168 u105 105) u122 122),Z3386⟩,⟨Z625,Z1510,Z2388,Z3915⟩,⟨Z845,Z1701,Z2664,Z3994⟩⟩,⟨⟨⟨Z161,Z4093,Z161,Z161⟩,(R Z1105 u118 118),(R u7 Z1968 7),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z443,(R (R Z4157 u115 115) u127 127),Z443,Z443⟩,Z1386,Z2304,Z3501⟩,⟨(R u70 Z670 70),Z1533,Z2437,Z3932⟩,⟨Z886,Z1736,(R (R (R Z2748 u113 113) u118 118) u125 125),(R Z4010 u124 124)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4109,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1155 71),Z2017,(R u61 Z3226 61)⟩,⟨(R Z495 u27 27),Z1412,Z2336,Z3690⟩,⟨(R u71 Z726 71),(R u91 Z1572 91),Z2482,Z3956⟩,⟨(R Z947 u115 115),Z1773,(R u54 Z2770 54),(R Z4029 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4051,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1003,Z1880,Z2835⟩,⟨⟨(R u71 Z312 71),(R (R Z4129 u107 107) u124 124),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1210,Z2135,Z3351⟩,⟨Z575,Z1485,Z2368,Z3901⟩,⟨Z781,Z1637,Z2648,Z3980⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4081,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1057,(R u6 Z1923 6),Z2905⟩,⟨⟨(R u65 Z405 65),Z4145,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1316 u89 89),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3413⟩,⟨Z633,Z1514,Z2393,(R Z3919 u107 107)⟩,⟨Z856,Z1710,Z2685,Z3998⟩⟩,⟨⟨⟨Z187,Z4097,Z187,Z187⟩,(R u7 Z1120 7),(R u71 Z1988 71),(R u61 Z3129 61)⟩,⟨⟨Z454,(R Z4161 u127 127),Z454,Z454⟩,Z1390,(R (R Z2323 u105 105) u125 125),Z3602⟩,⟨(R u70 Z677 70),Z1538,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3936⟩,⟨Z896,Z1744,(R u54 Z2754 54),(R Z4014 u127 127)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4113 u107 107),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1168,Z2025,Z3304⟩,⟨(R u91 Z512 91),(R Z1427 u124 124),Z2343,Z3749⟩,⟨(R u71 Z732 71),Z1595,Z2486,Z3962⟩,⟨Z963,(R (R Z1823 u44 44) u164 164),(R u54 Z2778 54),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4055,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1034,Z1886,(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4133,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1215,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3373⟩,⟨Z580,Z1492,Z2374,Z3905⟩,⟨Z789,(R u1 Z1644 1),Z2652,Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4085,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u54 (R u6 Z1076 6) 54),(R u70 Z1938 70),Z2910⟩,⟨⟨Z425,Z4149,Z425,Z425⟩,(R (R Z1320 u89 89) u122 122),Z2262,Z3425⟩,⟨(R u6 Z650 6),Z1519,Z2401,Z3924⟩,⟨Z872,Z1721,(R (R Z2694 u115 115) u124 124),Z4002⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4101 u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1139 71),(R u71 Z1999 71),Z3200⟩,⟨⟨Z463,(R Z4165 u124 124),Z463,Z463⟩,Z1394,(R (R Z2327 u105 105) u125 125),Z3613⟩,⟨(R u7 Z703 7),Z1558,Z2464,Z3941⟩,⟨Z902,Z1749,(R u54 Z2758 54),Z4019⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4117 u115 115),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1178,Z2038,(R (R Z3311 u124 124) u127 127)⟩,⟨Z532,Z1457,Z2354,Z3810⟩,⟨Z746,(R (R Z1612 u64 64) u160 160),(R (R (R Z2565 u49 49) u58 58) u178 178),(R Z3967 u115 115)⟩,⟨(R Z977 u148 148),Z1837,Z2811,(R Z4038 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4059,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,Z1895,Z2869⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4137 u124 124),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R Z2164 u105 105) u122 122),Z3380⟩,⟨Z613,Z1505,Z2384,Z3911⟩,⟨(R u65 Z821 65),(R u65 Z1679 65),Z2658,Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4089 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1091 70),(R Z1952 u118 118),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z434,(R Z4153 u115 115),Z434,Z434⟩,(R u123 (R u91 Z1366 91) 123),(R (R Z2272 u107 107) u124 124),Z3470⟩,⟨(R u70 Z661 70),Z1525,Z2412,(R Z3928 u115 115)⟩,⟨Z878,Z1727,Z2700,Z4006⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4105,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1148 71),(R u71 Z2004 71),(R (R Z3208 u118 118) u125 125)⟩,⟨Z472,(R u91 Z1404 91),Z2332,Z3642⟩,⟨(R u71 Z717 71),Z1563,Z2470,Z3948⟩,⟨Z925,Z1760,(R u54 Z2765 54),Z4025⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4121,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1191,Z2048,Z3317⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1477 u89 89) u125 125),Z2359,Z3823⟩,⟨Z755,Z1620,(R (R Z2591 u113 113) u122 122),Z3971⟩,⟨Z990,Z1846,Z2815,(R Z4042 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4047 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,Z999,Z1851,Z2824⟩,⟨⟨(R u71 Z309 71),(R (R Z4126 u107 107) u115 115),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1202,Z2061,Z3322⟩,⟨Z568,Z1482,Z2365,Z3868⟩,⟨Z775,Z1634,(R (R (R Z2616 u49 49) u59 59) u179 179),(R Z3977 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4078,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1053 u69 69),(R u6 Z1918 6),Z2892⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z4142,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1307,(R Z2169 u122 122),Z3388⟩,⟨(R Z627 u69 69),Z1511,Z2389,Z3916⟩,⟨Z847,Z1704,Z2665,(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z162,Z4094,Z162,Z162⟩,Z1110,(R u7 Z1976 7),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z448,Z4158,Z448,Z448⟩,Z1387,Z2306,Z3505⟩,⟨(R u70 Z673 70),Z1534,Z2439,(R Z3933 u124 124)⟩,⟨Z889,Z1741,(R (R Z2750 u118 118) u125 125),Z4011⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4110 u124 124),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1156 71),Z2019,(R u61 Z3227 61)⟩,⟨(R Z500 u27 27),Z1413,Z2340,Z3696⟩,⟨(R u71 Z727 71),(R Z1584 u127 127),Z2483,Z3958⟩,⟨Z951,(R (R Z1798 u107 107) u115 115),(R u54 Z2771 54),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1005,Z1881,Z2836⟩,⟨⟨(R u71 Z313 71),(R Z4130 u107 107),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1212,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3352⟩,⟨Z577,Z1486,Z2369,Z3902⟩,⟨Z784,Z1638,Z2649,Z3981⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4082,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1069 6),(R u54 (R u6 Z1924 6) 54),(R Z2906 u118 118)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4146 u127 127),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1317 u89 89) u122 122),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3415⟩,⟨(R u6 Z644 6),Z1516,Z2394,(R Z3920 u107 107)⟩,⟨Z858,Z1715,Z2686,Z3999⟩⟩,⟨⟨⟨Z189,Z4098,Z189,Z189⟩,(R u7 Z1127 7),(R u71 Z1993 71),Z3158⟩,⟨⟨Z457,(R Z4162 u124 124),Z457,Z457⟩,Z1391,(R Z2324 u105 105),Z3608⟩,⟨(R u70 Z679 70),Z1543,(R (R Z2459 u64 64) u176 176),(R Z3937 u127 127)⟩,⟨Z897,Z1745,(R u54 Z2755 54),Z4015⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4114,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1170,Z2028,Z3305⟩,⟨(R Z522 u107 107),Z1428,Z2345,Z3750⟩,⟨Z735,Z1601,Z2487,Z3964⟩,⟨(R Z973 u148 148),(R (R Z1824 u44 44) u164 164),Z2806,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4056,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1035,Z1889,Z2859⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4134 u115 115),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1269,Z2154,Z3375⟩,⟨(R Z604 u5 5),Z1493,Z2381,Z3906⟩,⟨Z792,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2653,Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u54 (R u6 Z1077 6) 54),(R u70 Z1940 70),(R Z2911 u118 118)⟩,⟨⟨Z428,(R Z4150 u124 124),Z428,Z428⟩,(R Z1321 u122 122),Z2264,Z3427⟩,⟨(R u6 Z651 6),Z1520,Z2404,Z3925⟩,⟨Z873,Z1722,(R (R Z2695 u115 115) u124 124),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4102,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1142 71),(R u71 Z2000 71),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨Z466,(R (R Z4166 u124 124) u127 127),Z466,Z466⟩,Z1395,(R (R Z2328 u105 105) u125 125),Z3632⟩,⟨(R u7 Z704 7),(R Z1560 u27 27),Z2466,Z3942⟩,⟨Z905,Z1751,(R u54 Z2759 54),Z4020⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4118,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1181,Z2042,(R (R Z3312 u124 124) u127 127)⟩,⟨Z538,Z1462,Z2356,Z3811⟩,⟨Z749,(R (R Z1613 u64 64) u160 160),Z2583,(R Z3968 u115 115)⟩,⟨Z980,Z1839,Z2812,Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4060 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1043,(R Z1900 u69 69),(R u54 Z2875 54)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4138,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R Z2165 u105 105),Z3382⟩,⟨Z616,Z1506,Z2385,Z3912⟩,⟨(R u65 Z824 65),(R (R Z1687 u105 105) u113 113),Z2659,Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4090,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1095 70),Z1958,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z437,(R Z4154 u115 115),Z437,Z437⟩,(R u123 (R u91 Z1368 91) 123),(R (R Z2273 u107 107) u124 124),Z3472⟩,⟨(R u70 Z664 70),Z1526,(R (R Z2433 u107 107) u127 127),Z3929⟩,⟨Z880,Z1730,(R u54 Z2703 54),Z4007⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4106,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1150 71),Z2005,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨Z474,(R u91 Z1406 91),Z2333,Z3645⟩,⟨(R u71 Z720 71),(R u91 Z1565 91),Z2471,Z3951⟩,⟨(R u91 Z926 91),Z1763,(R u54 Z2766 54),(R Z4026 u115 115)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4122 u127 127),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1194,Z2049,Z3318⟩,⟨(R (R Z553 u44 44) u140 140),(R Z1478 u125 125),Z2360,Z3825⟩,⟨Z758,Z1623,(R (R (R Z2592 u113 113) u118 118) u122 122),Z3972⟩,⟨Z992,Z1847,Z2817,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4049,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1001,(R Z1876 u5 5),Z2830⟩,⟨⟨(R u71 Z310 71),(R Z4127 u107 107),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1204,Z2063,Z3327⟩,⟨Z569,Z1483,Z2366,Z3897⟩,⟨Z777,Z1635,(R (R (R Z2618 u49 49) u59 59) u179 179),(R Z3978 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4079,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1054 u69 69),(R u6 Z1920 6),Z2902⟩,⟨⟨(R u65 Z396 65),Z4143,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1309,Z2188,Z3390⟩,⟨(R Z628 u69 69),Z1512,Z2390,Z3917⟩,⟨Z849,Z1705,Z2666,(R Z3996 u107 107)⟩⟩,⟨⟨⟨Z163,Z4095,Z163,Z163⟩,(R u7 Z1116 7),(R u7 Z1977 7),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z450,(R Z4159 u124 124),Z450,Z450⟩,Z1388,Z2311,Z3519⟩,⟨(R u70 Z674 70),Z1536,Z2444,(R Z3934 u124 124)⟩,⟨Z892,Z1742,(R (R (R Z2751 u113 113) u118 118) u125 125),Z4012⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4111,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1158,Z2022,Z3231⟩,⟨(R u91 Z503 91),Z1415,Z2341,Z3743⟩,⟨(R u71 Z729 71),Z1587,Z2484,(R Z3959 u107 107)⟩,⟨Z954,Z1799,(R u54 Z2776 54),(R Z4031 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4053 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1028 u5 5),Z1883,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z4131 u107 107) u127 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1213,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3353⟩,⟨Z578,Z1487,Z2371,Z3903⟩,⟨Z786,Z1639,Z2650,Z3982⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4083,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1071 6),(R u54 (R u6 Z1925 6) 54),(R Z2908 u118 118)⟩,⟨⟨Z421,(R Z4147 u115 115),Z421,Z421⟩,(R (R Z1318 u89 89) u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3422⟩,⟨(R u6 Z647 6),Z1517,Z2395,Z3921⟩,⟨Z860,Z1716,Z2689,Z4000⟩⟩,⟨⟨⟨Z190,(R Z4099 u124 124),Z190,Z190⟩,(R u7 Z1129 7),(R u71 Z1994 71),(R u61 (R u54 Z3166 54) 61)⟩,⟨⟨Z459,Z4163,Z459,Z459⟩,Z1392,(R (R Z2325 u105 105) u125 125),Z3610⟩,⟨(R u7 Z691 7),Z1544,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3938 u127 127)⟩,⟨Z898,Z1746,(R u54 Z2756 54),Z4016⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4115,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1172,Z2033,Z3306⟩,⟨Z527,(R u61 Z1437 61),Z2348,Z3756⟩,⟨Z739,(R (R Z1609 u64 64) u160 160),Z2541,Z3965⟩,⟨(R Z975 u148 148),(R (R Z1825 u44 44) u164 164),Z2807,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4057 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,Z1890,(R u54 Z2862 54)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4135,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1283,Z2158,Z3376⟩,⟨Z607,Z1494,Z2382,Z3907⟩,⟨(R u1 Z795 1),(R u65 Z1670 65),Z2655,Z3988⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4087 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1086 70),(R u70 Z1944 70),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z431,Z4151,Z431,Z431⟩,(R u91 Z1354 91),Z2267,Z3441⟩,⟨(R u6 Z653 6),Z1522,Z2406,Z3926⟩,⟨Z875,Z1724,(R (R Z2697 u115 115) u124 124),(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4103 u107 107),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1144 71),(R u71 Z2002 71),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨Z468,(R Z4167 u127 127),Z468,Z468⟩,(R u91 Z1402 91),Z2329,Z3635⟩,⟨(R u7 Z706 7),(R u91 Z1561 91),Z2467,Z3944⟩,⟨Z911,Z1752,(R u54 Z2760 54),Z4021⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4119,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1186,Z2043,(R (R Z3313 u124 124) u127 127)⟩,⟨(R (R Z550 u44 44) u140 140),Z1468,Z2357,Z3816⟩,⟨Z751,Z1617,(R (R (R Z2588 u113 113) u118 118) u122 122),Z3969⟩,⟨Z981,Z1841,Z2813,Z4040⟩⟩⟩,⟨⟨⟨⟨Z35,Z4061,Z35,Z35⟩,Z1045,(R Z1901 u69 69),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4139 u127 127),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R (R Z2166 u105 105) u122 122),Z3384⟩,⟨Z619,Z1508,Z2386,Z3913⟩,⟨(R u65 Z830 65),Z1693,Z2661,Z3992⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4091,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1097 70),(R u7 Z1965 7),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z440,(R (R Z4155 u115 115) u124 124),Z440,Z440⟩,(R u91 (R Z1369 u89 89) 91),(R (R Z2274 u107 107) u124 124),Z3498⟩,⟨(R u70 Z667 70),Z1528,(R (R Z2434 u107 107) u127 127),Z3930⟩,⟨Z882,Z1731,Z2742,Z4008⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4107 u115 115),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1152 71),Z2011,(R (R Z3210 u118 118) u122 122)⟩,⟨Z478,(R u91 Z1407 91),Z2334,Z3663⟩,⟨(R u71 Z721 71),(R u91 Z1566 91),Z2478,Z3952⟩,⟨(R u91 Z929 91),Z1768,(R u54 Z2767 54),Z4027⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4123 u107 107),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1196,Z2051,Z3319⟩,⟨Z558,(R (R Z1479 u89 89) u125 125),Z2361,Z3854⟩,⟨Z760,Z1626,(R (R Z2593 u118 118) u122 122),(R Z3974 u124 124)⟩,⟨Z993,Z1848,Z2818,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4050,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1002,Z1879,Z2832⟩,⟨⟨(R u71 Z311 71),(R Z4128 u107 107),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1207,Z2117,Z3328⟩,⟨Z574,Z1484,Z2367,Z3900⟩,⟨Z778,Z1636,Z2647,Z3979⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4080 u107 107),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1056 u69 69),(R u54 (R u6 Z1921 6) 54),Z2903⟩,⟨⟨(R u65 Z399 65),(R Z4144 u124 124),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1312,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3412⟩,⟨(R Z630 u69 69),Z1513,Z2392,Z3918⟩,⟨Z854,Z1707,Z2667,Z3997⟩⟩,⟨⟨⟨Z164,(R Z4096 u115 115),Z164,Z164⟩,(R u7 Z1118 7),(R u7 Z1978 7),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z451,Z4160,Z451,Z451⟩,Z1389,Z2317,Z3550⟩,⟨(R u70 Z676 70),Z1537,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3935⟩,⟨Z894,Z1743,(R (R Z2752 u113 113) u125 125),(R Z4013 u127 127)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4112 u127 127),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,Z2023,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u91 Z506 91),Z1418,Z2342,Z3746⟩,⟨(R u71 Z730 71),Z1589,Z2485,(R Z3960 u107 107)⟩,⟨Z957,(R (R Z1820 u44 44) u164 164),(R u54 Z2777 54),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,Z1884,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z315,Z4132,Z315,Z315⟩,Z1214,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3372⟩,⟨Z579,Z1488,Z2372,Z3904⟩,⟨Z787,Z1640,Z2651,Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4084 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u54 (R u6 Z1073 6) 54),(R u70 Z1935 70),(R Z2909 u118 118)⟩,⟨⟨Z424,Z4148,Z424,Z424⟩,(R (R Z1319 u89 89) u122 122),Z2260,Z3424⟩,⟨(R u6 Z648 6),Z1518,Z2399,Z3922⟩,⟨Z863,Z1720,Z2692,Z4001⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4100,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1130 7),(R u71 Z1997 71),(R u61 (R u54 Z3167 54) 61)⟩,⟨⟨Z460,(R Z4164 u127 127),Z460,Z460⟩,Z1393,(R Z2326 u125 125),Z3611⟩,⟨(R u7 Z695 7),(R Z1555 u27 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3940⟩,⟨Z899,Z1748,(R u54 Z2757 54),Z4018⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4116,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1174,Z2034,Z3310⟩,⟨Z529,Z1456,Z2353,Z3757⟩,⟨Z745,(R (R Z1610 u64 64) u160 160),(R u54 Z2560 54),Z3966⟩,⟨(R Z976 u148 148),Z1828,Z2808,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,Z1892,(R u54 Z2863 54)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4136,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z2161,Z3378⟩,⟨Z610,Z1500,Z2383,Z3908⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),(R u65 Z1673 65),Z2656,Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4088,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1089 70),(R u70 Z1949 70),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z433,(R Z4152 u127 127),Z433,Z433⟩,(R u123 (R u91 Z1357 91) 123),(R (R Z2270 u107 107) u124 124),Z3469⟩,⟨(R Z656 u142 142),Z1523,Z2410,(R Z3927 u115 115)⟩,⟨Z876,Z1725,(R (R Z2698 u115 115) u124 124),Z4005⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4104,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),(R u71 Z2003 71),(R (R Z3207 u122 122) u125 125)⟩,⟨Z469,(R u91 Z1403 91),Z2330,Z3641⟩,⟨(R u71 Z714 71),Z1562,Z2469,Z3946⟩,⟨(R Z919 u27 27),Z1754,(R u54 Z2764 54),Z4023⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4120 u124 124),(R u7 Z297 7),(R u7 Z297 7)⟩,Z1190,Z2045,(R (R Z3315 u124 124) u127 127)⟩,⟨(R (R Z551 u44 44) u140 140),(R (R Z1476 u89 89) u125 125),Z2358,Z3817⟩,⟨Z752,Z1618,(R (R (R Z2589 u113 113) u118 118) u122 122),Z3970⟩,⟨Z984,Z1842,Z2814,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4062 u127 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1048,Z1905,Z2890⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4140,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1295 u58 58) u154 154),(R (R Z2167 u105 105) u122 122),Z3385⟩,⟨Z622,Z1509,Z2387,Z3914⟩,⟨(R (R Z840 u89 89) u113 113),Z1698,Z2662,Z3993⟩⟩,⟨⟨⟨Z141,(R Z4092 u107 107),Z141,Z141⟩,(R u70 Z1100 70),(R u7 Z1967 7),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z442,(R Z4156 u115 115),Z442,Z442⟩,Z1375,Z2276,Z3500⟩,⟨(R u70 Z668 70),Z1531,Z2435,Z3931⟩,⟨Z884,Z1733,(R (R (R Z2747 u113 113) u118 118) u125 125),(R Z4009 u124 124)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4108,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1153 71),Z2016,(R u61 Z3225 61)⟩,⟨Z481,(R u91 Z1409 91),Z2335,Z3689⟩,⟨(R u71 Z723 71),(R u91 Z1571 91),Z2480,Z3954⟩,⟨(R u91 Z935 91),Z1769,(R u54 Z2768 54),Z4028⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4124 u107 107),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1198,Z2054,Z3320⟩,⟨Z560,(R (R Z1480 u89 89) u125 125),Z2362,Z3865⟩,⟨Z761,Z1628,Z2613,Z3975⟩,⟨Z995,Z1849,Z2819,(R Z4045 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
